import OMAReductions.R_Erdos387_erdos_387_R1
/-! -/
open Real renaming log→ Δ,exp→ Ì,sqrt→ Ó,log_le_log→ Ú,log_pos→ zy,log_rpow→ zL,log_pow→ zT,pi→ Ž,log_div→ zW,exp_pos→ i3,exp_add→ Ac,rpow_pos_of_pos→ d2,log_two_lt_d9→ Aj,exp_le_exp→ Ak,log_mul→ Al,rpow_mul→ Am,log_natCast_nonneg→ m4,exp_neg→ Ax,rpow_natCast→ Ay,rpow_le_rpow_of_exponent_le→ zU,one_sub_inv_le_log_of_pos→ AR,exp_log→ AW,exp_one_gt_d9→ Bb,exp_bound→ Bm,exp_nat_mul→ Bn,log_lt_log→ Bo,rpow_le_rpow→ Bp,norm_eq_abs→ DD,log_nonneg→ Fm,log_le_sub_one_of_pos→ Fs,sqrt_eq_rpow→ Fu,le_sqrt_of_sq_le→ k0,rpow_one→ k1,rpow_mul_natCast→ nN,rpow_nonneg→ bH,log_two_gt_d9→ cZ,sqrt_le_iff→ eu,rpow_natCast_mul→ eF,one_le_sqrt→ fT,rpow_add→ i8,sqrt_mul→ ii,rpow_neg→ iL
open ZMod renaming stdAddChar→ ž,chineseRemainder→ õ,natCast_eq_natCast_iff→ Bk,pow_card_pow→ BD,stdAddChar_coe→ BH,natCast_eq_natCast_iff'→ EK,natAbs_valMinAbs_le→ EZ,isUnit_iff_coprime→ Fg,isPrimitive_stdAddChar→ Fy,val_natCast→ k2,mul_inv_of_unit→ FU,inv_eq_of_mul_eq_one→ FV,coe_mul_inv_eq_one→ Gg,valMinAbs_natCast_of_le_half→ Gy,intCast_eq_intCast_iff→ GD,castHom→ k3,inv_mul_of_unit→ k4,natAbs_valMinAbs_eq_natAbs_valMinAbs→ k5,natCast_eq_zero_iff→ k6,natCast_zmod_val→ k7,valMinAbs_eq_zero→ k8,valMinAbs→ ż
open Finset renaming univ→ Ų,mem_filter→ Θ,sum_congr→ Á,range→ Æ,Ioc→ Â,sum_le_sum→ Å,mul_sum→ Ë,mem_Icc→ É,Ico→ Ø,Icc→ Ä,card_le_card→ Þ,mem_univ→ ë,mem_range→ è,mem_union→ zS,mem_Ioc→ à,sum_range_succ→ Aa,mem_image→ ý,sum_mul→ ģ,sum_filter→ ð,sum_const→ ò,sum_insert→ At,mem_Ico→ Aw,prod_pos→ AA,prod_ne_zero_iff→ AB,mul_prod_erase→ AI,mem_erase→ AJ,sum_comm→ ç,mem_singleton→ AQ,sum_add_distrib→ ł,sum_range_zero→ AT,prod_le_prod→ AV,prod_insert→ AY,prod_congr→ Bf,notMem_empty→ Bl,mem_biUnion→ zk,sum_sub_distrib→ Bt,induction_on→ Bu,sum_boole→ Bv,ne_of_mem_erase→ Bw,sum_eq_single→ Bx,mem_product→ Ŕ,sum_Ico_succ_top→ Fk,sum_le_sum_of_subset_of_nonneg→ Fn,disjoint_left→ Fq,range_add_one→ Ft,mem_sort→ Fv,dvd_prod_of_mem→ Fx,prod_eq_zero→ Fz,sum_eq_zero→ FA,mem_of_mem_erase→ FI,dvd_sum→ FL,sum_erase_add→ FM,card_eq_sum_card_fiberwise→ FO,card_image_of_injective→ kI,card_union_le→ FQ,sum_product→ FW,card_le_card_of_injOn→ Ga,sum_sigma→ a5,mem_finsuppAntidiag→ Gq,sum_fiberwise_of_maps_to'→ Gz,insert_Icc_add_one_left_eq_Icc→ GA,prod_dvd_prod_of_dvd→ GB,powerset→ l0,filter_subset→ ĭ,card_biUnion_le→ jt,sum_image→ jv,sum_coe_sort→ nO,filter_mem_eq_inter→ nX,filter_subset_filter→ nY,sum_fiberwise_eq_sum_filter→ ob,sum_fiberwise_of_maps_to→ od,card_erase_of_mem→ i1,prod_mul_distrib→ i5,mem_union_right→ ic,mem_union_left→ jl,pairwise_sort→ jq,filter_filter→ jr,sum_fiberwise→ ju
open Fintype renaming card→ Ù,ofFinite→ zE,mem_piFinset→ Ĳ,piFinset→ AO,ofEquiv→ Bz,sum_equiv→ BA,card_fin→ FZ,card_eq_nat_card→ hf
open Nat renaming primesLE→ ù,Prime→ Ψ,gcdB→ Ŧ,gcd→ zi,gcdA→ ů,Coprime→ Ã,log→ zt,chineseRemainder→ Û,mul_le_mul_left→ ï,primeCounting→ zx,mul_le_mul_right→ ġ,pow_pos→ ŕ,mul_pos→ Î,sqrt→ zI,mem_primesLE→ zJ,mem_primeFactors→ þ,zero_le→ yP,mod_eq_of_lt→ ĳ,cast_nonneg→ Ü,lt_ceil→ Ţ,mul_le_mul→ ö,le_ceil→ Ŏ,modEq_and_modEq_iff_modEq_mul→ Ag,mul_add→ Ao,coprime_primes→ Ap,pow_le_pow_right→ î,mul_comm→ ñ,pow_le_pow_left→ As,le_induction→ Au,le_of_dvd→ Az,pos_of_ne_zero→ AC,minFac_dvd→ AD,primeFactors_mul→ AE,div_eq_of_lt→ AG,mod_lt→ AH,div_mul_cancel→ AL,add_le_add→ AM,pow_lt_pow_right→ AN,modEq_iff_dvd'→ AP,factorial→ AU,prime_dvd_prime_iff_eq→ AX,mul_add_div→ Bc,ModEq→ Bd,cast_mul→ š,le_div_iff_mul_le→ Ĭ,prime_of_mem_primesLE→ Bj,div_add_mod→ Bq,cast_add→ Br,cast_zero→ BB,add_sub_of_le→ BE,add_le_add_right→ BF,add_le_add_left→ BG,gcd_eq_gcd_ab→ BI,gcd_dvd_left→ BJ,dvd_of_mem_primeFactors→ BK,dvd_mul_right→ BL,mem_divisors→ BM,prime_of_mem_primeFactors→ BN,primesLE_card_eq_primeCounting→ BO,div_dvd_of_dvd→ BP,minFac_prime→ BQ,cast_sub→ Ep,one_le_pow→ l1,sub_le→ Ev,minFac_le_of_dvd→ l2,le_succ→ EO,lt_succ_of_le→ ES,gcd_dvd_right→ Fb,le_of_lt→ Fd,dist_eq_sub_of_le→ Fe,dist_eq_sub_of_le_right→ Ff,prod_primeFactors_of_squarefree→ Fh,le_add_right→ Fr,mul_div_cancel_left→ FE,strong_induction_on→ l3,add_pos_left→ FK,mul_lt_mul_left→ FN,mul_dvd_mul→ FX,dvd_mul_left→ FY,coprime_of_dvd→ a3,div_lt_iff_lt_mul→ Ge,mod_add_div→ Gf,le_mul_of_pos_left→ Gh,descFactorial_eq_prod_range→ Gn,descFactorial_eq_factorial_mul_choose→ Go,mul_lt_mul_of_pos_left→ Gw,coprime_of_squarefree_mul→ GC,cast_pow→ j3,chineseRemainder_modEq_unique→ j4,div_le_div_right→ j5,div_le_self→ j6,div_mul_le_self→ j7,eq_of_mul_eq_mul_left→ j8,le_mul_of_pos_right→ j9,log_mono_right→ l4,lt_pow_succ_log_self→ l5,mul_assoc→ l6,mul_div_cancel'→ l7,mul_left_comm→ l8,pow_log_le_self→ l9,primeFactors_prod→ m0,prime_of_mem_primeFactorsList→ m1,zero_lt_of_lt→ m2,primeFactors→ Ò,primeFactorsList→ pl0,divisors→ Ł,factorization→ m5,minFac→ ń,dvd_of_mem_divisors→ bf,cast_ofNat→ cE,mul_right_comm→ d0,pos_of_dvd_of_pos→ eY,cast_one→ fr,dvd_of_mem_primeFactorsList→ gc,lt_succ_iff→ h4,prod_primeFactorsList→ iu,le_of_mul_le_mul_left→ iJ,card_zmod→ jk,lt_irrefl→ jm,pow_le_pow_iff_right→ jo,gcd_pos_of_pos_left→ jH
open PowerSeries renaming X→ Ů,derivative→ İ,C→ zn,coeff→ â,derivative_C→ By,coeff_C_mul→ BC,coeff_zero_eq_constantCoeff_apply→ Gr,constantCoeff→ fm,coeff_one→ gd,rescale→ i2
open List renaming mem_cons_of_mem→ Ĝ,mem_cons_self→ zr,mem_filter→ zz,nodup_cons→ Ad,pairwise_cons→ AZ,mem_toFinset→ Ba,length_cons→ Eo,length_map→ Fj,length→ Ñ
open Polynomial renaming X→ Bg,C→ Bh,natDegree→ È,eval_mul→ bD,hasseDeriv→ ĵ,eval_C→ ir,degreeLTEquiv→ iO,eval_prod→ ji,eval_sub→ jp,eval_X→ jy,eval_add→ jz,expand_eval→ jA,natDegree_sum_le_of_forall_le→ jB,derivative_mul→ jE,eval_pow→ jF,natDegree_expand→ kP,natDegree_mul_le→ mZ,natDegree_finsetProd_X_sub_C_eq_card→ nl,eval_finsetSum→ nn,natDegree_pow_le_of_le→ nt,expand_ne_zero→ nu,mem_degreeLT→ nD,eval_map_apply→ nE,taylor_apply→ nF,degree_eq_natDegree→ nR
open _root_ renaming ZMod→ Γ,NeZero→ Φ,Fact→ Í,List→ ú,Field→ Ô,mul_le_mul_of_nonneg_left→ Ê,congrArg→ Ö,mul_le_mul_of_nonneg_right→ Ï,Fintype→ ä,Algebra→ Ģ,IsUnit→ é,Complex→ ø,if_pos→ Õ,if_neg→ Ý,norm_mul→ æ,pow_add→ ü,Squarefree→ Ð,mul_nonneg→ í,CommRing→ ō,nsmul_eq_mul→ ì,norm_nonneg→ ã,mul_comm→ ê,norm_sum_le→ å,lt_of_lt_of_le→ ĩ,mul_assoc→ ô,mul_ne_zero→ Ō,add_le_add→ û,Bool→ a1,div_le_iff₀→ Į,le_div_iff₀→ ÿ,pow_mul→ Ġ,mul_one→ Ŗ,CharP→ Ş,le_rfl→ ī,one_mul→ Ĩ,pow_succ→ ğ,pow_le_pow_left₀→ Ħ,map_mul→ za,DecidableEq→ Dc,FiniteDimensional→ Dd,mul_pow→ De,Multiset→ Df,pow_one→ ĥ,le_trans→ ó,div_pos→ Ŋ,mul_le_mul→ Dn,le_max_left→ Do,le_max_right→ Dp,div_eq_mul_inv→ zh,zero_add→ Dt,sq_nonneg→ k9,ConjRootClass→ Dv,one_ne_zero→ Dw,pow_ne_zero→ Dx,map_sum→ Dy,pow_pos→ ħ,decide_eq_true_eq→ DE,map_sub→ DF,mul_add→ DG,pow_zero→ DH,lt_trans→ DI,pow_le_pow_right₀→ DJ,abs_of_nonneg→ DL,div_le_div_of_nonneg_left→ DM,dvd_mul_right→ DN,div_nonneg→ DO,add_zero→ DP,smul_eq_mul→ DQ,le_of_not_gt→ DS,mul_le_one₀→ DT,div_le_div_iff₀→ DU,sub_zero→ DV,lt_of_le_of_lt→ DW,one_le_pow₀→ DX,pow_succ'→ DY,one_div→ DZ,add_comm→ Ea,AdjoinRoot→ Ec,true_and→ Eg,pow_two→ Eh,dvd_mul_left→ Ň,one_div_le_one_div_of_le→ Ej,div_le_div_of_nonneg_right→ Ek,ne_of_gt→ El,inv_le_comm₀→ Em,div_lt_div_iff₀→ En,Irreducible→ Es,map_zero→ Ew,sub_eq_zero→ Ex,IsSeparable→ Ey,norm_sub_le→ EC,abs_of_pos→ ED,tendsto_natCast_atTop_atTop→ EG,pow_nonneg→ EJ,div_le_div_iff_of_pos_right→ EM,inv_mul_cancel₀→ EN,div_lt_iff₀→ EP,dvd_mul_of_dvd_right→ EQ,zero_lt_one→ ER,sum_Ioo_inv_sq_le→ ET,sub_ne_zero→ EU,inv_ne_zero→ EV,map_natCast→ EW,div_pos_iff_of_pos_right→ Fo,pow_le_pow_of_le_one→ Fp,mul_lt_mul_of_pos_right→ Fw,iterateFrobenius_def→ FJ,add_le_add_right→ FR,harmonic_eq_sum_Icc→ FT,isLittleO_log_rpow_rpow_atTop→ Gc,tendsto_rpow_atTop→ Gd,mul_le_of_le_one_left→ Gl,tendsto_pow_atTop_atTop_of_one_lt→ GE,Real→ O,Nat→ W,Int→ Ξ,Complex→ Λ,Finset→ À,minpoly→ Ļ,harmonic→ ik,mul_pos→ jd,le_of_eq→ yQ,AddCommMonoid→ jf,dif_pos→ jn,abs_le→ jw,le_total→ jD,norm_pow→ kN,map_pow→ kO,add_assoc→ mi,abs_mul→ ni,min_le_left→ nk,norm_neg→ no,norm_add_le→ nw,and_assoc→ ny,mul_inv_rev→ nC,dvd_pow_self→ nK,max_eq_right→ nM,mul_lt_mul_of_pos_left→ nP,le_of_mul_le_mul_left→ nQ,iterateFrobeniusEquiv_def→ nS,gcd_mul_dvd_mul_gcd→ nV,dvd_mul_of_dvd_left→ nW,sq_sum_le_card_mul_sum_sq→ nZ,le_of_mul_le_mul_right→ oa,lt_of_mul_lt_mul_left→ oc
open Module renaming finrank→ į
open FiniteField renaming Extension→ Š,nonempty_algHom_of_finrank_dvd→ Gu,finrank_zmod_extension→ Gv,natCard_extension→ Gx
open Algebra renaming trace→ ş,algebraMap→ Ç,IsSeparable→ js
open Chebyshev renaming theta→ Dg,theta_eq_sum_primesLE_log→ EL,theta_le_log4_mul_x→ Fl
open AddChar renaming map_add_eq_mul→ Di,map_neg_eq_conj→ EH,sum_mulShift→ ja
open Fact renaming out→ Dk
open Complex renaming I→ Dl,norm_real→ DA,exp→ DC,norm_natCast→ EB,norm_conj→ EI,ofReal_sum→ Fi,mul_conj'→ Gi,ofReal_pow→ Gj,norm_exp_ofReal_mul_I→ GF,ofReal_inv→ cY,ofReal_natCast→ i7
open Function renaming Injective→ Dr,comp_apply→ EX,update→ ed,update_of_ne→ i6
open NeZero renaming ne→ ň,pos→ a2
open AdjoinRoot renaming root→ DK
open Multiset renaming induction_on→ DR,map_map→ Et,toFinsupp→ EY,map_cons→ FF,mem_map→ j1,mem_toFinset→ j2
open Subtype renaming ext→ Eb
open ConjRootClass renaming mk→ Ed,minpoly_injective→ Gt
open Prod renaming ext→ Ee
open Set renaming InjOn→ Ef
open Derivation renaming leibniz→ Er
open UniqueFactorizationMonoid renaming normalizedFactors→ Eu
open IntermediateField.AdjoinSimple renaming gen→ Ez
open ArithmeticFunction renaming cardFactors→ EE
open IsUnit renaming of_mul_eq_one→ Fa
open Finsupp renaming weight_apply→ FB,single→ FD,toMultiset_toFinsupp→ Gp
open Equiv renaming ofBijective→ FC
open IsAlgClosed renaming splits→ FH
open Int renaming cast_natCast→ Gm,cast_sub→ j0
open Filter renaming atTop→ bg,eventually_ge_atTop→ ĝ,tendsto_pow_atTop→ nj
open Fin renaming val→ á
open Rat renaming cast_natCast→ ex,cast_inv→ fz
open And renaming intro→ eB
abbrev Ą:=À W
abbrev ć:=ú W
abbrev Ā (k:W):=Fin k→ W
abbrev Ă (p:W):=Γ p→ Γ p
open scoped BigOperators ComplexConjugate Classical
open Finset renaming filter→ ŋ
open Polynomial renaming rootMultiplicity→ Ż
open Nat renaming choose→ ź
open Finset renaming erase→ Ź
open Finset renaming Nonempty→ Ű
open Polynomial renaming eval→ ű
open Finset renaming image→ i4
noncomputable section
namespace Ĉ
open Finset Filter Real
lemma vH (n:W)(d:1≤ n):Dg (n:O)-Dg ((n-1:W):O)=if (Ψ n) then Δ (n:O) else 0:=by
 rw[EL,EL];have a:n.primesLE=(if (Ψ n) then {n} else ∅)∪(n-1).primesLE:=by
  ext p
  split_ifs with c
  ·simp only[zJ,zS,AQ]
   grind
  ·simp only[zJ,zS,Bl,false_or]
   grind
 rw[a]
 split_ifs with c
 ·have b:n∉(n-1).primesLE:=by simp only[zJ];omega
  grind
 ·simp
lemma vn (f g:W→ O)(a b)(d:a≤ b):∑n∈Â a b,(f n-f (n-1))*g n=f b*g b-f a*g a+∑n∈Ø a b,f n*(g n-g (n+1)):=by induction b,d using Au with
 | base=>simp
 | succ m hm ih=>rw[Finset.sum_Ioc_succ_top hm,ih,Fk hm];grind
lemma vl (f:W→ O)(a b)(c:a≤ b):∑n∈Ø a b,(f (n+1)-f n)=f b-f a:=by induction b,c using Au with
 | base=>simp
 | succ m hm ih=>rw[Fk hm,ih];ring
lemma vm (f:W→ O)(a b)(c:a≤ b):∑n∈Ø a b,(f n-f (n+1))=f a-f b:=by induction b,c using Au with
 | base=>simp
 | succ m hm ih=>rw[Fk hm,ih];ring
lemma sA (n:W)(i:2≤ n):1/(((n:O)+1)*Δ (n:O))≤2*(Δ (Δ ((n:O)+1))-Δ (Δ (n:O))):=by
 have f:(0:O)<n:=mod_cast (by omega:0<n)
 have b:(0:O)<(n:O)+1:=by positivity
 have e:0<Δ (n:O):=zy (mod_cast (by omega:1<n))
 have c:0<Δ ((n:O)+1):=zy (by grind)
 have g:1/((n:O)+1)≤ Δ ((n:O)+1)-Δ (n:O):=by
  rw[← zW b.ne' f.ne']
  have h:=AR (Ŋ b f)
  have a:1-(((n:O)+1)/(n:O))⁻¹=1/((n:O)+1):=by field_simp;ring
  linarith
 have m:(Δ ((n:O)+1)-Δ (n:O))/Δ ((n:O)+1)≤ Δ (Δ ((n:O)+1))-Δ (Δ (n:O)):=by
  rw[← zW c.ne' e.ne']
  have h:=AR (Ŋ c e)
  have a:1-(Δ ((n:O)+1)/Δ (n:O))⁻¹=(Δ ((n:O)+1)-Δ (n:O))/Δ ((n:O)+1):=by field_simp
  linarith
 have k:Δ ((n:O)+1)≤2*Δ (n:O):=by
  have d:((n:O)+1)≤(n:O)^2:=by
   have:n+1≤ n*n:=by nlinarith
   exact_mod_cast(by simpa[sq] using this)
  calc Δ ((n:O)+1)≤ Δ ((n:O)^2):=Ú b d
   _=2*Δ (n:O):=by rw[zT];norm_num
 let l:1/(((n:O)+1)*Δ ((n:O)+1))≤(Δ ((n:O)+1)-Δ (n:O))/Δ ((n:O)+1):=by rw[← div_div,EM c];exact g
 let j:1/(((n:O)+1)*Δ (n:O))≤2*(1/(((n:O)+1)*Δ ((n:O)+1))):=by rw[mul_one_div,DU (by positivity) (by positivity)];nlinarith
 linarith
lemma vt (a b:W)(P:2≤ a)(c:a≤ b):∑p∈(ŋ Ψ (Â a b)),(1/(p:O))≤3*Δ (Δ (b:O)/Δ (a:O))+3/Δ (a:O):=by
 let r:(0:O)<a:=mod_cast (by omega:0<a)
 let E:(0:O)<b:=mod_cast (by omega:0<b)
 let f:0<Δ (a:O):=zy (mod_cast (by omega:1<a));let v:0<Δ (b:O):=zy (mod_cast (by omega:1<b));let s:∑p∈(ŋ Ψ (Â a b)),(1/(p:O))=∑n∈Â a b,(Dg (n:O)-Dg ((n-1:W):O))*(1/((n:O)*Δ (n:O))):=by
  rw[ð];refine Á rfl λ n ε↦?_;let d:2≤ n:=by have:=(à.1 ε).1;omega
  let l:Δ (n:O)≠0:=(zy (mod_cast (by omega:1<n))).ne';rw[vH n (by omega)];split_ifs with ζ
  ·field_simp
  ·simp
 rw[s,vn (λ n↦Dg (n:O)) (λ n↦1/((n:O)*Δ (n:O))) a b c];let o:Δ 4<3/2:=by
  let t:Δ 2<0.7:=by linarith[Aj]
  let x:Δ (4:O)=2*Δ 2:=by rw[show (4:O)=2^2 by norm_num,zT];norm_num
  linarith
 let z:0<Δ 4:=zy (by norm_num);let C:0≤ Dg (a:O):=by rw[EL];exact Finset.sum_nonneg λ p ζ↦m4 p
 let g:Dg (b:O)*(1/((b:O)*Δ (b:O)))≤ Δ 4/Δ (a:O):=by
  let k:=Fl (show (0:O)≤ b by positivity);let t:Dg (b:O)*(1/((b:O)*Δ (b:O)))≤(Δ 4*b)*(1/((b:O)*Δ (b:O))):=Ï k (by positivity);let N:(Δ 4*b)*(1/((b:O)*Δ (b:O)))=Δ 4/Δ (b:O):=by field_simp
  let x:Δ 4/Δ (b:O)≤ Δ 4/Δ (a:O):=DM z.le f (Ú r (mod_cast c))
  linarith
 let y:0≤ Dg (a:O)*(1/((a:O)*Δ (a:O))):=by positivity
 let e:∑n∈Ø a b,Dg (n:O)*(1/((n:O)*Δ (n:O)) - 1/(((n+1:W):O)*Δ ((n+1:W):O)))≤ Δ 4*(2*Δ (Δ (b:O)/Δ (a:O))+1/Δ (a:O)):=by
  let u:∀n∈Ø a b,Dg (n:O)*(1/((n:O)*Δ (n:O)) - 1/(((n+1:W):O)*Δ ((n+1:W):O)))≤ Δ 4*(2*(Δ (Δ ((n+1:W):O))-Δ (Δ (n:O)))+(1/Δ (n:O)-1/Δ ((n+1:W):O))):=by
   intro n ε;let d:2≤ n:=by have:=(Aw.1 ε).1;omega
   let q:(0:O)<n:=mod_cast (by omega:0<n)
   let l:0<Δ (n:O):=zy (mod_cast (by omega:1<n));let F:0<Δ ((n:O)+1):=zy (by grind);let w:0≤1/((n:O)*Δ (n:O)) - 1/(((n+1:W):O)*Δ ((n+1:W):O)):=by push_cast;let h:(n:O)*Δ (n:O)≤((n:O)+1)*Δ ((n:O)+1):=Dn (by linarith) (Ú q (by linarith)) l.le (by positivity);exact sub_nonneg.2 (Ej (by positivity) h)
   let i:=Fl (show (0:O)≤ n by positivity);let k:=Ï i w;let L:(n:O)*(1/((n:O)*Δ (n:O)) - 1/(((n:O)+1)*Δ ((n:O)+1)))≤1/(((n:O)+1)*Δ (n:O))+(1/Δ (n:O)-1/Δ ((n:O)+1)):=by
    let j:(n:O)*(1/((n:O)*Δ (n:O)) - 1/(((n:O)+1)*Δ ((n:O)+1)))=1/(((n:O)+1)*Δ (n:O))+((n:O)/((n:O)+1))*(1/Δ (n:O)-1/Δ ((n:O)+1)):=by field_simp;ring
    rw[j];let Q:0≤1/Δ (n:O)-1/Δ ((n:O)+1):=sub_nonneg.2 (Ej l (Ú q (by linarith)));let H:(n:O)/((n:O)+1)≤1:=(div_le_one (by grind)).2 (by linarith);nlinarith
   let A:=sA n d
   push_cast at k ⊢
   nlinarith
  calc∑n∈Ø a b,Dg (n:O)*(1/((n:O)*Δ (n:O)) - 1/(((n+1:W):O)*Δ ((n+1:W):O))) ≤∑n∈Ø a b,Δ 4*(2*(Δ (Δ ((n+1:W):O))-Δ (Δ (n:O)))+(1/Δ (n:O)-1/Δ ((n+1:W):O))):=Å u
   _=Δ 4*(2*∑n∈Ø a b,(Δ (Δ ((n+1:W):O))-Δ (Δ (n:O)))+∑n∈Ø a b,(1/Δ (n:O)-1/Δ ((n+1:W):O))):=by rw[← Ë,ł,← Ë]
   _=Δ 4*(2*(Δ (Δ (b:O))-Δ (Δ (a:O)))+(1/Δ (a:O)-1/Δ (b:O))):=by rw[vl (λ n↦Δ (Δ (n:O))) a b c,vm (λ n↦1/Δ (n:O)) a b c]
   _≤ Δ 4*(2*Δ (Δ (b:O)/Δ (a:O))+1/Δ (a:O)):=by
    rw[zW v.ne' f.ne'];let B:0≤1/Δ (b:O):=by positivity
    nlinarith
 let G:0≤ Δ (Δ (b:O)/Δ (a:O)):=Fm ((one_le_div f).2 (Ú r (mod_cast c)));let D:0≤1/Δ (a:O):=by positivity
 let m:=(ó g (Ek o.le f.le));let K:=(ó e (Ï o.le (by positivity)));let M:(3/2:O)/Δ (a:O)+(3/2:O)*(1/Δ (a:O))=3/Δ (a:O):=by ring
 linarith
lemma jI {t:O}(c:0≤ t)(d:t≤1/2):(1-t)⁻¹≤ Ì (2*t):=by
 let b:0<1-t:=by linarith
 rw[inv_le_iff_one_le_mul₀' b]
 let a:=Real.sum_le_exp_of_nonneg (show 0≤2*t by linarith) 3
 simp[Aa,AU,DH,ĥ] at a
 nlinarith
lemma uj (k a b:W)(y:1≤ k)(z:2*k<a)(d:a≤ b)(g:(1000:O)*k≤ Δ (a:O))(S:Ą)(j:S⊆(ŋ Ψ (Â a b))):∏p∈S,(1-(k:O)/(p:O))⁻¹≤(101/100:O)*(Δ (b:O)/Δ (a:O))^(6*k):=by
 let f:0<Δ (a:O):=by
   have:(0:O)<1000*k:=by positivity
   linarith
 let l:∀p∈S,(k:O)/(p:O)≤1/2:=by
   intro p e
   let n:=(à.1 (Θ.1 (j e)).1).1
   let s:(0:O)<p:=mod_cast (by omega:0<p)
   rw[DU s (by norm_num)]
   exact_mod_cast(show k*2≤1*p by omega)
 let u:∏p∈S,(1-(k:O)/(p:O))⁻¹≤∏p∈S,Ì (2*((k:O)/(p:O))):=by
   refine AV (λ p e↦?_) (λ p e↦?_)
   · let r:=l p e
     let c:0<1-(k:O)/(p:O):=by linarith
     exact inv_nonneg.2 c.le
   · exact jI (by positivity) (l p e)
 let o:∏p∈S,Ì (2*((k:O)/(p:O)))=Ì (2*(k:O)*∑p∈S,(1/(p:O))):=by rw[← Real.exp_sum,Ë];exact Ö Ì (Á rfl λ p _↦by ring)
 let A:=(Δ (b:O)/Δ (a:O))
 let v:=vt a b (by omega) d
 let x:2*(k:O)*(3*Δ A+3/Δ (a:O))≤(6*k:W)*Δ A+(6/1000:O):=by
   let m:6*(k:O)/Δ (a:O)≤6/1000:=by rw[DU f (by norm_num)];linarith
   let i:2*(k:O)*(3*Δ A+3/Δ (a:O))=(6*k:W)*Δ A+6*(k:O)/Δ (a:O):=by push_cast;ring
   linarith
 let q:Ì (6/1000:O)≤101/100:=by let h:=Bm (show |(6/1000:O)|≤1 by norm_num) (show 0<2 by norm_num);simp[Aa,AU,DH,ĥ] at h;norm_num[jw] at h;linarith
 calc∏p∈S,(1-(k:O)/(p:O))⁻¹ ≤ Ì (2*(k:O)*∑p∈S,(1/(p:O))):=u.trans_eq o
   _≤ Ì ((6*k:W)*Δ A+(6/1000:O)):=by apply Ak.2;have:2*(k:O)*∑p∈S,(1/(p:O))≤2*(k:O)*(3*Δ A+3/Δ (a:O)):=Ê (ó (Fn j (λ p _ _↦by positivity)) v) (by positivity);linarith
   _=Ì (6/1000:O)*A^(6*k):=by rw[Ac,ê,Bn,AW (Ŋ (ĩ f (Ú (mod_cast (by omega:0<a)) (mod_cast d))) f)]
   _≤(101/100:O)*A^(6*k):=Ï q (by positivity)
def ab (a:a1)(Z:O)(D:O):ć→(W→ O)→ O
 | [],f=>f 1
 | p::ps,f=>match a with
  | false=>ab false Z D ps f-ab true Z (D/(p:O)) ps (λ d=>f (p*d))
  | true=>if (p:O)^(Z+2)≤ D then ab true Z D ps f-ab false Z (D/(p:O)) ps (λ d=>f (p*d)) else ab true Z D ps f
def bx (a:a1)(Z:O)(D:O):ć→(W→ O)→ O
 | [],f=>f 1
 | p::ps,f=>match a with
  | false=>bx false Z D ps f+bx true Z (D/(p:O)) ps (λ d=>f (p*d))
  | true=>if (p:O)^(Z+2)≤ D then bx true Z D ps f+bx false Z (D/(p:O)) ps (λ d=>f (p*d)) else bx true Z D ps f
lemma gB (a)(Z D)(b)(f g:W→ O):ab a Z D b (λ d↦f d+g d)=ab a Z D b f+ab a Z D b g:=by induction b generalizing a D f g with
 | nil=>simp[ab]
 | cons p b ih=>
  cases a<;>simp[ab]
  · grind
  · grind
lemma eN (a)(Z D c)(b)(f:W→ O):ab a Z D b (λ d↦c*f d)=c*ab a Z D b f:=by induction b generalizing a D f with
 | nil=>simp[ab]
 | cons p b ih=>
  cases a<;>simp[ab]
  · grind
  · grind
lemma kw (a)(Z D)(b):ab a Z D b (λ _↦0)=0:=by have:=eN a Z D 0 b (λ _↦0);simpa using this
lemma gH (a)(Z D)(b)(f:W→ O):
 |ab a Z D b f|≤ bx a Z D b (λ d=>|f d|):=by induction b generalizing a D f with
 | nil=>simp[ab,bx]
 | cons p b ih=>
  cases a<;>simp[ab,bx]
  · grind
  · grind
lemma ku (Z:O)(b:ć)(a:W→ Prop):let c:=λ d↦if∀q∈Ò d,a q then 1 else 0
 (∀p∈b,Ψ p)→ b.Nodup→(∀D:O,(if∀p∈b,¬ a p then (1:O) else 0)≤ ab true Z D b c)∧(∀D:O,ab false Z D b c≤(if∀p∈b,¬ a p then (1:O) else 0)):=by intro c ι ε;induction b with
 | nil=>constructor<;>intro D<;>simp only[ab,c,Nat.primeFactors_one,Bl,List.not_mem_nil,IsEmpty.forall_iff,forall_const,↓reduceIte,le_refl]
 | cons p b ih=>
  let k:=ι p (zr ..);let m:=λ q ζ↦ι q (Ĝ p ζ);have ⟨δ,γ⟩:=Ad.1 ε;let ⟨α,β⟩:=ih m γ;let t:∀(x:a1)(D:O),ab x Z D b (λ d↦c (p*d))=if a p then ab x Z D b c else 0:=by
   intro x D;let o:∀(v:a1)(D':O)(qs:ć)(f₁ f₂:W→ O),(∀d,(∀q∈Ò d,q∈qs)→ d≠0→ f₁ d=f₂ d)→(∀q∈qs,Ψ q)→ ab v Z D' qs f₁=ab v Z D' qs f₂:=by intro v D' qs;induction qs generalizing v D' with
    | nil=>
     intro f₁ f₂ h _;simp only[ab];exact h 1 (by simp) Dw
    | cons q qs ihq=>
     intro f₁ f₂ h ζ;let l:=ζ q (zr ..);let f:=λ r z↦ζ r (Ĝ q z);let n:∀d,(∀r∈Ò d,r∈qs)→ d≠0→ f₁ d=f₂ d:=λ d η y↦h d (λ r z↦Ĝ q (η r z)) y;let s:∀d,(∀r∈Ò d,r∈qs)→ d≠0→ f₁ (q*d)=f₂ (q*d):=by
      intro d η y;apply h (q*d) _ (Ō l.ne_zero y);intro r z;rw[AE l.ne_zero y,zS] at z;rcases z with z | z
      ·have:r=q:=by have:=þ.1 z;exact(AX this.1 l).1 this.2.1
       subst this;exact zr ..
      ·exact Ĝ q (η r z)
     cases v<;>simp only[ab]
     ·rw[ihq false D' f₁ f₂ n f,ihq true (D'/q) _ _ s f]
     ·split_ifs
      ·rw[ihq true D' f₁ f₂ n f,ihq false (D'/q) _ _ s f]
      ·exact ihq true D' f₁ f₂ n f
   split_ifs with w
   ·apply o x D b _ _ _ m;intro d _ y;simp only[c,AE k.ne_zero y,zS];let j:(∀q,q∈Ò p∨q∈Ò d→ a q)↔(∀q∈Ò d,a q):=by
     constructor
     ·grind
     ·rintro h q (ζ | ζ)
      ·have:q=p:=by have:=þ.1 ζ;exact(AX this.1 k).1 this.2.1
       subst this;exact w
      ·exact h q ζ
    rw[if_congr j rfl rfl]
   ·rw[← kw x Z D b];apply o x D b _ _ _ m;intro d _ y;simp only[c];rw[Ý];intro h;exact w (h p (þ.2 ⟨k,DN p d,Ō k.ne_zero y⟩))
  constructor
  ·intro D;simp only[ab,t];by_cases w:a p
   ·let i:(if∀q∈p::b,¬ a q then (1:O) else 0)=0:=by grind
    rw[i,Õ w];split_ifs
    ·linarith[α D,β (D/p)]
    ·let u:(0:O)≤ if∀q∈b,¬ a q then 1 else 0:=by grind
     linarith[α D]
   ·let e:(∀q∈p::b,¬ a q)↔(∀q∈b,¬ a q):=by simp[w]
    rw[Ý w,if_congr e rfl rfl];by_cases θ:(p:O)^(Z+2)≤ D
    ·rw[Õ θ,DV];exact α D
    ·rw[Ý θ];exact α D
  ·intro D;simp only[ab,t];by_cases w:a p
   ·let g:(if∀q∈p::b,¬ a q then (1:O) else 0)=0:=by grind
    rw[g,Õ w];linarith[β D,α (D/p)]
   ·let e:(∀q∈p::b,¬ a q)↔(∀q∈b,¬ a q):=by simp[w]
    rw[Ý w,DV,if_congr e rfl rfl];exact β D
def ā (k:W)(a:ć):O:=(a.map (λ p↦1-(k:O)/(p:O))).prod
def Ę (k:W)(d:W):O:=∏p∈Ò d,(k:O)/(p:O)
lemma gy (k):ā k []=1:=rfl
lemma dL (k p)(a):ā k (p::a)=(1-(k:O)/(p:O))*ā k a:=rfl
lemma ui (k)(a b):ā k (a++b)=ā k a*ā k b:=by simp[ā]
lemma ő (k:W)(a:ć)(h:∀p∈a,2*k<p):0<ā k a:=by induction a with
 | nil=>simp[ā]
 | cons p a ih=>
  rw[dL]
  let d:=h p (zr ..)
  let b:(0:O)<p:=mod_cast (by omega:0<p)
  let c:0<1-(k:O)/(p:O):=by rw[sub_pos,div_lt_one b];exact_mod_cast(by omega:k<p)
  exact jd c (ih λ q e↦h q (Ĝ p e))
lemma dM (k)(a:ć)(b:a.Nodup):ā k a=∏p∈a.toFinset,(1-(k:O)/(p:O)):=by induction a with
 | nil=>simp[ā]
 | cons p a ih=>let ⟨d,c⟩:=Ad.1 b;rw[dL,List.toFinset_cons,AY (by simpa using d),ih c]
lemma uY (a)(Z D)(b)(c e:W→ O)(h:∀d,(∀q∈Ò d,q∈b)→ d≠0→ c d=e d)(j:∀q∈b,Ψ q):ab a Z D b c=ab a Z D b e:=by induction b generalizing a D c e with
 | nil=>
  simp[ab];exact h 1 (by simp) Dw
 | cons q b ih=>
  let g:=j q (zr ..);let f:=λ r l↦j r (Ĝ q l);let i:∀d,(∀r∈Ò d,r∈b)→ d≠0→ c d=e d:=λ d n m↦h d (λ r l↦Ĝ q (n r l)) m;let k:∀d,(∀r∈Ò d,r∈b)→ d≠0→ c (q*d)=e (q*d):=by
   intro d n m;apply h (q*d) _ (Ō g.ne_zero m);intro r l;rw[AE g.ne_zero m,zS] at l;rcases l with l | l
   ·have:r=q:=by have:=þ.1 l;exact(AX this.1 g).1 this.2.1
    subst this;exact zr ..
   ·exact Ĝ q (n r l)
  cases a<;>simp[ab]
  ·rw[ih false D c e i f,ih true (D/q) _ _ k f]
  ·split_ifs
   ·rw[ih true D c e i f,ih false (D/q) _ _ k f]
   ·exact ih true D c e i f
lemma kv (k)(a)(Z D)(p:W)(c)(f:p.Prime)(e:∀q∈c,q.Prime)(b:p∉c):ab a Z D c (λ d↦Ę k (p*d))=((k:O)/(p:O))*ab a Z D c (Ę k):=by rw[← eN];apply uY a Z D c _ _ _ e;intro d h g;simp[Ę];rw[AE f.ne_zero g,f.primeFactors];grind
def Ľ (k:W):ć→(W→ O)→ O
 | [],_=>0
 | p::qs,F=>Ľ k qs F+((k:O)/(p:O))*ā k qs*F p
lemma gE (k)(b a)(F:W→ O)(M)(d:∀p∈b++a,2*k<p)(h:∀p∈b,F p≤ M):Ľ k (b++a) F≤ Ľ k a F+(ā k a-ā k (b++a))*M:=by induction b with
 | nil=>simp
 | cons p qs ih=>
  let A:=(qs++a)
  let c:=λ q e↦d q (Ĝ p e)
  let j:=ih c (λ q e↦h q (Ĝ p e))
  let m:ā k A-ā k (p::A)=((k:O)/(p:O))*ā k A:=by rw[dL];ring
  let g:((k:O)/(p:O))*ā k A*F p≤(ā k A-ā k (p::A))*M:=by rw[m];exact Ê (h p (zr ..)) (í (by positivity) (ő k A c).le)
  simp[List.cons_append,Ľ]
  linarith
lemma lu (k)(Z D)(a:ć)(F:W→ O)(d:∀p∈a,Ψ p)(b:a.Nodup)(e:∀(j:ć)(p:W)(f:ć),a=j++p::f→(if (p:O)^(Z+2)≤ D then ā k f-ab false Z (D/(p:O)) f (Ę k) else ā k f)≤ ā k f*F p):ab true Z D a (Ę k)-ā k a≤ Ľ k a F:=by induction a with
 | nil=>simp[ab,ā,Ę,Ľ]
 | cons p f ih=>
  let c:=λ q n↦d q (Ĝ p n)
  let ⟨t,s⟩:=Ad.1 b
  let g:=ih c s (λ j r m l↦e (p::j) r m (by simp[l]))
  let h:=e [] p f rfl
  simp[ab,dL,Ľ]
  rw[kv k false Z (D/(p:O)) p f (d p (zr ..)) c t]
  let i:0≤(k:O)/(p:O):=by positivity
  split_ifs at h ⊢
  ·nlinarith
  ·nlinarith
lemma ls (k)(Z D)(a:ć)(F:W→ O)(d:∀p∈a,Ψ p)(b:a.Nodup)(e:∀(j:ć)(p:W)(f:ć),a=j++p::f→ ab true Z (D/(p:O)) f (Ę k)-ā k f≤ ā k f*F p):ā k a-ab false Z D a (Ę k)≤ Ľ k a F:=by induction a with
 | nil=>simp[ab,ā,Ę,Ľ]
 | cons p f ih=>
  let c:=λ q n↦d q (Ĝ p n)
  let ⟨t,s⟩:=Ad.1 b
  let g:=ih c s (λ j r m l↦e (p::j) r m (by simp[l]))
  let h:=e [] p f rfl
  simp[ab,dL,Ľ]
  rw[kv k true Z (D/(p:O)) p f (d p (zr ..)) c t]
  let i:0≤(k:O)/(p:O):=by positivity
  nlinarith
lemma gi (a:ć)(e:a.Pairwise (·> ·))(y):a=a.filter (λ p:W↦decide (y<(p:O)))++a.filter (λ p:W↦decide (¬ (y<(p:O)))):=by induction a with
 | nil=>simp
 | cons p qs ih=>
  let ⟨h,i⟩:=AZ.1 e
  by_cases f:y<(p:O)
  · grind
  ·let b:qs.filter (λ q:W↦decide (y<(q:O)))= []:=by rw[List.filter_eq_nil_iff];intro q g;let d:(q:O)<(p:O):=mod_cast h q g;simp only[DE,not_lt];linarith
   let c:qs.filter (λ q:W↦decide (¬ (y<(q:O))))=qs:=by grind
   simp only[List.filter_cons,decide_eq_false f,decide_eq_true f,Bool.false_eq_true,↓reduceIte,b,c,List.nil_append]
lemma dh {a:ć}(h:a.Pairwise (·> ·)):a.Nodup:=h.imp λ b↦El b
lemma eJ (k w:W)(S:1≤ k)(θ:2*k<w)(K:(1000:O)*k≤ Δ (w:O))(c g:ć)(s:c.Nodup)(a b:O)(f:(w:O)≤ a)(e:a≤ b)(i:∀p∈c,Ψ p∧a<(p:O)∧(p:O)≤ b)(r:∀p∈g,2*k<p):ā k g≤(102/100:O)*(Δ b/Δ a)^(6*k)*ā k (c++g):=by
 let L:=Nat.le_floor f;let H:2*k< ⌊a⌋₊:=by omega
 let G:=Nat.floor_mono e;let A:(1000:O)*k≤ Δ (⌊a⌋₊:O):=(ó K (Ú (mod_cast (by omega:0<w)) (mod_cast L)));let l:c.toFinset⊆(ŋ Ψ (Â ⌊a⌋₊ ⌊b⌋₊)):=by
  intro p ε
  let ⟨α,γ,β⟩:=i p (Ba.1 ε)
  refine Θ.2 ⟨à.2 ⟨?_,?_⟩,α⟩
  ·exact(Nat.floor_lt' α.ne_zero).2 γ
  ·exact Nat.le_floor β
 let Z:=uj k ⌊a⌋₊ ⌊b⌋₊ S H G A c.toFinset l;let m:(0:O)< ⌊a⌋₊:=mod_cast (by omega:0< ⌊a⌋₊)
 let j:(0:O)<a:=ĩ (mod_cast (by omega:0<w)) f;let F:=ĩ j e;let n:0<Δ (⌊a⌋₊:O):=by
  have:(0:O)<1000*k:=by positivity
  linarith
 let B:=ĩ n (Ú m (Nat.floor_le j.le));let V:=Ú (mod_cast (by omega:0< ⌊b⌋₊)) (Nat.floor_le F.le);let U:Δ a/Δ (⌊a⌋₊:O)≤1+1/((1000:O)*k):=by
  let X:Δ a-Δ (⌊a⌋₊:O)≤1:=by
   rw[← zW j.ne' m.ne'];let d:a/(⌊a⌋₊:O)≤2:=by
    rw[Į m];let N:=Nat.lt_floor_add_one a;let q:(1:O)≤(⌊a⌋₊:O):=mod_cast (by omega:1≤⌊a⌋₊)
    linarith
   let D:Δ 2≤1:=by linarith[Aj]
   exact(ó (Ú (Ŋ j m) d) D)
  rw[Į n];let q:=(one_le_div (by positivity)).2 A;let C:Δ (⌊a⌋₊:O)*(1+1/((1000:O)*k))=Δ (⌊a⌋₊:O)+Δ (⌊a⌋₊:O)/((1000:O)*k):=by ring
  linarith
 let P:(Δ a/Δ (⌊a⌋₊:O))^(6*k)≤102/101:=by
  let q:Δ a/Δ (⌊a⌋₊:O)≤ Ì (1/((1000:O)*k)):=(ó U (by linarith[Real.add_one_le_exp (1/((1000:O)*k))]));let C:=Ħ (by positivity) q (6*k);let J:(Ì (1/((1000:O)*k)))^(6*k)=Ì (6/1000:O):=by
   rw[← Bn];congr 1;let R:(k:O)≠0:=by positivity
   push_cast
   field_simp
  let η:Ì (6/1000:O)≤102/101:=by let h:=Bm (show |(6/1000:O)|≤1 by norm_num) (show 0<2 by norm_num);simp[Aa,AU,DH,ĥ] at h;norm_num[jw] at h;linarith
  linarith
 let Y:(Δ (⌊b⌋₊:O)/Δ (⌊a⌋₊:O))^(6*k)≤(102/101:O)*(Δ b/Δ a)^(6*k):=by
  let M:Δ (⌊b⌋₊:O)/Δ (⌊a⌋₊:O)≤(Δ a/Δ (⌊a⌋₊:O))*(Δ b/Δ a):=by
   let o:(Δ a/Δ (⌊a⌋₊:O))*(Δ b/Δ a)=Δ b/Δ (⌊a⌋₊:O):=by field_simp
   rw[o]
   exact Ek V n.le
  calc (Δ (⌊b⌋₊:O)/Δ (⌊a⌋₊:O))^(6*k) ≤((Δ a/Δ (⌊a⌋₊:O))*(Δ b/Δ a))^(6*k):=Ħ (DO (m4 _) n.le) M (6*k)
   _=(Δ a/Δ (⌊a⌋₊:O))^(6*k)*(Δ b/Δ a)^(6*k):=De _ _ _
   _≤(102/101:O)*(Δ b/Δ a)^(6*k):=by let ζ:=ĩ B (Ú j e);exact Ï P (by positivity)
 let Q:∀p∈c,2*k<p:=by intro p ε;let d:=DW f (i p ε).2.1;let u:w<p:=mod_cast d;omega
 let x:=ő k c Q;let T:=ő k g r;let z:(ā k c)⁻¹=∏p∈c.toFinset,(1-(k:O)/(p:O))⁻¹:=by rw[dM k c s,Finset.prod_inv_distrib]
 let E:(ā k c)⁻¹≤(102/100:O)*(Δ b/Δ a)^(6*k):=by grind
 rw[ui];let v:=Ï E (jd x T).le;let y:(ā k c)⁻¹*(ā k c*ā k g)=ā k g:=by rw[← ô,EN x.ne',Ĩ]
 linarith
def Z (J s:O):O:=Ì ((J+2-s)/2)
lemma gr (J){s₁ a:O}(h:s₁≤ a):Z J a≤ Z J s₁:=Ak.2 (by linarith)
lemma vk (k w:W)(hk:12≤ k)(hw:2*k< w)(bk:(1000:O)*k≤ Δ (w:O))(z D:O)(U:(w:O)< z)(R:(400:O)*(k:O)^2≤ Δ D/Δ z)(m j:W)(hj:1≤ j)(X:Δ z*(1/2:O)^(j+m)≤ Δ (w:O))(c:ć)(S:c.Pairwise (·>·))(e:∀q∈c,Ψ q∧w< q∧(q:O)≤ z^((1/2:O)^j)):let β:O:=(400:O)*(k:O)^2;let s:O:=Δ D/Δ z
 Ľ k c (λ p↦Z β (Δ D/Δ (p:O)-1))≤ ā k c*(1/10:O)*Z β s*Ì (-(((2:O)^j-1)*(s/4))):=by
 intro β s;have L:0< Δ (w:O):=by
  have:(0:O)<1000*k:=by positivity
  linarith
 have x:(0:O)< w:=mod_cast (by omega:0< w)
 have C:=DI x U;have bD:=ĩ L (Ú x U.le);have bI:=by have φ:=ĩ (by positivity) R;exact(Fo bD).1 φ
 induction m generalizing j c with
 | zero=>
  have B:c=[]:=by cases c with
   | nil=>rfl
   | cons q rs=>
    exfalso;obtain⟨_,hqw,hqz⟩:=e q (zr ..);have E:Δ (w:O)< Δ (q:O):=Bo x (mod_cast hqw);have v:=Ú (mod_cast (by omega:0< q)) hqz;rw[zL C] at v;simp only[Nat.add_zero] at X;linarith
  subst B
  simp only[Ľ,gy,Ĩ]
  dsimp only[Z]
  positivity
 | succ f ih=>
  let y:O:=z^((1/2:O)^(j+1));let i:=c.filter (λ p:W↦decide (y<(p:O)));let d:=c.filter (λ p:W↦decide (¬ (y<(p:O))));have H:=gi c S y;have υ:i.Nodup:=(dh S).filter _;have ν:d.Pairwise (·>·):=S.filter _;have η:∀q∈d,Ψ q∧w< q∧(q:O)≤ z^((1/2:O)^(j+1)):=by intro q ζ;obtain⟨hqm,hqf⟩:=zz.1 ζ;obtain⟨ο,hqw,_⟩:=e q hqm;simp[DE,not_lt] at hqf;exact⟨ο,hqw,hqf⟩
  let P:=ih (j+1) (by omega) (by simpa[Nat.add_assoc,Nat.add_comm 1 f] using X) d ν η;let K:∀q∈c,2*k< q:=λ q ζ↦by have:=(e q ζ).2.1;omega
  let V:∀q∈d,2*k< q:=λ q ζ↦by have:=(η q ζ).2.1;omega
  let J:=(2:O);let σ:∀p∈i,Z β (Δ D/Δ (p:O)-1)≤ Z β (J^j*s-1):=by
   intro p hp;let ⟨α,_⟩:=zz.1 hp;let ⟨_,δ,γ⟩:=e p α;let bC:0< Δ (p:O):=ĩ L (Ú x (mod_cast δ.le));let dC:=by calc Δ (p:O)≤ Δ (z^((1/2:O)^j)):=Ú (mod_cast (by omega:0< p)) γ
     _=(1/2:O)^j*Δ z:=zL C _
   apply gr;let ι:J^j*s≤ Δ D/Δ (p:O):=by
    rw[ÿ bC];let l:J^j*(Δ D/Δ z)*((1/2:O)^j*Δ z)=Δ D:=by
     let v:J^j*(1/2:O)^j=1:=by rw[← De];norm_num
     calc J^j*(Δ D/Δ z)*((1/2:O)^j*Δ z)=(J^j*(1/2:O)^j)*((Δ D/Δ z)*Δ z):=by ring
      _=1*Δ D:=by rw[v,div_mul_cancel₀ _ bD.ne']
      _=Δ D:=Ĩ _
    calc J^j*(Δ D/Δ z)*Δ (p:O) ≤ J^j*(Δ D/Δ z)*((1/2:O)^j*Δ z):=Ê dC (by positivity)
     _=Δ D:=l
   linarith
  let eE:Ľ k c (λ p↦Z β (Δ D/Δ (p:O)-1))≤ Ľ k d (λ p↦Z β (Δ D/Δ (p:O)-1))+(ā k d-ā k c)*Z β (J^j*s-1):=by
   conv_lhs=>rw[H]
   conv_rhs=>rw[H]
   exact gE k i d _ _ (H▸K) σ
  let θ:ā k d≤ J*J^(6*k)*ā k c:=by
   by_cases ε:i=[]
   ·let G:c=d:=by grind
    rw[G];let vW:=ő k d V;let E:(1:O)≤ J*J^(6*k):=by have:(1:O)≤ J^(6*k):=DX (by norm_num);linarith
    nlinarith
   ·let Y:(w:O)< z^((1/2:O)^j):=by let ⟨p,hp⟩:=List.exists_mem_of_ne_nil i ε;let ⟨α,_⟩:=zz.1 hp;let ⟨_,δ,γ⟩:=e p α;exact ĩ (mod_cast δ) γ
    let a:O:=max (w:O) y;let b:O:=z^((1/2:O)^j);let u:(w:O)≤ a:=Do _ _;let N:=by apply max_le Y.le;apply zU (ó (mod_cast (by omega:1≤ w)) U.le);exact Fp (by norm_num) (by norm_num) (EO j)
    let ft:∀p∈i,Ψ p∧a<(p:O)∧(p:O)≤ b:=by intro p hp;let ⟨α,hpf⟩:=zz.1 hp;let ⟨ο,δ,γ⟩:=e p α;simp[DE] at hpf;exact⟨ο,max_lt (mod_cast δ) hpf,γ⟩
    let n:=eJ k w (by omega) hw bk i d υ a b u N ft V;rw[← H] at n;let ψ:Δ b/Δ a≤2:=by
     let μ:=ĩ L (Ú x u);rw[Į μ];let wu:Δ y≤ Δ a:=Ú (d2 C _) (Dp _ _);let ω:Δ b=(1/2:O)^j*Δ z:=zL C _;let wt:Δ y=(1/2:O)^(j+1)*Δ z:=zL C _;rw[ω];let h2y:(1/2:O)^j*Δ z=2*((1/2:O)^(j+1)*Δ z):=by rw[ğ];ring
     linarith
    let qR:(Δ b/Δ a)^(6*k)≤ J^(6*k):=Ħ (DO (Fm (ó (mod_cast (by omega:1≤ w)) Y.le)) (ĩ L (Ú x u)).le) ψ (6*k);let Q:=ő k c K;let A:(102/100:O)*(Δ b/Δ a)^(6*k)≤ J*J^(6*k):=by
     have:(0:O)≤ J^(6*k):=by positivity
     linarith
    exact (ó n (Ï A Q.le))
  let τ:J≤ J^j:=by have:J^1≤ J^j:=DJ (by norm_num) hj;simpa using this
  let oA:J*J^(6*k)*Ì (-(J^j*(s/4)))≤1/2:=by
   let ξ:Δ 2<1:=by linarith[Aj]
   let h:Δ (J*J^(6*k))-J^j*(s/4)≤-1:=by
    rw[Al (by norm_num) (by positivity),zT];let F:(12:O)≤ k:=mod_cast hk
    push_cast
    nlinarith
   let g:J*J^(6*k)*Ì (-(J^j*(s/4)))=Ì (Δ (J*J^(6*k))-J^j*(s/4)):=by rw[Real.exp_sub,AW (by positivity),Ax,← zh]
   rw[g];let r:Ì (-1:O)≤1/2:=by rw[Ax,Em (i3 1) (by norm_num)];linarith[Bb]
   exact(ó (Ak.2 h) r)
  let κ:(20:O)*J^(6*k)*Ì (1/2-(J^j-1)*(s/4))≤1/2:=by
   let ξ:Δ 2<1:=by linarith[Aj]
   let wm:Δ 20<4:=by
    have:(20:O)<J^5:=by norm_num
    let h5:Δ (J^5)=5*Δ 2:=by rw[zT];norm_num
    let v:Δ 2<0.7:=by linarith[Aj]
    linarith[Bo (by norm_num) this]
   let h:Δ ((20:O)*J^(6*k))+(1/2-(J^j-1)*(s/4))≤-1:=by
    rw[Al (by norm_num) (by positivity),zT];let F:(12:O)≤ k:=mod_cast hk
    let R:=R
    push_cast
    nlinarith
   let g:(20:O)*J^(6*k)*Ì (1/2-(J^j-1)*(s/4))=Ì (Δ ((20:O)*J^(6*k))+(1/2-(J^j-1)*(s/4))):=by rw[Ac,AW (by positivity)]
   rw[g];let r:Ì (-1:O)≤1/2:=by rw[Ax,Em (i3 1) (by norm_num)];linarith[Bb]
   exact(ó (Ak.2 h) r)
  let rN:Ľ k d (λ p↦Z β (Δ D/Δ (p:O)-1))≤(1/2:O)*(ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4)))):=by
   let χ:Ì (-((J^(j+1)-1)*(s/4)))=Ì (-(J^j*(s/4)))*Ì (-((J^j-1)*(s/4))):=by rw[← Ac,ğ];congr 1;ring
   let E:ā k d*(1/10:O)*Z β s*Ì (-((J^(j+1)-1)*(s/4)))≤(J*J^(6*k)*Ì (-(J^j*(s/4))))*(ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4)))):=by
    let o:(J*J^(6*k)*Ì (-(J^j*(s/4))))*(ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4))))=(J*J^(6*k)*ā k c)*(1/10:O)*Z β s*(Ì (-(J^j*(s/4)))*Ì (-((J^j-1)*(s/4)))):=by ring
    rw[χ,o];let t:0≤(1/10:O)*Z β s*(Ì (-(J^j*(s/4)))*Ì (-((J^j-1)*(s/4)))):=by dsimp[Z];positivity
    let l:=Ï θ t
    linarith
   let Q:=ő k c K;let M:0≤ ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4))):=by dsimp[Z];positivity
   exact (ó P (ó E (Ï oA M)))
  let rO:(ā k d-ā k c)*Z β (J^j*s-1)≤(1/2:O)*(ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4)))):=by
   let Q:=ő k c K;let ρ:Z β (J^j*s-1)=Z β s*Ì (1/2-(J^j-1)*(s/4))*Ì (-((J^j-1)*(s/4))):=by dsimp[Z];rw[← Ac,← Ac];congr 1;ring
   let E:(ā k d-ā k c)*Z β (J^j*s-1)≤ ā k d*Z β (J^j*s-1):=by
    let wK:0≤ Z β (J^j*s-1):=by dsimp[Z];positivity
    nlinarith
   let v:ā k d*Z β (J^j*s-1)≤((20:O)*J^(6*k)*Ì (1/2-(J^j-1)*(s/4)))*(ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4)))):=by
    rw[ρ];let o:((20:O)*J^(6*k)*Ì (1/2-(J^j-1)*(s/4)))*(ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4))))=(J*J^(6*k)*ā k c)*(Z β s*Ì (1/2-(J^j-1)*(s/4))*Ì (-((J^j-1)*(s/4)))):=by ring
    rw[o];let t:0≤ Z β s*Ì (1/2-(J^j-1)*(s/4))*Ì (-((J^j-1)*(s/4))):=by dsimp[Z];positivity
    exact Ï θ t
   let M:0≤ ā k c*(1/10:O)*Z β s*Ì (-((J^j-1)*(s/4))):=by dsimp[Z];positivity
   exact (ó E (ó v (Ï κ M)))
  linarith
set_option maxHeartbeats 400000 in
lemma kC (k w:W)(Q:12≤ k)(hw:2*k< w)(bk:(1000:O)*k≤ Δ (w:O))(z D:O)(G:(w:O)< z)(V:(400:O)*(k:O)^2≤ Δ D/Δ z)(c:ć)(Y:c.Pairwise (·>·))(i:∀p∈c,Ψ p∧w< p∧(p:O)≤ z):let β:O:=(400:O)*(k:O)^2;let s:O:=Δ D/Δ z
 Ľ k c (λ p↦Z β (Δ D/Δ (p:O)-1))≤ ā k c*Z β s:=by
 intro β s;let y:0< Δ (w:O):=by
  have:(0:O)<1000*k:=by positivity
  linarith
 let t:(0:O)< w:=mod_cast (by omega:0< w)
 let L:=DI t G;let C:(1:O)≤ z:=ó (mod_cast (by omega:1≤ w)) G.le;let B:=ĩ y (Ú t G.le);let τ:=by let fY:=ĩ (by positivity) V;exact(Fo B).1 fY
 let fS:∀p∈c,2*k< p:=λ p hp↦by have:=(i p hp).2.1;omega
 let dY:=ő k c fS;let qI:0< Z β s:=i3 _;let δ:O:=1/((40:O)*k);let u:O:=z^(1-δ);let A:O:=z^(1/2:O);let d:=c.filter (λ p:W↦decide (u<(p:O)));let a:=c.filter (λ p:W↦decide (¬ (u<(p:O))));let T:=gi c Y u;let φ:a.Pairwise (·>·):=Y.filter _;let f:=a.filter (λ p:W↦decide (A<(p:O)));let b:=a.filter (λ p:W↦decide (¬ (A<(p:O))));let ν:=gi a φ A;let X:∀p∈a,2*k< p:=λ p hp↦fS p (zz.1 hp).1;let pz:∀p∈b,2*k< p:=λ p hp↦X p (zz.1 hp).1;let σ:0<δ:=by positivity
 let sn:δ<1/2:=by
  rw[En (by positivity) (by norm_num)];let m:(12:O)≤ k:=mod_cast Q
  linarith
 let ng:∀p∈d,Z β (Δ D/Δ (p:O)-1)≤ Z β (s-1):=by intro p hp;let ⟨_,α,hpz⟩:=i p (zz.1 hp).1;let bC:0< Δ (p:O):=ĩ y (Ú t (mod_cast α.le));let dC:=Ú (mod_cast (by omega:0< p)) hpz;apply gr;have:s≤ Δ D/Δ (p:O):=DM τ.le bC dC;linarith
 let xd:Ľ k c (λ p↦Z β (Δ D/Δ (p:O)-1))≤ Ľ k a (λ p↦Z β (Δ D/Δ (p:O)-1))+(ā k a-ā k c)*Z β (s-1):=by
  conv_lhs=>rw[T]
  conv_rhs=>rw[T]
  exact gE k d a _ _ (T▸fS) ng
 let wT:ā k a≤(12/10:O)*ā k c:=by
  let o:O:=max (w:O) u;let g:(w:O)≤ o:=Do _ _;let K:=by
   apply max_le G.le
   calc u=z^(1-δ):=rfl
    _≤ z^(1:O):=zU C (by linarith)
    _=z:=k1 z
  let oO:∀p∈d,Ψ p∧o<(p:O)∧(p:O)≤ z:=by intro p hp;let ⟨ο,hpf⟩:=zz.1 hp;let ⟨hpr,α,hpz⟩:=i p ο;simp[DE] at hpf;exact⟨hpr,max_lt (mod_cast α) hpf,hpz⟩
  let e:=eJ k w (by omega) hw bk d a ((dh Y).filter _) o z g K oO X;rw[← T] at e;let U:Δ z/Δ o≤(1-δ)⁻¹:=by
   let pP:=ĩ y (Ú t g);rw[Į pP];let se:Δ u≤ Δ o:=Ú (d2 L _) (Dp _ _);let pX:Δ u=(1-δ)*Δ z:=zL L _;let χ:0<1-δ:=by linarith
   have:(1-δ)⁻¹*((1-δ)*Δ z)=Δ z:=by rw[← ô,EN χ.ne',Ĩ]
   let n:=Ê (pX ▸ se) (inv_nonneg.2 χ.le)
   linarith
  let wM:(Δ z/Δ o)^(6*k)≤117/100:=by
   let oU:=jI σ.le sn.le;let F:=Ħ (DO B.le (ĩ y (Ú t g)).le) (ó U oU) (6*k);let S:(Ì (2*δ))^(6*k)=Ì (3/10:O):=by
    rw[← Bn];congr 1;dsimp[δ];let E:(k:O)≠0:=by positivity
    push_cast
    field_simp
    ring
   let oV:(1-δ)⁻¹≤ Ì (1/((39:O)*k)):=by
    let ε:0<1-δ:=by linarith
    let P:(1-δ)⁻¹≤1+1/((39:O)*k):=by
     rw[inv_le_iff_one_le_mul₀' ε];let m:(12:O)≤ k:=mod_cast Q;let n:(1-1/((40:O)*k))*(1+1/((39:O)*k))=1+(k-1)/((1560:O)*k^2):=by
      let E:(k:O)≠0:=by positivity
      field_simp
      ring
     rw[n];have:(0:O)≤(k - 1)/((1560:O)*k^2):=DO (by linarith) (by positivity);linarith
    exact (ó P (by linarith[Real.add_one_le_exp (1/((39:O)*k))]))
   let h1':=Ħ (DO B.le (ĩ y (Ú t g)).le) (ó U oV) (6*k);let h2':(Ì (1/((39:O)*k)))^(6*k)=Ì (2/13:O):=by
    rw[← Bn];congr 1;let E:(k:O)≠0:=by positivity
    push_cast
    field_simp
    ring
   let h3':Ì (2/13:O)≤117/100:=by let h:=Bm (show |(2/13:O)| ≤ 1 by norm_num) (show 0<3 by norm_num);simp[Aa,AU,DH,ĥ] at h;norm_num[jw] at h;linarith
   linarith
  let μ:(102/100:O)*(Δ z/Δ o)^(6*k)≤12/10:=by linarith
  exact (ó e (Ï μ dY.le))
 let xf:(ā k a-ā k c)*Z β (s-1)≤(1/2:O)*(ā k c*Z β s):=by
  let qJ:Z β (s-1)=Z β s*Ì (1/2:O):=by dsimp[Z];rw[← Ac];congr 1;ring
  let oC:Ì (1/2:O)≤2:=by let h:=Bm (show |(1/2:O)| ≤ 1 by norm_num) (show 0<3 by norm_num);simp[Aa,AU,DH,ĥ] at h;norm_num[jw] at h;linarith
  rw[qJ];let F:(ā k a - ā k c)*(Z β s*Ì (1/2:O)) ≤ (2/10*ā k c)*(Z β s*Ì (1/2:O)):=Ï (by linarith) (by positivity);let S:(2/10*ā k c)*(Z β s*Ì (1/2:O)) ≤ (2/10*ā k c)*(Z β s*2):=Ê (Ê oC qI.le) (by positivity);let h3:0≤ ā k c*Z β s:=by positivity
  linarith
 let nh:∀p∈f,Z β (Δ D/Δ (p:O)-1)≤ Z β (s*(1+δ)-1):=by
  intro p hp;let py:=(zz.1 hp).1;let ⟨ο,γ⟩:=zz.1 py;let ⟨_,α,_⟩:=i p ο;simp[DE,not_lt] at γ;let bC:0< Δ (p:O):=ĩ y (Ú t (mod_cast α.le));let dC:=by calc Δ (p:O)≤ Δ u:=Ú (mod_cast (by omega:0< p)) γ
    _=(1-δ)*Δ z:=zL L _
  apply gr;let ρ:s*(1+δ)≤ Δ D/Δ (p:O):=by
   rw[ÿ bC];let fQ:(1+δ)*(1-δ)≤1:=by nlinarith
   calc Δ D/Δ z*(1+δ)*Δ (p:O) ≤ Δ D/Δ z*(1+δ)*((1 - δ)*Δ z):=Ê dC (by positivity)
    _=((1+δ)*(1-δ))*((Δ D/Δ z)*Δ z):=by ring
    _=((1+δ)*(1-δ))*Δ D:=by rw[div_mul_cancel₀ _ B.ne']
    _≤1*Δ D:=Ï fQ τ.le
    _=Δ D:=Ĩ _
  linarith
 let xe:Ľ k a (λ p↦Z β (Δ D/Δ (p:O)-1))≤ Ľ k b (λ p↦Z β (Δ D/Δ (p:O)-1))+(ā k b-ā k a)*Z β (s*(1+δ)-1):=by
  conv_lhs=>rw[ν]
  conv_rhs=>rw[ν]
  exact gE k f b _ _ (ν▸X) nh
 let J:=(2:O);let ψ:ā k b≤ J*J^(6*k)*ā k c:=by
  let ω:c=(d++f)++b:=by grind
  let qn:=by let R:=dh Y;rw[ω] at R;exact(List.nodup_append.1 R).1
  let x:O:=max (w:O) A;let r:(w:O)≤ x:=Do _ _;let M:=by
   apply max_le G.le
   calc A=z^(1/2:O):=rfl
    _≤ z^(1:O):=zU C (by norm_num)
    _=z:=k1 z
  let ft:∀p∈d++f,Ψ p∧x<(p:O)∧(p:O)≤ z:=by
   intro p hp
   rcases List.mem_append.1 hp with κ | ι
   ·let ⟨ο,γ⟩:=zz.1 κ;let ⟨hpr,α,hpz⟩:=i p ο;simp[DE] at γ;let sf:A≤ u:=zU C (by linarith);exact⟨hpr,max_lt (mod_cast α) (DW sf γ),hpz⟩
   ·let ⟨hlo0m,hpf1⟩:=zz.1 ι
    let ⟨ο,_⟩:=zz.1 hlo0m
    let ⟨hpr,α,hpz⟩:=i p ο
    simp[DE] at hpf1
    exact⟨hpr,max_lt (mod_cast α) hpf1,hpz⟩
  let e:=eJ k w (by omega) hw bk (d++f) b qn x z r M ft pz;rw[← ω] at e;let U:Δ z/Δ x≤2:=by let pQ:=ĩ y (Ú t r);rw[Į pQ];let xh:Δ A≤ Δ x:=Ú (d2 L _) (Dp _ _);let wv:Δ A=(1/2:O)*Δ z:=zL L _;linarith
  let wN:(Δ z/Δ x)^(6*k)≤ J^(6*k):=Ħ (DO B.le (ĩ y (Ú t r)).le) U (6*k);let H:(102/100:O)*(Δ z/Δ x)^(6*k)≤ J*J^(6*k):=by
   have:(0:O)≤ J^(6*k):=by positivity
   linarith
  exact (ó e (Ï H dY.le))
 let rN:(ā k b-ā k a)*Z β (s*(1+δ)-1)≤(1/4:O)*(ā k c*Z β s):=by
  let fO:Z β (s*(1+δ)-1)=Z β s*Ì ((1-s*δ)/2):=by dsimp[Z];rw[← Ac];congr 1;ring
  let vV:=ő k a X;let wI:0≤ Z β (s*(1+δ)-1):=(i3 _).le;let η:J*J^(6*k)*Ì ((1-s*δ)/2)≤1/4:=by
   let υ:Δ 2<0.7:=by linarith[Aj]
   let hsδ:(10:O)*k≤ s*δ:=by
    let E:(k:O)≠0:=by positivity
    let v:(400:O)*(k:O)^2*(1/((40:O)*k))=(10:O)*k:=by field_simp;ring
    let n:=Ï V σ.le
    linarith
   let l:Δ (J*J^(6*k))+(1-s*δ)/2≤-2:=by
    rw[Al (by norm_num) (by positivity),zT];let m:(12:O)≤ k:=mod_cast Q
    push_cast
    nlinarith
   let j:J*J^(6*k)*Ì ((1-s*δ)/2)=Ì (Δ (J*J^(6*k))+(1-s*δ)/2):=by rw[Ac,AW (by positivity)]
   rw[j];let ξ:Ì (-2:O)≤1/4:=by
    rw[Ax,Em (i3 2) (by norm_num)];have:Ì 2=Ì 1*Ì 1:=by rw[← Ac];norm_num
    nlinarith[Bb]
   exact(ó (Ak.2 l) ξ)
  let F:(ā k b-ā k a)*Z β (s*(1+δ)-1)≤ ā k b*Z β (s*(1+δ)-1):=by nlinarith
  let S:ā k b*Z β (s*(1+δ)-1)≤(J*J^(6*k)*Ì ((1-s*δ)/2))*(ā k c*Z β s):=by
   rw[fO];let v:(J*J^(6*k)*Ì ((1-s*δ)/2))*(ā k c*Z β s)=(J*J^(6*k)*ā k c)*(Z β s*Ì ((1-s*δ)/2)):=by ring
   rw[v];exact Ï ψ (by positivity)
  exact (ó F (ó S (Ï η (by positivity))))
 let pA:∀q∈b,Ψ q∧w< q∧(q:O)≤ z^((1/2:O)^1):=by grind
 let ⟨fuel,em⟩:∃fuel:W,Δ z*(1/2:O)^(1+fuel)≤ Δ (w:O):=by let ⟨N,hN⟩:=exists_pow_lt_of_lt_one (Ŋ y B) (show (1/2:O)<1 by norm_num);refine⟨N,?_⟩;let F:(1/2:O)^(1+N)≤(1/2:O)^N:=Fp (by norm_num) (by norm_num) (Nat.le_add_left N 1);let S:=(lt_div_iff₀ B).1 hN;nlinarith
 let os:=vk k w Q hw bk z D G V fuel 1 ī em b (φ.filter _) pA;let rO:Ľ k b (λ p↦Z β (Δ D/Δ (p:O)-1))≤(1/4:O)*(ā k c*Z β s):=by
  let η:J*J^(6*k)*(1/10:O)*Ì (-((J^1-1)*(s/4)))≤1/4:=by
   let υ:Δ 2<1:=by linarith[Aj]
   let l:Δ (J*J^(6*k))-s/4≤-1:=by
    rw[Al (by norm_num) (by positivity),zT];let m:(12:O)≤ k:=mod_cast Q
    let hs1:=V;let hk2:(12:O)*(k:O)≤(k:O)^2:=by
     have:0≤((k:O)-12)*(k:O):=by positivity
     linarith
    let h6k:(6*k:W)*Δ 2≤(6*k:O):=by
     let θ:(0:O)≤(6*k:W):=by positivity
     have:=Ê υ.le θ
     push_cast at this ⊢
     linarith
    linarith
   let j:J*J^(6*k)*Ì (-((J^1-1)*(s/4)))=Ì (Δ (J*J^(6*k))-s/4):=by
    let ry:-((J^1-1)*(s/4))=-(s/4):=by ring
    rw[ry,Real.exp_sub,AW (by positivity),Ax,← zh]
   let ζ:Ì (-1:O)≤1/2:=by rw[Ax,Em (i3 1) (by norm_num)];linarith[Bb]
   let P:J*J^(6*k)*Ì (-((J^1-1)*(s/4)))≤1/2:=by rw[j];exact(ó (Ak.2 l) ζ)
   linarith
  let F:ā k b*(1/10:O)*Z β s*Ì (-((J^1-1)*(s/4)))≤(J*J^(6*k)*(1/10:O)*Ì (-((J^1-1)*(s/4))))*(ā k c*Z β s):=by
   let v:(J*J^(6*k)*(1/10:O)*Ì (-((J^1-1)*(s/4))))*(ā k c*Z β s)=(J*J^(6*k)*ā k c)*((1/10:O)*Z β s*Ì (-((J^1-1)*(s/4)))):=by ring
   rw[v,ô (ā k b),ô (ā k b)];exact Ï ψ (by positivity)
  exact (ó os (ó F (Ï η (by positivity))))
 linarith
lemma kx (k w:W)(r:12≤ k)(o:2*k<w)(n:(1000:O)*k≤ Δ (w:O)):let β:O:=(400:O)*(k:O)^2
 ∀(N:W)(J:ć),Ñ J≤ N→ J.Pairwise (·> ·)→(∀p∈J,Ψ p∧w<p)→∀(z D:O),0<D→(w:O)<z→(∀p∈J,(p:O)≤ z)→((β≤ Δ D/Δ z→ ab true β D J (Ę k)-ā k J≤ ā k J*Z β (Δ D/Δ z))∧(β+1≤ Δ D/Δ z→ ā k J-ab false β D J (Ę k)≤ ā k J*Z β (Δ D/Δ z))):=by
 intro β N;let j:0<Δ w:=by
  have:(0:O)<1000*k:=by positivity
  linarith
 have d:(0:O)<w:=mod_cast (by omega:0<w)
 induction N with
 | zero=>intro J ο _ _ z D _ _ _;have h:=List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero ο);subst h;constructor<;>intro _<;>simp[ab,gy,Ę,Nat.primeFactors_one,Finset.prod_empty,sub_self,Ĩ]<;>exact(i3 _).le
 | succ N ih=>
  intro J ο φ μ z D υ χ σ;have s:=λ p η↦(μ p η).1;have i:=dh φ;have C:=DI d χ;have x:=ĩ j (Ú d χ.le);have m:∀(θ:ć)(p:W)(ζ:ć),J=θ++p::ζ→ Ñ ζ≤ N∧ζ.Pairwise (·> ·)∧(∀q∈ζ,Ψ q∧w<q)∧(w:O)<(p:O)∧(∀q∈ζ,(q:O)≤(p:O))∧(p:O)≤ z:=by
   intro θ p ζ ε;let f:Ñ ζ≤ N:=by have:=Ö Ñ ε;simp[List.length_append,Eo] at this;omega
   let ⟨ρ,α⟩:=AZ.1 ((List.pairwise_append.1 (ε▸φ)).2.1)
   let l:=ε▸List.mem_append_right θ (zr ..)
   let t:∀q∈ζ,q∈J:=λ q ι↦ε▸List.mem_append_right θ (Ĝ p ι)
   exact⟨f,α,λ q ι↦μ q (t q ι),mod_cast (μ p l).2,λ q ι↦mod_cast (ρ q ι).le,σ p l⟩
  constructor
  ·intro κ
   apply(lu k β D J (λ p↦Z β (Δ D/Δ p-1)) s i _).trans
   ·exact kC k w r o n z D χ κ J φ (λ p η↦⟨(μ p η).1,(μ p η).2,σ p η⟩)
   ·intro θ p ζ ε;let ⟨f,α,γ,δ,τ,ξ⟩:=m θ p ζ ε;let b:=DI d δ;let e:=ĩ j (Ú d δ.le);let g:Δ (D/(p:O))/Δ p=Δ D/Δ p-1:=by rw[zW υ.ne' b.ne',sub_div,div_self e.ne']
    split_ifs with ν
    ·let c:β+1≤ Δ (D/(p:O))/Δ p:=by
      rw[g];let v:=by calc _=Δ ((p:O)^(β+2)):=(zL b _).symm
        _≤ Δ D:=Ú (d2 b _) ν
      have:β+2≤ Δ D/Δ p:=(ÿ e).2 v
      linarith
     let a:=(ih ζ f α γ (p:O) (D/(p:O)) (Ŋ υ b) δ τ).2 c
     rwa [g] at a
    ·push Not at ν;let y:=by calc _<Δ ((p:O)^(β+2)):=Bo υ ν
       _=(β+2)*Δ p:=zL b _
     let E:=(EP e).2 y;let H:1≤ Z β (Δ D/Δ p-1):=by exact Real.one_le_exp (by linarith)
     let G:=ő k ζ (λ q ι↦by have:=(γ q ι).2;omega);nlinarith
  ·intro κ
   apply(ls k β D J (λ p↦Z β (Δ D/Δ p-1)) s i _).trans
   ·exact kC k w r o n z D χ (by linarith) J φ (λ p η↦⟨(μ p η).1,(μ p η).2,σ p η⟩)
   ·intro θ p ζ ε;let ⟨f,α,γ,δ,τ,ξ⟩:=m θ p ζ ε;let b:=DI d δ;let e:=ĩ j (Ú d δ.le);let g:Δ (D/(p:O))/Δ p=Δ D/Δ p-1:=by rw[zW υ.ne' b.ne',sub_div,div_self e.ne']
    let u:=by
     let B:0<β:=by positivity
     have:0<Δ D/Δ z:=by linarith
     exact(Fo x).1 this
    let c:β≤ Δ (D/(p:O))/Δ p:=by rw[g];let F:=DM u.le e (Ú b ξ);linarith
    let a:=(ih ζ f α γ (p:O) (D/(p:O)) (Ŋ υ b) δ τ).1 c
    rwa [g] at a
def Đ (a:a1)(Z D:O):ć→ Ą
 | []=>{1}
 | p::ps=>match a with
  | false=>Đ false Z D ps∪(Đ true Z (D/(p:O)) ps).image (p* ·)
  | true=>if (p:O)^(Z+2)≤ D then Đ true Z D ps∪(Đ false Z (D/(p:O)) ps).image (p* ·) else Đ true Z D ps
lemma ť (a:a1)(Z D:O)(b:ć)(h:∀p∈b,Ψ p):∀d∈Đ a Z D b,0<d∧∀q∈Ò d,q∈b:=by induction b generalizing a D with
 | nil=>
  intro d j
  simp[Đ,AQ] at j
  subst j
  simp
 | cons p b ih=>
  let f:=h p (zr ..)
  let c:=λ q i↦h q (Ĝ p i)
  intro d j
  let g:∀(l m:a1),d∈Đ l Z D b∪(Đ m Z (D/(p:O)) b).image (p* ·)→0<d∧∀q∈Ò d,q∈p::b:=by
   intro l m k
   rcases zS.1 k with k | k
   ·let ⟨n,hpf⟩:=ih l D c d k
    exact⟨n,λ q i↦Ĝ p (hpf q i)⟩
   ·rcases ý.1 k with ⟨d',hd',rfl⟩
    let ⟨hd'0,hpf⟩:=ih m (D/(p:O)) c d' hd'
    refine⟨Î f.pos hd'0,λ q i=>?_⟩
    rw[AE f.ne_zero hd'0.ne',zS] at i
    rcases i with i | i
    ·let e:=þ.1 i
     have:q=p:=(AX e.1 f).1 e.2.1
     subst this
     exact zr ..
    ·exact Ĝ p (hpf q i)
  cases a
  ·exact g false true j
  ·simp[Đ] at j
   split_ifs at j
   ·exact g true false j
   ·let ⟨n,hpf⟩:=ih true D c d j
    exact⟨n,λ q i↦Ĝ p (hpf q i)⟩
lemma dO (c)(Z D)(g:ć)(f:W→ O)(m:∀p∈g,Ψ p)(j:g.Nodup):bx c Z D g f=∑d∈Đ c Z D g,f d:=by induction g generalizing c D f with
 | nil=>simp[bx,Đ]
 | cons p g ih=>
  let k:=m p (zr ..);let e:=λ q u↦m q (Ĝ p u);let ⟨w,x⟩:=Ad.1 j;let l:∀(r t:a1),Disjoint (Đ r Z D g) ((Đ t Z (D/(p:O)) g).image (p* ·)):=by intro r t;rw[Fq];intro d n s;rcases ý.1 s with ⟨d',hd',rfl⟩;let ⟨v,y⟩:=ť r Z D g e (p*d') n;exact w (y p (þ.2 ⟨k,DN p d',v.ne'⟩))
  let i:Dr (p* ·):=λ a b h↦j8 k.pos h
  cases c
  ·simp[bx,Đ]
   rw[Finset.sum_union (l false true),jv (λ _ _ _ _ h↦i h),ih false D f e x,ih true (D/(p:O)) (λ d↦f (p*d)) e x]
  ·simp[bx,Đ]
   split_ifs
   ·rw[Finset.sum_union (l true false),jv (λ _ _ _ _ h↦i h),ih true D f e x,ih false (D/(p:O)) (λ d↦f (p*d)) e x]
   ·exact ih true D f e x
lemma jQ (a)(Z D)(c:ć)(w:0≤ Z)(m:∀p∈c,Ψ p)(t:c.Pairwise (·> ·))(i:1≤ D)(l:a=false→∀p∈c,(p:O)≤ D):∀d∈Đ a Z D c,1≤ d∧(d:O)≤ D:=by induction c generalizing a D with
 | nil=>intro d s;simp[Đ,AQ] at s;simp_all
 | cons p c ih=>
  let g:=m p (zr ..)
  let b:=λ q e↦m q (Ĝ p e)
  let ⟨z,β⟩:=AZ.1 t
  let f:(0:O)<p:=mod_cast g.pos
  let v:(2:O)≤ p:=mod_cast g.two_le
  intro d s
  cases a
  ·simp only[Đ,zS] at s
   rcases s with s | s
   ·exact ih false D b β i (λ _ q e↦l rfl q (Ĝ p e)) d s
   ·rcases ý.1 s with ⟨d',hd',rfl⟩;let k:=l rfl p (zr ..);let ⟨y,x⟩:=ih true (D/(p:O)) b β ((one_le_div f).2 k) (λ h↦by cases h) d' hd';refine⟨Î g.pos y,?_⟩;push_cast;calc (p:O)*(d':O)≤(p:O)*(D/(p:O)):=Ê x f.le
     _=D:=mul_div_cancel₀ D f.ne'
  ·simp only[Đ] at s
   split_ifs at s with α
   ·rcases zS.1 s with s | s
    ·exact ih true D b β i (λ h↦by cases h) d s
    ·rcases ý.1 s with ⟨d',hd',rfl⟩;let o:=by
      let j:(p:O)^(2:O)=(p:O)*(p:O):=by rw[show (2:O)=((2:W):O) by norm_num,Ay,sq]
      calc (p:O)*(p:O)=(p:O)^(2:O):=j.symm
       _≤(p:O)^(Z+2):=(zU (by linarith) (by linarith))
       _≤ D:=α
     let u:=(ÿ f).2 o;let r:∀q∈c,(q:O)≤ D/(p:O):=λ q e↦by let n:(q:O)<(p:O):=mod_cast z q e;linarith
     let ⟨y,x⟩:=ih false (D/(p:O)) b β (by linarith) (λ _↦r) d' hd';refine⟨Î g.pos y,?_⟩;push_cast;calc (p:O)*(d':O)≤(p:O)*(D/(p:O)):=Ê x f.le
      _=D:=mul_div_cancel₀ D f.ne'
   ·exact ih true D b β i (λ h↦by cases h) d s
lemma uc (k d:W)(i:1≤ k)(r:1≤ d):(k:O)^#(Ò d)≤(k:O)^(k^4)*(d:O)^(1/4:O):=by
 let b:=(ŋ (·≤ k^4) (Ò d));let a:=(ŋ (λ p↦¬ p≤ k^4) (Ò d));let o:#(Ò d)=#b+#a:=by exact(Finset.card_filter_add_card_filter_not (s:=Ò d) (p:=(·≤ k^4))).symm
 let g:#b≤ k^4:=by
  let c:b⊆Ä 1 (k^4):=by intro p t;let ⟨v,u⟩:=Θ.1 t;exact É.2 ⟨(þ.1 v).1.pos,u⟩
  calc _≤#(Ä 1 (k^4)):=Þ c
   _=k^4:=by simp
 let l:(k:O)^#b≤(k:O)^(k^4):=DJ (mod_cast i) g;let n:(k:O)^#a≤(d:O)^(1/4:O):=by
  let j:(∏p∈a,p)∣d:=by let q:=Finset.prod_dvd_prod_of_subset a (Ò d) id (ĭ _ _);exact q.trans (Nat.prod_primeFactors_dvd d)
  let m:(∏p∈a,(p:O))≤(d:O):=by rw[← Nat.cast_prod];exact_mod_cast Az (by omega) j
  let h:((k:O)^#a)^(4:W)≤(d:O):=by calc _=((k:O)^(4:W))^#a:=by rw[← Ġ,← Ġ,ê]
    _=∏_p∈a,(k:O)^(4:W):=by rw[Finset.prod_const]
    _≤∏p∈a,(p:O):=by apply AV (λ _ _↦by positivity);intro p t;let f:k^4<p:=not_le.1 (Θ.1 t).2;exact_mod_cast f.le
    _≤(d:O):=m
  let e:0≤(k:O)^#a:=by positivity
  calc _=(((k:O)^#a)^(4:O))^(1/4:O):=by rw[← Am e];norm_num
   _=(((k:O)^#a)^(4:W))^(1/4:O):=by simp_all
   _≤(d:O)^(1/4:O):=Bp (by positivity) h (by norm_num)
 rw[o,ü];exact Dn l n (by positivity) (by positivity)
lemma kr (a:a1)(k:W)(j:1≤ k)(Z D:O)(h:0≤ Z)(i:1≤ D)(b:ć)(f:∀p∈b,Ψ p)(g:b.Pairwise (·> ·))(c:∀p∈b,(p:O)≤ D):bx a Z D b (λ d↦(k:O)^#(Ò d))≤(k:O)^(k^4)*D*D^(1/4:O):=by
 rw[dO a Z D b _ f (dh g)];let e:Đ a Z D b⊆Ä 1 ⌊D⌋₊:=by intro d n;let ⟨r,q⟩:=jQ a Z D b h f g i (λ _↦c) d n;exact É.2 ⟨r,Nat.le_floor q⟩
 let l:=by
  let m:=by calc _≤#(Ä 1 ⌊D⌋₊):=Þ e
   _= ⌊D⌋₊:=by simp
  exact(ó (mod_cast m:(#(Đ a Z D b):O)≤(⌊D⌋₊:O)) (Nat.floor_le (by linarith)))
 calc∑d∈Đ a Z D b,(k:O)^#(Ò d) ≤∑_d∈Đ a Z D b,((k:O)^(k^4)*D^(1/4:O)):=by apply Å;intro d n;let ⟨r,q⟩:=jQ a Z D b h f g i (λ _↦c) d n;exact(ó (uc k d j r) (Ê (Bp (by positivity) q (by norm_num)) (by positivity)))
  _=(#(Đ a Z D b):O)*((k:O)^(k^4)*D^(1/4:O)):=by simp[ò,ì]
  _≤ D*((k:O)^(k^4)*D^(1/4:O)):=Ï l (by positivity)
  _=(k:O)^(k^4)*D*D^(1/4:O):=by ring
lemma gQ (M r)(a:0<M)(j:r<M):∀N:W,#(ŋ (λ n↦n % M=r) (Ø 0 N))=(N+M-1-r)/M:=by intro N;induction N with
 | zero=>simp[Finset.filter_empty,Finset.card_empty];symm;exact AG (by omega)
 | succ N ih=>
  let f:Ø 0 (N+1)=insert N (Ø 0 N):=by grind
  rw[f,Finset.filter_insert]
  let b:N∉(ŋ (λ n↦n % M=r) (Ø 0 N)):=by simp
  let h:N+1+M-1-r=(N+M-1-r)+1:=by omega
  rw[h]
  let i:=Bq N M
  split_ifs with l
  ·rw[Finset.card_insert_of_notMem b,ih]
   let c:(N+M-1-r)+1=M*(N/M+1):=by rw[Ao,Ŗ];omega
   let d:N+M-1-r=M*(N/M)+(M-1):=by omega
   rw[c,Nat.mul_div_right _ a,d,Bc a,AG (by omega:M-1<M),DP]
  ·rw[ih]
   let g:=AH N a
   by_cases k:N % M<r
   ·let c:(N+M-1-r)+1=M*(N/M)+(N % M+M-r):=by omega
    let d:N+M-1-r=M*(N/M)+(N % M+M-1-r):=by omega
    rw[c,d,Bc a,Bc a,AG (by omega:N % M+M-r<M),AG (by omega:N % M+M-1-r<M)]
   ·let e:r<N % M:=by omega
    let c:(N+M-1-r)+1=M*(N/M+1)+(N % M-r):=by rw[Ao,Ŗ];omega
    let d:N+M-1-r=M*(N/M+1)+(N % M-1-r):=by rw[Ao,Ŗ];omega
    rw[c,d,Bc a,Bc a,AG (by omega:N % M-r<M),AG (by omega:N % M-1-r<M)]
lemma lw (x M r)(b:0<M):
 |(#(ŋ (λ n=>n≡r [MOD M]) (Â x (2*x))):O)-(x:O)/(M:O)|≤1:=by
 let a:=r % M
 let e:=AH r b
 let l:(ŋ (λ n↦n≡r [MOD M]) (Â x (2*x)))=(ŋ (λ n↦n % M=a) (Ø 0 (2*x+1))) \ (ŋ (λ n↦n % M=a) (Ø 0 (x+1))):=by ext n;rw[Θ,à,Finset.mem_sdiff,Θ,Θ,Aw,Aw];dsimp[Bd,a];omega
 let c:(ŋ (λ n↦n % M=a) (Ø 0 (x+1)))⊆(ŋ (λ n↦n % M=a) (Ø 0 (2*x+1))):=by grind
 rw[l,Finset.card_sdiff_of_subset c,gQ M a b e (2*x+1),gQ M a b e (x+1)]
 let u:=x+M-a
 let f:x+1+M-1-a=u:=by omega
 let g:2*x+1+M-1-a=u+x:=by omega
 rw[f,g]
 let d:u/M≤(u+x)/M:=j5 (Fr u x)
 rw[Ep d]
 let o:(0:O)<M:=mod_cast b
 let i:((u+x)/M:W)*M+(u+x) % M=u+x:=by linarith[Bq (u+x) M]
 let h:(u/M:W)*M+u % M=u:=by linarith[Bq u M]
 let j:=by have:=Ö (λ n:W↦(n:O)) i;simpa[Br,š] using this
 let k:=by have:=Ö (λ n:W↦(n:O)) h;simpa[Br,š] using this
 let m:((((u+x)/M:W):O)-((u/M:W):O)-(x:O)/(M:O))*(M:O)=((u % M:W):O)-(((u+x) % M:W):O):=by field_simp;linarith
 let q:(0:O)≤((u % M:W):O)∧((u % M:W):O)<(M:O):=⟨by grind,mod_cast AH u b⟩
 let p:(0:O)≤(((u+x) % M:W):O)∧(((u+x) % M:W):O)<(M:O):=⟨by grind,mod_cast AH (u+x) b⟩
 rw[jw]
 constructor
 ·nlinarith
 ·nlinarith
lemma mm (x a C k)(f:0<a)(B:1≤ k)(e:ć)(h:e.Nodup)(o:∀p∈e,Ψ p∧2*k<p∧Ã a p):
 |(#(ŋ (λ n=>n≡C [MOD a]∧∀p∈e,n % p<k) (Â x (2*x))):O) - ((x:O)/(a:O))*(∏p∈e.toFinset,(k:O)/(p:O))|≤(k:O)^(Ñ e):=by induction e generalizing a C with
 | nil=>
  simp[List.not_mem_nil,IsEmpty.forall_iff,and_true,List.toFinset_nil,Finset.prod_empty,Ŗ,List.length_nil,DH]
  exact lw x a C f
 | cons p rs ih=>
  let ⟨β,γ⟩:=Ad.1 h;let ⟨Ch,ν,α⟩:=o p (zr ..);let w:(ŋ (λ n↦n≡C [MOD a]∧∀q∈p::rs,n % q<k) (Â x (2*x)))=(Æ k).biUnion (λ r↦(ŋ (λ n↦n≡(Û α C r).1 [MOD a*p]∧∀q∈rs,n % q<k) (Â x (2*x)))):=by
   ext n
   simp[Θ,zk,è,List.mem_cons,forall_eq_or_imp]
   constructor
   ·rintro⟨hnI,hnQ,hnp,hnrs⟩
    refine⟨n % p,hnp,hnI,?_,hnrs⟩
    let b:=(Û α C (n % p)).2
    rw[← Ag α]
    exact⟨hnQ.trans b.1.symm,(Nat.mod_modEq n p).symm.trans b.2.symm⟩
   ·rintro⟨r,hrk,hnI,hnQp,hnrs⟩;let b:=(Û α C r).2;rw[← Ag α] at hnQp;refine⟨hnI,hnQp.1.trans b.1,?_,hnrs⟩;let y:=hnQp.2.trans b.2;rw[y,ĳ (by omega:r<p)];exact hrk
  let u:Set.PairwiseDisjoint (↑(Æ k):Set W) (λ r↦(ŋ (λ n↦n≡(Û α C r).1 [MOD a*p]∧∀q∈rs,n % q<k) (Â x (2*x)))):=by intro ι θ ζ z d;dsimp[Function.onFun];rw[Fq];intro n η ε;let s:=(Θ.1 η).2.1;let l:=(Θ.1 ε).2.1;rw[← Ag α] at s l;let g:=(Û α C ι).2.2;let i:=(Û α C ζ).2.2;let c:ι % p=ζ % p:=((s.2.trans g).symm.trans (l.2.trans i));let m:=è.1 θ;let j:=è.1 z;rw[ĳ (by omega:ι<p),ĳ (by omega:ζ<p)] at c;exact d c
  rw[w,Finset.card_biUnion u,Nat.cast_sum];let v:∏q∈(p::rs).toFinset,(k:O)/(q:O)=((k:O)/(p:O))*∏q∈rs.toFinset,(k:O)/(q:O):=by rw[List.toFinset_cons,AY (by simpa using β)]
  rw[v];let A:((x:O)/(a:O))*(((k:O)/(p:O))*∏q∈rs.toFinset,(k:O)/(q:O))=∑_r∈Æ k,(((x:O)/((a*p:W):O))*∏q∈rs.toFinset,(k:O)/(q:O)):=by rw[ò,Finset.card_range,ì];push_cast;ring
  rw[A,← Bt]
  calc _≤∑r∈Æ k,
    |(#(ŋ (λ n=>n≡(Û α C r).1 [MOD a*p]∧∀q∈rs,n % q<k) (Â x (2*x))):O) - ((x:O)/((a*p:W):O))*∏q∈rs.toFinset,(k:O)/(q:O)|:=Finset.abs_sum_le_sum_abs _ _
   _≤∑_r∈Æ k,(k:O)^(Ñ rs):=by apply Å;intro r _;apply ih (a*p) (Û α C r).1 (Î f Ch.pos) γ;intro q t;let ⟨μ,κ,δ⟩:=o q (Ĝ p t);refine⟨μ,κ,δ.mul_left ?_⟩;let d:p≠q:=λ c↦β (c▸t);exact(Ap Ch μ).2 d
   _=(k:O)^(Ñ (p::rs)):=by rw[ò,Finset.card_range,ì,Eo,DY]
lemma gR (x c m k d)(g:0<c)(i:1≤ k)(j:∀p∈Ò d,Ψ p∧2*k<p∧Ã c p):
 |(#(ŋ (λ n=>n≡m [MOD c]∧∀p∈Ò d,n % p<k) (Â x (2*x))):O) - ((x:O)/(c:O))*Ę k d|≤(k:O)^#(Ò d):=by
 let b:=(Ò d).toList
 let h:b.Nodup:=Finset.nodup_toList _
 let a:∀p,p∈b↔p∈Ò d:=λ p↦Finset.mem_toList
 let e:Ñ b=#(Ò d):=Finset.length_toList _
 let f:b.toFinset=Ò d:=by ext p;simp[b]
 let l:(ŋ (λ n↦n≡m [MOD c]∧∀p∈Ò d,n % p<k) (Â x (2*x)))=(ŋ (λ n↦n≡m [MOD c]∧∀p∈b,n % p<k) (Â x (2*x))):=by ext n;simp[a]
 rw[l,← e,show Ę k d=∏p∈b.toFinset,(k:O)/(p:O) by rw[f];rfl]
 exact mm x c m k g i b h (λ p q↦j p ((a p).1 q))
lemma ks {α:Type*}(s)(b)(Z D)(c)(f:α→ W→ O):ab b Z D c (λ d↦∑a∈s,f a d)=∑a∈s,ab b Z D c (f a):=by
 induction s using Bu with
 | empty=>
  simp[Finset.sum_empty]
  exact kw b Z D c
 | @insert a s ha ih=>simp[At ha];rw[gB,ih]
lemma kd {a:ć}(b:a.Pairwise (·≥·))(c:a.Nodup):a.Pairwise (·> ·):=by induction a with
 | nil=>exact List.Pairwise.nil
 | cons p qs ih=>let ⟨h,e⟩:=AZ.1 b;let ⟨g,f⟩:=Ad.1 c;refine AZ.2 ⟨λ q d=>?_,ih e f⟩;grind
lemma kh {n k p:W}(g:k<n)(d:Ψ p)(e:k<p)(f:p∣(ź n k)):n % p<k:=by
 let b:p∣∏i∈Æ k,(n-i):=by rw[← Gn,Go];exact EQ f _
 let ⟨i,j,h⟩:=(d.prime.dvd_finsetProd_iff _).1 b
 let c:=è.1 j
 let a:n % p=i % p:=by
  have:n=(n-i)+i:=by omega
  conv_lhs=>rw[this]
  rw[Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Dt,Nat.mod_mod]
 rw[a,ĳ (by omega:i<p)]
 exact c
lemma vJ (k)(a:12≤ k):800*k^2+20≤3^k:=by induction k,a using Au with
 | base=>norm_num
 | succ m hm ih=>
  let b:800*(m+1)^2+20≤3*(800*m^2+20):=by nlinarith
  omega
lemma sB (k:W)(l:1≤ k)(x:O)(d:1≤ x):(Δ x)^(6*k)≤((24*k:O)^(6*k))*x^(1/4:O):=by
 let a:=ĩ ER d
 let c:O:=24*(k:O)
 let e:0<c:=by positivity
 let t:O:=x^(1/c)
 let h:0<t:=d2 a _
 let g:Δ x≤ c*t:=by
  let i:Δ t=(1/c)*Δ x:=zL a _
  let b:Δ t≤ t:=by linarith[Fs h]
  have:Δ x=c*Δ t:=by rw[i];field_simp
  rw[this]
  exact Ê b e.le
 calc (Δ x)^(6*k)≤(c*t)^(6*k):=Ħ (Fm d) g _
  _=c^(6*k)*t^(6*k):=De c t (6*k)
  _=((24*k:O)^(6*k))*x^(1/4:O):=by
   congr 1
   rw[← Ay,← Am a.le]
   congr 1
   push_cast
   let f:(k:O)≠0:=by grind
   field_simp
   ring
end Ĉ
namespace A5
open Real Finset
def Ÿ (n:W):O:=∑p∈(ŋ Ψ (Æ (n+1))),Δ p/p
def Lm (n:W):O:=∑p∈(ŋ Ψ (Æ (n+1))),-Δ (1-1/(p:O))
def cM:O:=2*Δ 2-1+1/12
def Hm (n:W):O:=Lm n-Δ (Δ n)+(Δ n+cM-Ÿ n)/Δ n+1/n
lemma hZ (n):(ŋ Ψ (Æ (n+2)))=if (Ψ (n+1)) then insert (n+1) (ŋ Ψ (Æ (n+1))) else (ŋ Ψ (Æ (n+1))):=by grind
lemma kb (n):n+1∉(ŋ Ψ (Æ (n+1))):=by simp
lemma lg (n):Ÿ (n+1)=Ÿ n+(if (Ψ (n+1)) then Δ ((n:O)+1)/((n:O)+1) else 0):=by
 unfold Ÿ
 rw[hZ]
 split_ifs
 · grind
 ·simp
lemma kK (n):Lm (n+1)=Lm n+(if (Ψ (n+1)) then -Δ (1-1/((n:O)+1)) else 0):=by
 unfold Lm
 rw[hZ]
 split_ifs
 · simp
 ·simp
lemma sz (t:W)(a:1≤ t):Δ (AU t)≤((t:O)+1)*Δ t-t+1:=by induction t,a using Au with
 | base=>simp
 | succ t a ih=>
  let d:(0:O)<t:=mod_cast a
  rw[Nat.factorial_succ,š,Al (by positivity) (by positivity)]
  let b:=AR (x:=((t:O)+1)/t) (by positivity)
  rw[zW (by positivity) (by positivity),inv_div] at b
  let c:1-(t:O)/(t+1)=1/(t+1):=by field_simp;ring
  rw[c] at b
  let e:1≤((t:O)+1)*(Δ (t+1)-Δ t):=by rw[Į (by positivity)] at b;linarith
  push_cast
  linarith
lemma vo (t:W):∑p∈(ŋ Ψ (Æ (t+1))),((t/p:W):O)*Δ p ≤ Δ (AU t):=by
 rw[Real.log_nat_eq_sum_factorization,Finsupp.sum]
 refine ó ?_ (Fn (s:=(ŋ Ψ (Æ (t+1)))) ?_ ?_)
 ·apply Å;intro p d;let a:=(Θ.1 d).2;let b:=Nat.lt_succ_iff.1 (è.1 (Θ.1 d).1);apply Ï _ (m4 p);rw[Nat.factorization_factorial a (ES (Nat.log_le_self p t))];let c:1∈Ø 1 (t+1):=by simp[Aw];have:=a.two_le;omega
  have:=Finset.single_le_sum (f:=λ i↦t/p^i) (λ _ _↦yP _) c
  simp[ĥ] at this
  exact_mod_cast this
 ·intro p d
  let a:=(Θ.1 d).2
  let b:=Nat.lt_succ_iff.1 (è.1 (Θ.1 d).1)
  rw[Nat.support_factorization,þ]
  exact⟨a,Nat.dvd_factorial a.pos b,Nat.factorial_ne_zero t⟩
 ·intro p _ _
  exact í (Ü _) (m4 p)
lemma vI (t):∑p∈(ŋ Ψ (Æ (t+1))),Δ p≤2*Δ 2*t:=by
 let h:=Fl (Ü t)
 rw[EL,Nat.primesLE_eq_filter_range] at h
 have:Δ 4=2*Δ 2:=by rw[show (4:O)=2^2 by norm_num,zT];norm_num
 rw[this] at h
 linarith
lemma sy (t)(c:64≤ t):Δ t+1≤ t/12:=by
 let a:Δ 64=6*Δ 2:=by rw[show (64:O)=2^6 by norm_num,zT];norm_num
 let b:=Fs (x:=t/64) (by grind)
 rw[zW (by grind) (by norm_num),a] at b
 have:=Aj
 linarith
lemma jR (t)(g:64≤ t):Ÿ t≤ Δ t+cM:=by
 let f:(64:O)≤ t:=mod_cast g
 let i:(t:O)*Ÿ t≤∑p∈(ŋ Ψ (Æ (t+1))),(((t/p:W):O)*Δ p+Δ p):=by
  unfold Ÿ
  rw[Ë]
  apply Å
  intro p q
  let a:=(Θ.1 q).2
  let b:(0:O)<p:=mod_cast a.pos
  let j:(t:O)≤ p*(((t/p:W):O)+1):=mod_cast (Nat.lt_mul_div_succ t a.pos).le
  have:(t:O)/p≤((t/p:W):O)+1:=by rw[Į b];linarith
  calc _=((t:O)/p)*Δ p:=by ring
   _≤(((t/p:W):O)+1)*Δ p:=Ï this (m4 p)
   _=_:=by ring
 rw[ł] at i
 let k:=vo t
 let l:=vI t
 let m:=sz t (by omega)
 let n:=sy t f
 let d:(0:O)<t:=by linarith
 let c:(t:O)*Ÿ t≤ t*(Δ t+cM):=by unfold cM;linarith
 exact nQ c d
lemma sv (a b u)(f:0<a)(d:a<b)(j:-a≤ u):u/b-Δ b≤ u/a-Δ a:=by
 let c:0<b:=by linarith
 let e:=AR (x:=b/a) (by positivity)
 rw[zW c.ne' f.ne',inv_div] at e
 let g:u/b-u/a= -(u*(b-a))/(a*b):=by field_simp;ring
 let h:1-a/b=(b-a)/b:=by field_simp
 let i:-(u*(b-a))/(a*b)≤(b-a)/b:=by
  rw[DU (by positivity) c]
  have:0<b-a:=by linarith
  have:-u*(b-a)≤ a*(b-a):=Ï (by linarith) this.le
  nlinarith
 linarith
lemma kJ (m)(d:64≤ m):Hm (m+1)≤ Hm m:=by
 let j:=jR m d
 let g:(64:O)≤ m:=mod_cast d
 let h:0< Δ m:=zy (by linarith)
 let a:Δ m< Δ ((m:O)+1):=Bo (by linarith) (by linarith)
 let k:0< Δ ((m:O)+1):=by linarith
 let K:=sv _ _ (cM-Ÿ m) h a (by linarith)
 let n:-Δ (1-1/((m:O)+1))≤1/m:=by
  let e:1-1/((m:O)+1)=((m:O)+1)⁻¹*m:=by field_simp;ring
  have:=Fs (x:=((m:O)+1)/m) (by positivity)
  rw[e,Al (by positivity) (by positivity),Real.log_inv]
  rw[zW (by positivity) (by positivity)] at this
  let i:((m:O)+1)/m-1=1/m:=by field_simp;ring
  linarith
 let c:1/((m:O)+1)≤1/m:=Ej (by linarith) (by linarith)
 let l:0≤1/((m:O)+1):=by positivity
 let f:(Δ m+cM-Ÿ m)/Δ m=1+(cM-Ÿ m)/Δ m:=by field_simp;ring
 unfold Hm
 rw[kK,lg]
 push_cast
 rw[f]
 split_ifs
 ·let b:(Δ ((m:O)+1)+cM-(Ÿ m+Δ ((m:O)+1)/((m:O)+1)))/Δ ((m:O)+1)=1+(cM-Ÿ m)/Δ ((m:O)+1)-1/((m:O)+1):=by field_simp;ring
  rw[b]
  linarith
 · grind
lemma i0 (n)(a:64≤ n):Hm n≤ Hm 64:=by induction n,a using Au with
 | base=>exact le_refl _
 | succ n a ih=>exact ó (kJ n a) ih
lemma sR (x)(a:64≤ x):Lm x≤ Hm 64+Δ (Δ x):=by let d:=i0 x a;let f:=jR x a;let b:(64:O)≤ x:=mod_cast a;let e:0≤(Δ x+cM-Ÿ x)/Δ x:=DO (by linarith) (zy (by linarith:(1:O)<x)).le;unfold Hm at d ⊢;linarith[show 0≤1/(x:O) by positivity]
end A5
namespace Ď
open Real Finset
def Ī (k:W):O:=exp (-((k:O)*A5.Hm 64+4*(k:O)^2))
lemma uW (k x:W)(j:64≤ x)(s:Ą)(g:∀p∈s,Ψ p∧2*k<p∧p≤ x):Ī k/(Δ x)^k≤∏p∈s,(1-(k:O)/p):=by
 let e:s⊆(ŋ Ψ (Æ (x+1))):=λ p ε↦Θ.2 ⟨è.2 (by have:=(g p ε).2.2;omega),(g p ε).1⟩
 let q:∑p∈s,(1/(p:O))≤ A5.Lm x:=by
  apply(Fn e (by intros;positivity)).trans
  apply Å
  intro p ε
  let v:(2:O)≤ p:=mod_cast (Θ.1 ε).2.two_le
  let b:1/(p:O)<1:=by rw[div_lt_one (by linarith)];linarith
  linarith[Fs (sub_pos.2 b)]
 let n:∑p∈s,((p:O)^2)⁻¹≤2:=by
  let o:s⊆Ioo 0 (x+1):=by grind
  exact(ó (Fn o (by intros;positivity)) (by simpa using ET (α:=O) 0 (x+1)))
 let d (p:W)(ε:p∈s):(k:O)/p<1/2:=by
  let h:2*(k:O)<p:=mod_cast (g p ε).2.1
  let b:(0:O)<p:=by grind
  rw[EP b]
  linarith
 let r (p:W)(ε:p∈s):-(k:O)*(1/p)-2*(k:O)^2*((p:O)^2)⁻¹≤ Δ (1-(k:O)/p):=by
  let u:=(k:O)/p
  let y:=d p ε
  let i:0<1-u:=by linarith
  let t:-u-2*u^2≤1-(1-u)⁻¹:=by rw[le_sub_comm,inv_eq_one_div,Į i];linarith[í (k9 u) (show 0≤1-2*u by linarith)]
  calc _= -u-2*u^2:=by ring
   _≤1-(1-u)⁻¹:=t
   _≤_:=AR i
 let f:=Å r
 rw[Bt,← Ë,← Ë] at f
 let z:=Ê (ó q (A5.sR x j)) (show (0:O)≤ k by positivity)
 let w:=Ê n (show 0≤2*(k:O)^2 by positivity)
 let l:(64:O)≤ x:=mod_cast j
 let c:0<Δ x:=zy (by linarith)
 let a (p:W)(ε:p∈s):0<1-(k:O)/p:=by linarith[d p ε]
 rw[← AW (AA a),log_prod λ p ε↦(a p ε).ne']
 change exp _/_≤_
 rw[← AW (ħ c k),← exp_sub,Ak,zT]
 linarith
def xz (k:W):W:=∏p∈(ŋ Ψ (Æ (k+1))),p^(zt p k+1)
def xs (k Z x:W):Ą:=(Â x (2*x)).filter λ n↦n≡Z [MOD xz k]∧∀p:W,Ψ p→ p∣(ź n k)→(x:O)^((3:O)^k)⁻¹≤ p
lemma uI (k γ:W)(hk:12≤ k)(dv:∀n>k,n≡γ [MOD xz k]→∀p:W,Ψ p→ p≤ k→¬p∣(ź n k)):∃g w b:W,0<g∧2*k<w∧xz k∣g∧b≡γ [MOD xz k]∧(1000:O)*k≤ Δ w∧(∀q:W,Ψ q→ w<q→ (Ã g q))∧∀ᶠ x:W in bg,let P:=(ŋ Ψ (Ø (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊));let A:=(Â x (2*x)).filter λ n↦n≡b [MOD g];let R:=A.filter λ n↦∀p∈P,¬ n % p<k
 R⊆xs k γ x∧Ī k/(Δ x)^k≤(∏p∈P,(1-(k:O)/p))∧((x:O)/g)*((1/4:O)*∏p∈P,(1-(k:O)/p))<(#R:O)∧Ī k*x/(4*g*(Δ x)^k)<(#(xs k γ x):O):=by
 let r:1≤ k:=by omega
 let Q:W:=∏p∈(ŋ Ψ (Æ (k+1))),p^(zt p k+1);let np:0<Q:=by apply AA;intro p ε;exact ħ (Θ.1 ε).2.pos _
 let iq:∀q:W,Ψ q→ k<q→ Ã Q q:=by
   intro q F hqk;apply Ã.prod_left;intro p ε;let ⟨hmem,Ch⟩:=Θ.1 ε;let X:=è.1 hmem;let φ:p≠q:=by omega
   exact((Ap Ch F).2 φ).pow_left _
 let w:W:=⌈Ì ((1000:O)*k)⌉₊+2*k+1;let ρ:2*k<w:=by omega
 let J:(1000:O)*k≤ Δ (w:O):=by
   let ψ:Ì ((1000:O)*k)≤(w:O):=by
     let y:Ì ((1000:O)*k)≤(⌈Ì ((1000:O)*k)⌉₊:O):=Ŏ _;let C:(⌈Ì ((1000:O)*k)⌉₊:O)≤(w:O):=by grind
     linarith
   calc (1000:O)*k=Δ (Ì ((1000:O)*k)):=(Real.log_exp _).symm
     _≤ Δ (w:O):=Ú (i3 _) ψ
 let i:=(ŋ Ψ (Â k w));let c:W:=∏p∈i,p;let nm:0<c:=AA (λ p ε↦(Θ.1 ε).2.pos);let κ:Ã Q c:=by apply Ã.prod_right;intro p ε;let ⟨ο,Ch⟩:=Θ.1 ε;exact iq p Ch (à.1 ο).1
 let g:W:=Q*c;let ip:=Î np nm;let γ':W:=(Û κ γ k).1;let μ:=(Û κ γ k).2.1;let sl:=(Û κ γ k).2.2;let im:∀q:W,Ψ q→ w<q→ Ã g q:=by
   intro q F hqw
   apply Ã.mul_left
   · grind
   · apply Ã.prod_left;intro p ε;let ⟨ο,Ch⟩:=Θ.1 ε;let X:=(à.1 ο).2;exact(Ap Ch F).2 (by omega)
 let a:O:=8*(g:O)*(k:O)^(k^4)*((24*k:O)^(6*k));let x0:W:=max (k+1) (max (⌈((w:O)+1)^((3:O)^k)⌉₊+1) (⌈(a+1)^(8:W)⌉₊+2));refine⟨g,w,γ',ip,ρ,DN Q c,μ,J,im,?_⟩;refine Filter.eventually_atTop.2 ⟨max 64 x0,?_⟩;intro x θ;let hx:=(Dp ..).trans θ;let U:=(Do ..).trans θ;let τ:k<x:=by omega
 let hx2:2≤ x:=by omega
 let v:(0:O)<x:=by positivity
 let o:(1:O)≤ x:=mod_cast (by omega:1≤ x)
 let pV:0<Δ (x:O):=zy (mod_cast (by omega:1<x));let β:O:=(400:O)*(k:O)^2;let z:O:=(x:O)^((3:O)^k)⁻¹;let D:O:=Ó (x:O);let bI:=Real.sqrt_pos.2 v;let χ:1≤ D:=by rw[show (1:O)=Ó 1 by simp];exact Real.sqrt_le_sqrt o
 let jG:(w:O)<z:=by
   let y:((w:O)+1)^((3:O)^k)≤(x:O):=by
     let E:⌈((w:O)+1)^((3:O)^k)⌉₊≤ x:=by omega
     exact(Ŏ _).trans (mod_cast E)
   let mY:(0:O)<(3:O)^k:=by positivity
   let C:=by calc (w:O)+1=(((w:O)+1)^((3:O)^k))^((3:O)^k)⁻¹:=by rw[← Am (by positivity),mul_inv_cancel₀ mY.ne',k1]
       _≤ z:=Bp (by positivity) y (by positivity)
   linarith
 let sh:z≤ D:=by
   rw[show D=(x:O)^(1/2:O) by dsimp[D];rw[Fu]];apply zU o;let h3k:(2:O)≤(3:O)^k:=by
     have:2≤3^k:=by grind
     exact_mod_cast this
   rw[DZ]
   gcongr
 let bq:0<z:=d2 v _;let ι:Δ z=((3:O)^k)⁻¹*Δ (x:O):=zL v _;let pF:Δ D=(1/2:O)*Δ (x:O):=by rw[show D=(x:O)^(1/2:O) by dsimp[D];rw[Fu],zL v _]
 let ru:Δ D/Δ z=(3:O)^k/2:=by grind
 let wY:β+10≤ Δ D/Δ z:=by
   rw[ru]
   let F:=Ĉ.vJ k hk
   let hqr:(800:O)*(k:O)^2+20≤(3:O)^k:=mod_cast F
   linarith
 let j:=(ŋ Ψ (Ø (w+1) ⌈z⌉₊));let e:=j.sort (·≥·);let Y:∀p,p∈e↔p∈j:=λ p↦Fv (·≥·);let u:=j.sort_nodup (·≥·);let cs:=Ĉ.kd (jq j (·≥·)) u;let s:∀p∈e,Ψ p∧w<p∧(p:O)<z:=by intro p ε;let ⟨ο,hpr⟩:=Θ.1 ((Y p).1 ε);let ⟨hlo,hhi⟩:=Aw.1 ο;exact⟨hpr,by omega,Ţ.1 hhi⟩
 let G:=λ p ε↦(s p ε).1;let ν:=λ p ε↦(s p ε).2.2.le;let jh:=λ p ε↦(ν p ε).trans sh;let wx:=(Ĉ.kx k w hk ρ J (Ñ e) e ī cs (λ p ε↦⟨(s p ε).1,(s p ε).2.1⟩) z D bI jG ν).2 (by linarith);let wJ:Ĉ.Z β (Δ D/Δ z)≤1/2:=by
   let ψ:Ì ((β+2-Δ D/Δ z)/2)≤ Ì (-1:O):=Ak.2 (by linarith);let υ:Ì (-1:O)≤1/2:=by rw[Ax,Em (i3 1) (by norm_num)];linarith[Bb]
   exact ψ.trans υ
 let dY:=Ĉ.ő k e (λ p ε↦by have:=(s p ε).2.1;omega);let nA:(1/2:O)*Ĉ.ā k e≤ Ĉ.ab false β D e (Ĉ.Ę k):=by
   have:Ĉ.ā k e*Ĉ.Z β (Δ D/Δ z)≤(1/2:O)*Ĉ.ā k e:=by nlinarith
   linarith
 let nB:1/(2*(Δ (x:O))^(6*k))≤ Ĉ.ā k e:=by
   let B:=Ĉ.eJ k w r ρ J e [] u (w:O) z ī jG.le (λ p ε↦⟨(s p ε).1,mod_cast (s p ε).2.1,ν p ε⟩) (λ _ h↦by cases h);simp[List.append_nil,Ĉ.gy] at B;let pS:(1:O)≤ Δ (w:O):=by
     have:(12:O)≤ k:=mod_cast hk
     linarith
   let pY:Δ z≤ Δ (x:O):=by
     rw[ι];let iG:((3:O)^k)⁻¹≤1:=by apply inv_le_one_of_one_le₀;exact_mod_cast l1 k 3 (by norm_num)
     nlinarith
   let oJ:=by calc Δ z/Δ (w:O)≤ Δ z/1:=DM (by rw[ι];positivity) ER pS
       _=Δ z:=div_one _
       _≤ Δ (x:O):=pY
   let qR:(Δ z/Δ (w:O))^(6*k)≤(Δ (x:O))^(6*k):=Ħ (by rw[ι];positivity) oJ _;let y:(1:O)≤2*(Δ (x:O))^(6*k)*Ĉ.ā k e:=by
     let C:(102/100:O)*(Δ z/Δ (w:O))^(6*k)≤2*(Δ (x:O))^(6*k):=by
       have:0≤(Δ (x:O))^(6*k):=by positivity
       linarith
     exact B.trans (Ï C dY.le)
   rw[Į (by positivity)];linarith
 let m:=(ŋ (λ n↦n≡γ' [MOD g]) (Â x (2*x)));let t:=(ŋ (λ n↦∀p∈e,¬ (n % p<k)) m);let l:W→ W→ O:=λ n d↦if∀q∈Ò d,n % q<k then 1 else 0;let f:=λ d↦∑n∈m,l n d;let R:=λ d↦f d-((x:O)/(g:O))*Ĉ.Ę k d;let vU:Ĉ.ab false β D e f≤(#t:O):=by
   rw[(Ĉ.ks m false β D e l)]
   calc∑n∈m,Ĉ.ab false β D e (l n) ≤∑n∈m,(if∀p∈e,¬ (n % p<k) then (1:O) else 0):=by
         apply Å;intro n _;let L:=(Ĉ.ku β e (λ q↦n % q<k) G u).2 D;calc Ĉ.ab false β D e (l n)=_:=by congr 1;funext d;dsimp[l];split_ifs<;>rfl
           _≤_:=L
           _=(if∀p∈e,¬ (n % p<k) then (1:O) else 0):=by split_ifs<;>rfl
     _=(#t:O):=by simp[t,Bv]
 let fn:f=λ d↦((x:O)/(g:O))*Ĉ.Ę k d+R d:=by ext d;ring
 let dw:Ĉ.ab false β D e f=((x:O)/(g:O))*Ĉ.ab false β D e (Ĉ.Ę k)+Ĉ.ab false β D e R:=by rw[fn,Ĉ.gB,Ĉ.eN]
 let fa:=by
   let y:=Ĉ.gH false β D e R;rw[Ĉ.dO false β D e _ G u] at y;let C:∑d∈Ĉ.Đ false β D e,|R d|≤∑d∈Ĉ.Đ false β D e,(k:O)^#(Ò d):=by
     apply Å;intro d hd;let ⟨_,α⟩:=Ĉ.ť false β D e G d hd;let fo:f d=(#(ŋ (λ n↦n≡γ' [MOD g]∧∀p∈Ò d,n % p<k) (Â x (2*x))):O):=by dsimp[f,l,m];rw[Bv,jr]
     dsimp[R];rw[fo];apply Ĉ.gR x g γ' k d ip r;intro p ε;let ⟨Ch,ζ,_⟩:=s p (α p ε);exact⟨Ch,by omega,im p Ch ζ⟩
   rw[← Ĉ.dO false β D e (λ d↦(k:O)^#(Ò d)) G u] at C;exact(y.trans C).trans (Ĉ.kr false k r β D (by positivity) χ e G cs jh)
 let wy:(k:O)^(k^4)*D*D^(1/4:O)< ((x:O)/(g:O))*((1/4:O)*(1/(2*(Δ (x:O))^(6*k)))):=by
   let nc:D*D^(1/4:O)=(x:O)^(5/8:O):=by rw[show D=(x:O)^(1/2:O) by dsimp[D];rw[Fu],← Am v.le,← i8 v];congr 1;norm_num
   rw[ô,nc];let nb:a<(x:O)^(1/8:O):=by
     let E:⌈(a+1)^(8:W)⌉₊≤ x:=by omega
     let N:(a+1)^(8:W)≤(x:O):=(Ŏ _).trans (mod_cast E);let vR:0≤ a:=by positivity
     let y:a+1≤(x:O)^(1/8:O):=by calc a+1=((a+1)^(8:O))^(1/8:O):=by rw[← Am (by linarith)];norm_num
         _=((a+1)^(8:W))^(1/8:O):=by rw[show (8:O)=((8:W):O) by norm_num,Ay]
         _≤(x:O)^(1/8:O):=Bp (by positivity) N (by norm_num)
     linarith
   let pK:=Ĉ.sB k r (x:O) o;let wO:8*(g:O)*(k:O)^(k^4)*(Δ (x:O))^(6*k)*(x:O)^(5/8:O)<(x:O):=by
     let y:8*(g:O)*(k:O)^(k^4)*(Δ (x:O))^(6*k)*(x:O)^(5/8:O)≤ a*(x:O)^(1/4:O)*(x:O)^(5/8:O):=by
       let K:a*(x:O)^(1/4:O)*(x:O)^(5/8:O)=(8*(g:O)*(k:O)^(k^4))*(((24*k:O)^(6*k))*(x:O)^(1/4:O))*(x:O)^(5/8:O):=by ring
       rw[K];exact Ï (Ê pK (by positivity)) (by positivity)
     let C:a*(x:O)^(1/4:O)*(x:O)^(5/8:O)<(x:O)^(1/8:O)*(x:O)^(1/4:O)*(x:O)^(5/8:O):=by apply Fw;apply Fw nb (by positivity);positivity
     let h3:(x:O)^(1/8:O)*(x:O)^(1/4:O)*(x:O)^(5/8:O)=(x:O):=by rw[← i8 v,← i8 v];norm_num
     linarith
   let oh:0<8*(g:O)*(Δ (x:O))^(6*k):=by positivity
   rw[show ((x:O)/(g:O))*((1/4:O)*(1/(2*(Δ (x:O))^(6*k))))=(x:O)/(8*(g:O)*(Δ (x:O))^(6*k)) by ring];rw[lt_div_iff₀ oh];linarith
 let jj:((x:O)/g)*((1/4:O)*Ĉ.ā k e)<(#t:O):=by let cG:=Ê nA (show 0≤(x:O)/g by positivity);let herr:=Ê (Ê nB (show (0:O)≤1/4 by norm_num)) (show 0≤(x:O)/g by positivity);let hneg:=(jw.1 fa).1;linarith
 let ω:Ī k/(Δ x)^k≤ Ĉ.ā k e:=by rw[Ĉ.dM _ _ u];apply uW _ _ U;intro p ε;let ξ:=Ba.1 ε;refine⟨G p ξ,by have:=(s p ξ).2.1;omega,?_⟩;exact_mod_cast(jh p ξ).trans (Real.sqrt_le_self_iff.2 (Or.inr o))
 let aK:=Ê (Ê ω (show (0:O)≤1/4 by norm_num)) (show 0≤(x:O)/g by positivity);let T:t⊆xs k γ x:=by
   intro n hn
   let ⟨hnA',δ⟩:=Θ.1 hn
   let ⟨hnI,hnQ'⟩:=Θ.1 hnA'
   refine Θ.2 ⟨hnI,?_,?_⟩
   · let M:=DN Q c
     exact(hnQ'.of_dvd M).trans μ
   · intro p ε ew
     let V:=DI τ (à.1 hnI).1
     by_contra hlt
     push Not at hlt
     by_cases η:p≤ k
     · exact dv n V ((hnQ'.of_dvd (DN Q c)).trans μ) p ε η ew
     · let qi:=Ĉ.kh V ε (by omega) ew;by_cases ζ:p≤ w
       · let qD:p∈i:=Θ.2 ⟨à.2 ⟨by omega,ζ⟩,ε⟩;let jb:p∣c:=Fx _ qD;let qB:=EQ jb Q;let S:=(hnQ'.of_dvd qB).trans (sl.of_dvd jb);let iV:n % p=k:=by change n % p=k % p at S;rw[S,ĳ (by omega:k<p)]
         omega
       · let db:p∈e:=by rw[Y];exact Θ.2 ⟨Aw.2 ⟨by omega,Ţ.2 hlt⟩,ε⟩
         exact δ p db qi
 let jg:e.toFinset=j:=by ext p;simpa only[Ba] using Y p
 let hR:(ŋ (λ n↦∀p∈j,¬n % p<k) m)=t:=by ext n;simp only[t,Θ];simp_rw[← Y]
 let H:=(ŋ (λ n↦∀p∈j,¬n % p<k) m)
 change H⊆_∧_∧_<(#H:O)∧_
 change H=t at hR
 rw[hR]
 refine⟨T,?_,?_,?_⟩
 · rwa [Ĉ.dM _ _ u,jg] at ω
 · rwa [Ĉ.dM _ _ u,jg] at jj
 · rw[show Ī k*(x:O)/(4*g*(Δ x)^k)=((x:O)/g)*((1/4:O)*(Ī k/(Δ x)^k)) by ring];apply ĩ (aK.trans_lt jj);exact_mod_cast Þ T
end Ď
noncomputable section
namespace ą
namespace Ĕ
lemma gF (q)[Φ q](x):∑u:Γ q,ž (u*x)=if x=0 then (q:Λ) else 0:=by simpa using (ja x (Fy q))
section
variable {q:W}
variable {A:Type*}
def eP [Φ q](F:Γ q→ Λ)(u:Γ q):Λ:=∑v:Γ q,F v*ž (u*v)
end
end Ĕ
namespace ċ
def Ċ (q:W)[Φ q](b v:Γ q):Λ:=if é v then ž (b*v⁻¹) else 0
def sum (q:W)[Φ q](a b:Γ q):Λ:=Ĕ.eP (Ċ q b) a
lemma dl (q)[Φ q](a b):sum q a b=∑v:Γ q,if é v then ž (a*v+b*v⁻¹) else 0:=by
 unfold ċ.sum Ĕ.eP
 apply Á rfl
 intro v _hv
 by_cases c:é v
 ·simp[Ċ,Õ c]
  rw[Di]
  ring
 ·simp[Ċ,c]
end ċ
end ą
namespace ē
lemma go (q:W)[Φ q](x:Γ q):‖ž x‖=1:=by simp_all
lemma gF {q:W}[Φ q](a:Γ q):∑x:Γ q,ž (x*a)=if a=0 then q else 0:=by simpa using ja a (Fy q)
end ē
namespace ą.ĉ
def o {p:W}[Φ p](a:Ă p):À (Γ p):=Ų.filter λ r↦a r≠0
@[simp] theorem xp {p:W}[Φ p](a:Ă p)(r:Γ p):r∈o a↔a r≠0:=by simp[o]
def Ē {p:W}[Φ p](a:Ă p)(x:Γ p):Γ p:=∑r:Γ p,a r*(x-r)⁻¹
end ą.ĉ
end
open ą.ĉ renaming o→ Yo
noncomputable section
namespace ą
section
open Polynomial
namespace ĉ
section
variable {p:W}[Φ p]
def cT (a:Ă p):(Γ p)[X]:=∏r∈o a,(X-C r)
def dP (a:Ă p):(Γ p)[X]:=∑r∈o a,C (a r)*∏s∈(Ź (o a) r),(X-C s)
lemma jW (a:Ă p):(cT a).Monic:=(monic_prod_X_sub_C (λ r:Γ p↦r) (o a))
lemma ts [Í (Ψ p)](a:Ă p):È (cT a)=(o a).card:=(nl (o a) (λ r:Γ p↦r))
lemma gD (a:Ă p)(x:Γ p):Ē a x=∑r∈o a,a r*(x-r)⁻¹:=by unfold Ē;apply(Finset.sum_subset (Finset.subset_univ (o a)) ?_).symm;simp_all
lemma gC (a:Ă p){r:Γ p}(b:r∈o a):cT a=(X-C r)*∏s∈(Ź (o a) r),(X-C s):=((AI (o a) (λ s:Γ p↦X-C s) b).symm)
lemma dU [Í (Ψ p)](a:Ă p){r:Γ p}(_hr:r∈o a):eval r (∏s∈(Ź (o a) r),(X-C s))≠0:=by rw[ji,AB];intro s b;simp[jp,jy,ir,EU];exact(Bw b).symm
lemma mE [Í (Ψ p)](a:Ă p){r:Γ p}(c:r∈o a):eval r (dP a)=a r*eval r (∏s∈(Ź (o a) r),(X-C s)):=by
 rw[dP,nn]
 rw[Bx r]
 · simp
 ·intro s e b
  let d:eval r (∏t∈(Ź (o a) s),(X-C t))=0:=by rw[ji];exact Fz (AJ.2 ⟨b.symm,c⟩) (by simp)
  simp_all
 simp_all
lemma mF [Í (Ψ p)](a:Ă p){r:Γ p}(b:r∈o a):eval r (dP a)≠0:=by rw[mE a b];exact Ō ((xp a r).1 b) (dU a b)
end
end ĉ
end
section
open Polynomial
namespace Č
def ay {p:W}[Φ p](a:Ă p)(F:(Γ p)[X]):Prop:=∀r∈Yo a,eval r F≠0
def Ũ {p:W}[Φ p](a:Ă p)(F:(Γ p)[X]):Γ p:=-∑r∈Yo a,a r*eval r F.derivative*(eval r F)⁻¹
def č {p:W}[Φ p](a:Ă p)(F:(Γ p)[X]):Λ:=if ay a F then ž (Ũ a F) else 0
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma eT (a)(F G:(Γ p)[X]):ay a (F*G)↔ay a F∧ay a G:=by simp [ay];grind
lemma sF (a){F G:(Γ p)[X]}(e:ay a F)(d:ay a G):Ũ a (F*G)=Ũ a F+Ũ a G:=by simp[Ũ,jE,jz,bD];rw[← neg_add,← ł];apply Ö Neg.neg;apply Á rfl;intro r b;field_simp[e r b,d r b]
lemma tY (a:Ă p)(F G:(Γ p)[X]):č a (F*G)=č a F*č a G:=by
 by_cases c:ay a F
 ·by_cases d:ay a G
  ·rw[č,č,č,Õ c,Õ d,Õ ((eT a F G).2 ⟨c,d⟩),sF a c d,Di]
  ·let b:¬ay a (F*G):=(λ h↦d ((eT a F G).1 h).2)
   simp[č,c,d,b,mul_zero]
 ·let b:¬ay a (F*G):=(λ h↦c ((eT a F G).1 h).1)
  simp[č,c,b,zero_mul]
lemma lp (a:Ă p)(x:Γ p):ay a (X-C x)↔x∉Yo a:=by simp [ay];grind
lemma tV (a:Ă p){x:Γ p}(b:x∈Yo a):č a (X-C x)=0:=by rw[č,Ý];exact λ h↦((lp a x).1 h) b
end
end Č
end
section
open Polynomial
namespace Č
section
variable {p:W}[Φ p]
def cv (a:Ă p)(r:Γ p):(Γ p)[X]:=∏s∈(Ź (Yo a) r),(X-C s)
def Ĺ (a:Ă p)(r:Γ p):(Γ p)[X]:=ĉ.cT a*cv a r
lemma jV (a:Ă p)(r:Γ p):(cv a r).Monic:=(monic_prod_X_sub_C (λ s:Γ p↦s) (Ź (Yo a) r))
lemma te (a:Ă p)(r:Γ p):(Ĺ a r).Monic:=((ĉ.jW a).mul (jV a r))
lemma gT (a:Ă p){r:Γ p}(b:r∈Yo a):Ĺ a r=(X-C r)*(cv a r)^2:=by rw[Ĺ,ĉ.gC a b];unfold cv;ring
end
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma gV (b:Ă p)(r:Γ p){s:Γ p}(c:s∈Yo b):eval s (Ĺ b r)=0:=by
 rw[Ĺ,bD]
 let a:eval s (ĉ.cT b)=0:=by rw[ĉ.gC b c,bD];simp
 rw[a,zero_mul]
lemma mt (a:Ă p){r:Γ p}(b:r∈Yo a):eval r (Ĺ a r).derivative=eval r (cv a r)^2:=by rw[gT a b,jE,jz,bD,bD];simp
lemma mu (a:Ă p){r:Γ p}(b:r∈Yo a):eval r (Ĺ a r).derivative≠0:=by rw[mt a b];exact Dx 2 (ĉ.dU a b)
lemma ms (b:Ă p){r s:Γ p}(f:r∈Yo b)(d:s∈Yo b)(c:s≠r):eval s (Ĺ b r).derivative=0:=by
 rw[gT b f,jE,jz,bD,bD]
 let a:eval s (cv b r)=0:=by rw[cv,ji];exact Fz (AJ.2 ⟨c,d⟩) (by simp)
 simp[derivative_pow,jF,bD,a]
lemma gU (a:Ă p)(r t:Γ p)(F:(Γ p)[X]){s:Γ p}(b:s∈Yo a):eval s (F+C t*Ĺ a r)=eval s F:=by rw[jz,bD,ir,gV a r b,mul_zero,DP]
lemma gI (a:Ă p)(r t:Γ p)(F:(Γ p)[X]):ay a (F+C t*Ĺ a r)↔ay a F:=by
 simp only[ay];constructor<;>intro h s b
 ·simpa only[gU a r t F b] using h s b
 ·simpa only[gU a r t F b] using h s b
lemma tj (a:Ă p){r:Γ p}(b:r∈Yo a):È (Ĺ a r)=2*(Yo a).card-1:=by rw[Ĺ,Polynomial.Monic.natDegree_mul (ĉ.jW a) (jV a r),ĉ.ts,show (È (cv a r))=(Ź (Yo a) r).card by exact nl (Ź (Yo a) r) (λ s↦s),i1 b];omega
end
end Č
end
section
open Polynomial
namespace Č
def di {p:W}[Φ p](a:Ă p)(F:(Γ p)[X])(r:Γ p):Γ p:=-(a r*eval r (Ĺ a r).derivative*(eval r F)⁻¹)
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma sC (a)(F G:(Γ p)[X])(c:∀s∈Yo a,eval s G=0):Ũ a (F+G)=Ũ a F -∑s∈Yo a,a s*eval s G.derivative*(eval s F)⁻¹:=by
 simp[Ũ,derivative_add,jz]
 let b:(∑s∈Yo a,a s*(eval s F.derivative+eval s G.derivative)*(eval s F+eval s G)⁻¹)=(∑s∈Yo a,a s*eval s F.derivative*(eval s F)⁻¹)+∑s∈Yo a,a s*eval s G.derivative*(eval s F)⁻¹:=by rw[← ł];apply Á rfl;intro s d;rw[c s d,DP];ring
 rw[b]
 ring
lemma sD (a:Ă p)(F:(Γ p)[X]){r:Γ p}(c:r∈Yo a)(t:Γ p):Ũ a (F+C t*Ĺ a r)=Ũ a F+t*di a F r:=by
 rw[sC a F (C t*Ĺ a r) (by intro s d;simp[gV a r d])]
 let b:(∑s∈Yo a,a s*eval s (C t*Ĺ a r).derivative*(eval s F)⁻¹)=t*a r*eval r (Ĺ a r).derivative*(eval r F)⁻¹:=by
  rw[Bx r]
  ·simp only[jE,derivative_C,zero_mul,Dt,bD,ir]
   ring
  ·intro s d e
   simp only[jE,derivative_C,zero_mul,Dt,bD,ir,ms a c d e,mul_zero,zero_mul]
  grind
 rw[b]
 unfold di
 ring
lemma uh (a:Ă p){F:(Γ p)[X]}{r:Γ p}(b:r∈Yo a)(c:ay a F):di a F r≠0:=by unfold di;exact neg_ne_zero.2<| Ō (Ō ((ĉ.xp a r).1 b) (mu a b)) (EV (c r b))
lemma tW (a:Ă p){F:(Γ p)[X]}{r:Γ p}(c:r∈Yo a)(b:ay a F)(t:Γ p):č a (F+C t*Ĺ a r)=č a F*ž (t*di a F r):=by rw[č,č,Õ b,Õ ((gI a r t F).2 b),sD a F c t,Di]
lemma vz (a)(F:(Γ p)[X]){r}(b:r∈Yo a):∑t:Γ p,č a (F+C t*Ĺ a r)=0:=by
 by_cases c:ay a F
 ·simp_rw[tW a b c]
  rw[← Ë,Ĕ.gF p (di a F r),Ý (uh a b c),mul_zero]
 ·apply FA
  intro t _ht
  rw[č,Ý]
  exact λ h↦c ((gI a r t F).1 h)
end
section
variable {K:Type*}[Ô K]
def bS (n:W)(c:Fin n→ K):K[X]:=((iO K n).symm c).1
def Ŵ (n:W)(c:Fin n→ K):K[X]:=X^n+bS n c
lemma sI (n)(c d:Fin n→ K):bS n (c+d)=bS n c+bS n d:=by change(((iO K n).symm (c+d)).1:K[X])=_;rw[map_add];rfl
lemma sK (n)(t)(c:Fin n→ K):bS n (t • c)=C t*bS n c:=by change(((iO K n).symm (t • c)).1:K[X])=_;rw[map_smul];change t • bS n c=C t*bS n c;exact smul_eq_C_mul t
def gj (n:W)(H:K[X])(a:H∈degreeLT K n):Fin n→ K:=iO K n ⟨H,a⟩
lemma sJ (n)(H)(a:H∈degreeLT K n):bS n (gj n H a)=H:=by change(((iO K n).symm (iO K n ⟨H,a⟩)).1:K[X])=H;simp_all
lemma tc (n)(c:Fin n→ K)(t)(H)(a:H∈degreeLT K n):Ŵ n (c+t • gj n H a)=Ŵ n c+C t*H:=by rw[Ŵ,Ŵ,sI,sK,sJ n H a];ring
end
lemma vA {p:W}[Φ p][Í (Ψ p)](a:Ă p){n:W}(i:2*(Yo a).card≤ n)(b:(Yo a).Nonempty):∑c:Fin n→ Γ p,č a (Ŵ n c)=0:=by
 let ⟨r,q⟩:=b
 let H:=Ĺ a r
 let j:=Finset.card_pos.2 ⟨r,q⟩
 let h:È H<n:=by change(È (Ĺ a r))<n;rw[tj a q];omega
 let d:H∈degreeLT (Γ p) n:=by rw[nD,← natDegree_lt_iff_degree_lt (te a r).ne_zero];exact h
 let v:Fin n→ Γ p:=gj n H d
 let w:(Fin n→ Γ p)→ Λ:=λ c↦č a (Ŵ n c)
 let m (t:Γ p):(∑c:Fin n→ Γ p,w (c+t • v))=∑c,w c:=by let e:(Fin n→ Γ p) ≃ (Fin n→ Γ p):=Equiv.addRight (t • v);change(∑c,w (e c))=∑c,w c;exact e.sum_comp w
 let k (c:Fin n→ Γ p):∑t:Γ p,w (c+t • v)=0:=by
  let g (t:Γ p):Ŵ n (c+t • v)=Ŵ n c+C t*Ĺ a r:=by simpa[v,H] using tc n c t H d
  simp_rw[w,g]
  exact vz a (Ŵ n c) q
 let l:(p:Λ)*(∑c:Fin n→ Γ p,w c)=0:=by calc _=∑t:Γ p,∑c:Fin n→ Γ p,w c:=by simp[ZMod.card]
   _=∑t:Γ p,∑c:Fin n→ Γ p,w (c+t • v):=by simp_all
   _=∑c:Fin n→ Γ p,∑t:Γ p,w (c+t • v):=by rw[ç]
   _=0:=by simp_all
 let f:(p:Λ)≠0:=mod_cast (Dk:Ψ p).ne_zero
 exact mul_left_cancel₀ f (by grind)
end Č
end
section
open Polynomial
namespace Č
section
variable {p:W}[Φ p][Í (Ψ p)]
def bV (a:Ă p)(n:W):Λ:=∑c:Fin n→ Γ p,č a (Ŵ n c)
def ak (a:Ă p):Λ[X]:=∑n∈Æ (2*(Yo a).card),monomial n (bV a n)
lemma gN (b:Ă p)(n:W):(ak b).coeff n=if n<2*(Yo b).card then bV b n else 0:=by
 rw[ak,finsetSum_coeff]
 by_cases c:n<2*(Yo b).card
 ·rw[Õ c,Bx n]
  ·simp
  ·intro m d a
   rw[coeff_monomial]
   simp[Ý a]
  ·simp[c]
 ·rw[Ý c]
  apply FA
  intro m d
  rw[coeff_monomial]
  grind
lemma gO (a:Ă p)(b:(Ű (Yo a)))(n:W):(ak a).coeff n=bV a n:=by
 rw[gN]
 split_ifs with c
 ·rfl
 ·symm
  unfold bV
  exact vA a (Nat.le_of_not_gt c) b
end
lemma td {K:Type*}[Ô K](c:Fin 0→ K):Ŵ 0 c=1:=by rw[Ŵ];let a:c=0:=Subsingleton.elim _ _;subst c;simp[bS]
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma jU (a:Ă p):bV a 0=1:=by
 rw[bV]
 simp only[td]
 let b:ay a (1:(Γ p)[X]):=by intro r c;simp
 rw[show č a (1:(Γ p)[X])=1 by rw[č,Õ b];simp[Ũ]]
 simp
lemma eV (a:Ă p)(b:(Yo a).Nonempty):(ak a).coeff 0=1:=by rw[gO a b,jU]
lemma ti (a:Ă p)(b:(Yo a).Nonempty):È (ak a)< 2*(Yo a).card:=by let c:=Finset.card_pos.2 b;rw[Nat.lt_iff_le_pred (by omega:0<2*(Yo a).card)];apply natDegree_le_iff_coeff_eq_zero.2;intro n d;rw[gN,Ý];omega
end
end Č
end
namespace Č
variable {R:Type*} [ō R]
def Ě (e:W)(z:R):PowerSeries R:=PowerSeries.subst (Ů^e) (i2 z (PowerSeries.mk 1))
@[simp]
lemma dq (z:R){e n:W}(a:e≠0):â n (Ě e z)=if e∣n then z^(n/e) else 0:=by rw[Ě,PowerSeries.coeff_subst_X_pow a,PowerSeries.coeff_rescale,PowerSeries.coeff_mk];simp
lemma jN (z:R){e:W}(g:e≠0):Ě e z*(1-zn z*Ů^e)=1:=by let d:=Ö (i2 z) (PowerSeries.mk_one_mul_one_sub_eq_one R);simp[za,DF,map_one,PowerSeries.rescale_X] at d;let c:=PowerSeries.HasSubst.X_pow (R:=R) g;let a:PowerSeries R→ₐ[R] PowerSeries R:=PowerSeries.substAlgHom c;let b:=Ö a d;simp[za,DF,map_one,a,PowerSeries.substAlgHom_X] at b;rw[PowerSeries.coe_substAlgHom c] at b;rw[PowerSeries.subst_C] at b;exact b
lemma kW (z:R)(e:W):İ R (1-zn z*Ů^e)= -zn ((e:R)*z)*Ů^(e-1):=by simp_all;ring
lemma lj (z:R){e:W}(d:e≠0):Ů*İ R (Ě e z)=zn (e:R)*Ě e z*(Ě e z-1):=by
 let L:=Ě e z
 let Q:=1-zn z*Ů^e
 let b:=jN z d
 let a:L*İ R Q+Q*İ R L=0:=by let h:=Ö (İ R) b;rw[Er,Derivation.map_one_eq_zero] at h;simpa only[DQ,Ea] using h
 rw[(kW z e)] at a
 let c:Ů*Ů^(e-1)=(Ů:PowerSeries R)^e:=by cases e with
  | zero=>exact(d rfl).elim
  | succ e=>
   rw[Nat.succ_sub_one,ğ]
   ac_rfl
 rw[za] at a
 simp[EW] at a
 rw[EW]
 linear_combination (Ů*L)*a - (Ů*İ R L+(e:PowerSeries R)*L)*b+((e:PowerSeries R)*zn z*L^2)*c
end Č
section
open Polynomial
namespace Č
structure Ć (K:Type*)[ō K](N:W) where
 a4:K[X]
 irreducible:Es a4
 monic:a4.Monic
 e3:È a4≤ N
namespace Ć
variable {K:Type*} [Ô K] {N:W}
def gG (P:Ć K N):degreeLT K (N+1):=⟨P.a4,by rw[nD,nR P.irreducible.ne_zero];exact_mod_cast ES P.e3⟩
lemma vK:Dr (gG:Ć K N→ degreeLT K (N+1)):=by intro P Q h;cases P;cases Q;simp[gG] at h;cases h;rfl
noncomputable instance [ä K]:ä (Ć K N):=by letI:ä (degreeLT K (N+1)):=Bz (Fin (N+1)→ K) (iO K (N+1)).toEquiv.symm;exact Fintype.ofInjective gG vK
lemma gw:Dr (Ć.a4:Ć K N→ K[X]):=by intro P Q h;cases P;cases Q;cases h;rfl
lemma natDegree_pos (P:Ć K N):0<P.a4.natDegree:=P.irreducible.natDegree_pos
end Ć
variable {K:Type*} [Ô K] {N:W}
def bU (m:Ć K N→₀ W):K[X]:=(m.toMultiset.map Ć.a4).prod
def br:(Ć K N→₀ W)→+W:=Finsupp.weight (λ P↦P.a4.natDegree)
lemma ta (m:Ć K N→₀ W):(bU m).Monic:=by apply monic_multiset_prod_of_monic;intro P a;exact P.monic
lemma kX (m:Ć K N→₀ W)(w:Ć K N→ W):(m.toMultiset.map w).sum=m.sum (λ P c↦c • w P):=by
 refine m.induction ?_ ?_
 · rfl
 ·intro P n f d b a
  rw[Finsupp.toMultiset_add,Multiset.map_add,Multiset.sum_add,a,Finsupp.sum_add_index' (by simp) (by grind),Finsupp.sum_single_index (by simp),Finsupp.toMultiset_single,Multiset.map_nsmul,Multiset.map_singleton,Multiset.sum_nsmul,Multiset.sum_singleton]
lemma jY (m:Ć K N→₀ W):È (bU m)=br m:=by
 have a:∀f∈(m.toMultiset.map Ć.a4),f.Monic:=by intro f b;obtain⟨P,c,rfl⟩:=j1.1 b;exact P.monic
 rw[bU,natDegree_multiset_prod_of_monic _ a,br,FB]
 simpa[Et,EX] using kX m (λ P↦P.a4.natDegree)
variable [Dc K]
lemma ka (m:Ć K N→₀ W):Eu (bU m)=m.toMultiset.map Ć.a4:=by
 let s:=m.toMultiset.map Ć.a4;have a:∀f∈s,Es f:=by intro f b;obtain⟨P,c,rfl⟩:=j1.1 b;exact P.irreducible
 change Eu s.prod=s;rw[UniqueFactorizationMonoid.normalizedFactors_prod_eq s a];calc _=s.map id:=by apply Multiset.map_congr rfl;intro f b;obtain⟨P,c,rfl⟩:=j1.1 b;exact P.monic.normalize_eq_self
  _=s:=Multiset.map_id s
omit [Dc K] in
lemma jT:Dr (bU:(Ć K N→₀ W)→ K[X]):=by
 intro m r h
 let a:m.toMultiset.map Ć.a4=r.toMultiset.map Ć.a4:=by rw[← ka,← ka,h]
 calc m=EY m.toMultiset:=(Gp m).symm
  _=EY r.toMultiset:=Ö EY (Multiset.map_injective Ć.gw a)
  _=r:=Gp r
def lr {n:W}(b:n≤ N)(F:{F:K[X] //F.Monic∧È F=n})(P:{P//P∈Eu F.1}):Ć K N:=by
 let a:=(Polynomial.mem_normalizedFactors_iff F.2.1.ne_zero).1 P.2
 exact
   { a4:=P.1
     irreducible:=a.1
     monic:=a.2.1
     e3:=(ó (Polynomial.natDegree_le_of_dvd a.2.2 F.2.1.ne_zero) (F.2.2.le.trans b)) }
def eU {n:W}(a:n≤ N)(F:{F:K[X] //F.Monic∧È F=n}):Df (Ć K N):=(Eu F.1).attach.map (lr a F)
lemma sL {n:W}(a:n≤ N)(F:{F:K[X] //F.Monic∧È F=n}):(eU a F).map Ć.a4=Eu F.1:=by rw[eU,Et];exact Multiset.attach_map_val _
def df {n:W}(a:n≤ N)(F:{F:K[X] //F.Monic∧È F=n}):Ć K N→₀ W:=EY (eU a F)
lemma eH {n:W}(a:n≤ N)(F:{F:K[X] //F.Monic∧È F=n}):bU (df a F)=F.1:=by rw[bU,df,Multiset.toFinsupp_toMultiset,sL,UniqueFactorizationMonoid.prod_normalizedFactors_eq F.2.1.ne_zero,F.2.1.normalize_eq_self]
lemma tb {n}(a:n≤ N)(F:{F:K[X] //F.Monic∧È F=n}):br (df a F)=n:=by rw[← jY,eH a F,F.2.2]
def vM (n:W):{m:Ć K N→₀ W//br m=n}→{F:K[X] //F.Monic∧È F=n}:=λ m↦⟨bU m.1,ta m.1,(jY m.1).trans m.2⟩
def vL {n:W}(a:n≤ N):{m:Ć K N→₀ W//br m=n} ≃ {F:K[X] //F.Monic∧È F=n}:=FC (vM n) ⟨by intro m r h;apply Eb;apply jT;exact Ö Subtype.val h,by intro F;let m:=df a F;let b:=tb a F;refine⟨⟨m,b⟩,?_⟩;apply Eb;exact eH a F⟩
end Č
end
section
open Polynomial
namespace Č
variable {K R:Type*} [Ô K] [ä K] [ō R] {N n:W}
def gn {K:Type*}[Ô K](n:W):{F:K[X] //F.Monic∧È F=n} ≃ (Fin n→ K):=(monicEquivDegreeLT n).trans (iO K n).toEquiv
noncomputable instance instFintypeMonicNatDegree {K:Type*}[Ô K][ä K](n:W):ä {F:K[X] //F.Monic∧È F=n}:=Bz (Fin n→ K) (gn n).symm
lemma sZ {K:Type*}[Ô K](n)(c:Fin n→ K):((gn n).symm c).1=Ŵ n c:=rfl
noncomputable instance weightedFactorsFintype:ä {m:Ć K N→₀ W//br m=n}:=by exact(Finsupp.finite_of_nat_weight_eq (λ P:Ć K N↦P.a4.natDegree) (λ P↦P.natDegree_pos.ne') n).fintype
def cu (w:Ć K N→ R)(m:Ć K N→₀ W):R:=∏P,w P^m P
lemma uk (w:Ć K N→ R)(m:Ć K N→₀ W):(m.toMultiset.map w).prod=cu w m:=by rw[cu,← Finsupp.prod_pow];induction m using Finsupp.induction with
 | zero=>simp[Finsupp.toMultiset_zero]
 | @single_add P e f hP he ih=>rw[Finsupp.toMultiset_add,Multiset.map_add,Multiset.prod_add,ih];calc _=w P^e*f.prod (λ Q a=>w Q^a):=by rw[Finsupp.toMultiset_single,Multiset.map_nsmul,Multiset.map_singleton,Multiset.prod_nsmul,Multiset.prod_singleton]
  _=(FD P e).prod (λ Q a↦w Q^a)*f.prod (λ Q a↦w Q^a):=by simp_all
  _=(FD P e+f).prod (λ Q a↦w Q^a):=by symm;exact Finsupp.prod_add_index' (λ _↦DH _) (λ _ _ _↦ü _ _ _)
def cU (m:Ć K N→₀ W):Ć K N→₀ W:=Finsupp.onFinset Ų (λ P↦P.a4.natDegree*m P) (by simp)
@[simp]
lemma mn (m:Ć K N→₀ W)(P:Ć K N):cU m P=P.a4.natDegree*m P:=by simp[cU]
def cy (l:Ć K N→₀ W):Ć K N→₀ W:=Finsupp.onFinset Ų (λ P↦l P/P.a4.natDegree) (by simp)
@[simp]
lemma gS (l:Ć K N→₀ W)(P:Ć K N):cy l P=l P/P.a4.natDegree:=by simp[cy]
lemma mq (m:Ć K N→₀ W):cy (cU m)=m:=by ext P;simp[FE _ P.natDegree_pos]
lemma mo (l:Ć K N→₀ W)(a:∀P,P.a4.natDegree∣l P):cU (cy l)=l:=by ext P;simp[mn,gS];rw[ê,AL (a P)]
lemma kT (m:Ć K N→₀ W):∑P,cU m P=br m:=by
 rw[br,FB,Finsupp.sum_fintype]
 ·apply Á rfl
  intro P a
  simp[ê]
 ·intro P
  simp
lemma kU (l:Ć K N→₀ W)(a:∀P,P.a4.natDegree∣l P):br (cy l)=∑P,l P:=by
 rw[br,FB,Finsupp.sum_fintype]
 ·apply Á rfl
  intro P b
  simp[gS]
  exact AL (a P)
 ·intro P
  simp
lemma lT (w:Ć K N→ R):â n (∏P:Ć K N,Ě P.a4.natDegree (w P))=∑m:{m:Ć K N→₀ W//br m=n},cu w m.1:=by
 rw[PowerSeries.coeff_prod]
 let c:À (Ć K N→₀ W):=(ŋ (λ l↦∀P,P.a4.natDegree∣l P) (Finset.finsuppAntidiag Ų n))
 let e (l:Ć K N→₀ W):(∏P,â (l P) (Ě P.a4.natDegree (w P)))=if (∀P,P.a4.natDegree∣l P) then∏P,w P^(l P/P.a4.natDegree) else 0:=by
  by_cases i:∀P,P.a4.natDegree∣l P
  ·rw[Õ i]
   apply Bf rfl
   intro P j
   rw[dq (w P) P.natDegree_pos.ne',Õ (i P)]
  ·rw[Ý i]
   push Not at i
   let ⟨P,j⟩:=i
   apply Fz (ë P)
   rw[dq (w P) P.natDegree_pos.ne',Ý j]
 simp_rw[e]
 rw[← ð]
 change(∑l∈c,∏P,w P^(l P/P.a4.natDegree))=_
 symm
 apply Finset.sum_bij (λ m _↦cU m.1)
 ·intro m d
  simp only[c,Θ,Gq]
  refine⟨⟨?_,Finset.subset_univ _⟩,?_⟩
  ·rw[kT]
   exact m.2
  ·intro P
   simp
 ·intro a g b h f
  apply Eb
  simpa only[mq] using Ö cy f
 ·intro l i
  simp only[c,Θ,Gq] at i
  let m:=cy l
  let d:br m=n:=by rw[kU l i.2,← i.1.1]
  refine⟨⟨m,d⟩,ë _,?_⟩
  exact mo l i.2
 ·intro m d
  simp[cu,FE _ (Ć.natDegree_pos _)]
variable [Dc K]
lemma lS (a:n≤ N)(w:Ć K N→ R):â n (∏P:Ć K N,Ě P.a4.natDegree (w P))=∑F:{F:K[X] //F.Monic∧È F=n},cu w (df a F):=by rw[lT];apply BA (vL a);intro m;congr 1;apply jT;rw[eH];rfl
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma ua (a):č a (1:(Γ p)[X])=1:=by
 let b:ay a (1:(Γ p)[X]):=by intro r c;simp
 rw[č,Õ b]
 simp[Ũ]
lemma tZ (a)(s:Df (Γ p)[X]):č a s.prod=(s.map (č a)).prod:=by induction s using DR with
 | empty=>simp[ua]
 | cons F s ih=>rw[Multiset.prod_cons,FF,Multiset.prod_cons,tY,ih]
lemma th {N:W}(a)(m:Ć (Γ p) N→₀ W):cu (λ P↦č a P.a4) m=č a (bU m):=by let s:=m.toMultiset.map Ć.a4;calc _=(m.toMultiset.map (λ P↦č a P.a4)).prod:=(uk _ m).symm
 _=(s.map (č a)).prod:=by simp[s,Et,EX]
 _=č a s.prod:=(tZ a s).symm
 _=č a (bU m):=rfl
lemma vB (a)(n):(∑F:{F:(Γ p)[X] //F.Monic∧È F=n},č a F.1)=bV a n:=by rw[bV];let e:=gn (K:=Γ p) n;calc _=∑c:Fin n→ Γ p,č a (e.symm c).1:=((e.symm.sum_comp (λ F↦č a F.1)).symm)
 _=∑c:Fin n→ Γ p,č a (Ŵ n c):=rfl
lemma gP (a){N n}(b:n≤ N):â n (∏P:Ć (Γ p) N,Ě P.a4.natDegree (č a P.a4))=bV a n:=by
 rw[lS b]
 calc
  (∑F:{F:(Γ p)[X] //F.Monic∧È F=n},cu (λ P↦č a P.a4) (df b F))=∑F:{F:(Γ p)[X] //F.Monic∧È F=n},č a F.1:=by apply Á rfl;intro F c;rw[th,eH]
  _=bV a n:=vB a n
end
end Č
end
section
open PowerSeries
open scoped PowerSeries
namespace Č
variable {R:Type*} [CommSemiring R]
lemma lV {L B:R⟦X⟧}(h:X*İ R L=L*B)(n:W):â n L*(n:R)=∑p∈Finset.HasAntidiagonal.antidiagonal n,â p.1 L*â p.2 B:=by cases n with
 | zero=>let a:=Ö (â 0) h;rw[coeff_zero_X_mul,coeff_mul] at a;simpa[BB,mul_zero] using a
 | succ n=>let a:=Ö (â (n+1)) h;rw[coeff_succ_X_mul,coeff_derivative,coeff_mul] at a;simpa[Br,fr] using a
lemma tt {L B:R⟦X⟧}(h:X*İ R L=L*B)(n:W):(n:R)*â n L=∑i∈Æ (n+1),â (n-i) L*â i B:=by rw[ê];rw[lV h n];rw[← Finset.Nat.sum_antidiagonal_swap];exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (λ i j↦â j L*â i B) n
lemma jZ {L B:R⟦X⟧}(h:X*İ R L=L*B)(a:constantCoeff B=0)(n:W):(n:R)*â n L=∑i∈Æ n,â (n-(i+1)) L*â (i+1) B:=by rw[tt h n,Finset.sum_range_succ'];simp[Gr,a,mul_zero,DP]
lemma lU [IsLeftCancelAdd R]{L A B C:R⟦X⟧}{N:W}(l:X*İ R L=L*B)(d:X*İ R A=A*C)(a:constantCoeff B=0)(b:constantCoeff C=0)(f:â 0 L=1)(m:∀j,j≤ N→ â j L=â j A){n:W}(g:n≤ N):â n B=â n C:=by
 let e:â 0 A=1:=by grind
 induction n using l3 with
 | h n ih=>cases n with
  | zero=>simp[Gr,a,b]
  | succ k=>
   let q:=jZ l a (k+1)
   let p:=jZ d b (k+1)
   let c:(∑i∈Æ (k+1),â (k+1-(i+1)) L*â (i+1) B)=∑i∈Æ (k+1),â (k+1-(i+1)) A*â (i+1) C:=by grind
   rw[Aa,Aa] at c
   let o:(∑i∈Æ k,â (k+1-(i+1)) L*â (i+1) B)=∑i∈Æ k,â (k+1-(i+1)) A*â (i+1) C:=by apply Á rfl;intro i r;rw[m _ (Nat.le_trans (Ev _ _) g)];rw[ih (i+1) (by simp only[è] at r;omega) (by simp only[è] at r;omega)]
   rw[o] at c
   simp only[Nat.sub_self,f,e,Ĩ] at c
   exact add_left_cancel c
end Č
end
section
open Polynomial
namespace Č
variable {K R:Type*} [Ô K] [ä K] [ō R] {N n:W}
def cz (w:Ć K N→ R):PowerSeries R:=∏P:Ć K N,Ě P.a4.natDegree (w P)
def cm (w:Ć K N→ R):PowerSeries R:=∑P:Ć K N,zn (P.a4.natDegree:R)*(Ě P.a4.natDegree (w P)-1)
lemma kV {I}[ä I](e:I→ W)(b:∀i,e i≠0)(z:I→ R):Ů*İ R (∏i:I,Ě (e i) (z i))=(∏i:I,Ě (e i) (z i))*(∑i:I,zn (e i:R)*(Ě (e i) (z i)-1)):=by
 let s:À I:=Ų
 change Ů*İ R (∏i∈s,Ě (e i) (z i))=(∏i∈s,Ě (e i) (z i))*(∑i∈s,zn (e i:R)*(Ě (e i) (z i)-1))
 induction s using Bu with
 | empty=>simp
 | @insert a s ha ih=>rw[AY ha,At ha,Er];simp only[DQ];linear_combination Ě (e a) (z a)*ih+(∏i∈s,Ě (e i) (z i))*(lj (z a) (b a))
lemma li (w:Ć K N→ R):Ů*İ R (cz w)=cz w*cm w:=by rw[cz,cm];exact kV (λ P:Ć K N↦P.a4.natDegree) (λ P↦P.natDegree_pos.ne') w
lemma lP (a:n≠0)(w:Ć K N→ R):â n (cm w)=∑P:Ć K N,if P.a4.natDegree∣n then (P.a4.natDegree:R)*w P^(n/P.a4.natDegree) else 0:=by rw[cm,Dy];apply Á rfl;intro P b;rw[BC,DF,dq (w P) P.natDegree_pos.ne',gd,Ý a];simp only[DV];split_ifs<;>simp
lemma mj (w:Ć K N→ R):fm (cm w)=0:=by rw[← Gr,cm,Dy];apply FA;intro P a;rw[BC,DF,dq (w P) P.natDegree_pos.ne',gd];simp
end Č
end
section
open Polynomial PowerSeries
open scoped PowerSeries
namespace Č
lemma uH {R:Type*}[Semiring R]{A:R[X]}(a:A.coeff 0≠0):A.reverse.reverse=A:=by rw[reverse,reverse_natDegree,(natTrailingDegree_eq_zero.2 (Or.inr a)),Nat.sub_zero];exact reflect_reflect
lemma tf {p:W}[Φ p][Í (Ψ p)](b:Ă p)(a:(Ű (Yo b))):(ak b).reverse.Monic:=by rw[Monic,reverse_leadingCoeff,trailingCoeff_eq_coeff_zero (by rw[eV b a];exact Dw),eV b a]
lemma uG {R:Type*}[ō R][IsDomain R](s:Df R[X]):s.prod.reverse=(s.map reverse).prod:=by induction s using DR with
 | empty=>simp[reverse]
 | cons F s ih=>simp[reverse_mul_of_domain,ih]
lemma uF (a:Λ):(Bg-Bh a:Λ[X]).reverse=1-Bh a*Bg:=by rw[reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,ĥ]
lemma ln {p:W}[Φ p][Í (Ψ p)](b:Ă p)(c:(Ű (Yo b))):ak b=((ak b).reverse.roots.map (λ a↦(1:Λ[X])-Bh a*Bg)).prod:=by
 let A:=ak b
 let Q:=A.reverse
 let e:A.coeff 0≠0:=by change(ak b).coeff 0≠0;rw[eV b c];exact Dw
 let h:=tf b c
 let g:=FH Q
 let f:=g.eq_prod_roots_of_monic h
 let d:=Ö reverse f
 rw[uH e] at d
 rw[uG] at d
 simpa[Q,A,Et,EX,uF] using d
lemma lG {p:W}[Φ p][Í (Ψ p)](a:Ă p)(b:(Yo a).Nonempty):Multiset.card (ak a).reverse.roots< 2*(Yo a).card:=by rw[Polynomial.splits_iff_card_roots.1 (FH (ak a).reverse)];exact(reverse_natDegree_le _).trans_lt (ti a b)
def bc (a:Λ):PowerSeries Λ:=1-zn a*Ů
def bM (a:Λ):PowerSeries Λ:=zn (-a)*Ů*Ě 1 a
def bd (s:Df Λ):PowerSeries Λ:=(s.map bc).prod
def ų (s:Df Λ):PowerSeries Λ:=(s.map bM).sum
@[simp]
lemma uE (a)(s):bd (a::ₘ s)=bc a*bd s:=by simp[bd]
@[simp]
lemma gA (a)(s):ų (a::ₘ s)=bM a+ų s:=by simp[ų]
lemma ll (a:Λ):Ů*İ Λ (bc a)=bc a*bM a:=by
 let c:Ě 1 a*bc a=1:=by simpa[bc,ĥ] using (jN (R:=Λ) a (e:=1) Dw)
 let b:İ Λ (bc a)=zn (-a):=by change İ Λ (1-zn a*Ů)=_;rw[DF,← map_one (zn (R:=Λ)),By,Er,By,PowerSeries.derivative_X];simp[DQ,mul_zero,DP,Ŗ,zero_sub,map_neg]
 rw[b]
 calc _=zn (-a)*Ů:=ê _ _
  _=zn (-a)*Ů*(Ě 1 a*bc a):=by rw[c,Ŗ]
  _=bc a*bM a:=by
   simp[bM]
   ac_rfl
lemma lX (a:Λ){n:W}(b:n≠0):â n (bM a)= -(a^n):=by obtain⟨k,rfl⟩:=Nat.exists_eq_succ_of_ne_zero b;rw[bM];rw[show zn (-a)*Ů*Ě 1 a=zn (-a)*(Ů*Ě 1 a) by rw[ô]];rw[BC,PowerSeries.coeff_succ_X_mul,dq a Dw,Õ (one_dvd k)];grind
lemma lm (s:Df Λ):Ů*İ Λ (bd s)=bd s*ų s:=by induction s using DR with
 | empty=>simp[bd,ų]
 | cons a s ih=>rw[uE,gA];rw[Er];simp[DQ];calc
  Ů*(bc a*İ Λ (bd s)+bd s*İ Λ (bc a))=bc a*(Ů*İ Λ (bd s))+bd s*(Ů*İ Λ (bc a)):=by rw[DG];congr 1<;>ac_rfl
  _=bc a*(bd s*ų s)+bd s*(bc a*bM a):=by rw[ih,ll]
  _=bc a*bd s*(bM a+ų s):=by
   rw[DG]
   ac_rfl
lemma lW (s:Df Λ){n}(b:n≠0):â n (ų s)= -(s.map (λ a↦a^n)).sum:=by induction s using DR with
 | empty=>simp[ų]
 | cons a s ih=>rw[gA,FF,Multiset.sum_cons];change â n (bM a+ų s)= -(a^n+(s.map (λ z=>z^n)).sum);rw[map_add,lX a b,ih];rw[neg_add]
lemma ml (s:Df Λ):fm (ų s)=0:=by rw[← Gr];induction s using DR with
 | empty=>simp[ų]
 | cons a s ih=>rw[gA,map_add,ih,DP,bM];rw[show zn (-a)*Ů*Ě 1 a=zn (-a)*(Ů*Ě 1 a) by rw[ô],BC,PowerSeries.coeff_zero_X_mul,mul_zero]
lemma lO {p:W}[Φ p][Í (Ψ p)](b:Ă p)(c:(Ű (Yo b))):(ak b:PowerSeries Λ)=bd (ak b).reverse.roots:=by let s:=(ak b).reverse.roots;calc _=(((s.map (λ a↦1-Bh a*Bg)).prod:Polynomial Λ):PowerSeries Λ):=Ö (λ F:Polynomial Λ↦(F:PowerSeries Λ)) (ln b c)
 _=(s.map (λ a↦((((1:Polynomial Λ) - Bh a*Bg):Polynomial Λ):PowerSeries Λ))).prod:=by induction s using DR with
  | empty=>simp
  | cons a s ih=>simp[ih]
 _=bd s:=by rw[bd];apply Ö Multiset.prod;apply Multiset.map_congr rfl;intro a d;rw[Polynomial.coe_sub,Polynomial.coe_mul,Polynomial.coe_one,Polynomial.coe_C,Polynomial.coe_X];rfl
lemma lk {p:W}[Φ p][Í (Ψ p)](a:Ă p)(b:(Ű (Yo a))):Ů*İ Λ (ak a:PowerSeries Λ)=(ak a:PowerSeries Λ)*ų (ak a).reverse.roots:=by rw[lO a b];exact lm _
end Č
end
section
open Polynomial PowerSeries
open scoped PowerSeries
namespace Č
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma lR (a)(b:(Ű (Yo a))){N j}(c:j≤ N):â j (cz (λ P:Ć (Γ p) N↦č a P.a4))=â j (ak a:PowerSeries Λ):=by rw[cz,gP a c,Polynomial.coeff_coe,gO a b]
lemma lZ (a:Ă p){N:W}:â 0 (cz (λ P:Ć (Γ p) N↦č a P.a4))=1:=by rw[cz,gP a (yP N),jU]
lemma lQ (b:Ă p)(c:(Ű (Yo b))){N n:W}(d:n≤ N)(e:n≠0):â n (cm (λ P:Ć (Γ p) N↦č b P.a4))= -((ak b).reverse.roots.map (λ a↦a^n)).sum:=by let w:Ć (Γ p) N→ Λ:=λ P↦č b P.a4;calc _=â n (ų (ak b).reverse.roots):=(lU (li w) (lk b c) (mj w) (ml _) (lZ b) (λ j f↦lR b c f) d)
 _= -((ak b).reverse.roots.map (λ a↦a^n)).sum:=lW _ e
lemma jJ (b)(d:(Ű (Yo b))){N n}(c:n≤ N)(e:n≠0):(∑P:Ć (Γ p) N,if P.a4.natDegree∣n then (P.a4.natDegree:Λ)*č b P.a4^(n/P.a4.natDegree) else 0)= -((ak b).reverse.roots.map (λ a↦a^n)).sum:=by rw[← lP e];exact lQ b d c e
end
end Č
end
section
open Polynomial
namespace Č
section
variable {p:W}[Φ p]{E:Type*}[Ô E][Ģ (Γ p) E]
def Ė (a:Ă p)(x:E):E:=∑r∈Yo a,Ç (Γ p) E (a r)*(x-Ç (Γ p) E r)⁻¹
lemma tu (a)(b:Df E):-(∑r∈Yo a,Ç (Γ p) E (a r)*(b.map λ x↦(Ç (Γ p) E r-x)⁻¹).sum)=(b.map (Ė a)).sum:=by
 induction b using DR with
 | empty=>simp
 | @cons x b ih=>
  simp only[FF,Multiset.sum_cons,Ė,DG,ł]
  rw[neg_add,ih]
  congr 1
  rw[← Finset.sum_neg_distrib]
  apply Á rfl
  intro r c
  rw[show Ç (Γ p) E r-x= -(x-Ç (Γ p) E r) by ring,inv_neg]
  ring
end
lemma sM {p}[Φ p][Í (Ψ p)]{E}[Ô E][Ģ (Γ p) E](a){F:(Γ p)[X]}(c:ay a F)(d:(F.map (Ç (Γ p) E)).Splits):Ç (Γ p) E (Ũ a F)=(((F.map (Ç (Γ p) E)).roots.map (Ė a)).sum):=by
 let e (r:Γ p)(h:r∈Yo a):Ç (Γ p) E (eval r F.derivative*(eval r F)⁻¹)=(((F.map (Ç (Γ p) E)).roots.map λ x↦(Ç (Γ p) E r-x)⁻¹).sum):=by
  let b:eval (Ç (Γ p) E r) (F.map (Ç (Γ p) E))≠0:=by rw[nE];intro g;apply c r h;simp_all
  calc _=eval (Ç (Γ p) E r) (F.map (Ç (Γ p) E)).derivative/eval (Ç (Γ p) E r) (F.map (Ç (Γ p) E)):=by simp only[za,map_inv₀,zh,derivative_map,nE]
   _=_:=by simpa only[DZ] using d.eval_derivative_div_eval_of_ne_zero b
 rw[Ũ,map_neg,Dy]
 simp only[za]
 calc
  -(∑r∈Yo a,Ç (Γ p) E (a r)*Ç (Γ p) E (eval r F.derivative)*Ç (Γ p) E (eval r F)⁻¹)= -(∑r∈Yo a,Ç (Γ p) E (a r)*(((F.map (Ç (Γ p) E)).roots.map λ x↦(Ç (Γ p) E r-x)⁻¹).sum)):=by
   congr 1
   apply Á rfl
   intro r h
   calc _=Ç (Γ p) E (a r)*Ç (Γ p) E (eval r F.derivative*(eval r F)⁻¹):=by rw[za];ring
    _=_:=by rw[e r h]
  _=_:=tu a _
end Č
end
section
open IntermediateField Polynomial
namespace Č
section
variable {p:W}[Φ p]
section
variable {E S:Type*}[Ô E][Ô S][Ģ (Γ p) E][Ģ (Γ p) S]
lemma jP (f:E→+*S)(c:∀a:Γ p,f (Ç (Γ p) E a)=Ç (Γ p) S a)(b:Ă p)(x:E):f (Ė b x)=Ė b (f x):=by rw[Ė,Ė,Dy];apply Á rfl;intro r d;simp[za,map_inv₀,DF];rw[c,c]
lemma sO (f:E→ₐ[Γ p] S)(a:Ă p)(x:E):f (Ė a x)=Ė a (f x):=jP f.toRingHom f.commutes a x
end
section
variable [Í (Ψ p)]
section
variable {L:Type*}[Ô L][Ģ (Γ p) L]
lemma gJ (d)(x)(f:IsIntegral (Γ p) x)(h:∀r∈Yo d,x≠Ç (Γ p) L r):ay d (Ļ (Γ p) x):=by
 intro r g c
 let b:=minpoly.eq_of_irreducible_of_monic (x:=Ç (Γ p) L r) (p:=Ļ (Γ p) x) (minpoly.irreducible f) (by simp_all) (minpoly.monic f)
 let a:=b.symm
 rw[minpoly.eq_X_sub_C] at a
 let e:=minpoly.aeval (Γ p) x
 rw[← a] at e
 exact h r g (by simpa[aeval_sub,aeval_X,aeval_C,Ex] using e)
lemma sE
  
  
  (a:Ă p)(x:L)
  (f:IsIntegral (Γ p) x)(b:Ey (Γ p) x)
  (h:∀r∈Yo a,x≠Ç (Γ p) L r):
  Ũ a (Ļ (Γ p) x)=ş (Γ p) (Γ p)⟮x⟯
    (Ė a
     (Ez (Γ p) x)):=by
 let E:=AlgebraicClosure L
 let:Dd (Γ p) (Γ p)⟮x⟯:=
  IntermediateField.adjoin.finiteDimensional f
 let:js (Γ p) (Γ p)⟮x⟯:=
  (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable
   (Γ p) L).2 b
 let A:=Γ p
 apply(Ç A E).injective
 rw[sM a (gJ a x f h)
   (FH _),trace_eq_sum_embeddings E]
 let d:
   (∑σ:A⟮x⟯→ₐ[Γ p] E,σ (Ė a
     (Ez A x)))=∑y:{y//y∈(Ļ A x).aroots E},Ė a (y:E):=by
  let e:=IntermediateField.algHomAdjoinIntegralEquiv
   A (K:=E) f
  apply BA e
  intro σ
  let c:(e σ:E)=σ (Ez A x):=rfl
  rw[sO σ a]
  rw[c]
 rw[d]
 rw[Finset.sum_mem_multiset,Finset.sum_eq_multiset_sum,Multiset.toFinset_val,Multiset.dedup_eq_self.2
   (nodup_roots ((Polynomial.separable_map _).2 b))]
 intro y
 rfl
lemma tX
  
  
  (a)(x)
  (c:IsIntegral (Γ p) x)(b:Ey (Γ p) x)
  (d:∀r∈Yo a,x≠Ç (Γ p) L r):
  č a (Ļ (Γ p) x)=ž
    (ş (Γ p) (Γ p)⟮x⟯
     (Ė a
      (Ez (Γ p) x))):=by
 rw[č,Õ (gJ a x c d),sE
   a x c b d]
section
variable [Dd (Γ p) L]
lemma lJ
  
  
  
  (c:Ă p)(x:L)
  (b:Ey (Γ p) x)
  (f:∀r∈Yo c,x≠Ç (Γ p) L r):
  ž
    (ş (Γ p) L (Ė c x))=č c (Ļ (Γ p) x)^
    į (Γ p)⟮x⟯ L:=by
 let A:=Γ p
 let y:A⟮x⟯:=
  Ė c
   (Ez A x)
 let d:Ç A⟮x⟯ L y=Ė c x:=by
  rw[jP
   (Ç A⟮x⟯ L)
   (λ a↦IsScalarTower.algebraMap_apply A A⟮x⟯ L a)
   c]
  congr 1
 let e:
   ş A L (Ç A⟮x⟯ L y)=į A⟮x⟯ L •
     ş A A⟮x⟯ y:=by
  calc
   ş A L (Ç A⟮x⟯ L y)=ş A A⟮x⟯
      (ş A⟮x⟯ L
       (Ç A⟮x⟯ L y)):=by rw[Algebra.trace_trace]
   _=ş A A⟮x⟯
     (į A⟮x⟯ L • y):=by rw[Algebra.trace_algebraMap]
   _=į A⟮x⟯ L •
     ş A A⟮x⟯ y:=map_nsmul (ş A A⟮x⟯) _ _
 rw[← d,e,AddChar.map_nsmul_eq_pow,
  ← tX
   c x b.isIntegral b f]
lemma lK
  
  
  
  (b)(x)
  (a:Ey (Γ p) x)
  (d:∀r∈Yo b,x≠Ç (Γ p) L r):
  ž
    (ş (Γ p) L (Ė b x))=č b (Ļ (Γ p) x)^
    (į (Γ p) L/
     (È (Ļ (Γ p) x))):=by
 let c:
   į (Γ p)⟮x⟯ L=į (Γ p) L/
     (È (Ļ (Γ p) x)):=by
  rw[← IntermediateField.adjoin.finrank a.isIntegral,
   ← Module.finrank_mul_finrank (Γ p) (Γ p)⟮x⟯ L,FE _ Module.finrank_pos]
 rw[← c]
 exact lJ
  b x a d
def ca (a:Ă p)(x:L):Λ:=č a (Ļ (Γ p) x)^(į (Γ p) L/È (Ļ (Γ p) x))
lemma mM (b)(x)(a:Ey (Γ p) x)(c:∀r∈Yo b,x≠Ç (Γ p) L r):ca b x=ž (ş (Γ p) L (Ė b x)):=((lK b x a c).symm)
end
end
end
def bO {L:Type*}[Ô L][Ģ (Γ p) L](a:Ă p)(x:L):Prop:=∃r∈Yo a,x=Ç (Γ p) L r
section
variable [Í (Ψ p)]{L:Type*}[Ô L][Ģ (Γ p) L]
def ņ [Dd (Γ p) L](a:Ă p)(x:L):Λ:=if bO a x then 0 else ž (ş (Γ p) L (Ė a x))
lemma mN [Dd (Γ p) L](a:Ă p){x:L}(c:bO a x):ca a x=0:=by obtain⟨r,b,rfl⟩:=c;rw[ca,Ļ.eq_X_sub_C,tV a b];rw[natDegree_X_sub_C,Nat.div_one,zero_pow (Module.finrank_pos).ne']
lemma hX [Finite L][Dd (Γ p) L](a:Ă p)(x:L):ca a x=ņ a x:=by
 by_cases b:bO a x
 ·rw[ņ,Õ b,mN a b]
 ·rw[ņ,Ý b]
  apply mM a x (Algebra.IsSeparable.isSeparable (Γ p) x)
  intro r d c
  apply b
  exact⟨r,d,c⟩
end
end
end Č
end
section
open Polynomial
namespace Č
def ŵ (K:Type*)[Ô K](n:W):={P:Ć K n//P.a4.natDegree∣n}
namespace ŵ
variable {K:Type*} [Ô K] {n:W}
def a4 (P:ŵ K n):K[X]:=P.1.a4
lemma monic (P:ŵ K n):P.a4.Monic:=P.1.monic
lemma irreducible (P:ŵ K n):Es P.a4:=P.1.irreducible
lemma jX (P:ŵ K n):P.a4.natDegree∣n:=P.2
end ŵ
variable (K:Type*) [Ô K] [ä K]
variable (p n:W) [Í (Ψ p)] [Ş K p] [Φ n]
noncomputable local instance:ä (Š K p n):=zE _
section
variable (L:Type*) [Ô L] [Finite L] [Ģ K L]
variable [Dd K L]
noncomputable local instance:ä L:=zE _
def eS (b:į K L=n)(c:Dv K L):ŵ K n:=by
 let P:=c.minpoly
 let a:(È P)∣n:=by rw[← b];exact c.irreducible_minpoly.natDegree_dvd_finrank c.splits_minpoly
 exact
   ⟨{ a4:=P
      irreducible:=c.irreducible_minpoly
      monic:=c.monic_minpoly
      e3:=Az (a2 n) a },a⟩
omit [ä K] [Dd K L] in
lemma kR (a:į K L=n):Dr (eS K n L a):=by intro c d h;apply Gt;exact Ö (λ P:ŵ K n↦P.a4) h
omit [ä K] [Φ n] [Dd K L] in
lemma kQ (a:į K L=n)(P:ŵ K n):∃x:L,Ļ K x=P.a4:=by
 let:Í (Es P.a4):=⟨P.irreducible⟩
 let c:į K (Ec P.a4)=P.a4.natDegree:=by rw[(AdjoinRoot.powerBasis P.irreducible.ne_zero).finrank,AdjoinRoot.powerBasis_dim]
 let b:į K (Ec P.a4)∣į K L:=by rw[c,a];exact P.jX
 let f:=(Gu b).some
 let x:=f (DK P.a4)
 refine⟨x,?_⟩
 let e:aeval (DK P.a4) P.a4=0:=by simp_all
 let d:=by let h:=minpoly.eq_of_irreducible P.irreducible e;simpa[P.monic.leadingCoeff] using h.symm
 calc _=Ļ K (DK P.a4):=minpoly.algHom_eq f f.injective _
  _=P.a4:=d
omit [ä K] [Dd K L] in
lemma kS (a:į K L=n):Function.Surjective (eS K n L a):=by intro P;let ⟨x,b⟩:=kQ K n L a P;refine⟨Ed K x,?_⟩;apply Eb;apply Ć.gw;exact b
def ia (a:į K L=n):Dv K L ≃ ŵ K n:=FC (eS K n L a) ⟨kR K n L a,kS K n L a⟩
noncomputable local instance:ä (ŵ K n):=by
 unfold ŵ
 infer_instance
noncomputable local instance (c:Dv K L):ä c.carrier:=zE _
omit [ä K] [Dd K L] in
lemma lz (c:Dv K L):Ù c.carrier=c.minpoly.natDegree:=by calc Ù c.carrier=Ù (c.minpoly.rootSet L):=Fintype.card_congr (Equiv.setCongr c.rootSet_minpoly_eq_carrier).symm
 _=c.minpoly.natDegree:=Polynomial.card_rootSet_eq_natDegree c.separable_minpoly c.splits_minpoly
omit [ä K] [Φ n] in
lemma vs (_hfin:į K L=n)[ä (Dv K L)]{A:Type*}[jf A](f:K[X]→ A):(∑x:L,f (Ļ K x))=∑c:Dv K L,c.minpoly.natDegree • f c.minpoly:=by
 rw[← Fintype.sum_fiberwise (Ed K) (λ x:L↦f (Ļ K x))]
 apply Á rfl
 intro c a
 calc
   (∑x:{x:L//Ed K x=c},f (Ļ K x.1))=∑_x:{x:L//Ed K x=c},f c.minpoly:=by apply Fintype.sum_congr;intro x;rw[← ConjRootClass.minpoly_mk (K:=K) x.1,x.2]
   _=Ù {x:L//Ed K x=c} • f c.minpoly:=by simp
   _=Ù c.carrier • f c.minpoly:=by congr 1;apply Fintype.card_congr;exact
       { toFun:=λ x↦⟨x.1,x.2⟩
         invFun:=λ x↦⟨x.1,x.2⟩
         left_inv:=λ _↦rfl
         right_inv:=λ _↦rfl }
   _=c.minpoly.natDegree • f c.minpoly:=by rw[lz K L c]
lemma kD (a:į K L=n){A:Type*}[jf A](f:K[X]→ A):(∑x:L,f (Ļ K x))=∑P:Ć K n,if P.a4.natDegree∣n then P.a4.natDegree • f P.a4 else 0:=by
 let:ä (Dv K L):=Bz (ŵ K n) (ia K n L a).symm
 rw[vs K n L a]
 calc
  (∑c:Dv K L,c.minpoly.natDegree • f c.minpoly)=∑P:ŵ K n,P.a4.natDegree • f P.a4:=((ia K n L a).sum_comp (λ P↦P.a4.natDegree • f P.a4))
  _=∑P∈(ŋ (λ P↦P.a4.natDegree∣n) (Ų:À (Ć K n))),P.a4.natDegree • f P.a4:=by symm;apply Finset.sum_subtype;intro P;simp
  _=∑P:Ć K n,if P.a4.natDegree∣n then P.a4.natDegree • f P.a4 else 0:=ð _ _
end
lemma vr (p n)[Φ p][Í (Ψ p)][Φ n](a):(∑x:Š (Γ p) p n,ca a x)=∑P:Ć (Γ p) n,if P.a4.natDegree∣n then (P.a4.natDegree:Λ)*č a P.a4^(n/P.a4.natDegree) else 0:=by
 let b:į (Γ p) (Š (Γ p) p n)=n:=by rw[Gv];simp
 let c:=kD (Γ p) n (Š (Γ p) p n) b (λ P:(Γ p)[X]↦č a P^(n/È P))
 calc (∑x:Š (Γ p) p n,ca a x)=∑x:Š (Γ p) p n,č a (Ļ (Γ p) x)^(n/È (Ļ (Γ p) x)):=by apply Á rfl;intro x d;rw[ca];rw[b]
  _=_:=by simp_all
lemma mO (p n:W)[Φ p][Í (Ψ p)][Φ n](a:Ă p):(∑x:Š (Γ p) p n,ņ a x)=∑P:Ć (Γ p) n,if P.a4.natDegree∣n then (P.a4.natDegree:Λ)*č a P.a4^(n/P.a4.natDegree) else 0:=by
 calc
  (∑x:Š (Γ p) p n,ņ a x)=∑x:Š (Γ p) p n,ca a x:=by apply Á rfl;intro x b;exact(hX a x).symm
  _=_:=vr p n a
lemma mP (p n:W)[Φ p][Í (Ψ p)][Φ n](b:Ă p)(c:(Ű (Yo b))):(∑x:Š (Γ p) p n,ņ b x)= -((ak b).reverse.roots.map (λ a↦a^n)).sum:=by rw[mO p n b];exact jJ b c ī (ň n)
end Č
end
end ą
namespace ē.A6
lemma tH {N:W}(z w:Fin N→ ø)(x:Dr z)(u:∀i,w i≠0)(C:O)(a:W)(d:∀n,a≤ n→ norm (∑i,w i*z i^n)≤ C):∀i,norm (z i)≤1:=by
 let V:=Matrix.vandermonde z
 intro i
 let y:=(ó (ã (∑k,w k*z k^a)) (d a ī))
 let D:=∑j:Fin N,C*norm (V.adjugate j i)
 let o (n:W):(λ j:Fin N↦∑k,w k*z k^(n+(j:W)))=Matrix.vecMul (λ k↦w k*z k^n) V:=by funext j;simp[Matrix.vecMul_apply_eq_sum,V,Matrix.vandermonde_apply];apply Á rfl;intro k _;rw[ü];ring
 let h (n:W):Matrix.vecMul (λ j:Fin N↦∑k,w k*z k^(n+(j:W))) V.adjugate i=V.det*(w i*z i^n):=by rw[o,Matrix.vecMul_vecMul,Matrix.mul_adjugate];rw[Matrix.vecMul_smul,Matrix.vecMul_one];rfl
 let p (n:W):V.det*(w i*z i^n)=∑j:Fin N,(∑k,w k*z k^(n+(j:W)))*V.adjugate j i:=by rw[← h n];rfl
 let v (n:W)(hn:a≤ n):norm (V.det*(w i*z i^n))≤ D:=by
  rw[p]
  calc norm (∑j:Fin N,(∑k,w k*z k^(n+(j:W)))*V.adjugate j i)≤∑j:Fin N,norm ((∑k,w k*z k^(n+(j:W)))*V.adjugate j i):=å _ _
   _=∑j:Fin N,norm (∑k,w k*z k^(n+(j:W)))*norm (V.adjugate j i):=by simp_all
   _≤∑j:Fin N,C*norm (V.adjugate j i):=by apply Å;intro j _;exact Ï (d (n+(j:W)) (by omega)) (ã _)
   _=D:=rfl
 by_contra hi
 let e:=lt_of_not_ge hi
 let l:=jd (norm_pos_iff.2 (Matrix.det_vandermonde_ne_zero_iff.2 x)) (norm_pos_iff.2 (u i))
 let A:0≤ D:=by positivity
 let ⟨m,α⟩:=pow_unbounded_of_one_lt (D/(norm V.det*norm (w i))) e
 let n:=m+a
 let s:m≤ n:=by omega
 let r:a≤ n:=by omega
 let c:=DJ e.le s
 let B:D<(norm V.det*norm (w i))*norm (z i)^n:=by let q:=(EP l).1 α;nlinarith
 let t:=v n r
 rw[æ,æ,kN] at t
 nlinarith
lemma tI {Z:Type*}[ä Z](z w:Z→ ø)(p:Dr z)(l:∀i,w i≠0)(C:O)(k:W)(o:∀n,k≤ n→ norm (∑i,w i*z i^n)≤ C):∀i,norm (z i)≤1:=by
 let e:=Fintype.equivFin Z
 let c:=λ j↦z (e.symm j)
 let d:=λ j↦w (e.symm j)
 let g:Dr c:=by intro a b f;exact e.symm.injective (p f)
 let m:∀n,k≤ n→ norm (∑j,d j*c j^n)≤ C:=by intro n h;rw[←(e.sum_comp (λ j↦d j*c j^n))];simpa[c,d] using o n h
 intro i
 simpa[c] using (tH c d g (λ j↦l (e.symm j)) C k m) (e i)
lemma tG (s:Df ø)(C:O)(a:W)(d:∀n,a≤ n→ norm ((s.map λ z↦z^n).sum)≤ C):∀z∈s,norm z≤1:=by
 let t:=s.toFinset
 let w:t→ ø:=λ z↦(s.count (z:ø):ø)
 let b:∀z:t,w z≠0:=by intro z;exact Nat.cast_ne_zero.2 (Multiset.count_pos.2 (j2.1 z.2)).ne'
 let c:∀n,a≤ n→ norm (∑z:t,w z*(z:ø)^n)≤ C:=by
  intro n f
  let e:=by simpa[ì] using (Finset.sum_multiset_map_count s (λ z:ø↦z^n)).symm
  rw[show (∑z:t,w z*(z:ø)^n)=∑z∈s.toFinset,(s.count z:ø)*z^n by simpa[t,w] using (s.toFinset.sum_attach (λ z↦(s.count z:ø)*z^n))]
  rw[e]
  exact d n f
 intro z g
 exact tI (λ z:t↦(z:ø)) w Subtype.val_injective b C a c ⟨z,j2.2 g⟩
lemma tJ (s:Df ø){q C:O}(a:0< q)(b:W)(d:∀m,b≤ m→ norm ((s.map λ z↦z^(2*m)).sum)≤ C*q^m):∀z∈s,norm z≤ Ó q:=by
 let u:=s.map λ z↦z^2/(q:ø)
 let g:∀m,b≤ m→ norm ((u.map λ z↦z^m).sum)≤ C:=by
  intro m h
  let e:(u.map λ z↦z^m).sum=(s.map λ z↦z^(2*m)).sum/(q:ø)^m:=by rw[Et];rw[show ((λ z:ø↦z^m) ∘ λ z↦z^2/(q:ø))=λ z↦z^(2*m)/(q:ø)^m by funext z;rw[EX,div_pow,← Ġ]];exact Multiset.sum_map_div s (λ z↦z^(2*m)) ((q:ø)^m)
  rw[e,norm_div,kN,DA,Real.norm_of_nonneg a.le]
  rw[Į (ħ a m)]
  simpa[ê] using d m h
 intro z f
 let c:=(tG u C b g) _ (j1.2 ⟨z,f,rfl⟩)
 rw[norm_div,kN,DA,Real.norm_of_nonneg a.le] at c
 exact k0 ((div_le_one₀ a).1 c)
end ē.A6
namespace ą
section
open Polynomial
namespace Č
def dS {p:W}[Φ p][Í (Ψ p)](a:Ă p):Prop:=∃C:O,∀(m:W) (b:3≤ m),letI:Φ (2*m):=⟨by omega⟩;let E:=Š (Γ p) p (2*m)
 letI:ä E:=zE E
 ‖∑x:E,ņ a x‖≤ C*(p:O)^m
lemma tK {p:W}[Φ p][Í (Ψ p)](b:Ă p)(c:(Ű (Yo b)))(d:dS b):∀z∈(ak b).reverse.roots,‖z‖≤ Ó (p:O):=by
 let ⟨C,h⟩:=d
 let roots:=(ak b).reverse.roots
 let f:∀m,3≤ m→‖(roots.map λ z↦z^(2*m)).sum‖≤ C*(p:O)^m:=by
  intro m g
  let:Φ (2*m):=⟨by omega⟩
  let E:=Š (Γ p) p (2*m)
  let:ä E:=zE E
  let a:=h m g
  dsimp at a
  calc _=‖-((roots.map λ z↦z^(2*m)).sum)‖:=(no _).symm
   _=‖∑x:E,ņ b x‖:=(Ö norm (mP p (2*m) b c).symm)
   _≤ C*(p:O)^m:=a
 exact ē.A6.tJ roots (mod_cast (Dk:Ψ p).pos) 3 f
lemma mW (p n:W)[Φ p][Í (Ψ p)][Φ n](L:Type*)[Ô L][Finite L][Ģ (Γ p) L][Dd (Γ p) L](c:į (Γ p) L=n)(b:Ă p)(d:(Ű (Yo b))):letI:ä L:=zE L
 (∑x:L,ņ b x)= -((ak b).reverse.roots.map (λ a↦a^n)).sum:=by
 let:ä L:=zE L
 calc
  (∑x:L,ņ b x)=∑x:L,č b (Ļ (Γ p) x)^(n/È (Ļ (Γ p) x)):=by apply Á rfl;intro x e;rw[← hX b x];simp[ca,c]
  _=∑P:Ć (Γ p) n,if P.a4.natDegree∣n then (P.a4.natDegree:Λ)*č b P.a4^(n/P.a4.natDegree) else 0:=by simpa[ì] using (kD (Γ p) n L c (λ P:(Γ p)[X]↦č b P^(n/È P)))
  _= -((ak b).reverse.roots.map (λ a↦a^n)).sum:=jJ b d ī (ň n)
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma sQ (a:Ă p)(x:Γ p):Ė a x=ĉ.Ē a x:=by rw[ĉ.gD];simp[Ė]
lemma jL (b:Ă p)(x:Γ p):bO b x↔x∈Yo b:=by simp [bO]
lemma vO (a:Ă p)(x:Γ p):ņ a x=if x∈Yo a then 0 else ž (ĉ.Ē a x):=by
 rw[ņ]
 by_cases b:x∈Yo a
 ·rw[Õ ((jL a x).2 b),Õ b]
 ·rw[Ý (λ h↦b ((jL a x).1 h)),Ý b,Algebra.trace_self_apply,sQ]
lemma lq (d:Ă p)(e:(Ű (Yo d))):(∑x:Γ p,ņ d x)= -(ak d).reverse.roots.sum:=by
 let h:=mW p 1 (Γ p) (by simp) d e
 let b:=@Ų (Γ p) (ZMod.fintype p)
 let g:b=(@Ų (Γ p) (zE (Γ p))):=by grind
 change b.sum (λ x↦ņ d x)=_
 rw[g]
 exact by simp_all
lemma tw (a:Ă p)(b:(Yo a).Nonempty)(c:dS a):‖∑x:Γ p,ņ a x‖≤((2*(Yo a).card-1:W):O)*Ó (p:O):=by
 let roots:=(ak a).reverse.roots
 let h:∀z∈roots,‖z‖≤ Ó (p:O):=tK a b c
 let i:roots.card< 2*(Yo a).card:=by simpa[roots] using lG a b
 let f:roots.card≤2*(Yo a).card-1:=by omega
 let d:(roots.map λ z↦‖z‖).sum≤ roots.card • Ó (p:O):=by let g:=Multiset.sum_le_card_nsmul (roots.map λ z↦‖z‖) (Ó (p:O)) (by simp_all);simpa[Multiset.card_map] using g
 rw[(lq a b),no]
 calc ‖roots.sum‖≤(roots.map λ z↦‖z‖).sum:=norm_multiset_sum_le roots
  _≤ roots.card • Ó (p:O):=d
  _=(roots.card:O)*Ó (p:O):=by rw[ì]
  _≤((2*(Yo a).card-1:W):O)*Ó (p:O):=(Ï (by exact_mod_cast f) (Real.sqrt_nonneg _))
lemma tR (a:Ă p)(b:(Yo a).Nonempty)(c:dS a):‖∑x:Γ p,if x∈Yo a then 0 else ž (ĉ.Ē a x)‖≤((2*(Yo a).card-1:W):O)*Ó (p:O):=by simpa[vO] using (tw a b c)
end
end Č
end
section
open Polynomial
namespace Ņ
section
variable {p:W}[Φ p]{E:Type*}[Ô E][Ģ (Γ p) E]
def ľ (a:Ă p):E[X]:=∏r∈Yo a,(X-C (Ç (Γ p) E r))
def Ŝ (a:Ă p):E[X]:=∑r∈Yo a,C (Ç (Γ p) E (a r))*∏s∈(Ź (Yo a) r),(X-C (Ç (Γ p) E s))
end
section
variable {E:Type*}[ō E]
def ĕ (p m:W)(B:E[X]):E[X]:=∏t∈Æ m,expand E (p^t) B
def ai (p m:W)(A B:E[X]):E[X]:=∑t∈Æ m,expand E (p^t) A*∏u∈(Ź (Æ m) t),expand E (p^u) B
def cF (p m:W)(A B:E[X]):E[X]:=expand E (p^m) (ai p m A B)
def bB (p m:W)(B:E[X]):E[X]:=expand E (p^m) (ĕ p m B)
def cB (p m:W)(A B:E[X]):E[X]:=ai p m A B*bB p m B+cF p m A B*ĕ p m B
def cA (p m:W)(B:E[X]):E[X]:=ĕ p m B*bB p m B
lemma ds (p m)(B:E[X])(x):(ű x (ĕ p m B))=∏t∈Æ m,(ű (x^(p^t)) B):=by rw[ĕ,ji];simp_all
lemma mD (p m)(A B:E[X])(x):(ű x (ai p m A B))=∑t∈Æ m,(ű (x^(p^t)) A)*∏u∈(Ź (Æ m) t),(ű (x^(p^u)) B):=by rw[ai,nn];apply Á rfl;intro t a;rw[bD,jA,ji];simp_all
end
lemma kE {E:Type*}[Ô E]{I:Type*}[Dc I](s:À I)(a b:I→ E)(c:∀i∈s,b i≠0):(∑i∈s,a i*∏j∈Ź s i,b j)*(∏j∈s,b j)⁻¹=∑i∈s,a i*(b i)⁻¹:=by
 rw[ģ]
 apply Á rfl
 intro i d
 let e:(∏j∈Ź s i,b j)≠0:=by apply AB.2;intro j f;exact c j (FI f)
 rw[←(AI s b d)]
 field_simp[c i d,e]
section
variable {p:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E]
lemma sN [Ģ (Γ p) E](a){x}(b:∀r∈Yo a,x≠Ç (Γ p) E r):Č.Ė a x=(ű x (Ŝ a))*(ű x (ľ a))⁻¹:=by rw[Č.Ė,Ŝ,nn,ľ,ji];simp[bD,ir,ji,jp,jy];exact(kE (Yo a) (λ r↦Ç (Γ p) E (a r)) (λ r↦x-Ç (Γ p) E r) (by grind)).symm
lemma eX [Ģ (Γ p) E](a:Ă p){x:E}(b:∀r∈Yo a,x≠Ç (Γ p) E r):(ű x (ľ a))≠0:=by rw[ľ,ji,AB];intro r c;simpa[jp,jy,ir,EU] using b r c
lemma sP [Ş E p][Ģ (Γ p) E](a:Ă p)(x:E)(t:W):Č.Ė a x^(p^t)=Č.Ė a (x^(p^t)):=by rw[Č.Ė,Č.Ė];calc _=∑r∈Yo a,(Ç (Γ p) E (a r)*(x-Ç (Γ p) E r)⁻¹)^(p^t):=by simpa using sum_pow_char_pow p t (Yo a) (λ r↦Ç (Γ p) E (a r)*(x-Ç (Γ p) E r)⁻¹)
 _=∑r∈Yo a,Ç (Γ p) E (a r)*(x^(p^t)-Ç (Γ p) E r)⁻¹:=by apply Á rfl;intro r b;rw[De,inv_pow,sub_pow_expChar_pow,← kO,← kO,BD,BD]
lemma ib [Ş E p][PerfectRing E p][Ģ (Γ p) E]{x}(a)(b:∀r∈Yo a,x≠Ç (Γ p) E r)(t):∀r∈Yo a,x^(p^t)≠Ç (Γ p) E r:=by intro r d c;apply b r d;apply(iterateFrobeniusEquiv E p t).injective;rw[nS,nS,c,← kO,BD]
end
section
variable {E:Type*}
lemma gY [Ô E](p m:W)(A B:E[X])(x:E)(a:∀t< m,(ű (x^(p^t)) B)≠0):(ű x (ai p m A B))*(ű x (ĕ p m B))⁻¹=∑t∈Æ m,(ű (x^(p^t)) A)*(ű (x^(p^t)) B)⁻¹:=by rw[mD,ds];exact kE (Æ m) (λ t↦(ű (x^(p^t)) A)) (λ t↦(ű (x^(p^t)) B)) (by grind)
lemma eW [ō E](p m:W)(A B:E[X])(x:E):(ű x (cF p m A B))=(ű (x^(p^m)) (ai p m A B)):=(jA (p^m) (ai p m A B) x)
lemma dr [ō E](p m:W)(B:E[X])(x:E):(ű x (bB p m B))=(ű (x^(p^m)) (ĕ p m B)):=(jA (p^m) (ĕ p m B) x)
lemma gX [ō E](p m:W)(A B:E[X])(x:E):(ű x (cB p m A B))=(ű x (ai p m A B))*(ű (x^(p^m)) (ĕ p m B))+(ű (x^(p^m)) (ai p m A B))*(ű x (ĕ p m B)):=by rw[cB,jz,bD,bD,eW,dr]
lemma gW [ō E](p m:W)(B:E[X])(x:E):(ű x (cA p m B))=(ű x (ĕ p m B))*(ű (x^(p^m)) (ĕ p m B)):=by rw[cA,bD,dr]
lemma mv [Ô E](p m:W)(A B:E[X])(x:E)(d:∀t<2*m,(ű (x^(p^t)) B)≠0):(ű x (cB p m A B))*(ű x (cA p m B))⁻¹=∑t∈Æ (2*m),(ű (x^(p^t)) A)*(ű (x^(p^t)) B)⁻¹:=by
 let c:∀t< m,(ű (x^(p^t)) B)≠0:=by grind
 let b:∀t< m,(ű ((x^(p^m))^(p^t)) B)≠0:=by intro t g;rw[← Ġ,← ü];exact d (m+t) (by omega)
 let D:=(ĕ p m B)
 let e:(ű x D)≠0:=by rw[ds];apply AB.2;intro t g;exact c t (è.1 g)
 let f:(ű (x^(p^m)) D)≠0:=by rw[ds];apply AB.2;intro t g;exact b t (è.1 g)
 rw[gX,gW]
 let a:((ű x (ai p m A B))*(ű (x^(p^m)) D)+(ű (x^(p^m)) (ai p m A B))*(ű x D))*((ű x D)*(ű (x^(p^m)) D))⁻¹=(ű x (ai p m A B))*(ű x D)⁻¹+(ű (x^(p^m)) (ai p m A B))*(ű (x^(p^m)) D)⁻¹:=by field_simp[e,f]
 rw[a,gY p m A B x c,gY p m A B (x^(p^m)) b]
 rw[show 2*m=m+m by omega,Finset.sum_range_add]
 congr 1
 apply Á rfl
 intro t g
 rw[← Ġ,← ü]
end
lemma mw {p m:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E][Finite E][Ģ (Γ p) E][Ş E p][Dd (Γ p) E](b:į (Γ p) E=2*m)(a:Ă p)(x:E)(d:∀r∈Yo a,x≠Ç (Γ p) E r):(ű x (cB p m (Ŝ a) (ľ a)))*(ű x (cA p m (ľ a)))⁻¹=Ç (Γ p) E (ş (Γ p) E (Č.Ė a x)):=by
 let A:E[X]:=Ŝ a
 let B:E[X]:=ľ a
 let c (t:W):∀r∈Yo a,x^(p^t)≠Ç (Γ p) E r:=ib a d t
 calc _=∑t∈Æ (2*m),(ű (x^(p^t)) A)*(ű (x^(p^t)) B)⁻¹:=mv p m A B x (by intro t e;exact eX a (c t))
  _=∑t∈Æ (2*m),Č.Ė a (x^(p^t)):=by apply Á rfl;intro t e;exact(sN a (c t)).symm
  _=∑t∈Æ (2*m),Č.Ė a x^(p^t):=by apply Á rfl;intro t e;exact(sP a x t).symm
  _=Ç (Γ p) E (ş (Γ p) E (Č.Ė a x)):=by rw[FiniteField.algebraMap_trace_eq_sum_pow,b,jk]
section
variable {p:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E][Ģ (Γ p) E]
lemma tm (a:Ă p):È (ľ (E:=E) a)=(Yo a).card:=(nl (Yo a) (λ r:Γ p↦Ç (Γ p) E r))
lemma tn (a:Ă p):È (Ŝ (E:=E) a)≤(Yo a).card-1:=by rw[Ŝ];apply jB;intro r b;calc _≤ È (∏s∈(Ź (Yo a) r),(X-C (Ç (Γ p) E s))):=natDegree_C_mul_le _ _
 _=(Ź (Yo a) r).card:=nl (Ź (Yo a) r) (λ s↦Ç (Γ p) E s)
 _=(Yo a).card-1:=i1 b
end
lemma tk {E:Type*}[ō E]{p m d:W}{B:E[X]}(a:È B≤ d):È (ĕ p m B)≤ d*∑t∈Æ m,p^t:=by calc _≤∑t∈Æ m,È (expand E (p^t) B):=natDegree_prod_le _ _
 _≤∑t∈Æ m,d*p^t:=by apply Å;intro t b;rw[kP];exact ġ _ a
 _=d*∑t∈Æ m,p^t:=by rw[Ë]
lemma tl {E:Type*}[ō E]{p m d:W}{A B:E[X]}(b:È A≤ d)(f:È B≤ d):È (ai p m A B)≤ d*∑t∈Æ m,p^t:=by
 rw[ai]
 apply jB
 intro t g
 let c:=by calc _≤∑u∈(Ź (Æ m) t),È (expand E (p^u) B):=natDegree_prod_le _ _
   _≤∑u∈(Ź (Æ m) t),d*p^u:=by apply Å;intro u a;rw[kP];exact ġ _ f
 let e:È (expand E (p^t) A*∏u∈(Ź (Æ m) t),expand E (p^u) B)≤ d*p^t+∑u∈(Ź (Æ m) t),d*p^u:=by exact (ó natDegree_mul_le (AM (by rw[kP];exact ġ _ b) c))
 calc _≤ d*p^t+∑u∈(Ź (Æ m) t),d*p^u:=e
  _=∑u∈Æ m,d*p^u:=(Finset.add_sum_erase (Æ m) (λ u↦d*p^u) (g))
  _=d*∑u∈Æ m,p^u:=by rw[Ë]
end Ņ
end
section
open Polynomial
namespace Ņ
def ae (p m:W):W:=∑t∈Æ m,p^t
lemma cV (p m):ae p (m+1)=ae p m+p^m:=by simp[ae,Aa]
section
variable {p:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E][Ģ (Γ p) E]
lemma gk (a):ľ (E:=E) a=(ĉ.cT a).map (Ç (Γ p) E):=by rw[ľ,ĉ.cT];change(∏r∈Yo a,(X-C (Ç (Γ p) E r)))=(mapRingHom (Ç (Γ p) E)) (∏r∈Yo a,(X-C r));rw[map_prod];apply Bf rfl;intro r b;simp
lemma gl (a):Ŝ (E:=E) a=(ĉ.dP a).map (Ç (Γ p) E):=by rw[Ŝ,ĉ.dP];change(∑r∈Yo a,C (Ç (Γ p) E (a r))*∏s∈(Ź (Yo a) r),(X-C (Ç (Γ p) E s)))=(mapRingHom (Ç (Γ p) E)) (∑r∈Yo a,C (a r)*∏s∈(Ź (Yo a) r),(X-C s));simp[coe_mapRingHom,Dy,za,map_C,map_prod,DF,map_X]
end
lemma gh {p}[Φ p][Í (Ψ p)]{E}[Ô E][Ş E p][Ģ (Γ p) E](t)(x):iterateFrobenius E p t (Ç (Γ p) E x)=Ç (Γ p) E x:=by rw[FJ,← kO,BD]
lemma hV {p}[Φ p][Í (Ψ p)]{E}[Ô E][Ş E p][Ģ (Γ p) E](t)(f:(Γ p)[X]):expand E (p^t) (f.map (Ç (Γ p) E))=(f.map (Ç (Γ p) E))^(p^t):=by
 let a:expand (Γ p) (p^t) f=f^(p^t):=by induction t generalizing f with
  | zero=>simp
  | succ t ih=>
   rw[ğ,expand_mul,ih,ZMod.expand_card]
   simp[← Ġ,ñ]
 rw[← map_expand,a,Polynomial.map_pow]
section
variable {K:Type*}[Ô K]{P Q:K[X]}{r:K}
lemma uJ (k:P≠0)(n:Q≠0)(g:(Ż r P)<Ż r Q):(Ż r (P+Q))=Ż r P:=by
 let a:=taylor r P
 let b:=taylor r Q
 let d:a≠0:=by intro h;apply k;apply taylor_injective r;simpa[a,Ew] using h
 let l:b≠0:=by intro h;apply n;apply taylor_injective r;simpa[b,Ew] using h
 have i:a.natTrailingDegree<b.natTrailingDegree:=by simpa[a,b,nF,← rootMultiplicity_eq_natTrailingDegree] using g
 have o:=coeff_natTrailingDegree_ne_zero.2 d
 have p:=coeff_eq_zero_of_lt_natTrailingDegree i
 have f:(a+b).coeff a.natTrailingDegree≠0:=by simp_all
 have c:a+b≠0:=by intro h;simp_all
 have e:(a+b).natTrailingDegree=a.natTrailingDegree:=by
  apply le_antisymm
  ·exact natTrailingDegree_le_of_ne_zero f
  ·exact le_natTrailingDegree c (by intro j m;rw[coeff_add,coeff_eq_zero_of_lt_natTrailingDegree m,coeff_eq_zero_of_lt_natTrailingDegree (m.trans i),Dt])
 rw[rootMultiplicity_eq_natTrailingDegree,rootMultiplicity_eq_natTrailingDegree,add_comp]
 assumption
lemma km (b:P≠0)(c:Q≠0)(a:(Ż r Q)<Ż r P):(Ż r (P+Q))=Ż r Q:=by rw[Ea];exact uJ c b a
end
lemma sG {E}[ō E](p m)(B):ĕ p (m+1) B=ĕ p m B*expand E (p^m) B:=by simp[ĕ,Finset.prod_range_succ]
lemma sH {E}[ō E](p m)(A B):ai p (m+1) A B=ai p m A B*expand E (p^m) B+expand E (p^m) A*ĕ p m B:=by
 rw[ai,Aa,ai,ĕ]
 congr 1
 ·rw[ģ]
  apply Á rfl
  intro t c
  let b:=è.1 c
  rw[ô]
  apply Ö ((expand E (p^t) A)*·)
  rw[Ft,Finset.erase_insert_of_ne (by omega),AY]
  ·ring
  simp_all
 ·rw[Ft,Finset.erase_insert (s:=Æ m) (a:=m) Finset.notMem_range_self]
lemma gZ {p}[Φ p][Í (Ψ p)]{E}[Ô E][Ģ (Γ p) E](a){r}(b:r∈Yo a):(ű (Ç (Γ p) E r) (Ŝ (E:=E) a))≠0:=by rw[gl,nE];intro h;apply ĉ.mF a b;simp_all
section
variable {p:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E]
lemma uK [Ģ (Γ p) E](a){r}(b:r∈Yo a):(Ż (Ç (Γ p) E r) (Ŝ (E:=E) a))=0:=by apply rootMultiplicity_eq_zero;simpa[IsRoot] using gZ (E:=E) a b
lemma kp [Ģ (Γ p) E](c){r}(d:r∈Yo c):(Ż (Ç (Γ p) E r) (ľ (E:=E) c))=1:=by
 rw[gk,← eq_rootMultiplicity_map (Ç (Γ p) E).injective r,ĉ.gC c d]
 let b:(∏s∈(Ź (Yo c) r),(X-C s:(Γ p)[X]))≠0:=by intro h;exact(ĉ.dU c d) (by simpa using (Ö (eval r) h))
 rw[rootMultiplicity_mul (Ō (X_sub_C_ne_zero r) b),rootMultiplicity_X_sub_C_self,rootMultiplicity_eq_zero (by simpa[IsRoot] using ĉ.dU c d)]
lemma jO [Ş E p][Ģ (Γ p) E](a:Ă p){r:Γ p}(i:r∈Yo a)(m:W)(D:0< m):let A:=Ŝ (E:=E) a;let B:=ľ (E:=E) a
 ĕ p m B≠0∧(Ż (Ç (Γ p) E r) (ĕ p m B))=ae p m∧ai p m A B≠0∧(Ż (Ç (Γ p) E r) (ai p m A B))=ae p (m-1):=by
 let A:=Ŝ (E:=E) a;let B:=ľ (E:=E) a;have w:A≠0:=by intro h;have y:=Ö (eval (Ç (Γ p) E r)) h;exact(gZ (E:=E) a i) (by simpa[A] using y)
 have u:B≠0:=by intro h;have s:=kp (E:=E) a i;change (Ż (Ç (Γ p) E r) B)=1 at s;simp_all
 have d:=uK (E:=E) a i
 have c:=kp (E:=E) a i
 induction m using Nat.twoStepInduction with
 | zero=>omega
 | one=>simp[ĕ,ai,ae,A,B,w,u,d,c]
 | more m ih0 ih1=>
  let l:0< m+1:=by omega
  let ⟨γ,α,δ,β⟩:=ih1 l;let k:expand E (p^(m+1)) A≠0:=by change expand E (p^(m+1)) (Ŝ (E:=E) a)≠0;rw[gl,hV];exact Dx _ (by simpa[A,gl] using w)
  let b:expand E (p^(m+1)) B≠0:=by change expand E (p^(m+1)) (ľ (E:=E) a)≠0;rw[gk,hV];exact Dx _ (by simpa[B,gk] using u)
  let z:(Ż (Ç (Γ p) E r) (expand E (p^(m+1)) A))=0:=by rw[rootMultiplicity_expand_pow,← FJ,gh,d,mul_zero]
  let t:(Ż (Ç (Γ p) E r) (expand E (p^(m+1)) B))=p^(m+1):=by rw[rootMultiplicity_expand_pow,← FJ,gh,c,Ŗ]
  let P:=ai p (m+1) A B*expand E (p^(m+1)) B;let Q:=expand E (p^(m+1)) A*ĕ p (m+1) B;let j:P≠0:=Ō δ b;let n:Q≠0:=Ō k γ;let C:(Ż (Ç (Γ p) E r) P)=ae p m+p^(m+1):=by rw[rootMultiplicity_mul j,β,t];simp[show m+1-1=m by omega]
  let o:(Ż (Ç (Γ p) E r) Q)=ae p (m+1):=by rw[rootMultiplicity_mul n,z,α,Dt]
  let f:(Ż (Ç (Γ p) E r) Q) < (Ż (Ç (Γ p) E r) P):=by rw[o,C,cV];let x:1< p:=(Dk:(Ψ p)).one_lt;let v:p^m< p^(m+1):=AN x (by omega);omega
  let g:P+Q≠0:=by
   intro ε;let e:=km j n f;rw[ε,rootMultiplicity_zero,o] at e;let q:0< ae p (m+1):=by rw[cV];exact Nat.add_pos_right _ (ŕ (Dk:(Ψ p)).pos)
   omega
  change ĕ p (m+2) B≠0∧_;rw[show m+2=(m+1)+1 by omega,sG,sH];refine⟨Ō γ b,?_,g,?_⟩
  ·rw[rootMultiplicity_mul (Ō γ b),α,t,cV p (m+1),cV p m]
  ·change(Ż (Ç (Γ p) E r) (P+Q))=_
   rw[km j n f,o]
   congr 2
end
end Ņ
end
end ą
namespace ē
section
open Polynomial
namespace ŷ
lemma lh {R:Type*}[CommSemiring R]{F G:R[X]}{r}(b:∀j,0< j→ j≤ r→ G.coeff j=0):(F*G).coeff r=F.coeff r*G.coeff 0:=by
 rw[coeff_mul,Bx (r,0)]
 ·intro e c f
  let d:=Finset.HasAntidiagonal.mem_antidiagonal.1 c
  let a:e.2≤ r:=by omega
  grind
 ·simp
section
variable {E:Type*}[ō E]
lemma kG {p n}[Í (Ψ p)][Ş E p](x)(g):taylor x (expand E (p^n) g)=expand E (p^n) (taylor (x^(p^n)) g):=by simp only[nF,expand_eq_comp_X_pow,comp_assoc,X_pow_comp,add_comp,X_comp,C_comp];rw[add_pow_char_pow];rw[← kO]
lemma lY {p n r}[Í (Ψ p)][Ş E p](a:0<p)(x)(g)(b:0<r)(c:r<p^n):(taylor x (expand E (p^n) g)).coeff r=0:=by rw[kG x g,coeff_expand (ŕ a),Ý (Nat.not_dvd_of_pos_of_lt b c)]
lemma ma {p n}[Í (Ψ p)][Ş E p](_a:0<p)(x)(g:E[X]):(taylor x (expand E (p^n) g)).coeff 0=(ű (x^(p^n)) g):=by simp
lemma my {p n r}[Í (Ψ p)][Ş E p](a:0<p)(x)(e g:E[X])(b:r<p^n):(ű x (ĵ r (e*expand E (p^n) g)))=(ű x (ĵ r e))*(ű (x^(p^n)) g):=by rw[← taylor_coeff,taylor_mul];calc (taylor x e*taylor x (expand E (p^n) g)).coeff r=(taylor x e).coeff r*(taylor x (expand E (p^n) g)).coeff 0:=by apply lh;intro j d c;exact lY a x g d (c.trans_lt b)
 _=(taylor x e).coeff r*(ű (x^(p^n)) g):=by rw[ma a x g]
 _=(ű x (ĵ r e))*(ű (x^(p^n)) g):=by rw[taylor_coeff]
end
end ŷ
end
namespace ŷ
def S (p h:W):W:=p^(2*h+4)
def K (p h:W):W:=p^h
def R (p h:W):W:=p^(h+1)
def A (p h d:W):W:=d*(p-1)*p^(h+2)
def D (p h d:W):W:=S p h+A p h d+K p h
lemma lf (p h):S p h=K p h*p^(h+4):=by simp [K,S];ring
lemma kM (p h):R p h*p^(h+4)=p*S p h:=by simp [R,S];ring
lemma kL {p h}(a:1<p):R p h<p^(h+3):=by rw[R];exact AN a (by omega)
end ŷ
section
open Polynomial
namespace ŷ
abbrev Œ (E:Type*)(p h:W):=Fin p→ Fin (K p h+1)→ Fin (S p h)→ E
def Ś {E:Type*}[Ô E]{p h:W}(a:Œ E p h)(i:Fin p)(k:Fin (K p h+1)):E[X]:=((iO E (S p h)).symm (a i k)).1
lemma eI {E:Type*}[Ô E]{p h:W}(c:0<p)(a:Œ E p h)(i:Fin p)(k:Fin (K p h+1)):È (Ś a i k)<S p h:=by
 let q:=(iO E (S p h)).symm (a i k)
 by_cases d:(q.1:E[X])=0
 ·change q.1.natDegree<S p h
  rw[d,natDegree_zero]
  exact ŕ c
 let b:=q.2
 rw[nD,nR d,Nat.cast_lt] at b
 exact b
end ŷ
end
end ē
namespace ą
section
open ē.ŷ
namespace Ņ
def ě (p h s:W):W:=(p-1)*s*ae p (h+3)
def bW (p h s:W):W:=S p h+ě p h s+K p h
lemma kf {p m}(a:0<p):(p-1)*ae p m+1=p^m:=by induction m with
 | zero=>simp[ae]
 | succ m ih=>
  rw[show m+1=m+1 by rfl,cV,Ao,ğ]
  calc _=((p-1)*ae p m+1)+(p-1)*p^m:=by ring
   _=p^m+(p-1)*p^m:=by rw[ih]
   p^m+(p-1)*p^m=(1+(p-1))*p^m:=by ring
   _=p*p^m:=by rw[BE a]
   _=p^m*p:=ñ _ _
lemma uq {p h s}(d:1<p)(n:s<p):ě p h s+K p h<p^(h+4):=by
 let a:=d.trans_le' (yP _)
 let l:=kf (p:=p) (m:=h+3) a
 let g:K p h≤ p^(h+3):=by unfold K;exact î a (by omega)
 let f:ě p h s≤(p-1)*(p^(h+3)-1):=by
  unfold ě
  let e:(p-1)*ae p (h+3)=p^(h+3)-1:=by omega
  calc (p-1)*s*ae p (h+3)=s*((p-1)*ae p (h+3)):=by ring
   _=s*(p^(h+3)-1):=by rw[e]
   _≤(p-1)*(p^(h+3)-1):=ġ _ (by omega)
 let k:0<p^(h+3):=ŕ a
 let i:=by calc (p-1)*(p^(h+3)-1)+p^(h+3)< (p-1)*p^(h+3)+p^(h+3):=Nat.add_lt_add_right (Gw (Nat.sub_lt k ER) (Nat.sub_pos_of_lt d)) _
   _=((p-1)+1)*p^(h+3):=by ring
   _=p*p^(h+3):=by grind
 grind
lemma up {p h s}(c:1<p)(d:s<p):R p h*bW p h s< p*S p h*(K p h+1):=by
 let b:0<p:=by omega
 let f:S p h+(ě p h s+K p h)< S p h+p^(h+4):=Nat.add_lt_add_left (uq c d) _
 let e:0<R p h:=ŕ b
 let a:=Gw f e
 rw[← mi] at a
 change R p h*bW p h s< R p h*(S p h+p^(h+4)) at a
 calc R p h*bW p h s< R p h*(S p h+p^(h+4)):=a
  _=R p h*(p^(h+4)*K p h+p^(h+4)):=by rw[lf];ring
  _=(R p h*p^(h+4))*(K p h+1):=by ring
  _=(p*S p h)*(K p h+1):=by rw[kM]
  _=p*S p h*(K p h+1):=rfl
end Ņ
end
section
open Polynomial
open ē.ŷ
namespace Ņ
def cS {E:Type*}[ō E](p _h:W)(c d:E)(r i k:W)(e b a:E[X]):E[X]:=((ĵ r e*(C c*a-b)^i)*a^(p-1-i))*(X-C d)^k
lemma tr {E:Type*}[ō E]{p h s r i k:W}(o:0< p)(c α:E){e b a:E[X]}(t:È e< S p h)(g:È b≤ s*ae p (h+3))(f:È a≤ s*ae p (h+3))(q:i< p)(y:k≤ K p h):È (cS p h c α r i k e b a) < bW p h s:=by
 let L:=s*ae p (h+3);let n:È (C c*a-b)≤ L:=by
  exact(natDegree_sub_le _ _).trans <| by
   apply max_le
   ·exact(ó (natDegree_C_mul_le _ _) f)
   ·exact g
 let v:=(ó (natDegree_hasseDeriv_le e r) (Ev _ _));let m:=nt i n;let j:È (a^(p-1-i))≤(p-1-i)*L:=nt _ f;let u:=by calc (È ((X-C α)^k:E[X]))≤ k*È (X-C α:E[X]):=natDegree_pow_le
   _≤ k*1:=ï k (natDegree_X_sub_C_le α)
   _=k:=Nat.mul_one k
 let w:È (cS p h c α r i k e b a)≤ È e+i*L+(p-1-i)*L+k:=by
  unfold cS
  calc
   (È (((ĵ r e*(C c*a-b)^i)*a^(p-1-i))*(X-C α)^k))≤(È (ĵ r e)+È ((C c*a-b)^i))+È (a^(p-1-i))+È ((X-C α)^k):=by let A:È (ĵ r e*(C c*a-b)^i)≤ È (ĵ r e)+È ((C c*a-b)^i):=mZ;let x:È ((ĵ r e*(C c*a-b)^i)*a^(p-1-i))≤ È (ĵ r e*(C c*a-b)^i)+È (a^(p-1-i)):=mZ;let z:È (((ĵ r e*(C c*a-b)^i)*a^(p-1-i))*(X-C α)^k)≤ È ((ĵ r e*(C c*a-b)^i)*a^(p-1-i))+È ((X-C α)^k):=mZ;omega
   _≤ È e+i*L+(p-1-i)*L+k:=by omega
 let d:i≤ p-1:=by omega
 let l:i*L+(p-1-i)*L=ě p h s:=by unfold ě L;rw[← Nat.add_mul,BE d];ring
 unfold bW
 rw[← l]
 omega
abbrev eQ (E:Type*)(p h s:W):=Fin (R p h)→ Fin (bW p h s)→ E
section
variable {E:Type*}[Ô E]
def bu (p h:W)(c e:E)(r:W)(d b:E[X])(a:Œ E p h):E[X]:=∑i:Fin p,∑k:Fin (K p h+1),cS p h c e r i k (Ś a i k) d b
lemma kY {p h:W}(a b:Œ E p h)(i:Fin p)(k:Fin (K p h+1)):Ś (a+b) i k=Ś a i k+Ś b i k:=by simp[Ś]
lemma kZ {p h:W}(z:E)(a:Œ E p h)(i:Fin p)(k:Fin (K p h+1)):Ś (z • a) i k=z • Ś a i k:=by simp[Ś]
lemma lc (p h:W)(c f:E)(r:W)(e d:E[X])(a b:Œ E p h):bu p h c f r e d (a+b)=bu p h c f r e d a+bu p h c f r e d b:=by simp[bu,kY,cS,map_add,add_mul,ł]
lemma ld (p h:W)(c e:E)(r:W)(d b:E[X])(z:E)(a:Œ E p h):bu p h c e r d b (z • a)=z • bu p h c e r d b a:=by simp[bu,kZ,cS,Finset.smul_sum]
def eK (p h s:W)(c f:E)(e d:E[X]):Œ E p h→ₗ[E] eQ E p h s where
 toFun a r j:=(bu p h c f r e d a).coeff j
 map_add' a b:=by funext r j;rw[lc,coeff_add];rfl
 map_smul' z a:=by funext r j;rw[ld,coeff_smul];rfl
lemma la (p h:W):į E (Œ E p h)=p*S p h*(K p h+1):=by simp[Œ,Module.finrank_pi_fintype];ring
lemma lb (p h s):į E (eQ E p h s)=R p h*bW p h s:=by simp[eQ,Module.finrank_pi_fintype]
lemma mI {p h s:W}(i:1<p)(j:s<p)(c m:E)(g f:E[X]):∃a:Œ E p h,a≠0∧eK p h s c m g f a=0:=by
 let T:=eK p h s c m g f;let b:LinearMap.ker T≠⊥:=by intro k;let d:=LinearMap.ker_eq_bot.1 k;let e:=T.finrank_le_finrank_of_injective d;rw[la p h,lb p h s] at e;exact(not_le_of_gt (up i j)) e
 let ⟨a,n,l⟩:=(LinearMap.ker T).ne_bot_iff.1 b
 exact⟨a,l,n⟩
lemma us {p h s:W}(e:0< p)(c w:E){d b:E[X]}(g:È d≤ s*ae p (h+3))(l:È b≤ s*ae p (h+3)){a:Œ E p h}(m:eK p h s c w d b a=0){r:W}(n:r< R p h):bu p h c w r d b a=0:=by
 let q:È (bu p h c w r d b a)< bW p h s:=by refine(jB _ _ ?_).trans_lt (Nat.pred_lt (FK (FK (ŕ e) _) _).ne');intro i u;apply jB;intro k v;exact Nat.le_pred_of_lt <| tr e c w (eI e a i k) g l i.isLt (by omega)
 ext j
 by_cases t:j< bW p h s
 ·let f:=congrFun (congrFun m ⟨r,n⟩) ⟨j,t⟩
  assumption
 ·rw[coeff_eq_zero_of_natDegree_lt (q.trans_le (Nat.le_of_not_gt t)),coeff_zero]
end
end Ņ
end
section
open Polynomial
open ē.ŷ
namespace Ņ
section
variable {E:Type*}
def bt [Ô E](p h:W)(c:E)(i k:W)(e b a:E[X]):E[X]:=e*expand E (p^(h+3)) (b^i*a^(p-1-i)*expand E (p^(h+3)) ((X-C c)^k))
def bn [Ô E](p h:W)(d:E)(c b:E[X])(a:Œ E p h):E[X]:=∑i:Fin p,∑k:Fin (K p h+1),bt p h d i k (Ś a i k) c b
lemma mA [Ô E]{p h r i k:W}[Í (Ψ p)][Ş E p](d:1<p)(x j:E)(e c b:E[X])(g:r<p^(h+3))(f:x^(p^(2*(h+3)))=x):(ű x (ĵ r (bt p h j i k e c b)))=(ű x (ĵ r e))*((ű (x^(p^(h+3))) c)^i*(ű (x^(p^(h+3))) b)^(p-1-i)*(x-j)^k):=by
 unfold bt
 rw[ē.ŷ.my d.pos x e _ g]
 simp only[bD,jF,jA,jp,jy,ir]
 let a:(x^(p^(h+3)))^(p^(h+3))=x:=by rw[← Ġ,← ü];simpa only[show (h+3)+(h+3)=2*(h+3) by omega] using f
 rw[a]
lemma mB [ō E](p m:W)(A B:E[X])(x:E):(ű x (cF p m A B))=(ű (x^(p^m)) (ai p m A B)):=eW p m A B x
lemma mC [Ô E](p m:W)(A B:E[X])(x c:E)(a:(ű x (ĕ p m B))≠0)(d:(ű x (bB p m B))≠0)(b:(ű x (cB p m A B))*(ű x (cA p m B))⁻¹=c):(ű x (cF p m A B))*(ű x (ĕ p m B))=(c*(ű x (ĕ p m B)) - (ű x (ai p m A B)))*(ű x (bB p m B)):=by rw[gX,gW,← mB,← dr] at b;field_simp[a,d] at b;calc _=((ű x (ai p m A B))*(ű x (bB p m B))+(ű x (cF p m A B))*(ű x (ĕ p m B))) - (ű x (ai p m A B))*(ű x (bB p m B)):=by ring
 _=((ű x (bB p m B))*(ű x (ĕ p m B))*c) - (ű x (ai p m A B))*(ű x (bB p m B)):=by rw[b]
 _=(c*(ű x (ĕ p m B)) - (ű x (ai p m A B)))*(ű x (bB p m B)):=by ring
lemma qu [Ô E]{p i:W}(l:i<p)(d e c b w a:E)(f:e*b=w*c):(d*(e^i*c^(p-1-i)*a))*b^(p-1)=c^(p-1)*(d*(w^i*b^(p-1-i)*a)):=by
 let A:=(p-1-i)
 let m:p-1=i+A:=by omega
 let h:e^i*b^i=w^i*c^i:=by rw[← De,f,De]
 let j:b^(p-1)=b^i*b^A:=by grind
 let g:c^(p-1)=c^i*c^A:=by grind
 rw[j,g]
 calc (d*(e^i*c^A*a))*(b^i*b^A)=d*(e^i*b^i)*c^A*b^A*a:=by ring
  _=d*(w^i*c^i)*c^A*b^A*a:=by rw[h]
  _=(c^i*c^A)*(d*(w^i*b^A*a)):=by ring
lemma mz [Ô E]{p h r:W}[Í (Ψ p)][Ş E p](j:1<p)(x c t:E)(d b g f:E[X])(a:Œ E p h)(o:r<p^(h+3))(l:x^(p^(2*(h+3)))=x)(n:(ű x g)=(ű (x^(p^(h+3))) d))(m:(ű x f)=(ű (x^(p^(h+3))) b))(e:(ű x g)*(ű x b)=(c*(ű x b)-(ű x d))*(ű x f)):(ű x (ĵ r (bn p h t d b a)))*(ű x b)^(p-1)=(ű x f)^(p-1)*(ű x (bu p h c t r d b a)):=by change(evalRingHom x) (ĵ r (bn p h t d b a))*(ű x b)^(p-1)=_;simp[bn,bu,Dy,nn,ģ,Ë];apply Á rfl;intro i q;apply Á rfl;intro k s;change(ű x (ĵ r (bt p h t (i:W) (k:W) (Ś a i k) d b)))*(ű x b)^(p-1)=_;rw[mA j x t (Ś a i k) d b o l,cS,bD,bD,bD,jF,jp,bD,ir,jF,jF,jp,jy,ir,← n,← m];simpa[ô] using (qu i.isLt (eval x (ĵ r (Ś a i k))) (ű x g) (ű x f) (ű x b) (c*(ű x b)-(ű x d)) ((x-t)^(k:W)) e)
lemma nI [Ô E]{p h s:W}[Í (Ψ p)][Ş E p](i:1< p)(c f:E){d b k j:E[X]}(u:È d≤ s*ae p (h+3))(w:È b≤ s*ae p (h+3)){a:Œ E p h}(q:eK p h s c f d b a=0){x:E}(o:x^(p^(2*(h+3)))=x)(g:(ű x b)≠0)(v:(ű x k)=(ű (x^(p^(h+3))) d))(t:(ű x j)=(ű (x^(p^(h+3))) b))(e:(ű x k)*(ű x b)=(c*(ű x b)-(ű x d))*(ű x j)){r:W}(m:r< R p h):(ű x (ĵ r (bn p h f d b a)))=0:=by let l:=mz i x c f d b k j a (m.trans (kL i)) o v t e;rw[(us i.pos c f u w q m),eval_zero,mul_zero] at l;exact(mul_eq_zero.1 l).resolve_right (Dx _ g)
end
end Ņ
end
section
open Polynomial
open ē.ŷ
namespace Ņ
def cw (p h s:W):W:=S p h+p^(h+3)*(ě p h s+p^(h+3)*K p h)
def ci (p h s:W):W:=p^(2*(h+3)-1)+p^(h+3)+p^2*ě p h s
lemma um (p h s:W):cw p h s=R p h*ci p h s:=by
 unfold cw ci
 unfold S K R
 simp[Ao]
 ring
lemma tq {E:Type*}[Ô E]{p h s i k:W}(t:0< p){e b a:E[X]}(w:È e< S p h)(m:È b≤ s*ae p (h+3))(o:È a≤ s*ae p (h+3))(v:i< p)(j:k≤ K p h)(x:E):È (bt p h x i k e b a) < cw p h s:=by
 let L:=s*ae p (h+3)
 let g:i≤ p-1:=by omega
 let d:È (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C x)^k)) ≤ ě p h s+p^(h+3)*k:=by
  let l:È (b^i)≤ i*L:=nt i m
  let r:È (a^(p-1-i))≤(p-1-i)*L:=nt _ o
  let n:È ((X-C x)^k:E[X])≤ k:=by simp_all
  let u:È (expand E (p^(h+3)) ((X - C x)^k)) ≤ p^(h+3)*k:=by
   rw[kP]
   calc (È ((X-C x)^k:E[X]))*p^(h+3)≤ k*p^(h+3):=ġ _ n
    _=p^(h+3)*k:=ñ _ _
  let c:i*L+(p-1-i)*L=ě p h s:=by unfold ě L;rw[← Nat.add_mul,BE g];ring
  calc (È (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C x)^k))) ≤ (È (b^i))+È (a^(p - 1 - i))+È (expand E (p^(h+3)) ((X - C x)^k)):=(ó natDegree_mul_le (BF mZ _))
   _≤ i*L+(p - 1 - i)*L+p^(h+3)*k:=by omega
   _=ě p h s+p^(h+3)*k:=by rw[c]
 unfold bt cw
 let q:È (expand E (p^(h+3)) (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C x)^k))) ≤ p^(h+3)*(ě p h s+p^(h+3)*k):=by
  rw[kP]
  calc (È (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C x)^k)))*p^(h+3) ≤ (ě p h s+p^(h+3)*k)*p^(h+3):=ġ _ d
   _=p^(h+3)*(ě p h s+p^(h+3)*k):=ñ _ _
 let f:p^(h+3)*k≤ p^(h+3)*K p h:=ï _ j
 calc (È (e*expand E (p^(h+3)) (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C x)^k)))) ≤ (È e)+È (expand E (p^(h+3)) (b^i*a^(p - 1 - i)*expand E (p^(h+3)) ((X - C x)^k))):=mZ
  _≤ È e+p^(h+3)*(ě p h s+p^(h+3)*k):=BG q _
  _< S p h+p^(h+3)*(ě p h s+p^(h+3)*K p h):=by have:=ï (p^(h+3)) (BG f (ě p h s));omega
lemma tp {E:Type*}[Ô E]{p h s:W}(b:0< p){d c:E[X]}(e:È d≤ s*ae p (h+3))(f:È c≤ s*ae p (h+3))(m:E)(a:Œ E p h):È (bn p h m d c a) < cw p h s:=by
 let g:0< cw p h s:=by unfold cw S;exact FK (ŕ b) _
 refine(jB _ _ ?_).trans_lt (Nat.pred_lt g.ne')
 intro i j
 apply jB
 intro k l
 exact Nat.le_pred_of_lt <| tq b (eI b a i k) e f i.isLt (by omega) m
end Ņ
end
section
open Polynomial
open ē.ŷ
namespace Ņ
lemma kq {E:Type*}[Ô E]{P:E[X]}(a:P≠0)(r)(n):(Ż r (P^n))=n*(Ż r P):=by induction n with
 | zero=>simp
 | succ n ih=>rw[ğ,rootMultiplicity_mul (Ō (Dx _ a) a),ih];ring
lemma uL {E:Type*}[Ô E]{p h i k}[Í (Ψ p)][Ş E p](c:0<p)(r)(e b a:E[X])(n:e≠0)(g:b≠0)(j:a≠0)(d:r^(p^(h+3))=r):(Ż r (bt p h r i k e b a))=(Ż r e)+p^(h+3)*(i*(Ż r b)+(p-1-i)*(Ż r a)+p^(h+3)*k):=by rw[bt];let o:((X-C r)^k:E[X])≠0:=Dx _ (X_sub_C_ne_zero r);let m:expand E (p^(h+3)) ((X-C r)^k)≠0:=(nu (ŕ c)).2 o;let f:b^i*a^(p-1-i)≠0:=Ō (Dx _ g) (Dx _ j);let l:=Ō f m;let q:expand E (p^(h+3)) (b^i*a^(p-1-i)*expand E (p^(h+3)) ((X-C r)^k))≠0:=(nu (ŕ c)).2 l;rw[rootMultiplicity_mul (Ō n q),rootMultiplicity_expand_pow,d,rootMultiplicity_mul l,rootMultiplicity_mul f,kq g,kq j,rootMultiplicity_expand_pow,d,rootMultiplicity_X_sub_C_pow]
def dj (p h a i k:W):W:=p^(h+3)*((p-1)*ae p (h+2))+a+p^(2*(h+3)-1)*((p-1-i)+p*k)
lemma uN {p h i k:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E][Ş E p][Ģ (Γ p) E](a:Ă p){r:Γ p}(m:r∈Yo a)(w:i<p)(e:E[X])(q:e≠0):let x:=Ç (Γ p) E r;let c:=ai p (h+3) (Ŝ (E:=E) a) (ľ (E:=E) a);let b:=ĕ p (h+3) (ľ (E:=E) a)
 (Ż x (bt p h x i k e c b))=dj p h (Ż x e) i k:=by
 dsimp
 let x:=Ç (Γ p) E r
 let B:=ľ (E:=E) a
 let c:=ai p (h+3) (Ŝ (E:=E) a) B
 let b:=ĕ p (h+3) B
 let n:0<h+3:=by omega
 let ⟨α,y,β,z⟩:=jO (E:=E) a m (h+3) n
 change b≠0 at α
 change (Ż x b)=ae p (h+3) at y
 change c≠0 at β
 change (Ż x c)=ae p (h+2) at z
 let g:x^(p^(h+3))=x:=by change iterateFrobenius E p (h+3) x=x;exact gh (h+3) r
 rw[(uL (p:=p) (h:=h) (i:=i) (k:=k) (Dk:(Ψ p)).pos x e c b q β α g),z,y]
 unfold dj
 rw[cV p (h+2)]
 let u:p^(h+3)*p^(h+2)=p^(2*(h+3)-1):=by rw[← ü];congr 1;omega
 let l:p^(h+3)*((p-1-i)*p^(h+2))=p^(2*(h+3)-1)*(p-1-i):=by grind
 let v:p^(h+3)*p^(h+3)=p^(2*(h+3)-1)*p:=by grind
 let o:p^(h+3)*(p^(h+3)*k)=p^(2*(h+3)-1)*(p*k):=by grind
 let f:i≤ p-1:=by omega
 let t:=BE f
 let j:i*ae p (h+2)+(p-1-i)*(ae p (h+2)+p^(h+2))=(p-1)*ae p (h+2)+(p-1-i)*p^(h+2):=by grind
 let s:(Ż x e)+p^(h+3)*(i*ae p (h+2)+(p-1-i)*(ae p (h+2)+p^(h+2))+p^(h+3)*k)=p^(h+3)*((p-1)*ae p (h+2))+(Ż x e)+p^(2*(h+3)-1)*((p-1-i)+p*k):=by rw[j,Ao,Ao,l,o];ring
 exact s
section
variable {E:Type*}[Ô E]
lemma mJ {p h:W}{a:Œ E p h}(b:a≠0):∃i:Fin p,∃k:Fin (K p h+1),Ś a i k≠0:=by
 by_contra hall
 push Not at hall
 apply b
 funext i k
 change a i k=0
 apply(iO E (S p h)).symm.injective
 rw[Ew]
 apply Eb
 exact hall i k
lemma ko {P:E[X]}(_hP:P≠0)(r):(Ż r P)≤ (È P):=by rw[rootMultiplicity_eq_natTrailingDegree];calc _≤(È (taylor r P)):=natTrailingDegree_le_natDegree _
 _=È P:=natDegree_taylor P r
lemma ub {I:Type*}(r:E)(u:À I)(F:I→ E[X])(k:(Ű u))(h:∀z∈u,F z≠0)(d:Ef (λ z↦(Ż r (F z))) (u:Set I)):∑z∈u,F z≠0:=by
 let ⟨z,p,m⟩:=u.exists_min_image (λ w↦(Ż r (F w))) k
 let n:=(Ż r (F z))
 let e:(X-C r)^(n+1)∣∑w∈Ź u z,F w:=by
  apply FL
  intro w l
  let a:=FI l
  let j:=m w a
  let i:(Ż r (F w))≠n:=by intro f;exact(Bw l) (d a p (by simpa[n] using f))
  apply(le_rootMultiplicity_iff (h w a)).1
  omega
 intro b
 let g:=FM u F p
 rw[b] at g
 let c:(X-C r)^(n+1)∣F z:=by rw[eq_neg_of_add_eq_zero_right g];exact dvd_neg.2 e
 exact(pow_rootMultiplicity_not_dvd (h z p) r) (by simpa[n] using c)
end
lemma ur {p h g e c b d f:W}(o:1<p)(k:g<S p h)(l:e<S p h)(u:c<p)(y:b<p)(i:dj p h g c d=dj p h e b f):g=e∧c=b∧d=f:=by
 let a:=p^(2*(h+3)-1)
 let z:0<a:=ŕ (by omega)
 let m:S p h<a:=by unfold S a;exact AN o (by omega)
 let r:=k.trans m
 let B:=l.trans m
 let s:g+a*((p-1-c)+p*d)=e+a*((p-1-b)+p*f):=by unfold dj at i;grind
 let w:=Ö (λ n↦n % a) s
 let t:=by simpa[Nat.add_mod,Nat.mul_mod,ĳ r,ĳ B] using w
 let j:a*((p-1-c)+p*d)=a*((p-1-b)+p*f):=by omega
 let A:=Nat.mul_left_cancel z j
 let D:p-1-c<p:=by omega
 let E:p-1-b<p:=by omega
 let x:=Ö (λ n↦n % p) A
 let C:=by simpa[Nat.add_mod,Nat.mul_mod,ĳ D,ĳ E] using x
 let q:c=b:=by omega
 let v:p*d=p*f:=by omega
 exact⟨t,q,Nat.mul_left_cancel (by omega) v⟩
lemma uo {E:Type*}[Ô E]{p h i k:W}(a:0<p)(j:E){e c b:E[X]}(d:e≠0)(f:c≠0)(g:b≠0):bt p h j i k e c b≠0:=by
 unfold bt
 apply Ō d
 apply(nu (ŕ a)).2
 apply Ō
 · simp_all
 ·apply(nu (ŕ a)).2
  exact Dx _ (X_sub_C_ne_zero j)
lemma un {p h:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E][Ş E p][Ģ (Γ p) E](c:Ă p){r:Γ p}(o:r∈Yo c){a:Œ E p h}(C:a≠0):let α:=Ç (Γ p) E r;let j:=ai p (h+3) (Ŝ (E:=E) c) (ľ (E:=E) c);let d:=ĕ p (h+3) (ľ (E:=E) c)
 bn p h α j d a≠0:=by
 dsimp
 let α:=Ç (Γ p) E r
 let B:=ľ (E:=E) c
 let j:=ai p (h+3) (Ŝ (E:=E) c) B
 let d:=ĕ p (h+3) B
 let I:=Fin p×Fin (K p h+1)
 let b:I→ E[X]:=λ z↦bt p h α z.1 z.2 (Ś a z.1 z.2) j d
 let u:À I:=Ų.filter λ z↦Ś a z.1 z.2≠0
 let ⟨ι,δ,κ,θ⟩:=jO (E:=E) c o (h+3) (by omega);change d≠0 at ι;change j≠0 at κ;let ⟨i,k,γ⟩:=mJ C;let y:(Ű u):=by refine Finset.filter_nonempty_iff.2 ?_;exact⟨(i,k),ë _,γ⟩
 let x:∀z∈u,b z≠0:=by intro z ε;exact uo (Dk:(Ψ p)).pos α ((Θ.1 ε).2) κ ι
 let n:∀z∈u,(Ż α (b z))=dj p h (Ż α (Ś a z.1 z.2)) z.1 z.2:=by intro z ε;exact uN (E:=E) c o z.1.isLt _ ((Θ.1 ε).2)
 let f:Ef (λ z:I↦(Ż α (b z))) (u:Set I):=by intro z ε w ζ v;let m:=(Θ.1 ε).2;let l:=(Θ.1 ζ).2;change(Ż α (b z))=(Ż α (b w)) at v;rw[n z ε,n w ζ] at v;let ⟨μ,η,β⟩:=ur (Dk:(Ψ p)).one_lt ((ko m α).trans_lt (eI (Dk:(Ψ p)).pos a z.1 z.2)) ((ko l α).trans_lt (eI (Dk:(Ψ p)).pos a w.1 w.2)) z.1.isLt w.1.isLt v;exact Ee (Fin.ext η) (Fin.ext β)
 let g:(∑z∈u,b z)=bn p h α j d a:=by
  rw[bn];change(∑z∈u,b z)=∑i:Fin p,∑k:Fin (K p h+1),b (i,k);rw[← Fintype.sum_prod_type];apply Finset.sum_subset (ĭ _ _);intro z s t;let q:Ś a z.1 z.2=0:=by by_contra e;exact t (Θ.2 ⟨s,e⟩)
  simp[b,q,bt]
 rw[← g]
 exact ub α u b y x f
end Ņ
end
end ą
namespace ē
open Polynomial
namespace ŷ
lemma sx {K:Type*}[ō K][IsDomain K]{F:K[X]}{x}{r}(b:F≠0)(a:(k:W)→ k<r→(ű x (ĵ k F))=0):r≤ (Ż x F):=by
 rw[Polynomial.rootMultiplicity_eq_natTrailingDegree]
 apply Polynomial.le_natTrailingDegree
 ·exact(Polynomial.taylor_eq_zero x F).not.2 b
 ·intro k c
  change(Polynomial.taylor x F).coeff k=0
  rw[Polynomial.taylor_coeff]
  exact a k c
lemma tg {K:Type*}[ō K][IsDomain K]{F:K[X]}{points:À K}{r}(c:F≠0)(d:(x:K)→ x∈points→(k:W)→ k<r→(ű x (ĵ k F))=0):r*points.card≤ (È F):=by
 by_cases f:r=0
 ·simp[f]
 let a:(x:K)→ x∈points→ r≤ (Ż x F):=by intro x e;exact sx c (d x e)
 let b:points≤ F.roots.toFinset:=by intro x e;rw[j2,← Multiset.count_pos];rw[Polynomial.count_roots];exact(AC f).trans_le (a x e)
 calc _=∑x∈points,r:=by simp[ñ]
  _≤∑x∈points,Ż x F:=Å a
  _=∑x∈points,F.roots.count x:=by simp_all
  _≤∑x∈F.roots.toFinset,F.roots.count x:=Finset.sum_le_sum_of_subset b
  _=F.roots.card:=Multiset.toFinset_sum_count_eq F.roots
  _≤ (È F):=Polynomial.card_roots' F
end ŷ
end ē
namespace ą
open Polynomial
open ē.ŷ
namespace Ņ
def cQ {p:W}[Φ p][Í (Ψ p)]{E:Type*}[Ô E][ä E][Ģ (Γ p) E][Dd (Γ p) E](a:Ă p)(c:Γ p):À E:=Ų.filter λ x:E↦¬ Č.bO a x∧ş (Γ p) E (Č.Ė a x)=c
lemma lA {E:Type*}[Ô E]{p h s:W}(d:0< p){c b:E[X]}(g:È c≤ s*ae p (h+3))(i:È b≤ s*ae p (h+3))(j:E)(a:Œ E p h)(k:bn p h j c b a≠0)(points:À E)(e:∀x∈points,∀r< R p h,(ű x (ĵ r (bn p h j c b a)))=0):points.card≤ ci p h s:=by
 let f:=by calc _≤ È (bn p h j c b a):=(tg (points:=points) (r:=R p h) k e)
  _< cw p h s:=(tp d g i j a)
  _=R p h*ci p h s:=um p h s
 exact(FN (ŕ d)).1 f |>.le
lemma lC {p:W}[Φ p][Í (Ψ p)](j:1<p)(b:Ă p)(i:(Yo b).Nonempty)(C:(Yo b).card<p)(h:W)(c:Γ p):let E:=Š (Γ p) p (2*(h+3))
 letI:ä E:=zE E
 (cQ (E:=E) b c).card≤ ci p h (Yo b).card:=by
 let E:=Š (Γ p) p (2*(h+3))
 let:Ş E p:=(Algebra.charP_iff (Γ p) E p).1 (ZMod.charP p)
 let:ä E:=zE E
 let A:E[X]:=Ŝ b
 let B:E[X]:=ľ b
 let g:=ai p (h+3) A B
 let e:=ĕ p (h+3) B
 let m:=bB p (h+3) B
 let ε:À E:=cQ b c
 obtain⟨β,α⟩:=i
 let δ:E:=Ç (Γ p) E β
 have v:È A≤(Yo b).card:=(ó (tn (E:=E) b) (Ev _ _))
 have s:È B≤(Yo b).card:=(tm (E:=E) b).le
 have k:È g≤(Yo b).card*ae p (h+3):=tl v s
 have n:È e≤(Yo b).card*ae p (h+3):=tk s
 obtain⟨a,μ,γ⟩:=mI j C (Ç (Γ p) E c) δ g e
 have H:bn p h δ g e a≠0:=(un (E:=E) b α μ)
 have w:į (Γ p) E=2*(h+3):=by simpa[E] using Gv (Γ p) p (2*(h+3))
 have u:Ù E=p^(2*(h+3)):=by rw[hf];change Nat.card (Š (Γ p) p (2*(h+3)))=_;rw[Gx,jk]
 let D:∀x∈ε,∀r<R p h,(ű x (ĵ r (bn p h δ g e a)))=0:=by
  intro x θ r ι
  let q:¬ Č.bO b x∧ş (Γ p) E (Č.Ė b x)=c:=by simpa[ε,cQ,Θ,ë,Eg] using θ
  let l:∀y∈Yo b,x≠Ç (Γ p) E y:=by intro y κ ζ;exact q.1 ⟨y,κ,ζ⟩
  let z:x^(p^(2*(h+3)))=x:=by rw[← u];exact FiniteField.pow_card x
  let F:(ű x (cB p (h+3) A B))*(ű x (cA p (h+3) B))⁻¹=Ç (Γ p) E c:=by rw[mw w b x l,q.2]
  let o (t:W):∀y∈Yo b,x^(p^t)≠Ç (Γ p) E y:=ib b l t
  let d:(ű x e)≠0:=by change(ű x (ĕ p (h+3) B))≠0;rw[ds];apply AB.2;intro t η;exact eX b (o t)
  let G:(ű x m)≠0:=by change(ű x (bB p (h+3) B))≠0;rw[dr,ds];apply AB.2;intro t η;rw[← Ġ,← ü];exact eX b (o (h+3+t))
  let f:(ű x (cF p (h+3) A B))*(ű x e)=(Ç (Γ p) E c*(ű x e)-(ű x g))*(ű x m):=(mC p (h+3) A B x (Ç (Γ p) E c) d G F)
  apply nI j (Ç (Γ p) E c) δ k n γ z d
  ·exact eW p (h+3) A B x
  ·exact dr p (h+3) B x
  ·exact f
  ·exact ι
 change ε.card≤ ci p h (Yo b).card
 exact lA (Dk:Ψ p).pos k n δ a H ε D
end Ņ
end ą
namespace ē
lemma ty {X Y}[ä X][ä Y][Dc Y](g:X→ Y)(a:Y→ ø)(A E:W)(d:∀y:Y,(Ų.filter λ x:X↦g x=y).card≤ A+E)(i:Ù X=Ù Y*A)(l:∑y:Y,a y=0)(j:∀y:Y,‖a y‖≤1):‖∑x:X,a (g x)‖≤(Ù Y*E:W):=by
 let N:=λ y↦(Ų.filter λ x:X↦g x=y).card
 let b (y:Y):N y≤ A+E:=d y
 let e:=by simpa[Finset.card_univ,N] using (FO (s:=(Ų:À X)) (t:=(Ų:À Y)) (f:=g) (by intro x p;simp)).symm
 let h:∑y:Y,(A+E-N y)=Ù Y*E:=by
  rw[Finset.sum_tsub_distrib]
  ·let m:(∑_y:Y,(A+E))=Ù Y*(A+E):=by simp
   rw[m,e,i]
   calc _=Ù Y*(A+E-A):=(Nat.mul_sub_left_distrib _ _ _).symm
    _=Ù Y*E:=by simp
  · tauto
 let k:(∑x:X,a (g x))=∑y:Y,(N y:ø)*a y:=by rw[← Finset.sum_fiberwise' (Ų:À X) g a];apply Á rfl;intro y n;simp[ò,ì,N]
 let c:(∑y:Y,(N y:ø)*a y)= -∑y:Y,((A+E-N y:W):ø)*a y:=by calc
   (∑y:Y,(N y:ø)*a y)=∑y:Y,(((A+E:W):ø)*a y - ((A+E-N y:W):ø)*a y):=by apply Á rfl;intro y n;rw[Ep (b y)];ring
   _=((A+E:W):ø)*(∑y:Y,a y) -∑y:Y,((A+E-N y:W):ø)*a y:=by rw[Bt,Ë]
   _= -∑y:Y,((A+E-N y:W):ø)*a y:=by rw[l];simp
 rw[k,c,no]
 calc _≤∑y:Y,‖((A+E-N y:W):ø)*a y‖:=å _ _
  _≤∑y:Y,((A+E-N y:W):O):=by apply Å;intro y n;rw[æ,EB];simpa using Ê (j y) (Ü (A+E-N y))
  _=(Ù Y*E:W):=mod_cast h
end ē
namespace ą
namespace Ņ
lemma jK {p}[Φ p]{E}[Ô E][Dc E][Ģ (Γ p) E](a)(x):Č.bO a x↔x∈(Yo a).image (Ç (Γ p) E):=by
 constructor
 ·rintro⟨r,c,rfl⟩
  exact ý.2 ⟨r,c,rfl⟩
 ·intro b
  obtain⟨r,c,rfl⟩:=ý.1 b
  exact⟨r,c,rfl⟩
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma tx (o:1<p)(e:Ă p)(j:(Yo e).Nonempty)(D:(Yo e).card<p)(h:W):let E:=Š (Γ p) p (2*(h+3))
 letI:ä E:=zE E
 ‖∑x:E,Č.ņ e x‖≤((p*(p^(h+3)+p^2*ě p h (Yo e).card+(Yo e).card)+(Yo e).card:W):O):=by
 let E:=Š (Γ p) p (2*(h+3))
 let:Ş E p:=(Algebra.charP_iff (Γ p) E p).1 (ZMod.charP p)
 let:ä E:=zE E
 let f:E→ Γ p:=λ x↦ş (Γ p) E (Č.Ė e x)
 let b:À E:=(Yo e).image (Ç (Γ p) E)
 let g:W:=p^(2*(h+3)-1)
 let d:W:=p^(h+3)+p^2*ě p h (Yo e).card+(Yo e).card
 let n:b.card=(Yo e).card:=(kI _ (Ç (Γ p) E).injective)
 let G (c:Γ p):(Ų.filter λ x:E↦f x=c).card≤ g+d:=by
  let k:À E:=Ų.filter λ x:E↦f x=c;let q:k⊆cQ e c∪b:=by
   intro x ε
   let i:f x=c:=(Θ.1 ε).2
   by_cases Ci:Č.bO e x
   ·exact ic _<| (jK e x).1 Ci
   ·apply jl
    simp[cQ,Θ,ë,Eg]
    exact⟨Ci,i⟩
  change k.card≤ g+d
  calc _≤(cQ e c∪b).card:=Þ q
   _≤(cQ e c).card+b.card:=FQ _ _
   _≤ ci p h (Yo e).card+b.card:=BF (lC o e j D h c) _
   _=g+d:=by rw[n];unfold ci g d;omega
 let F:Ù E=p^(2*(h+3)):=by rw[hf];change Nat.card (Š (Γ p) p (2*(h+3)))=_;rw[Gx,jk]
 let s:Ù E=Ù (Γ p)*g:=by
  rw[F,ZMod.card];unfold g;calc _=p^((2*(h+3)-1)+1):=by congr 1
   _=p^(2*(h+3)-1)*p:=by rw[ü,ĥ]
   _=p*p^(2*(h+3)-1):=ñ _ _
 have u:(ž:AddChar (Γ p) Λ)≠1:=by intro η;have r:=Fy p;have l:=r (a:=1) Dw;simp_all
 have z:=AddChar.sum_eq_zero_of_ne_one u;have y (c:Γ p):‖ž c‖≤1:=by rw[ē.go]
 have v:‖∑x:E,ž (f x)‖≤(p*d:W):=by have t:=ē.ty f (λ c↦ž c) g d G s z y;simpa[ZMod.card] using t
 let m (x:E):Č.bO e x↔x∈b:=jK e x;let w:(∑x:E,Č.ņ e x)=(∑x:E,ž (f x)) -∑x∈b,ž (f x):=by calc
   (∑x:E,Č.ņ e x)=∑x:E,(ž (f x) - if x∈b then ž (f x) else 0):=by
    apply Á rfl
    intro x ε
    by_cases Ci:Č.bO e x
    ·simp[Č.ņ,Ci,(m x).1 Ci]
    ·let B:x∉b:=λ ζ↦Ci ((m x).2 ζ)
     simp[Č.ņ,Ci,B,f]
   _=(∑x:E,ž (f x)) -∑x:E,if x∈b then ž (f x) else 0:=by rw[Bt]
   _=(∑x:E,ž (f x)) -∑x∈b,ž (f x):=by congr 1;simp
 let C:‖∑x∈b,ž (f x)‖≤((Yo e).card:W):=by calc _≤∑x∈b,‖ž (f x)‖:=å _ _
   _=∑_x∈b,(1:O):=by simp_all
   _=b.card:=by simp
   _=(Yo e).card:=by rw[n]
 dsimp
 rw[w]
 calc _≤ ‖∑x:E,ž (f x)‖+ ‖∑x∈b,ž (f x)‖:=EC _ _
  _≤(p*d:W)+(Yo e).card:=û v C
  _=((p*(p^(h+3)+p^2*ě p h (Yo e).card+(Yo e).card)+(Yo e).card:W):O):=by simp[d]
lemma nH (j:1< p)(b:Ă p)(d:(Yo b).Nonempty)(l:(Yo b).card< p):Č.dS b:=by
 let s:=(Yo b).card
 let a:=p*(1+p^2*((p-1)*s)+s)+s
 refine⟨(a:O),?_⟩
 intro m u
 let:Φ (2*m):=⟨by omega⟩
 let E:=Š (Γ p) p (2*m)
 let:ä E:=zE E
 let h:=m-3
 let g:h+3=m:=by omega
 let e:=tx j b d l h
 dsimp at e ⊢
 rw[g] at e
 refine e.trans ?_
 let c:0< p:=by omega
 let r:1≤ p^m:=DX (by omega:1≤ p)
 let k:ae p m≤ p^m:=by
  let t:1≤ p-1:=by omega
  calc ae p m≤(p-1)*ae p m:=by nlinarith
   _≤(p-1)*ae p m+1:=Fr _ _
   _=p^m:=(kf (p:=p) (m:=m) c)
 let o:ě p h s≤((p-1)*s)*p^m:=by unfold ě;rw[g];exact ï ((p-1)*s) k
 let i:s≤ s*p^m:=by simpa[Nat.mul_one] using ï s r
 let q:p^m+p^2*ě p h s+s≤(1+p^2*((p-1)*s)+s)*p^m:=by calc p^m+p^2*ě p h s+s≤ p^m+p^2*(((p-1)*s)*p^m)+s*p^m:=AM (BG (ï (p^2) o) _) i
   _=(1+p^2*((p-1)*s)+s)*p^m:=by ring
 let f:p*(p^m+p^2*ě p h s+s)+s≤ a*p^m:=by calc p*(p^m+p^2*ě p h s+s)+s≤ p*((1+p^2*((p-1)*s)+s)*p^m)+s*p^m:=AM (ï p q) i
   _=a*p^m:=by unfold a;ring
 norm_cast
lemma gq (c:1<p)(a:Ă p)(b:(Yo a).Nonempty)(d:(Yo a).card<p):‖∑x:Γ p,if x∈Yo a then 0 else ž (ĉ.Ē a x)‖≤((2*(Yo a).card-1:W):O)*Ó (p:O):=(Č.tR a b (nH c a b d))
end
end Ņ
namespace ċ
def ŧ {p:W}[Φ p](t:Γ p):Γ p:=t*(t+1)⁻¹
def bT {p:W}[Φ p](x:Γ p):Γ p:=x*(1-x)⁻¹
lemma sW {p:W}[Φ p][Í (Ψ p)]{t:Γ p}(a:t≠0)(b:t≠-1):ŧ t≠0:=by simp [ŧ];grind
lemma sV {p:W}[Φ p][Í (Ψ p)]{t:Γ p}(c:t≠-1):ŧ t≠1:=by simp [ŧ];grind
lemma sY {p:W}[Φ p][Í (Ψ p)]{x:Γ p}(b:x≠0)(a:x≠1):bT x≠0:=by simp [bT];grind
lemma sX {p:W}[Φ p][Í (Ψ p)]{x:Γ p}(c:x≠1):bT x≠-1:=by simp [bT];grind
lemma jS {p:W}[Φ p][Í (Ψ p)]{t:Γ p}(b:t≠-1):bT (ŧ t)=t:=by simp [bT,ŧ];grind
lemma sU {p:W}[Φ p][Í (Ψ p)]{x:Γ p}(b:x≠1):ŧ (bT x)=x:=by simp [bT,ŧ];grind
def ķ {p:W}[Φ p](a b r:Γ p):Γ p:=if r=0 then b else if r= -1 then -a else 0
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma gv {a b:Γ p}(d:a≠0)(c:b≠0):Yo (ķ a b)={0,-1}:=by
 ext r
 simp[ĉ.xp,Finset.mem_insert,AQ]
 unfold ķ
 simp_all
 grind
lemma ve {a b:Γ p}(e:a≠0)(d:b≠0)(t:Γ p):ĉ.Ē (ķ a b) t=b*t⁻¹-a*(t+1)⁻¹:=by rw[ĉ.gD,gv e d];simp[ķ,(neg_ne_zero.2 Dw)];ring
lemma sw {a b t:Γ p}(g:a≠0)(f:b≠0)(d:t≠0)(e:t≠-1):a*ŧ t+b*(ŧ t)⁻¹=a+b+ĉ.Ē (ķ a b) t:=by
 let c:t+1≠0:=by grind
 rw[ve g f]
 unfold ŧ
 field_simp[d,c]
 ring
end
def bL (p:W)[Φ p]:À (Γ p):=Ų.filter λ t↦t≠0∧t≠-1
def ct (p:W)[Φ p]:À (Γ p):=Ų.filter λ x↦x≠0∧x≠1
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma vx (f:Γ p→ Λ):(∑t∈bL p,f (ŧ t))=∑x∈ct p,f x:=by
 apply Finset.sum_bij (λ t _ht↦ŧ t)
 ·intro t a
  rw[bL,Θ] at a
  rw[ct,Θ]
  exact⟨ë _,sW a.2.1 a.2.2,sV a.2.2⟩
 ·intro t a u d c
  rw[bL,Θ] at a d
  simpa[jS a.2.2,jS d.2.2] using (Ö bT c)
 ·intro x b
  rw[ct,Θ] at b
  refine⟨bT x,?_,?_⟩
  ·rw[bL,Θ]
   exact⟨ë _,sY b.2.1 b.2.2,sX b.2.2⟩
  ·exact sU b.2.2
 ·intro t a
  rfl
lemma vP {a b}(d:a≠0)(c:b≠0):(∑t:Γ p,if t∈Yo (ķ a b) then 0 else ž (ĉ.Ē (ķ a b) t))=∑t∈bL p,ž (ĉ.Ē (ķ a b) t):=by rw[gv d c];rw[bL,ð];apply Á rfl;intro t _ht;by_cases e:t=0<;>by_cases f:t= -1<;>simp[e,f]
lemma vq (a b):sum p a b=ž (a+b)+∑x∈ct p,ž (a*x+b*x⁻¹):=by
 rw[dl]
 let U:=(ŋ é (Ų:À (Γ p)))
 let c:(1:Γ p)∈U:=by simp[U]
 calc _=∑x∈U,ž (a*x+b*x⁻¹):=by rw[ð]
  _=ž (a+b)+∑x∈(Ź U 1),ž (a*x+b*x⁻¹):=by simp_all
  _=ž (a+b)+∑x∈ct p,ž (a*x+b*x⁻¹):=by
   congr 1
   apply Á
   ·ext x
    simp[U,ct,isUnit_iff_ne_zero,and_comm]
   ·intro x d
    rfl
lemma vp {a b}(d:a≠0)(c:b≠0):sum p a b=ž (a+b)*(1+∑t:Γ p,if t∈Yo (ķ a b) then 0 else ž (ĉ.Ē (ķ a b) t)):=by
 rw[vq]
 let e:=by calc _=∑t∈bL p,ž (a*ŧ t+b*(ŧ t)⁻¹):=(vx (λ x↦ž (a*x+b*x⁻¹))).symm
  _=∑t∈bL p,ž (a+b+ĉ.Ē (ķ a b) t):=by apply Á rfl;intro t f;rw[bL,Θ] at f;rw[sw d c f.2.1 f.2.2]
  _=∑t∈bL p,ž (a+b)*ž (ĉ.Ē (ķ a b) t):=by apply Á rfl;intro t _ht;rw[Di]
  _=ž (a+b)*∑t∈bL p,ž (ĉ.Ē (ķ a b) t):=by rw[Ë]
  _=ž (a+b)*(∑t:Γ p,if t∈Yo (ķ a b) then 0 else ž (ĉ.Ē (ķ a b) t)):=by rw[← vP d c]
 rw[e]
 ring
lemma tN (l:2<p){a b}(i:a≠0)(h:b≠0):‖sum p a b‖≤3*Ó (p:O)+1:=by
 let d:=ķ a b
 let c:=Yo d
 let f:c={0,-1}:=by simpa[c,d] using gv i h
 let g:(-1:Γ p)≠0:=neg_ne_zero.2 Dw
 let k:c.Nonempty:=by rw[f];simp
 let j:c.card<p:=by rw[f];simp;omega
 have e:1<p:=(Dk:Ψ p).one_lt
 have o:‖∑t:Γ p,if t∈c then 0 else ž (ĉ.Ē d t)‖≤((2*c.card-1:W):O)*Ó (p:O):=by simpa[c] using Ņ.gq e d k j
 have n:c.card=2:=by rw[f];simp
 have m:‖∑t:Γ p,if t∈c then 0 else ž (ĉ.Ē d t)‖≤3*Ó (p:O):=by simp_all
 rw[vp i h,æ,AddChar.norm_apply,Ĩ]
 calc ‖1+∑t:Γ p,if t∈Yo (ķ a b) then 0 else ž (ĉ.Ē (ķ a b) t)‖≤1+ ‖∑t:Γ p,if t∈Yo (ķ a b) then 0 else ž (ĉ.Ē (ķ a b) t)‖:=by simpa using nw (1:Λ) (∑t:Γ p,if t∈Yo (ķ a b) then 0 else ž (ĉ.Ē (ķ a b) t))
  _≤1+3*Ó (p:O):=by grind
  _=3*Ó (p:O)+1:=by ring
end
end ċ
end ą
end
namespace ē
def ď {q:W}[Φ q](M:Ξ)(m:W)(h:Γ q):ø:=∑x∈Â M (M+m),ž (-(h*(x:Γ q)))
lemma iv (n):(ik n:O)≤ Δ (2*n+1):=by induction n with
 | zero=>norm_num
 | succ n ih=>
  let a:(0:O)<2*n+1:=by grind
  let c:=by calc
    ((n+1:W):O)⁻¹=2*(2/(2*n+1))/(2/(2*n+1)+2):=by grind
    _≤ Δ (1+2/(2*n+1)):=Real.le_log_one_add_of_nonneg (by positivity)
  simp only[harmonic_succ,Rat.cast_add,fz,ex]
  calc _≤ Δ (2*n+1)+Δ (1+2/(2*n+1)):=û ih c
   _=Δ ((2*n+1)*(1+2/(2*n+1))):=by rw[Al (El a) (by positivity)]
   _=Δ (2*((n+1:W):O)+1):=by grind
lemma nG (n):(ik n:O)+((2*(n+1):W):O)⁻¹≤ Δ ((2*(n+1):W):O):=by
 let a:(0:O)<2*n+1:=by positivity
 let d:(0:O)<2*(n+1):=by positivity
 let c:(0:O)<(2*(n+1))/(2*n+1):=by positivity
 let e:=by calc
   ((2*(n+1):W):O)⁻¹=1-((2*(n+1):O)/(2*n+1))⁻¹:=by grind
   _≤ Δ ((2*(n+1))/(2*n+1)):=AR c
 calc _≤ Δ (2*n+1)+Δ ((2*(n+1))/(2*n+1)):=û (iv n) e
  _=Δ ((2*n+1)*((2*(n+1))/(2*n+1))):=by rw[Al (El a) (El c)]
  _=Δ ((2*(n+1):W):O):=by grind
section
variable {q:W}[Φ q]
lemma sr (M)(m)(h):ď M (m+1) h=ď M m h+ž (-(h*((M+(m+1:W):Ξ):Γ q))):=by
 let b:M≤ M+(m:Ξ):=by omega
 let a:M+((m+1:W):Ξ)=(M+(m:Ξ))+1:=by push_cast;ring
 unfold ď
 rw[a,← Finset.insert_Ioc_right_eq_Ioc_add_one b]
 rw[At]
 ·ac_rfl
 ·simp
lemma sp (M:Ξ)(m:W)(h:Γ q):ď M m h*(ž (-h)-1)=ž (-(h*((M+(m:Ξ)+1:Ξ):Γ q))) - ž (-(h*((M+1:Ξ):Γ q))):=by induction m with
 | zero=>simp[ď]
 | succ m ih=>
  rw[sr]
  let a:ž (-(h*((M+((m+1:W):Ξ):Ξ):Γ q)))*ž (-h)=ž (-(h*((M+((m+1:W):Ξ)+1:Ξ):Γ q))):=by rw[← ž.map_add_eq_mul];congr 1;push_cast;ring
  calc _=ď M m h*(ž (-h)-1)+ž (-(h*((M+((m+1:W):Ξ):Ξ):Γ q)))*(ž (-h)-1):=by ring
   _=(ž (-(h*((M+(m:Ξ)+1:Ξ):Γ q))) - ž (-(h*((M+1:Ξ):Γ q))))+ž (-(h*((M+((m+1:W):Ξ):Ξ):Γ q)))*(ž (-h)-1):=by rw[ih]
   _=ž (-(h*((M+((m+1:W):Ξ)+1:Ξ):Γ q))) - ž (-(h*((M+1:Ξ):Γ q))):=by grind
lemma tD (M:Ξ)(m:W)(h:Γ q):‖ď M m h‖* ‖ž (-h)-1‖≤2:=by let a:=Ö norm (sp M m h);rw[æ] at a;rw[a];calc _≤ ‖ž (-(h*((M+(m:Ξ)+1:Ξ):Γ q)))‖+ ‖ž (-(h*((M+1:Ξ):Γ q)))‖:=EC _ _
 _=2:=by norm_num
lemma tC (M:Ξ)(m:W){h:Γ q}(d:h≠0):‖ď M m h‖≤2/‖ž (-h)-1‖:=by
 let c:ž (-h)≠1:=by
  intro f
  let b:ž (-h)=ž (0:Γ q):=by simpa using f
  exact d (neg_eq_zero.1 (ZMod.injective_stdAddChar b))
 apply(ÿ (norm_pos_iff.2 (EU.2 c))).2
 exact tD M m h
lemma tB (M:Ξ)(m:W)(h:Γ q):‖ď M m h‖ ≤ m:=by unfold ď;calc _≤∑x∈Â M (M+m),‖ž (-(h*(x:Γ q)))‖:=å _ _
 _=m:=by simp
lemma tL (h:Γ q):‖ž (-h)-1‖=2* |Real.sin (Ž*(ż h:O)/q)|:=by
 let a:ž (-h)=DC (2*Ž*Dl*(-ż h)/q):=by calc
  ž (-h)=ž ((-ż h:Ξ):Γ q):=by simp_all
  _=DC (2*Ž*Dl*(-ż h)/q):=by simpa[Int.cast_neg] using BH (N:=q) (-ż h)
 rw[a]
 rw[show (2*(Ž:ø)*Dl*(-ż h)/q)=Dl*(-(2*Ž*(ż h:O)/q):O) by push_cast;ring]
 rw[Complex.norm_exp_I_mul_ofReal_sub_one]
 rw[show (-(2*Ž*(ż h:O)/q):O)/2= -(Ž*(ż h:O)/q) by ring]
 rw[Real.sin_neg,DD,ni,DL (by norm_num:(0:O)≤2),abs_neg]
lemma tA (M:Ξ)(m:W){h:Γ q}(j:h≠0):‖ď M m h‖≤(q:O)/(2*((ż h).natAbs:O)):=by
 let a:(0:O)<q:=mod_cast (a2 q)
 let e:ż h≠0:=by simp_all
 let o:(0:O)<(ż h).natAbs:=mod_cast (Int.natAbs_pos.2 e)
 let l:2*(ż h).natAbs≤ q:=by have:=EZ h;omega
 let n:(2:O)*(ż h).natAbs≤ q:=mod_cast l
 let x:=Ž*(ż h:O)/q
 let c:|x|=Ž*(ż h).natAbs/q:=by rw[abs_div,ni,ED Real.pi_pos,ED a,← Int.cast_abs,Int.abs_eq_natAbs];norm_num
 let f:|x|≤ Ž/2:=by rw[c];apply(Į a).2;nlinarith[Real.pi_pos]
 let b:=Real.mul_abs_le_abs_sin f
 let i:(4:O)*(ż h).natAbs/q≤ ‖ž (-h)-1‖:=by rw[tL h];calc _=2*((2/Ž)* |x|):=by rw[c];field_simp[Real.pi_ne_zero,El a];ring
   _≤2* |Real.sin x|:=by gcongr
 let g:0<(4:O)*(ż h).natAbs/q:=by positivity
 calc _≤2/‖ž (-h)-1‖:=tC M m j
  _≤2/((4:O)*(ż h).natAbs/q):=DM (by norm_num) g i
  _=(q:O)/(2*((ż h).natAbs:O)):=by field_simp;ring
end
def cg (q d:W)[Φ q]:À (Γ q):=(ŋ (λ h ↦ (ż h).natAbs=d) Ų)
lemma gL {q d}[Φ q](f:d≤ q/2):(cg q d).card≤2:=by
 let a:Γ q:=d
 let e:(ż a).natAbs=d:=by rw[Gy f];simp
 calc
  (cg q d).card≤({a,-a}:À (Γ q)).card:=by
   apply Þ
   intro h b
   let c:=by simpa[cg] using b
   simp[(k5.1 (c.trans e.symm))]
  _≤2:=Finset.card_le_two
lemma lB {q d}[Φ q](k:0<d)(i:2*d=q):(cg q d).card≤1:=by
 let f:d≤ q/2:=by omega
 let a:Γ q:=d
 let j:(ż a).natAbs=d:=by dsimp[a];rw[Gy f];simp
 let e:d<q:=by omega
 have g:=by apply(ZMod.neg_eq_self_iff a).2;right;dsimp[a];simp[k2,ĳ e,i]
 calc
  (cg q d).card≤({a}:À (Γ q)).card:=by
   apply Þ
   intro h l
   have c:=by simpa[cg] using l
   have b:=k5.1 (c.trans j.symm)
   simp_all
  _=1:=by simp
def ś (q:W)[Φ q](h:Γ q):O:=(q:O)/(2*((ż h).natAbs:O))
lemma vw (n):(∑h:Γ (2*n+1),ś (2*n+1) h)≤(2*n+1:W)*(ik n:O):=by
 let q:W:=2*n+1
 have:Φ q:=⟨by omega⟩
 let a:Γ q→ W:=λ h↦(ż h).natAbs
 let c:q/2=n:=by omega
 let b:∀h∈(Ų:À (Γ q)),a h∈Ä 0 n:=by intro h _;simp only[É,yP,Eg];rw[← c];exact EZ h
 change(∑h:Γ q,ś q h)≤(q:O)*(ik n:O)
 simp only[ś]
 rw[← Gz b (λ d↦(q:O)/(2*(d:O)))]
 calc
  (∑d∈Ä 0 n,∑_h∈(Ų:À (Γ q)) with a _h=d,(q:O)/(2*(d:O)))≤∑d∈Ä 0 n,(q:O)/d:=by
   refine Å (λ d e↦?_)
   simp only[ò,ì]
   let f:=by simpa[cg,a] using (gL (q:=q) (d:=d) (by rw[c];exact(É.1 e).2))
   calc _≤2*((q:O)/(2*(d:O))):=Ï (mod_cast f) (by positivity)
    _=(q:O)/d:=by ring
  _=(q:O)*(ik n:O):=by rw[← GA (yP n)];rw[At (by simp)];simp[div_zero,Dt];rw[FT];push_cast;rw[Ë];apply Á rfl;intro d e;ring
lemma vu (n):(∑h:Γ (2*(n+1)),ś (2*(n+1)) h)≤(2*(n+1):W)*(ik n:O)+1:=by
 let q:W:=2*(n+1)
 have:Φ q:=⟨by omega⟩
 let a:Γ q→ W:=λ h↦(ż h).natAbs
 let f:q/2=n+1:=by omega
 let A:=(Ų:À (Γ q))
 let b:∀h∈A,a h∈Ä 0 (n+1):=by intro h _;simp only[É,yP,Eg];rw[← f];exact EZ h
 change(∑h:Γ q,ś q h)≤(q:O)*(ik n:O)+1
 simp only[ś]
 rw[← Gz b (λ d↦(q:O)/(2*(d:O)))]
 rw[← Finset.insert_Icc_right_eq_Icc_add_one (yP (n+1))]
 rw[At (by simp)]
 let k:(ŋ (λ h↦a h=n+1) A).card≤1:=by simpa[cg,a] using (lB (q:=q) (d:=n+1) (by omega) (by dsimp[q]))
 let c:(∑_h∈A with a _h=n+1,(q:O)/(2*((n+1:W):O)))≤1:=by simp only[ò,ì];calc ((ŋ (λ h↦a h=n+1) A).card:O)*((q:O)/(2*((n+1:W):O)))≤1*((q:O)/(2*((n+1:W):O))):=Ï (mod_cast k) (by grind)
   _=1:=by grind
 let j:(∑d∈Ä 0 n,∑_h∈A with a _h=d,(q:O)/(2*(d:O)))≤∑d∈Ä 0 n,(q:O)/d:=by
  refine Å (λ d e↦?_)
  simp[ò,ì]
  let g:(ŋ (λ h↦a h=d) A).card≤2:=by simpa[cg,a] using (gL (q:=q) (d:=d) (by grind))
  calc ((ŋ (λ h↦a h=d) A).card:O)*((q:O)/(2*(d:O)))≤2*((q:O)/(2*(d:O))):=Ï (mod_cast g) (by positivity)
   _=(q:O)/d:=by ring
 calc (∑_h∈A with a _h=n+1,(q:O)/(2*((n+1:W):O)))+∑d∈Ä 0 n,∑_h∈A with a _h=d,(q:O)/(2*(d:O))≤1+∑d∈Ä 0 n,(q:O)/d:=û c j
  _=(q:O)*(ik n:O)+1:=by rw[← GA (yP n)];rw[At (by simp)];simp[div_zero,Dt];rw[FT];push_cast;rw[Ë];rw[Ea];apply Ö (λ z:O↦z+1);apply Á rfl;intro d e;ring
lemma vv (q:W)[Φ q]:(∑h:Γ q,ś q h)≤(q:O)*Δ q:=by
 rcases q.even_or_odd' with ⟨n,a | a⟩
 ·subst q
  cases n with
  | zero=>
   exact((ň (2*0)) rfl).elim
  | succ n=>
   calc _≤(2*(n+1):W)*(ik n:O)+1:=vu n
    _=((2*(n+1):W):O)*((ik n:O)+((2*(n+1):W):O)⁻¹):=by field_simp
    _≤((2*(n+1):W):O)*Δ ((2*(n+1):W):O):=Ê (nG n) (by grind)
 ·subst q
  calc _≤(2*n+1:W)*(ik n:O):=vw n
   _≤((2*n+1:W):O)*Δ ((2*n+1:W):O):=Ê (by calc _≤ Δ (2*(n:O)+1):=iv n
     _=Δ ((2*n+1:W):O):=by congr 1;push_cast;norm_num) (by grind)
lemma vy (q:W)[Φ q](M:Ξ)(m:W):(∑h:Γ q,‖ď M m h‖) ≤ m+(q:O)*Δ q:=by
 let a:À (Γ q):=Ų
 let b:(0:Γ q)∈a:=by simp[a]
 rw[← FM a (λ h↦‖ď M m h‖) b]
 let c:ś q (0:Γ q)=0:=by simp[ś]
 let d:(∑h∈(Ź a 0),ś q h)=∑h:Γ q,ś q h:=by rw[← FM a (ś q) b];simp[c,DP]
 calc (∑h∈(Ź a 0),‖ď M m h‖)+‖ď M m (0:Γ q)‖≤(∑h∈(Ź a 0),ś q h)+m:=û (by apply Å;intro h e;exact tA M m (Bw e)) (tB M m 0)
  _=(m:O)+∑h:Γ q,ś q h:=by rw[d];ring
  _≤_:=û ī (vv q)
end ē
namespace ą
namespace Ĕ
variable {q:W}
lemma vE [Φ q](F:Γ q→ Λ)(x):∑u:Γ q,ž (-(u*x))*eP F u=(q:Λ)*F x:=by
 simp_rw[eP,Ë]
 rw[ç]
 calc
  ∑v:Γ q,∑u:Γ q,ž (-(u*x))*(F v*ž (u*v))=∑v:Γ q,F v*∑u:Γ q,ž (u*(v-x)):=by
   apply Á rfl
   intro v _hv
   rw[Ë]
   apply Á rfl
   intro u _hu
   calc _=F v*(ž (-(u*x))*ž (u*v)):=by ring
    _=F v*ž (-(u*x)+u*v):=by rw[Di]
    _=F v*ž (u*(v-x)):=by congr 2;ring
  _=∑v:Γ q,F v*(if v-x=0 then (q:Λ) else 0):=by apply Á rfl;intro v _hv;rw[gF]
  _=(q:Λ)*F x:=by simp only[Ex];simp;ring
end Ĕ
namespace Q5
lemma kB (b c:W)[Φ b][Φ c](d:Ã b c)(a:Ξ):ž (a:Γ (b*c))=ž ((a*ů b c:Ξ):Γ c)*ž ((a*Ŧ b c:Ξ):Γ b):=by
 rw[BH,BH,BH,← Complex.exp_add]
 apply Ö DC
 let e:=by simpa[d.gcd_eq_one] using BI b c
 let g:(b:Λ)≠0:=mod_cast ň b
 let h:(c:Λ)≠0:=mod_cast ň c
 let f:(1:Λ)=(b:Λ)*(ů b c:Λ)+(c:Λ)*(Ŧ b c:Λ):=mod_cast e
 grind
lemma vj (a c)[Φ a][Φ c](b)(x:Γ (a*c)):ž x=ž ((õ b x).2*(ů a c:Γ c))*ž ((õ b x).1*(Ŧ a c:Γ a)):=by calc ž x=ž ((x.val:Ξ):Γ (a*c)):=by simp
 _=ž (((x.val:Ξ)*ů a c:Ξ):Γ c)*ž (((x.val:Ξ)*Ŧ a c:Ξ):Γ a):=kB a c b (x.val:Ξ)
 _=_:=by congr 2<;>simp[õ,ZMod.castHom_apply]
end Q5
namespace ċ
def ŗ (q:W)[Φ q](b:Γ q)(M:Ξ)(m:W):Λ:=∑x∈Â M (M+m),Ċ q b (x:Γ q)
lemma so (q)[Φ q](b)(M)(m):ŗ q b M m=(q:Λ)⁻¹*∑a:Γ q,ē.ď M m a*sum q a b:=by unfold ŗ ē.ď;symm;calc _=(q:Λ)⁻¹*∑a:Γ q,∑x∈Â M (M+m),ž (-(a*(x:Γ q)))*sum q a b:=by simp_rw[ģ]
 _=(q:Λ)⁻¹*∑x∈Â M (M+m),∑a:Γ q,ž (-(a*(x:Γ q)))*sum q a b:=by congr 1;rw[ç]
 _=(q:Λ)⁻¹*∑x∈Â M (M+m),(q:Λ)*Ċ q b (x:Γ q):=by apply Ö ((q:Λ)⁻¹* ·);apply Á rfl;intro x _hx;exact Ĕ.vE (Ċ q b) (x:Γ q)
 _=∑x∈Â M (M+m),Ċ q b (x:Γ q):=by rw[← Ë];let c:(q:Λ)≠0:=mod_cast ň q;rw[← ô,EN c,Ĩ]
lemma tz (q)[Φ q](b)(M)(m)(B)(c:0≤ B)(d:∀a:Γ q,‖sum q a b‖≤ B):‖ŗ q b M m‖≤(Δ q+(m:O)/q)*B:=by
 rw[so]
 let e:(q:O)≠0:=mod_cast ň q
 calc _=(q:O)⁻¹* ‖∑a:Γ q,ē.ď M m a*sum q a b‖:=by rw[æ,norm_inv,EB]
  _≤(q:O)⁻¹*∑a:Γ q,‖ē.ď M m a*sum q a b‖:=(Ê (å _ _) (by positivity))
  _=(q:O)⁻¹*∑a:Γ q,‖ē.ď M m a‖* ‖sum q a b‖:=by simp
  _≤(q:O)⁻¹*∑a:Γ q,‖ē.ď M m a‖*B:=by apply Ê _ (by positivity);exact Å λ a _↦Ê (d a) (ã _)
  _=(q:O)⁻¹*(∑a:Γ q,‖ē.ď M m a‖)*B:=by rw[← ģ];ring
  _≤(q:O)⁻¹*((m:O)+q*Δ q)*B:=by apply Ï _ c;exact Ê (ē.vy q M m) (by positivity)
  _=(Δ q+(m:O)/q)*B:=by field_simp;ring
lemma jM (m n)[Φ n](b:Ã m n):é (ů m n:Γ n):=by
 let a:=by simpa[b.gcd_eq_one] using BI m n
 let c:=by calc
  ((m:Ξ):Γ n)*((ů m n:Ξ):Γ n)=(((m:Ξ)*ů m n+(n:Ξ)*Ŧ m n:Ξ):Γ n):=by push_cast;simp
  _=1:=by rw[← a];simp
 exact Fa ((m:Ξ):Γ n) (by simpa[ê] using c)
lemma su (m n)[Φ m](b:Ã m n):é (Ŧ m n:Γ m):=by
 let a:=by simpa[b.gcd_eq_one] using BI m n
 let c:=by calc
  ((n:Ξ):Γ m)*((Ŧ m n:Ξ):Γ m)=(((m:Ξ)*ů m n+(n:Ξ)*Ŧ m n:Ξ):Γ m):=by push_cast;simp[Ea]
  _=1:=by rw[← a];simp
 exact Fa ((n:Ξ):Γ m) (by simpa[ê] using c)
lemma lL {m n:W}(a)(x:Γ (m*n))(f:é x):õ a x⁻¹=((õ a x).1⁻¹,(õ a x).2⁻¹):=by
 let e:=õ a
 let b:e x*e x⁻¹=1:=by rw[← e.map_mul];simpa using Ö e (FU x f)
 apply Ee
 ·
  exact(FV m (e x).1 (e x⁻¹).1 (Ö Prod.fst b)).symm
 ·
  exact(FV n (e x).2 (e x⁻¹).2 (Ö Prod.snd b)).symm
lemma mh (m n)[Φ m][Φ n](c)(a b x:Γ (m*n)):(if é x then ž (a*x+b*x⁻¹) else 0)=(if é (õ c x).2 then ž (((õ c a).2*(ů m n:Γ n))*(õ c x).2+((õ c b).2*(ů m n:Γ n))*(õ c x).2⁻¹) else 0)*(if é (õ c x).1 then ž (((õ c a).1*(Ŧ m n:Γ m))*(õ c x).1+((õ c b).1*(Ŧ m n:Γ m))*(õ c x).1⁻¹) else 0):=by
 let e:=õ c
 by_cases j:é x
 ·let f:é (e x):=j.map e.toRingHom
  let h:é (e x).1∧é (e x).2:=Prod.isUnit_iff.1 f
  rw[Õ j,Õ h.2,Õ h.1]
  rw[Q5.vj m n c]
  change ž ((e (a*x+b*x⁻¹)).2*(ů m n:Γ n))*ž ((e (a*x+b*x⁻¹)).1*(Ŧ m n:Γ m))=_
  rw[e.map_add,e.map_mul,e.map_mul,(lL c x j)]
  apply congrArg₂ (·* ·)
  ·congr 1
   simp[Prod.snd_add,Prod.snd_mul]
   ring
  ·congr 1
   simp[Prod.fst_add,Prod.fst_mul]
   ring
 ·rw[Ý j]
  by_cases i:é (e x).1
  ·have d:¬é (e x).2:=by intro d;have f:é (e x):=Prod.isUnit_iff.2 ⟨i,d⟩;simp_all
   rw[Ý d,zero_mul]
  ·rw[Ý i,mul_zero]
lemma sum_product (m n)[Φ m][Φ n](c)(a b:Γ (m*n)):sum (m*n) a b=sum n ((õ c a).2*(ů m n:Γ n)) ((õ c b).2*(ů m n:Γ n))*sum m ((õ c a).1*(Ŧ m n:Γ m)) ((õ c b).1*(Ŧ m n:Γ m)):=by let e:=õ c;let f:=λ v↦if é v then ž (((e a).2*(ů m n:Γ n))*v+((e b).2*(ů m n:Γ n))*v⁻¹) else 0;let d:=λ u↦if é u then ž (((e a).1*(Ŧ m n:Γ m))*u+((e b).1*(Ŧ m n:Γ m))*u⁻¹) else 0;rw[dl];calc _=∑x:Γ (m*n),f (e x).2*d (e x).1:=by apply Á rfl;intro x _hx;exact mh m n c a b x
 _=∑y:Γ m×Γ n,f y.2*d y.1:=(e.sum_comp (λ y↦f y.2*d y.1))
 _=∑u:Γ m,∑v:Γ n,f v*d u:=by rw[show (Ų:À (Γ m×Γ n))=(Ų:À (Γ m))×ˢ (Ų:À (Γ n)) by ext;simp];exact FW _ _ _
 _=∑u:Γ m,(∑v:Γ n,f v)*d u:=by apply Á rfl;intro u _hu;rw[ģ]
 _=(∑v:Γ n,f v)*∑u:Γ m,d u:=by rw[Ë]
 _=sum n ((e a).2*(ů m n:Γ n)) ((e b).2*(ů m n:Γ n))*sum m ((e a).1*(Ŧ m n:Γ m)) ((e b).1*(Ŧ m n:Γ m)):=by rw[dl,dl]
def cR {p:W}[Φ p](b r:Γ p):Γ p:=if r=0 then b else 0
section
variable {p:W}[Φ p][Í (Ψ p)]
lemma gs {b:Γ p}(a:b≠0):Yo (cR b)={0}:=by ext r;simp[ĉ.xp,AQ];unfold cR;by_cases c:r=0<;>simp[c,a]
lemma vc {b:Γ p}(a:b≠0)(t:Γ p):ĉ.Ē (cR b) t=b*t⁻¹:=by rw[ĉ.gD,gs a];simp[cR]
lemma vF {b:Γ p}(a:b≠0):sum p 0 b=∑t:Γ p,if t∈Yo (cR b) then 0 else ž (ĉ.Ē (cR b) t):=by rw[dl,gs a];apply Á rfl;intro t _ht;rw[vc a];by_cases c:t=0<;>simp[c]
lemma tQ (j:2<p){b:Γ p}(f:b≠0):‖sum p 0 b‖≤ Ó (p:O):=by
 let c:=cR b
 let a:=Yo c
 let e:a={0}:=by simpa[a,c] using gs f
 let i:a.Nonempty:=by rw[e];simp
 let h:a.card<p:=by rw[e];simp;omega
 have l:‖∑t:Γ p,if t∈a then 0 else ž (ĉ.Ē c t)‖≤((2*a.card-1:W):O)*Ó p:=by simpa[a] using Ņ.gq ((Dk:Ψ p).one_lt) c i h
 rw[vF f]
 have k:a.card=1:=by rw[e];simp
 have g:‖∑t:Γ p,if t∈a then 0 else ž (ĉ.Ē c t)‖≤ Ó p:=by simp_all
 simpa[a,c] using g
end
lemma gp (q)[Φ q](a b):‖sum q a b‖≤ q:=by rw[dl];calc _≤∑v:Γ q,‖if é v then ž (a*v+b*v⁻¹) else 0‖:=å _ _
 _≤∑_v:Γ q,(1:O):=by apply Å;intro v _hv;by_cases c:é v<;>simp[c,AddChar.norm_apply]
 _=q:=by simp
lemma tM {p}[Φ p][Í (Ψ p)](c:2<p)(a b):‖sum p a b‖≤4*Ó (p:O)*(if b=0 then Ó (p:O) else 1):=by
 by_cases g:b=0
 ·rw[Õ g]
  let d:Ó (p:O)*Ó (p:O)=p:=by grind
  calc ‖sum p a b‖≤ p:=gp p a b
   _≤4*Ó (p:O)*Ó (p:O):=by linarith
 ·rw[Ý g]
  by_cases h:a=0
  ·rw[h,Ŗ]
   exact(ó (tQ c g) (by let d:0≤ Ó (p:O):=Real.sqrt_nonneg _;linarith))
  ·rw[Ŗ]
   let f:=tN c h g
   let e:1≤ Ó (p:O):=((fT).2 (by exact_mod_cast(show 1≤ p by omega)))
   linarith
lemma mX {x m n}(a:Ã m n):zi x (m*n)=zi x m*zi x n:=by
 apply Nat.dvd_antisymm
 ·exact nV x m n
 ·apply Nat.dvd_gcd
  ·exact(a.gcd_both x x).mul_dvd_of_dvd_of_dvd (BJ x m) (BJ x n)
  ·exact FX (Fb x m) (Fb x n)
lemma uf {p B}(a:Ψ p):zi B p=if p∣B then p else 1:=by
 by_cases b:p∣B
 ·rw[Õ b]
  exact Nat.gcd_eq_right_iff_dvd.2 b
 ·rw[Ý b]
  exact Nat.coprime_iff_gcd_eq_one.1 ((a.coprime_iff_not_dvd).2 b).symm
lemma tP:∀q:W,∀ε:q≠0,∀B:W,Ð q→(∀p∈Ò q,2< p)→∀(a u:Γ q),é u→‖@sum q ⟨ε⟩ a ((B:Γ q)*u)‖≤(4:O)^(Ò q).card*Ó (q:O)*Ó (zi B q:O):=by intro q;induction q using l3 with
 | h q ih=>
  intro ε B γ δ a u μ
  let:Φ q:=⟨ε⟩
  by_cases η:q=1
  ·subst q
   simpa using (gp 1 a ((B:Γ 1)*u))
  ·obtain⟨p,α,κ⟩:=Nat.exists_prime_and_dvd η;obtain⟨m,β⟩:=κ;have Y:0< p:=α.pos;have i:q=m*p:=by simpa[ê] using β
   clear β;have k:m*p≠0:=by rw[← i];exact ε
   have d:m≠0:=(Nat.mul_ne_zero_iff.1 k).1;have H:0< m:=AC d;subst q;have n:m< m*p:=by simpa using (FN H).2 α.one_lt
   have V:Ð (m*p):=γ;have E:=Nat.squarefree_mul_iff.1 V;have b:Ã m p:=E.1;have o:Ð m:=E.2.1;have X:p∈(m*p).primeFactors:=by simp_all
   let K:2< p:=δ p X;let U:∀r∈Ò m,2< r:=by intro r ι;apply δ r;exact þ.2 ⟨(þ.1 ι).1,(BK ι).trans (BL m p),ε⟩
   let:Φ m:=⟨d⟩;let:Φ p:=⟨α.ne_zero⟩;let:Í (Ψ p):=⟨α⟩;let e:=õ b;let t:Γ p:=(e a).2*(ů m p:Γ p);let A:Γ m:=(e a).1*(Ŧ m p:Γ m);let c:Γ p:=(e u).2*(ů m p:Γ p);let l:Γ m:=(e u).1*(Ŧ m p:Γ m);let v:é (e u):=μ.map e.toRingHom;let D:é (e u).1∧é (e u).2:=Prod.isUnit_iff.1 v;let s:é c:=D.2.mul (jM m p b);let x:é l:=D.1.mul (su m p b);let w:(e ((B:Γ (m*p))*u)).2*(ů m p:Γ p)=(B:Γ p)*c:=by simp only[e,c,za,Prod.snd_mul];rw[show (õ b (B:Γ (m*p))).2=(B:Γ p) by simp[õ]];ring
   let y:(e ((B:Γ (m*p))*u)).1*(Ŧ m p:Γ m)=(B:Γ m)*l:=by simp only[e,l,za,Prod.fst_mul];rw[show (õ b (B:Γ (m*p))).1=(B:Γ m) by simp[õ]];ring
   let G:=tM K t ((B:Γ p)*c);let C:((B:Γ p)*c=0)↔p∣B:=by rw[mul_eq_zero];let f:c≠0:=IsUnit.ne_zero s;simp[f,k6]
   let R:(if (B:Γ p)*c=0 then Ó (p:O) else 1)=Ó (zi B p:O):=by
    rw[uf α]
    by_cases ζ:p∣B
    ·rw[Õ ζ,Õ (C.2 ζ)]
    ·rw[Ý ζ,Ý (not_congr C |>.2 ζ)]
     simp
   let P:‖sum p t ((B:Γ p)*c)‖≤4*Ó (p:O)*Ó (zi B p:O):=by simpa only[R] using G
   let g:=ih m n d B o U A l x;let z:=sum_product m p b a ((B:Γ (m*p))*u);rw[w,y] at z;simp only[š];rw[z,æ];calc ‖sum p t ((B:Γ p)*c)‖*‖sum m A ((B:Γ m)*l)‖ ≤ (4*Ó (p:O)*Ó (zi B p:O))*((4:O)^(Ò m).card*Ó (m:O)*Ó (zi B m:O)):=Dn P g (ã _) (by positivity)
    _=(4:O)^(m*p).primeFactors.card*Ó (m*p:O)*Ó (zi B (m*p):O):=by
     let Q:p∉m.primeFactors:=by intro θ;let S:=BK θ;exact α.ne_one (b.symm.eq_one_of_dvd S)
     let T:(m*p).primeFactors=m.primeFactors ∪ {p}:=by rw[AE d α.ne_zero,α.primeFactors]
     let F:(m*p).primeFactors.card=m.primeFactors.card+1:=by rw[T];simp[Q]
     let M:Ó (m*p:O)=Ó (m:O)*Ó (p:O):=by rw[ii (Ü m)]
     let j:zi B (m*p)=zi B m*zi B p:=mX b;let L:Ó (zi B (m*p):O)=Ó (zi B m:O)*Ó (zi B p:O):=by rw[j];push_cast;rw[ii (Ü (zi B m))]
     rw[F,ğ,M,L]
     ring_nf
lemma tO (q B:W)[Φ q](b:Ð q)(c:∀p∈Ò q,2<p)(a u:Γ q)(d:é u):‖sum q a ((B:Γ q)*u)‖≤(4:O)^(Ò q).card*Ó (q:O)*Ó (zi B q:O):=tP q (ň q) B b c a u d
end ċ
end ą
namespace Ď
open Finset OMA.R_Erdos387_erdos_387_R1
lemma vg {k n p:W}(d:k≤ n)(c:Ψ p)(a:k≤ p)(f:p^2∣(ź n k)):∃i:Fin k,p^2∣n-i:=by
 let h:p^2∣∏i:Fin k,(n-i):=by rw[Fin.prod_univ_eq_prod_range (λ i↦n-i),← Gn,Go];exact EQ f _
 let ⟨i,_,g⟩:=(c.prime.dvd_finsetProd_iff _).1 ((nK p (by decide:2≠0)).trans h)
 refine⟨i,?_⟩
 let e:Ã p (∏j∈Ź univ i,(n-j.1)):=by apply Ã.prod_right;intro j b;exact c.coprime_iff_not_dvd.2 λ hj'↦(AJ.1 b).1 (distinct_shift d a j i hj' g)
 rw[← AI _ _ (ë i)] at h
 exact(e.pow_left 2).dvd_of_dvd_mul_right h
lemma tv {S:Ą}{k N z}(u:0< z)(e:k≤ z)(l:∀n∈S,k≤ n∧n≤ N∧∀p:W,Ψ p→ p∣(ź n k)→ z≤ p):((#(S.filter λ n↦¬Ð (ź n k)):W):O)≤2*k*N/z:=by
 let C (i:Fin k)(p:W):=(Ä 1 (N/p^2)).image λ m↦p^2*m+i.1
 let c:(S.filter λ n↦¬Ð (ź n k))⊆univ.biUnion (λ i↦(Ä z N).biUnion (C i)):=by
  intro n d
  let ⟨w,v⟩:=Θ.1 d
  let ⟨x,ε,γ⟩:=l n w
  rw[Nat.squarefree_iff_prime_squarefree] at v
  push Not at v
  let ⟨p,β,y⟩:=v
  let j:p^2∣(ź n k):=by simpa[Eh] using y
  let b:=γ p β ((nK p (by decide:2≠0)).trans j)
  let ⟨i,m,δ⟩:=vg x β (e.trans b) j
  let a:0< m:=by grind
  let g:=calc p≤ p^2:=Nat.le_self_pow (by decide) _
   _≤ p^2*m:=j9 _ a
   _≤ N:=by omega
  apply zk.2
  refine⟨i,ë _,zk.2 ⟨p,É.2 ⟨b,g⟩,?_⟩⟩
  apply ý.2
  refine⟨m,É.2 ⟨a,(Ĭ (ħ β.pos 2)).2 ?_⟩,by omega⟩
  rw[ê]
  omega
 let h:=(ó (Þ c) (ó jt (Å λ i _↦(ó jt (Å λ p _↦(card_image_le (s:=Ä 1 (N/p^2)) (f:=λ m↦p^2*m+(i:Fin k).1)).trans_eq (by simp:#(Ä 1 (N/p^2))=N/p^2))))))
 simp[ò,card_univ,FZ,DQ] at h
 let r:((#(S.filter λ n↦¬Ð (ź n k)):W):O)≤(k:O)*∑p∈Ä z N,((N/p^2:W):O):=mod_cast h
 apply r.trans
 let o:Ä z N=Ioo (z-1) (N+1):=by ext p;simp;omega
 let t:(∑p∈Ä z N,((p:O)^2)⁻¹)≤2/(z:O):=by
  rw[o]
  let q:((z-1:W):O)+1=z:=mod_cast (by omega:z-1+1=z)
  simpa[q] using ET (α:=O) (z-1) (N+1)
 calc
  _≤(k:O)*∑p∈Ä z N,((N:O)/(p:O)^2):=by gcongr with p;exact_mod_cast(Nat.cast_div_le (α:=O) (m:=N) (n:=p^2))
  _=k*((N:O)*∑p∈Ä z N,((p:O)^2)⁻¹):=by simp[zh,Ë]
  _≤ k*((N:O)*(2/z)):=by gcongr
  _=_:=by ring
end Ď
namespace ą
namespace ĉ
section
variable {p:W}[Φ p]
lemma mH [Í (Ψ p)](P:À (Γ p))(c:(Ű P))(h:P≠Ų){d}(i:d≠0):∃r,r∈P∧r-d∉P:=by
 by_contra hnone
 let f:∀r,r∈P→ r - d∈P:=by grind
 let ⟨r,e⟩:=c
 let g:∀n:W,r-(n:Γ p)*d∈P:=by intro n;induction n with
  | zero=>simpa using e
  | succ n ih=>
   convert (f (r-(n:Γ p)*d) ih) using 1
   push_cast
   ring
 apply h
 apply Finset.eq_univ_of_forall
 intro x
 let z:=(r-x)*d⁻¹
 let b:=g z.val
 rw[k7] at b
 let a:r-z*d=x:=by grind
 rwa [a] at b
def œ (a:Ă p)(t r:Γ p):Γ p:=a (r+t)
def bZ (a:Ă p)(b c r:Γ p):Γ p:=œ a b r-œ a c r
lemma gu (a:Ă p)(t:Γ p):o (œ a t)=(o a).image (λ r↦r-t):=by
 ext r
 rw[xp,ý]
 constructor
 ·intro b
  refine⟨r+t,?_,by ring⟩
  simpa[œ] using b
 ·rintro⟨s,hs,rfl⟩
  simpa[œ] using hs
lemma ke (a:Ă p)(b c:Γ p):o (bZ a b c)⊆o (œ a b)∪ o (œ a c):=by simp [œ,bZ,o];grind
lemma lD (a:Ă p)(b d:Γ p):(o (bZ a b d)).card≤2*(o a).card:=by
 let c (t:Γ p):Dr (λ r↦r-t):=by intro r s f;simp_all
 let e (t:Γ p):(o (œ a t)).card=(o a).card:=by rw[gu,kI _ (c t)]
 calc _≤(o (œ a b)∪ o (œ a d)).card:=Þ (ke a b d)
  _≤(o (œ a b)).card+(o (œ a d)).card:=FQ _ _
  _=2*(o a).card:=by rw[e,e];omega
lemma tS [Í (Ψ p)](b:Ă p)(i:(o b).Nonempty)(f:(o b).card<p)(a c:Γ p)(e:a≠c):(o (bZ b a c)).Nonempty:=by
 let j:o b≠Ų:=by intro d;rw[d] at f;simp at f
 let ⟨r,k,g⟩:=mH (o b) i j (EU.2 e)
 let h:b (r-(a-c))=0:=by simp_all
 refine⟨r-a,?_⟩
 rw[xp]
 simp only[bZ,œ]
 rw[show r-a+a=r by ring,show r-a+c=r-(a-c) by ring,h,DV]
 exact(xp b r).1 k
def Ū (a:Ă p):ú (Γ p×Γ p)→ Ă p
 | [],r=>a r
 | shifts::rest,r=>bZ (Ū a rest) shifts.1 shifts.2 r
lemma gM (b:Ă p)(a:ú (Γ p×Γ p)):(o (Ū b a)).card≤2^(Ñ a)*(o b).card:=by induction a with
 | nil=>simp[Ū]
 | cons t a ih=>calc _≤2*(o (Ū b a)).card:=(lD (Ū b a) t.1 t.2)
  _≤2*(2^(Ñ a)*(o b).card):=ï 2 ih
  _=2^(Ñ (t::a))*(o b).card:=by simp[ğ];ring
lemma tT [Í (Ψ p)](b:Ă p)(g:(o b).Nonempty)(a:ú (Γ p×Γ p))(e:∀t∈a,t.1≠t.2)(f:2^(Ñ a)*(o b).card<p):(o (Ū b a)).Nonempty:=by induction a with
 | nil=>simpa[Ū] using g
 | cons t a ih=>
  let c:2^(Ñ a)*(o b).card<p:=by apply DW _ f;simp[Eo,ğ];grind
  let i:=ih (by simp_all) c
  exact tS (Ū b a) i ((gM b a).trans_lt c) t.1 t.2 (e t (by simp))
def bN (c a0 r:Γ p):Γ p:=if r=a0 then c else 0
lemma gt {c a0:Γ p}(a:c≠0):o (bN c a0)={a0}:=by ext r;simp[bN,a]
lemma vf [Í (Ψ p)]{c a0:Γ p}(e:c≠0)(a:ú (Γ p×Γ p))(f:∀t∈a,t.1≠t.2)(b:2^(Ñ a)<p):(o (Ū (bN c a0) a)).Nonempty:=by
 let d:=gt (a0:=a0) e
 apply tT (bN c a0)
 ·rw[d]
  simp
 ·exact f
 · grind
lemma ky (a:Ă p)(t x:Γ p):Ē (œ a t) x=Ē a (x+t):=by unfold Ē;refine BA (Equiv.addRight t) _ _ ?_;intro r;change a (r+t)*(x-r)⁻¹=a (r+t)*(x+t-(r+t))⁻¹;congr 2;ring
lemma va (a:Ă p)(b c x:Γ p):Ē (bZ a b c) x=Ē a (x+b) - Ē a (x+c):=by change(∑r:Γ p,(œ a b r - œ a c r)*(x-r)⁻¹)=_;simp_rw[sub_mul];rw[Bt];change Ē (œ a b) x - Ē (œ a c) x=_;rw[ky,ky]
lemma vd (c a x:Γ p):Ē (bN c (-a)) x=c*(a+x)⁻¹:=by simp [Ē,bN];ring
def bR (f:Ă p):ú (Γ p×Γ p)→ Ă p
 | [],x=>f x
 | shifts::rest,x=>bR f rest (x+shifts.1) - bR f rest (x+shifts.2)
lemma vb (b:Ă p)(a:ú (Γ p×Γ p))(x:Γ p):Ē (Ū b a) x=bR (Ē b) a x:=by induction a generalizing x with
 | nil=>rfl
 | cons t a ih=>change Ē (bZ (Ū b a) t.1 t.2) x=bR (Ē b) a (x+t.1) - bR (Ē b) a (x+t.2);rw[va,ih,ih]
lemma tE [Í (Ψ p)]{c a0:Γ p}(d:c≠0)(a:ú (Γ p×Γ p))(g:∀t∈a,t.1≠t.2)(e:2^(Ñ a)<p):let b:=Ū (bN c a0) a
 ‖∑x:Γ p,if x∈o b then 0 else ž (Ē b x)‖≤((2*2^(Ñ a)-1:W):O)*Ó p:=by
 intro b
 let h:=by simpa[gt d,Finset.card_singleton,Ŗ,b] using gM (bN c a0) a
 apply(Ņ.gq (Dk:Ψ p).one_lt b (vf (a0:=a0) d a g e) (h.trans_lt e)).trans
 gcongr
end
end ĉ
def ă (z m:W):Prop:=∀p:W,Ψ p→ p<z→¬p∣m
def dm (n:W):Prop:=∀p:W,Ψ p→ p∣n→ p^2∣n
section
variable {ι:Type*} [ä ι] [Dc ι]
def aY (A:À ι)(s:ι→ W):W:=∑i∈A,∏j∈(Ź (Ų:À ι) i),s j
def bX (A:À ι)(s:ι→ W):ℚ:=∑i∈A,(s i:ℚ)⁻¹
lemma ul (s:ι→ W){i}(b:0<s i):((∏j:ι,s j:W):ℚ)*(s i:ℚ)⁻¹=((∏j∈(Ź (Ų:À ι) i),s j:W):ℚ):=by rw[((AI (Ų:À ι) s (ë i)).symm)];push_cast;field_simp
lemma kk (A)(s:ι→ W)(a:∀i,0<s i):((∏j:ι,s j:W):ℚ)*bX A s=(aY A s:W):=by simp_rw[bX,Ë];unfold aY;push_cast;apply Á rfl;intro i b;simpa using ul s (a i)
lemma uD (A)(s:ι→ W)(b:∀i,0<s i)(c:bX A s=bX ((Ų) \ A) s):aY A s=aY ((Ų:À ι) \ A) s:=by let a:=Ö (λ x:ℚ↦((∏j:ι,s j:W):ℚ)*x) c;rw[kk A s b,kk ((Ų:À ι) \ A) s b] at a;exact_mod_cast a
lemma kg (s:ι→ W){p}(_hp:Ψ p){i j:ι}(b:p∣s i)(a:j≠i):p∣∏t∈(Ź (Ų:À ι) j),s t:=(b.trans (Fx s (AJ.2 ⟨a.symm,ë i⟩)))
lemma ki (A:À ι)(s:ι→ W){p}(b:Ψ p){i}(a:p∣s i):p∣aY (Ź A i) s:=by unfold aY;apply FL;intro j c;rw[AJ] at c;exact kg s b a c.1
lemma kj (A)(s:ι→ W){p}(b:Ψ p){i:ι}(a:p∣s i)(c:i∉A):p∣aY A s:=by unfold aY;apply FL;intro j d;exact kg s b a (by grind)
lemma kl (A:À ι)(s:ι→ W){i}(a:i∈A):aY A s=(∏j∈(Ź (Ų:À ι) i),s j)+aY (Ź A i) s:=by rw[show A=insert i (Ź A i) by simp_all];simp[aY]
lemma mK (A:À ι)(s:ι→ W)(d:aY A s=aY ((Ų:À ι) \ A) s){p}(c:Ψ p){i}(b:p∣s i):∃j:ι,j≠i∧p∣s j:=by
 by_contra hno
 push Not at hno
 let e:¬p∣∏j∈(Ź (Ų:À ι) i),s j:=by apply c.prime.not_dvd_finsetProd;grind
 by_cases g:i∈A
 ·let l:=ki A s c b
  let m:=kj ((Ų:À ι) \ A) s c b (by simp[g])
  let a:p∣(∏j∈(Ź (Ų:À ι) i),s j)+aY (Ź A i) s:=by rw[← kl A s g,d];exact m
  exact e ((Nat.dvd_add_left l).1 a)
 ·let f:i∈(Ų:À ι) \ A:=by simp[g]
  let B:=((Ų:À ι) \ A)
  let a:p∣(∏j∈(Ź (Ų:À ι) i),s j)+aY (Ź B i) s:=by rw[← kl B s f,← d];exact kj A s c b g
  exact e ((Nat.dvd_add_left (ki B s c b)).1 a)
omit [Dc ι] in
lemma ug (s:ι→ W){p}{i j:ι}(b:i≠j)(a:p∣s i)(c:p∣s j):p^2∣∏t:ι,s t:=by
 let T:=(Ź (Ų.erase i) j)
 let f:(∏t:ι,s t)=s i*s j*∏t∈T,s t:=by rw[← AI (Ų:À ι) s (ë i)];rw[← AI (Ź (Ų:À ι) i) s (AJ.2 ⟨b.symm,ë j⟩)];ring
 rw[f]
 simpa[Eh] using nW (FX a c) (∏t∈T,s t)
lemma ss (A:À ι)(s:ι→ W)(a:aY A s=aY ((Ų:À ι) \ A) s):dm (∏i:ι,s i):=by intro p c b;let ⟨i,_hi,d⟩:=(c.prime.dvd_finsetProd_iff s).1 b;let ⟨j,f,e⟩:=mK A s a c d;exact ug s f.symm d e
lemma st (A:À ι)(s:ι→ W)(a:∀i,0<s i)(b:bX A s=bX ((Ų:À ι) \ A) s):dm (∏i:ι,s i):=(ss A s (uD A s a b))
section
def ļ (A:À ι)(U:Ą):À (ι→ W):=by exact(AO λ _:ι↦U).filter λ s↦bX A s=bX ((Ų:À ι) \ A) s
section
variable {A:À ι}{U:Ą}
lemma eL {s:ι→ W}(a:s∈ļ A U)(i):s i∈U:=by rw[ļ,Θ] at a;exact Ĳ.1 a.1 i
lemma ut {s:ι→ W}(a:s∈ļ A U):bX A s=bX ((Ų:À ι) \ A) s:=by rw[ļ,Θ] at a;exact a.2
lemma uw (b:∀u∈U,0<u){s:ι→ W}(a:s∈ļ A U):0<∏i:ι,s i:=by apply AA;intro i c;exact b (s i) (eL a i)
lemma uu {T}(a:∀u∈U,u≤ T){s:ι→ W}(b:s∈ļ A U):(∏i:ι,s i)≤ T^Ù ι:=by calc
 (∏i:ι,s i)≤∏_i:ι,T:=by
  apply AV
  ·intro i c
   omega
  ·intro i c
   exact a (s i) (eL b i)
 _=T^Ù ι:=by simp
lemma uy (b:∀u∈U,0<u){s:ι→ W}(a:s∈ļ A U):dm (∏i:ι,s i):=by
 apply st A s
 ·intro i
  exact b (s i) (eL a i)
 ·exact ut a
end
lemma uB (A)(U){N}(a:N≠0):(ŋ (λ s↦(∏i:ι,s i)=N) (ļ A U))⊆AO (λ _:ι↦Ł N):=by intro s b;rw[Θ] at b;rw[Ĳ];intro i;rw[BM];refine⟨?_,a⟩;rw[← b.2];exact Fx s (ë i)
lemma uA (A)(U){N}(a:N≠0):(ŋ (λ s↦(∏i:ι,s i)=N) (ļ A U)).card≤ (Ł N).card^Ù ι:=by
 calc _≤(AO (λ _:ι↦Ł N)).card:=Þ (uB A U a)
  _=(Ł N).card^Ù ι:=by simp
end
end
section
open scoped ArithmeticFunction.Omega
lemma ly {n:W}(a:n≠0):(Ł n).card≤2^EE n:=by rw[Nat.card_divisors a,ArithmeticFunction.cardFactors_eq_sum_factorization];calc
 ∏p∈Ò n,(m5 n p+1)≤∏p∈Ò n,2^(m5 n) p:=by
  apply AV
  ·intro p b
   omega
  ·intro p b
   exact Nat.succ_le_iff.2 (m5 n p).lt_two_pow_self
 _=2^n.factorization.sum (λ _ e↦e):=by rw[Finsupp.sum];exact Finset.prod_pow_eq_pow_sum (Ò n) (λ p↦m5 n p) 2
lemma vN {z n:W}(b:n≠0)(c:ă z n):z^EE n≤ n:=by rw[ArithmeticFunction.cardFactors_apply];calc _≤ n.primeFactorsList.prod:=by apply List.pow_card_le_prod;intro p a;by_contra hpz;exact c p (m1 a) (Nat.lt_of_not_ge hpz) (gc a)
 _=n:=iu b
lemma lv {z n L:W}(d:1<z)(c:n≠0)(e:ă z n)(f:n<z^(L+1)):EE n≤ L:=by
 by_contra hnot
 let a:L+1≤ EE n:=by omega
 let b:=î d.le a
 let g:=vN c e
 omega
lemma gK {z n L:W}(c:1<z)(a:n≠0)(d:ă z n)(b:n<z^(L+1)):(Ł n).card≤2^L:=(ó (ly a) (î (by omega) (lv c a d b)))
def ũ (n:W):W:=∏p∈Ò n,p^(m5 n p/2)
def bz (n:W):W:=∏p∈Ò n,p^(m5 n p % 2)
lemma dV {n}(a:n≠0):ũ n^2*bz n=n:=by rw[ũ,bz,← Finset.prod_pow,← i5];calc _=∏p∈Ò n,p^(m5 n) p:=by apply Bf rfl;intro p b;rw[← Ġ,← ü];congr 1;omega
 _=n:=(Nat.prod_primeFactors_pow_factorization a).symm
lemma hY (n):0<ũ n:=by unfold ũ;apply AA;intro p a;exact ħ (BN (by simpa using a)).pos _
lemma mR (n):0<bz n:=by unfold bz;apply AA;intro p a;exact ħ (BN (by simpa using a)).pos _
lemma mQ {n}(g:n≠0)(b:dm n):bz n∣ũ n:=by unfold bz ũ;apply GB;intro p c;let e:=BN (by simpa using c);let a:=b p e (BK (by simpa using c));let d:=(e.pow_dvd_iff_le_factorization g).1 a;apply pow_dvd_pow p;omega
lemma mS {n}(b:n≠0):ũ n∣n:=by let a:=nW (nK (ũ n) (by omega:(2:W)≠0)) (bz n);rw[dV b] at a;exact a
lemma mV {n R}(c:n≠0)(b:n≤ R):ũ n^2≤ R:=by rw[← dV c] at b;exact(j9 _ (mR n)).trans b
lemma mT {n R}(b:n≠0)(a:n≤ R):ũ n≤ zI R:=by rw[Nat.le_sqrt'];exact mV b a
lemma mU {z n}(a:n≠0)(b:ă z n):ă z (ũ n):=by intro p e c d;exact b p e c (d.trans (mS a))
def cj (z R:W):Ą:=by exact(ŋ (ă z) (Ä 1 R))
def bw (z R:W):Ą:=by exact(Ä 1 R).filter λ n↦dm n∧ă z n
def eO (n:W):Σ _a:W,W:=⟨ũ n,bz n⟩
lemma vi:Ef eO (Set.Ici 1:Set W):=by
 intro m g n f e
 change 1≤ m at g
 change 1≤ n at f
 let a:m≠0:=by omega
 let b:n≠0:=by omega
 let d:ũ m=ũ n:=Ö Sigma.fst e
 let c:bz m=bz n:=by simpa[eO] using Ö Sigma.snd e
 rw[← dV a,← dV b,d,c]
lemma uT (z R):(bw z R).card≤∑a∈cj z (zI R),(Ł a).card:=by
 let A:=cj z (zI R)
 let T:=A.sigma λ a↦Ł a
 calc
  (bw z R).card≤ T.card:=by
   apply Ga eO
   ·intro n c
    change n∈bw z R at c
    rw[bw,Θ,É] at c
    change eO n∈A.sigma (λ a↦Ł a)
    rw[Finset.mem_sigma]
    let b:n≠0:=by omega
    refine⟨?_,?_⟩
    ·change ũ n∈cj z (zI R)
     rw[cj,Θ,É]
     exact⟨⟨hY n,mT b c.1.2⟩,mU b c.2.2⟩
    ·rw[BM]
     exact⟨mQ b c.2.1,(hY n).ne'⟩
   ·apply vi.mono
    intro n c
    change n∈bw z R at c
    rw[bw,Θ,É] at c
    exact c.1.1
  _=∑a∈cj z (zI R),(Ł a).card:=by simp[T,A]
lemma uU {z R L}(d:1<z)(c:R<z^(L+1)):(bw z R).card≤ zI R*2^L:=by
 let A:=cj z (zI R)
 calc _≤∑a∈A,(Ł a).card:=uT z R
  _≤∑_a∈A,2^L:=by apply Å;intro a e;let b:=e;change a∈cj z (zI R) at b;rw[cj,Θ,É] at b;apply gK d (by omega) b.2;exact DW (b.1.2.trans (Nat.sqrt_le_self R)) c
  _=A.card*2^L:=by simp
  _≤ zI R*2^L:=by gcongr;dsimp[A];exact Þ (by intro a e;rw[cj,Θ] at e;exact e.1) |>.trans (by simp)
section
variable {ι:Type*}[ä ι][Dc ι]
lemma ux {A:À ι}{U:Ą}{z}(a:∀u∈U,ă z u){s:ι→ W}(b:s∈ļ A U):ă z (∏i:ι,s i):=by intro p e d c;let ⟨i,_hi,f⟩:=(e.prime.dvd_finsetProd_iff s).1 c;exact a (s i) (eL b i) p e d f
lemma uv {A:À ι}{U:Ą}{z T:W}(c:∀u∈U,0<u)(a:∀u∈U,u≤ T)(d:∀u∈U,ă z u){s:ι→ W}(b:s∈ļ A U):(∏i:ι,s i)∈bw z (T^Ù ι):=by rw[bw,Θ,É];exact⟨⟨uw c b,uu a b⟩,uy c b,ux d b⟩
lemma uz (A:À ι)(U:Ą){z T L:W}(e:1<z)(h:∀u∈U,0<u)(a:∀u∈U,u≤ T)(g:∀u∈U,ă z u)(d:T^Ù ι<z^(L+1)):(ļ A U).card≤ zI (T^Ù ι)*2^L*(2^L)^Ù ι:=by
 let R:=T^Ù ι
 let Q:=bw z R
 let P:(ι→ W)→ W:=λ s↦∏i:ι,s i
 calc _=∑N∈Q,(ŋ (λ s↦P s=N) (ļ A U)).card:=FO (by intro s b;exact uv h a g b)
  _≤∑_N∈Q,(2^L)^Ù ι:=by apply Å;intro N f;let c:=f;change N∈bw z R at c;rw[bw,Θ,É] at c;exact(ó (uA A U (by omega)) (As (by apply gK e (by omega) c.2.2;exact DW c.1.2 d) (Ù ι)))
  _=Q.card*(2^L)^Ù ι:=by simp
  _≤(zI R*2^L)*(2^L)^Ù ι:=by gcongr;exact uU e d
  _=zI (T^Ù ι)*2^L*(2^L)^Ù ι:=rfl
end
lemma vh (T a):zI (T^(2*a))=T^a:=by rw[show T^(2*a)=(T^a)^2 by rw[← Ġ];congr 1;omega];exact Nat.sqrt_eq' _
open Finset Nat Real
namespace Ĥ
lemma mL:∃C:O,0<C∧∃N:W,∀t:W,N≤ t→(zx t:O)≤ C*t/Δ t:=by
 let ⟨x,c⟩:=Filter.eventually_atTop.1 (Chebyshev.eventually_primeCounting_le (ε:=(1:O)) (by norm_num))
 let ⟨N,b⟩:=exists_nat_ge x
 refine⟨Δ 4+1,?_,N,?_⟩
 ·positivity
 ·intro t a
  simpa[Nat.floor_natCast] using c (t:O) (ó b (mod_cast a))
lemma gx (t):zx t≤ t:=by rw[← BO];calc _≤#(Ä 1 t):=by apply Þ;intro p a;exact É.2 ⟨(Bj a).one_lt.le,(zJ.1 a).1⟩
 _≤ t:=by simp
lemma hU:∃C:O,0<C∧∀t:W,2≤ t→(zx t:O)≤ C*t/Δ t:=by
 let ⟨C,m,N,l⟩:=mL
 let a:=C+Δ (N+1:W)+1
 let d:0<a:=by positivity
 refine⟨a,d,?_⟩
 intro t k
 let e:0<Δ t:=(zy (by exact_mod_cast(show 1<t by omega)))
 by_cases g:N≤ t
 ·let c:C≤ a:=by let b:=m4 (N+1);linarith
  exact(ó (l t g) (by apply(EM e).2;exact Ï c (by positivity)))
 ·let h:t≤ N:=by omega
  let i:Δ t≤ Δ (N+1:W):=by
   apply Real.strictMonoOn_log.monotoneOn
   ·exact Set.mem_Ioi.2 (by positivity)
   ·exact Set.mem_Ioi.2 (by positivity)
   ·exact_mod_cast(show t≤ N+1 by omega)
  let f:(zx t:O)≤ t:=mod_cast gx t
  refine f.trans ?_
  apply(ÿ e).2
  nlinarith
def Ğ (z j:W):Ą:=by exact(ù z).filter λ p↦zt 2 p=j
lemma vC (z j):(∑p∈Ğ z j,(1:O)/p)≤#(Ğ z j)/(2:O)^j:=by
 calc
  (∑p∈Ğ z j,(1:O)/p)≤∑_p∈Ğ z j,(1:O)/(2:O)^j:=by
   apply Å
   intro p a
   let b:=Θ.1 (show p∈(ŋ (λ q↦zt 2 q=j) (ù z)) by simpa[Ğ] using a)
   let d:2^j≤ p:=by rw[← b.2];exact l9 2 ((Bj b.1).ne_zero)
   exact Ej (by positivity) (mod_cast d)
  _=#(Ğ z j)/(2:O)^j:=by simp[zh]
lemma lF (z j):#(Ğ z j)≤ zx (2^(j+1)):=by rw[← BO];apply Þ;intro p b;rw[Ğ,Θ] at b;rw[zJ];refine⟨?_,Bj b.1⟩;let a:p<2^(zt 2 p).succ:=l5 (by omega) p;grind
lemma vD (z j:W):(∑p∈Ğ z j,(1:O)/p)≤(zx (2^(j+1)):O)/(2:O)^j:=by
 refine(vC z j).trans ?_
 apply Ek
 ·exact_mod_cast lF z j
 ·positivity
lemma ue {C:O}(g:0<C)(c:∀t:W,2≤ t→(zx t:O)≤ C*t/Δ t){j:W}(e:1≤ j):(zx (2^(j+1)):O)/(2:O)^j≤(2*C/Δ 2)*(j:O)⁻¹:=by
 let h:(0:O)<j+1:=by positivity
 let b:=c (2^(j+1)) (by grind)
 calc _≤(C*(2^(j+1):W)/Δ (2^(j+1):W))/(2:O)^j:=by apply Ek b;positivity
  _=(2*C/Δ 2)*((j+1:W):O)⁻¹:=by rw[show ((2^(j+1):W):O)=(2:O)^(j+1) by norm_cast,zT,ğ];push_cast;field_simp
  _≤(2*C/Δ 2)*(j:O)⁻¹:=by
   apply Ê
   ·exact inv_anti₀ (mod_cast (show 0<j by omega)) (by norm_num)
   ·positivity
end Ĥ
namespace W7
def dT (b a c:W):À (W×W):=by exact((ù c).product (ù c)).filter λ d↦b<d.2∧d.2<d.1∧d.1<a*d.2
def bY (b a c:W):O:=∑qr∈dT b a c,(1:O)/(qr.1*qr.2:W)
lemma mf (c b d):bY c b d=∑q∈ù d,(1:O)/q*∑r∈(ŋ (λ r↦c<r∧r<q∧q<b*r) (ù d)),(1:O)/r:=by
 unfold bY dT
 rw[ð]
 rw[show (∑a∈(ù d).product (ù d),if c<a.2∧a.2<a.1∧a.1<b*a.2 then (1:O)/(a.1*a.2:W) else 0)=∑q∈ù d,∑r∈ù d,if c<r∧r<q∧q<b*r then (1:O)/(q*r:W) else 0 by exact FW _ _ _]
 apply Á rfl
 intro q f
 rw[Ë]
 rw[ð]
 apply Á rfl
 grind
lemma kc (z:W)(J:Ą):(↑J:Set W).PairwiseDisjoint (Ĥ.Ğ z):=by intro i d j e c;change Disjoint (Ĥ.Ğ z i) (Ĥ.Ğ z j);rw[Fq];intro p a b;rw[Ĥ.Ğ,Θ] at a b;omega
lemma kF {C:O}(b:0<C)(c:∀t:W,2≤ t→(zx t:O)≤ C*t/Δ t){z j:W}(a:1≤ j):(∑p∈Ĥ.Ğ z j,(1:O)/p)≤(2*C/Δ 2)*(j:O)⁻¹:=(ó (Ĥ.vD z j) (Ĥ.ue b c a))
def cl (R G a:W):Ą:=(Ä R a).filter λ b↦a≤ b+G+1
lemma lx (R G a):#(cl R G a)≤ G+2:=by calc _≤#(Ä (a-(G+1)) a):=by apply Þ;intro c b;rw[cl,Θ,É] at b;grind
 _≤ G+2:=by simp;omega
lemma mc {e b c R G q}(k:2^R≤ e)(g:b≤2^G):(ŋ (λ r↦e<r∧r<q∧q<b*r) (ù c))⊆(cl R G (zt 2 q)).biUnion (Ĥ.Ğ c):=by
 intro r h
 rw[Θ] at h
 let a:=zt 2 r
 let f:=zt 2 q
 let l:a≤ f:=l4 (Fd h.2.2.1)
 let i:=by calc q<b*r:=h.2.2.2
   _≤2^G*r:=ġ r g
   _<2^G*2^(a+1):=(FN (show 0<2^G by grind)).2 (by simpa[a] using l5 (by norm_num:1<2) r)
   _=2^(G+(a+1)):=(ü 2 G (a+1)).symm
 let d:f≤ a+G+1:=by let j:=Nat.log_lt_of_lt_pow' (by omega:G+(a+1)≠0) i;omega
 rw[zk]
 refine⟨a,?_,?_⟩
 ·rw[cl,Θ,É]
  exact⟨⟨(by apply Nat.le_log_of_pow_le (by norm_num);exact (ó k (Fd h.2.1))),l⟩,d⟩
 ·rw[Ĥ.Ğ,Θ]
  exact⟨h.1,rfl⟩
lemma mb {C}(j:0<C)(o:∀t:W,2≤ t→(zx t:O)≤ C*t/Δ t){d b medium R G q:W}(f:1≤ R)(w:2*(G+1)≤ R)(k:2^R≤ d)(i:b≤2^G)(e:R≤ zt 2 q):(∑r∈(ŋ (λ r↦d<r∧r<q∧q<b*r) (ù medium)),(1:O)/r)≤2*(2*C/Δ 2)*(G+2:W)*(zt 2 q:O)⁻¹:=by
 let a:=zt 2 q
 let J:=cl R G a
 let A:O:=2*C/Δ 2
 let y:(0:O)<a:=mod_cast (ó f e)
 calc _≤∑r∈J.biUnion (Ĥ.Ğ medium),(1:O)/r:=Fn (by simpa[J,a] using mc k i) (by intro r _ _;positivity)
  _=∑h∈J,∑r∈Ĥ.Ğ medium h,(1:O)/r:=by rw[Finset.sum_biUnion (kc medium J)]
  _≤∑h∈J,A*(h:O)⁻¹:=by
   apply Å
   intro h l
   let g:R≤ h∧h≤ a∧a≤ h+G+1:=by dsimp[J] at l;rw[cl,Θ,É] at l;omega
   simpa[A] using kF j o (f.trans g.1)
  _≤∑_jr∈J,2*A*(a:O)⁻¹:=by
   apply Å
   intro h l
   let g:R≤ h∧h≤ a∧a≤ h+G+1:=by dsimp[J] at l;rw[cl,Θ,É] at l;omega
   let x:(0:O)<h:=mod_cast (f.trans g.1)
   let c:=by
    let v:=by exact(Į (by norm_num:(0:O)<2)).2 (by
      have:(a:O)≤2*(h:O):=mod_cast (by omega)
      simpa[ê] using this)
    calc _≤((a:O)/2)⁻¹:=inv_anti₀ (by positivity) v
     _=2*(a:O)⁻¹:=by field_simp
   calc _≤ A*(2*(a:O)⁻¹):=Ê c (by positivity)
    _=2*A*(a:O)⁻¹:=by ring
  _=(#J:O)*(2*A*(a:O)⁻¹):=by simp
  _≤(G+2:W)*(2*A*(a:O)⁻¹):=by gcongr;exact_mod_cast lx R G a
  _=2*(2*C/Δ 2)*(G+2:W)*(zt 2 q:O)⁻¹:=by ring
lemma me (b a d):bY b a d=∑q∈(ŋ (b< ·) (ù d)),(1:O)/q*∑r∈(ŋ (λ r↦b<r∧r<q∧q<a*r) (ù d)),(1:O)/r:=by
 rw[mf,ð]
 apply Á rfl
 intro q f
 by_cases e:b<q
 ·simp[Õ e]
 ·let c:(ŋ (λ r↦b<r∧r<q∧q<a*r) (ù d))= ∅:=by grind
  rw[c]
  simp[e]
lemma md {c g R Q}(d:2^R≤ c)(e:g≤2^Q):(ŋ (c< ·) (ù g))⊆(Ä R Q).biUnion (Ĥ.Ğ g):=by
 intro q h
 rw[Θ] at h
 let b:R≤ zt 2 q:=by apply Nat.le_log_of_pow_le (by norm_num);exact (ó d (Fd h.2))
 let a:zt 2 q≤ Q:=by calc _≤ zt 2 (2^Q):=l4 ((zJ.1 h.1).1.trans e)
   _=Q:=Nat.log_pow (by norm_num) Q
 rw[zk]
 refine⟨zt 2 q,É.2 ⟨b,a⟩,?_⟩
 rw[Ĥ.Ğ,Θ]
 exact⟨h.1,rfl⟩
lemma mg {C}(i:0<C)(l:∀t:W,2≤ t→(zx t:O)≤ C*t/Δ t){e c medium R G Q:W}(g:1≤ R)(p:2*(G+1)≤ R)(k:2^R≤ e)(o:c≤2^G)(w:medium≤2^Q):bY e c medium≤4*(2*C/Δ 2)^2*(G+2:W)/R:=by
 let A:O:=2*C/Δ 2
 let J:=Ä R Q
 let b:=(ŋ (e< ·) (ù medium))
 let a:=λ q↦∑r∈(ŋ (λ r↦e<r∧r<q∧q<c*r) (ù medium)),(1:O)/r
 let F:=λ q↦(1:O)/q*a q
 let v:=by simpa[b,J] using md k w
 let z:(∑j∈J,(((j:O)^2)⁻¹))≤2/(R:O):=by
  let s:J=Finset.Ioo (R-1) (Q+1):=by grind
  rw[s]
  let d:(((R-1:W):O)+1)=(R:O):=by rw[Ep g];norm_num
  simpa[d] using (ET (α:=O) (R-1) (Q+1))
 rw[me]
 change(∑q∈b,F q)≤_
 calc _≤∑q∈J.biUnion (Ĥ.Ğ medium),F q:=Fn v (by intro q _ _;positivity)
  _=∑ε∈J,∑q∈Ĥ.Ğ medium ε,F q:=by rw[Finset.sum_biUnion (kc medium J)]
  _≤∑ε∈J,2*A^2*(G+2:W)*(((ε:O)^2)⁻¹):=by
   apply Å
   intro ε ζ
   let n:=by dsimp[J] at ζ;exact É.1 ζ
   let x:∀q∈Ĥ.Ğ medium ε,a q≤2*A*(G+2:W)*(ε:O)⁻¹:=by
    intro q η
    let m:=by rw[Ĥ.Ğ,Θ] at η;exact η.2
    let f:R≤ zt 2 q:=by simpa[m] using n.1
    let h:=mb i l (medium:=medium) g p k o f
    dsimp[a]
    rw[m] at h
    simpa[A] using h
   calc
    (∑q∈Ĥ.Ğ medium ε,F q)≤∑q∈Ĥ.Ğ medium ε,(1:O)/q*(2*A*(G+2:W)*(ε:O)⁻¹):=by apply Å;intro q η;dsimp[F];exact Ê (x q η) (by positivity)
    _=(∑q∈Ĥ.Ğ medium ε,(1:O)/q)*(2*A*(G+2:W)*(ε:O)⁻¹):=by rw[ģ]
    _≤(A*(ε:O)⁻¹)*(2*A*(G+2:W)*(ε:O)⁻¹):=by gcongr;simpa[A] using kF i l (g.trans n.1)
    _=2*A^2*(G+2:W)*(((ε:O)^2)⁻¹):=by rw[← inv_pow];ring
  _=(2*A^2*(G+2:W))*(∑ε∈J,(((ε:O)^2)⁻¹)):=by rw[Ë]
  _≤(2*A^2*(G+2:W))*(2/(R:O)):=by gcongr
  _=4*(2*C/Δ 2)^2*(G+2:W)/R:=by ring
end W7
end
end ą
namespace Ĉ
open Finset Real
lemma kH (x Q b k w:W)(E:12≤ k)(C:2*k<w)(F:(1000:O)*k≤ Δ w)(a:ć)(m:a.Pairwise (·> ·))(e:∀p∈a,Ψ p∧w<p∧Ã Q p)(B:0<Q)(z D:O)(l:(w:O)<z)(h:∀p∈a,(p:O)≤ z)(u:1≤ D)(i:z≤ D)(N:400*(k:O)^2+2≤ Δ D/Δ z):let A:=(Â x (2*x)).filter λ n↦n≡b [MOD Q]
 (#(A.filter λ n↦∀p∈a,¬ n % p<k):O)≤((x:O)/Q)*(2*ā k a)+(k:O)^(k^4)*D*D^(1/4:O):=by
 intro A
 let β:O:=400*(k:O)^2
 have bb p (g:p∈a):=(e p g).1
 let j:=dh m
 let c:W→ W→ O:=λ n d↦if∀q∈Ò d,n % q<k then 1 else 0
 let f:=λ d↦∑n∈A,c n d
 let R:=λ d↦f d-((x:O)/Q)*Ę k d
 let o:(#(A.filter λ n↦∀p∈a,¬ n % p<k):O)≤ ab true β D a f:=by
  rw[show ab true β D a f=∑n∈A,ab true β D a (c n) from ks A true β D a c,← Bv]
  apply Å
  intro n _
  calc _=_:=by split_ifs<;>rfl
   _≤_:=((ku β a (λ p↦n % p<k) bb j).1 D)
   _=_:=by grind
 let H:f=λ d↦((x:O)/(Q:O))*Ę k d+R d:=by ext d;ring
 let v:ab true β D a f=((x:O)/(Q:O))*ab true β D a (Ę k)+ab true β D a R:=by rw[H,gB,eN]
 let K:=by
  let s:=gH true β D a R
  rw[dO true β D a _ bb j] at s
  let r:∑d∈Đ true β D a,|R d|≤∑d∈Đ true β D a,(k:O)^#(Ò d):=by
   apply Å
   intro d ε
   let ⟨_,α⟩:=ť true β D a bb d ε
   let y:f d=(#(ŋ (λ n↦n≡b [MOD Q]∧∀p∈Ò d,n % p<k) (Â x (2*x))):O):=by dsimp[f,c,A];rw[Bv,jr]
   dsimp[R]
   rw[y]
   apply gR x Q b k d B (by omega)
   intro p g
   let ⟨Ch,γ,_⟩:=e p (α p g)
   exact⟨Ch,by omega,(e p (α p g)).2.2⟩
  rw[← dO true β D a (λ d↦(k:O)^#(Ò d)) bb j] at r
  exact(ó (s.trans r) (kr true k (by omega) β D (by dsimp[β];positivity) u a bb m (λ p g↦(ó (h p g) i))))
 let M:=(kx k w E C F (Ñ a) a ī m (λ p g↦⟨(e p g).1,(e p g).2.1⟩) z D (by linarith) l h).1 (by linarith)
 let L:=ő k a (λ p g↦by have:=(e p g).2.1;omega)
 let t:Z β (Δ D/Δ z)≤1:=by apply Real.exp_le_one_iff.2;dsimp[β];linarith
 rw[v] at o
 exact (ó o (û (Ê (by nlinarith) (by positivity)) (jw.1 K).2))
end Ĉ
namespace Ď
open Finset OMA.R_Erdos387_erdos_387_R1
lemma vG {B n k L:W}{g u:Ā k}(i:Fin k)(x:2*k≤ n)(q:∀j,B≤ g j)(t:∏j,g j=AU k)(e:∀j:Fin k,g j∣n-j)(f:∀j:Fin k,u j∣(n-j)/g j)(w:n< B*(∏j,u j))(o:(∏j,u j)≤ n)(c:L< u i)(v:Ð (ź n k)):let D:=∏j∈Ź univ i,u j
 ∃m:W,n-i=g i*(u i*m)∧0< m∧m< D∧D≤2*g i*m∧(L+1)*D≤ n∧Ã m D∧m*D∣(ź n k):=by
 intro D;let ⟨m,s⟩:=f i;let l:u i*D=∏j,u j:=AI _ _ (ë i);let a:=s▸(l7 (e i)).symm;let p:=i.isLt;let d:m< D:=by by_contra! h;rw[← l] at w;let H:B*(u i*D)≤ g i*(u i*m):=ö (q i) (ï _ h);omega
 let b:=l.trans_le o;let r:D≤2*g i*m:=by apply iJ _ (show 0< u i by omega);grind
 let H:m*D∣(ź n k):=by rw[cofactorization n k g t e,← AI Ų (λ j:Fin k↦(n-j)/g j) (ë i)];exact FX (s ▸ Ň _ _) (GB _ _ λ j _↦f j)
 exact⟨m,a,by grind,d,r,(ó (ġ D c) b),GC (v.squarefree_of_dvd H),H⟩
end Ď
namespace ą.ĉ
open Finset
def bp {p:W}[Φ p](a0:Γ p):ú (Γ p×Γ p)→ À (Γ p)
 | []=>{a0}
 | t::rest=>((bp a0 rest).image (·-t.1))∪ ((bp a0 rest).image (·-t.2))
lemma mr {p:W}[Φ p](a)(s:ú (Γ p×Γ p)):#(bp a s)≤2^(Ñ s):=by induction s with
 | nil=>simp[bp]
 | cons t s ih=>calc _≤_:=FQ _ _
  _≤_:=û (ó card_image_le ih) (ó card_image_le ih)
  _=_:=by simp[ğ];omega
lemma tU {p:W}[Φ p]{c b:Γ p}(a:c≠0)(s:ú (Γ p×Γ p)):o (Ū (bN c b) s)⊆bp b s:=by induction s with
 | nil=>simp[Ū,gt a,bp]
 | cons t s ih=>apply(ke _ _ _).trans;rw[gu,gu];exact union_subset_union (image_mono _ ih) (image_mono _ ih)
lemma tF {p:W}[Φ p][Í (Ψ p)]{c k:Γ p}(e:c≠0)(s:ú (Γ p×Γ p))(h:∀t∈s,t.1≠t.2)(i:2^(Ñ s)<p):‖∑x:Γ p,if x∈bp k s then 0 else ž (bR (λ y↦c*(y-k)⁻¹) s x)‖≤((2*2^(Ñ s)-1:W):O)*Ó p+(2:O)^(Ñ s):=by
 let a:=Ū (bN c k) s
 let f:=λ x↦ž (Ē a x)
 let P:=o a
 let R:=bp k s
 let g:P⊆R:=tU e s
 let b:Ē (bN c k)=λ y↦c*(y-k)⁻¹:=by funext y;simpa[sub_eq_add_neg,Ea] using vd c (-k) y
 let d (x):Ē a x=bR (λ y↦c*(y-k)⁻¹) s x:=by rw[← b];exact vb _ _ _
 simp_rw[← d]
 change ‖∑x:Γ p,if x∈R then 0 else f x‖≤_
 let j (x:Γ p):(if x∈R then 0 else f x)=(if x∈P then 0 else f x)-(if x∈R \ P then f x else 0):=by grind
 simp_rw[j]
 rw[Bt]
 apply(EC _ _).trans
 apply û (tE e s h i)
 rw[← ð,nX,univ_inter]
 apply(å _ _).trans
 simp[f,ò,ì,Ŗ]
 exact_mod_cast(ó (Þ (sdiff_subset:R \ P⊆R)) (mr k s))
end ą.ĉ
namespace Ď
open Finset Real Ĉ
open ą.W7
lemma lN:∃C:O,0<C∧∀(k:W),3≤ k→∀(N:W),1≤ N→ bY ((2^N)^(300*k^99)) ((2^N)^(600*k^96)) ((2^N)^(202*k^100))≤ C/(k:O)^3:=by
 let ⟨H,j,hπ⟩:=ą.Ĥ.hU
 let A:=4*(2*H/Δ 2)^2
 refine⟨3*A,by dsimp[A];positivity,?_⟩
 intro k i N l
 let J:=N*(300*k^96)
 let e:2≤ J:=by let g:1≤ k^96:=DX (by omega);dsimp[J];nlinarith
 let h:=(ó (by norm_num:8≤3^3) (As i 3))
 let a:N*(300*k^99)=J*k^3:=by dsimp[J];ring
 let b:N*(600*k^96)=2*J:=by ring
 simp[← Ġ]
 refine(mg j hπ (R:=N*(300*k^99)) (G:=N*(600*k^96)) (Q:=N*(202*k^100)) (by rw[a];nlinarith) (by rw[a,b];nlinarith) ī ī ī).trans ?_
 rw[a,b]
 change A*((2*J+2:W):O)/((J*k^3:W):O)≤_
 push_cast
 let d:(2:O)≤ J:=mod_cast e
 let f:0≤ A:=by positivity
 let c:0<(k:O)^3:=by positivity
 apply(DU (jd (by linarith) c) c).2
 linarith[í (í f (sub_nonneg.2 d)) c.le]
def io (x Q b k:W)(a:ć):Ą:=((Â x (2*x)).filter λ n↦n≡b [MOD Q]).filter λ n↦∀p∈a,¬ n % p<k
def dp (S:Ą)(k a V U:W):=S.filter λ n↦∃qr∈dT a V U,∃i j:Fin k,n≡i.1 [MOD qr.1]∧n≡j.1 [MOD qr.2]
lemma lM (x Q b k w d V U:W)(Y:12≤ k)(X:2*k<w)(Z:(1000:O)*k≤ Δ w)(e:ć)(T:e.Pairwise (·> ·))(H:∀p∈e,Ψ p∧w<p∧Ã Q p)(R:0<Q)(g:∀q:W,Ψ q→ d<q→ Ã Q q)(z D:O)(y:(w:O)<z)(l:∀p∈e,(p:O)≤ z)(B:z≤ d)(G:1≤ D)(v:z≤ D)(M:400*(k)^2+2≤ Δ D/Δ z):(#(dp (io x Q b k e) k d V U):O)≤(k:O)^2*(((x:O)/Q)*(2*ā k e)*bY d V U+(U:O)^2*((k:O)^(k^4)*D*D^(1/4:O))):=by
 let P:=dT d V U;let I:À (Fin k×Fin k):=Ų;let S:=io x Q b k e;let C:=λ (α:W×W)(ε:Fin k×Fin k)↦S.filter λ n↦n≡ε.1.1 [MOD α.1]∧n≡ε.2.1 [MOD α.2];let A:=((x:O)/Q)*(2*ā k e);let L:=(k:O)^(k^4)*D*D^(1/4:O);let K (α:W×W)(β:α∈P)(ε:Fin k×Fin k):(#(C α ε):O)≤ A*(1/((α.1*α.2:W):O))+L:=by
  let ⟨υ,ι,δ,_⟩:=Θ.1 β;let ⟨ρ,τ⟩:=Ŕ.1 υ;let o:=(zJ.1 ρ).2;let r:=(zJ.1 τ).2;let h:=(Ap o r).2 δ.ne';let E:=(g _ o (ι.trans δ)).mul_right (g _ r ι);let c:=Û h ε.1.1 ε.2.1;let a:=Û E b c.1;let f:C α ε⊆io x (Q*(α.1*α.2)) a.1 k e:=by intro n ζ;let ⟨ζ,σ,ο⟩:=Θ.1 ζ;let ⟨ζ,γ⟩:=Θ.1 ζ;let ⟨ξ,κ⟩:=Θ.1 ζ;refine Θ.2 ⟨Θ.2 ⟨ξ,(Ag E).1 ⟨κ.trans a.2.1.symm,?_⟩⟩,γ⟩;exact((Ag h).1 ⟨σ.trans c.2.1.symm,ο.trans c.2.2.symm⟩).trans a.2.2.symm
  let J:=(Q*(α.1*α.2));let F (p)(hm:p∈e):Ψ p∧w<p∧Ã J p:=by let ⟨θ,φ,Qp⟩:=H p hm;let η:p≤ d:=mod_cast (l p hm).trans B;exact⟨θ,φ,Qp.mul_left (((Ap o θ).2 (by omega)).mul_left ((Ap r θ).2 (by omega)))⟩
  let u:=kH x J a.1 k w Y X Z e T F (Î R (Î o.pos r.pos)) z D y l G v M
  calc _≤(#(io x J a.1 k e):O):=mod_cast Þ f
   _≤_:=u
   _=_:=by grind
 let f:dp S k d V U⊆P.biUnion (λ α↦I.biUnion (C α)):=by intro n ζ;let ⟨ζ,α,β,i,j,μ,ν⟩:=Θ.1 ζ;exact zk.2 ⟨α,β,zk.2 ⟨(i,j),ë _,Θ.2 ⟨ζ,μ,ν⟩⟩⟩
 let N:#P≤ U^2:=by let u:=Þ (ĭ (s:=(ù U)×ˢ (ù U)) (λ α↦d<α.2∧α.2<α.1∧α.1<V*α.2));rw[card_product,BO] at u;exact (ó u (by simpa[Eh] using ö (ą.Ĥ.gx U) (ą.Ĥ.gx U)))
 calc _≤∑α∈P,∑ε∈I,(#(C α ε):O):=mod_cast (ó (Þ f) (ó card_biUnion_le (Å λ α _↦jt (s:=I) (t:=C α))))
  _≤∑α∈P,∑_ij∈I,(A*(1/((α.1*α.2:W):O))+L):=Å λ α β↦Å λ ε _↦K α β ε
  _=(k:O)^2*(A*bY d V U+#P*L):=by simp only[I,ò,card_univ,Fintype.card_prod,FZ,ì,š,← Ë,ł];simp[bY,P,Eh]
  _≤_:=by change _≤(k:O)^2*(A*_+(U:O)^2*L);gcongr;exact_mod_cast N
lemma az {S}{n k T U V a:W}(p:n∈S)(s:k≤ n)(x:1≤ a){g u f q:Ā k}(w:∀l:Fin k,u l∣(n-l)/g l)(r:∀l:Fin k,g l∣n-l)(o:∀l,u l=f l*q l∧f l≤ T^3∧(q l=1∨Ψ (q l)∧T<q l))(i j:Fin k)(v:a<q j)(m:q j<q i)(c:q i≤ U)(b:q i<V*q j):n∈dp S k a V U:=by
 let e (l:Fin k)(h:1<q l):Ψ (q l):=((o l).2.2.resolve_left h.ne').1
 let d (l:Fin k):n≡l.1 [MOD q l]:=by exact((AP (l.isLt.le.trans s)).2 (((o l).1▸FY _ _).trans ((w l).trans (BP (r l))))).symm
 refine Θ.2 ⟨p,(q i,q j),Θ.2 ⟨Ŕ.2 ⟨?_,?_⟩,v,m,b⟩,i,j,d i,d j⟩
 ·exact zJ.2 ⟨c,e i (by omega)⟩
 ·exact zJ.2 ⟨m.le.trans c,e j (by omega)⟩
end Ď
namespace ą
section
open Finset
def bv (n z:W):Ξ:=if ă z n then 1 else 0
lemma uV {n p}(j:0<n)(b:Ψ p)(d:p∣n):ă p (n/p)↔p=ń n:=by
 let f:n≠1:=by rintro rfl;exact b.not_dvd_one d
 let e:=BQ f
 let g:=AD n
 let i:=l2 b.two_le d
 constructor
 ·intro h
  by_contra ne
  let a:ń n<p:=by omega
  let c:ń n∣n/p*p:=by rwa [AL d]
  rcases e.dvd_mul.1 c with l|l
  ·exact h _ e a l
  ·exact ne ((AX e b).1 l).symm
 ·rintro rfl q l a k
  have:=l2 l.two_le (k.trans (BP g))
  omega
lemma yN (n w z)(d:0<n)(g:w≤ z):bv n z=bv n w -∑p∈(ŋ (λ p↦Ψ p∧p∣n) (Ø w z)),bv (n/p) p:=by
 let P:=(ŋ (λ p↦Ψ p∧p∣n) (Ø w z));let b:(∑p∈P,bv (n/p) p)=if (ń n)∈P then (1:Ξ) else 0:=by calc
   _=∑p∈P,if p=ń n then (1:Ξ) else 0:=by apply Á rfl;intro p i;let ⟨_,i,j⟩:=Θ.1 i;simp[bv,uV d i j]
   _=_:=by simp
 change _=_-∑p∈P,_;rw[b];by_cases k:n=1
 ·subst n;let e:1∉P:=λ h↦Nat.not_prime_one (Θ.1 h).2.1;let f (v:W):ă v 1:=λ _ i _↦i.not_dvd_one;simp[bv,f,Nat.minFac_one,Ý e,DV]
 ·let c:=BQ k;let a (v:W):ă v n↔v≤ ń n:=by
   constructor
   ·intro h;by_contra! lt;exact h _ c lt (AD n)
   ·intro le p i lt j;have:=l2 i.two_le j;omega
  simp[P,Θ,Aw,c,AD,and_true,bv,a];split_ifs<;>omega
def dQ (R r n z:W):Ξ×Ξ:=(1,0)-∑p∈(ŋ (λ p↦Ψ p∧p∣n) (Æ z)),if p<z∧r*p≤ R then dQ R (r*p) (n/p) p else (0,bv (n/p) p)
termination_by z
decreasing_by omega
lemma aL (R r n z)(a:0<n):(dQ R r n z).1+(dQ R r n z).2=bv n z:=by
 induction z using l3 generalizing r n with
 | h z ih=>
  rw[dQ,yN n 0 z a (yP _)]
  simp only[Nat.Ico_zero_eq_range]
  let P:=(ŋ (λ p↦Ψ p∧p∣n) (Æ z))
  let F:=λ p↦if p<z∧r*p≤ R then dQ R (r*p) (n/p) p else (0,bv (n/p) p)
  let c:bv n 0=1:=by simp[bv,ă]
  change((1,0)-∑p∈P,F p).1+((1,0)-∑p∈P,F p).2=_-_
  rw[c]
  simp only[Prod.fst_sub,Prod.snd_sub,Prod.fst_sum,Prod.snd_sum,zero_sub]
  let b:(∑p∈P,(F p).1)+(∑p∈P,(F p).2)=∑p∈P,bv (n/p) p:=by
   rw[← ł]
   apply Á rfl
   intro p d
   let ⟨h,e,f⟩:=Θ.1 d
   dsimp[F]
   split_ifs
   ·exact ih p (è.1 h) (r*p) (n/p) (Nat.div_pos (Az a f) e.pos)
   ·simp
  linarith
def ck (z T:W):Ą:=by exact(ŋ (ă z) (Ä 1 T))
lemma ę {z T m:W}:m∈ck z T↔0< m∧m≤ T∧ă z m:=by rw[ck,Θ,É];grind
def Ť (z T:W):O:=∑m∈ck z T,(1:O)/m
open Real
namespace A3
def dx (z A U:W):Ą:=by exact(ŋ (ă z) (Â A U))
lemma dJ {z A U m}:m∈dx z A U↔A< m∧m≤ U∧ă z m:=by simp[dx,ny]
def dN (z U:W):À (W×W):=by exact(ck z (U/z)).biUnion λ a↦((ù (U/a)).filter λ p↦z≤ p).image λ p↦(a,p)
lemma sS {z A U m:W}(l:0< z)(o:1≤ A)(h:m∈dx z A U):(m/ń m,ń m)∈dN z U:=by
 rw[dJ] at h
 let ⟨w,u,v⟩:=h
 let n:m≠1:=by omega
 let k:0< m:=by omega
 let p:=ń m
 let a:=m/p
 let g:=BQ n
 let b:=AD m
 let f:=AL b
 let e:z≤ p:=by by_contra hnot;exact v p g (Nat.lt_of_not_ge hnot) b
 let i:=Nat.div_pos (Az k b) g.pos
 let d:a≤ U/z:=by
  apply(Ĭ l).2
  calc a*z≤ a*p:=ï a e
   _=m:=f
   _≤ U:=u
 let j:ă z a:=by intro q t r s;exact v q t r (s.trans (BP b))
 let c:p≤ U/a:=by apply(Ĭ i).2;grind
 change(a,p)∈dN z U
 rw[dN,zk]
 refine⟨a,?_,?_⟩
 ·rw[ę]
  exact⟨i,d,j⟩
 ·rw[ý]
  refine⟨p,?_,rfl⟩
  rw[Θ,zJ]
  exact⟨⟨c,g⟩,e⟩
lemma sT {z A U}(_e:1≤ A):Ef (λ m:W↦(m/ń m,ń m)) (dx z A U:Set W):=by
 intro m h n a b
 calc m=(m/ń m)*ń m:=(AL (AD m)).symm
  _=(n/ń n)*ń n:=by grind
  _=n:=AL (AD n)
lemma lH {z A U}(e:0<z)(b:1≤ A):#(dx z A U)≤∑a∈ck z (U/z),#((ù (U/a)).filter λ p↦z≤ p):=by
 let f:W→ W×W:=λ m↦(m/ń m,ń m);have d:#((dx z A U).image f)=#(dx z A U):=Finset.card_image_of_injOn (sT b);have c:(dx z A U).image f⊆dN z U:=by intro i g;rw[ý] at g;obtain⟨m,k,rfl⟩:=g;exact sS e b k
 calc #(dx z A U)=#((dx z A U).image f):=d.symm
  _≤#(dN z U):=Þ c
  _≤∑a∈ck z (U/z),#(((ù (U/a)).filter λ p↦z≤ p).image λ p↦(a,p)):=(jt)
  _=∑a∈ck z (U/z),#((ù (U/a)).filter λ p↦z≤ p):=by apply Á rfl;intro a j;rw[kI];intro p q h;exact Ö Prod.snd h
lemma lE {C}{N z U a:W}(c:0<C)(m:∀t:W,N≤ t→(zx t:O)≤ C*t/Δ t)(b:N≤ z)(n:2≤ z)(o:0<a):((#((ù (U/a)).filter λ p↦z≤ p):W):O)≤ C*((U:O)/a)/Δ z:=by
 by_cases r:z≤ U/a
 ·let l:#((ù (U/a)).filter λ p↦z≤ p)≤ zx (U/a):=by calc #((ù (U/a)).filter λ p↦z≤ p)≤#(ù (U/a)):=Finset.card_filter_le _ _
    _=zx (U/a):=BO _
  let f:((#((ù (U/a)).filter λ p↦z≤ p):W):O)≤(zx (U/a):O):=mod_cast l
  let d:0<Δ (z:O):=by apply zy;exact_mod_cast(show 1<z by omega)
  let i:Δ (z:O)≤ Δ (U/a:W):=by gcongr
  let h:((U/a:W):O)≤(U:O)/a:=Nat.cast_div_le
  let j:C*(U/a:W)/Δ (U/a:W)≤ C*(U/a:W)/Δ z:=(DM (í c.le (by positivity)) d i)
  let k:C*(U/a:W)/Δ z≤ C*((U:O)/a)/Δ z:=by apply(EM d).2;exact Ê h c.le
  exact f.trans ((m (U/a) (ó b r)).trans (j.trans k))
 ·let e:(ŋ (λ p↦z≤ p) (ù (U/a)))= ∅:=by ext p;simp only[Θ,Bl,iff_false];rintro⟨hp,hzp⟩;exact r (hzp.trans (zJ.1 hp).1)
  rw[e]
  simp only[Finset.card_empty,BB]
  positivity
lemma lI {C}{N z A U:W}(e:0<C)(i:∀t:W,N≤ t→(zx t:O)≤ C*t/Δ t)(b:N≤ z)(f:2≤ z)(d:1≤ A):(#(dx z A U):O)≤(C*(U:O)/Δ z)*Ť z (U/z):=by
 let R:=ck z (U/z)
 let h:=lH (z:=z) (A:=A) (U:=U) (by omega) d
 calc _≤∑a∈R,((#((ù (U/a)).filter λ p↦z≤ p):W):O):=mod_cast h
  _≤∑a∈R,C*((U:O)/a)/Δ z:=by apply Å;intro a c;exact lE e i b f ((ę.1 c).1)
  _=(C*(U:O)/Δ z)*Ť z (U/z):=by unfold Ť;change(∑a∈R,C*((U:O)/a)/Δ z)=(C*(U:O)/Δ z)*∑a∈R,(1:O)/a;rw[Ë];apply Á rfl;intro a g;ring
def eM (z A U:W):O:=∑m∈dx z A U,(1:O)/m
lemma uR {z A U}(b:1≤ A):eM z A U≤(#(dx z A U):O)/A:=by unfold eM;calc _≤∑_m∈dx z A U,(1:O)/A:=by apply Å;intro m c;let a:=(dJ.1 c).1.le;gcongr
 _=(#(dx z A U):O)/A:=by simp_all;grind
lemma uS {C}{N z A U:W}(e:0<C)(h:∀t:W,N≤ t→(zx t:O)≤ C*t/Δ t)(a:N≤ z)(f:2≤ z)(b:1≤ A):eM z A U≤(C*((U:O)/A)/Δ z)*Ť z (U/z):=by
 let g:=uR (z:=z) (U:=U) b
 let i:0<(A:O):=mod_cast (show 0<A by omega)
 let d:=(EM i).2 (lI (U:=U) e h a f b)
 grind
end A3
lemma kA {a b z:W}(e:0<a)(c:a<z)(d:ă z b):Ã a b:=a3 λ p h f g↦d p h ((Az e f).trans_lt c) g
lemma uO (z T):(ik (z-1):O)*Ť z T≤(ik ((z-1)*T):O):=by
 let A:=Ä 1 (z-1);let B:=ck z T;let P:=A×ˢ B;let f:=λ v:W×W↦v.1*v.2;have j:Ef f (P:Set (W×W)):=by rintro⟨a,b⟩ hab ⟨c,d⟩ hcd eqn;obtain⟨g,k⟩:=Ŕ.1 hab;obtain⟨m,u⟩:=Ŕ.1 hcd;obtain⟨g,l⟩:=É.1 g;obtain⟨m,t⟩:=É.1 m;obtain⟨_,_,p⟩:=ę.1 k;obtain⟨_,_,s⟩:=ę.1 u;change a*b=c*d at eqn;obtain rfl:=Nat.dvd_antisymm ((kA g (by omega) s).dvd_of_dvd_mul_right (eqn▸BL a b)) ((kA m (by omega) p).dvd_of_dvd_mul_right (eqn.symm▸BL c d));exact Ee rfl (j8 g eqn)
 have i:P.image f⊆Ä 1 ((z-1)*T):=by intro n e;obtain⟨⟨a,b⟩,h,rfl⟩:=ý.1 e;obtain⟨g,k⟩:=Ŕ.1 h;obtain⟨g,l⟩:=É.1 g;obtain⟨k,r,_⟩:=ę.1 k;exact É.2 ⟨Î g k,ö l r⟩
 simp[FT,Rat.cast_sum,fz,ex,Ť,DZ]
 change(∑a∈A,(a:O)⁻¹)*(∑b∈B,(b:O)⁻¹)≤_
 calc
  _=∑v∈P,((f v:W):O)⁻¹:=by rw[ģ];simp[P,f,sum_product,Ë,ê]
  _=∑n∈P.image f,(n:O)⁻¹:=(jv (f:=λ n:W↦(n:O)⁻¹) j).symm
  _≤_:=Fn i (by intros;positivity)
lemma uQ (z T)(b:2≤ z):Ť z T≤(1+Δ ((z-1)*T:W))/Δ z:=by apply(ÿ (zy (mod_cast b.trans_lt' (by decide:1<2)))).2;let h:=log_add_one_le_harmonic (z-1);rw[show z-1+1=z by omega] at h;rw[ê];exact(ó (Ï h (sum_nonneg (λ _ _↦by positivity))) (ó (uO z T) (harmonic_le_one_add_log _)))
end
namespace ċ
lemma xQ (M q h:W)[Φ M][Φ q](c:Ã M q)(f:Ð q)(d:∀r∈Ò q,2<r)(b:Γ (M*q))(u:Γ q)(g:é u)(e:(õ c b).2=(h:Γ q)*u)(L)(m):‖ŗ (M*q) b L m‖≤(Δ (M*q:W)+(m:O)/(M*q:W))*((4:O)^(Ò q).card*Ó q*Ó (h.gcd q)*M):=by apply tz _ _ _ _ _ (by positivity);intro a;rw[sum_product M q c,æ,e,ô];exact Dn (tO q h f d _ _ (g.mul (jM M q c))) (gp M _ _) (ã _) (by positivity)
lemma yM (M d:W)[Φ M][Φ d](b:Ã M d)(a c i:W)(j:a≡c [MOD M])(f:a≡i [MOD d])(h:Ξ):ž ((h*a:Ξ):Γ (M*d))=ž ((h:Γ M)*((c:Γ M)-(i:Γ M))*(d:Γ M)⁻¹)*ž ((h*i:Ξ):Γ (M*d)):=by
 let g:(d:Γ M)⁻¹=(Ŧ M d:Γ M):=by apply FV;let H:=BI M d;rw[b.gcd_eq_one] at H;let e:=Ö (λ x:Ξ↦(x:Γ M)) H;push_cast at e;simpa using e.symm
 rw[show h*(a:Ξ)=h*(a-i)+h*i by ring,Int.cast_add,Di];congr 1;rw[Q5.kB M d b];push_cast;rw[(Bk a i d).2 f,(Bk a c M).2 j,g];simp
lemma aM {k:W}{u:Ā k}{b:W}(i:Fin k)(f:∀j,b≡j.1 [MOD u j])(e:∀j,∀p:W,Ψ p→ p∣u j→ k≤ p):Ã (b.dist i.1) (∏j∈Ź Ų i,u j):=by
 apply Ã.prod_right
 intro j m
 apply a3
 intro p l h g
 let c:=e j p l g
 let d:b≡i.1 [MOD p]:=by
  rcases jD b i.1 with a|a
  ·rw[Fe a] at h
   exact(AP a).2 h
  ·rw[Ff a] at h
   exact((AP a).2 h).symm
 let H:=((f j).of_dvd g).symm.trans d
 change j.1 % p=i.1 % p at H
 rw[ĳ (j.isLt.trans_le c),ĳ (i.isLt.trans_le c)] at H
 exact Bw m (Fin.ext H)
end ċ
end ą
namespace Ď
open Filter Real Finset Ĉ
lemma mG (k Z)(t:12≤ k)(c)(u:0<c):∀ᶠ x:W in bg,(#((xs k Z x).filter λ n↦¬Ð (ź n k)):O)≤ c*x/(Δ x)^k:=by
 let r:=((3:O)^k)⁻¹;let i:0<r:=by positivity
 let e:=((Gc (k:O) i).tendsto_div_nhds_zero).comp EG;let l:=e.eventually_lt_const (show 0<c/(4*k) by positivity);let q:=((Gd i).comp EG).eventually_ge_atTop (k:O);filter_upwards [l,q,ĝ (max 2 k)] with x w v y;change(Δ (x:O))^(k:O)/(x:O)^r<c/(4*k) at w;rw[Ay] at w;change(k:O)≤(x:O)^r at v;let o:=(Dp ..).trans y;let j:=(Do ..).trans y;let g:(1:O)<x:=mod_cast (by omega:1<x)
 let s:=ħ (zy g) k;let b:=d2 (show (0:O)<x by linarith) r;let z:=⌈(x:O)^r⌉₊;let f:k≤ z:=mod_cast v.trans (Ŏ _)
 let a:=tv (S:=xs k Z x) (N:=2*x) (z:=z) (by omega) f (by intro n ε;let ⟨α,_,β⟩:=Θ.1 ε;let ⟨δ,γ⟩:=à.1 α;exact⟨by omega,γ,λ p η ζ↦Nat.ceil_le.2 (β p η ζ)⟩);let d:2*(k:O)*(2*x)/z≤ c*x/(Δ x)^k:=by apply(DM (by positivity) b (Ŏ _)).trans;rw[DU b s];let h:=(En b (show (0:O)<4*k by positivity)).1 w;linarith[Ï h.le (show (0:O)≤ x by positivity)]
 grind
lemma xI (k Z)(d:12≤ k)(g:∀n>k,n≡Z [MOD xz k]→∀p:W,Ψ p→ p≤ k→¬p∣(ź n k)):∃Q w b:W,0<Q∧2*k<w∧xz k∣Q∧b≡Z [MOD xz k]∧(1000:O)*k≤ Δ w∧(∀p:W,Ψ p→ w<p→ Ã Q p)∧∀ᶠ x:W in bg,let P:=(ŋ Ψ (Ø (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊));let S:=(ŋ (λ n↦Ð (ź n k)) (io x Q b k (P.sort (·≥·))));let v:=∏p∈P,(1-(k:O)/p)
 S⊆xs k Z x∧Ī k/(Δ x)^k≤ v∧((x:O)/Q)*(v/8)<(#S:O):=by
 let ⟨Q,w,b,α,t,u,s,z,l,y⟩:=uI k Z d g
 refine⟨Q,w,b,α,t,u,s,z,l,?_⟩
 let c:=Ī k/(8*Q)
 filter_upwards [y,mG k Z d c (Ŋ (i3 _) (by positivity))] with x h r
 intro P S v
 let ⟨e,i,j,_⟩:=h
 let R:=io x Q b k (P.sort (·≥·))
 let a:R=(ŋ (λ n↦∀p∈P,¬n % p<k) ((Â x (2*x)).filter (λ n↦n≡b [MOD Q]))):=by simp[R,io]
 rw[← a] at e j
 refine⟨(ó (ĭ _ _) e),i,?_⟩
 let f:=(ó (show ((#(ŋ (λ n↦¬Ð (ź n k)) R):W):O)≤_ by exact_mod_cast Þ (nY _ e)) r)
 let o:c*x/(Δ x)^k≤((x:O)/Q)*(v/8):=by calc _=((x:O)/Q)/8*(Ī k/(Δ x)^k):=by ring
  _≤((x:O)/Q)/8*v:=(Ê i (show 0≤((x:O)/Q)/8 by positivity))
  _=_:=by ring
 let m:(#S:O)+(#(ŋ (λ n↦¬Ð (ź n k)) R):O)=#R:=mod_cast (card_filter_add_card_filter_not _)
 change((x:O)/Q)*((1/4:O)*v)<_ at j
 linarith
end Ď
namespace ą.ĉ
open Finset
def dk {p:W}(f:Γ p→ Λ):ú (Γ p×Γ p)→ Γ p→ Λ
 | [],x=>f x
 | t::s,x=>dk f s (x+t.1)*conj (dk f s (x+t.2))
lemma uX {p:W}[Φ p](c d)(s:ú (Γ p×Γ p))(x):dk (λ y↦if y=d then 0 else ž (c*(y-d)⁻¹)) s x=if x∈bp d s then 0 else ž (bR (λ y↦c*(y-d)⁻¹) s x):=by induction s generalizing x with
 | nil=>simp[dk,bp,bR]
 | cons t s ih=>
  let b (a:Γ p):x∈(bp d s).image (·-a)↔x+a∈bp d s:=by grind
  simp[dk,ih,bp,zS,b,bR];split_ifs<;>simp_all[sub_eq_add_neg,Di,EH]
lemma yb {p}[Φ p][Í (Ψ p)]{c e}(b:c≠0)(s:ú (Γ p×Γ p))(d:∀t∈s,t.1≠t.2)(a:2^(Ñ s)<p):‖∑x:Γ p,dk (λ y↦if y=e then 0 else ž (c*(y-e)⁻¹)) s x‖≤((2*2^(Ñ s)-1:W):O)*Ó p+(2:O)^(Ñ s):=by simp_rw[uX];exact tF b s d a
end ą.ĉ
namespace Ď
open Finset Real Ĉ
lemma yu (x k w:W)(C:12≤ k)(B:2*k<w)(E:(1000:O)*k≤ Δ w)(c:ć)(A:c.Pairwise (·> ·))(i:∀p∈c,Ψ p∧w<p)(z D:O)(h:(w:O)<z)(j:∀p∈c,(p:O)<z)(s:1≤ D)(g:z≤ D)(u:400*(k)^2+2≤ Δ D/Δ z)(a:ć)(f:a.Nodup)(Q b)(o:0<Q)(d:∀p∈c,Ã Q p)(m:∀q∈a,Ψ q∧z≤ q∧Ã Q q):(#(ŋ (λ n↦∀q∈a,n % q<k) (io x Q b k c)):O)≤(k:O)^(Ñ a)*(((x:O)/(Q*a.prod:W))*(2*ā k c)+(k:O)^(k^4)*D*D^(1/4:O)):=by
 induction a generalizing Q b with
 | nil=>simpa[io] using kH x Q b k w C B E c A (λ p ε=>⟨(i _ ε).1,(i _ ε).2,d p ε⟩) o z D h (λ p ε=>(j p ε).le) s g u
 | cons q a ih=>
  let ⟨δ,κ,β⟩:=m q (zr ..);let F:=λ r↦(ŋ (λ n↦∀v∈a,n % v<k) (io x (Q*q) (Û β b r).1 k c));let l:(ŋ (λ n↦∀p∈q::a,n % p<k) (io x Q b k c))⊆(Æ k).biUnion F:=by intro n ζ;let ⟨ζ,α⟩:=Θ.1 ζ;let ⟨ζ,γ⟩:=Θ.1 ζ;let ⟨ι,θ⟩:=Θ.1 ζ;let r:=n%q;let e:=(Û β b r).2;refine zk.2 ⟨r,è.2 (α _ (zr ..)),Θ.2 ⟨Θ.2 ⟨Θ.2 ⟨ι,?_⟩,γ⟩,λ p ε↦α _ (Ĝ _ ε)⟩⟩;exact(Ag β).1 ⟨θ.trans e.1.symm,(Nat.mod_modEq n q).symm.trans e.2.symm⟩
  let y (r:W):=ih (Ad.1 f).2 (Q*q) (Û β b r).1 (Î o δ.pos) (λ p ε↦(d p ε).mul_left ((Ap δ (i p ε).1).2 (by grind))) (λ p ε↦by let ⟨η,μ,Qp⟩:=m p (Ĝ _ ε);exact⟨η,μ,Qp.mul_left ((Ap δ η).2 (λ eq↦(Ad.1 f).1 (eq▸ε)))⟩);let t:(#(ŋ (λ n↦∀q'∈q::a,n % q'<k) (io x Q b k c)):O) ≤∑r∈Æ k,(#(F r):O):=mod_cast (Þ l).trans jt
  apply t.trans
  apply(Å (λ r (_:r∈Æ k)↦y r)).trans_eq
  simp[DY,ô]
end Ď
namespace ą.A3
open Finset Real
lemma ys:∃C:O,0<C∧∀(z D g a:W),3≤ z→0<g→8*g≤ D→ D≤ z^a→(∑m∈(ŋ (λ m↦ă z m∧D≤2*g*m) (Ä 1 D)),(1:O)/m)≤ C*g*(2+(a:O))/Δ z:=by
 let ⟨H,t,w⟩:=Ĥ.hU;refine⟨8*H,by positivity,?_⟩;intro z D g a v x n s;let A:=D/(4*g);let j:0<4*g:=by omega
 let i:1≤ A:=(Ĭ j).2 (by omega);let c:(ŋ (λ m↦ă z m∧D≤2*g*m) (Ä 1 D))⊆dx z A D:=by intro m l;let ⟨h,u,y⟩:=Θ.1 l;refine dJ.2 ⟨(Ge j).2 ?_,(É.1 h).2,u⟩;linarith[Î x ((É.1 h).1)]
 let r:(D:O)/A≤8*g:=by apply(Į (mod_cast i:(0:O)<A)).2;let k:=AH D j;let e:=Gf D (4*g);change D % (4*g)+4*g*A=D at e;exact_mod_cast(by linarith[ï (4*g) i]:D≤8*g*A)
 let p:1≤ Δ (z:O):=by
  apply Real.le_log_iff_exp_le (by positivity) |>.2;let o:(3:O)≤ z:=mod_cast v
  exact Real.exp_one_lt_d9.le.trans (by linarith)
 let q:Ť z (D/z)≤2+(a:O):=by
  apply(uQ _ _ (by omega)).trans;apply(Į (by linarith:0<Δ (z:O))).2
  by_cases d:(z-1)*(D/z)=0
  ·rw[d];simp;linarith[í (Ü (α:=O) a) (by linarith:0≤ Δ (z:O))]
  ·let b:=Ú (show (0:O)<((z-1)*(D/z):W) by exact_mod_cast AC d) (show (((z-1)*(D/z):W):O)≤(z:O)^(a+1) by exact_mod_cast(by rw[ğ,ê (z^a) z];exact ö (by omega) (ó (j6 _ _) s)));rw[zT] at b;push_cast at b ⊢;linarith
 apply(Fn (f:=λ m:W↦(1:O)/m) c (by intros;positivity)).trans;apply(uS (N:=2) (U:=D) (A:=A) t w (by omega:2≤ z) (by omega) i).trans;calc
  _≤(H*(8*g)/Δ z)*(2+(a:O)):=by gcongr;exact sum_nonneg (λ _ _↦by positivity)
  _=_:=by ring
end ą.A3
namespace Ď
open Finset ą Ĉ
lemma yz {B n k L z:W}{g u:Ā k}(i:Fin k)(e:2*k≤ n)(f:∀j,B≤ g j)(r:∏j,g j=AU k)(o:∀j:Fin k,g j∣n-j)(t:∀j:Fin k,u j∣(n-j)/g j)(s:n< B*(∏j,u j))(l:(∏j,u j)≤ n)(b:L< u i)(d:Ð (ź n k))(a:ă z (ź n k))(q:k< z):∃m D:W,0< m∧m< D∧D≤2*g i*m∧(L+1)*D≤ n∧Ã m D∧Ð D∧ă z m∧ă z D∧n≡i.1 [MOD m]∧∀p∈Ò D,n % p< k:=by
 let ⟨m,β,ζ,γ,θ,η,α,y⟩:=vG i e f r o t s l b d
 let D:=∏j∈Ź univ i,u j
 change m*D∣(ź n k) at y
 let c:=(FY D m).trans y
 let H:ă z D:=λ p w v y↦a p w v (y.trans c)
 refine⟨m,D,ζ,γ,θ,η,α,d.squarefree_of_dvd c,λ p w v x↦a p w v ((x.trans (BL m D)).trans y),H,?_,?_⟩
 ·apply((AP (by have:=i.isLt;omega:i.1≤ n)).2 ?_).symm
  rw[β]
  exact EQ (Ň _ _) _
 ·intro p w
  let ⟨ε,δ,_⟩:=þ.1 w
  apply kh (by have:=i.isLt;omega) ε _ (δ.trans c)
  exact q.trans_le (DS (λ h↦H _ ε h δ))
end Ď
namespace ą
namespace ċ
open Finset Real
lemma yL (h Y:W)(g:h≠0):(∑d∈Ä 1 Y,sqrt (h.gcd d))≤(Y:O)*∑r∈Ł h,1/sqrt r:=by
 let w:=λ (d r:W)↦if r∣d then sqrt (r:O) else 0
 let c (d):sqrt (h.gcd d)≤∑r∈Ł h,w d r:=by exact(show sqrt (h.gcd d)=w d (h.gcd d) by simp[w,Fb]).trans_le (single_le_sum (f:=w d) (by intro _ _;dsimp[w];split<;>positivity) (BM.2 ⟨BJ h d,g⟩))
 calc _≤_:=Å (λ d (_:d∈Ä 1 Y)↦c d)
  _=∑r∈Ł h,∑d∈Ä 1 Y,w d r:=ç
  _≤_:=by rw[Ë];apply Å;intro r a;let b:0<sqrt (r:O):=sqrt_pos_of_pos (mod_cast (eY (bf a) (AC g)));simp only[w,← ð,ò,ì];rw[show Ä 1 Y=Â 0 Y by ext d;simp;omega,Nat.Ioc_filter_dvd_card_eq_div];rw[mul_one_div,ÿ b,ô,Real.mul_self_sqrt (by positivity)];exact mod_cast j7 Y r
end ċ
section
variable {q:W}
variable {ι:Type*} [ä ι] [Dc ι]
def Ř (q:W)(A:À ι)(s:ι→ W):Γ q:=∑i∈A,(s i:Γ q)⁻¹
lemma xP (s:ι→ W){i}(a:Ã (s i) q):((∏j:ι,s j:W):Γ q)*(s i:Γ q)⁻¹=((∏j∈(Ź (Ų:À ι) i),s j:W):Γ q):=by
 rw[((AI (Ų:À ι) s (ë i)).symm)]
 push_cast
 calc _=((s i:Γ q)*(s i:Γ q)⁻¹)*∏j∈(Ź (Ų:À ι) i),(s j:Γ q):=by ring
  _=∏j∈(Ź (Ų:À ι) i),(s j:Γ q):=by rw[Gg _ a,Ĩ]
lemma xm (A)(s:ι→ W)(a:∀i,Ã (s i) q):((∏j:ι,s j:W):Γ q)*Ř q A s=(aY A s:Γ q):=by simp_rw[Ř,Ë];unfold aY;push_cast;apply Á rfl;intro i b;simpa using xP s (a i)
omit [Dc ι] in theorem yB (s:ι→ W)(a:∀i,Ã (s i) q):é ((∏i:ι,s i:W):Γ q):=by apply(Fg _ _).2;exact Nat.coprime_fintype_prod_left_iff.2 a
lemma xE (A B)(s:ι→ W)(a:∀i,Ã (s i) q):Ř q A s=Ř q B s↔(aY A s:Γ q)=(aY B s:Γ q):=by
 constructor
 ·intro c
  calc _=((∏i:ι,s i:W):Γ q)*Ř q A s:=(xm A s a).symm
  _=((∏i:ι,s i:W):Γ q)*Ř q B s:=by rw[c]
  _=(aY B s:Γ q):=xm B s a
 ·intro b
  apply(yB s a).mul_left_cancel
  rw[xm A s a,xm B s a,b]
lemma xJ (A B)(s:ι→ W)(a:∀i,Ã (s i) q):Ř q A s=Ř q B s↔Bd q (aY A s) (aY B s):=by rw[xE A B s a,Bk]
section
def ū (q:W)(A:À ι)(U:Ą):À (ι→ W):=by exact(AO λ _:ι↦U).filter λ s↦Ř q A s=Ř q ((Ų:À ι) \ A) s
def uZ (q:W)(A:À ι)(U:Ą):À (ι→ W):=by exact(ū q A U).filter λ s↦aY A s≠aY ((Ų:À ι) \ A) s
lemma xq {A:À ι}{U}{s:ι→ W}(a:s∈ū q A U)(i):s i∈U:=by rw[ū,Θ] at a;exact Ĳ.1 a.1 i
lemma ya {A}{U:Ą}{s:ι→ W}(a:s∈ū q A U):Ř q A s=Ř q ((Ų:À ι) \ A) s:=by rw[ū,Θ] at a;exact a.2
lemma yd (A B:À ι)(s:ι→ W)(a:∀i,0<s i):bX A s=bX B s↔aY A s=aY B s:=by
 constructor
 ·intro d
  let b:=Ö (λ x:ℚ↦((∏i:ι,s i:W):ℚ)*x) d
  rw[kk A s a,kk B s a] at b
  exact_mod_cast b
 ·intro e
  let c:((∏i:ι,s i:W):ℚ)≠0:=mod_cast (AA λ i _hi↦a i).ne'
  apply mul_left_cancel₀ c
  rw[kk A s a,kk B s a,e]
lemma xt (q:W)(A:À ι)(U:Ą)(c:∀u∈U,0<u):ū q A U⊆ļ A U∪ uZ q A U:=by
 intro s d
 let b:=λ i↦xq d i
 by_cases a:aY A s=aY ((Ų:À ι) \ A) s
 ·apply jl
  rw[ļ,Θ]
  exact⟨Ĳ.2 b,(yd A ((Ų:À ι) \ A) s (λ i↦c (s i) (b i))).2 a⟩
 ·apply ic
  rw[uZ,Θ]
  exact⟨d,a⟩
lemma xu (q:W)(A:À ι)(U:Ą)(a:∀u∈U,0<u):(ū q A U).card≤(ļ A U).card+(uZ q A U).card:=by calc _≤(ļ A U∪ uZ q A U).card:=Þ (xt q A U a)
 _≤(ļ A U).card+(uZ q A U).card:=FQ _ _
end
end
namespace Ĕ
section
variable {q:W}
variable {A:Type*}
def xr (s:À A)(phase:A→ Γ q)(u:Γ q):À A:=s.filter λ a↦phase a=u
def el (s:À A)(phase:A→ Γ q):À (A×A):=by exact(s×ˢ s).filter λ ab↦phase ab.1=phase ab.2
lemma yr [Φ q](s)(phase:A→ Γ q):(∑u:Γ q,(xr s phase u).card^2)=(el s phase).card:=by
 let a:A×A→ Γ q:=λ ab↦phase ab.1
 let c:((el s phase:À (A×A)):Set (A×A)).MapsTo a ((Ų:À (Γ q)):Set (Γ q)):=by intro ab d;exact ë _
 rw[FO c]
 apply Á rfl
 intro u _hu
 let b:(ŋ (λ ab↦a ab=u) (el s phase))=xr s phase u×ˢ xr s phase u:=by ext ab;simp[el,xr,a,Θ,Ŕ];aesop
 simp_all
 grind
def ţ (s:À A)(phase:A→ Γ q)(b:A→ Λ)(u:Γ q):Λ:=∑a∈xr s phase u,b a
lemma xF [Φ q](s)(phase:A→ Γ q)(b:A→ Λ)(c:∀a∈s,‖b a‖≤1):(∑u:Γ q,‖ţ s phase b u‖^2)≤((el s phase).card:O):=by calc (∑u:Γ q,‖ţ s phase b u‖^2)≤∑u:Γ q,((xr s phase u).card:O)^2:=by apply Å;intro u _hu;apply Ħ (ã _) _ 2;calc ‖ţ s phase b u‖≤∑a∈xr s phase u,‖b a‖:=å _ _
  _≤∑_a∈xr s phase u,(1:O):=by apply Å;intro a d;apply c a;exact(Θ.1 d).1
  _=((xr s phase u).card:O):=by simp
 _=((∑u:Γ q,(xr s phase u).card^2:W):O):=by push_cast;rfl
 _=((el s phase).card:O):=by rw[yr]
end
end Ĕ
namespace ĺ
def ŏ (a:W)(U:Ą):À (Ā a):=AO λ _:Fin a↦U
def Ń (q:W){a:W}(s:Ā a):Γ q:=Ř q Ų s
def xC {ell:W}(ab:(Ā ell)×(Ā ell)):(Fin ell ⊕ Fin ell)→ W:=Sum.elim ab.1 ab.2
def xw (ell:W):À (Fin ell ⊕ Fin ell):=Ų.map ⟨Sum.inl,Sum.inl_injective⟩
def yG (ell:W):À (Fin ell ⊕ Fin ell):=Ų.map ⟨Sum.inr,Sum.inr_injective⟩
lemma yD (a):(Ų:À (Fin a ⊕ Fin a)) \ xw a=yG a:=by ext i;cases i<;>simp[xw,yG]
lemma yw {ell}:Dr (xC (ell:=ell)):=by
 intro ab a h
 apply Ee
 ·funext i
  exact congrFun h (Sum.inl i)
 ·funext i
  exact congrFun h (Sum.inr i)
lemma xM (q a)(ab:(Ā a)×(Ā a)):Ř q (xw a) (xC ab)=Ń q ab.1:=by simp[Ř,xw,xC,Ń]
lemma xL (q a)(ab:(Ā a)×(Ā a)):Ř q ((Ų:À (Fin a ⊕ Fin a)) \ xw a) (xC ab)=Ń q ab.2:=by rw[yD];simp[Ř,yG,xC,Ń]
lemma xW (q ell)(U):((Ĕ.el (ŏ ell U) (Ń q):À ((Ā ell)×(Ā ell))):Set ((Ā ell)×(Ā ell))).MapsTo (xC (ell:=ell)) (ū q (xw ell) U:Set ((Fin ell ⊕ Fin ell)→ W)):=by
 intro ab a
 change ab∈Ĕ.el (ŏ ell U) (Ń q) at a
 change xC ab∈ū q (xw ell) U
 rw[Ĕ.el,Θ,Ŕ] at a
 rw[ū,Θ]
 constructor
 ·rw[Ĳ]
  intro i
  cases i with
  | inl i=>exact Ĳ.1 a.1.1 i
  | inr i=>exact Ĳ.1 a.1.2 i
 ·rw[xM,xL]
  exact a.2
lemma xS (q ell)(U):(Ĕ.el (ŏ ell U) (Ń q)).card≤(ū q (xw ell) U).card:=by apply Ga (xC (ell:=ell)) (xW q ell U);exact yw.injOn
lemma xD (q c)[Φ q](U)(a:(Ā c)→ Λ)(b:∀s∈ŏ c U,‖a s‖≤1):(∑u:Γ q,‖Ĕ.ţ (ŏ c U) (Ń q) a u‖^2)≤((ū q (xw c) U).card:O):=(ó (Ĕ.xF (ŏ c U) (Ń q) a b) (by exact_mod_cast xS q c U))
end ĺ
section
variable {ι:Type*} [ä ι] [Dc ι]
lemma xy (A:À ι)(s:ι→ W){T}(a:1≤ T)(b:∀i,s i≤ T):aY A s≤ Ù ι*T^Ù ι:=by
 unfold aY
 calc
  ∑i∈A,∏j∈(Ź (Ų:À ι) i),s j≤∑_i∈A,T^Ù ι:=by
   apply Å
   intro i d
   calc
    ∏j∈(Ź (Ų:À ι) i),s j≤∏_j∈(Ź (Ų:À ι) i),T:=by
     apply AV
     ·intro j c
      omega
     · tauto
    _=T^(Ź (Ų:À ι) i).card:=by simp
    _≤ T^Ù ι:=by apply î a;exact Finset.card_le_univ _
  _=A.card*T^Ù ι:=by simp
  _≤ Ù ι*T^Ù ι:=by gcongr;exact Finset.card_le_univ A
lemma xN (A)(s:ι→ W){T}(b:1≤ T)(a:∀i,s i≤ T):Nat.dist (aY A s) (aY ((Ų:À ι) \ A) s)≤2*Ù ι*T^Ù ι:=by calc _≤ aY A s+aY ((Ų:À ι) \ A) s:=by unfold Nat.dist;omega
 _≤ Ù ι*T^Ù ι+Ù ι*T^Ù ι:=AM (xy A s b a) (xy ((Ų:À ι) \ A) s b a)
 _=2*Ù ι*T^Ù ι:=by ring
end
section
open Finset
lemma yJ {z F L:W}(n:1<z)(l:F≠0)(e:F<z^(L+1))(D:Ą)(o:∀d∈D,ă z d)(k:∀d∈D,d∣F):#D≤2^L:=by
 let m:=D.lcm id
 have j:m∣F:=Finset.lcm_dvd k
 have g:m≠0:=by intro h;simp_all
 have c (P:Ą)(h:∀a∈P,ă z a):ă z (P.lcm id):=by induction P using Bu with
  | empty=>simpa using (show ă z 1 from λ p r _=>r.not_dvd_one)
  | @insert a P ha ih=>
   rw[Finset.lcm_insert]
   intro p r s t
   rcases r.dvd_mul.1 (t.trans (lcm_dvd (DN ..) (Ň ..))) with v|u
   ·exact h a (mem_insert_self ..) p r s v
   ·exact ih (λ b w↦h b (mem_insert_of_mem w)) p r s u
 let i:D⊆Ł m:=λ d h↦BM.2 ⟨Finset.dvd_lcm (f:=id) h,g⟩
 exact(ó (Þ i) (gK n g (c D o) ((Az (AC l) j).trans_lt e)))
lemma yx {Z:Type*}[ä Z][Dc Z](A:À Z)(U Q:Ą)(q:W→ W)(V:W→ Ą)(b:∀d∈Q,V d⊆U)(g:∀d∈Q,∀u∈V d,Ã u (q d))(r:∀d∈Q,d∣q d){z L T:W}(t:1<z)(p:∀d∈Q,ă z d)(j:∀u∈U,0<u)(v:1≤ T)(l:∀u∈U,u≤ T)(e:2*Ù Z*T^Ù Z<z^(L+1)):∑d∈Q,#(ū (q d) A (V d))≤ #Q*#(ļ A U)+#U^Ù Z*2^L:=by
 let B:=(Ų \ A)
 let P:=AO (λ _:Z↦U)
 let a:=λ d↦uZ (q d) A (V d)
 let F:=λ s:Z→ W↦Nat.dist (aY A s) (aY B s)
 let c (d)(hdQ:d∈Q):a d⊆P:=by intro s w;exact Ĳ.2 λ i↦b d hdQ (xq (Θ.1 w).1 i)
 let f (s)(w:s∈P):#(Q.filter λ d↦s∈a d)≤2^L:=by
  by_cases x:aY A s=aY B s
  ·let m:(Q.filter λ d↦s∈a d)= ∅:=eq_empty_iff_forall_notMem.2 (λ d h↦(Θ.1 (Θ.1 h).2).2 x)
   simp[m]
  ·apply yJ (F:=F s) t (λ h↦x (Nat.eq_of_dist_eq_zero h)) ((xN A s v (λ i↦l _ (Ĳ.1 w i))).trans_lt e)
   ·grind
   ·intro d h
    let ⟨hQ,m⟩:=Θ.1 h
    let o:=(Θ.1 m).1
    let n:=(xJ A B s (λ i=>g d hQ _ (xq o i))).1 (ya o)
    apply(r d hQ).trans
    dsimp[F]
    rcases jD (aY A s) (aY B s) with h|h
    ·rw[Fe h]
     exact(AP h).1 n
    ·rw[Ff h]
     exact(AP h).1 n.symm
 let k:∑d∈Q,#(a d)≤ #U^Ù Z*2^L:=by calc
   _=∑d∈Q,∑s∈P,if s∈a d then 1 else 0:=by apply Á rfl;intro d h;rw[← ð];simp[nX,inter_eq_right.2 (c d h)]
   _=∑s∈P,#(Q.filter λ d↦s∈a d):=by rw[ç];simp only[card_filter]
   _≤∑_s∈P,2^L:=Å f
   _=_:=by simp[P]
 calc
  _≤∑d∈Q,((ļ A U).card+(a d).card):=by apply Å;intro d h;apply(xu _ _ _ (λ u y↦j u (b d h y))).trans;apply BF;apply Þ;intro s w;exact Θ.2 ⟨Ĳ.2 λ i↦b d h (Ĳ.1 (Θ.1 w).1 i),(Θ.1 w).2⟩
  _=Q.card*(ļ A U).card+∑d∈Q,(a d).card:=by simp[ł]
  _≤_:=BG k _
end
namespace ĺ
open Finset
lemma aO (x k e T:W)(o:2≤ x)(E:0<e)(m:4*e≤ x)(D:1≤ T)(n:T≤2*x)(U Q:Ą)(q:W→ W)[∀d,Φ (q d)](V:W→ Ą)(C:∀d∈Q,d∣q d)(w:∀d∈Q,V d⊆U)(y:∀d∈Q,∀u∈V d,Ã u (q d))(j:∀u∈U,0<u)(l:∀u∈U,u≤ T)(a:W→ Ā e→ Λ)(B:∀d∈Q,∀s∈ŏ e (V d),‖a d s‖≤1)(A:∀u∈U,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ u)(p:∀d∈Q,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d):let L:=3^k*(4*e+1)
 (∑d∈Q,∑v:Γ (q d),‖Ĕ.ţ (ŏ e (V d)) (Ń (q d)) (a d) v‖^2)≤((#Q*(T^e*2^L*(2^L)^(2*e))+#U^(2*e)*2^L:W):O):=by
 intro L
 let z:=⌈(x:O)^((3:O)^k)⁻¹⌉₊
 let i:1<z:=Ţ.2 (by simpa using (Real.one_lt_rpow (mod_cast (show 1<x by omega)) (show 0<((3:O)^k)⁻¹ by positivity)))
 let f:=by
  let r:=((3:O)^k)⁻¹
  let t:((x:O)^r)^(3^k:W)=x:=by rw[← Ay,← Am (by positivity)];simp[r]
  let h:=Ħ (le_of_lt (d2 (by positivity:0<(x:O)) _)) (Ŏ ((x:O)^r)) (3^k)
  rw[t] at h
  exact_mod_cast h
 let c:Ù (Fin e ⊕ Fin e)=2*e:=by simp[two_mul]
 let sz:2*(2*e)*T^(2*e)<z^(L+1):=by calc _≤ x*(x^2)^(2*e):=ö (by omega) (As (ó n (by rw[Eh];exact ġ _ o)) _)
   _=x^(4*e+1):=by ring
   _≤(z^(3^k))^(4*e+1):=As f _
   _=z^L:=(Ġ ..).symm
   _<_:=AN i (by omega)
 let g:=DW (Gh _ (by positivity)) sz
 let b:=yx (xw e) U Q q V w y C i p j D l (by simpa[c] using sz)
 rw[c] at b
 calc _≤∑d∈Q,(#(ū (q d) (xw e) (V d)):O):=Å λ d h↦xD _ _ _ _ (B d h)
  _=((∑d∈Q,#(ū (q d) (xw e) (V d)):W):O):=by simp
  _≤_:=mod_cast (ó b (BF (ï _ (by simpa[c,vh] using (uz (xw e) U i j l A (by simpa[c] using g)))) _))
end ĺ
end ą
namespace Ď
open ą Ĉ Finset Real
lemma yA (x k w Q b m D i:W)(H:12≤ k)(F:2*k< w)(f:(1000:O)*k≤ Δ w)(c:ć)(d:c.Pairwise (·>·))(e:∀p∈c,Ψ p∧w< p)(z G:O)(g:(w:O)< z)(j:∀p∈c,(p)< z)(t:1≤ G)(l:z≤ G)(y:400*(k)^2+2≤ Δ G/Δ z)(E:0< Q)(B:0< m)(cm:Ã Q m)(A:Ã m D)(K:Ð D)(r:∀p:W,Ψ p→ w< p→ Ã Q p)(v:ă ⌈z⌉₊ m)(u:ă ⌈z⌉₊ D):(#((io x Q b k c).filter λ n↦n≡i [MOD m]∧∀p∈Ò D,n % p< k):O)≤(k:O)^#(Ò D)*((x:O)/(Q*m*D:W)*(2*ā k c)+(k:O)^(k^4)*G*G^(1/4:O)):=by
 let a:=Û cm b i;let ds:=(Ò D).toList;have q:((io x Q b k c).filter λ n↦n≡i [MOD m]∧∀p∈Ò D,n % p< k)⊆((io x (Q*m) a.1 k c).filter λ n↦∀p∈ds,n % p< k):=by intro n ε;obtain⟨ε,δ,o⟩:=Θ.1 ε;obtain⟨ε,hp'⟩:=Θ.1 ε;obtain⟨η,ζ⟩:=Θ.1 ε;exact Θ.2 ⟨Θ.2 ⟨Θ.2 ⟨η,(Ag cm).1 ⟨ζ.trans a.2.1.symm,δ.trans a.2.2.symm⟩⟩,hp'⟩,λ p h↦o p (by simpa[ds] using h)⟩
 have h:=yu x k w H F f c d e z G g j t l y ds (Ò D).nodup_toList (Q*m) a.1 (Î E B) (λ p h↦(r _ (e p h).1 (e p h).2).mul_left (((e p h).1.coprime_iff_not_dvd.2 (v p (e p h).1 (Ţ.2 (j p h)))).symm)) (by
   intro p h;obtain⟨β,γ,_⟩:=þ.1 (by simpa[ds] using h);have s:=DS (λ h↦u p β (Ţ.2 h) γ)
   exact⟨β,s,(r _ β (mod_cast g.trans_le s)).mul_left (A.coprime_dvd_right γ)⟩);apply((Nat.cast_le (α:=O)).2 (Þ q)).trans;simpa[ds,Finset.prod_toList,Fh K] using h
lemma aP (x k w Q b B L Y:W)(g:Ā k)(X:12≤ k)(V:2*k<w)(d:(1000:O)*k≤ Δ w)(c:ć)(a:c.Pairwise (·> ·))(q:∀p∈c,Ψ p∧w<p)(z G:O)(l:(w:O)<z)(r:∀p∈c,(p:O)<z)(M:1≤ G)(y:z≤ G)(T:400*(k:O)^2+2≤ Δ G/Δ z)(U:0<Q)(H:∀p:W,Ψ p→ w<p→ Ã Q p)(R:∀j,B≤ g j)(Z:∏j,g j=AU k)(S:Ą)(F:S⊆io x Q b k c)(K:∀n∈S,2*k≤ n∧Ð (ź n k)∧ă ⌈z⌉₊ (ź n k)∧∀j:Fin k,g j∣n-j)(v:2*x/(L+1)≤ Y):let o:=(Ä 2 Y).filter λ D↦Ð D∧ă ⌈z⌉₊ D;let e:=λ (i:Fin k)(D:W)↦(Ä 1 D).filter λ m↦ă ⌈z⌉₊ m∧D≤2*g i*m∧Ã m D;let E:=S.filter λ n↦∃u:Ā k,(∀i:Fin k,u i∣(n-i)/g i)∧n<B*(∏j,u j)∧(∏j,u j)≤ n∧∃i,L<u i
 (#E:O)≤∑i,∑D∈o,∑m∈e i D,(k:O)^#(Ò D)*((x:O)/(Q*m*D:W)*(2*ā k c)+(k:O)^(k^4)*G*G^(1/4:O)):=by
 intro o e E
 let C:=λ (i:Fin k)(D m:W)↦(io x Q b k c).filter λ n↦n≡i.1 [MOD m]∧∀p∈Ò D,n % p<k
 let J:=Ţ.2 l
 let A:E⊆univ.biUnion (λ i↦o.biUnion (λ D↦(e i D).biUnion (C i D))):=by
  intro n h
  let ⟨hS',u,ρ,σ,ο,i,γ⟩:=Θ.1 h
  let ⟨χ,ι,ψ,υ⟩:=K n hS'
  let ⟨m,D,ζ,ξ,κ,φ,β,ν,α,δ,eq,μ⟩:=yz i χ R Z υ ρ σ ο γ ι ψ (by omega)
  let f:=(ó ((Ĭ (by omega:0<L+1)).2 (by rw[ñ D];exact φ.trans ((à.1 (Θ.1 (Θ.1 (F hS')).1).1).2))) v)
  exact zk.2 ⟨i,ë _,zk.2 ⟨D,Θ.2 ⟨É.2 ⟨by omega,f⟩,ν,δ⟩,zk.2 ⟨m,Θ.2 ⟨É.2 ⟨ζ,ξ.le⟩,α,κ,β⟩,Θ.2 ⟨F hS',eq,μ⟩⟩⟩⟩
 calc _≤∑i,∑D∈o,∑m∈e i D,(#(C i D m):O):=mod_cast (ó (Þ A) (ó card_biUnion_le (Å λ i _↦(ó card_biUnion_le (Å λ D _↦jt (s:=e i D) (t:=C i D))))))
  _≤_:=by
   apply Å
   intro i _
   apply Å
   intro D τ
   apply Å
   intro m ζ
   let ⟨_,ι,δ⟩:=Θ.1 τ
   let ⟨h,α,_,cm⟩:=Θ.1 ζ
   let P:Ã Q m:=a3 λ p ε θ η↦by
    by_cases q:w<p
    ·exact ε.not_dvd_one (by simpa[(H p ε q).gcd_eq_one] using Nat.dvd_gcd θ (dvd_refl p))
    ·exact α p ε (by omega) η
   exact yA _ _ _ _ _ _ _ _ X V d _ a q z G l r M y T U (É.1 h).1 P cm ι H α δ
lemma aV:∃C:O,0<C∧∀(k z Y a:W)(g:Ā k)(A R:O),1≤ k→3≤ z→ Y≤ z^a→(∀i,0<g i∧8*g i≤ z)→0≤ A→0≤ R→ let b:=(Ä 2 Y).filter λ D↦Ð D∧ă z D;let c:=λ (i:Fin k)(D:W)↦(Ä 1 D).filter λ m↦ă z m∧D≤2*g i*m∧Ã m D
 (∑i,∑D∈b,∑m∈c i D,(k:O)^#(Ò D)*(A/D/m+R))≤(k:O)^a*((∑i,C*g i*(2+(a:O))/Δ z)*A*Ť z Y+k*Y^2*R):=by
 let ⟨C,β,γ⟩:=A3.ys;refine⟨C,β,?_⟩;intro k z Y a g A R η ζ y α θ ι b c;let H:=λ i↦C*g i*(2+(a:O))/Δ z;let t (i):0≤ H i:=by positivity
 let u (D)(v:D∈b):#(Ò D)≤ a:=by
  let ⟨w,ε,x⟩:=Θ.1 v;let f:z^#(Ò D)≤ D:=calc _=∏_p∈Ò D,z:=by simp
   _≤∏p∈Ò D,p:=AV (by intros;omega) (λ p h↦DS λ e↦x p (BN h) e (BK h))
   _=D:=Fh ε;by_contra! hn;exact(AN (by omega:1<z) hn).not_ge (ó f ((É.1 w).2.trans y))
 let j (i)(D)(v:D∈b):∑m∈c i D,(1:O)/m≤ H i:=by
  let ⟨w,_,x⟩:=Θ.1 v;let ⟨κ,δ⟩:=É.1 w;let n:c i D⊆(Ä 1 D).filter λ m↦ă z m∧D≤2*g i*m:=by intro m s;let ⟨h,r,l,_⟩:=Θ.1 s;exact Θ.2 ⟨h,r,l⟩
  exact(Fn n (by intros;positivity)).trans (γ z D (g i) a ζ (α i).1 ((α i).2.trans ((DS λ h↦x _ (BQ (by omega)) h (AD _)).trans (Nat.minFac_le (by omega)))) (δ.trans y))
 let o (i D)(v:D∈b):(∑m∈c i D,(k:O)^#(Ò D)*(A/D/m+R))≤(k:O)^a*((H i*A)*(1/D)+Y*R):=by
  let card:#(c i D)≤ Y:=(((Þ (ĭ ..)).trans_eq (by simp)).trans (É.1 (Θ.1 v).1).2)
  calc
   _=(k:O)^#(Ò D)*((A/D)*(∑m∈c i D,(1:O)/m)+#(c i D)*R):=by rw[← Ë,ł,ò,ì,Ë];simp only[zh,Ĩ]
   _≤(k:O)^a*((A/D)*H i+Y*R):=by
    gcongr
    · simp_all
    ·exact u _ v
    ·exact j i D v
   _=_:=by ring
 let ds:b⊆ą.ck z Y:=by intro D v;let ⟨w,_,x⟩:=Θ.1 v;exact ą.ę.2 ⟨by have:=(É.1 w).1;omega,(É.1 w).2,x⟩
 let card:=by have:=Þ (show b⊆Ä 1 Y from λ D h↦É.2 ⟨by have:=(É.1 (Θ.1 h).1).1;omega,(É.1 (Θ.1 h).1).2⟩);simpa using this
 apply(Å (λ i _↦Å (λ D v↦o i D v))).trans;let d (i:Fin k):(∑D∈b,(k:O)^a*((H i*A)*(1/D)+Y*R))≤(k:O)^a*((H i*A)*Ť z Y+(Y:O)*(Y*R)):=by rw[← Ë,ł,← Ë,ò,ì];exact Ê (û (Ê (Fn ds (by intros;positivity)) (í (t i) θ)) (Ï (mod_cast card) (by positivity))) (by positivity)
 apply(Å (λ i _↦d i)).trans_eq
 rw[← Ë,ł,← ģ,← ģ,ò,ì]
 simp only[card_univ,FZ,H]
 ring
end Ď
namespace ą
section
open Finset
lemma yI {α Z:Type*}(I)(H)(f:Z→ α→ Λ)(S)(i:∀a∈H,∑x∈I,f a x=S):(#H:O)^2*‖S‖^2≤ #I*∑a∈H,∑b∈H,‖∑x∈I,f a x*conj (f b x)‖:=by
 let c:=λ x↦∑a∈H,f a x
 let e:∑x∈I,c x=(#H:Λ)*S:=by rw[ç,Á rfl i,ò,ì]
 let g:‖∑x∈I,c x‖^2≤ #I*∑x∈I,‖c x‖^2:=(ó (Ħ (ã _) (å _ _) 2) nZ)
 rw[e,æ,EB,De] at g
 apply g.trans
 apply Ê _ (Ü _)
 let d:∑x∈I,c x*conj (c x)=∑a∈H,∑b∈H,∑x∈I,f a x*conj (f b x):=by
  simp[c,Dy,ģ,Ë]
  conv_rhs=>rw[ç]
  rw[ç]
  exact Á rfl λ _ _↦ç
 let h:∑x∈I,‖c x‖^2= ‖∑x∈I,c x*conj (c x)‖:=by simp[Gi,← Gj,← Fi,DA,DD];exact(DL (sum_nonneg λ _ _↦k9 _)).symm
 rw[h,d]
 exact(ó (å _ _) (Å λ _ _↦å _ _))
lemma aW (f:Ξ→ Λ)(A:Ξ)(N K s:W):let J:=Ø A (A+N);let I:=Ø (A-(K:Ξ)*s) (A+N);let F:=λ (a:W)(x:Ξ)↦if x+(a:Ξ)*s∈J then f (x+(a:Ξ)*s) else 0
 (K:O)^2* ‖∑n∈J,f n‖^2≤(N+K*s:W)*∑a∈Æ K,∑b∈Æ K,‖∑x∈I,F a x*conj (F b x)‖:=by
 intro J I F
 let h (a)(ha:a∈Æ K):∑x∈I,F a x=∑n∈J,f n:=by
  let v:=(a:Ξ)*s
  let d:v≤(K:Ξ)*s:=Ï (mod_cast (è.1 ha).le) (by grind)
  let g:(I.filter λ (x:Ξ)↦x+v∈J)=J.image (λ n↦n-v):=by grind
  change(∑n∈I,if n+v∈J then f (n+v) else 0)=_
  rw[← ð,g,jv (λ _ _ _ _ e↦by omega)]
  simp
 let c:#I=N+K*s:=by simp[I,Int.card_Ico];omega
 simpa[card_range,c] using (yI I (Æ K) F _ h)
lemma bl (p:W)(u:Γ p→ Λ)(c:À (Γ p))(h:∀v∈c,u v=0)(e:∀v∉c,‖u v‖=1)(f:Ξ→ Λ)(k:∀n,‖f n‖≤1)(I:À Ξ)(a b:Ξ):let F:=λ (i x:Ξ)↦u ((x+i*p:Ξ):Γ p)*f (x+i*p)
 ‖∑x∈I,F a x*conj (F b x)‖≤‖∑x∈I,f (x+a*p)*conj (f (x+b*p))‖+#(I.filter λ (x:Ξ)↦(x:Γ p)∈c):=by
 intro F
 let g:=λ (x:Ξ)↦f (x+a*p)*conj (f (x+b*p))
 let l (x:Ξ):F a x*conj (F b x)=g x-(if (x:Γ p)∈c then g x else 0):=by
  let j (i:Ξ):((x+i*p:Ξ):Γ p)=(x:Γ p):=by push_cast;simp
  dsimp[F,g]
  rw[j,j,za]
  by_cases m:(x:Γ p)∈c
  ·simp[m,h _ m]
  ·rw[Ý m,DV]
   let d:u x*conj (u x)=1:=by rw[Gi,e _ m];norm_num
   linear_combination (f (x+a*p)*conj (f (x+b*p)))*d
 simp_rw[l]
 rw[Bt,← ð]
 apply(ó (EC ..) (û ī ?_))
 apply(å ..).trans
 calc
  _≤∑_x∈(ŋ (λ (x:Ξ)↦(x:Γ p)∈c) I),(1:O):=by apply Å;intro x _;rw[æ,EI];exact DT (k _) (ã _) (k _)
  _=_:=by simp
lemma bA (p N:W)[Φ p](A:Ξ)(a:À (Γ p)):(#(ŋ (λ x:Ξ↦(x:Γ p)∈a) (Ø A (A+N))):O)≤(#a:O)*((N:O)/p+1):=by
 let J:=Ø A (A+N);let V:=λ (v:Γ p)↦(ŋ (λ x:Ξ↦x≡(v.val:Ξ)[ZMOD (p:Ξ)]) J);let c:(ŋ (λ x:Ξ↦(x:Γ p)∈a) J)⊆a.biUnion V:=by intro x i;let ⟨h,j⟩:=Θ.1 i;refine zk.2 ⟨(x:Γ p),j,Θ.2 ⟨h,?_⟩⟩;exact(GD x ((x:Γ p).val:Ξ) p).1 (by simp)
 let b (v:Γ p):(#(V v):O)≤(N:O)/p+1:=by
  let e:(0:Ξ)<p:=mod_cast AC (ň p);let u:=((A:ℚ)-v.val)/p;let t:=((A:ℚ)+N-v.val)/p;let g:(#(V v):Ξ)=max (⌈t⌉-⌈u⌉) 0:=by simpa[V,J,t,u] using Int.Ico_filter_modEq_card A (A+N) e (v.val:Ξ)
  let f:t-u=(N:ℚ)/p:=by ring
  let H:(max (⌈t⌉-⌈u⌉) 0:Ξ)≤((N:ℚ)/p+1):=by
   push_cast
   apply max_le
   ·linarith[Int.ceil_lt_add_one t,Int.le_ceil u]
   ·positivity
  rw[← g] at H
  let d:=(Rat.cast_le (K:=O)).2 H
  push_cast at d
  exact d
 calc _≤∑v∈a,(#(V v):O):=mod_cast (ó (Þ c) jt)
  _≤∑_v∈a,((N:O)/p+1):=Å λ v _↦b v
  _=_:=by simp[DG]
end
namespace ĉ
open Finset
lemma yp {p}[Φ p](f:Γ p→ Λ)(h:∀x,‖f x‖≤1)(A)(N):‖∑n∈Æ N,f (A+n)‖≤((N/p:W):O)*‖∑x,f x‖+(N%p:W):=by
 let b (a:Γ p):(∑n∈Æ p,f (a+n))=∑x,f x:=by
  rw[← Fin.sum_univ_eq_sum_range];let e:=(ZMod.finEquiv p).toEquiv.trans (Equiv.addLeft a);apply BA e;intro i;congr 1;change a+(i.1:Γ p)=a+(ZMod.finEquiv p i);cases p with
  | zero=>exact(ň 0 rfl).elim
  | succ p=>congr 1;exact Fin.cast_val_eq_self i
 let c (m:W):(∑n∈Æ (p*m),f (A+n))=(m:Λ)*∑x,f x:=by induction m with
  | zero=>simp
  | succ m ih=>
   rw[Nat.mul_succ,sum_range_add,ih];simp[Br];rw[b];ring
 let d:N=p*(N/p)+N%p:=(Bq ..).symm;conv_lhs=>arg 1;rw[d,sum_range_add,c]
 apply(nw ..).trans;rw[æ,EB];apply û ī;apply(å ..).trans;simpa using Å (s:=Æ (N%p)) (g:=λ _↦(1:O)) (λ n _↦h (A+(p*(N/p)+n:W)))
lemma bF {p:W}[Φ p][Í (Ψ p)]{c a0:Γ p}(b:c≠0)(s:ú (Γ p×Γ p))(d:∀t∈s,t.1≠t.2)(a:2^(Ñ s)<p)(A:Γ p)(N:W):let f:=λ (y:Γ p)↦if y=a0 then 0 else ž (c*(y-a0)⁻¹)
 ‖∑n∈Æ N,dk f s (A+n)‖≤((N/p:W):O)*(((2*2^(Ñ s)-1:W):O)*Ó p+(2:O)^(Ñ s))+(N%p:W):=by
 intro f
 let h (l:ú (Γ p×Γ p))(x):‖dk f l x‖≤1:=by induction l generalizing x with
  | nil=>dsimp[dk,f];split<;>simp
  | cons t l ih=>
   rw[dk,æ,EI]
   exact DT (ih _) (ã _) (ih _)
 exact(ó (yp _ (h s) A N) (û (Ê (yb b s d a) (by grind)) ī))
end ĉ
namespace Ĕ
lemma yv (q)[Φ q](x y):∑u:Γ q,ž (u*x)*conj (ž (u*y))=if x=y then (q:Λ) else 0:=by calc _=∑u:Γ q,ž (u*(x-y)):=by apply Á rfl;intro u _hu;rw[← EH];rw[← Di];congr 1;ring
 _=if x-y=0 then (q:Λ) else 0:=gF q (x-y)
 _=if x=y then (q:Λ) else 0:=by simp[Ex]
section
variable {q:W}
variable {A:Type*}
section
variable [Φ q]
lemma xY (s)(phase:A→ Γ q)(b:A→ Λ)(g:Γ q→ Λ):(∑u:Γ q,ţ s phase b u*g u)=∑a∈s,b a*g (phase a):=by
 calc
  (∑u:Γ q,ţ s phase b u*g u)=∑u:Γ q,∑a∈s with phase a=u,b a*g u:=by apply Á rfl;intro u c;simp[ţ,xr,ģ]
  _=∑u:Γ q,∑a∈s with phase a=u,b a*g (phase a):=by apply Á rfl;intro u c;apply Á rfl;intro a d;rw[(Θ.1 d).2]
  _=∑a∈s,b a*g (phase a):=ju s phase (λ a↦b a*g (phase a))
lemma xR (F:Γ q→ Λ):(∑u:Γ q,conj (eP F u)*eP F u)=(q:Λ)*∑v:Γ q,conj (F v)*F v:=by
 calc
  (∑u:Γ q,conj (eP F u)*eP F u)=∑u:Γ q,∑v:Γ q,∑w:Γ q,(conj (F v)*conj (ž (u*v)))*(F w*ž (u*w)):=by unfold eP;simp_rw[Dy,za,ģ,Ë]
  _=∑v:Γ q,∑w:Γ q,∑u:Γ q,(conj (F v)*conj (ž (u*v)))*(F w*ž (u*w)):=by rw[ç];apply Á rfl;intro v _hv;rw[ç]
  _=∑v:Γ q,∑w:Γ q,(conj (F v)*F w)*∑u:Γ q,ž (u*w)*conj (ž (u*v)):=by apply Á rfl;intro v _hv;apply Á rfl;intro w _hw;rw[Ë];apply Á rfl;intro u _hu;ring
  _=∑v:Γ q,∑w:Γ q,(conj (F v)*F w)*(if w=v then (q:Λ) else 0):=by simp_rw[yv]
  _=∑v:Γ q,(q:Λ)*(conj (F v)*F v):=by simp_all;grind
  _=(q:Λ)*∑v:Γ q,conj (F v)*F v:=by rw[Ë]
lemma ye (F:Γ q→ Λ):(∑u:Γ q,‖eP F u‖^2)=q*∑v:Γ q,‖F v‖^2:=by
 let b (z:Λ):((‖z‖^2:O):Λ)=conj z*z:=by rw[← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
 let a (z:Λ):(‖z‖:Λ)^2=conj z*z:=by rw[← Gj];exact b z
 apply Complex.ofReal_injective
 push_cast
 simp_rw[a]
 exact xR F
def xx (s:À A)(phase:A→ Γ q)(b:A→ Λ)(u:Γ q):Λ:=∑a∈s,b a*ž (u*phase a)
lemma xA (s)(phase:A→ Γ q)(a:A→ Λ)(u):eP (ţ s phase a) u=xx s phase a u:=by simpa[eP,xx] using xY s phase a (λ v↦ž (u*v))
lemma yi (s)(phase:A→ Γ q)(a:A→ Λ):(∑u:Γ q,‖xx s phase a u‖^2)=q*∑v:Γ q,‖ţ s phase a v‖^2:=by simpa[xA] using ye (ţ s phase a)
lemma yj (s)(phase:A→ Γ q)(b:A→ Λ)(c:∀a∈s,‖b a‖≤1):(∑u:Γ q,‖xx s phase b u‖^2)≤(q*(el s phase).card:W):=by rw[yi];exact_mod_cast(Ê (xF s phase b c) (Ü q))
end
end
end Ĕ
namespace W2
def phase (q h a r:W):Γ q:=(h:Γ q)*(a:Γ q)*(r:Γ q)⁻¹
lemma yq {q d h a c b:W}(o:0<d)(p:d∣q)(r:Ã a d)(m:Ã c q)(l:Ã b q)(n:phase q h a c=phase q h a b):Bd (d/zi d h) c b:=by
 let i:((h*a*b:W):Γ q)=((h*a*c:W):Γ q):=by calc
   ((h*a*b:W):Γ q)=phase q h a c*(c:Γ q)*(b:Γ q):=by
    rw[phase]
    push_cast
    let g:(c:Γ q)⁻¹*(c:Γ q)=1:=by simpa[ê] using Gg c m
    calc _=(h:Γ q)*a*1*b:=by ring
     _=(h:Γ q)*a*((c:Γ q)⁻¹*c)*b:=by rw[g]
     _=(h:Γ q)*a*(c:Γ q)⁻¹*c*b:=by ring
   _=phase q h a b*(c:Γ q)*(b:Γ q):=by rw[n]
   _=((h*a*c:W):Γ q):=by
    rw[phase]
    push_cast
    let g:(b:Γ q)⁻¹*(b:Γ q)=1:=by simpa[ê] using Gg b l
    calc _=(h:Γ q)*a*c*((b:Γ q)⁻¹*b):=by ring
     _=(h:Γ q)*a*c:=by rw[g];ring
 let k:Bd q (h*(a*b)) (h*(a*c)):=by rw[← Bk];simpa[ô] using i
 exact(((k.of_dvd p).cancel_left_div_gcd o).cancel_left_of_coprime (Ã.of_dvd_left (BP (BJ d h)) r.symm).gcd_eq_one).symm
lemma xB {q d h a f g R:W}(m:0<d)(n:d∣q)(o:Ã a d)(j:Ã f q)(i:Ã g q)(b:f≤ R)(e:g≤ R)(k:R<d/zi d h)(l:phase q h a f=phase q h a g):f=g:=by exact(yq m n o j i l).eq_of_lt_of_lt (b.trans_lt k) (e.trans_lt k)
lemma yc {q d h a R:W}(g:0<d)(i:d∣q)(j:Ã a d)(U:Ą)(b:∀r∈U,Ã r q)(c:∀r∈U,r≤ R)(k:R<d/zi d h):(Ĕ.el U (phase q h a)).card≤ U.card:=by
 apply Ga Prod.fst
 ·intro n l
  change n∈Ĕ.el U (phase q h a) at l
  rw[Ĕ.el,Θ,Ŕ] at l
  exact l.1.1
 ·intro n l tu m p
  change n∈Ĕ.el U (phase q h a) at l
  change tu∈Ĕ.el U (phase q h a) at m
  rw[Ĕ.el,Θ,Ŕ] at l m
  let e:=xB g i j (b n.1 l.1.1) (b n.2 l.1.2) (c n.1 l.1.1) (c n.2 l.1.2) k l.2
  let f:=xB g i j (b tu.1 m.1.1) (b tu.2 m.1.2) (c tu.1 m.1.1) (c tu.2 m.1.2) k m.2
  grind
lemma xU {q d h a R:W}[Φ q](f:0<d)(g:d∣q)(k:Ã a d)(U:Ą)(b:W→ Λ)(i:∀r∈U,‖b r‖≤1)(c:∀r∈U,Ã r q)(e:∀r∈U,r≤ R)(j:R<d/zi d h):(∑u:Γ q,‖Ĕ.xx U (phase q h a) b u‖^2)≤(q*U.card:W):=(ó (Ĕ.yj U (phase q h a) b i) (by exact_mod_cast ï q (yc f g k U c e j)))
end W2
namespace W4
lemma yh {A M Z:Type*}[jf A][CommMonoid M](b:AddChar A M)(S:À Z)(f:Z→ A):(∏i∈S,b (f i))=b (∑i∈S,f i):=by
 induction S using Bu with
 | empty=>simp
 | @insert a S ha ih=>simp[ha,ih,Di]
lemma yn {R:Type*}[ō R](a:W)(U:Ą)(f:W→ R):(∑u∈U,f u)^a=∑s∈ĺ.ŏ a U,∏j,f (s j):=by simpa[ĺ.ŏ] using Finset.sum_pow' U f a
lemma xT (b:W)(z:Λ):∃eta:Λ,‖eta‖=1∧((‖z‖^b:O):Λ)=eta*z^b:=by
 let ⟨c,d,e⟩:=Complex.exists_norm_eq_mul_self z
 refine⟨c^b,?_,?_⟩
 · simp_all
 ·let a:=Ö (λ w:Λ↦w^b) e
  rw[De] at a
  simpa using a
lemma xO (q a:W)[Φ q](c r:Γ q)(s:Ā a):(∏j,ž (c*r⁻¹*(s j:Γ q)⁻¹))=ž (c*r⁻¹*ĺ.Ń q s):=by rw[yh];congr 1;simp[ĺ.Ń,Ř];rw[Ë]
lemma xV (q b:W)[Φ q](U:Ą)(a:W→ Λ)(c r:Γ q):(∑s∈U,a s*ž (c*r⁻¹*(s:Γ q)⁻¹))^b=∑t∈ĺ.ŏ b U,(∏j,a (t j))*ž (c*r⁻¹*ĺ.Ń q t):=by rw[yn];apply Á rfl;intro t d;rw[i5,xO]
lemma xH (q b:W)[Φ q](U:Ą)(a:W→ Λ)(c r:Γ q):(∑s∈U,a s*ž (c*r⁻¹*(s:Γ q)⁻¹))^b=∑u:Γ q,Ĕ.ţ (ĺ.ŏ b U) (ĺ.Ń q) (λ t↦∏j,a (t j)) u*ž (c*r⁻¹*u):=by rw[xV];exact(Ĕ.xY (ĺ.ŏ b U) (ĺ.Ń q) (λ t↦∏j,a (t j)) (λ u↦ž (c*r⁻¹*u))).symm
lemma xl (q b)[Φ q](U)(a:W→ Λ)(c r):∃d:Λ,‖d‖=1∧((‖∑s∈U,a s*ž (c*r⁻¹*(s:Γ q)⁻¹)‖^b:O):Λ)=d*∑u:Γ q,Ĕ.ţ (ĺ.ŏ b U) (ĺ.Ń q) (λ t↦∏j,a (t j)) u*ž (c*r⁻¹*u):=by let ⟨d,f,e⟩:=xT b (∑s∈U,a s*ž (c*r⁻¹*(s:Γ q)⁻¹));refine⟨d,f,?_⟩;rw[e,xH]
def yl (q b:W)[Φ q](U:Ą)(a:W→ Λ)(c r:Γ q):Λ:=Classical.choose (xl q b U a c r)
lemma yF (q b)[Φ q](U)(a:W→ Λ)(c r):‖yl q b U a c r‖=1:=(Classical.choose_spec (xl q b U a c r)).1
lemma xK (q b)[Φ q](U)(a:W→ Λ)(c r):((‖∑s∈U,a s*ž (c*r⁻¹*(s:Γ q)⁻¹)‖^b:O):Λ)=yl q b U a c r*∑u:Γ q,Ĕ.ţ (ĺ.ŏ b U) (ĺ.Ń q) (λ t↦∏j,a (t j)) u*ž (c*r⁻¹*u):=(Classical.choose_spec (xl q b U a c r)).2
end W4
namespace W3
section
variable {I:Type*}
def yK [Dc I](S:À I)(a:I→ W)[∀i,Φ (a i)]:À (Σ i:I,Γ (a i)):=S.sigma λ _↦Ų
lemma ym (S:À I)(b:I→ W)[∀i,Φ (b i)](c a:(i:I)→ Γ (b i)→ Λ):(∑i∈S,∑u:Γ (b i),‖c i u‖* ‖a i u‖)^2≤(∑i∈S,∑u:Γ (b i),‖c i u‖^2)*(∑i∈S,∑u:Γ (b i),‖a i u‖^2):=by let h:=Finset.sum_mul_sq_le_sq_mul_sq (yK S b) (λ d↦‖c d.1 d.2‖) (λ d↦‖a d.1 d.2‖);rw[yK,a5,a5,a5] at h;simpa using h
lemma yk (S:À I)(b:I→ W)[∀i,Φ (b i)](c a:(i:I)→ Γ (b i)→ Λ):‖∑i∈S,∑u:Γ (b i),c i u*a i u‖^2≤(∑i∈S,∑u:Γ (b i),‖c i u‖^2)*(∑i∈S,∑u:Γ (b i),‖a i u‖^2):=by calc _≤(∑i∈S,∑u:Γ (b i),‖c i u‖* ‖a i u‖)^2:=by apply Ħ (ã _) _ 2;calc _≤∑i∈S,‖∑u:Γ (b i),c i u*a i u‖:=å _ _
  _≤∑i∈S,∑u:Γ (b i),‖c i u*a i u‖:=by apply Å;intro i d;exact å _ _
  _=∑i∈S,∑u:Γ (b i),‖c i u‖* ‖a i u‖:=by simp
 _≤_:=ym S b c a
lemma xX (S:À I)(d:I→ W)[∀i,Φ (d i)](g c:(i:I)→ Γ (d i)→ Λ){A B:O}(f:(∑i∈S,∑u:Γ (d i),‖g i u‖^2)≤ A)(e:(∑i∈S,∑u:Γ (d i),‖c i u‖^2)≤ B):‖∑i∈S,∑u:Γ (d i),g i u*c i u‖^2≤ A*B:=by
 let b:0≤(∑i∈S,∑u:Γ (d i),‖g i u‖^2):=by positivity
 exact(ó (yk S d g c) (Dn f e (by positivity) (ó b f)))
end
end W3
namespace V9
def xv (q h a c:W)[Φ q](U:Ą)(b:W→ Λ)(r:W):Λ:=W4.yl q c U b ((h:Γ q)*(a:Γ q)) (r:Γ q)
lemma yy (q h a c:W)[Φ q](U:Ą)(b:W→ Λ)(r:W):‖xv q h a c U b r‖=1:=(W4.yF q c U b ((h:Γ q)*(a:Γ q)) (r:Γ q))
lemma xG (q h a e:W)[Φ q](U R:Ą)(b:W→ Λ):(∑r∈R,((‖∑s∈U,b s*ž ((h:Γ q)*(a:Γ q)*(r:Γ q)⁻¹*(s:Γ q)⁻¹)‖^e:O):Λ))=∑u:Γ q,Ĕ.ţ (ĺ.ŏ e U) (ĺ.Ń q) (λ t↦∏j,b (t j)) u*Ĕ.xx R (W2.phase q h a) (xv q h a e U b) u:=by
 let c:=Ĕ.ţ (ĺ.ŏ e U) (ĺ.Ń q) (λ t↦∏j,b (t j))
 calc
  (∑r∈R,((‖∑s∈U,b s*ž ((h:Γ q)*(a:Γ q)*(r:Γ q)⁻¹*(s:Γ q)⁻¹)‖^e:O):Λ))=∑r∈R,xv q h a e U b r*∑u:Γ q,c u*ž ((h:Γ q)*(a:Γ q)*(r:Γ q)⁻¹*u):=by apply Á rfl;intro r _hr;exact W4.xK q e U b ((h:Γ q)*(a:Γ q)) (r:Γ q)
  _=∑r∈R,∑u:Γ q,c u*(xv q h a e U b r*ž (u*W2.phase q h a r)):=by
   apply Á rfl
   intro r _hr
   rw[Ë]
   apply Á rfl
   intro u _hu
   simp[W2.phase]
   let d:ž ((h:Γ q)*(a:Γ q)*(r:Γ q)⁻¹*u)=ž (u*((h:Γ q)*(a:Γ q)*(r:Γ q)⁻¹)):=by congr 1;ring
   rw[d]
   ring
  _=∑u:Γ q,c u*∑r∈R,xv q h a e U b r*ž (u*W2.phase q h a r):=by rw[ç];apply Á rfl;intro u _hu;rw[Ë]
  _=∑u:Γ q,c u*Ĕ.xx R (W2.phase q h a) (xv q h a e U b) u:=rfl
  _=_:=rfl
lemma yf {I:Type*}(S:À I)(f:I→ O)(d)(a:1≤ d)(c:∀i∈S,0≤ f i):(∑i∈S,f i)^d≤(S.card:O)^(d-1)*∑i∈S,f i^d:=by
 let b:d-1+1=d:=by omega
 simpa[b] using (pow_sum_le_card_mul_sum_pow c (d-1))
lemma yg {I:Type*}(S:À I)(f:I→ O)(a)(d:1≤ a)(e:∀i∈S,0≤ f i){B}(b:(∑i∈S,f i^a)^2≤ B):(∑i∈S,f i)^(2*a)≤(S.card:O)^(2*(a-1))*B:=by calc _=((∑i∈S,f i)^a)^2:=by rw[ê,Ġ]
 _≤((S.card:O)^(a-1)*∑i∈S,f i^a)^2:=Ħ (EJ (Finset.sum_nonneg e) a) (yf S f a d e) 2
 _=(S.card:O)^(2*(a-1))*(∑i∈S,f i^a)^2:=by ring
 _≤(S.card:O)^(2*(a-1))*B:=Ê b (by positivity)
section
open Finset ĺ Ĕ
set_option maxHeartbeats 1200000 in
lemma bG (x k γ T Y:W)(p:2≤ x)(m:0<γ)(e:4*γ≤ x)(H:1≤ T)(o:T≤2*x)(U Q:Ą)(q h a:W→ W)[∀d,Φ (q d)](V R:W→ Ą)(f:∀d∈Q,d∣q d)(B:∀d∈Q,V d⊆U)(D:∀d∈Q,∀u∈V d,Ã u (q d))(n:∀u∈U,0<u)(N:∀u∈U,u≤ T)(M:∀u∈U,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ u)(z:∀d∈Q,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(g:∀d∈Q,0<d)(J:∀d∈Q,Ã (a d) d)(i:∀d∈Q,∀r∈R d,Ã r (q d))(δ:∀d∈Q,∀r∈R d,r≤ Y)(b:∀d∈Q,Y<d/d.gcd (h d))(α β:W→ W→ Λ)(K:∀d∈Q,∀r∈R d,‖α d r‖≤1)(F:∀d∈Q,∀s∈V d,‖β d s‖≤1):let L:=3^k*(4*γ+1);let S:=λ (d r:W)↦∑s∈V d,β d s*ž ((h d:Γ (q d))*(a d:Γ (q d))*(r:Γ (q d))⁻¹*(s:Γ (q d))⁻¹)
 (∑d∈Q,‖∑r∈R d,α d r*S d r‖)^(2*γ)≤((∑d∈Q,#(R d):W):O)^(2*(γ-1))*((#Q*(T^γ*2^L*(2^L)^(2*γ))+#U^(2*γ)*2^L:W):O)*(∑d∈Q,q d*#(R d):W):=by
 intro L S
 let w:=λ d (t:Ā γ)↦∏j,β d (t j)
 let E:=λ d↦xv (q d) (h d) (a d) γ (V d) (β d)
 let l:=λ d↦ţ (ŏ γ (V d)) (Ń (q d)) (w d)
 let c:=λ d↦xx (R d) (W2.phase (q d) (h d) (a d)) (E d)
 let P (d)(f:d∈Q)(t)(ζ:t∈ŏ γ (V d)):‖w d t‖≤1:=by dsimp only[w];rw[norm_prod];exact prod_le_one (λ _ _↦ã _) (λ j _↦F d f _ (Ĳ.1 ζ j))
 let y:(∑d∈Q,∑v:Γ (q d),‖c d v‖^2)≤((∑d∈Q,q d*#(R d):W):O):=by push_cast;apply Å;intro d ε;exact_mod_cast W2.xU (g d ε) (f d ε) (J d ε) (R d) (E d) (λ r _↦(yy ..).le) (i d ε) (δ d ε) (b d ε)
 let C:=W3.xX Q q l c (aO x k γ T p m e H o U Q q V f B D n N w P M z) y
 let Z:=∑d∈Q,∑r∈R d,‖S d r‖^γ
 let A:(Z:Λ)=∑d∈Q,∑u,l d u*c d u:=by dsimp only[Z];simp only[Fi];exact Á rfl λ d _↦xG (q d) (h d) (a d) γ (V d) (R d) (β d)
 rw[← A,DA,DD,DL (sum_nonneg λ _ _↦sum_nonneg λ _ _↦EJ (ã _) _)] at C
 let G:=yg (Q.sigma R) (λ v↦‖S v.1 v.2‖) γ m (λ _ _↦ã _) (by simpa only[a5,Z] using C)
 rw[a5,card_sigma] at G
 apply(Ħ (sum_nonneg λ _ _↦ã _) (Å ?_) _).trans
 · linarith
 ·intro d ε
  exact(ó (å ..) (Å λ r ζ↦by rw[æ];exact Gl (ã _) (K d ε r ζ)))
lemma bJ {Q:Ą}{R:W→ Ą}{q:W→ W}{E Y T M L l}{U:Ą}{Z}(k:1≤ l)(c:#Q≤ E)(e:∀d∈Q,#(R d)≤ Y)(g:∀d∈Q,q d≤ M*E)(hU:#U≤ T)(a:E≤ T^l)(h:Z^(2*l)≤((∑d∈Q,#(R d):W):O)^(2*(l-1))*((#Q*(T^l*2^L*(2^L)^(2*l))+#U^(2*l)*2^L:W):O)*(∑d∈Q,q d*#(R d):W)):(Y:O)*Z^(2*l)≤((M*(2^L*(2^L)^(2*l)+2^L)*(E*Y*T)^(2*l):W):O):=by
 let i:=calc _≤∑_d∈Q,Y:=Å e
  _≤_:=by simpa using ġ Y c
 let mR:=calc _≤∑_d∈Q,M*E*Y:=Å λ d f↦ö (g d f) (e d f)
  _≤_:=by simpa using ġ _ c
 let b:#Q*(T^l*2^L*(2^L)^(2*l))+#U^(2*l)*2^L≤ T^(2*l)*(2^L*(2^L)^(2*l)+2^L):=by calc _≤ T^l*(T^l*2^L*(2^L)^(2*l))+T^(2*l)*2^L:=AM (ġ _ (ó c a)) (ġ _ (As hU _))
   _=_:=by rw[two_mul l,ü];ring
 apply(Ê h (Ü _)).trans
 exact_mod_cast(calc _≤ Y*((E*Y)^(2*(l-1))*(T^(2*l)*(2^L*(2^L)^(2*l)+2^L))*(E*(M*E*Y))):=ï _ (ö (ö (As i _) b) mR)
  _=_:=by
   let j:2*l=2*(l-1)+2:=by omega
   rw[De (E*Y) T,j,ü (E*Y)]
   ring)
end
end V9
end ą
namespace Ď
open Real Filter ą
lemma yo (k)(a:20≤ k):600*(400*k^2+2)≤3^k:=by induction k,a using Au with
 | base=>norm_num
 | succ m hm ih=>rw[ğ 3];nlinarith
lemma yt (k s:W)(q:0<s)(C c:O)(r:0<C)(l:0<c):∀ᶠ t:W in bg,let x:=(t:O)^(600*s);let G:=(t:O)^s;let Y:=2*(t:O)^(297*s)
 C*Y^2*G*G^(1/4:O)<c*x/(Δ x)^k:=by
 let F:=4*C*((600*s:W):O)^k
 let m:0<F:=by positivity
 let g:=(((Gc (k:O) (by norm_num:(0:O)<1)).tendsto_div_nhds_zero).comp EG).eventually_lt_const (Ŋ l m)
 filter_upwards [g,ĝ 2] with t h u
 intro x G Y
 let b:1<(t:O):=mod_cast (show 1<t by omega)
 let o:1<x:=one_lt_pow₀ b (by positivity)
 let p:0<(Δ x)^k:=ħ (zy o) _
 let d:=by simpa using h
 let a:=(En (by positivity) m).1 d
 let f:(t:O)*((t:O)^(297*s))^2*G*G≤ x:=by dsimp[G,x];rw[← Ġ,← DY,← ü,← ü];apply DJ b.le;omega
 let i:=zU (DX b.le (n:=s)) (by norm_num:(1/4:O)≤1)
 rw[k1] at i
 apply(lt_div_iff₀ p).2
 let e:Δ x=((600*s:W):O)*Δ t:=zT ..
 rw[e,De ((600*s:W):O) (Δ (t:O)) k]
 calc
  _≤(Δ (t:O))^k*F*(((t:O)^(297*s))^2*G*G):=by apply(Ï (Ê i (show 0≤ C*Y^2*G by dsimp[Y,G];positivity)) (by positivity)).trans_eq;dsimp[F,Y,G];push_cast;ring
  _<c*(t:O)*(((t:O)^(297*s))^2*G*G):=Fw a (by dsimp[G];positivity)
  _≤ c*x:=by linarith only[Ê f l.le]
end Ď
namespace ą
open Real
lemma yH (z Y a:W)(f:3≤ z)(g:Y≤ z^a):Ť z Y≤2+(a:O):=by
 let d:1≤ Δ (z:O):=by
  apply(le_log_iff_exp_le (by positivity)).2
  let e:(3:O)≤ z:=mod_cast f
  exact exp_one_lt_d9.le.trans (by linarith)
 apply(uQ _ _ (by omega)).trans
 apply(Į (by linarith)).2
 by_cases h:(z-1)*Y=0
 ·rw[h]
  simp
  linarith[í (Ü (α:=O) a) (by linarith:0≤ Δ (z:O))]
 ·
  let b:=Ú (mod_cast AC h:0<(((z-1)*Y:W):O)) (mod_cast (by rw[ğ,ê (z^a)];exact ö (Ev ..) g):(((z-1)*Y:W):O)≤(z:O)^(a+1))
  rw[zT] at b
  push_cast at b ⊢
  linarith
end ą
namespace Ď
open Filter Real Finset Ĉ
def b6 (k Z Q w b:W):Prop:=∀ᶠ x:W in bg,let P:=(ŋ Ψ (Ø (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊));let S:=(ŋ (λ n↦Ð (ź n k)) (io x Q b k (P.sort (·≥·))));let v:=∏p∈P,(1-(k:O)/p)
 S⊆xs k Z x∧Ī k/(Δ x)^k≤ v∧((x:O)/Q)*(v/8)<(#S:O)
set_option maxHeartbeats 1400000 in
lemma yC:∃K:W,∀k≥ max 12 K,∀γ:W,∀Q w b:W,0< Q→2*k< w→(1000:O)*k≤ Δ w→(∀p:W,Ψ p→ w< p→ Ã Q p)→ b6 k γ Q w b→∀ᶠ N:W in bg,let t:W:=2^N;let x:W:=t^(600*k^100);let P:=(ŋ Ψ (Ø (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊));let S:=(ŋ (λ n↦Ð (ź n k)) (io x Q b k (P.sort (·≥·))));let E:=dp S k (t^(300*k^99)) (t^(600*k^96)) (t^(202*k^100))
 S⊆xs k γ x∧8*#E< #S:=by
 let ⟨C,hC,δ⟩:=lN;refine⟨max 20 (⌈256*C⌉₊+1),?_⟩;intro k ξ γ Q w b hQ hw cf β hlo;let u:=(ó (Do ..) ξ);let j:256*C≤(k:O):=(ó (Ŏ _) (by exact_mod_cast(show ⌈256*C⌉₊≤ k by omega)));let y:20≤ k:=by omega
 let Z:0< k:=by omega
 let υ:0<(k:O):=by exact_mod_cast Z
 let d:=600*k^100;let hd:0< d:=by positivity
 let jx:Tendsto (λ N:W↦2^N) bg bg:=GE (by decide);let jC:=(nj hd.ne':Tendsto (λ t:W↦t^d) bg bg).comp jx;let r:=((3:O)^k)⁻¹;let hr:0< r:=by positivity
 let si:=((Gd hr).comp EG).comp jC;let F:=(k:O)^2*(k:O)^(k^4)*(d:O)^k;let hF:0< F:=by dsimp[F];positivity
 let l:0< Ī k/(256*Q*F):=Ŋ (i3 _) (by positivity);let c:=(((Gc (k:O) (by norm_num:(0:O)<1)).tendsto_div_nhds_zero).comp (tendsto_natCast_atTop_atTop.comp jx)).eventually_lt_const l;let h3:4000*k^2+20≤3^k:=by have:=yo k y;omega
 filter_upwards [jC.eventually hlo,si.eventually_gt_atTop (w:O),c,ĝ 1] with N hS hzlarge c hN;let t:W:=2^N;let x:=t^d;let a:=t^(300*k^99);let V:=t^(600*k^96);let U:=t^(202*k^100);let D:=(t:O)^(60*k^100);let z:=(x:O)^r;intro _ _ P S E;let i:=P.sort (·≥·);let v:=ā k i;let L (p):p∈i↔p∈P:=Fv _;let B:=P.sort_nodup (·≥·);let am:=kd (jq P (·≥·)) B;let ρ:v=∏p∈P,(1-(k:O)/p):=by dsimp[v];rw[dM _ _ B];congr 1;ext p;exact Ba.trans (L p)
 change S⊆_∧_<_ at ⊢;let ⟨ο,α,ah⟩:=hS;refine⟨ο,?_⟩;change Ī k/(Δ x)^k≤∏p∈P,(1-(k:O)/p) at α;change((x:O)/Q)*((∏p∈P,(1-(k:O)/p))/8)<(#S:O) at ah;rw[← ρ] at α ah;let ζ:1< t:=Nat.one_lt_pow (by omega) (by decide);let ε:1<(t:O):=by exact_mod_cast ζ
 let hx:1<(x:O):=by exact_mod_cast Nat.one_lt_pow hd.ne' ζ
 let m:(1:O)≤ D:=DX ε.le;let dD:=zy ε;let iN:Δ (x:O)=(d:O)*Δ t:=by simp[x,zT]
 let et:Δ z=r*((d:O)*Δ t):=by rw[zL (by positivity),iN]
 let ω:Δ D=((60*k^100:W):O)*Δ t:=zT _ _;let hs:400*(k:O)^2+2≤ Δ D/Δ z:=by
  let G:(400*(k:O)^2+2)*10≤(3:O)^k:=by
   have:(4000:O)*(k:O)^2+20≤(3:O)^k:=by exact_mod_cast h3
   linarith
  let h:=Ï G (show 0≤(60:O)*(k:O)^100*Δ t by positivity);rw[ω,et,ÿ (by positivity)];dsimp[r,d];push_cast;field_simp;linarith
 let g:z≤(a:O):=by
  let τ:2*k≤3^k:=by nlinarith
  let o:(d:O)*r≤((300*k^99:W):O):=by
   dsimp[r];rw[← zh,Į (by positivity)];dsimp[d];push_cast;let σ:2*(k:O)≤(3:O)^k:=by exact_mod_cast τ
   linarith[Ê σ (show 0≤300*(k:O)^99 by positivity)]
  dsimp[z,x,a];push_cast;rw[← Ay (t:O) d,← Am (by positivity),← Ay];exact zU ε.le o
 let hzD:z≤ D:=by apply ó g;dsimp[a,D];push_cast;apply DJ ε.le;rw[show k^100=k^99*k by ring];linarith only[ï (k^99) (show 5≤ k by omega)]
 let f (p)(e:p∈i):Ψ p∧w< p∧(p:O)< z:=by let ⟨h,pr⟩:=Θ.1 ((L p).1 e);let ⟨hl,hu⟩:=Aw.1 h;exact⟨pr,by omega,Ţ.1 hu⟩
 let Y:=lM x Q b k w a V U u hw cf i am (λ p e↦⟨(f p e).1,(f p e).2.1,β _ (f p e).1 (f p e).2.1⟩) hQ (λ p pp e↦β p pp (DI (by exact_mod_cast(show (w:O)< a from ĩ hzlarge g)) e)) z D hzlarge (λ p e↦(f p e).2.2.le) g m hzD hs;let hE:E⊆dp (io x Q b k i) k a V U:=nY _ (ĭ _ _);let e:=δ k (by omega) N hN;let hv:=ő k i (λ p e↦by have:=(f p e).2.1;omega);let A:=((x:O)/Q)*v;let T:0< A:=jd (Ŋ (by positivity) (by positivity)) hv;let κ:(k:O)^2*(((x:O)/Q)*(2*v)*ą.W7.bY a V U)≤ A/128:=by
  let h:=Ê e (show 0≤2*A*(k:O)^2 by positivity);change _≤2*A*(k:O)^2*(C/(k:O)^3) at h;let μ:2*A*(k:O)^2*(C/(k:O)^3)≤ A/128:=by field_simp;linarith[í (í T.le (k9 (k:O))) (sub_nonneg.2 j)]
  dsimp[A] at h μ ⊢
  linarith
 let ψ:=by change(Δ (t:O))^(k:O)/(t:O)^(1:O)<_ at c;simpa using c
 let s:(t:O)*((t:O)^(202*k^100))^2*D*D≤ x:=by dsimp[D,x];push_cast;rw[← Ġ,← DY,← ü,← ü];apply DJ ε.le;omega
 let η:(k:O)^2*((U:O)^2*((k:O)^(k^4)*D*D^(1/4:O)))≤ A/256:=by
  let φ:=zU m (by norm_num:(1/4:O)≤1);rw[k1] at φ;let H:=(En (by positivity) (by positivity)).1 ψ;let ι:(Δ (x:O))^k>0:=ħ (zy hx) _;let J:256*(Q:O)*((k:O)^2*((U:O)^2*((k:O)^(k^4)*D*D^(1/4:O))))*(Δ (x:O))^k≤(x:O)*Ī k:=by
   rw[iN,De];dsimp[U];push_cast;dsimp[F] at H;let h1:=Ï H.le (show 0≤((t:O)^(202*k^100))^2*D*D by positivity);calc _≤256*Q*((k:O)^2*(((t:O)^(202*k^100))^2*((k:O)^(k^4)*D*D)))*((d:O)^k*(Δ (t:O))^k):=by gcongr
    _≤_:=by linarith only[h1,Ï s (show 0≤ Ī k from (i3 _).le)]
  let χ:0<(Q:O):=by exact_mod_cast hQ
  let ν:=(Į ι).1 α;let θ:=(ó J (Ê ν (show 0≤(x:O) by positivity)));rw[← ô (x:O) v] at θ;let xg:=oa θ ι;dsimp[A];rw[ÿ (by norm_num),div_mul_eq_mul_div,ÿ χ];linarith
 let M:=(ó (show (#E:O)≤_ by exact_mod_cast Þ hE) Y);rw[DG] at M;change(#E:O)≤(k:O)^2*(((x:O)/Q)*(2*v)*_)+_ at M;let q:8*(#E:O)< #S:=by dsimp[A] at κ η T;linarith only[κ,η,M,ah,T]
 exact_mod_cast q
open ą
set_option maxHeartbeats 1400000 in
lemma yE (B k γ:W)(hk:20≤ k)(hB:3≤ B)(g:Ā k)(hg:∀i,B≤ g i)(pg:∏i,g i=AU k)(L:∀n> k,n≡γ [MOD xz k]→(∀i:Fin k,g i∣n-i)∧∀p:W,Ψ p→ p≤ k→¬p∣(ź n k)):∀Q w b:W,0< Q→2*k< w→(1000:O)*k≤ Δ w→(∀p:W,Ψ p→ w< p→ Ã Q p)→ b6 k γ Q w b→∀ᶠ t:W in bg,let x:=t^(600*k^100);let P:=(ŋ Ψ (Ø (w+1) ⌈(x:O)^((3:O)^k)⁻¹⌉₊));let S:=(ŋ (λ n↦Ð (ź n k)) (io x Q b k (P.sort (·≥·))));let E:=S.filter λ n↦∃u:Ā k,(∀i:Fin k,u i∣(n-i)/g i)∧n< B*(∏j,u j)∧(∏j,u j)≤ n∧∃i,t^(303*k^100)< u i
 S⊆xs k γ x∧16*#E< #S:=by
 intro Q w b hQ hw δ hcop low;let ⟨C,hC,ο⟩:=aV;let s:=k^100;let a:=3^k;let r:=((3:O)^k)⁻¹;let hs:0< s:=by positivity
 let e:Tendsto (λ t:W↦t^(600*s)) bg bg:=nj (by positivity);let hr:0< r:=by positivity
 let l:=((Gd hr).comp EG).comp e;let F:=(k:O)^a*(k:O)*(k:O)^(k^4);let c:=Ī k/(256*Q);let Fc:0< F:=by positivity
 let cc:0< c:=Ŋ (i3 _) (by positivity);let A:=∑i,C*(g i)*(2+(a:O));let J:=(k:O)^a*A*2*(2+(a:O));let q:=(tendsto_log_atTop.comp l).eventually_gt_atTop (256*J);filter_upwards [e.eventually low,e.eventually_ge_atTop (2*k),l.eventually_gt_atTop (w:O),l.eventually_gt_atTop ((8*(univ.sup g):W):O),q,yt k s hs F c Fc cc,ĝ 2] with t ζ ε ξ zg q rem ψ;intro x P S E;let z:=(x:O)^r;let Z:=⌈z⌉₊;let G:=(t:O)^s;let Y:=2*t^(297*s);let y:=P.sort (·≥·);let v:=ā k y;let D:=(x:O)/Q*v;change _∧_∧_ at ζ;let ⟨β,α,hl⟩:=ζ;let N (p):p∈y↔p∈P:=Fv _;let U:=P.sort_nodup (·≥·);let eq:v=∏p∈P,(1-(k:O)/p):=by rw[show v=_ from dM k y U];congr 1;ext p;exact Ba.trans (N p)
 change Ī k/(Δ x)^k≤∏p∈P,(1-(k:O)/p) at α;change(x:O)/Q*((∏p∈P,(1-(k:O)/p))/8)<(#S:O) at hl;rw[← eq] at hl α;let θ (p)(h:p∈y):Ψ p∧w< p∧(p:O)< z:=by let ⟨hI,κ⟩:=Θ.1 ((N p).1 h);let ⟨h1,h2⟩:=Aw.1 hI;exact⟨κ,by omega,Ţ.1 h2⟩
 let hv:0< v:=ő k y (λ p h↦hw.trans (θ p h).2.1);let hD:0≤ D:=by positivity
 let T:1<(t:O):=mod_cast (show 1< t by omega)
 let υ:1< z:=by
  let w1:(1:O)< w:=mod_cast (show 1< w by omega)
  exact w1.trans ξ
 let φ:3≤ Z:=by let h:w< Z:=Ţ.2 ξ;omega
 let hG:1≤ G:=DX T.le;let X:Δ G=(s:O)*Δ t:=zT ..;let H:Δ z=r*((600*s:W):O)*Δ t:=by dsimp[z,x,s];push_cast;rw[zL (by positivity),zT];push_cast;ring
 let lz:=zy υ;let K:400*(k:O)^2+2≤ Δ G/Δ z:=by
  rw[ÿ lz,X,H];let μ:(600:O)*(400*k^2+2)≤(3:O)^k:=mod_cast yo k hk;let V:(600:O)*(400*k^2+2)*r≤1:=by dsimp[r];rw[← zh,div_le_one (by positivity)];exact μ
  push_cast
  linarith only[Ï (Ï V (Ü s)) (zy T).le]
 let zG:z≤ G:=(log_le_log_iff (by positivity) (by positivity)).1 (by
  let h:=(ÿ lz).1 K;linarith[í (k9 (k:O)) lz.le]);let hY:2*x/(t^(303*s)+1)≤ Y:=by
  apply Nat.div_le_of_le_mul;calc _=Y*t^(303*s):=by ring
   _≤_:=by linarith
 let Yx:Y≤ x:=calc _≤ t^(297*s+1):=by rw[DY];exact ġ _ ψ
  _≤_:=î (by omega) (by change 297*s+1≤600*s;omega);let σ:x≤ Z^a:=by
  let η:((x:O)^r)^(3^k:W)=x:=by rw[← Ay,← Am (by positivity)];simp[r]
  let h:=Ħ (le_of_lt (d2 (by positivity:0<(x:O)) _)) (Ŏ ((x:O)^r)) (3^k);rw[η] at h;exact_mod_cast h
 let χ (n)(h:n∈S):2*k≤ n∧Ð (ź n k)∧ă Z (ź n k)∧∀j:Fin k,g j∣n-j:=by let ⟨hi,hγ,hp⟩:=Θ.1 (β h);let kn:=ε.trans (à.1 hi).1.le;exact⟨kn,(Θ.1 h).2,λ p κ ν pd↦(Ţ.1 ν).not_ge (hp p κ pd),(L n (by omega) hγ).1⟩
 let R:=(k:O)^(k^4)*G*G^(1/4:O);let η:=aP x k w Q b B (t^(303*s)) Y g (by omega) hw δ y (kd (pairwise_sort P (·≥·)) U) (λ p h↦⟨(θ p h).1,(θ p h).2.1⟩) z G ξ (λ p h↦(θ p h).2.2) hG zG K hQ hcop hg pg S (ĭ ..) χ hY;let ρ (i:Fin k):0< g i∧8*g i≤ Z:=by let o:=ï 8 (le_sup (f:=g) (ë i));exact⟨by have:=hg i;omega,o.trans (Ţ.2 zg).le⟩
 let M:=ο k Z Y a g (2*D) R (by omega) φ (Yx.trans σ) ρ (by positivity) (by positivity);let ι:(#E:O)≤(k:O)^a*((A/Δ Z)*(2*D)*Ť Z Y+k*Y^2*R):=by
  rw[show A/Δ Z=∑i,C*(g i)*(2+(a:O))/Δ Z from sum_div ..];let ω (m d:W):(x:O)/(Q*m*d:W)*(2*ā k y)=2*D/d/m:=by push_cast;simp[zh,nC];ring
  simp_rw[ω] at η
  exact η.trans M
 let lZ:0< Δ (Z:O):=zy (mod_cast (show 1< Z by omega));let hJ:J/Δ (Z:O)≤1/256:=by rw[Į lZ];let hz':=Ú (DI ER υ) (Ŏ z);change 256*J< Δ z at q;linarith
 let main:(k:O)^a*((A/Δ Z)*(2*D)*Ť Z Y)≤ D/256:=by calc _≤(k:O)^a*((A/Δ Z)*(2*D)*(2+(a:O))):=by gcongr;exact yH _ _ _ φ (Yx.trans σ)
   _=(J/Δ Z)*D:=by dsimp[J];ring
   _≤_:=by linarith only[Ï hJ hD]
 let τ:(k:O)^a*(k*Y^2*R)≤ D/256:=by change F*(2*(t:O)^(297*s))^2*G*G^(1/4:O)< c*((t:O)^(600*s))/(Δ ((t:O)^(600*s)))^k at rem;let h:=Ê α (show 0≤((x:O)/Q)/256 by positivity);calc _=F*(2*(t:O)^(297*s))^2*G*G^(1/4:O):=by dsimp[F,Y,R];push_cast;ring
   _≤ c*(x:O)/(Δ (x:O))^k:=by simpa[x,s] using rem.le
   _=((x:O)/Q)/256*(Ī k/(Δ (x:O))^k):=by dsimp[c];ring
   _≤_:=h.trans_eq (by ring)
 refine⟨β,?_⟩;rw[DG] at ι;have:(16:O)*#E< #S:=by dsimp[D] at*;linarith
 exact_mod_cast this
end Ď
end
namespace Ď
open Real Filter Finset
noncomputable def Ķ (I:Ą)(h:Ξ)(i:W)(u:O):Λ:=∑n∈I,DC (Dl*((2*π*(h:O)*((i:O)-n)*u:O):Λ))
lemma cb (a b:O):‖DC (Dl*(a:Λ))-DC (Dl*(b:Λ))‖≤|a-b|:=by
 let c:DC (Dl*(a:Λ))-DC (Dl*(b:Λ))=DC (Dl*(b:Λ))*(DC (Dl*((a-b:O):Λ))-1):=by
  rw[mul_sub,← Complex.exp_add,Ŗ]
  push_cast
  ring_nf
 rw[c,æ,ê Dl (b:Λ),GF,Ĩ]
 exact Real.norm_exp_I_mul_ofReal_sub_one_le
lemma cC (I:Ą)(h:Ξ)(i:W)(u v:O):‖Ķ I h i u-Ķ I h i v‖≤ (∑n∈I,|2*π*(h:O)*((i:O)-n)|)* |u-v|:=by rw[Ķ,Ķ,← Bt,ģ];refine(ó (å ..) (Å λ n _=>?_));simpa[← mul_sub,ni] using cb (2*π*(h:O)*((i:O)-n)*u) (2*π*(h:O)*((i:O)-n)*v)
lemma cD (I:Ą)(q:W)[Φ q](h:Ξ)(i:W):ž ((h:Γ q)*(i:Γ q))*(∑n∈I,ž (-((h:Γ q)*(n:Γ q))))=Ķ I h i (q:O)⁻¹:=by
 rw[Ķ,Ë]
 refine Á rfl λ n _↦?_
 rw[← Di]
 let a:(h:Γ q)*(i:Γ q)+ -((h:Γ q)*(n:Γ q))=((h*((i:Ξ)-n):Ξ):Γ q):=by push_cast;ring
 rw[a,BH]
 congr 1
 push_cast
 ring
lemma cH (I)(h)(i)(u):‖Ķ I h i u‖≤ #I:=by unfold Ķ;apply(å ..).trans_eq;simp only[ê Dl,GF,ò,ì,Ŗ]
lemma cI (I)(h)(i N)(u:W→ O)(v:W→ Λ)(g:Antitone u)(b:∀n,0≤ u n)(B)(q:0≤ B)(a:∀j≤ N+1,‖∑n∈Æ j,v n‖≤ B):‖∑n∈Æ (N+1),(u n:Λ)*Ķ I h i (u n)*v n‖≤ B*(u 0*#I+(u 0)^2*∑n∈I,|2*π*(h:O)*((i:O)-n)|):=by
 let F:=Ķ I h i
 let L:=∑n∈I,|2*π*(h:O)*((i:O)-n)|
 let w:=λ j=>(u j:Λ)*F (u j)
 let m:0≤ L:=sum_nonneg λ _ _=>abs_nonneg _
 let f (n):‖w n‖≤ u n*#I:=by rw[æ,DA,DD,DL (b n)];exact Ê (cH ..) (b n)
 let d (n):‖w (n+1)-w n‖≤(u n-u (n+1))*(#I+u 0*L):=by
  let k:=g (EO n)
  let l:=cC I h i (u n) (u (n+1))
  rw[DL (sub_nonneg.2 k),norm_sub_rev] at l
  let p:w (n+1)-w n=(u (n+1):Λ)*(F (u (n+1))-F (u n))+((u (n+1):Λ)-(u n:Λ))*F (u n):=by ring
  rw[p]
  apply(nw ..).trans
  rw[æ,æ,← Complex.ofReal_sub,DA,DA,DD,DD,DL (b _),abs_of_nonpos (sub_nonpos.2 k)]
  dsimp[F,L] at*
  linarith only[(Dn (g (yP (n+1))) l (ã _) (b 0)),(Ê (cH I h i (u n)) (sub_nonneg.2 k))]
 let G:=λ j↦∑n∈Æ j,v n
 let ab:=sum_range_by_parts w v (N+1)
 change ‖∑n∈Æ (N+1),w n*v n‖≤_
 simp[DQ] at ab
 rw[ab]
 apply(EC ..).trans
 change ‖w N*G (N+1)‖+ ‖∑j∈Æ N,(w (j+1)-w j)*G (j+1)‖≤_
 let e (j)(hj:j∈Æ N):‖(w (j+1)-w j)*G (j+1)‖≤ (u j-u (j+1))*(#I+u 0*L)*B:=by rw[æ];exact Dn (d j) (a _ (by have:=è.1 hj;omega)) (ã _) (í (sub_nonneg.2 (g (EO _))) (add_nonneg (Ü _) (í (b 0) m)))
 rw[æ]
 apply(û (Dn (f N) (a _ ī) (ã _) (í (b _) (Ü _))) (ó (å ..) (Å e))).trans
 rw[← ģ,← ģ,sum_range_sub']
 change u N*#I*B+(u 0-u N)*(#I+u 0*L)*B≤ B*(u 0*#I+(u 0)^2*L)
 linarith only[í (í (í (b N) (b 0)) m) q]
end Ď
namespace ą
section
open Finset
lemma cJ (p N K:W)[Φ p](A:Ξ)(u:Γ p→ Λ)(c:À (Γ p))(g:∀v∈c,u v=0)(i:∀v∉c,‖u v‖=1)(f:Ξ→ Λ)(w:∀x,‖f x‖≤1)(H:O)(G:0≤ H)(j:∀a<K,∀b<K,a≠b→∀L:Ξ,∀m≤ N,‖∑x∈Ø L (L+m),f (x+(a:Ξ)*p)*conj (f (x+(b:Ξ)*p))‖≤ H):(K:O)^2* ‖∑x∈Ø A (A+N),u (x:Γ p)*f x‖^2≤(N+K*p:W)*(K*N+(K:O)^2*(H+#c*((N:O)/p+1))):=by
 let J:=Ø A (A+N);let I:=Ø (A-(K:Ξ)*p) (A+N);let z:=λ x:Ξ↦u (x:Γ p)*f x;let F:=λ (a:W)(x:Ξ)↦if x+(a:Ξ)*p∈J then z (x+(a:Ξ)*p) else 0;let C:=H+#c*((N:O)/p+1);let B (x):‖z x‖≤1:=by
  rw[æ];by_cases h:(x:Γ p)∈c
  ·simp[g _ h]
  ·rw[i _ h,Ĩ];exact w x
 let n (a b:W)(s:a<K)(ε:b<K):‖∑x∈I,F a x*conj (F b x)‖≤(if b=a then (N:O) else 0)+C:=by
  let l:=max (A-(a:Ξ)*p) (A-(b:Ξ)*p);let r:=min (A+N-(a:Ξ)*p) (A+N-(b:Ξ)*p);let m:=(r-l).toNat;let T:=Ø l (l+m);let D (a:W) (s:a<K):(a:Ξ)*p≤(K:Ξ)*p:=Ï (mod_cast s.le) (by positivity);let y:m≤ N:=by omega
  let d (x:Ξ):x∈T↔x∈I∧x+(a:Ξ)*p∈J∧x+(b:Ξ)*p∈J:=by
   let M:=D a s;let E:0≤(a:Ξ)*p:=by positivity
   simp[T,I,J,Aw,m,l,r];omega
  let o:=λ (x:Ξ)↦z (x+(a:Ξ)*p)*conj (z (x+(b:Ξ)*p));let t:∑x∈I,F a x*conj (F b x)=∑x∈T,o x:=by
   let e:T=(ŋ (λ x:Ξ↦x+(a:Ξ)*p∈J∧x+(b:Ξ)*p∈J) I):=by ext x;simp[Θ,d]
   rw[e,ð];apply Á rfl;intro x _;by_cases h:x+(a:Ξ)*p∈J<;>by_cases k:x+(b:Ξ)*p∈J<;>simp[F,o,h,k]
  rw[t];by_cases eq:b=a
  ·rw[Õ eq];apply(å ..).trans;calc _≤∑_∈T,(1:O):=Å λ x _↦by rw[æ,EI];exact DT (B _) (ã _) (B _)
    _≤_:=by simpa[T,Int.card_Ico] using (show (m:O)≤ N+C by exact le_add_of_le_of_nonneg (mod_cast y) (by positivity))
  ·rw[Ý eq,Dt];apply(bl p u c g i f w T a b).trans;apply û (j a s b ε (Ne.symm eq) l m y);exact(ó (bA p m l c) (by gcongr))
 apply(ó (aW z A N K p) (Ê _ (by positivity)));calc _≤∑a∈Æ K,∑b∈Æ K,((if b=a then (N:O) else 0)+C):=Å λ a s↦Å λ b ε↦n a b (è.1 s) (è.1 ε)
  _=_:=by simp only[ł,sum_ite_eq',ò,card_range,ì];rw[Á rfl (λ a s↦by rw[Õ s])];simp[C];ring
end
namespace V9
open Finset Real
lemma cK (x k ε E Y T M g h:W)(C:2≤ x)(z:1≤ ε)(n:4*ε≤ x)(H:1≤ T)(B:T≤2*x)(w:0<M)(y:0<g)(A:0<h)(a:E≤ T^ε)(U Q:Ą)(R V:W→ Ą)(i:W→ W)(t:Q⊆Ä 1 E)(hU:U⊆Ä 1 T)(v:∀d∈Q,R d⊆Ä 1 Y)(hV:∀d∈Q,V d⊆U)(c:∀s∈U,ą.ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)(b:∀d∈Q,ą.ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(e:∀d∈Q,Ã (i d) d)(o:∀d∈Q,∀r∈R d,Ã r (M*g*d))(m:∀d∈Q,∀s∈V d,Ã s (M*g*d))(f:∀d∈Q,(Y+1)*h≤ d)(α Z:W→ W→ Λ)(G:∀d∈Q,∀r∈R d,‖α d r‖≤1)(D:∀d∈Q,∀s∈V d,‖Z d s‖≤1):
 let L:=3^k*(4*ε+1);let q:=λ d↦M*g*max 1 d
 haveI:∀d,Φ (q d):=λ d↦⟨(Î (Î w y) (Do 1 d)).ne'⟩;let S:=∑d∈Q,‖∑r∈R d,α d r*∑s∈V d,Z d s*ž ((h:Γ (q d))*(i d:Γ (q d))*(r:Γ (q d))⁻¹*(s:Γ (q d))⁻¹)‖
 (Y:O)*S^(2*ε)≤((M*g*(2^L*(2^L)^(2*ε)+2^L)*(E*Y*T)^(2*ε):W):O):=by
 intro L q S
 let u (d:W):Φ (q d):=⟨(Î (Î w y) (Do 1 d)).ne'⟩
 let p (d)(l:d∈Q):q d=M*g*d:=by dsimp[q];rw[nM (É.1 (t l)).1]
 have card {F:Ą}{j:W}(sub:F⊆Ä 1 j):#F≤ j:=by simpa using Þ sub
 apply bJ z (card t) (λ d l↦card (v d l)) (q:=q) (M:=M*g) (λ d l↦(p d l).le.trans (ï _ (É.1 (t l)).2)) (card hU) a (bG x k ε T Y C z n H B U Q q (λ _↦h) i V R (λ d l↦p d l▸Ň _ _) hV (λ d l s ζ↦p d l▸m d l s ζ) (λ s ζ↦(É.1 (hU ζ)).1) (λ s ζ↦(É.1 (hU ζ)).2) c b (λ d l↦(É.1 (t l)).1) e (λ d l r η↦p d l▸o d l r η) (λ d l r η↦(É.1 (v d l η)).2) (λ d l↦(Ĭ (Nat.gcd_pos_of_pos_right _ A)).2 (ó (ï _ (Az A (Fb d h))) (f d l))) α Z G D)
end V9
namespace ĉ
open Finset Real
structure ė where
 p:W
 pos:0<p
 coeff:Γ p
 a0:Γ p
def cL (p:W)(s:ú (Ξ×Ξ)):ú (Γ p×Γ p):=s.map λ t↦((t.1:Γ p),(t.2:Γ p))
noncomputable def ė.valAt (v:ė)(s:ú (Ξ×Ξ))(x:Γ v.p):Λ:=haveI:Φ v.p:=⟨v.pos.ne'⟩
 dk (λ y↦if y=v.a0 then 0 else ž (v.coeff*(y-v.a0)⁻¹)) (cL v.p s) x
noncomputable def ř (t:ė)(s:ú (Ξ×Ξ))(x:Ξ):ú ė→ Λ
 | []=>t.valAt s x
 | v::vs=>v.valAt s x*ř t s x vs
lemma cO (t)(s:ú (Ξ×Ξ))(a b x)(vs):ř t ((a,b)::s) x vs=ř t s (x+a) vs*conj (ř t s (x+b) vs):=by induction vs with
 | nil=>simp[ř,ė.valAt,cL,dk]
 | cons v vs ih=>simp[ř,ih,za];change(_*_)*( _*_)=(_*_)*(_*_);simp[ė.valAt,cL];ring
lemma cP (t)(s:ú (Ξ×Ξ))(x)(vs):‖ř t s x vs‖≤1:=by
 let h (v:ė):‖v.valAt s x‖≤1:=by let:Φ v.p:=⟨v.pos.ne'⟩;dsimp[ė.valAt];rw[uX];split<;>simp
 induction vs with
 | nil=>exact h t
 | cons v vs ih=>exact(æ ..).le.trans (DT (h v) (ã _) ih)
noncomputable def J5 (N K q:W):ć→ W→ O
 | [],j=>((N/q:W):O)*(((2*2^j-1:W):O)*sqrt q+2^j)+q
 | p::ps,j=>sqrt (((N+K*p:W):O)*(K*N+(K:O)^2*(J5 N K q ps (j+1)+2^j*((N:O)/p+1))))/K
lemma cW (N K q j:W)(a:ć):0≤ J5 N K q a j:=by cases a<;>simp only[J5]<;>positivity
lemma cX (f:Ξ→ Λ)(A:Ξ)(m:W):∑x∈Ø A (A+m),f x=∑j∈Æ m,f (A+j):=by symm;apply sum_bij' (λ (j:W) _↦A+(j:Ξ)) (λ x _↦(x-A).toNat);all_goals grind
lemma da (t:ė)(h:t.p.Prime)(j:t.coeff≠0)(N K:W)(o:0<K)(kq:K≤ t.p)(vs:ú ė)(i:∀v∈vs,(v.p:Γ t.p)≠0)(s:ú (Ξ×Ξ))(g:∀v∈cL t.p s,v.1≠v.2)(k:2^(Ñ s+Ñ vs)<t.p)(A:Ξ)(m:W)(r:m≤ N):‖∑x∈Ø A (A+m),ř t s x vs‖≤ J5 N K t.p (vs.map ė.p) (Ñ s):=by
 let:Í t.p.Prime:=⟨h⟩
 let:Φ t.p:=⟨t.pos.ne'⟩
 induction vs generalizing s A m with
 | nil=>
  rw[cX];let f:=bF j (a0:=t.a0) (cL t.p s) g (by simpa[cL] using k) (A:Γ t.p) m;simp only[ř,ė.valAt,Int.cast_add,Gm];apply f.trans;simp only[cL,Fj,List.map_nil,J5];gcongr;exact(AH _ t.pos).le
 | cons v vs ih=>
  let:Φ v.p:=⟨v.pos.ne'⟩;let y:=vs.map ė.p;let B:=J5 N K t.p y (Ñ s+1);let q:0≤ B:=cW ..;let c:=bp v.a0 (cL v.p s);let bc:=by simpa[c,cL] using mr v.a0 (cL v.p s)
  let u:∀x∈c,v.valAt s x=0:=by intro x ε;simp[ė.valAt,uX,Õ ε,c] at*
  let z:∀x∉c,‖v.valAt s x‖=1:=by intro x ε;simp[ė.valAt,uX,Ý ε,c] at*
  let l:=ą.cJ v.p m K A (v.valAt s) c u z (λ x↦ř t s x vs) (λ x↦cP ..) B q (by
   intro a γ b α ne L n β;let w:=((a:Ξ)*v.p,(b:Ξ)*v.p);let d:(w.1:Γ t.p)≠(w.2:Γ t.p):=by dsimp[w];push_cast;intro e;let C:=mul_right_cancel₀ (i v zr) e;apply ne;simpa[EK,ĳ (γ.trans_le kq),ĳ (α.trans_le kq)] using C
   let go:=ih (λ p ζ↦i _ (Ĝ _ ζ)) (w::s) (by simpa[cL] using eB d g) (by convert k using 2;simp only[Eo];omega) L n (ó β r);simpa only[w,Eo,cO] using go);change ‖∑x∈Ø A (A+m),v.valAt s x*ř t s x vs‖≤_;simp only[List.map_cons,J5];apply(ÿ (mod_cast o:(0:O)<K)).2;apply k0;rw[De,ê (_^2)];apply l.trans;gcongr;exact_mod_cast bc
lemma dc (t:ė)(a:t.p.Prime)(e:t.coeff≠0)(N K:W)(d:0<K)(kq:K≤ t.p)(vs:ú ė)(b:∀v∈vs,(v.p:Γ t.p)≠0)(c:2^(Ñ vs)<t.p)(A:Ξ):‖∑x∈Ø A (A+N),ř t [] x vs‖≤ J5 N K t.p (vs.map ė.p) 0:=da t a e N K d kq vs b [] (by simp[cL]) (by simpa using c) A N ī
end ĉ
end ą
namespace ē
open Finset Real
lemma dt (q H)[Φ q](A B)(m n):∑h∈(ŋ (λ h:Γ q↦H<(ż h).natAbs) univ),‖ď A m h‖* ‖ď B n h‖≤(q:O)^2/(H+1):=by
 let D:=λ h:Γ q↦(ż h).natAbs
 let S:=(ŋ (λ h↦H<D h) univ)
 let T:=Ioo H (q/2+1)
 let a:∀h∈S,D h∈T:=by intro h i;exact mem_Ioo.2 ⟨(Θ.1 i).2,ES (EZ h)⟩
 let c:=(q:O)^2/4
 let b (h:Γ q)(hs:h∈S):‖ď A m h‖* ‖ď B n h‖≤ c*((D h:O)^2)⁻¹:=by
  let f:=(Θ.1 hs).2
  let e:h≠0:=by rintro rfl;simp[D] at f
  apply(Dn (tA _ _ e) (tA _ _ e) (ã _) (by positivity)).trans_eq
  ring
 apply(Å b).trans
 rw[← Gz a (λ d↦c*((d:O)^2)⁻¹)]
 calc
  _≤∑d∈T,2*(c*((d:O)^2)⁻¹):=by apply Å;intro d j;rw[ò,ì];apply Ï _ (by positivity);exact_mod_cast(ó (Þ (λ h g↦Θ.2 ⟨ë _,(Θ.1 g).2⟩)) (gL (by grind)))
  _=(2*c)*∑d∈T,((d:O)^2)⁻¹:=by simp[← ô,Ë]
  _≤(2*c)*(2/(H+1)):=Ê (ET H _) (by positivity)
  _=_:=by ring
end ē
namespace ą
namespace V9
open Real
lemma dz (k p:W)(X Y Z D C:O)(j:2≤ k)(o:0<p)(c:p≤ k^100)(h:1≤ X)(l:X^(1/(k:O)^100)≤ Y)(i:0≤ D)(g:1≤ C)(b:Y*Z^(2*p)≤ C*D^(2*p))(m:0≤ Z):X^(1/(k:O)^201)*Z≤ C*D:=by
 let kp:(0:O)<k:=mod_cast (by omega:0<k)
 let f:(2:O)≤ k:=mod_cast j
 let e:(p:O)≤(k:O)^100:=mod_cast c
 let d:(k:O)^201=(k:O)^100*(k:O)^100*k:=by ring
 let a:(1/(k:O)^201)*((2*p:W):O)≤1/(k:O)^100:=by rw[d];push_cast;field_simp;linarith only[e,Ê f (EJ kp.le 100)]
 let exp:=(ó (zU h a) l)
 rw[nN (ó zero_le_one h)] at exp
 apply le_of_pow_le_pow_left₀ (n:=2*p) (by omega) (í (ó zero_le_one g) i)
 rw[De,De]
 apply(ó (Ï exp (EJ m _)) b).trans
 exact Ï (by simpa using DJ g (show 1≤2*p by omega)) (EJ i _)
end V9
namespace ċ
open Finset ē
lemma dA (q:W)[Φ q](L m s:W)(d:s<q)(e:L+m<q):(∑h:Γ q,ď (L:Ξ) m h*ž (h*(s:Γ q)))=if s∈Â L (L+m) then (q:Λ) else 0:=by
 let a (n:Ξ) (hn:n∈Â (L:Ξ) (L+m)):(∑h:Γ q,ž (h*((s:Γ q)-(n:Γ q))))=if n=(s:Ξ) then (q:Λ) else 0:=by
  rw[Ĕ.gF]
  let c:=à.1 hn
  let b:(s:Γ q)-(n:Γ q)=0↔n=(s:Ξ):=by rw[Ex,← Gm s,GD,Int.ModEq];rw[Int.emod_eq_of_lt (by grind) (mod_cast d),Int.emod_eq_of_lt (by omega) (by omega)];exact eq_comm
  simp[b]
 simp[ď,ģ]
 rw[ç]
 simp_rw[← Di,show∀(h:Γ q)(n:Ξ),-(h*(n:Γ q))+h*s=h*((s:Γ q)-n) by intros;ring]
 rw[Á rfl a]
 simp[à,show ((s:Ξ)≤(L:Ξ)+(m:Ξ))↔s≤ L+m by omega]
lemma dB (q:W)[Φ q](D:Ą)(R V:W→ Ą)(f:W→ W→ W→ Λ)(L m:W→ W→ W)(B:O)(g:W→ W→ W)(t:∀d∈D,∀s∈V d,g d s<q)(o:∀d∈D,∀r∈R d,L d r+m d r<q)(j:∀(α Z:W→ W→ Λ),(∀d∈D,∀r∈R d,‖α d r‖≤1)→(∀d∈D,∀s∈V d,‖Z d s‖≤1)→∑d∈D,‖∑r∈R d,α d r*∑s∈V d,Z d s*f d r s‖≤ B):∑d∈D,‖∑r∈R d,∑s∈(ŋ (λ s↦g d s∈Â (L d r) (L d r+m d r)) (V d)),f d r s‖≤(1+Δ q)*B:=by
 let A:=λ (d r:W) (h:Γ q)↦ď (L d r:Ξ) (m d r) h;let c:=λ h↦if h=0 then (q:O) else ś q h;let v:=a2 q;let i (h:Γ q):0<c h:=by
  dsimp[c,ś]
  split_ifs with e
  · positivity
  · let u:=Int.natAbs_pos.2 (mt (k8 h).1 e)
    positivity
 have cap d (b:d∈D) r (p:r∈R d) h:‖A d r h‖≤ c h:=by
  dsimp[c,A]
  split_ifs with e
  · exact(ó (tB _ _ _) (by exact_mod_cast(show m d r≤ q by have:=o d b r p;omega)))
  · exact tA _ _ e
 let F:=λ h d↦∑r∈R d,A d r h*∑s∈V d,ž (h*(g d s:Γ q))*f d r s;let l (h):∑d∈D,‖F h d‖≤ c h*B:=by
  apply(ó _ (Ê (j (λ d r↦A d r h/(c h:Λ)) (λ d s↦ž (h*(g d s:Γ q))) (λ d b r p↦by rw[norm_div,DA,DD,ED (i h),div_le_one (i h)];exact cap d b r p h) (by simp)) (i h).le));rw[Ë];apply Å;intro d _;conv_rhs=>lhs;rw[← ED (i h),← DD,← DA]
  rw[← æ,Ë];apply yQ;congr 1;apply Á rfl;intro r _;field_simp[show (c h:Λ)≠0 by exact_mod_cast(i h).ne']
 have expand d (b:d∈D):(q:Λ)*(∑r∈R d,∑s∈(ŋ (λ s↦g d s∈Â (L d r) (L d r+m d r)) (V d)),f d r s)=∑h,F h d:=by dsimp[F,A];rw[ç,Ë];apply Á rfl;intro r p;simp only[ð,Ë];rw[ç];apply Á rfl;intro s x;simp only[← ô,← ģ,dA q _ _ _ (t d b s x) (o d b r p)];split<;>simp_all
 let k:∑h,c h≤ q*(1+Δ q):=by
  let w:=vv q
  simp only[c]
  calc
   _≤∑h:Γ q,((if h=0 then (q:O) else 0)+ś q h):=by apply Å;intro h _;split_ifs<;>simp_all[ś]
   _≤_:=by rw[ł,sum_ite_eq'];simp;linarith
 apply nQ (a:=(q:O)) _ (by positivity);rw[Ë];calc
  _≤∑d∈D,∑h,‖F h d‖:=by apply Å;intro d b;rw[← EB (n:=q),← æ,expand d b];exact å ..
  _≤_:=by rw[ç];apply(Å (λ h _↦l h)).trans;rw[← ģ,← ô];exact Ï k (ó (sum_nonneg (λ _ _↦ã _)) (j (λ _ _↦0) (λ _ _↦0) (by simp) (by simp)))
lemma dE (q)[Φ q](D)(R V:W→ Ą)(a:W→ W→ W→ Λ)(L m:W→ W→ W)(B)(e:∀d∈D,∀s∈V d,s<q)(c:∀d∈D,∀r∈R d,L d r+m d r<q)(b:∀(α Z:W→ W→ Λ),(∀d∈D,∀r∈R d,‖α d r‖≤1)→(∀d∈D,∀s∈V d,‖Z d s‖≤1)→∑d∈D,‖∑r∈R d,α d r*∑s∈V d,Z d s*a d r s‖≤ B):∑d∈D,‖∑r∈R d,∑s∈(ŋ (λ s↦s∈Â (L d r) (L d r+m d r)) (V d)),a d r s‖≤(1+Δ q)*B:=dB q D R V a L m B (λ _ s↦s) e c b
end ċ
end ą
namespace Ď
open Finset OMA.R_Erdos387_erdos_387_R1
def Ŭ (B k n:W)(g u:Ā k):Prop:=(∀i:Fin k,u i∣(n-i)/g i)∧n<B*(∏i,u i)∧(∏i,u i)≤ n
end Ď
namespace ą
namespace ĉ
open Real
lemma dF (N K q j:W)(b:ć)(r:0<K)(Z:O)(n:0<Z)(i:Z≤1)(t:∀p∈b,K*p≤ N)(f:1≤(K:O)*Z^(2^(Ñ b):W))(k:∀p∈b,(2:O)^(j+Ñ b)*((N:O)/p+1)≤ N*Z^(2^(Ñ b):W))(a:J5 N K q [] (j+Ñ b)≤4*N*Z^(2^(Ñ b):W)):J5 N K q b j≤4*N*Z:=by induction b generalizing j Z with
 | nil=>simpa using a
 | cons p b ih=>
  let exp:2^(Ñ (p::b))=2*(2^(Ñ b)):=by simp[ğ,ñ]
  let l:j+Ñ (p::b)=(j+1)+Ñ b:=by simp;omega
  let e:Z^(2^(Ñ (p::b)):W)=(Z^2)^(2^(Ñ b):W):=by rw[exp,Ġ]
  let o:Z^2≤1:=pow_le_one₀ n.le i
  let c:Z^(2^(Ñ (p::b)):W)≤ Z^2:=by rw[e];simpa using Fp (k9 Z) o (show 1≤2^(Ñ b) from l1 _ _ (by decide))
  let h:=ih (j+1) (Z^2) (sq_pos_of_pos n) o (λ z u↦t _ (by simp[u])) (e ▸ f) (λ z u↦by simpa[← l,← e] using k z (Ĝ _ u)) (by simpa[← l,← e] using a)
  let s:((N+K*p:W):O)≤2*(N:O):=by exact_mod_cast(show N+K*p≤2*N by have:=t p zr;omega)
  let bd:=(ó (Ï (DJ (by norm_num:(1:O)≤2) (Fr j _)) (by positivity)) (ó (k p zr) (Ê c (Ü _))))
  rw[J5]
  apply(Į (mod_cast r:(0:O)<K)).2
  apply(sqrt_le_left (by positivity)).2
  let d:=Ê (ó f (Ê c (Ü _))) (show 0≤(K:O)*N by positivity)
  let m:=û (show (K:O)*N≤(K:O)^2*N*Z^2 by linarith only[d]) (Ê (û h bd) (k9 (K:O)))
  apply(Dn s m (add_nonneg (by positivity) (í (k9 _) (add_nonneg (cW ..) (by positivity)))) (by positivity)).trans
  linarith only[í (í (k9 (K:O)) (k9 (N:O))) (k9 Z)]
end ĉ
section
open Finset
lemma dG (n z R:W)(g:0<n)(s:0<R):let P:=(ŋ (·<z) (Ò n));let prod:=λ J:Ą↦∏p∈J,p;let a:=λ J:Ą↦(-1:Ξ)^#J
 (dQ R 1 n z).1+(dQ R 1 n z).2=(∑J∈l0 P,if prod J≤ R then a J else 0) -∑p∈P,bv (n/p) p*∑J∈(l0 (ŋ (p< ·) P)),if prod J≤ R∧R<p*prod J then a J else 0:=by
 intro P prod a;rw[aL R 1 n z g];let c (p:W):p∈P↔Ψ p∧p∣n∧p<z:=by simp[P,þ,g.ne',ny]
 by_cases empty:P= ∅
 ·let e:ă z n:=λ p y ζ ε↦by grind
  simp[bv,e,empty,prod,a,s.ne']
 ·let d:=nonempty_iff_ne_empty.2 empty;let p:=ń n;let ⟨v,α⟩:=d;let ⟨vp,vd,vz⟩:=(c _).1 α;let t:n≠1:=by rintro rfl;exact vp.not_dvd_one vd
  let i:Ψ p:=BQ t;let k:p∣n:=AD n;let q:p<z:=(l2 vp.two_le vd).trans_lt vz;let o:=(c _).2 ⟨i,k,q⟩;let w:¬ă z n:=λ h↦h _ i q k;let j:bv (n/p) p=1:=by simp[bv,(uV g i k).2 rfl]
  let Q:=Ź P p;let x:(ŋ (p< ·) P)=Q:=by
   ext v;simp only[Q,Θ,AJ];constructor
   ·grind
   ·rintro⟨ne,h⟩;obtain⟨vp,vd,_⟩:=(c _).1 h;exact⟨h,lt_of_le_of_ne (l2 vp.two_le vd) ne.symm⟩
  rw[Bx p (λ b l ne↦by obtain⟨bp,bd,_⟩:=(c _).1 l;simp[bv,uV g bp bd,show b≠ń n from ne]) (λ h↦(h o).elim),j,Ĩ,x];have f:insert p Q=P:=insert_erase o;have r:p∉Q:=notMem_erase _ _;conv_rhs=>lhs;rw[← f,sum_powerset_insert r]
  rw[← ł,← Bt];simp only[bv,Ý w];symm;apply FA;intro J β;have m:p∉J:=λ h↦r (mem_powerset.1 β h);have u:prod J≤ p*prod J:=Gh _ i.pos;simp only[prod,a,AY m,card_insert_of_notMem m,ğ,mul_neg,Ŗ] at*;split_ifs<;>omega
end
namespace ĉ
open Real Finset
lemma dH (t:ė)(f:t.p.Prime)(C:t.coeff≠0)(N K H:W)(m:0 < H)(r:H ≤ K)(kq:K ≤ t.p)(vs:ú ė)(k:∀v∈vs,(v.p:Γ t.p)≠0)(d:∀v∈vs,K*v.p ≤ N)(e:∀v∈vs,2*2^(Ñ vs)*H ≤ v.p)(a:4*(2:O)^(Ñ vs)*H ≤ sqrt t.p)(b:H*t.p ≤ N)(A:Ξ):‖∑x∈Ø A (A+N),ř t [] x vs‖≤ 4*N*((H:O)^(-(1/(2:O)^(Ñ vs)))):=by
 let J:=Ñ vs
 let ρ:=(H:O)^(-(1/(2:O)^J))
 let h:(0:O)<H:=mod_cast m
 let u:(1:O)≤ H:=mod_cast m
 let B:(0:O)<t.p:=mod_cast t.pos
 let o:=m.trans_le r
 let F:0<ρ:=d2 h _
 let n:ρ≤1:=rpow_le_one_of_one_le_of_nonpos u (neg_nonpos.2 (by positivity))
 let l:ρ^(2^J:W)=(H:O)⁻¹:=by rw[← nN h.le];push_cast;rw[show -(1/(2:O)^J)*2^J=-1 by field_simp,rpow_neg_one]
 let q:(2:O)^J<t.p:=by
  let z:sqrt t.p≤ t.p:=Real.sqrt_le_self_iff.2 (Or.inr (mod_cast t.pos))
  let w:=Ê u (show 0≤4*(2:O)^J by positivity)
  let pos:(0:O)<2^J:=by positivity
  change 4*(2:O)^J*H ≤ sqrt t.p at a
  linarith
 apply(dc t f C N K o kq vs k (mod_cast q) A).trans
 apply dF _ _ _ _ _ o ρ F n
 ·simpa using d
 ·rw[Fj]
  change 1≤(K:O)*ρ^(2^J:W)
  rw[l,← zh,ÿ h,Ĩ]
  exact_mod_cast r
 ·intro p ε
  obtain⟨v,β,rfl⟩:=List.mem_map.1 ε
  have vp:(0:O)<v.p:=mod_cast v.pos
  have s:=(ó (Gh _ o) (d v β))
  have y:2*(2:O)^J*H≤ v.p:=mod_cast e v β
  have D:1≤(N:O)/v.p:=(ÿ vp).2 (by simp_all)
  simp[Fj,Dt]
  change 2^J*((N:O)/v.p+1)≤ N*ρ^(2^J:W)
  rw[l,← zh,ÿ h]
  calc
   _≤2*(2:O)^J*H*((N:O)/v.p):=by linarith only[Ê D (í (show 0≤(2:O)^J by positivity) h.le)]
   _≤ v.p*((N:O)/v.p):=by gcongr
   _=_:=by field_simp
 ·simp[Fj,Dt]
  change J5 N K t.p [] J≤4*N*ρ^(2^J:W)
  rw[l,J5,← zh,ÿ h]
  let L:=Real.sq_sqrt B.le
  let G:1 ≤ sqrt t.p:=(fT).2 (mod_cast t.pos)
  let j:(((2*2^J-1:W):O)*sqrt t.p+2^J)*H≤ t.p:=by
   let c:((2*2^J-1:W):O)≤2*(2:O)^J:=mod_cast Ev (2*2^J) 1
   let g:=Ï a (sqrt_nonneg t.p)
   change 4*(2:O)^J*H*sqrt t.p≤_ at g
   calc _≤(2*(2:O)^J*sqrt t.p+2^J*sqrt t.p)*H:=by gcongr;simpa using Ê G (show (0:O)≤2^J by positivity)
    _ ≤ _:=by linarith
  let i:((N/t.p:W):O)*t.p≤ N:=mod_cast j7 N t.p
  let E:(H:O)*t.p≤ N:=mod_cast b
  linarith only[E,i,Ê j (show (0:O)≤(N/t.p:W) by positivity),Ü (α:=O) N]
end ĉ
namespace ċ
open Finset ē
lemma dI (q X:W)[Φ q](A:Ξ)(a:Γ q):let U:=Â A (A+2*(X:Ξ));let b:=Â (0:Ξ) X
 (q:Λ)*(∑s∈b,(#(U.filter λ n:Ξ↦(n:Γ q)=a+s):Λ))=∑h:Γ q,ž (h*a)*ď A (2*X) h*conj (ď 0 X h):=by
 intro U b;let c (s n:Ξ):(∑h:Γ q,ž (h*(a+(s:Γ q)-(n:Γ q))))=if (n:Γ q)=a+s then (q:Λ) else 0:=by rw[Ĕ.gF];simp[Ex,show (a+(s:Γ q)=(n:Γ q))↔(n:Γ q)=a+s from eq_comm]
 let d (s:Ξ):(q:Λ)*(#(U.filter λ n:Ξ↦(n:Γ q)=a+s):Λ)=∑n∈U,∑h:Γ q,ž (h*(a+(s:Γ q)-(n:Γ q))):=by simp_rw[c];rw[← ð,ò,ì,ê]
 rw[Ë];simp_rw[d];conv_lhs=>arg 2;ext s;rw[ç]
 rw[ç];apply Á rfl;intro h _;simp[ď,š,cE,Dt,Dy];change _=_*(∑n∈U,_)*(∑s∈b,_);rw[Ë];apply Á rfl;intro s _;simp[Ë,ģ];apply Á rfl;intro n _;simp[← EH,← Di,neg_neg];congr 1;ring
lemma dW (q X H:W)[Φ q](A:Ξ)(a:Γ q):let b:=λ h:Γ q↦ž (h*a)*ď A (2*X) h*conj (ď 0 X h)
 ‖∑h∈(ŋ (λ h:Γ q↦H<(ż h).natAbs) univ),b h‖≤(q:O)^2/(H+1):=by intro b;apply(å ..).trans;simpa[b,æ,ZMod.stdAddChar_apply,Circle.norm_coe,Ĩ,EI] using dt q H A 0 (2*X) X
lemma dX (q:W)[Φ q](U:Ą)(L:Ξ)(m:W)(b:W→ Γ q)(α:W→ Λ)(Z:Ξ→ Λ)(k:∀u∈U,‖α u‖≤1)(l:∀x∈Â L (L+m),‖Z x‖≤1):‖∑x∈Â L (L+m),Z x*∑u∈U,α u*Ċ q (b u) (x:Γ q)‖^2 ≤ m*(#U*m+∑u∈U,∑w∈Ź U u,‖ŗ q (b u-b w) L m‖):=by
 let V:=Â L (L+m);let a:=λ x:Ξ↦∑u∈U,α u*Ċ q (b u) (x:Γ q);let j:#V=m:=by simp[V,Int.card_Ioc]
 let n:‖∑x∈V,Z x*a x‖^2 ≤ m*∑x∈V,‖a x‖^2:=by let i:=(ó (å V (λ x↦Z x*a x)) (Å λ x p↦(æ ..).le.trans (Gl (ã _) (l x p))));apply(Ħ (ã _) i 2).trans;simpa[j] using (nZ (s:=V) (f:=λ x↦‖a x‖))
 apply (ó n (Ê _ (Ü _)));let e (x:Ξ) u w:Ċ q (b u) (x:Γ q)*conj (Ċ q (b w) (x:Γ q))=Ċ q (b u-b w) x:=by dsimp[Ċ];split_ifs<;>simp[Ew,mul_zero,← EH,← Di];congr 1;ring
 let F:=λ u w↦α u*conj (α w)*ŗ q (b u-b w) L m;let c:∑x∈V,a x*conj (a x)=∑u∈U,∑w∈U,F u w:=by
  conv_rhs=>rw[ç]
  simp[a,Dy,za,ģ,Ë]
  rw[ç]
  apply Á rfl
  intro u _
  rw[ç]
  apply Á rfl
  intro w _
  dsimp[F,ŗ]
  rw[Ë]
  apply Á rfl
  intro x _
  rw[← e]
  ring
 let h:(∑x∈V,‖a x‖^2)=‖∑x∈V,a x*conj (a x)‖:=by simp[Gi,← Gj,← Fi,DA,DD];exact(DL (sum_nonneg λ _ _↦k9 _)).symm
 rw[h,c];let g (u) (hu:u∈U):∑w∈U,‖F u w‖ ≤ m+∑w∈Ź U u,‖ŗ q (b u-b w) L m‖:=by
  let d (w)(hw:w∈U):‖F u w‖≤‖ŗ q (b u-b w) L m‖:=by simp[F];exact Gl (ã _) (DT (k u hu) (ã _) (k w hw))
  rw[← FM _ _ hu,Ea];apply û (ó (d u hu) _) (Å λ w hw↦d w (FI hw));rw[ŗ];apply(å ..).trans;calc _≤∑_∈V,(1:O):=Å λ x _↦by simp[Ċ];split_ifs<;>simp
   _=_:=by simp[j]
 apply(ó (å ..) ((Å λ u hu↦(ó (å ..) (g u hu))).trans_eq _))
 simp[ł]
open Real
lemma dZ (D h J:W)(d:0<D)(U:Ą)(c:U⊆Ä 1 J):(∑u∈U,∑w∈Ź U u,sqrt (D.gcd (h*(max u w-min u w))))≤ #U*(2*sqrt (D.gcd h)*(J*∑r∈Ł D,1/sqrt r)):=by
 have one u (hu:u∈U):(∑w∈Ź U u,sqrt (D.gcd (h*(max u w-min u w))))≤ 2*sqrt (D.gcd h)*(J*∑r∈Ł D,1/sqrt r):=by
  let a:=λ w↦max u w-min u w;let b:∀w∈Ź U u,a w∈Ä 1 J:=by grind
  rw[← Gz b (λ v↦sqrt (D.gcd (h*v)))];have count v:#(ŋ (λ w↦a w=v) (Ź U u))≤2:=by apply(ó (Þ (t:={u-v,u+v}) _) card_le_two);intro w f;let e:=(Θ.1 f).2;simp[a] at e;simp[mem_insert,AQ];omega
  have per v:sqrt (D.gcd (h*v)) ≤ sqrt (D.gcd h)*sqrt (D.gcd v):=by rw[← sqrt_mul (Ü _),← š];apply sqrt_le_sqrt;exact_mod_cast Az (Î (jH _ d) (jH _ d)) (nV D h v)
  calc
   _≤∑v∈Ä 1 J,(2*sqrt (D.gcd h))*sqrt (D.gcd v):=by apply Å;intro v _;rw[ò,ì,ô];exact Dn (mod_cast count v) (per v) (sqrt_nonneg _) (by norm_num)
   _ ≤ _:=by rw[← Ë];exact Ê (yL D J d.ne') (by positivity)
 simpa using Å one
open Ď
lemma ea (M d:W)[Φ M][Φ d](c:Ã M d)(a b i:W)(g:a≡b [MOD M])(f:a≡i [MOD d])(h:Ξ)(I J:Ą):let q:=M*d
 ž ((h:Γ q)*(a:Γ q))*(∑n∈I,ž (-((h:Γ q)*(n:Γ q))))*conj (∑s∈J,ž (-((h:Γ q)*(s:Γ q))))=ž ((h:Γ M)*((b:Γ M)-(i:Γ M))*(d:Γ M)⁻¹)*∑s∈J,Ķ I h (i+s) (q:O)⁻¹:=by
 intro q
 let e:=yM M d c a b i g f h
 push_cast at e
 rw[e,Dy]
 conv_lhs=>rw[Ë]
 conv_rhs=>rw[Ë]
 apply Á rfl
 intro s _
 rw[← cD,← EH,neg_neg,Br,DG,Di]
 ring
lemma ec (I J)(h)(i N)(u:W→ O)(v:W→ Λ)(d:Antitone u)(b:∀n,0≤ u n)(B)(c:0≤ B)(a:∀j≤ N+1,‖∑n∈Æ j,v n‖≤ B):‖∑n∈Æ (N+1),(u n:Λ)*(∑s∈J,Ķ I h (i+s) (u n))*v n‖≤ B*∑s∈J,(u 0*#I+(u 0)^2*∑n∈I,|2*Ž*(h:O)*(((i+s:W):O)-n)|):=by simp[Ë,ģ];rw[ç];apply(ó (å ..) (Å λ s _=>?_));simpa[Ë] using cI I h (i+s) N u v d b B c a
lemma ee (D a b:W):∃z:Γ D,é z∧(a:Γ D)-b=(a.dist b:Γ D)*z:=by
 rcases jD b a with le|le
 ·exact⟨1,isUnit_one,by rw[Ff le,Ep le,Ŗ]⟩
 ·exact⟨-1,isUnit_one.neg,by rw[Fe le,Ep le];ring⟩
lemma ef {k:W}(i:Fin k)(d:Ā k)(a M h u w:W)(g:∀j,a≡j.1 [MOD d j])(c:∀j,∀p:W,Ψ p→ p∣d j→ k≤ p):let D:=∏j∈Ź univ i,d j;let q:=M*D;let b:=λ v:W↦(h:Γ q)*((a:Γ q)-i.1)*(v:Γ q)⁻¹
 ∀(t:Ã M D),Ã u q→ Ã w q→∃z:Γ D,é z∧(õ t (b u-b w)).2=((h*(max u w-min u w):W):Γ D)*z:=by
 intro D q b t cu cw
 let r:=(Fg u q).2 cu
 let o:=(Fg w q).2 cw
 let P:=(RingHom.snd (Γ M) (Γ D)).comp (õ t).toRingHom
 let n:é ((a:Γ D)-i.1):=by let ⟨z,y,eq⟩:=ee D a i.1;rw[eq];exact((Fg _ _).2 (aM i g c)).mul y
 let ⟨s,α,x⟩:=ee D w u
 let e:(u:Γ q)⁻¹-(w:Γ q)⁻¹=((w:Γ q)-u)*(u:Γ q)⁻¹*(w:Γ q)⁻¹:=by calc _=(u:Γ q)⁻¹*((w:Γ q)*(w:Γ q)⁻¹)-(w:Γ q)⁻¹*((u:Γ q)*(u:Γ q)⁻¹):=by rw[FU _ r,FU _ o];ring
  _=_:=by ring
 refine⟨((a:Γ D)-i.1)*s*P ((u:Γ q)⁻¹)*P ((w:Γ q)⁻¹),((n.mul α).mul ((Fa _ (k4 _ r)).map P)).mul ((Fa _ (k4 _ o)).map P),?_⟩
 change P (b u-b w)=_
 rw[← mul_sub,e]
 simp only[za,DF,EW,š]
 rw[x,show w.dist u=max u w-min u w by rcases jD u w with l|l<;>simp[Fe l,Ff l,l]]
 ring
lemma eg {k:W}(i:Fin k)(d:Ā k)(a M h J:W)[Φ M](U:Ą)(g:U⊆Ä 1 J)(e:∀j,a≡j.1 [MOD d j])(c:∀j,∀p:W,Ψ p→ p∣d j→ k≤ p)(L:Ξ)(m:W)(α:W→ Λ)(Z:Ξ→ Λ)(o:∀u∈U,‖α u‖≤1)(n:∀x∈Â L (L+m),‖Z x‖≤1):let D:=∏j∈Ź univ i,d j
 ∀[Φ D],Ã M D→ Ð D→(∀p∈Ò D,2<p)→(∀u∈U,Ã u (M*D))→
 let b:=λ u:W↦(h:Γ (M*D))*((a:Γ (M*D))-i.1)*(u:Γ (M*D))⁻¹;let C:=(Δ (M*D:W)+(m:O)/(M*D:W))*(4^#(Ò D)*sqrt D*M)
 ‖∑x∈Â L (L+m),Z x*∑u∈U,α u*Ċ (M*D) (b u) (x:Γ (M*D))‖^2≤ m*(#U*m+C*(#U*(2*sqrt (D.gcd h)*(J*∑r∈Ł D,1/sqrt r)))):=by
 intro D γ y δ β t b C
 let l:0≤ C:=by let lg:=m4 (M*D);positivity
 apply(dX (M*D) U L m b α Z o n).trans
 apply Ê (FR _ _) (Ü _)
 apply ó _ (Ê (dZ D h J (a2 D) U g) l)
 rw[Ë]
 apply Å
 intro u s
 rw[Ë]
 apply Å
 intro w f
 let ⟨z,v,eq⟩:=ef i d a M h u w e c y (t _ s) (t _ (FI f))
 apply(xQ M D (h*(max u w-min u w)) y δ β (b u-b w) z v eq L m).trans_eq
 rw[Nat.gcd_comm (h*_)]
 ring
end ċ
namespace A3
open Finset Real
lemma eh:∃C:O,0<C∧∀k z X B a:W,3≤ z→0<B→2*X≤ z^a→
 let b:=AO (λ _:Fin k↦ck z (2*X));let D:=λ v:Ā k↦∏j,v j;let c:=λ v↦(ŋ (λ e↦ă z e∧X<B*(D v*e)∧8*B≤ e) (Ä 1 (2*X/D v)))
 (∑v∈b,∑e∈c v,(1:O)/(D v*e:W))≤ (Ť z (2*X))^k*(C*B*(2+(a:O))/Δ z):=by
 let ⟨C,pos,p⟩:=ys;refine⟨C,pos,?_⟩;intro k z X B a t s hX b D c;let H:=C*B*(2+(a:O))/Δ z;have one v (i:v∈b):(∑e∈c v,(1:O)/e)≤ H:=by
  by_cases l:(Ű (c v))
  ·let dp:0<D v:=AA λ j _↦(ę.1 (Ĳ.1 i j)).1;let f:c v⊆(ŋ (λ e↦ă z e∧2*X/D v≤2*B*e) (Ä 1 (2*X/D v))):=by intro e h;let ⟨m,n,r,_⟩:=Θ.1 h;refine Θ.2 ⟨m,n,?_⟩;apply Fd;apply(Ge dp).2;linarith only[r]
   let ⟨e,h⟩:=l;let d:=Θ.1 h;exact(ó (Fn f (by intros;positivity)) (p z _ B a t s (d.2.2.2.trans (É.1 d.1).2) (ó (j6 ..) hX)))
  ·rw[not_nonempty_iff_eq_empty.1 l,sum_empty]
   positivity
 let g:∑v∈b,(1:O)/D v=(Ť z (2*X))^k:=by calc _=∑v∈b,∏j,((v j:O)⁻¹):=by simp[D,DZ]
   _=_:=by simpa[b,Ť,DZ] using sum_prod_piFinset (ck z (2*X)) (λ (_:Fin k) (e:W)↦(e:O)⁻¹)
 rw[← g,ģ];apply Å;intro v i;apply ó _ (Ê (one v i) (by positivity:0≤(1:O)/D v));simp[Ë,DZ,nC,ê]
end A3
end ą
namespace Ď
open Filter Real
lemma ei (A m:W)(b:O)(d:0<b)(a:b<3):∀ᶠ k:W in bg,∀X:O,1<X→ let z:=X^((3:O)^k)⁻¹;let G:=z^(400*k^2+2:W)
  Δ G/Δ z=400*(k:O)^2+2∧G^A*X^(-(1/((k:O)^m*b^k)))≤ X^(-(1/(2*(k:O)^m*b^k))):=by
 let r:1<3/b:=(one_lt_div d).2 a
 let c:=(tendsto_pow_const_div_const_pow_of_one_lt (m+2) r).eventually_lt_const (show 0<1/(804*((A:O)+1)) by positivity)
 filter_upwards [c,ĝ 1] with k l n
 intro X p z G
 let kp:0<(k:O):=mod_cast n
 let i:1≤(k:O):=mod_cast n
 let g:0<(3:O)^k:=by positivity
 let h:0<b^k:=by positivity
 let f:0<(k:O)^m:=by positivity
 let j:0<z:=d2 (by linarith) _
 let lz:0<Δ z:=zy (one_lt_rpow p (inv_pos.2 g))
 constructor
 ·rw[zT]
  push_cast
  field_simp
 ·change(k:O)^(m+2)/(3/b)^k<_ at l
  rw[div_pow,div_div_eq_mul_div,ü] at l
  let s:=(En g (by positivity)).1 l
  rw[← Ġ,← nN (by linarith:0≤ X),← rpow_add (by linarith:0<X)]
  apply zU p.le
  push_cast
  rw[inv_eq_one_div]
  field_simp
  nlinarith only[s,í (show 0≤(k:O)^2-1 by nlinarith) (í (í (Ü A) f.le) h.le),í (í f.le (k9 (k:O))) h.le]
end Ď
namespace ą.ċ
open Finset ē
lemma ej {Z:Type*}(C:À Z)(q:Z→ W)(a:∀c,Γ (q c))(w:Z→ O)(X:W)(A:Ξ)(S:À Ξ)(g:S⊆Â A (A+X))(e:∀n:Ξ,(if n∈S then (1:O) else 0)≤∑c∈C,if (n:Γ (q c))=a c then w c else 0):let U:=Â A (A+2*(X:Ξ));let J:=Â (0:Ξ) X
 (X:O)*#S≤∑c∈C,w c*∑s∈J,(#(ŋ (λ n:Ξ↦(n:Γ (q c))=a c+s) U):O):=by
 intro U J
 let d (s:Ξ)(hs:s∈J):(#S:O)≤∑c∈C,w c*(#(ŋ (λ n:Ξ↦(n:Γ (q c))=a c+s) U):O):=by
  let h:(ŋ (λ n↦n-s∈S) U)=S.image (·+s):=by grind
  let b:(∑n∈U,if n-s∈S then (1:O) else 0)=#S:=by rw[← ð,h,ò,kI _ (add_left_injective s)];simp
  rw[← b]
  apply(Å (λ n _↦e (n-s))).trans_eq
  rw[ç]
  apply Á rfl
  intro c _
  simp[j0,sub_eq_iff_eq_add,← ð,ò,ì,ê]
 calc _=∑_s∈J,(#S:O):=by simp[J,Int.card_Ioc]
  _≤_:=(Å d).trans_eq (by rw[ç];simp[Ë])
lemma ek {Z:Type*}(C:À Z)(q:Z→ W)[∀c,Φ (q c)](a:∀c,Γ (q c))(w:Z→ O)(X H:W)(A:Ξ):
 let U:=Â A (A+2*(X:Ξ));let J:=Â (0:Ξ) X;let g:=λ c (h:Γ (q c))↦ž (h*a c)*ď A (2*X) h*conj (ď 0 X h);let d:=λ c↦(ŋ (λ h:Γ (q c)↦h≠0∧(ż h).natAbs≤ H) univ);let t:=λ c↦w c/(q c:O)
 (∑c∈C,w c*∑s∈J,(#(ŋ (λ n:Ξ=>(n:Γ (q c))=a c+s) U):O))≤ (∑c∈C,t c*(2*(X:O)^2))+‖∑c∈C,(t c:Λ)*∑h∈d c,g c h‖ +∑c∈C,|t c| *((q c:O)^2/(H+1)):=by
 intro U J g d t
 let b:=λ c↦(ŋ (λ h:Γ (q c)↦H<(ż h).natAbs) univ)
 let e:=λ c↦∑s∈J,(#(ŋ (λ n:Ξ↦(n:Γ (q c))=a c+s) U):O)
 have per c:((w c*e c:O):Λ)=(t c*(2*(X:O)^2):O)+(t c:Λ)*(∑h∈d c,g c h)+(t c:Λ)*(∑h∈b c,g c h):=by
  let j:(q c:Λ)*(e c:Λ)=∑h,g c h:=by simpa[e,J,U,g] using (dI (q c) X A (a c))
  let p:Ų=insert 0 (d c ∪ b c):=by grind
  let k:(0:Γ (q c))∉d c ∪ b c:=by simp[d,b]
  let o (L:Ξ)(m:W):ď L m (0:Γ (q c))=(m:Λ):=by simp[ď,Int.card_Ioc]
  let z:g c 0=2*(X:Λ)^2:=by simp[g,o];ring
  rw[p,At k,sum_union (Fq.2 λ h l f↦(not_lt_of_ge (Θ.1 l).2.2) (Θ.1 f).2),z] at j
  push_cast
  rw[← DG,← DG,mi,← j]
  dsimp only[t]
  push_cast
  field_simp[(Nat.cast_ne_zero.2 (ň _))]
 let i:=Ö Complex.re (Á (s₁:=C) rfl (λ c _↦per c))
 simp only[ł,← Fi,Complex.add_re,Complex.ofReal_re] at i
 change∑c∈C,w c*e c≤_
 rw[i]
 apply û (FR (Complex.re_le_norm _) _) (ó (Complex.re_le_norm _) _)
 apply(ó (å ..) (Å (λ c _↦?_)))
 rw[æ,DA,DD]
 exact Ê (dW (q c) X H A (a c)) (abs_nonneg _)
end ą.ċ
namespace Ĉ
open Finset
noncomputable def en (a:a1)(Z G:O)(b:ć)(d:W):O:=ab a Z G b (λ e↦if e=d then 1 else 0)
lemma er (a)(Z G)(b:ć)(c:∀p∈b,Ψ p)(e:b.Nodup)(d):
 |en a Z G b d|≤1:=by apply(gH a Z G b _).trans;rw[dO _ _ _ _ _ c e];simp only[apply_ite abs,abs_one,abs_zero];simp[sum_ite_eq'];split<;>norm_num
lemma ey (a)(Z G)(g:ć)(i:∀p∈g,Ψ p)(j:g.Nodup)(f:W→ O):ab a Z G g f=∑d∈Đ a Z G g,en a Z G g d*f d:=by
 let S:=Đ a Z G g
 let F:=λ (d e:W)↦f d*(if e=d then (1:O) else 0)
 let b (e)(l:e∈S):∑d∈S,F d e=f e:=by simp[F,mul_ite,l]
 let c:=λ e↦f e-∑d∈S,F d e
 let h:ab a Z G g c=0:=by apply abs_nonpos_iff.1;apply(gH ..).trans;rw[dO _ _ _ _ _ i j];exact yQ (FA λ e l↦by simp[c,b e l])
 let k:f=λ e↦c e+∑d∈S,F d e:=by funext e;simp[c]
 conv_lhs=>rw[k,gB,h,Dt,ks]
 apply Á rfl
 intro d _
 dsimp[F,en]
 rw[eN,ê]
lemma ez (Z G)(b:ć)(c:∀p∈b,Ψ p)(e:b.Nodup)(a:W→ Prop):(if∀p∈b,¬a p then (1:O) else 0)≤∑d∈Đ true Z G b,if∀p∈Ò d,a p then en true Z G b d else 0:=by let h:=(ku Z b a c e).1 G;rw[ey _ _ _ _ c e] at h;simpa[mul_ite,Ŗ,mul_zero] using h
def đ (M a k d:W):Ą:=(Æ (M*d)).filter λ r↦(r:Γ M)=a∧∀p∈Ò d,(r:Γ p).val<k
lemma eC (M a k d:W)(f:0<M)(c:0<d)(n:Ξ)(w:O):(∑r∈đ M a k d,if (n:Γ (M*d))=(r:Γ (M*d)) then w else 0)=if (n:Γ M)=a∧∀p∈Ò d,(n:Γ p).val<k then w else 0:=by
 have:Φ (M*d):=⟨(Î f c).ne'⟩
 let r:=(n:Γ (M*d)).val
 let h:r<M*d:=ZMod.val_lt _
 let i:(r:Γ (M*d))=(n:Γ (M*d)):=k7 _
 let b (p)(hd:p∣M*d):(r:Γ p)=(n:Γ p):=by simpa using Ö (k3 hd (Γ p)) i
 let g:r∈đ M a k d↔(n:Γ M)=a∧∀p∈Ò d,(n:Γ p).val<k:=by simp only[đ,Θ,è,h,Eg,b M (DN ..)];exact and_congr_right λ _↦forall_congr' λ p↦forall_congr' λ l↦by grind
 let e (s)(j:s∈đ M a k d):(n:Γ (M*d))=(s:Γ (M*d))↔s=r:=by rw[← i,EK,ĳ h,ĳ (è.1 (Θ.1 j).1),eq_comm]
 calc _=∑s∈đ M a k d,if s=r then w else 0:=Á rfl λ s j↦by simp only[e s j]
  _=_:=by simp[sum_ite_eq',g]
lemma eD (Z G:O)(c:ć)(e:∀p∈c,Ψ p)(f:c.Nodup)(M a k:W)(b:0<M)(n:Ξ):(if (n:Γ M)=a∧∀p∈c,¬ (n:Γ p).val<k then (1:O) else 0)≤∑d∈Đ true Z G c,∑r∈đ M a k d,if (n:Γ (M*d))=(r:Γ (M*d)) then en true Z G c d else 0:=by
 let h:=ez Z G c e f (λ p↦(n:Γ p).val<k)
 by_cases g:(n:Γ M)=a
 ·simp only[g,Eg]
  by_cases i:∀p∈c,¬ (n:Γ p).val<k
  ·rw[Õ i] at h ⊢
   apply h.trans_eq
   apply Á rfl
   intro d j
   rw[eC _ _ _ _ b (ť _ _ _ _ e _ j).1]
   simp[g]
  ·rw[Ý i] at h ⊢
   apply h.trans_eq
   apply Á rfl
   intro d j
   rw[eC _ _ _ _ b (ť _ _ _ _ e _ j).1]
   simp[g]
 ·simp only[g,false_and,if_false]
  apply yQ
  symm
  apply FA
  intro d j
  rw[eC _ _ _ _ b (ť _ _ _ _ e _ j).1]
  simp[g]
end Ĉ
namespace Ď
open Finset ą OMA.R_Erdos387_erdos_387_R1
lemma eR {B k n z:W}{g u:Ā k}(l:k≤ n)(m:∏j,g j=AU k)(f:∀j:Fin k,g j∣n-j)(b:Ŭ B k n g u)(h:Ð (ź n k))(a:ă z (ź n k))(i:Fin k):let D:=∏j∈Ź univ i,u j
 (∀j:Fin k,n≡j.1 [MOD u j])∧(∀j,ă z (u j))∧Ã (u i) D∧Ð D∧ă z D∧u i*D∣(ź n k):=by
 intro D
 let d:(∏j,u j)∣(ź n k):=by rw[cofactorization n k g m f];exact GB _ _ λ j _↦b.1 j
 let c:=(AI Ų u (ë i))▸d
 let e:=(Ň D (u i)).trans c
 refine⟨?_,?_,GC (h.squarefree_of_dvd c),h.squarefree_of_dvd e,λ p r t s↦a p r t (s.trans e),c⟩
 ·intro j
  exact((AP (j.isLt.le.trans l)).2 ((b.1 j).trans (BP (f j)))).symm
 ·intro j p r t s
  exact a p r t ((s.trans (Fx u (ë j))).trans d)
lemma eZ {k D}(b:Ð D)(V:À (Ā k))(a:∀v∈V,∏j,v j=D):#V≤(2^#(Ò D))^k:=by
 let F:=λ (v:Ā k)(j:Fin k)↦Ò (v j)
 let T:=AO (λ _:Fin k↦(Ò D).powerset)
 have dvd v (d:v∈V) j:v j∣D:=a v d▸Fx v (ë j)
 have sub v (d:v∈V):F v∈T:=by apply Ĳ.2;intro j;apply mem_powerset.2;intro p e;exact þ.2 ⟨BN e,(BK e).trans (dvd v d j),b.ne_zero⟩
 let c:Ef F (V:Set (Ā k)):=by intro v d w f eq;funext j;simpa[F] using ((Fh (b.squarefree_of_dvd (dvd v d j))).symm.trans ((Ö (λ S:Ą↦∏p∈S,p) (congrFun eq j)).trans (Fh (b.squarefree_of_dvd (dvd w f j)))))
 simpa[T,Fintype.card_piFinset_const] using Ga F sub c
end Ď
namespace ą
namespace ĉ
open Finset
def fb (p:W)(b:Ψ p)(a s r:Γ p):ė:=⟨p,b.pos,a*s⁻¹,-r*s⁻¹⟩
lemma fc (p)(c:Ψ p)(a s r:Γ p)(b:s≠0)(x:Ξ):letI:Φ p:=⟨c.ne_zero⟩
 (fb p c a s r).valAt [] x=if é (r+s*(x:Γ p)) then ž (a*(r+s*(x:Γ p))⁻¹) else 0:=by
 let:Í (Ψ p):=⟨c⟩
 change(if (x:Γ p)= -r*s⁻¹ then 0 else ž (a*s⁻¹*((x:Γ p)- -r*s⁻¹)⁻¹))=_
 let d:r+s*(x:Γ p)=s*((x:Γ p)- -r*s⁻¹):=by field_simp;ring
 rw[d]
 simp only[isUnit_iff_ne_zero,mul_ne_zero_iff,EU]
 by_cases a0:(x:Γ p)= -r*s⁻¹
 ·simp[a0]
 ·simp[b,nC,ô,ê]
end ĉ
namespace V9
open Finset Real
lemma fe (x k δ E Y T M g h A P:W)(ξ:2≤ x)(φ:2≤ k)(μ:1≤ δ)(H:4*δ≤ x)(X:δ≤ k^100)(τ:1≤ T)(χ:T≤2*x)(N:(x:O)^(1/(k:O)^100)≤ Y)(κ:0<M)(ν:0<g)(ρ:0<h)(J:E≤ T^δ)(U Q:Ą)(c:W→ À (Ā k))(f:∀d∈Q,(Ű (c d)))(S:∀d∈Q,∀v∈c d,∏j,v j=d)(υ:∀d∈Q,Ð d)(Z:∀d∈Q,#(Ò d)≤ A)(R V:W→ Ā k→ Ą)(D:W→ Ā k→ W)(ω:Q⊆Ä 1 E)(hU:U⊆Ä 1 T)(ο:∀d∈Q,∀v∈c d,R d v⊆Ä 1 Y)(hV:∀d∈Q,∀v∈c d,V d v⊆U)(p:∀s∈U,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)(o:∀d∈Q,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(t:∀d∈Q,∀v∈c d,Ã (D d v) d)(K:∀d∈Q,∀v∈c d,∀r∈R d v,Ã r (M*g*d))(F:∀d∈Q,∀v∈c d,∀s∈V d v,Ã s (M*g*d))(z:∀d∈Q,(Y+1)*h≤ d)(l y:W→ Ā k→ W→ W)(n:T<P)(u:∀d∈Q,∀v∈c d,∀r∈R d v,l d v r+y d v r<P)(α β:W→ Ā k→ W→ Λ)(ψ:∀d∈Q,∀v∈c d,∀r∈R d v,‖α d v r‖≤1)(σ:∀d∈Q,∀v∈c d,∀s∈V d v,‖β d v s‖≤1):let L:=3^k*(4*δ+1);let q:=λ d↦M*g*max 1 d
 haveI:∀d,Φ (q d):=λ d↦⟨(Î (Î κ ν) (Do 1 d)).ne'⟩;let e:=λ d v (r s:W)↦α d v r*β d v s*ž ((h:Γ (q d))*(D d v:Γ (q d))*(r:Γ (q d))⁻¹*(s:Γ (q d))⁻¹);let i:=λ d v↦‖∑r∈R d v,∑s∈(ŋ (λ s↦s∈Â (l d v r) (l d v r+y d v r)) (V d v)),e d v r s‖
 (∑d∈Q,∑v∈c d,i d v)≤((2^A)^k:W)*(1+Δ P)*((M*g*(2^L*(2^L)^(2*δ)+2^L)*(E*Y*T):W)/(x:O)^(1/(k:O)^201)):=by
 intro L q e i
 let v:=λ d↦if γ:d∈Q then ((c d).exists_max_image (i d) (f d γ)).choose else 0
 have best d (γ:d∈Q):v d∈c d∧∀w∈c d,i d w≤ i d (v d):=by simpa[v,γ] using ((c d).exists_max_image (i d) (f d γ)).choose_spec
 have mem d (γ:d∈Q):=(best d γ).1
 let C:=M*g*(2^L*(2^L)^(2*δ)+2^L)
 let B:=(C*(E*Y*T):W)/(x:O)^(1/(k:O)^201)
 have:Φ P:=⟨by omega⟩
 let m:(∑d∈Q,i d (v d))≤(1+Δ P)*B:=by
  apply ċ.dE P Q (λ d↦R d (v d)) (λ d↦V d (v d)) (λ d↦e d (v d)) (λ d↦l d (v d)) (λ d↦y d (v d)) B (λ d γ s ε↦((É.1 (hU (hV d γ _ (mem d γ) ε))).2).trans_lt n) (λ d γ↦u d γ _ (mem d γ))
  intro a b ι θ
  let ζ:=cK x k δ E Y T M g h ξ μ H τ χ κ ν ρ J U Q (λ d↦R d (v d)) (λ d↦V d (v d)) (λ d↦D d (v d)) ω hU (λ d γ↦ο d γ _ (mem d γ)) (λ d γ↦hV d γ _ (mem d γ)) p o (λ d γ↦t d γ _ (mem d γ)) (λ d γ↦K d γ _ (mem d γ)) (λ d γ↦F d γ _ (mem d γ)) z (λ d r↦a d r*α d (v d) r) (λ d s↦b d s*β d (v d) s) (λ d γ r η↦by rw[æ];exact DT (ι d γ r η) (ã _) (ψ d γ _ (mem d γ) r η)) (λ d γ s ε↦by rw[æ];exact DT (θ d γ s ε) (ã _) (σ d γ _ (mem d γ) s ε))
  apply(ÿ (by positivity:0<(x:O)^(1/(k:O)^201))).2
  let G:=dz k δ x Y _ (E*Y*T:W) C φ μ X (mod_cast (by omega:1≤ x)) N (Ü _) (by exact_mod_cast(show 0<C by positivity)) (by simpa[š,j3,C,L] using ζ) (sum_nonneg (λ _ _↦ã _))
  rw[ê _ ((x:O)^_),š C]
  apply ó _ G
  apply Ê _ (by positivity)
  apply yQ
  apply Á rfl
  intro d _
  congr 1
  simp[Ë,e]
  apply Á rfl
  intro r _
  apply Á rfl
  intro s _
  ring
 calc
  _≤∑d∈Q,(((2^A)^k:W):O)*i d (v d):=by apply Å;intro d γ;apply(Å ((best d γ).2)).trans;rw[ò,ì];apply Ï _ (ã _);exact_mod_cast(ó (Ď.eZ (υ d γ) _ (S d γ)) (As (î (by decide:0<2) (Z d γ)) k))
  _≤_:=by rw[← Ë,ô];exact Ê m (Ü _)
end V9
namespace ċ
open Finset Ĉ ē
lemma ff {J:Type*}(I:À J)(M b:J→ W)(o:∀i∈I,0<M i)(l:ć)(u:∀p∈l,Ψ p)(B:l.Nodup)(Z G:O)(k X H:W)(A:Ξ)(S:À Ξ)(x:S⊆Â A (A+X))(r:∀n∈S,∀p∈l,¬ (n:Γ p).val<k)(s:∀n∈S,∃i∈I,(n:Γ (M i))=(b i:Γ (M i))):
 let d:=I×ˢ Đ true Z G l;let C:=d.sigma (λ e↦đ (M e.1) (b e.1) k e.2);let q:=λ c:C↦M c.val.1.1*c.val.1.2;let z:=λ c:C↦(c.val.2:Γ (q c))
 haveI:∀c:C,Φ (q c):=λ c↦let m:=Ŕ.1 (mem_sigma.1 c.property).1
  ⟨(Î (o _ m.1) (ť true Z G l u _ m.2).1).ne'⟩;let w:=λ c:C↦en true Z G l c.1.1.2;let t:=λ c:C↦w c/(q c:O);let L:=λ c:C↦(ŋ (λ h:Γ (q c)↦h≠0∧(ż h).natAbs≤ H) univ)
 (X:O)*#S≤(∑c:C,t c*(2*(X:O)^2))+ ‖∑c:C,(t c:Λ)*∑h∈L c,ž (h*z c)*ď A (2*X) h*conj (ď 0 X h)‖ +∑c:C,|t c| *((q c:O)^2/(H+1)):=by
 intro d C q z w t L
 let y (c:C):Φ (q c):=let m:=Ŕ.1 (mem_sigma.1 c.property).1
  ⟨(Î (o _ m.1) (ť true Z G l u _ m.2).1).ne'⟩;let g:=λ (n:Ξ) i↦(n:Γ (M i))=(b i:Γ (M i))∧∀p∈l,¬ (n:Γ p).val<k;have maj n:(if n∈S then (1:O) else 0)≤∑c:C,if (n:Γ (q c))=z c then w c else 0:=by
  let a:(if n∈S then (1:O) else 0)≤∑i∈I,if g n i then (1:O) else 0:=by
   by_cases ε:n∈S
   ·let ⟨i,ζ,h⟩:=s n ε;let v:g n i:=⟨h,r n ε⟩;simpa only[Õ ε,Õ v] using (single_le_sum (f:=λ i↦if g n i then (1:O) else 0) (λ j _↦by split<;>norm_num) ζ)
   ·rw[Ý ε]
    positivity
  apply a.trans
  rw[nO C (λ e↦if (n:Γ (M e.1.1*e.1.2))=(e.2:Γ (M e.1.1*e.1.2)) then en true Z G l e.1.2 else 0)]
  rw[a5]
  rw[FW]
  exact Å λ i ζ↦eD Z G l u B (M i) (b i) k (o i ζ) n
 exact(ó (ej Ų q z w X A S x maj) (ek Ų q z w X H A))
end ċ
end ą
namespace Ĉ
open Finset
lemma fg (M a k d)(e:0<M)(f:0<d)(l:1≤ k)(o:∀p∈Ò d,Ψ p∧2*k<p∧Ã M p):(#(đ M a k d):O)/(M*d:W)=Ę k d/M:=by
 let A:=(M*d:W);let C:=đ M a k d;let δ:=(#C:O)/A-Ę k d/M;let g (N:W):(N:O)*|δ|≤ #C+(k:O)^#(Ò d):=by
  let J:=Â N (2*N);let b:=(#(ŋ (λ n↦n≡a [MOD M]∧∀p∈Ò d,n%p<k) J):O);let h:=λ r↦(#(ŋ (λ n↦n≡r [MOD M*d]) J):O);let q:(∑r∈C,h r)=b:=by dsimp[h,b];simp[← Bv];rw[ç];apply Á rfl;intro n _;simpa[Gm,Bk,k2] using (eC M a k d e f (n:Ξ) 1)
  let c:=gR N M a k d e l o;change |b-(N:O)/M*Ę k d|≤_ at c;let i:|(N:O)*(#C/A)-b|≤ #C:=by
   rw[← q,show (N:O)*(#C/A)=∑_r∈C,(N:O)/A by simp;ring,← Bt];apply(abs_sum_le_sum_abs ..).trans;calc _≤∑_r∈C,(1:O):=Å λ r _↦by rw[abs_sub_comm];exact lw N (M*d) r (Î e f)
    _=_:=by simp
  rw[← DL (Ü (α:=O) N),← ni];rw[show (N:O)*(#C/A-Ę k d/M)=(N*(#C/A)-b)+(b-N/M*Ę k d) by ring];exact(ó (abs_add_le ..) (û i c))
 apply Ex.1
 by_contra ne
 let ⟨N,j⟩:=exists_nat_gt ((#C+(k:O)^#(Ò d))/|δ|)
 exact(not_lt_of_ge (g N)) ((EP (abs_pos.2 ne)).1 j)
lemma fi (M a k)(Z G)(b:ć)(e:0<M)(h:1≤ k)(f:∀p∈b,Ψ p∧2*k<p∧Ã M p)(i:b.Nodup):(∑d∈Đ true Z G b,∑_r∈đ M a k d,en true Z G b d/(M*d:W))=ab true Z G b (Ę k)/M:=by let g:=λ p hp↦(f p hp).1;rw[ey _ _ _ _ g i,sum_div];apply Á rfl;intro d j;let ⟨dp,c⟩:=ť true Z G b g d j;rw[ò,ì];calc _=en true Z G b d*((#(đ M a k d):O)/(M*d:W)):=by ring
 _=_:=by rw[(fg M a k d e dp h (λ p hp↦f p (c p hp)))];ring
lemma fj (M a k d)(c:0<M):#(đ M a k d)≤ d:=by
 apply(Ga (t:=Æ d) (λ r:W↦r/M) ?_ ?_).trans_eq (card_range d)
 ·intro r b
  apply è.2
  apply(Ge c).2
  simpa[ñ] using è.1 (Θ.1 b).1
 ·intro r b s e eq
  change r/M=s/M at eq
  calc r=r%M+M*(r/M):=(Gf ..).symm
  _=s:=by rw[((EK ..).1 ((Θ.1 b).2.1.trans (Θ.1 e).2.1.symm)),eq,Gf]
lemma fk (M a k H G:W)(Z:O)(f:ć)(j:0<M)(m:1≤ G)(h:0≤ Z)(l:∀p∈f,Ψ p)(c:f.Pairwise (·>·)):(∑d∈Đ true Z G f,∑_r∈đ M a k d,
  |en true Z G f d/(M*d:W)| *((M*d:W)^2/(H+1):O)) ≤ M*(G:O)^3/(H+1):=by
 let S:=Đ true Z G f;let e:S⊆Ä 1 G:=by intro d i;let b:=jQ true Z G f h l c (mod_cast m) (by simp) d i;exact É.2 ⟨b.1,mod_cast b.2⟩
 have point d (i:d∈S):|en true Z G f d/(M*d:W)| *((M*d:W)^2/(H+1):O) ≤ M*(G:O)/(H+1):=by
  let o:(0:O)<(M*d:W):=mod_cast Î j ((É.1 (e i)).1);rw[abs_div,ED o];calc _= |en true Z G f d| *(M*d:W)/(H+1):=by field_simp
   _≤_:=by apply Ek _ (by positivity);simpa[š,Ĩ] using Dn (er true Z G f l (dh c) d) (show ((M*d:W):O)≤(M*G:W) by exact_mod_cast ï M (É.1 (e i)).2) (Ü _) zero_le_one
 let B:=M*(G:O)/(H+1);let g:0≤ B:=by positivity
 calc
  _≤∑_d∈S,(G:O)*B:=by apply Å;intro d i;apply(Å (λ _ _↦point d i)).trans;rw[ò,ì];exact Ï (mod_cast (fj M a k d j).trans (É.1 (e i)).2) g
  _≤_:=by rw[ò,ì];apply(Ï (mod_cast ((Þ e).trans_eq (by simp)):(#S:O)≤ G) (í (Ü _) g)).trans_eq;ring
end Ĉ
noncomputable section
namespace ą
namespace ċ
open Finset Ď
lemma fl {α:Type*}(C:À α)(b:α→ W)(K:α→ Λ)(I J)(h)(i N)(u:W→ O)(f:Antitone u)(e:∀n,0≤ u n):∃j≤ N+1,‖∑a∈(ŋ (λ a=>b a<N+1) C),(u (b a):Λ)*(∑s∈J,Ķ I h (i+s) (u (b a)))*K a‖≤‖∑a∈(ŋ (λ a=>b a<j) C),K a‖ *∑s∈J,(u 0*#I+(u 0)^2*∑n∈I,|2*Ž*(h:O)*(((i+s:W):O)-n)|):=by
 let F:=λ j↦‖∑a∈(ŋ (λ a↦b a<j) C),K a‖;let ⟨j,m,l⟩:=(Ä 0 (N+1)).exists_max_image F ⟨0,by simp⟩;refine⟨j,(É.1 m).2,?_⟩;let v:=λ n↦∑a∈(ŋ (λ a↦b a=n) C),K a;have partials t:(∑n∈Æ t,v n)=∑a∈(ŋ (λ a↦b a<t) C),K a:=by simpa[v,è] using ob C (Æ t) b K
 let c:=λ n↦(u n:Λ)*(∑s∈J,Ķ I h (i+s) (u n));let d:(∑n∈Æ (N+1),c n*v n)=∑a∈(ŋ (λ a↦b a<N+1) C),c (b a)*K a:=by refine Eq.trans ?_ (show (∑n∈Æ (N+1),∑a∈(ŋ (λ a↦b a=n) C),c (b a)*K a)=∑a∈(ŋ (λ a↦b a<N+1) C),c (b a)*K a by simpa[è] using ob C (Æ (N+1)) b (λ a↦c (b a)*K a));apply Á rfl;intro n _;rw[show c n*v n=∑a∈(ŋ (λ a↦b a=n) C),c n*K a by simp[v,Ë]];exact Á rfl λ a g↦by rw[(Θ.1 g).2]
 change ‖∑a∈ŋ _ C,c (b a)*K a‖≤_;rw[← d];exact ec I J h i N u v f e (F j) (ã _) λ t k↦by rw[partials];exact l t (É.2 ⟨yP _,k⟩)
lemma fp (R V I J:Ą)(A N M i:W)(h:Ξ)(m:0<M)(l:∀r∈R,0<r)(K:W→ W→ Λ):
  let u:=λ n:W↦((M:O)*(A+1+n))⁻¹;let c:=λ n↦(u n:Λ)*(∑s∈J,Ķ I h (i+s) (u n))
  ∃j≤ N+1,‖∑r∈R,∑s∈(ŋ (λ s=>s∈Â (A/r) ((A+(N+1))/r)) V),c (r*s-(A+1))*K r s‖≤‖∑r∈R,∑s∈(ŋ (λ s=>s∈Â (A/r) ((A+j)/r)) V),K r s‖ *∑t∈J,(u 0*#I+(u 0)^2*∑n∈I,|2*Ž*(h:O)*(((i+t:W):O)-n)|):=by
 intro u c;let C:=(R×ˢ V).filter λ p↦A<p.1*p.2;let g:=λ p:W×W↦p.1*p.2-(A+1);let d (j:W)(f:W×W→ Λ):(∑p∈(ŋ (λ p↦g p<j) C),f p)=∑r∈R,∑s∈(ŋ (λ s↦s∈Â (A/r) ((A+j)/r)) V),f (r,s):=by simp[C,g,ð,FW];apply Á rfl;intro r w;apply Á rfl;intro s _;let e:=l r w;simp[Ge e,Ĭ e,ñ s r];grind
 let k:Antitone u:=by intro a b v;apply inv_anti₀ (by positivity);exact Ê (mod_cast BG v (A+1)) (Ü _)
 let ⟨j,y,x⟩:=fl C g (λ p↦K p.1 p.2) I J h i N u k (λ n↦by positivity);refine⟨j,y,?_⟩;change ‖∑p∈ŋ _ C,c (g p)*K p.1 p.2‖≤_ at x;rw[d,d] at x;exact x
end ċ
namespace V9
open Finset Real Ď
lemma fq (x k γ E Y T M g h A P:W)(κ:2≤ x)(hk:2≤ k)(hl:1≤ γ)(Z:4*γ≤ x)(ν:γ≤ k^100)(hT:1≤ T)(ht:T≤2*x)(τ:(x:O)^(1/(k:O)^100)≤ Y)(μ:0<M)(υ:0<g)(χ:0<h)(σ:E≤ T^γ)(U Q:Ą)(a:W→ À (Ā k))(m:∀d∈Q,(Ű (a d)))(ξ:∀d∈Q,∀v∈a d,∏j,v j=d)(ω:∀d∈Q,Ð d)(ρ:∀d∈Q,#(Ò d)≤ A)(R V:W→ Ā k→ Ą)(N:W→ Ā k→ W)(hQ:Q⊆Ä 1 E)(hU:U⊆Ä 1 T)(φ:∀d∈Q,∀v∈a d,R d v⊆Ä 1 Y)(hV:∀d∈Q,∀v∈a d,V d v⊆U)(D:∀s∈U,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)(C:∀d∈Q,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)(G:∀d∈Q,∀v∈a d,Ã (N d v) d)(δ:∀d∈Q,∀v∈a d,∀r∈R d v,Ã r (M*g*d))(X:∀d∈Q,∀v∈a d,∀s∈V d v,Ã s (M*g*d))(K:∀d∈Q,(Y+1)*h≤ d)(e f:W→ Ā k→ W)(I J:Ą)(i:W)(F:O)(ψ:0≤ F)(B:T<P)(H:∀d∈Q,∀v∈a d,e d v+(f d v+1)<P)(o:∀d∈Q,∀v∈a d,let u:=((M*g*max 1 d:W):O)*(e d v+1)
   (∑t∈J,(u⁻¹*#I+(u⁻¹)^2*∑n∈I,|2*Ž*(h:O)*(((i+t:W):O)-n)|))≤ F)(α β:W→ Ā k→ W→ Λ)(θ:∀d∈Q,∀v∈a d,∀r∈R d v,‖α d v r‖≤1)(ι:∀d∈Q,∀v∈a d,∀s∈V d v,‖β d v s‖≤1):
  let L:=3^k*(4*γ+1);let q:=λ d↦M*g*max 1 d
  haveI:∀d,Φ (q d):=λ d↦⟨(Î (Î μ υ) (Do 1 d)).ne'⟩;let c:=λ d v (r s:W)↦α d v r*β d v s*ž ((h:Γ (q d))*(N d v:Γ (q d))*(r:Γ (q d))⁻¹*(s:Γ (q d))⁻¹);let u:=λ d v (n:W)↦((q d:O)*(e d v+1+n))⁻¹;let w:=λ d v n↦(u d v n:Λ)*(∑t∈J,Ķ I h (i+t) (u d v n));let z:=λ d v↦‖∑r∈R d v,∑s∈(ŋ (λ s↦s∈Â (e d v/r) ((e d v+(f d v+1))/r)) (V d v)),w d v (r*s-(e d v+1))*c d v r s‖
  (∑d∈Q,∑v∈a d,z d v)≤ F*(((2^A)^k:W)*(1+Δ P)*((M*g*(2^L*(2^L)^(2*γ)+2^L)*(E*Y*T):W)/(x:O)^(1/(k:O)^201))):=by
 intro L q c u w z
 let b:=λ d v j↦‖∑r∈R d v,∑s∈(ŋ (λ s↦s∈Â (e d v/r) ((e d v+j)/r)) (V d v)),c d v r s‖
 have one d (ε:d∈Q) v (ζ:v∈a d):∃j≤ f d v+1,z d v≤ F*b d v j:=by let ⟨j,hj,ο⟩:=ċ.fp (R d v) (V d v) I J (e d v) (f d v) (q d) i (h:Ξ) (Î (Î μ υ) (Do 1 d)) (λ r η↦(É.1 (φ d ε v ζ η)).1) (c d v);refine⟨j,hj,?_⟩;rw[ê F];apply ó _ (Ê (o d ε v ζ) (ã _));simpa only[Gm,BB,DP] using ο
 let l:=λ d v↦if κ:d∈Q∧v∈a d then (one d κ.1 v κ.2).choose else 0
 have spec d (ε:d∈Q) v (ζ:v∈a d):l d v≤ f d v+1∧z d v≤ F*b d v (l d v):=by simpa only[l,jn (eB ε ζ)] using (one d ε v ζ).choose_spec
 let p:=λ d v r↦e d v/r
 let y:=λ d v r↦(e d v+l d v)/r
 let S:=λ d v r↦y d v r-p d v r
 have ends d v r:p d v r+S d v r=y d v r:=BE (j5 (Fr ..))
 apply ó _ (Ê (fe x k γ E Y T M g h A P κ hk hl Z ν hT ht τ μ υ χ σ U Q a m ξ ω ρ R V N hQ hU φ hV D C G δ X K p S B (λ d ε v ζ r _↦by rw[ends];apply(j6 ..).trans_lt;exact(BG (spec d ε v ζ).1 _).trans_lt (H d ε v ζ)) α β θ ι) ψ)
 simp only[ends,Ë]
 exact Å λ d ε↦Å λ v ζ↦(spec d ε v ζ).2
end V9
namespace ċ
open Finset Real
lemma fu (X q A B i h:W)(f:0<X)(j:0<q)(d:i≤ X)(a:X≤ B*(q*(A+1))):
  let u:=((q:O)*(A+1))⁻¹
  (∑t∈Â 0 X,(u*#(Â X (3*X))+u^2*∑n∈Â X (3*X),|2*Ž*(h:O)*(((i+t:W):O)-(n:O))|))≤ (X:O)*(2*(B:O)+12*Ž*(h:O)*(B:O)^2):=by
 intro u;let xp:0<(X:O):=mod_cast f;let c:0<(q:O)*(A+1):=by positivity
 let up:=(inv_pos.2 c).le;let ux:u*X≤ B:=by rw[inv_mul_eq_div];apply(Į c).2;exact_mod_cast a
 let b:(#(Â X (3*X)):O)=2*X:=by rw[Nat.card_Ioc,show 3*X-X=2*X by omega];push_cast;rfl
 have amp t (e:t∈Â 0 X):(∑n∈Â X (3*X),|2*Ž*(h:O)*(((i+t:W):O)-(n:O))|)≤ 2*(X:O)*(2*Ž*(h:O)*(3*(X:O))):=by
  apply(Å (g:=λ _↦2*Ž*(h:O)*(3*(X:O))) (λ n k↦?_)).trans_eq
  · rw[ò,ì,b]
  · rw[ni,DL (by positivity:0≤2*Ž*(h:O))];apply Ê _ (by positivity);rw[jw];push_cast;constructor<;>linarith[show (n:O)≤3*X by exact_mod_cast((à.1 k).2),show (t:O)≤ X by exact_mod_cast((à.1 e).2),show (i:O)≤ X by exact_mod_cast d,Ü (α:=O) n,Ü (α:=O) t,Ü (α:=O) i]
 apply(Å (g:=λ _↦2*(B:O)+12*Ž*(h:O)*(B:O)^2) (λ t e↦?_)).trans_eq
 · simp only[ò,ì,Nat.card_Ioc,Nat.sub_zero]
 · rw[b];calc _≤ u*(2*X)+u^2*(2*(X:O)*(2*Ž*(h:O)*(3*(X:O)))):=by gcongr;exact amp t e
   _=2*(u*X)+12*Ž*(h:O)*(u*X)^2:=by ring
   _≤_:=by gcongr
end ċ
section
open Finset
lemma fv {J}{n:W}(a:0<n)(b:∀p∈J,Ψ p):(∏p∈J,p)∣n↔J⊆(Ò n):=by
 constructor
 · intro e p d
   exact þ.2 ⟨b p d,(Fx id d).trans e,a.ne'⟩
 · intro c
   exact(prod_dvd_prod_of_subset J (Ò n) id c).trans n.prod_primeFactors_dvd
lemma fw (p r n)(d:p*r∣n)(c:Ψ p)(b:0<r)(a:ă p r):bv (n/p) p=bv (n/(p*r)) p:=by
 obtain⟨m,rfl⟩:=d
 rw[l6,FE _ c.pos,← l6,FE _ (Î c.pos b)]
 have e:ă p (r*m)↔ă p m:=by
  constructor
  · intro h q g i f
    exact h q g i (f.trans (Ň m r))
  · intro h q g i f
    exact(g.dvd_mul.1 f).elim (a q g i) (h q g i)
 simp[bv,e]
lemma fx (n z R:W)(i:0<n)(u:0<R):let P:=(ŋ Ψ (Æ z));let r:=λ J:Ą↦∏q∈J,q;let a:=λ J:Ą↦(-1:Ξ)^#J
   bv n z=(∑J∈l0 P,if r J≤ R∧r J∣n then a J else 0) -∑p∈P,∑J∈(ŋ (p<·) P).powerset,if r J≤ R∧R<p*r J∧p*r J∣n then bv (n/(p*r J)) p*a J else 0:=by
 intro P r a;let Q:=(ŋ (·<z) (Ò n));have qm p:p∈Q↔p∈P∧p∣n:=by grind
 let f:Q⊆P:=λ p β↦((qm p).1 β).1;have sets J (α:J⊆P):J⊆Q↔r J∣n:=by rw[fv i (λ p β↦(Θ.1 (α β)).2)];grind
 let j:(l0 Q)=(ŋ (λ J↦r J∣n) (l0 P)):=by grind
 rw[← aL R 1 n z i,dG n z R i u];change(∑J∈l0 Q,if r J≤ R then a J else 0) - (∑p∈Q,bv (n/p) p*∑J∈(ŋ (p<·) Q).powerset,if r J≤ R∧R<p*r J then a J else 0)=_;congr 1
 · rw[j,ð];apply Á rfl;omega
 · let w:Q=(ŋ (·∣n) P):=by ext p;simp[Θ,qm]
   conv_lhs=>arg 1;rw[w]
   rw[ð];apply Á rfl;intro p β;let S:=(ŋ (p<·) P);have ss J (α:J∈l0 S):=(ó (mem_powerset.1 α) (ĭ _ _));let l:=(Θ.1 β).2;have calcRow J (α:J∈l0 S):p*r J∣n↔p∣n∧r J∣n:=by
     let m:p∉J:=λ ε↦(jm p) (Θ.1 (mem_powerset.1 α ε)).2;let g:∀q∈insert p J,Ψ q:=by
       intro q c;rcases mem_insert.1 c with e|b
       · simpa[e] using l
       · exact(Θ.1 (ss J α b)).2
     rw[← show (∏q∈insert p J,q)=p*r J by rw[AY m]];rw[fv i g,insert_subset_iff,fv i (λ q c↦(Θ.1 (ss J α c)).2)];simp[þ,i.ne',l]
   let o:(ŋ (p<·) Q).powerset=(ŋ (λ J↦r J∣n) (l0 S)):=by
     ext J;simp[Θ,mem_powerset];constructor
     · intro h;let c:J⊆Q:=(ó h (ĭ _ _));exact⟨λ q hq'↦Θ.2 ⟨f (c hq'),(Θ.1 (h hq')).2⟩,(sets J (ó c f)).1 c⟩
     · rintro⟨s,d⟩ q c;exact Θ.2 ⟨((sets J (ó s (ĭ _ _))).2 d) c,(Θ.1 (s c)).2⟩
   rw[o,ð,Ë];split_ifs with γ
   · apply Á rfl;intro J α;by_cases y:r J≤ R∧R<p*r J∧p*r J∣n
     · let d:=((calcRow J α).1 y.2.2).2;simp only[Õ y,Õ d,Õ (eB y.1 y.2.1)];refine Ö (·*a J) (fw p (r J) n y.2.2 l (AA λ q c↦(Θ.1 (ss J α c)).2.pos) ?_);intro v vp lt ζ;let ⟨q,c,dq⟩:=(vp.prime.dvd_finsetProd_iff id).1 ζ;let t:=(Θ.1 (ss J α c)).2;let x:=(AX vp t).1 dq;let gt:=(Θ.1 (mem_powerset.1 α c)).2;omega
     · rw[Ý y];by_cases d:r J∣n
       · let k:¬(r J≤ R∧R<p*r J):=λ h↦y ⟨h.1,h.2,(calcRow J α).2 ⟨γ,d⟩⟩;simp[d,k]
       · simp[d]
   · symm;apply FA;intro J α;exact Ý λ q↦γ (((calcRow J α).1 q.2.2).1)
lemma fy {α:Type*}[jf α](u X)(a:0<u)(F:W→ α):(∑n∈Ä 1 X,if u∣n then F (n/u) else 0)=∑m∈Ä 1 (X/u),F m:=by
 let b:((Ä 1 (X/u)).image (u*·))=(ŋ (u∣·) (Ä 1 X)):=by
  ext n
  simp[ý,É,Θ]
  constructor
  · rintro⟨m,⟨hm,hx⟩,rfl⟩
    exact⟨⟨Î a hm,by simpa[ñ] using (Ĭ a).1 hx⟩,DN ..⟩
  · rintro⟨⟨hn,hx⟩,⟨m,rfl⟩⟩
    exact⟨m,⟨by grind,(Ĭ a).2 (by simpa[ñ] using hx)⟩,rfl⟩
 rw[← ð,← b,jv (by intro x _ y _ h;exact j8 a h)]
 simp[FE _ a]
lemma fA (u X)(a:0<u)(c)(b:W→ Ξ)(f:W→ Λ):(∑n∈Ä 1 X,((if u∣n then b (n/u)*c else 0:Ξ):Λ)*f n)=(c:Λ)*∑m∈Ä 1 (X/u),(b m:Λ)*f (u*m):=by
 rw[Ë,← fy u X a]
 apply Á rfl
 intro n _
 by_cases d:u∣n
 · simp[Õ d,l7 d,Int.cast_mul]
   ring
 · simp[d]
lemma f2 (X z R:W)(c:0<R)(f:W→ Λ):let P:=(ŋ Ψ (Æ z));let r:=λ J:Ą↦∏q∈J,q;let a:=λ J:Ą↦(-1:Ξ)^#J
   (∑n∈Ä 1 X,(bv n z:Λ)*f n)=(∑J∈(ŋ (λ J↦r J≤ R) (l0 P)),(a J:Λ)*∑m∈Ä 1 (X/r J),f (r J*m)) -∑p∈P,∑J∈(ŋ (p<·) P).powerset.filter (λ J↦r J≤ R∧R<p*r J),(a J:Λ)*∑m∈Ä 1 (X/(p*r J)),(bv m p:Λ)*f (p*r J*m):=by
 intro P r a
 have pos J (sub:J⊆P):0<r J:=AA λ p i↦(Θ.1 (sub i)).2.pos
 simp_rw[ð]
 calc _=∑n∈Ä 1 X,(((∑J∈l0 P,if r J≤ R∧r J∣n then a J else 0) -∑p∈P,∑J∈(ŋ (p<·) P).powerset,if r J≤ R∧R<p*r J∧p*r J∣n then bv (n/(p*r J)) p*a J else 0:Ξ):Λ)*f n:=by apply Á rfl;intro n e;rw[fx n z R (É.1 e).1 c]
   _=_:=by
     simp[j0,Int.cast_sum,sub_mul,Bt,ģ]
     congr 1
     · rw[ç]
       apply Á rfl
       intro J g
       by_cases d:r J≤ R
       · simpa[d] using fA (r J) X (pos J (mem_powerset.1 g)) (a J) (λ _↦1) f
       · simp[d]
     · rw[ç]
       apply Á rfl
       intro p i
       rw[ç]
       apply Á rfl
       intro J g
       by_cases d:r J≤ R∧R<p*r J
       · let b:=Î (Θ.1 i).2.pos (pos J (ó (mem_powerset.1 g) (ĭ _ _)))
         simpa[← ny,d,Eg,if_true] using fA (p*r J) X b (a J) (λ m↦bv m p) f
       · have bad n:¬(r J≤ R∧R<p*r J∧p*r J∣n):=λ h↦d ⟨h.1,h.2.1⟩
         simp[d,bad]
lemma fB {p q}{I J}(m:Ψ p)(l:Ψ q)(d:∀v∈I,Ψ v∧p<v)(c:∀v∈J,Ψ v∧q<v)(n:p*(∏v∈I,v)=q*(∏v∈J,v)):p=q∧I=J:=by
 have f:p∉I:=λ h↦(jm p) (d p h).2;have i:q∉J:=λ h↦(jm q) (c q h).2;have r {a:W}{S:Ą}(ha:Ψ a)(hs:∀v∈S,Ψ v∧a<v)(na:a∉S):Ò (a*(∏v∈S,v))=insert a S:=by have b:(∏v∈insert a S,v)=a*∏v∈S,v:=AY na;rw[← b];apply m0;grind
 have e:=Ö Ò n;rw[r m d f,r l c i] at e;have g:p=q:=by by_contra diff;have k:=mem_insert.1 (e▸mem_insert_self p I:p∈insert q J);have j:=mem_insert.1 (e.symm▸mem_insert_self q J:q∈insert p I);grind
 subst q;exact⟨rfl,by simpa[f,i] using Ö (λ S↦(Ź S p)) e⟩
lemma fC {m p a}(b:p≤ a):ă p m↔p≤(if m=1 then a else (ń m)):=by
 by_cases c:m=1
 · simp[c,ă,b]
   exact λ q f _↦f.ne_one
 · rw[Ý c]
   exact⟨λ e↦DS λ lt↦e _ (BQ c) lt (AD _),λ h q i g d↦(Nat.not_lt_of_ge (ó h (l2 i.two_le d))) g⟩
end
namespace ċ
open Finset
lemma fD (q)[Φ q](D)(U V:W→ Ą)(a:W→ W→ W)(c:W→ W→ W→ Λ)(f:W)(B)(g:f < q)(h:∀d∈D,∀m∈V d,0 < m∧m ≤ f)(j:∀d∈D,∀u∈U d,1≤ a d u∧a d u≤ f)(k:∀(α Z:W→ W→ Λ),(∀d∈D,∀u∈U d,‖α d u‖≤1)→(∀d∈D,∀m∈V d,‖Z d m‖≤1)→∑d∈D,‖∑u∈U d,α d u*∑m∈V d,Z d m*c d u m‖≤ B):∑d∈D,‖∑u∈U d,∑m∈(ŋ (λ m↦ă (a d u) m) (V d)),c d u m‖≤(1+Δ q)*B:=by
 let b:=λ m:W↦if m=1 then f else (ń m)
 have bound d (e:d∈D) m (n:m∈V d):b m≤ f:=by
  dsimp[b]
  split_ifs with p
  · exact ī
  · exact(Nat.minFac_le (h d e m n).1).trans (h d e m n).2
 let L:=λ d u↦a d u-1
 let i:=λ d u↦f-L d u
 have ends d (e:d∈D) u (l:u∈U d):L d u+i d u=f:=BE ((Ev ..).trans (j d e u l).2)
 apply ó _ (dB q D U V c L i B (λ _ m↦b m) (λ d e m n↦(bound d e m n).trans_lt g) (λ d e u l↦(ends d e u l)▸g) k)
 apply yQ
 apply Á rfl
 intro d e
 congr 1
 apply Á rfl
 intro u l
 apply Á _ (λ _ _↦rfl)
 ext m
 simp only[Θ,à,ends d e u l]
 apply and_congr_right
 intro n
 rw[fC (j d e u l).2]
 change a d u≤ b m↔a d u-1<b m∧b m≤ f
 have:=(j d e u l).1
 have:=bound d e m n
 omega
end ċ
namespace ĉ
open Finset Real
lemma fE (t k c Q Y:W)(G:4≤ t)(K:2^k≤ t)(B:c+1≤600*k^96)(i:Q≤ Y*t^c)(v:ė)(vp:v.p.Prime)(L:v.coeff≠0)(l:ú ė)(m:Ñ l≤ k)(D:∀w∈l,(w.p:Γ v.p)≠0)(d:t^600≤ v.p∧t^(600*k^96)*v.p≤ Q)(o:∀w∈l,t^600≤ w.p∧t^(600*k^96)*w.p≤ Q)(A:Ξ)(N:W)(H:N≤ Y):‖∑x∈Ø A (A+N),ř v [] x l‖≤ 12*Y*((t:O)^(-(1/(2:O)^k))):=by
 let g:0<t:=by omega
 have compress p (hp:t^(600*k^96)*p≤ Q):t*p≤ Y:=by apply(Nat.mul_le_mul_right_iff (ħ g c)).1;calc t*p*t^c=t^(c+1)*p:=by rw[ğ];ring
   _≤ t^(600*k^96)*p:=ġ _ (î g B)
   _≤ Y*t^c:=hp.trans i
 let j:=(î (by decide) m).trans K
 let y (e:W)(lo:3≤ e):2*2^(Ñ l)*t≤ t^e:=by let s:=ġ t (ö (Nat.le_trans (by decide:2≤4) G) j);exact s.trans ((show t*t*t=t^3 by ring).le.trans (î (n:=t) g lo))
 let E:=y 600 (by decide)
 let ts:=(show t≤ t^600 by simpa using î (n:=t) g (by decide:1≤600)).trans d.1
 let u (e P:W)(h:6≤ e)(hP:t^e≤ P):t^6≤ P:=(î g h).trans hP
 let F:=u 600 v.p (by decide) d.1
 let z:4*(2:O)^(Ñ l)*t ≤ sqrt v.p:=by
  apply(Real.le_sqrt (by positivity) (by positivity)).2
  exact_mod_cast(calc (4*2^(Ñ l)*t)^2≤(t*t*t)^2:=As (ġ _ (ö G j)) _
   _=t^6:=by ring
   _≤ v.p:=F)
 let ρ:=(t:O)^(-(1/(2:O)^k))
 let C:(t:O)^(-(1/(2:O)^(Ñ l)))≤ ρ:=by apply zU (mod_cast (show 1≤ t by omega));apply neg_le_neg;exact Ej (by positivity) (mod_cast î (n:=2) (by decide) m)
 let f:=λ x:Ξ↦ř v [] x l
 let r (a:Ξ)(n:W)(yn:Y≤ n):‖∑x∈Ø a (a+n),f x‖≤4*n*ρ:=by apply(dH v vp L n t t g ī ts l D (λ w ε↦(compress _ (o w ε).2).trans yn) (λ w ε↦E.trans (o w ε).1) z ((compress _ d.2).trans yn) a).trans;exact Ê C (by positivity)
 let q:(∑x∈Ø A (A+N),f x)+(∑x∈Ø (A+N) (A+N+Y),f x)=∑x∈Ø A (A+N+Y),f x:=by rw[← sum_union (Ico_disjoint_Ico_consecutive ..),Ico_union_Ico_eq_Ico (by omega) (by omega)]
 let a:=r A (N+Y) (by omega)
 rw[Br,← mi] at a
 change ‖∑x∈Ø A (A+N),f x‖≤_
 rw[eq_sub_of_add_eq q]
 apply(EC ..).trans ((û a (r (A+N) Y ī)).trans _)
 let J:0≤ ρ:=bH (Ü _) _
 change 4*((N+Y:W):O)*ρ+4*(Y:O)*ρ≤12*(Y:O)*ρ
 rw[Br]
 linarith only[Ï (show (N:O)≤ Y by exact_mod_cast H) J]
open ċ
lemma fF (m n:W)[Φ m][Φ n](a:Ã m n)(b y:Ξ):Ċ (m*n) b y=Ċ m (b*Ŧ m n:Ξ) y*Ċ n (b*ů m n:Ξ) y:=by
 conv_rhs=>rw[ê]
 simpa[Ċ,map_intCast] using mh m n a 0 (b:Γ (m*n)) (y:Γ (m*n))
def Ĵ (q:W):ć→ W
 | []=>q
 | p::ps=>p*Ĵ q ps
lemma fH (q)(a:ć):Ĵ q a=a.prod*q:=by induction a with
 | nil=>simp[Ĵ]
 | cons p a ih=>simp[Ĵ,ih,l6]
lemma fI (q:W)(k:Ψ q)(f:ć)(o:∀p∈f,Ψ p)(c:f.Nodup)(j:q∉f)(s:W)(u:(s:Γ q)≠0)(i:∀p∈f,(s:Γ p)≠0)(b r:Ξ)(bn:(b:Γ q)≠0):∀[Φ (Ĵ q f)],∃t:ė,∃vs:ú ė,t.p=q∧t.coeff≠0∧vs.map ė.p=f∧∀x:Ξ,Ċ (Ĵ q f) b ((r+s*x:Ξ):Γ (Ĵ q f))=ř t [] x vs:=by
 let:Í (Ψ q):=⟨k⟩
 induction f generalizing b with
 | nil=>
  intro α
  exact⟨fb q k b s r,[],rfl,(show (b:Γ q)*(s:Γ q)⁻¹≠0 from Ō bn (EV u)),rfl,λ x↦by change Ċ q b ((r+s*x:Ξ):Γ q)=(fb q k b s r).valAt [] x;simpa[Ċ] using (fc q k b s r u x).symm⟩
 | cons p f ih=>
  intro α
  let d:=Ĵ q f
  let n:=o p zr
  let g:=λ l hl↦o l (Ĝ p hl)
  let pos:0<d:=by rw[show d=f.prod*q from fH ..];exact Î (AC (List.prod_ne_zero (λ h↦(g 0 h).ne_zero rfl))) k.pos
  let:Φ d:=⟨pos.ne'⟩
  let:Φ p:=⟨n.ne_zero⟩
  have y:p≠q:=λ e↦j (e ▸ zr (a:=p) (l:=f))
  have m:Ã p d:=by rw[show d=f.prod*q from fH ..];apply Ã.mul_right _ ((Ap n k).2 y);exact Nat.coprime_list_prod_right_iff.2 λ l hl↦(Ap n (g l hl)).2 (λ eq↦(Ad.1 c).1 (eq▸hl))
  have z:q∣d:=by rw[show d=f.prod*q from fH ..];exact Ň ..
  have gu:=(jM p d m).map (k3 z (Γ q))
  have w:(ů p d:Γ q)≠0:=by simp_all
  obtain⟨t,vs,tq,β,map,γ⟩:=ih g (Ad.1 c).2 (λ h↦j (Ĝ _ h)) (λ l hl↦i l (Ĝ _ hl)) (b*ů p d) (by grind)
  let v:=fb p n ((b*Ŧ p d:Ξ):Γ p) s r
  refine⟨t,v::vs,tq,β,by simp[v,fb,map],?_⟩
  intro x
  change Ċ (p*d) b ((r+s*x:Ξ):Γ (p*d))=v.valAt [] x*ř t [] x vs
  rw[fF p d m,← γ x]
  congr 1
  simpa[Ċ,v] using (fc p n ((b*Ŧ p d:Ξ):Γ p) s r (i p zr) x).symm
lemma b9 (t k c Q Y q s:W)(E:4≤ t)(G:2^k≤ t)(n:c+1≤600*k^96)(l:Q≤ Y*t^c)(m:Ψ q)(f:ć)(y:∀p∈f,Ψ p)(a:f.Nodup)(g:q∉f)(i:Ñ f≤ k)(e:t^600≤ q∧t^(600*k^96)*q≤ Q)(j:∀p∈f,t^600≤ p∧t^(600*k^96)*p≤ Q)[Φ s](b r A:Ξ)(bn:(b:Γ q)≠0)(N:W)(D:N≤ Y):
  let d:=Ĵ q f
  ∀[Φ d],Ã s d→‖∑x∈Ø A (A+N),Ċ (s*d) b ((r+s*x:Ξ):Γ (s*d))‖≤ 12*Y*((t:O)^(-(1/(2:O)^k))):=by
 intro d ι ζ;let:Í (Ψ q):=⟨m⟩;let B:q∣d:=by rw[show d=f.prod*q from fH ..];exact Ň ..
 have pd p (θ:p∈f):p∣d:=by rw[show d=f.prod*q from fH ..];exact(List.dvd_prod θ).trans (DN ..)
 have ε {p:W}(pp:Ψ p)(η:p∣d):(s:Γ p)≠0:=by rw[Ne,k6];exact(pp.coprime_iff_not_dvd.1 (ζ.coprime_dvd_right η).symm)
 have o:=(jM s d ζ).map (k3 B (Γ q));have gu:(ů s d:Γ q)≠0:=by simp_all
 obtain⟨v,vs,vq,α,β,γ⟩:=fI q m f y a g s (ε m B) (λ p θ↦ε (y p θ) (pd p θ)) (b*ů s d) r (by grind);have member w (hw:w∈vs):w.p∈f:=β▸List.mem_map_of_mem hw;have cw w (hw:w∈vs):(w.p:Γ v.p)≠0:=by rw[vq,Ne,k6];intro η;have F:=(AX m (y _ (member w hw))).1 η;exact g (F▸member w hw)
 have u:=by simpa[← β] using i
 let z:=fE t k c Q Y E G n l v (vq▸m) α vs u cw (vq ▸ e) (λ w hw↦j _ (member w hw)) A N D;let C:=Ċ s ((b*Ŧ s d:Ξ):Γ s) (r:Γ s);have char x:Ċ (s*d) (b:Γ (s*d)) ((r+s*x:Ξ):Γ (s*d))=C*ř v [] x vs:=by rw[fF s d ζ,← γ x];simp[C,d]
 let h:‖C‖≤1:=by dsimp[C,Ċ];split<;>simp
 simp only[char,← Ë,æ]
 exact(ó (Gl (ã _) h) z)
end ĉ
namespace ċ
open Finset Ĉ ē
lemma fJ {ι:Type*}(I:À ι)(M b:ι→ W)(u:∀i∈I,0<M i)(g:ć)(F:∀p∈g,Ψ p)(Y:g.Nodup)(B G k X H:W)(K r:O)(θ:12≤ k)(V:2*k<B)(P:1000*(k:O)≤ Δ B)(T:1≤ G)(s:g.Pairwise (·>·))(κ:(B:O)<K)(j:∀p∈g,B<p∧(p:O)≤ K)(J:∀i∈I,∀p∈g,Ã (M i) p)(Q:400*(k:O)^2+2≤ Δ G/Δ K)(v:∀i∈I,(M i:O)≤ r)(A:Ξ)(S:À Ξ)(U:S⊆Â A (A+X))(x:∀n∈S,∀p∈g,¬ (n:Γ p).val<k)(y:∀n∈S,∃i∈I,(n:Γ (M i))=(b i:Γ (M i))):
  let β:=400*(k:O)^2;let l:=I×ˢ Đ true β G g;let C:=l.sigma (λ e↦đ (M e.1) (b e.1) k e.2);let q:=λ c:C↦M c.val.1.1*c.val.1.2;let z:=λ c:C↦(c.val.2:Γ (q c))
  haveI:∀c:C,Φ (q c):=λ c↦let m:=Ŕ.1 (mem_sigma.1 c.property).1
   ⟨(Î (u _ m.1) (ť true β G g F _ m.2).1).ne'⟩;let w:=λ c:C↦en true β G g c.1.1.2;let t:=λ c:C↦w c/(q c:O);let L:=λ c:C↦(ŋ (λ h:Γ (q c)↦h≠0∧(ż h).natAbs≤ H) univ);let a:=∑i∈I,(M i:O)⁻¹
  (X:O)*#S ≤ a*(4*(X:O)^2*ā k g+r^2*(G:O)^3/(H+1))+‖∑c:C,(t c:Λ)*∑h∈L c,ž (h*z c)*ď A (2*X) h*conj (ď 0 X h)‖:=by
 intro β l C q z w t L a
 have o (f:ι→ W→ O):(∑c:C,f c.1.1.1 c.1.1.2)=∑i∈I,∑d∈Đ true β G g,∑_r∈đ (M i) (b i) k d,f i d:=by rw[nO C (λ e↦f e.1.1 e.1.2)];rw[a5];rw[FW]
 have E:ab true β G g (Ę k)≤2*ā k g:=by
  have η:=(kx k B θ V P (Ñ g) g ī s (λ p ε↦⟨F p ε,(j p ε).1⟩) K G (by positivity) κ (λ p ε↦(j p ε).2)).1 (by dsimp[β] at*;linarith)
  have R:Z β (Δ G/Δ K)≤1:=by apply Real.exp_le_one_iff.2;linarith
  linarith[Ê R (ő k g (λ p ε↦by have:=(j p ε).1;omega)).le]
 have N:(∑c:C,t c*(2*(X:O)^2)) ≤ a*(4*(X:O)^2*ā k g):=by
  rw[← ģ]
  let eq:(∑c:C,t c)=a*ab true β G g (Ę k):=by rw[o (λ i d↦en true β G g d/(M i*d:W)),ģ];apply Á rfl;intro i ζ;rw[fi (M i) (b i) k β G g (u i ζ) (by omega) (λ p ε↦⟨F p ε,V.trans (j p ε).1,J i ζ p ε⟩) Y];ring
  rw[eq]
  let μ:0 ≤ a:=sum_nonneg λ _ _↦by positivity
  calc _≤(a*(2*ā k g))*(2*X^2):=by gcongr
   _=_:=by ring
 let D:(∑c:C,|t c| *((q c:O)^2/(H+1))) ≤ a*(r^2*(G:O)^3/(H+1)):=by
  rw[o (λ i d=>|en true β G g d/(M i*d:W)| *((M i*d:W)^2/(H+1):O)),ģ]
  apply Å
  intro i ζ
  apply(fk (M i) (b i) k H G β g (u i ζ) T (by positivity) F s).trans
  let mp:0<(M i:O):=mod_cast u i ζ
  let ν:(M i:O)^2≤ r^2:=by gcongr;exact v i ζ
  calc _=(M i:O)⁻¹*((M i:O)^2*(G:O)^3/(H+1)):=by field_simp
   _≤_:=by gcongr
 exact(ó (ff I M b u g F Y β G k X H A S U x y) (by linarith only[N,D]))
end ċ
namespace A3
open Finset Real Filter
lemma fK (k l B Q b:W)(E:0<B)(A:0<Q)(u:O)(s:0<u):∀ᶠ X:W in bg,let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊;let g:=AO (λ _:Fin l↦ck Z (2*X));let D:=λ v:Ā l↦∏j,v j;let d:=λ v↦(ŋ (λ e↦ă Z e∧X<B*(D v*e)∧8*B≤ e) (Ä 1 (2*X/D v)));let f:=∑v∈g,∑e∈d v,((Q*(D v*e):W):O)⁻¹
   ∀(G:W)(v S:O),z≤ G→ u/(Δ X)^k≤ v→((X:O)/Q)*(v/8)<S→ f*(4*(X:O)^2*v+(2*(Q:O)*X)^2*(G:O)^3/((G^4:W)+1))<X*S/(64*(b+1)):=by
 let ⟨C,ι,γ⟩:=eh;let a:=3^k+1;let K:=(2+(a:O))^l*(C*B*(2+(a:O)));let r:=((3:O)^k)⁻¹;let M:0<r:=by positivity
 let t:=(Gd M).comp EG;let q:=(tendsto_log_atTop.comp t).eventually_gt_atTop (4096*((b:O)+1)*K);let x:=((Gc (k:O) M).tendsto_div_nhds_zero.comp EG).eventually_lt_const (Ŋ s (show 0<(Q:O)^2 by positivity));filter_upwards [q,x,t.eventually_gt_atTop 3,ĝ 2] with X ζ η ε θ;intro z Z g D d f G v S δ β α;let L:=by apply Nat.le_of_lt_succ;exact_mod_cast(show (3:O)<Z+1 by let l:=Ŏ z;change(3:O)<z at ε;linarith)
 let xp:0<(X:O):=by positivity
 let lx:0<Δ (X:O):=zy (mod_cast (show 1<X by omega));let lz:0<Δ (Z:O):=zy (mod_cast (show 1<Z by omega));let c:0<z:=d2 xp _;let N:z^(3^k:W)=(X:O):=by rw[← Ay,← Am xp.le];simp
 let P:=by let p:=Ħ c.le (Ŏ z) (3^k);rw[N] at p;exact_mod_cast p
 let n:2*X≤ Z^a:=by rw[ğ,ñ];exact ö P (by omega)
 let h:=γ l Z X B a L E n;let i:f≤((K/Δ Z)/(Q:O)):=by
  change(∑v∈g,∑e∈d v,(((Q*(D v*e):W):O)⁻¹))≤_
  calc
   _=(∑v∈g,∑e∈d v,(1:O)/(D v*e:W))/(Q:O):=by simp[zh,š,nC,ê,Ë]
   _≤_:=by apply Ek _ (Ü _);apply h.trans;rw[show K/Δ Z=(2+(a:O))^l*(C*B*(2+(a:O))/Δ Z) by ring];apply Ï _ (by positivity);exact Ħ (by unfold Ť;positivity) (yH Z (2*X) a L n) l
 let o:f≤(1/(4096*((b:O)+1)))/Q:=by apply i.trans;apply Ek _ (Ü _);apply(Į lz).2;let l:=Ú c (Ŏ z);change 4096*((b:O)+1)*K<Δ z at ζ;rw[one_div_mul_eq_div,ÿ (by positivity)];linarith
 let F:=by simpa[z,r] using η
 let m:=(Ŋ s (ħ lx k)).trans_le β;let T:(Q:O)^2≤ v*G:=by
  let p:=(En c (by positivity)).1 F;let U:=(Į (ħ lx k)).1 β;let R:(Q:O)^2≤ v*z:=by apply(oa (a:=(Δ (X:O))^k) _ (ħ lx k));linarith only[p,Ï U c.le]
  exact (ó R (Ê δ m.le))
 let gp:=c.trans_le δ;let y:(2*(Q:O)*X)^2*(G:O)^3/((G^4:W)+1)≤4*(X:O)^2*v:=by push_cast;apply(Į (by positivity)).2;linarith only[Ï T (show 0≤4*(X:O)^2*(G:O)^3 by positivity),í (k9 (X:O)) m.le]
 let w:=Dn o (û (le_refl (4*(X:O)^2*v)) y) (by positivity) (by positivity);apply w.trans_lt;let sp:=nP α xp;let H:0<(Q:O):=mod_cast A
 field_simp at sp ⊢
 linarith only[sp,jd (sq_pos_of_pos xp) m]
end A3
namespace ċ
open Finset ē
lemma fL {α:Type*}[jf α](q H)[Φ q](m:2*H<q)(f:Γ q→ α):(∑a∈(ŋ (λ a:Γ q↦a≠0∧(ż a).natAbs≤ H) univ),f a)=∑j∈Ä 1 H,(f (j:Γ q)+f (-(j:Γ q))):=by
 let S:=Ä 1 H;have val j (c:j∈S):(j:Γ q).valMinAbs=j:=Gy (by have:=(É.1 c).2;omega);have negval j (c:j∈S):(-(j:Γ q)).valMinAbs=-(j:Ξ):=by have ub:=(É.1 c).2;rw[ZMod.valMinAbs_neg_of_ne_half,val j c];rw[k2,ĳ (by omega)];omega
 let d:=S.image (λ j:W↦(j:Γ q));let k:=S.image (λ j:W↦-(j:Γ q));have n:Disjoint d k:=by refine Fq.2 ?_;intro x p r;obtain⟨j,c,rfl⟩:=ý.1 p;obtain⟨i,s,e⟩:=ý.1 r;have l:=Ö ż e;rw[negval i s,val j c] at l;have:=(É.1 s).1;omega
 have l:(ŋ (λ a:Γ q↦a≠0∧(ż a).natAbs≤ H) univ)=d ∪ k:=by
   ext x;simp only[Θ,ë,Eg,zS];constructor
   · rintro⟨nz,lt⟩;let j:=(ż x).natAbs;let c:=É.2 ⟨Int.natAbs_pos.2 (mt (k8 x).1 nz),lt⟩;rcases (k5 (a:=x) (b:=(j:Γ q))).1 (by grind) with e|e
     · exact Or.inl (ý.2 ⟨j,c,e.symm⟩)
     · exact Or.inr (ý.2 ⟨j,c,e.symm⟩)
   · rintro(h|h)<;>obtain⟨j,c,rfl⟩:=ý.1 h
     · rw[Ne,←(k8 _),val j c,Int.natAbs_natCast];have:=É.1 c;omega
     · rw[Ne,←(k8 _),negval j c,Int.natAbs_neg,Int.natAbs_natCast];have:=É.1 c;omega
 have g:Ef (λ j:W↦(j:Γ q)) S:=by intro a p b r e;have h:=Ö ż e;rw[val a p,val b r] at h;exact_mod_cast h
 rw[l,sum_union n,ł];change(∑a∈S.image _,f a)+(∑a∈S.image _,f a)=_;rw[jv g,jv (λ a p b r e↦g p r (neg_inj.1 e))]
lemma fP {Z:Type*}(C:À Z)(q:Z→ W)[∀c,Φ (q c)](z:∀c,Γ (q c))(t:Z→ O)(X H:W)(A:Ξ)(b:∀c∈C,2*H<q c):
  let f:=λ c (h:Γ (q c))↦(t c:Λ)*(ž (h*z c)*ď A (2*X) h*conj (ď 0 X h))
  ‖∑c∈C,∑h∈(ŋ (λ h:Γ (q c)↦h≠0∧(ż h).natAbs≤ H) univ),f c h‖≤ 2*∑j∈Ä 1 H,‖∑c∈C,f c (j:Γ (q c))‖:=by
 intro f
 have neg q [Φ q](h:Γ q) a n:ď a n (-h)=conj (ď a n h):=by simp[ď,Dy,← EH]
 have sym c h:f c (-h)=conj (f c h):=by simp[f,neg,← EH]
 rw[Á rfl (λ c d↦fL (q c) H (b c d) (f c)),ç]
 apply(å ..).trans
 rw[Ë]
 apply Å
 intro j _
 simp_rw[sym,ł,← Dy]
 exact(nw ..).trans_eq (by rw[EI,two_mul])
end ċ
end ą
namespace Ĉ
open Finset
lemma fR {α:Type*}[jf α](M a k d:W)(mp:0<M)(dp:0<d)(b:(Ã M d))(f:W→ α):(∑r∈đ M a k d,f r)=∑v∈đ 1 0 k d,f (Û b a v).1:=by
 let R:=λ v:W↦(Û b a v).1
 have lt v:R v<M*d:=Nat.chineseRemainder_lt_mul b a v mp.ne' dp.ne'
 have cd v:R v≡v [MOD d]:=(Û b a v).2.2
 have cm v:R v≡a [MOD M]:=(Û b a v).2.1
 have small v (h:v∈đ 1 0 k d):v<d:=by simpa using è.1 (Θ.1 h).1
 have c {x y:W}(eq:x≡y [MOD d])(p:W)(g:p∈Ò d):(x:Γ p)=(y:Γ p):=(Bk ..).2 (eq.of_dvd (BK g))
 have image:(đ 1 0 k d).image R=đ M a k d:=by
   ext n
   constructor
   · intro i
     obtain⟨v,h,rfl⟩:=ý.1 i
     exact Θ.2 ⟨è.2 (lt v),(Bk ..).2 (cm v),λ p g↦(c (cd v) p g)▸(Θ.1 h).2.2 p g⟩
   · intro i
     obtain⟨m,s,l⟩:=Θ.1 i
     have e:n≡n%d [MOD d]:=by simp[Bd]
     refine ý.2 ⟨n%d,Θ.2 ⟨è.2 (by simpa using AH n dp),Subsingleton.elim ..,λ p g↦(c e p g)▸l p g⟩,?_⟩
     exact(Bd.eq_of_lt_of_lt (j4 b ((Bk ..).1 s) e) (è.1 m) (lt _)).symm
 rw[← image,jv]
 intro v h w j eq
 exact Bd.eq_of_lt_of_lt ((cd v).symm.trans (eq ▸ cd w)) (small v h) (small w j)
end Ĉ
namespace ą.ċ
open Finset Ď Ĉ
lemma fU (M g u a b i v:W)[Φ M][Φ g][Φ u](mu:Ã M u)(ug:Ã u g)(mg:Ã M g)(ab:a≡b [MOD M])(ai:a≡i [MOD u])(h:Ξ)(I J:Ą):
 let r:=(Û (mg.mul_left ug) a v).1;let c:=(Û mg b v).1;let q:=(M*g)*u
 ž ((h:Γ q)*(r:Γ q))*(∑n∈I,ž (-((h:Γ q)*(n:Γ q))))*conj (∑s∈J,ž (-((h:Γ q)*(s:Γ q))))=ž ((h:Γ (M*g))*((c:Γ (M*g))-(i:Γ (M*g)))*(u:Γ (M*g))⁻¹)*∑s∈J,Ķ I h (i+s) (q:O)⁻¹:=by intro r c q;let d:=(Û (mg.mul_left ug) a v).2.1;exact ea (M*g) u (mu.mul_left ug.symm) r c i (j4 mg ((d.of_mul_right u).trans ab) ((Û (mg.mul_left ug) a v).2.2)) ((d.of_mul_left M).trans ai) h I J
end ą.ċ
namespace Ď
open Finset ą
def Ő {l:W}(Q b:W)(c v:Ā l):W:=if h:∃a,a≡b [MOD Q]∧∀j,a≡c j [MOD v j] then h.choose else 0
lemma fW {l Q b n:W}{shift v:Ā l}(i:n≡b [MOD Q])(d:∀j,n≡shift j [MOD v j])(h:Ð (∏j,v j))(g:Ã Q (∏j,v j)):n≡Ő Q b shift v [MOD Q*(∏j,v j)]:=by
 let D:=∏j,v j
 let c:∃a,a≡b [MOD Q]∧∀j,a≡shift j [MOD v j]:=⟨n,i,d⟩
 let a:=Ő Q b shift v
 let k:a≡b [MOD Q]∧∀j,a≡shift j [MOD v j]:=by simpa[a,Ő,jn c] using c.choose_spec
 apply(Ag g).1
 refine⟨i.trans k.1.symm,?_⟩
 let m:=((Nat.squarefree_iff_nodup_primeFactorsList h.ne_zero).1 h).pairwise_of_forall_ne λ p f q r ne↦(Ap (m1 f) (m1 r)).2 ne
 change n≡a [MOD D]
 rw[← iu (n:=D) h.ne_zero]
 apply(Nat.modEq_list_prod_iff m).2
 intro e
 let f:=List.get_mem (pl0 D) e
 let ⟨j,_,s⟩:=((m1 f).prime.dvd_finsetProd_iff v).1 (gc f)
 exact((d j).trans (k.2 j).symm).of_dvd s
def Ŷ {l:W}(Q b B X z f d:W)(g:Ā l):À ((_v:Ā l)×W):=let c:=AO (λ _:Fin l↦ck z (2*X));let D:=λ v:Ā l↦∏j,v j
 (c.filter λ v↦Ð (D v)∧Ã Q (D v)∧∃a,a≡b [MOD Q]∧∀j,a≡g j [MOD v j]).sigma λ v↦(Ä 1 (2*X/D v)).filter λ e↦ă z e∧X<B*(D v*e)∧8*B≤ e∧f<e∧e≤ d∧Ã (Q*D v) e
def ŝ {l:W}(Q b i:W)(a:Ā l)(c:(_v:Ā l)×W):W:=if h:Ã (Q*∏j,c.1 j) c.2 then (Û h (Ő Q b a c.1) i).1 else 0
lemma c0 {B k n z X Q b ξ μ:W} {g u:Ā k}
   (Y:k≤ n) (J:∏j,g j=AU k) (F:∀j:Fin k,g j∣n-j)
   (o:Ŭ B k n g u) (T:Ð (ź n k))
   (r:ă z (ź n k)) (P:n≡b [MOD Q]) (S:X<n∧n≤2*X)
   (i:Fin k) (f e:W) (a:u i=f*e) (G:ξ<e∧e≤ μ)
   (A:8*B≤ e) (x:∀p:W,Ψ p→ z≤ p→ (Ã Q p)) :
   let v:=ed u i f
   let c:(_:Ā k)×W:=⟨v,e⟩
   c ∈ Ŷ Q b B X z ξ μ á ∧
     n≡ŝ Q b i.1 á c [MOD (Q*∏j,v j)*e]:=by
 intro v c
 let D:=∏j∈Ź univ i,u j
 let d:=∏j,v j
 let s:d=f*D:=by simp [d,v,D,prod_update_of_mem,sdiff_singleton_eq_erase]
 let w:d*e=∏j,u j:=by
   rw [s,mul_right_comm f D e,← a]
   exact AI _ _ (ë i)
 let ⟨κ,_,_,_,_,ν⟩:=eR Y J F o T r i
 let t:d*e∣(ź n k):=by
   change u i*D∣(ź n k) at ν
   simpa [s,a,mul_right_comm f D e] using ν
 let L:=T.squarefree_of_dvd t
 let θ:=L.squarefree_of_dvd (DN d e)
 have ε {m:W} (dm:m∣d*e):ă z m:=λ p ι ρ σ ↦ r p ι ρ ((σ.trans dm).trans t)
 have ζ {m:W} (dm:m∣d*e):(Ã Q m):=by
   apply a3
   intro p ι υ τ
   exact (ι.coprime_iff_not_dvd.1 (x p ι (DS λ h ↦ (ε dm p ι h) τ)).symm) υ
 let H:=DN d e
 let N:=Ň e d
 let K:=(ζ N).mul_left (GC L)
 let E:=w ▸ o.2.2.trans S.2
 let pos:=L.ne_zero.bot_lt
 let M (j:Fin k):v j ∣ u j:=by
   by_cases eq:j=i
   · subst j
     simp [v,a]
   · simp [v,i6 eq]
 let q (j:Fin k):n ≡ j.1 [MOD v j]:=(κ j).of_dvd (M j)
 let η (j:Fin k):v j ∈ ck z (2*X):=by
   let y:=(Fx v (ë j)).trans H
   exact ę.2 ⟨eY y pos,(Az pos y).trans E,ε y⟩
 constructor
 · apply mem_sigma.2
   refine ⟨Θ.2 ⟨Ĳ.2 η,θ,ζ H,n,P,q⟩,?_⟩
   apply Θ.2
   refine ⟨É.2 ⟨(show 1≤ e by omega),?_⟩,ε N,?_,A,G.1,G.2,K⟩
   · apply (Ĭ θ.ne_zero.bot_lt).2
     change e*d≤2*X
     simpa [ê e d] using E
   · change X<B*(d*e)
     rw [w]
     exact S.1.trans o.2.1
 · change n≡ŝ Q b i.1 á c [MOD Q*d*e]
   let V:=(κ i).of_dvd (show e∣u i by simp [a])
   simp [ŝ,c]
   rw [jn (show (Ã (Q*∏l,v l) e) from K)]
   exact j4 K (fW (shift:=á) P q θ (ζ H)) V
lemma fX {B k n z X Q b y C:W}{g u:Ā k}(N:k≤ n)(R:∏j,g j=AU k)(M:∀j:Fin k,g j∣n-j)(a:Ŭ B k n g u)(S:Ð (ź n k))(t:ă z (ź n k))(r:n≡b [MOD Q])(E:X<n∧n≤2*X)(i:Fin k)(x:y<u i∧u i≤ C)(L:8*B≤ y+1)(A:∀p:W,Ψ p→ z≤ p→ (Ã Q p)):∃c∈Ŷ (l:=k) Q b B X z y C á,c.2=u i∧c.1 i=1∧n≡ŝ Q b i.1 á c [MOD (Q*∏j,c.1 j)*c.2]:=by
 let h:=c0 N R M a S t r E i 1 (u i) (by simp) x (by omega) A
 exact ⟨⟨ed u i 1,u i⟩,h.1,rfl,by simp,h.2⟩
lemma ga {B k n z X Q b m q:W}{g u:Ā k}(w:k≤ n)(s:∏j,g j=AU k)(r:∀j:Fin k,g j∣n-j)(d:Ŭ B k n g u)(v:Ð (ź n k))(a:ă z (ź n k))(e:n≡b [MOD Q])(t:X<n∧n≤2*X)(i:Fin k)(h:m<u i∧u i≤ q)(o:8*B≤ m+1)(f:∀p:W,Ψ p→ z≤ p→ Ã Q p):∃c∈Ŷ (l:=k) Q b B X z m q á,c.1 i=1∧n≡ŝ Q b i.1 á c [MOD (Q*∏j,c.1 j)*c.2]:=by let ⟨c,y,_,x,eq⟩:=fX w s r d v a e t i h o f;exact ⟨c,y,x,eq⟩
end Ď
namespace ą.ċ
open Finset ē Ĉ Ď
lemma gf {q:W}[Φ q](A m:W)(h:Γ q):ď (A:Ξ) m h=∑n∈Â A (A+m),ž (-(h*(n:Γ q))):=by
 symm
 unfold ď
 apply sum_bij (λ (n:W) _↦(n:Ξ))
 · grind
 · omega
 · intro n a
   let ⟨c,b⟩:=à.1 a
   refine⟨n.toNat,à.2 ⟨by omega,by omega⟩,by omega⟩
 · intro n _
   simp
def gz (q X r h:W)[Φ q]:Λ:=ž ((h:Γ q)*(r:Γ q))*ď (X:Ξ) (2*X) (h:Γ q)*conj (ď 0 X (h:Γ q))
lemma ho (M e d k X h a b i:W)[Φ M][Φ e][Φ d](me:Ã M e)(g:Ã e d)(md:Ã M d)(ab:a≡b [MOD M])(ai:a≡i [MOD e]):(∑r∈đ (M*e) a k d,gz ((M*e)*d) X r h)=∑v∈đ 1 0 k d,let l:=(Û md b v).1;let P:=M*d
  ž ((h:Γ P)*((l:Γ P)-(i:Γ P))*(e:Γ P)⁻¹)*∑s∈Â 0 X,Ķ (Â X (3*X)) (h:Ξ) (i+s) ((P*e:W):O)⁻¹:=by
 rw[fR _ _ _ _ (a2 _) (a2 _) (md.mul_left g)]
 apply Á rfl
 intro v _
 let r:=(Û (md.mul_left g) a v).1
 change gz ((M*e)*d) X r h=_
 let f:(M*e)*d=(M*d)*e:=by ring
 let c (q q':W)[Φ q][Φ q'](eq:q=q'):gz q X r h=gz q' X r h:=by subst q';rfl
 rw[c _ _ f,gz,gf,show (0:Ξ)=((0:W):Ξ) by rfl,gf,show X+2*X=3*X by omega,Nat.zero_add]
 simpa[Gm] using (fU M d e a b i v me g md ab ai h (Â X (3*X)) (Â 0 X))
end ą.ċ
namespace Ď
open Real Filter
lemma hL (A m:W)(b:O)(bp:0<b)(l:b<3):∀ᶠ k:W in bg,∀ᶠ X:W in bg,let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊;let G:=Z^(400*k^2+2);let H:=G^4
  z≤ G∧400*(k:O)^2+2≤ Δ G/Δ z∧(H:O)^A*(X:O)^(-(1/((k:O)^m*b^k)))≤(X:O)^(-(1/(2*(k:O)^m*b^k))):=by
 filter_upwards [ei (8*A) m b bp l] with k p
 let i:0<(((3:O)^k)⁻¹):=by positivity
 filter_upwards [((Gd i).comp EG).eventually_gt_atTop 2,ĝ 2] with X large hx
 intro z Z G H
 let L:=400*k^2+2
 let D:=z^L
 let n:2<z:=large
 let c:0<z:=by linarith
 let e:(Z:O)≤ z^2:=(Nat.ceil_lt_add_one c.le).le.trans (by nlinarith)
 let g:0<D:=ħ c _
 let a:D≤(G:O):=by change z^L≤((Z^L:W):O);rw[j3];exact Ħ c.le (Ŏ z) L
 let d:(G:O)≤ D^2:=by change((Z^L:W):O)≤(z^L)^2;rw[j3,← Ġ];simpa[← Ġ,ñ 2 L] using Ħ (Ü Z) e L
 let j:z≤ G:=(ó (show z≤ D by simpa[D] using DJ (by linarith:1≤ z) (show 1≤ L by omega)) a)
 let f:=p X (mod_cast (show 1<X by omega))
 refine⟨j,?_,?_⟩
 · apply f.1.ge.trans
   exact Ek (Ú g a) (Fm (by linarith))
 · apply ó _ f.2
   apply Ï _ (rpow_nonneg (Ü _) _)
   change((G^4:W):O)^A≤ D^(8*A)
   rw[j3,← Ġ]
   simpa[← Ġ,show 2*(4*A)=8*A by omega] using Ħ (Ü G) d (4*A)
end Ď
namespace ą.ċ
open Finset ē Ĉ Ď
noncomputable def hO (q X r h:W):Λ:=if nz:q=0 then 0 else haveI:Φ q:=⟨nz⟩;gz q X r h
def ŭ {Z:Type*}(I:À Z)(M b:Z→ W)(k X H G:W)(a:ć):O:=let β:=400*(k:O)^2
 ∑h∈Ä 1 H,‖∑d∈Đ true β G a,∑i∈I,∑r∈đ (M i) (b i) k d,((en true β G a d/(M i*d:W):O):Λ)*hO (M i*d) X r h‖
lemma ie {ι:Type*}(I)(M b:ι→ W)(K:∀i∈I,0<M i)(g:ć)(P:∀p∈g,Ψ p)(R:g.Nodup)(D G k X H:W)(N s:O)(J:12≤ k)(V:2*k<D)(L:1000*(k)≤ Δ D)(T:1≤ G)(w:g.Pairwise (·>·))(ε:(D:O)<N)(u:∀p∈g,D<p∧(p:O)≤ N)(U:∀i∈I,∀p∈g,Ã (M i) p)(v:400*(k)^2+2≤ Δ G/Δ N)(m:∀i∈I,M i≤ s)(y:∀i∈I,2*H<M i)(S:Ą)(Y:S⊆Â X (2*X))(A:∀n∈S,∀p∈g,¬n%p<k)(B:∀n∈S,∃i∈I,n≡b i [MOD M i]):(X:O)*#S≤(∑i∈I,(M i:O)⁻¹)*(4*(X:O)^2*ā k g+s^2*(G:O)^3/(H+1))+2*ŭ I M b k X H G g:=by
 let β:=400*(k:O)^2;let Z:=S.image (λ n:W↦(n:Ξ));have card:#Z=#S:=kI _ Nat.cast_injective;have Q:=fJ I M b K g P R D G k X H N s J V L T w ε u U v m X Z (by grind)
  (by intro a γ p ζ;obtain⟨n,α,rfl⟩:=ý.1 γ;simpa only[Gm,k2] using A n α p ζ) (by intro a γ;obtain⟨n,α,rfl⟩:=ý.1 γ;obtain⟨i,δ,eq⟩:=B n α;exact⟨i,δ,by simpa only[Gm,Bk] using eq⟩);let l:=I×ˢ Đ true β G g;let C:=l.sigma (λ e↦đ (M e.1) (b e.1) k e.2);let q:=λ c:C↦M c.1.1.1*c.1.1.2;have f (c:C):=Ŕ.1 (mem_sigma.1 c.2).1;let E (c:C):Φ (q c):=⟨(Î (K _ (f c).1) (ť true β G g P _ (f c).2).1).ne'⟩;let z:=λ c:C↦(c.1.2:Γ (q c));let t:=λ c:C↦en true β G g c.1.1.2/(q c:O);let F:=λ c (h:Γ (q c))↦(t c:Λ)*(ž (h*z c)*ď (X:Ξ) (2*X) h*conj (ď 0 X h));have x:=fP Ų q z t X H X (by intro c _;exact(y _ (f c).1).trans_le (j9 _ (ť true β G g P _ (f c).2).1));change ‖∑c:C,∑h∈ŋ _ univ,F c h‖≤2*∑j∈Ä 1 H,‖∑c:C,F c (j:Γ (q c))‖ at x;have eq j:(∑c:C,F c (j:Γ (q c)))=∑d∈Đ true β G g,∑i∈I,∑r∈đ (M i) (b i) k d,((en true β G g d/(M i*d:W):O):Λ)*hO (M i*d) X r j:=by
  let o:=λ (e:(_p:ι×W)×W)↦((en true β G g e.1.2/(M e.1.1*e.1.2:W):O):Λ)*hO (M e.1.1*e.1.2) X e.2 j;have point c:F c (j:Γ (q c))=o c.1:=by simp only[o,F,z,t,q,hO,dif_neg (E c).out,gz]
  rw[Á rfl (λ c _↦point c),nO C o]
  rw[a5]
  rw[FW,ç]
 simp_rw[eq] at x
 rw[← card]
 apply Q.trans
 apply û ī
 simpa only[F,ŭ,Ë] using x
end ą.ċ
namespace Ď
open Finset Filter Real ą Ĉ ą.ċ
lemma ig (k l Q b B w a F:W)(T:0<F)(o:0<Q)(bp:0<B)
  (V:12≤ k)(U:2*k<w)(H:1000*(k:O)≤ Δ w)(y:O)(lp:0<y):
  ∀ᶠ X:W in bg,
  let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
  ∀(α:Ā l) (i K hi G:W) (N:ć) (S E:Ą)
   (I:À ((_v:Ā l)×W)) (J:((_v:Ā l)×W)→ Ą),
  let M:=λ c:(_v:Ā l)×W↦(Q*∏j,c.1 j)*c.2
  let t:=ŝ Q b i α
  I⊆Ŷ Q b B X Z K hi α→(∀c∈I,#(J c)≤ F)→
  0<G→(w:O)<z→ z≤ G→400*(k:O)^2+2 ≤ Δ G/Δ z→
  2*(G^4)*B ≤ X→ N.Pairwise (· > ·)→
  (∀p∈N,Ψ p∧w<p∧(p:O)<z∧Ã Q p)→
  y/(Δ X)^k ≤ ā k N→((X:O)/Q)*(ā k N/8) < #S→
  E⊆Â X (2*X)→(∀n∈E,∀p∈N,¬n%p<k)→
  (∀n∈E,∃c∈I,(Ű (J c))∧n≡t c [MOD M c])→
  (X:O)*#E < X*#S/(64*(a+1))+2*ŭ (I.sigma J) (λ c↦M c.1) (λ c↦t c.1) k X (G^4) G N:=by
 filter_upwards [A3.fK k l B Q (F*(a+1)-1) bp o y lp] with X η
 intro z Z α i K hi G N S E I J M t sub υ gp wz zg φ ψ β ω γ δ es χ ο
 let q:=AO (λ _:Fin l↦ck Z (2*X))
 let D:=λ v:Ā l↦∏j,v j
 let u:=λ v↦(ŋ (λ e↦ă Z e∧X<B*(D v*e)∧8*B≤ e) (Ä 1 (2*X/D v)))
 let m:=∑v∈q,∑e∈u v,((Q*(D v*e):W):O)⁻¹
 let d:=λ c:(_v:Ā l)×W↦(D c.1)*c.2
 have data c (ε:c∈I):=mem_sigma.1 (sub ε)
 have row c (ε:c∈I):c.1∈q:=(Θ.1 (data c ε).1).1
 have dp c (ε:c∈I):0<D c.1:=
  AA λ j _↦(ę.1 (Ĳ.1 (row c ε) j)).1
 have bounds c (ε:c∈I):0<c.2∧d c≤2*X∧X<B*d c:=by let p:=Θ.1 (data c ε).2;let ⟨τ,ξ⟩:=É.1 p.1;exact ⟨τ,by simpa[d,ñ c.2] using (Ĭ (dp c ε)).1 ξ,p.2.2.1⟩
 have eq c:M c=Q*d c:=l6 ..;have pos c (ε:c∈I):0<M c:=Î (Î o (dp c ε)) (bounds c ε).1;have small c (ε:c∈I):2*G^4<M c:=by let K:=ψ.trans_lt (bounds c ε).2.2;rw[ñ B] at K;exact(Nat.lt_of_mul_lt_mul_right K).trans_le ((eq c) ▸ Gh _ o)
 have cp c (ε:c∈I) p (ι:p∈N):Ã (M c) p:=by
  let ⟨ζ,_,ρ,σ⟩:=ω p ι
  let R:=Ţ.2 ρ
  let Y:Ã (D c.1) p:=Ã.prod_left λ j _↦
   (ζ.coprime_iff_not_dvd.2 ((λ j↦(ę.1 (Ĳ.1 (row c ε) j)).2.2) j p ζ R)).symm
  exact(σ.mul_left Y).mul_left ((ζ.coprime_iff_not_dvd.2
   ((Θ.1 (data c ε).2).2.1 p ζ R)).symm)
 have modBound c (ε:c∈I):(M c:O)≤2*(Q:O)*X:=by
  rw[eq];exact_mod_cast(show Q*d c ≤ 2*Q*X by simpa[l8 Q 2,l6] using ï Q (bounds c ε).2.1)
 let L:=ie (I.sigma J) (λ c↦M c.1) (λ c↦t c.1)
  (λ c ε↦pos _ (mem_sigma.1 ε).1) N (λ p ι↦(ω p ι).1) (dh β)
  w G k X (G^4) z (2*(Q:O)*X) V U H gp β wz
  (λ p ι↦⟨(ω p ι).2.1,(ω p ι).2.2.1.le⟩)
  (λ c ε↦cp _ (mem_sigma.1 ε).1) φ (λ c ε↦modBound _ (mem_sigma.1 ε).1)
  (λ c ε↦small _ (mem_sigma.1 ε).1) E es χ (by intro n ν;let ⟨c,ε,⟨r,hr⟩,eq⟩:=ο n ν;exact ⟨⟨c,r⟩,mem_sigma.2 ⟨ε,hr⟩,eq⟩)
 let f:I⊆q.sigma u:=by intro c ε;let ⟨h,θ,μ,κ,_⟩:=Θ.1 (data c ε).2;exact mem_sigma.2 ⟨row c ε,Θ.2 ⟨h,θ,μ,κ⟩⟩
 let s:(∑c∈I,(M c:O)⁻¹) ≤ m:=by
  apply(Fn f (λ _ _ _↦inv_nonneg.2 (Ü _))).trans_eq
  rw[a5]
  simp[eq,d,m]
 let P:=ő k N (λ p ι↦U.trans (ω p ι).2.1)
 let x:0<(F:O):=mod_cast T;let A:((F*(a+1)-1:W):O)+1=F*((a:O)+1):=mod_cast Nat.sub_add_cancel (Î T (Nat.succ_pos a));let C:(∑c∈I.sigma J,((M c.1:W):O)⁻¹) ≤ F*m:=by rw[a5];apply ó _ (Ê s x.le);rw[Ë];apply Å;intro c ε;simp[ò,ì];exact Ï (mod_cast υ _ ε) (by positivity)
 apply L.trans_lt;apply add_lt_add_left;apply(Ï C (by positivity)).trans_lt
 rw[ô]
 let g:=nP (η G (ā k N) #S zg γ δ) x
 rw[A] at g
 convert g using 1
 field_simp
lemma c9 (k Q b B w:W)(o:0<Q)(bp:0<B)(D:12≤ k)(y:2*k<w)(t:1000*(k:O)≤ Δ w)(q:O)(lp:0<q):∀ᶠ X:W in bg,let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
  ∀(ξ ρ G:W)(H:ć)(S:Ą)(g:Ā k),let d:=λ i:Fin k↦(ŋ (λ c↦c.1 i=1) (Ŷ (l:=k) Q b B X Z ξ ρ á));let M:=λ c:(_v:Ā k)×W↦(Q*∏j,c.1 j)*c.2;let a:=λ i:Fin k↦ŭ (d i) M (ŝ Q b i.1 á) k X (G^4) G H;let E:=S.filter λ n↦∃u,Ŭ B k n g u∧(∀j,u j≤ ρ)∧∃i,ξ<u i
  0<G→(w:O)<z→ z≤ G→400*(k:O)^2+2≤ Δ G/Δ z→2*G^4*B≤ X→8*B≤ ξ+1→ H.Pairwise (·>·)→(∀p∈H,Ψ p∧w<p∧(p:O)<z∧Ã Q p)→(∀p:W,Ψ p→ Z≤ p→ Ã Q p)→ q/(Δ X)^k≤ ā k H→((X:O)/Q)*(ā k H/8)<#S→(∏j,g j)=AU k→ S⊆Â X (2*X)→(∀n∈S,∀p∈H,¬n%p<k)→(∀n∈S,k≤ n∧n≡b [MOD Q]∧Ð (ź n k)∧ă Z (ź n k)∧∀j:Fin k,g j∣n-j)→64*(∑i,a i)≤(X:O)*#S→16*#E<#S:=by
 filter_upwards [ig k k Q b B w k 1 (by decide) o bp D y t q lp,ĝ 1] with X est xp;intro z Z ξ ρ G H S g d M a E gp wz ψ θ sh υ η χ φ τ β ω δ κ ο γ;let A:=λ i↦S.filter λ n↦∃u,Ŭ B k n g u∧(∀j,u j≤ ρ)∧ξ<u i;have one i:(X:O)*#(A i)<X*#S/(64*((k:O)+1))+2*a i:=by
  let f:=λ _:(_v:Ā k)×W↦({0}:Ą)
  let J:=est á i.1 ξ ρ G H S (A i) (d i) f (ĭ ..) (by simp[f]) gp wz ψ θ sh η χ τ β (ó (ĭ ..) δ) (λ n ε↦κ n (ĭ _ _ ε)) (by intro n ε;let ⟨σ,u,ι,ν,μ⟩:=Θ.1 ε;let ⟨kn,cn,sq,r,dg⟩:=ο n σ;let ⟨c,hc,eq,e⟩:=ga kn ω dg ι sq r cn (à.1 (δ σ)) i ⟨μ,ν i⟩ υ φ;exact⟨c,Θ.2 ⟨hc,eq⟩,singleton_nonempty _,e⟩)
  simpa only[a,ŭ,f,a5,sum_singleton] using J
 let s:E⊆univ.biUnion A:=by intro n ε;let ⟨σ,u,h,ν,i,μ⟩:=Θ.1 ε;exact zk.2 ⟨i,ë _,Θ.2 ⟨σ,u,h,ν,μ⟩⟩
 let card:(#E:O)≤∑i:Fin k,(#(A i):O):=mod_cast (Þ s).trans jt;let m:(X:O)*#E≤∑i:Fin k,((X:O)*#S/(64*((k:O)+1))+2*a i):=by apply(Ê card (Ü (α:=O) X)).trans;rw[Ë];exact Å λ i _↦(one i).le
 rw[ł,ò,ì,card_univ,FZ,← Ë] at m;let v:0<(X:O):=mod_cast xp;let F:=ő k H (λ p ζ↦y.trans (χ p ζ).2.1);let C:=(jd (Ŋ v (mod_cast o)) (Ŋ F (by norm_num))).trans β;let f:(k:O)*((X:O)*#S/(64*(k+1)))≤ X*#S/64:=by rw[← mul_div_assoc,DU (by positivity) (by norm_num)];linarith only[í v.le C.le]
 let x:(X:O)*(16*#E)<(X:O)*#S:=by linarith only[m,f,γ,jd v C]
 exact_mod_cast(oc x v.le)
lemma d8 (k t Q M g u:W)(f:Ā k)(i:3≤ k)(l:M≤ t)(h:g≤ t)(m:u≤ t^1200)(e:∀j,f j≤(t^600)^3):
   let s:=M*g*∏j,f j;let c:=1800*k+1202
   0<s*u→ Q≤(Q/(s*u)+1)*t^c∧c+1≤600*k^96:=by
 intro s c pos
 let prod:(∏j,f j)≤ t^(1800*k):=by simpa[← Ġ,prod_const,card_univ,FZ] using (prod_le_prod' (s:=Ų) (λ j _↦e j))
 let a:s*u≤ t^c:=by calc _≤(t*t*t^(1800*k))*t^1200:=ö (ö (ö l h) prod) m
     _=_:=by rw[show t*t=t^2 by ring,← ü,← ü];congr 1;omega
 let n:=Gf Q (s*u)
 let o:=AH Q pos
 constructor
 · apply ó _ (ï _ a)
   rw[Nat.add_mul,Nat.one_mul,ñ (Q/(s*u))]
   omega
 · let d:=î (n:=k) (by omega) (by decide:3≤96)
   let p:=As i 2
   let b:=ġ k p
   change 9*k≤ k^3 at b
   omega
end Ď
namespace ą.ċ
open Finset Real
lemma f6 {k:W}(i:Fin k)(v:Ā k)(a M h R N:W)
  [Φ M](o:∀j,a≡j.1 [MOD v j])
  (e:∀j,∀p:W,Ψ p→ p∣v j→ k≤ p):
  let D:=∏j∈Ź univ i,v j
  ∀[Φ D],Ã M D→ Ð D→(∀p∈Ò D,2<p)→
  ∀(P:Ą) (_:∀p∈P,Ψ p),
  let r:=λ J:Ą↦∏p∈J,p
  let c:=(l0 P).filter λ J↦r J≤ R∧Ã (r J) (M*D)
  let b:=λ J↦(h:Γ (M*D))*((a:Γ (M*D))-i.1)*(r J:Γ (M*D))⁻¹
  ∀(L:Ą→ Ξ) (m:Ą→ W) (α:Ą→ Λ),
   (∀J∈c,‖α J‖≤1)→(∀J∈c,m J≤ N)→
   ‖∑J∈c,α J*ŗ (M*D) (b J) (L J) (m J)‖ ≤
   R*((Δ (M*D:W)+(N:O)/(M*D:W))*
    (4^#(Ò D)*sqrt D*sqrt (h.gcd D)*M)):=by
 intro D μ δ ι ζ P γ r c b L m α θ β
 have g {J} (n:J∈c):=Θ.1 n
 have y {J} (n:J∈c):∀p∈J,Ψ p:=λ p z↦
  γ p (mem_powerset.1 (g n).1 z)
 have card:=by
  have f:c.image r⊆Ä 1 R:=by intro u ε;obtain ⟨J,n,rfl⟩:=ý.1 ε;exact É.2 ⟨AA (λ p z↦(y n p z).pos),(g n).2.1⟩
  have s:Ef r c:=by intro J η K κ t;simpa[r,m0 (y η),m0 (y κ)] using (Ö Ò t)
  simpa [card_image_of_injOn s] using Þ f
 let F:=(RingHom.snd (Γ M) (Γ D)).comp (õ δ).toRingHom;let l:é ((a:Γ D)-i.1):=by
  let d:=(Fg ..).2 (aM i o e)
  rcases jD i.1 a with le|le
  · simpa [Ff le,Ep le] using d
  · simpa [Fe le,Ep le] using d.neg
 let C:=4^#(Ò D)*sqrt D*sqrt (h.gcd D)*M;let K:=(Δ (M*D:W)+(N:O)/(M*D:W))*C;let w:0≤ K:=by let lg:=m4 (M*D);positivity
 apply(å ..).trans
 calc
  _ ≤∑_J∈c,K:=by
   apply Å
   intro J n
   let t:(õ δ (b J)).2=
     (h:Γ D)*(((a:Γ D)-i.1)*F ((r J:Γ (M*D))⁻¹)):=by change F (b J)=_;simp[b,za,EW,DF,ô]
   rw[æ]
   apply(Gl (ã _) (θ _ n)).trans
   apply(xQ M D h δ ι ζ (b J) _ (l.mul ((Fa _ (k4 _ ((Fg ..).2 (g n).2.2))).map F)) t (L J) (m J)).trans
   dsimp[K,C]
   gcongr
   exact_mod_cast β _ n
  _ ≤ R*K:=by simpa using Ï (Nat.cast_le.2 card:(#c:O)≤ R) w
end ą.ċ
namespace Ď
open Finset ą
end Ď
namespace ą.ĉ
open Finset ċ
lemma it {C:Type*}[jf C]
   (s N:W)(sp:0 < s)(F:W→ C):
   let g r:=if r < N then (N-1-r)/s+1 else 0
   (∑n∈Æ N,F n)=∑r∈Æ s,∑j∈Æ (g r),F (r+s*j):=by
 intro g
 have ltlen r j:j < g r↔r+s*j < N:=by
   dsimp[g]
   split_ifs with h
   · rw[h4,Ĭ sp,ñ j s]
     omega
   omega
 symm
 rw[Finset.sum_sigma']
 apply sum_bij (λ c _↦c.1+s*c.2)
 · simp_all
 · intro a k b i eq
   have f {c:(_r:W)×W} (hc:c∈(Æ s).sigma (λ r↦Æ (g r))):c.1<s:=
     è.1 (mem_sigma.1 hc).1
   let e:=Ö (· % s) eq
   simp[Nat.add_mul_mod_self_left,ĳ (f k),ĳ (f i)] at e
   let d:=Ö (· /s) eq
   simp[Nat.add_mul_div_left _ _ sp,AG (f k),AG (f i)] at d
   grind
 · intro n l
   refine ⟨⟨n%s,n/s⟩,mem_sigma.2 ⟨è.2 (AH _ sp),è.2 ((ltlen ..).2 ?_)⟩,Gf ..⟩
   simpa[Gf] using è.1 l
 · intro _ _
   rfl
lemma iw {n u p}(un:Ã u n)(b:p∣n):
  (ů u n:Γ p)=(u:Γ p)⁻¹:=by
 symm
 apply FV
 let a:=BI u n
 rw[un.gcd_eq_one] at a
 let h:=Ö (λ x:Ξ↦(x:Γ p)) a
 push_cast at h
 simpa[(k6 ..).2 b,zero_mul,DP] using h.symm
lemma iy {k q n h a:W}(m:(Ψ q))(f:q∣n)
   (kp:k≤ q)(i j:Fin k)(l:i≠j)(e:a≡j.1 [MOD q])
   (o:0<h)(g:h<q):
   let b:=λ u:W↦(h:Ξ)*((a:Ξ)-i.1)*ů u n
   (∀u:W,Ã u n→(b u:Γ q)≠0)∧
   ∀u w:W,Ã u n→ (Ã w n)→ u<q→ w<q→ u≠w→
     ((b u-b w:Ξ):Γ q)≠0:=by
 intro b
 let:Í (Ψ q):=⟨m⟩
 let c:(h:Γ q)*((a:Γ q)-i.1)≠0:=by
   apply Ō
   · rw[Ne,k6]
     exact λ d↦g.not_ge (Az o d)
   · apply EU.2
     rw[(Bk ..).2 e,ne_eq,EK,
         ĳ (j.isLt.trans_le kp),ĳ (i.isLt.trans_le kp)]
     omega
 have proj u (p:(Ã u n)):(b u:Γ q)=
     ((h:Γ q)*((a:Γ q)-i.1))*(u:Γ q)⁻¹:=by simp[b,Int.cast_mul,Gm,j0,iw p f]
 constructor
 · intro u p
   rw[proj _ p]
   exact Ō c (EV ((Fg ..).2 (p.coprime_dvd_right f)).ne_zero)
 · intro u w p r uq s uw
   rw[j0,proj _ p,proj _ r,← mul_sub]
   apply Ō c
   apply EU.2
   rw[ne_eq,inv_inj,EK,ĳ uq,ĳ s]
   exact uw
lemma iz (s N Y:W)(sp:0<s)
  (a:N/s+1 ≤ Y)(F:Ξ→ Λ)(K)(A)
  (b:∀r:Ξ,∀m≤ Y,‖∑j∈Æ m,F (r+s*(j:Ξ))‖ ≤ K):
  ‖∑n∈Æ N,F (A+n)‖ ≤ s*K:=by
 rw[it s N sp]
 apply(å ..).trans
 calc
  _ ≤∑_r∈Æ s,K:=by
   apply Å
   intro r _
   let c:(if r<N then (N-1-r)/s+1 else 0) ≤ Y:=by
    split_ifs
    · exact(ó (BF (j5 (Ev .. |>.trans (Ev ..))) _) a)
    · omega
   simpa[Br,š,← mi] using b (A+r) _ c
  _=_:=by simp
lemma iA {Q s u t c e:W}(tu:1<t)(up:0<u)
  (g:c+1≤ e)(f:t^e≤ Q)(a:Q≤(Q/(s*u)+1)*t^c):
  s*(Q/(s*u)+1) ≤ 2*(Q/u):=by
 let su:s*u≤ Q:=by
  by_contra! h
  rw[AG h,Nat.zero_add,Nat.one_mul] at a
  exact(AN tu (show c<e by omega)).not_ge (ó f a)
 let d:Q/(s*u)=(Q/u)/s:=by rw[Nat.div_div_eq_div_mul,ñ s u]
 rw[d,Ao,Nat.mul_one,ñ s]
 exact(AM (j7 ..) ((Ĭ up).2 su)).trans_eq (Nat.two_mul _).symm
lemma b1 (t k Q M g J q:W)(f:Ā k)
   (σ:3≤ k)(ι:4≤ t)(κ:2^k≤ t)(ξ:M≤ t)(χ:g≤ t)
   (Z:0<J)(φ:J≤ t^1200)(ν:∀j,f j≤(t^600)^3)
   (S:(Ψ q))(y:ć)(ψ:∀p∈y,Ψ p)
   (μ:y.Nodup)(C:q∉y)(R:(Ñ y)≤ k)
   (e:t^600≤ q∧t^(600*k^96)*q≤ Q)
   (D:∀p∈y,t^600≤ p∧t^(600*k^96)*p≤ Q)
   (i j:Fin k)(ij:i≠j)(a h:W)(V:a≡j.1 [MOD q])
   (kp:k≤ q)(ω:0<h)(υ:h<q)(L:Ξ)(m:W)(P:m≤ Q/J):
   let s:=M*g*∏i,f i
   let d:=Ĵ q y
   ∀[Φ s] [Φ d],Ã s d→
     let b:=λ u:W↦(h:Γ (s*d))*((a:Γ (s*d))-i.1)*(u:Γ (s*d))⁻¹
     let K:=24*((Q/J:W):O)*(t:O)^(-(1/(2:O)^k))
     (∀u:W,(Ã u (s*d))→‖ŗ (s*d) (b u) L m‖≤ K)∧
     ∀(U:Ą) (α:W→ Λ) (β:Ξ→ Λ),
       (∀u∈U,u<q∧(Ã u (s*d)))→
       (∀u∈U,‖α u‖≤1)→(∀x∈Â L (L+m),‖β x‖≤1)→
       ‖∑x∈Â L (L+m),β x*∑u∈U,α u*Ċ (s*d) (b u) x‖^2 ≤
         m*(#U*m+#U^2*K):=by
 intro s d ns nz ζ b K
 let Y:=Q/(s*J)+1
 let ρ:=(t:O)^(-(1/(2:O)^k))
 have ⟨γ,δ⟩:=Ď.d8 k t Q M g J f σ ξ χ φ ν
   (Î (a2 s) Z)
 let N:=
   (j9 _ S.pos).trans e.2
 let T:=iA (by omega:1<t) Z δ N γ
 let o:m/s+1≤ Y:=by
   dsimp[Y]
   rw[ñ s J,← Nat.div_div_eq_div_mul Q J s]
   exact BF (j5 P) 1
 let G (v:Ξ) (nv:(v:Γ q)≠0):‖ŗ (s*d) v L m‖≤ K:=by
   let F:=λ x:Ξ↦Ċ (s*d) (v:Γ (s*d)) (x:Γ (s*d))
   let H (r:Ξ) (n:W) (hn:n≤ Y):
       ‖∑j∈Æ n,F (r+s*(j:Ξ))‖ ≤ 12*Y*ρ:=by
     let X:=b9 t k (1800*k+1202) Q Y q s ι κ δ γ S y ψ μ C R
       e D v r 0 nv n hn ζ
     rw[cX (λ x:Ξ↦F (r+s*x)) 0 n] at X
     simpa only[Dt] using X
   let io:Â L (L+m)=Ø (L+1) (L+1+m):=by ext x;simp only[à,Aw];omega
   change ‖∑x∈Â L (L+m),F x‖ ≤ _
   rw[io,cX]
   apply (iz s m Y (a2 _) o F (12*Y*ρ) (L+1) H).trans
   let E:(s:O)*Y ≤ 2*(Q/J:W):=mod_cast T

   linarith only[Ï E (show 0≤ ρ by positivity)]
 let B:=λ u:W↦(h:Ξ)*((a:Ξ)-i.1)*ů u (s*d)
 have eq u (ε:(Ã u (s*d))):(B u:Γ (s*d))=b u:=by simp[B,b,Int.cast_mul,j0,Gm,iw ε (dvd_refl _)]
 let τ:q∣d:=by rw[show d=y.prod*q from fH ..];exact Ň ..
 let l:=iy S (τ.trans (Ň d s)) kp i j ij V ω υ
 constructor
 · intro u ε
   rw[← eq _ ε]
   exact G (B u) (l.1 u ε)
 · intro U α β qu ha ο
   apply(dX (s*d) U L m b α β ha ο).trans
   gcongr
   calc
     _ ≤∑u∈U,∑_w∈Ź U u,K:=by
       apply Å
       intro u η
       apply Å
       intro w θ
       let A:=qu w (FI θ)
       rw[← eq _ (qu u η).2,← eq _ A.2,← j0]
       exact G (B u-B w) (l.2 u w (qu u η).2 A.2 (qu u η).1 A.1 (Bw θ).symm)
     _ ≤∑_u∈U,∑_w∈U,K:=by
       apply Å
       intro u _
       apply Fn (erase_subset ..)
       intros
       positivity
     _=_:=by simp[Eh,ô]
end ą.ĉ
namespace Ď
open Finset Ĉ Real Filter
lemma iB {J:Type*}(a:À J)(k H G:W)
  (gp:1≤ G)(e:ć)(g:∀p∈e,Ψ p)(c:e.Pairwise (· > ·))
  (F:Fin k→ W→ W→ W→ J→ Λ)(K:O)(m:0≤ K):
  let Z:=400*(k:O)^2;let D:=Đ true Z G e;let V:=λ d↦đ 1 0 k d
  (∀i,∀h∈Ä 1 H,∀d∈D,∀v∈V d,∀j∈a,‖F i h d v j‖≤ K)→
   (∑i,∑h∈Ä 1 H,‖∑d∈D,(en true Z G e d:Λ)*
    ∑v∈V d,∑j∈a,F i h d v j‖) ≤ (k:O)*H*G^2*#a*K:=by
 intro Z D V t
 let f:D⊆Ä 1 G:=by
  intro d n
  let b:=jQ true Z G e (by positivity) g c
   (mod_cast gp) (by simp) d n
  exact É.2 ⟨b.1,mod_cast b.2⟩
 let l:#D≤ G:=(Þ f).trans_eq (by simp)
 have one i h (r:h∈Ä 1 H):‖∑d∈D,(en true Z G e d:Λ)*
   ∑v∈V d,∑j∈a,F i h d v j‖ ≤ (G:O)^2*#a*K:=by
  apply(å ..).trans
  calc
   _ ≤∑_d∈D,(G:O)*(#a*K):=by
    apply Å
    intro d n
    rw[æ]
    apply(Gl (ã _) (by simpa[DA,DD] using er true Z G e g (dh c) d)).trans
    apply(å ..).trans
    calc
     _ ≤∑_v∈V d,∑_j∈a,K:=by apply Å;intro v s;exact(ó (å ..) (Å (t i h r d n v s)))
     _ ≤ _:=by
      simp[ò,ì]
      gcongr
      exact_mod_cast(fj 1 0 k d (by decide)).trans (É.1 (f n)).2
   _ ≤ _:=by simp[ò,ì,Eh,ô];gcongr
 calc
  _ ≤∑_i:Fin k,∑_h∈Ä 1 H,(G:O)^2*#a*K:=
   Å λ i _↦Å λ h r↦one i h r
  _=_:=by simp[ô]
lemma dd (k Q p:W)(i:0<Q)(L b Z:O)
  (lp:0<L)(a:0<b)(c:0<Z):
  ∀ᶠ X:W in bg,∀v S:O,
   b/(Δ X)^k≤ v→((X:O)/Q)*(v/8)<S→
   64*(L*(Δ X)^p*(X:O)^2*(X:O)^(-Z)) < X*S:=by
 let e:0<512*(Q:O)*L:=by positivity
 let d:=((Gc ((p+k:W):O) c).tendsto_div_nhds_zero.comp
  EG).eventually_lt_const (Ŋ a e)
 filter_upwards [d,ĝ 2] with X g j
 intro v S m l
 let xp:0<(X:O):=by positivity
 let h:=by simpa only[EX,Ay] using g
 let f:512*(Q:O)*L*(Δ X)^p*(X:O)^(-Z) ≤ v:=by
  apply ó _ m
  apply(ÿ (ħ (zy (mod_cast (show 1<X by omega))) _)).2
  calc
   _=((Δ (X:O))^(p+k)/(X:O)^Z)*(512*(Q:O)*L):=by rw[iL xp.le,ü,zh];ring
   _ ≤ b:=(ÿ e).1 h.le
 apply DW _ (nP l xp)
 convert (Ê f (show 0≤(X:O)^2/(8*Q) by positivity)) using 1
 all_goals field_simp
 all_goals ring
lemma b3 (A m p:W)(b:O)(bp:0<b)(c:b<3):
  ∀ᶠ k:W in bg,∀(Q:W) (C f:O),0<Q→0<C→0<f→
   ∀ᶠ X:W in bg,
   let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊;let G:=Z^(400*k^2+2);let H:=G^4
   ∀v S d:O,f/(Δ X)^k≤ v→((X:O)/Q)*(v/8)<S→
    d ≤ C*(Δ X)^p*(X:O)^2*((H:O)^A*(X:O)^(-(1/((k:O)^m*b^k))))→
    64*d<X*S:=by
 filter_upwards [hL A m b bp c,ĝ 1] with k a j
 intro Q C f i l lp
 let kp:0<(k:O):=mod_cast j
 filter_upwards [a,dd k Q p i C f (1/(2*(k:O)^m*b^k)) l lp (by positivity),ĝ 2] with X size fit hx
 intro Z G H v S d e g h
 apply DW _ (fit v S e g)
 apply Ê (h.trans ?_) (by norm_num)
 apply Ê _ (by positivity)
 tauto
lemma g5:
   ∀ᶠ k:W in bg,∀(Q B:W) (C ν:O),0<Q→0<B→0<C→0<ν→
     ∀ᶠ X:W in bg,
     let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊
     let G:=Z^(400*k^2+2)
     let H:=G^4
     let β:=400*(k:O)^2
     let I:=Æ (zt 2 (2*X)+1)
     let b:=I×ˢ (I×ˢ I)
     ∀(y:ć) (v S:O) (F:Fin k→ W→ W→ W→ W×W×W→ Λ),
     (∀p∈y,Ψ p)→ y.Pairwise (· > ·)→
     ν/(Δ X)^k≤ v→((X:O)/Q)*(v/8)<S→
     (∀i,∀h∈Ä 1 H,∀d∈Đ true β G y,∀a∈đ 1 0 k d,∀j∈b,
       ‖F i h d a j‖≤ C*((X:O)*(2*(B:O)+12*Ž*(h:O)*(B:O)^2))*(1+Δ (4*X:O))*d*
         (16*X)*(X:O)^(-(1/(k:O)^201)))→
     64*(∑i,∑h∈Ä 1 H,‖∑d∈Đ true β G y,(en true β G y d:Λ)*
         ∑a∈đ 1 0 k d,∑j∈b,F i h d a j‖) < X*S:=by
 filter_upwards [b3 5 201 4 1 (by norm_num) (by norm_num),ĝ 1] with k ζ kp
 intro Q B C ν ρ bp σ lp
 let z:=C*(2*(B:O)+12*Ž*(B:O)^2)*5*16
 let A:=(k:O)*6^3*z
 let D:0<A:=by positivity
 filter_upwards [ζ Q A ν ρ D lp,ĝ 2] with X ε ι
 intro Z G H β I b y v S F ο γ δ ξ α
 let xp:0<(X:O):=by positivity
 let r:0<Z:=Nat.ceil_pos.2 (d2 xp _)
 let gp:0<G:=ŕ r
 let o:1≤ H:=l1 _ _ gp
 let gh:=by simpa [H] using î (n:=G) gp (by decide:1≤4)
 let lg:Δ 2≤ Δ (X:O):=Ú (by norm_num) (mod_cast ι)
 let q:=cZ
 let lx:0<Δ (X:O):=by linarith
 let n:=zt 2 (2*X)
 let ub:(2:O)^n ≤ 2*X:=mod_cast l9 2 (by omega:2*X≠0)
 let ml:=Ú (by positivity:(0:O)<2^n) ub
 rw[zT,Al (by norm_num) xp.ne'] at ml
 let f:(n:O)+1 ≤ 6*Δ (X:O):=by linarith only[ml,lg,q,í (Ü n) (show 0≤ Δ 2-1/2 by linarith)]
 let g:(#b:O) ≤ (6*Δ X)^3:=by
   simpa only[b,I,card_product,card_range,š,Br,fr,n,ğ,DH,Ĩ,ô] using
     Ħ (by positivity:0≤(n:O)+1) f 3
 let e:Δ (4*X:O)=2*Δ 2+Δ X:=by rw[Al (by norm_num) xp.ne',show (4:O)=2^(2:W) by norm_num,zT];norm_num
 let m:0≤1+Δ (4*X:O):=by rw[e];linarith
 let l:1+Δ (4*X:O)≤5*Δ X:=by rw[e];linarith
 let c:=(X:O)^(-(1/(k:O)^201))
 let K:=z*Δ X*(X:O)^2*(H:O)^2*c
 let w:0≤ K:=by positivity
 apply ε v S _ δ ξ
 apply(iB b k H G gp y ο γ F K w ?_).trans
 · simp only[one_pow,Ŗ]
   calc
     _ ≤ (k:O)*H*(H:O)^2*(6*Δ X)^3*K:=by gcongr
     _=_:=by ring
 · intro i h η d θ a κ j μ
   let dh:=jQ true β G y (by positivity) ο γ (mod_cast gp) (by simp) d θ
   let x:(d:O)≤ H:=dh.2.trans (mod_cast gh)
   let s:(h:O)≤ H:=mod_cast (É.1 η).2
   let t:(1:O)≤ H:=mod_cast o
   let u:2*(B:O)+12*Ž*(h:O)*(B:O)^2 ≤ (2*(B:O)+12*Ž*(B:O)^2)*H:=by
     rw[add_mul]
     apply û
     · exact le_mul_of_one_le_right (by positivity) t
     · linarith only[í (show 0≤12*Ž*(B:O)^2 by positivity) (sub_nonneg.2 s)]
   apply(α i h η d θ a κ j μ).trans
   calc
     _ ≤ C*((X:O)*((2*(B:O)+12*Ž*(B:O)^2)*H))*(5*Δ X)*H*(16*X)*c:=by gcongr
     _=_:=by ring
open ą ą.ċ
lemma iC (k Q b B w:W)(y:0<Q)(bp:0<B)
  (υ:12≤ k)(Y:2*k<w)(N:1000*(k:O)≤ Δ w)(C:O)(lp:0<C):
  ∀ᶠ X:W in bg,
  let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
  ∀(γ hi G:W) (J:ć) (S:Ą) (g:Ā k),
  let d:=λ i:Fin k↦(ŋ (λ c↦c.1 i=1) (Ŷ (l:=k) Q b B X Z γ hi á))
  let a:=λ c:(_v:Ā k)×W↦c.2.divisors.filter (λ r↦γ<r∧γ<c.2/r)
  let M:=λ c:(_v:Ā k)×W↦(Q*∏j,c.1 j)*c.2
  let f:=λ i:Fin k↦ŭ ((d i).sigma a) (λ c↦M c.1) (λ c↦ŝ Q b i.1 á c.1) k X (G^4) G J
  let E:=S.filter λ n↦∃u,Ŭ B k n g u∧(∀j,u j≤ hi)∧∃i r s,u i=r*s∧γ<r∧γ<s
  0<G→(w:O)<z→ z≤ G→400*(k:O)^2+2 ≤ Δ G/Δ z→
  2*G^4*B≤ X→8*B≤ γ+1→ J.Pairwise (· > ·)→
  (∀p∈J,Ψ p∧w<p∧(p:O)<z∧Ã Q p)→
  (∀p:W,Ψ p→ Z≤ p→ Ã Q p)→
  C/(Δ X)^k ≤ ā k J→((X:O)/Q)*(ā k J/8) < #S→
  (∏j,g j)=AU k→ S⊆Â X (2*X)→
  (∀n∈S,∀p∈J,¬n%p<k)→
  (∀n∈S,k≤ n∧n≡b [MOD Q]∧Ð (ź n k)∧ă Z (ź n k)∧∀j:Fin k,g j∣n-j)→
  16*(∑i,f i) ≤ (X:O)*#S→4*#E < #S:=by
 filter_upwards [ig k k Q b B w k (2^(3^k+1)) (by positivity) y bp υ Y N C lp,
  ĝ 2] with X ρ xp
 intro z Z γ hi G J S g d a M f E gp wz zg level sh cut order pr cop den β pg ο rough spec δ
 let A:=λ i↦S.filter λ n↦∃u,Ŭ B k n g u∧(∀j,u j≤ hi)∧∃r s,u i=r*s∧γ<r∧γ<s
 let L:0<z:=d2 (mod_cast (show 0<X by omega)) _
 let R:0<(X:O):=mod_cast (show 0<X by omega)
 let x:=by let H:=wz.trans_le (Ŏ z);exact(show 1<w by omega).trans (mod_cast H)
 let F:=by
  let v:=Ħ L.le (Ŏ z) (3^k);let T:z^(3^k:W)=(X:O):=by rw[← Ay,← Am R.le];simp
  rw[T] at v
  exact_mod_cast v
 let D:2*X ≤ Z^(3^k+1):=by rw[ğ,ñ];exact ö F (by omega)
 have bound i (c:(_v:Ā k)×W) (ξ:c∈d i):
   #(a c) ≤ 2^(3^k+1):=by
  let h:=Θ.1 (mem_sigma.1 (Θ.1 ξ).1).2;let ⟨pos,ι⟩:=É.1 h.1;apply(Þ (ĭ ..)).trans;exact ą.gK x (by omega) h.2.1 ((ι.trans (j6 ..)).trans_lt
   (D.trans_lt (AN x (Nat.lt_succ_self _))))
 have one i:(X:O)*#(A i) < X*#S/(64*((k:O)+1))+2*f i:=by
  apply ρ á i.1 γ hi G J S (A i) (d i) a (ĭ ..) (bound i) gp wz zg level sh order pr den β
   ((ĭ ..).trans ο) (λ n θ↦rough n (ĭ _ _ θ))
  intro n θ;let ⟨μ,u,η,ζ,r,s,κ,ν,σ⟩:=Θ.1 θ;let ⟨ω,φ,sq,ε,ψ⟩:=spec n μ;let V:=κ ▸ ν.trans_le (j9 r (by omega))
  let ⟨c,ξ,ce,T,e⟩:=fX ω pg ψ η sq ε φ (à.1 (ο μ)) i ⟨V,ζ i⟩ cut cop;let q:=ce.trans κ;let m:(Ű (a c)):=by
   refine ⟨r,Θ.2 ⟨BM.2 ⟨q ▸ DN ..,?_⟩,ν,?_⟩⟩
   · omega
   · simpa[q,FE _ (show 0<r by omega)] using σ
  exact ⟨c,Θ.2 ⟨ξ,T⟩,m,e⟩
 let K:E⊆univ.biUnion A:=by intro n θ;let ⟨μ,u,h,ζ,i,r,s,κ,ν,σ⟩:=Θ.1 θ;exact zk.2 ⟨i,ë _,Θ.2 ⟨μ,u,h,ζ,r,s,κ,ν,σ⟩⟩
 let card:(#E:O) ≤∑i:Fin k,(#(A i):O):=mod_cast (Þ K).trans jt;let t:(X:O)*#E ≤∑i:Fin k,((X:O)*#S/(64*((k:O)+1))+2*f i):=by apply(Ê card (Ü (α:=O) X)).trans;rw[Ë];exact Å λ i _↦(one i).le
 rw[ł,ò,ì,card_univ,FZ,← Ë] at t;let P:0<(X:O):=mod_cast (show 0<X by omega)
 let τ:=(jd (Ŋ P (mod_cast y)) (Ŋ (ő k J (λ p hp↦Y.trans (pr p hp).2.1)) (by norm_num))).trans β
 let o:(k:O)*((X:O)*#S/(64*(k+1))) ≤ X*#S/64:=by rw[← mul_div_assoc,DU (by positivity) (by norm_num)];linarith only[í P.le τ.le]
 let U:(X:O)*(4*#E) < (X:O)*#S:=by linarith only[t,o,δ,jd P τ]
 exact_mod_cast(oc U P.le)
lemma iD {A:Type*}[jf A]
   (z T M B D X k:W)(bp:0<B)(dp:0<D)(l:8*B≤ T+1)(F:W→ W→ A):
   let d:=(Ä 1 (2*X/D)).filter λ e↦
     ă z e∧X<B*(D*e)∧8*B≤ e∧T<e∧e≤ k∧Ã M e
   let b:=λ e:W↦(Ł e).filter λ r↦T<r∧T<e/r
   let V:=(ck z k).filter λ r↦T<r∧Ã M r
   let i:=X/(B*D)
   let f:=min (2*X/D) k
   (∑e∈d,∑r∈b e,F e r)=
     ∑r∈V,∑s∈(ŋ (λ s↦r*s∈Â i f) V),F (r*s) r:=by
 intro d b V i f
 have win e:X < B*(D*e)↔i<e:=by rw[Ge (Î bp dp)];grind
 have factor e r (h:r∈b e):r∣e∧e≠0∧T<r∧T<e/r:=by grind
 have prod e r (h:r∈b e):r*(e/r)=e:=
   l7 (factor _ _ h).1
 have forward e (he:e∈d) r (hr:r∈b e):
     r∈V∧e/r∈(ŋ (λ s↦r*s∈Â i f) V):=by
   let ⟨sz,y,w,_,_,u,τ⟩:=Θ.1 he
   let ⟨v,φ,μ,κ⟩:=factor _ _ hr
   have memv a (dv:a∣e) (pos:T<a):a∈V:=Θ.2 ⟨ę.2 ⟨by omega,
     (Az (AC φ) dv).trans u,λ p υ g ι↦y p υ g (ι.trans dv)⟩,pos,τ.coprime_dvd_right dv⟩
   exact ⟨memv r v μ,Θ.2 ⟨memv _ (BP v) κ,by rw[prod e r hr];exact à.2 ⟨(win _).1 w,le_min (É.1 sz).2 u⟩⟩⟩
 have backward r (hr:r∈V) s (hs:s∈(ŋ (λ s↦r*s∈Â i f) V)):
     r*s∈d∧r∈b (r*s):=by
   let ⟨σ,μ,ξ⟩:=Θ.1 hr
   let ⟨vs,η⟩:=Θ.1 hs
   let ⟨ν,κ,ρ⟩:=Θ.1 vs
   let ⟨ε,t⟩:=à.1 η
   let ⟨j,_,χ⟩:=ę.1 σ
   let ⟨sp,_,sr⟩:=ę.1 ν
   let m:=j9 r sp
   refine ⟨Θ.2 ⟨É.2 ⟨Î j sp,(ó t (nk ..))⟩,
     λ p n g v↦(n.dvd_mul.1 v).elim (χ p n g) (sr p n g),
     (win _).2 ε,by omega,by omega,(ó t (min_le_right ..)),ξ.mul_right ρ⟩,?_⟩
   exact Θ.2 ⟨BM.2 ⟨DN ..,(Î j sp).ne'⟩,
     μ,by simpa[FE _ j] using κ⟩
 rw[sum_sigma',sum_sigma']
 apply sum_bij' (λ c _↦(⟨c.2,c.1/c.2⟩:(_:W)×W))
   (λ x _↦(⟨x.1*x.2,x.1⟩:(_:W)×W))
 · intro c ζ
   exact mem_sigma.2 (forward _ (mem_sigma.1 ζ).1 _ (mem_sigma.1 ζ).2)
 · intro x θ
   exact mem_sigma.2 (backward _ (mem_sigma.1 θ).1 _ (mem_sigma.1 θ).2)
 · rintro ⟨e,r⟩ ζ
   simp[prod e r (mem_sigma.1 ζ).2]
 · rintro ⟨r,s⟩ θ
   simp[FE _ ((ę.1 (Θ.1 (mem_sigma.1 θ).1).1).1)]
 · rintro ⟨e,r⟩ ζ
   simp[prod e r (mem_sigma.1 ζ).2]
open ē
lemma iE (z T M B D X n k d i h c:W)
  [Φ M][Φ d](bp:0<B)(dp:0<D)(u:8*B≤ T+1)
  (md:Ã M d)(w:∀p∈Ò d,p<z):
  let l:=(Ä 1 (2*X/D)).filter λ e↦
   ă z e∧X<B*(D*e)∧8*B≤ e∧T<e∧e≤ n∧Ã M e
  let f:=λ e:W↦(Ł e).filter λ r↦T<r∧T<e/r
  let V:=(ck z n).filter λ r↦T<r∧Ã M r
  let m:=λ e:W↦if ζ:Ã M e then (Û ζ c i).1 else 0
  let q:=M*d;let o:=λ v↦(Û md c v).1
  let b:=λ e:W↦
   let x:=((q*e:W):O)⁻¹
   (x:Λ)*(∑j∈Â 0 X,Ķ (Â X (3*X)) (h:Ξ) (i+j) x)
  (∑e∈l,∑_r∈f e,∑a∈đ (M*e) (m e) k d,
   (((((M*e)*d:W):O)⁻¹):Λ)*hO ((M*e)*d) X a h)=
   ∑v∈đ 1 0 k d,∑r∈V,
    ∑s∈(ŋ (λ s↦r*s∈Â (X/(B*D)) (min (2*X/D) n)) V),
    b (r*s)*ž ((h:Γ q)*((o v:Γ q)-(i:Γ q))*(r:Γ q)⁻¹*(s:Γ q)⁻¹):=by
 intro l f V m q o b;let g:=λ (v e:W)↦ž ((h:Γ q)*((o v:Γ q)-(i:Γ q))*(e:Γ q)⁻¹)
 have θ {e:W} (ε:ă z e):Ã e d:=by apply a3;intro p ι κ ν;exact ε p ι (w p (þ.2 ⟨ι,ν,ň d⟩)) κ
 have transform e (η:e∈l):
   (∑a∈đ (M*e) (m e) k d,
     (((((M*e)*d:W):O)⁻¹):Λ)*hO ((M*e)*d) X a h)=
    ∑v∈đ 1 0 k d,b e*g v e:=by
  let ⟨sz,ε,_,_,_,_,me⟩:=Θ.1 η;let:Φ e:=⟨by have:=(É.1 sz).1;omega⟩
  let ae:m e=(Û me c i).1:=jn me;let phase:=ho M e d k X h (m e) c i me (θ ε) md
   (ae ▸ (Û me c i).2.1) (ae ▸ (Û me c i).2.2)
  rw[← Ë];simp only[hO,dif_neg (ň ((M*e)*d))];rw[phase,Ë];apply Á rfl;intro v _;let y:(M*e)*d=q*e:=by ring
  simp only[g,b,o,q,y,cY,i7];ac_rfl
 calc
  _=∑e∈l,∑_r∈f e,∑v∈đ 1 0 k d,b e*g v e:=
   Á rfl λ e η↦Á rfl λ _ _↦transform e η
  _=∑v∈đ 1 0 k d,∑e∈l,∑_r∈f e,b e*g v e:=by
   conv_lhs=>enter [2,e];rw[ç]
   rw[ç]
  _=_:=by
   apply Á rfl;intro v _;rw[iD z T M B D X n bp dp u (λ e _↦b e*g v e)]
   apply Á rfl;intro r ε;apply Á rfl;intro s μ;have unit x (hx:x∈V):é (x:Γ q):=by let ⟨a,_,ζ⟩:=Θ.1 hx;exact(Fg ..).2 (ζ.symm.mul_right (θ (ę.1 a).2.2))
   let t:((r*s:W):Γ q)⁻¹=(r:Γ q)⁻¹*(s:Γ q)⁻¹:=by
    apply FV;rw[š]
    calc
     _=((r:Γ q)*(r:Γ q)⁻¹)*((s:Γ q)*(s:Γ q)⁻¹):=by ring
     _=_:=by rw[FU _ (unit r ε),FU _ (unit s (Θ.1 μ).1),Ĩ]
   simp only[g,t,ô]
lemma iF (k t B D r s Y T E H:W)
   (kp:0<k)(tp:2≤ t)(b:3*B≤ t)
   (a:t^600<r∧t^600<s)(yr:r≤ Y∧Y≤2*r)(ts:s≤ T)
   (i:r*s≤ t^(202*k^100))(j:t^(600*k^100)<B*(D*(r*s)))
   (p:E≤ t^(600*k^100))(d:H^4≤ t^(600*k^100)):
   E≤ T^(k^100)∧(Y+1)*H≤ D∧
   ((t^(600*k^100):W):O)^(1/(k:O)^100)≤ Y:=by
 let n:=k^100
 let U:=t^(202*n)
 let v:0<n:=ŕ kp
 let o:0<t:=by omega
 let sp:=(yP _).trans_lt a.2
 let l:r≤ U:=(ó (j9 r sp) i)
 let up:0<U:=ŕ o
 let f:H≤ t^(150*n):=by
   by_contra! gt
   let m:=Nat.pow_lt_pow_left gt (by decide:4≠0)
   let e:150*n*4=600*n:=by omega
   rw[← Ġ,e] at m
   exact m.not_ge d
 let yb:Y+1≤3*U:=by omega
 let q:B*((Y+1)*H)*(r*s)≤ t^(600*n):=by
   calc
     _≤ B*((3*U)*t^(150*n))*U:=
       ö (ï B (ö yb f)) i
     _=(3*B)*(U*t^(150*n)*U):=by ring
     _≤ t*(U*t^(150*n)*U):=ġ _ b
     _=t^(1+202*n+150*n+202*n):=by simp[U,ü,ĥ];ring
     _≤_:=î o (by omega)
 let c:(Y+1)*H≤ D:=by
   by_contra! sm
   let bp:0<B:=by by_contra! h;simp[Nat.eq_zero_of_le_zero h] at j
   let lt:=Nat.mul_lt_mul_of_pos_right (Gw sm bp) (Î ((yP _).trans_lt a.1) sp)
   rw[l6 B D] at lt
   exact(lt.trans_le q).not_ge j.le
 refine ⟨p.trans ?_,c,?_⟩
 · rw[Ġ]
   exact As (a.2.le.trans ts) _
 · let g:(((t^600)^n:W):O)^(1/(k:O)^100)=(t^600:W):=by
     let eq:((n:O)*(1/(k:O)^100))=1:=by dsimp[n];push_cast;field_simp
     rw[j3,← eF (Ü _)]
     rw[eq,k1]
   change((t^(600*n):W):O)^_≤_
   rw[Ġ,g]
   exact_mod_cast a.1.le.trans yr.1
lemma iH:
  ∀ᶠ k:W in bg,∀ᶠ t:W in bg,
  let X:=t^(600*k^100);let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊;let G:=Z^(400*k^2+2)
  G^4≤ t:=by
 filter_upwards [hL 600 100 1 (by norm_num) (by norm_num),
  ĝ 1] with k i n
 let h:Tendsto (λ t:W↦t^(600*k^100)) bg bg:=nj (by positivity)
 filter_upwards [h.eventually i,ĝ 2] with t l m
 intro X Z G
 let xp:1≤(X:O):=by exact_mod_cast(show 1≤ X by exact l1 _ _ (show 0<t by omega))
 let c:=by simpa only[one_pow,Ŗ] using l.2.2
 let g:(X:O)^(-(1/(2*(k:O)^100)))≤1:=Real.rpow_le_one_of_one_le_of_nonpos xp (neg_nonpos.2 (by positivity))
 rw[iL (by positivity),← zh] at c
 let up:=(Į (d2 (by positivity:0<(X:O)) _)).1 (ó c g)
 let d:((k^100:W):O)*(1/(k:O)^100)=1:=by push_cast;field_simp
 let f:(X:O)^(1/(k:O)^100)=(t:O)^600:=by dsimp only[X];rw[Ġ,j3,← eF (Ü _),d,k1,j3]
 rw[f,Ĩ] at up
 have j {a b e:W} (ne:e≠0) (c:(a:O)^e≤(b:O)^e):a≤ b:=by
  apply(Nat.pow_le_pow_iff_left ne).1
  exact_mod_cast c
 exact j (a:=(G^4)) (b:=t) (e:=600) (by decide) up
lemma iI {k Q b g a:W}(i:Fin k)(v:Ā k)(s:v i=1)
  (o:∃n,n≡b [MOD Q]∧∀j:Fin k,n≡j.1 [MOD v j])
  (l:∀j,∀p:W,Ψ p→ p∣v j→ k≤ p):
  let D:=∏j,v j
  ∀(m:Ã (Q*D) g),
  let c:=Ő Q b á v;let h:=(Û m c a).val;let P:=Q*g*D
  ∀[Φ P],
   let d:=((h:Γ P)-(i.val:Γ P)).val
   (Ã d) D∧(d:Γ P)=(h:Γ P)-i.val:=by
 intro D m c h P x d
 let e:c≡b [MOD Q]∧∀j:Fin k,c≡j.1 [MOD v j]:=by simpa[c,Ő,jn o] using o.choose_spec
 have labels j:h≡j.1 [MOD v j]:=by exact((Û m c a).2.1.of_dvd ((Fx v (ë j)).trans (Ň D Q))).trans (e.2 j)
 let t:=by simpa[s,Ĩ] using AI Ų v (ë i)
 let f:=aM i labels l
 rw[t] at f
 let q:é ((h:Γ D)-i.1):=by
  let u:=(Fg ..).2 f
  rcases jD i.1 h with le|le
  · simpa [Ff le,Ep le] using u
  · simpa [Fe le,Ep le] using u.neg
 let r:(d:Γ P)=(h:Γ P)-i.val:=k7 _
 let w:=by simpa[EW,DF] using (Ö (k3 (show D∣P from Ň ..) (Γ D)) r)
 exact ⟨(Fg ..).1 (w.symm ▸ q),r⟩
end Ď
namespace ą
namespace ċ
open Finset Real
lemma iK (P)[Φ P](l k:À ℕ)
  (c:ℕ→ℕ)(x w n:ℕ)(F:ℕ→ℕ→ Λ)(B)
  (e:n<P)(g:∀m∈k,0 < m∧m≤ n)
  (i:∀u∈l,0 < u∧0 < c u∧c u≤ n)
  (f:∀(a b:ℕ→ Λ),(∀u∈l,‖a u‖≤1)→(∀m∈k,‖b m‖≤1)→
   ‖∑u∈l,a u*∑m∈k,b m*F u m‖≤ B):
  ‖∑u∈l,∑m∈(ŋ (λ m↦ă (c u) m∧u*m∈Â x w) k),F u m‖≤
   (1+Δ P)*((1+Δ P)*B):=by
 let K:=λ u m↦if u*m∈Â x w then F u m else 0
 let j (a b:ℕ→ Λ) (z:∀u∈l,‖a u‖≤1) (y:∀m∈k,‖b m‖≤1):
   ‖∑u∈l,a u*∑m∈k,b m*K u m‖≤(1+Δ P)*B:=by
  let L:=λ u↦min (x/u) n
  let R:=λ u↦min (w/u) n
  let N:=λ u↦R u-L u
  let W:=λ u m↦a u*(b m*F u m)
  have equiv u (r:u∈l) m (p:m∈k):
    m∈Â (L u) (L u+N u)↔u*m∈Â x w:=by let h:=i u r;let up:=g m p;simp[L,N,R,à];rw[ñ u m,← Ge h.1,← Ĭ h.1];omega
  let d:=dB P ({0}:À ℕ) (λ _↦l) (λ _↦k)
   (λ _↦W) (λ _↦L) (λ _↦N) B (λ _ m↦m)
   (λ _ _ m p↦(g m p).2.trans_lt e)
   (λ _ _ u _↦by dsimp[L,N,R];omega) (by
    intro α β hα hβ;simp[sum_singleton];let v:=f (λ u↦α 0 u*a u) (λ m↦β 0 m*b m)
     (λ u r↦by rw[æ];exact DT (hα 0 (by simp) u r) (ã _) (z u r))
     (λ m p↦by rw[æ];exact DT (hβ 0 (by simp) m p) (ã _) (y m p))
    simpa only[W,Ë,ô,mul_left_comm,ê] using v)
  simp only[sum_singleton] at d;apply ó (yQ ?_) d;congr 1;apply Á rfl;intro u r;rw[ð,Ë];apply Á rfl;intro m p;by_cases s:u*m∈Â x w
  · rw[Õ ((equiv u r m p).2 s)];simp only[K,Õ s,W]
  · rw[Ý (mt (equiv u r m p).1 s)];simp only[K,Ý s,mul_zero]
 let d:=fD P ({0}:À ℕ) (λ _↦l) (λ _↦k)
  (λ _↦c) (λ _↦K) n ((1+Δ P)*B) e
  (λ _ _↦g) (λ _ _ u r↦(i u r).2) (by intro a b z y;simpa[sum_singleton] using j (a 0) (b 0) (z 0 (by simp)) (y 0 (by simp)))
 simp at d;apply ó (yQ ?_) d;congr 1;apply Á rfl;intro u _;simp[ð];apply Á rfl;intro m _;by_cases t:ă (c u) m<;>simp[t,K]
lemma iM (P N)[Φ P](U)
  (c:W→ W)(l k)(K:W→ Ξ→ Λ)(E)(g:N<P)
  (h:∀u∈U,0 < u∧0 < c u∧c u≤ N)
  (d:∀(a:W→ Λ) (b:Ξ→ Λ),(∀u∈U,‖a u‖≤1)→
   (∀x∈Â (0:Ξ) (0+N),‖b x‖≤1)→
   ‖∑x∈Â (0:Ξ) (0+N),b x*∑u∈U,a u*K u x‖^2≤ E)
  (α:W→ Λ)(f:∀u∈U,‖α u‖≤1):
  ‖∑u∈U,∑m∈(ŋ (λ m↦ă (c u) m∧u*m∈Â l k) (Ä 1 N)),
   α u*K u (m:Ξ)‖≤(1+Δ P)*((1+Δ P)*sqrt E):=by
 apply iK P U (Ä 1 N) c l k N _ _ g (λ m j↦É.1 j)
  h
 intro A B r p
 let γ:=λ x:Ξ↦B x.toNat
 let e:∀x∈Â (0:Ξ) (0+N),‖γ x‖≤1:=by intro x i;apply p;apply É.2;have:=à.1 i;omega
 let bd:=d (λ u↦A u*α u) γ (λ u n↦by rw[æ];exact DT (r u n) (ã _) (f u n)) e
 apply k0
 apply ó (yQ ?_) bd
 congr 2
 calc
  _=∑m∈Ä 1 N,B m*∑u∈U,(A u*α u)*K u (m:Ξ):=by simp[Ë];rw[ç (s:=Ä 1 N)];apply Á rfl;intro u _;apply Á rfl;intro m _;ring
  _=_:=by
   apply sum_bij' (λ (m:W) _↦(m:Ξ)) (λ (x:Ξ) _↦x.toNat)
   · grind
   · grind
   · intros
     simp
   · grind
   · tauto
end ċ
namespace ĉ
open Finset Real ċ
end ĉ
section
open Finset
lemma iP (z R:W)(l:W→ Prop):
   let P:=(ŋ Ψ (Æ z))
   let r:=λ J:À W↦∏p∈J,p
   let e:=λ p↦(ŋ (p<·) P).powerset.filter λ J↦
     r J≤ R∧R<p*r J∧l (p*r J)
   let C:=P.sigma e
   let u:=λ c:(_:W)×À W↦c.1*r c.2
   let U:=C.image u
   ∃(b:W→ W) (d:W→ Λ),
     (∀n∈U,R<n∧l n∧0 < b n∧b n<z∧‖d n‖≤1)∧
     ∀(X N x:W) (K:W→ W→ Λ),(∀n∈U,X/n≤ N)→
     (∑p∈P,∑J∈e p,((-1:Λ)^#J)*∑m∈(ŋ (λ m↦x<p*r J*m) (Ä 1 (X/(p*r J)))),
       (bv m p:Λ)*K (p*r J) m)=
       ∑n∈U,∑m∈(ŋ (λ m↦ă (b n) m∧n*m∈Â x X) (Ä 1 N)),d n*K n m:=by
 intro P r e C u U
 let i:Ef u C:=by
   rintro ⟨p,I⟩ η ⟨q,J⟩ ν eq
   let ⟨κ,pi⟩:=mem_sigma.1 η
   let ⟨μ,ι⟩:=mem_sigma.1 ν
   have prop a S (mem:S∈e a) v (hv:v∈S):(Ψ v)∧a<v:=by
     let h:=Θ.1 (mem_powerset.1 (Θ.1 mem).1 hv)
     grind
   obtain ⟨rfl,rfl⟩:=fB (Θ.1 κ).2 (Θ.1 μ).2
     (prop p I pi) (prop q J ι) eq
   rfl
 let g:=λ n↦if h:n∈U then (ý.1 h).choose else ⟨0,∅⟩
 have atRow c (w:c∈C):g (u c)=c:=by
   let h:u c∈U:=mem_image_of_mem _ w
   simp only[g,jn h]
   exact i (ý.1 h).choose_spec.1 w (ý.1 h).choose_spec.2
 let b:=λ n↦(g n).1
 let d:=λ n↦(-1:Λ)^(g n).2.card
 refine ⟨b,d,?_,?_⟩
 · rintro n θ
   obtain ⟨c,w,rfl⟩:=ý.1 θ
   have m:=mem_sigma.1 w
   have p:=Θ.1 m.1
   have k:=(Θ.1 m.2).2
   simpa only[b,d,atRow c w,kN,no,norm_one,one_pow,le_refl,and_true] using
     eB k.2.1 (eB k.2.2 (eB p.2.pos (è.1 p.1)))
 · intro X N x K α
   rw[sum_sigma',show U=C.image u by rfl,jv i]
   apply Á rfl
   intro c w
   let m:=mem_sigma.1 w
   let pos:0 < u c:=m2 ((Θ.1 m.2).2.2.1)
   simp only[b,d,atRow c w,Ë]
   let f:=(Ä 1 (X/u c)).filter λ m↦x<u c*m
   let j:(ŋ (λ m↦ă c.1 m) f)=(ŋ (λ m↦ă c.1 m∧u c*m∈Â x X) (Ä 1 N)):=by
     ext m
     simp only[f,Θ,É,à,Ĭ pos]
     constructor
     · rintro ⟨⟨⟨ε,y⟩,lo'⟩,t⟩
       exact ⟨⟨ε,(ó ((Ĭ pos).2 y) (α _ (mem_image_of_mem u w)))⟩,t,lo',ñ m (u c) ▸ y⟩
     · rintro ⟨⟨ε,_⟩,t,lo',y⟩
       exact ⟨⟨⟨ε,ñ (u c) m ▸ y⟩,lo'⟩,t⟩
   rw[← j]
   change(∑m∈f,_)=_
   rw[ð (s:=f)]
   apply Á rfl
   intro m _
   by_cases h:ă c.1 m
   · simp only[bv,Õ h,Int.cast_one,Ĩ]
     rfl
   · simp only[bv,Ý h,Int.cast_zero,zero_mul,mul_zero]
end
namespace V9
open Finset Real ċ Ď
lemma iQ (x k E Y T M g h A B i ζ:W)(ω:2≤ x)(σ:2≤ k)
   (ξ:1≤ T)(η:T≤2*x)(τ:4*k^100≤ x)(P:(x:O)^(1/(k:O)^100)≤ Y)
   (mp:0<M)(gp:0<g)(γ:0<h)(bp:0<B)(χ:i≤ x)(K:E≤ T^(k^100))
   (ι:E*Y*T≤16*x)(U Q:À W)(a:W→ À (Ā k))
   (θ:∀d∈Q,(Ű (a d)))(Z:∀d∈Q,∀v∈a d,∏j,v j=d)
   (α:∀d∈Q,Ð d)(N:∀d∈Q,#(Ò d)≤ A)
   (R V:W→ Ā k→ À W)(y:W→ Ā k→ W)
   (μ:Q⊆Ä 1 E)(hU:U⊆Ä 1 T)
   (κ:∀d∈Q,∀v∈a d,R d v⊆Ä 1 Y)(hV:∀d∈Q,∀v∈a d,V d v⊆U)
   (p:∀s∈U,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ s)
   (o:∀d∈Q,ă ⌈(x:O)^((3:O)^k)⁻¹⌉₊ d)
   (J:∀d∈Q,∀v∈a d,(Ã (y d v) d))
   (D:∀d∈Q,∀v∈a d,∀r∈R d v,(Ã r (M*g*d)))
   (G:∀d∈Q,∀v∈a d,∀s∈V d v,(Ã s (M*g*d)))
   (z:∀d∈Q,(Y+1)*h≤ d)
   (f:∀d∈Q,x/(B*d) < min (2*x/d) ζ):
   let q:=λ d↦M*g*max 1 d
   haveI:∀d,Φ (q d):=λ d↦⟨(Î (Î mp gp) (Do 1 d)).ne'⟩
   let w:=λ d e:W↦
     let u:=((q d*e:W):O)⁻¹
     (u:Λ)*∑j∈Â 0 x,Ķ (Â x (3*x)) (h:Ξ) (i+j) u
   let F:=λ d v (r s:W)↦w d (r*s)*ž
     ((h:Γ (q d))*(y d v:Γ (q d))*(r:Γ (q d))⁻¹*(s:Γ (q d))⁻¹)
   let L:=3^k*(4*k^100+1)
   let C:=(((2^A)^k*M*(2^L*(2^L)^(2*k^100)+2^L):W):O)
   ‖∑d∈Q,∑v∈a d,∑r∈R d v,∑s∈(V d v).filter
       (λ s↦r*s∈Â (x/(B*d)) (min (2*x/d) ζ)),F d v r s‖≤
     C*((x:O)*(2*(B:O)+12*Ž*(h:O)*(B:O)^2))*(1+Δ (4*x:O))*(g:O)*
       (16*(x:O))*(x:O)^(-(1/(k:O)^201)):=by
 intro q w F L C
 let b:=λ d:W↦x/(B*d)
 let t:=λ d:W↦min (2*x/d) ζ
 let n:=λ d↦t d-(b d+1)
 have ends d (ε:d∈Q):b d+(n d+1)=t d:=by
   have:b d<t d:=f d ε
   dsimp only[n];omega
 let m:=(x:O)*(2*(B:O)+12*Ž*(h:O)*(B:O)^2)
 have var d (ε:d∈Q):=by
   let dp:=(É.1 (μ ε)).1
   let dq:d≤ q d:=(ó (Dp ..) (Gh _ (Î mp gp)))
   let l:x<(b d+1)*(B*d):=(Ge (Î bp dp)).1 (Nat.lt_succ_self _)
   let sz:x≤ B*(q d*(b d+1)):=by
     calc x≤(b d+1)*(B*d):=l.le
          _=B*(d*(b d+1)):=by ring
          _≤_:=by gcongr
   exact fu x (q d) (b d) B i h (by omega) (ó dp dq) χ sz
 let S:=fq x k (k^100) E Y T M g h A (4*x) ω σ
   (l1 _ _ (by omega)) τ ī ξ η P mp gp γ K U Q a θ Z α N R V y
   μ hU κ hV p o J D G z (λ d _↦b d) (λ d _↦n d)
   (Â x (3*x)) (Â 0 x) i m (by positivity) (by omega)
   (λ d ε _ _↦by rw[ends d ε];exact(nk ..).trans_lt ((j6 ..).trans_lt (by omega)))
   (λ d ε _ _↦var d ε) (λ _ _ _↦1) (λ _ _ _↦1) (by simp) (by simp)
 apply(å ..).trans
 apply ó (Å λ d _↦å (a d) _)
 apply ó _ (ó S ?_)
 · apply yQ;apply Á rfl;intro d ε;apply Á rfl;intro v ρ
   congr 1;apply Á rfl;intro r β
   let ν:=(É.1 (κ d ε v ρ β)).1
   have sel s:r*s∈Â (b d) (t d)↔s∈Â (b d/r) ((b d+(n d+1))/r):=by rw[ends d ε];simp only[à,Ge ν,Ĭ ν,ñ s r]
   apply Á (by ext s;simp only[Θ,← sel];rfl)
   intro s φ
   let ψ:=(à.1 ((sel s).2 (Θ.1 φ).2)).1
   let eq:b d+1+(r*s-(b d+1))=r*s:=by omega
   simp only[F,w,š,Ĩ]
   norm_cast
   rw[eq]
 · let vx:((E*Y*T:W):O)≤16*x:=by exact_mod_cast ι
   let c:=C*m*(1+Δ (4*x:O))*(g:O)*((x:O)^(1/(k:O)^201))⁻¹
   let lg:0≤ Δ (4*x:O):=Fm (by exact_mod_cast(show 1≤4*x by omega))
   let υ:0≤ c:=by positivity
   rw[iL (by positivity:0≤(x:O))]
   convert (Ê vx υ) using 1<;>dsimp[c,C,m,L]<;>push_cast<;>ring
end V9
end ą
namespace Ď
open Finset ą Ĉ ą.ċ
noncomputable def iR (Q b X z k:W)(i:Fin k):=
 (AO λ _:Fin k↦ck z (2*X)).filter λ v↦
  Ð (∏j,v j)∧Ã Q (∏j,v j)∧(∃a,a≡b [MOD Q]∧∀j:Fin k,a≡j.1 [MOD v j])∧v i=1
noncomputable def iS (q X i h a r s:W):Λ:=
 if nz:q=0 then 0 else
  haveI:Φ q:=⟨nz⟩
  let x:=((q*(r*s):W):O)⁻¹
  (x:Λ)*(∑j∈Â 0 X,Ķ (Â X (3*X)) (h:Ξ) (i+j) x)*
   ž ((h:Γ q)*((a:Γ q)-(i:Γ q))*(r:Γ q)⁻¹*(s:Γ q)⁻¹)
lemma c5 (Q b B X z T U k g h:ℕ)(i:Fin k)
  [Φ Q][Φ g](bp:0<B)(t:8*B≤ T+1)(w:Ã Q g)
  (l:∀p∈Ò g,p<z):
  let W:=(Ŷ Q b B X z T U á).filter λ c↦c.1 i=1
  let α:=λ c:(_:Ā k)×ℕ↦c.2.divisors.filter λ r↦T<r∧T<c.2/r
  let D:=λ v:Ā k↦∏j,v j
  let M:=λ v↦Q*D v
  let q:=λ c:(_:Ā k)×ℕ↦M c.1*c.2
  let d:=λ v↦Ő Q b á v
  let V:=λ v↦(ck z U).filter λ r↦T<r∧Ã (M v) r
  let o:=λ v a↦if co:Ã (M v) g then (Û co (d v) a).1 else 0
  (∑c∈W.sigma α,∑a∈đ (q c.1) (ŝ Q b i.1 á c.1) k g,
   (((((q c.1)*g:ℕ):O)⁻¹):Λ)*hO ((q c.1)*g) X a h)=
   ∑a∈đ 1 0 k g,∑v∈iR Q b X z k i,∑r∈V v,
    ∑s∈(ŋ (λ s↦r*s∈Â (X/(B*D v)) (min (2*X/D v) U)) (V v)),
     iS (M v*g) X i.1 h (o v a) r s:=by
 intro W α D M q d V o
 let f:=λ v↦(Ä 1 (2*X/D v)).filter λ e↦
  ă z e∧X<B*(D v*e)∧8*B≤ e∧T<e∧e≤ U∧Ã (M v) e
 let n:W=(iR Q b X z k i).sigma f:=by ext c;simp[W,Ŷ,Θ,mem_sigma,iR,f,D,M];tauto
 rw[a5,n,a5,ç (s:=đ 1 0 k g)]
 apply Á rfl
 intro v β
 let mem:=Θ.1 β
 let dp:=mem.2.1.ne_zero.bot_lt
 let mp:=Î (a2 Q) dp
 let _:Φ (M v):=⟨mp.ne'⟩
 let m:Ã (M v) g:=by
  apply w.mul_left
  apply a3
  intro p x ζ ε
  let ⟨j,_,y⟩:=(x.prime.dvd_finsetProd_iff v).1 ζ
  exact(ę.1 (Ĳ.1 mem.1 j)).2.2 p x
   (l _ (þ.2 ⟨x,ε,ň g⟩)) y
 simpa only[α,q,f,V,o,jn m,ŝ,d,M,D,iS,
  dif_neg (Î mp (a2 g)).ne'] using (iE z T (M v) B (D v) X U k g i.1 h (d v) bp dp t m l)
lemma e0 {Z A:Type*}[jf A](l:À Z)
   (D:Z→ W)(V:W→ À W)(y w:W→ W)(x:W)
   (q:∀d∈l.image D,∀r∈V d,∀s∈V d,r*s∈Â (y d) (w d)→ d≤2*x∧r≤2*x∧s≤2*x)
   (F:Z→ W→ W→ A):
   let I:=Æ (zt 2 (2*x)+1)
   let S:=l.image D
   let b:=λ d↦(ŋ (λ v↦D v=d) l)
   let a:=λ d j↦(ŋ (λ n↦zt 2 n=j) (V d))
   let c:=λ (j:W×W×W)↦S.filter λ d↦
     zt 2 d=j.1∧∃r∈a d j.2.1,∃s∈a d j.2.2,r*s∈Â (y d) (w d)
   (∑v∈l,∑r∈V (D v),∑s∈(ŋ (λ s↦r*s∈Â (y (D v)) (w (D v))) (V (D v))),F v r s)=
     ∑j∈I×ˢ (I×ˢ I),∑d∈c j,∑v∈b d,∑r∈a d j.2.1,
       ∑s∈(ŋ (λ s↦r*s∈Â (y d) (w d)) (a d j.2.2)),F v r s:=by
 intro I S b a c
 let f:=λ d↦(ŋ (λ p↦p.1*p.2∈Â (y d) (w d)) ((V d)×ˢ (V d)))
 let k:=I×ˢ (I×ˢ I)
 let m:=λ (d:W) (p:W×W)↦(zt 2 d,zt 2 p.1,zt 2 p.2)
 let i:=λ d j↦(f d).filter λ p↦m d p=j
 have grouped d (ζ:d∈S) v:(∑p∈f d,F v p.1 p.2)=∑j∈k,∑p∈i d j,F v p.1 p.2:=by
   apply(od (g:=m d) _ (λ p↦F v p.1 p.2)).symm
   intro p η
   let ⟨ι,z⟩:=Θ.1 η
   let h:=q d ζ _ (Ŕ.1 ι).1 _ (Ŕ.1 ι).2 z
   have mem n (h:n≤2*x):zt 2 n∈I:=è.2 (ES (l4 h))
   exact Ŕ.2 ⟨mem _ h.1,Ŕ.2 ⟨mem _ h.2.1,mem _ h.2.2⟩⟩
 have expand d v:(∑p∈f d,F v p.1 p.2)=
     ∑r∈V d,∑s∈(ŋ (λ s↦r*s∈Â (y d) (w d)) (V d)),F v r s:=by simp[f,ð,FW]
 simp_rw[← expand]
 rw[← od (t:=S) (g:=D) (λ v θ↦mem_image_of_mem D θ)
   (λ v↦∑p∈f (D v),F v p.1 p.2)]
 calc
   _=∑d∈S,∑v∈b d,∑j∈k,∑p∈i d j,F v p.1 p.2:=by
     apply Á rfl
     intro d ζ
     apply Á rfl
     intro v θ
     rw[(Θ.1 θ).2]
     exact grouped d ζ v
   _=∑j∈k,∑d∈S,∑v∈b d,∑p∈i d j,F v p.1 p.2:=by
     calc
       _=∑d∈S,∑j∈k,∑v∈b d,∑p∈i d j,F v p.1 p.2:=
         Á rfl λ _ _↦ç
       _=_:=ç
   _=_:=by
     apply Á rfl
     intro j _
     rw[show c j=(ŋ _ S) from rfl,ð]
     apply Á rfl
     intro d _
     by_cases u:zt 2 d=j.1∧∃r∈a d j.2.1,∃s∈a d j.2.2,r*s∈Â (y d) (w d)
     · rw[Õ u]
       apply Á rfl
       intro v _
       let eq:i d j=((a d j.2.1)×ˢ (a d j.2.2)).filter
           (λ p↦p.1*p.2∈Â (y d) (w d)):=by
         ext p
         simp[i,f,m,a,Θ,Ŕ,u.1]
         grind
       rw[eq,ð,FW]
       simp[ð]
     · rw[Ý u]
       let o:i d j=∅:=by
         apply eq_empty_iff_forall_notMem.2
         intro p η
         let ⟨κ,e⟩:=Θ.1 η
         let ⟨mem,z⟩:=Θ.1 κ
         let ε:=by simpa only[m,Prod.mk.injEq] using (show m d p=(j.1,j.2.1,j.2.2) from e)
         exact u ⟨ε.1,_,Θ.2 ⟨(Ŕ.1 mem).1,ε.2.1⟩,
           _,Θ.2 ⟨(Ŕ.1 mem).2,ε.2.2⟩,z⟩
       simp[o]
lemma iT {Q b X z k:W}{i:Fin k}{v:Ā k}
 (c:v∈iR Q b X z k i):
 let D:=∏j,v j
 Ð D∧ă z D∧v i=1∧(∃a,a≡b [MOD Q]∧∀j:Fin k,a≡j.1 [MOD v j])∧
  ∀j,ă z (v j):=by intro D;let m:=Θ.1 c;have rv j:=(ę.1 (Ĳ.1 m.1 j)).2.2;refine ⟨m.2.1,?_,m.2.2.2.2,m.2.2.2.1,rv⟩;intro p e d f;let ⟨j,_,dj⟩:=(e.prime.dvd_finsetProd_iff v).1 f;exact rv j p e d dj
lemma iU (k t B H d r s:W)(kp:0<k)(tp:2≤ t)(f:3*B≤ t)
  (a:t^600<r∧t^600<s)(p:r*s≤ t^(202*k^100))
  (l:t^(600*k^100)<B*(d*(r*s)))(g:d*(r*s)≤2*t^(600*k^100))
  (j:H^4≤ t^(600*k^100)):
  let X:=t^(600*k^100);let up:=λ n↦2^(zt 2 n+1)
  up d≤(up s)^(k^100)∧(up r+1)*H≤ d∧(X:O)^(1/(k:O)^100)≤ up r∧
   up d*up r*up s≤16*X∧up s≤2*X:=by
 intro X up
 let b (e:W):1≤ t^e:=l1 e t (Nat.le_trans (by decide:1≤2) tp)
 let m:=b 600
 let v:=Nat.succ_le_of_lt (m.trans_lt a.1)
 let dp:0<d:=by by_contra! h;simp[show d=0 by omega] at l
 have hi n (hn:0<n):up n≤2*n:=by simpa[up,ğ,ñ] using ï 2 (l9 2 hn.ne')
 have mem n:n≤ up n:=(l5 (by decide:1<2) n).le
 let u:=(ó (ï d (ö v (Nat.succ_le_of_lt (m.trans_lt a.2)))) g)
 let i:2*d≤ X:=by omega
 let ds:2≤ d*r:=by simpa using ö dp v
 let q:=ġ s ds
 rw[l6] at q
 let sx:s≤ X:=by omega
 let c:=iF k t B d r s (up r) (up s) (up d) H kp tp f a
  ⟨mem _,hi _ (by omega)⟩ (mem _) p l (ó (hi _ dp) i) j
 refine ⟨c.1,c.2.1,c.2.2,?_,(ó (hi _ (by omega)) (ï 2 sx))⟩
 apply(ö (ö (hi _ dp) (hi _ (by omega))) (hi _ (by omega))).trans
 dsimp[X]
 linarith only[ï 8 g]
open Real ą.V9
def iW (k Q:W):O:=
 let a:=k^100;let L:=3^k*(4*a+1)
 (((2^(3^k+1))^k*Q*(2^L*(2^L)^(2*a)+2^L):W):O)
noncomputable def iX (z T U Q d j:W):=
 (ŋ (λ r↦zt 2 r=j) ((ck z U).filter (λ r↦T<r∧Ã (Q*d) r)))
set_option maxHeartbeats 1200000 in
lemma f7 (k t Q b B g h a H:W)(i:Fin k)(j:W×W×W)
   (kp:2≤ k)(tp:2≤ t)(F:3*B≤ t)(υ:0<Q)(bp:0<B)
   (gp:0<g)(qg:(Ã Q g))(V:0<h)(hh:h≤ H):
   let X:=t^(600*k^100)
   let T:=t^600
   let U:=t^(202*k^100)
   let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊
   let A:=iR Q b X Z k i
   let D:=λ v:Ā k↦∏l,v l
   let y:=iX Z T U Q
   let ο:=λ d↦X/(B*d)
   let τ:=λ d↦min (2*X/d) U
   let c:=(A.image D).filter λ d↦zt 2 d=j.1∧
     ∃r∈y d j.2.1,∃s∈y d j.2.2,r*s∈Â (ο d) (τ d)
   let q:=λ d↦(ŋ (λ v↦D v=d) A)
   let L:=λ v↦if ω:(Ã (Q*D v) g) then
     (Û ω (Ő Q b á v) a).val else 0
   H^4≤ X→4*k^100≤ X→ k≤ Z→2*X≤ Z^(3^k+1)→ k≤ X→
   (∀p∈Ò g,p<Z)→
     ‖∑d∈c,∑v∈q d,∑r∈y d j.2.1,∑s∈(y d j.2.2).filter
       (λ s↦r*s∈Â (ο d) (τ d)),iS ((Q*D v)*g) X i h (L v) r s‖≤
       iW k Q*((X:O)*(2*(B:O)+12*Ž*(h:O)*(B:O)^2))*
         (1+Δ (4*X:O))*(g:O)*(16*(X:O))*(X:O)^(-(1/(k:O)^201)):=by
 intro X T U Z A D y ο τ c q L γ α kz δ kx β
 let E:=2^(j.1+1)
 let Y:=2^(j.2.1+1)
 let S:=2^(j.2.2+1)
 let xp:=ó kp kx
 let lg:0≤ Δ (4*X:O):=Fm (by exact_mod_cast(show 1≤4*X by omega))
 by_cases ν:(Ű c)
 · have pop d (ε:d∈c):(Ű (q d)):=by
     let ⟨v,κ,e⟩:=ý.1 (Θ.1 ε).1
     exact ⟨v,Θ.2 ⟨κ,e⟩⟩
   have facts d (ε:d∈c):Ð d∧ă Z d:=by
     let ⟨v,κ⟩:=pop d ε
     let ⟨ξ,e⟩:=Θ.1 κ
     let ρ:=iT ξ
     exact e ▸ eB ρ.1 ρ.2.1
   have xpos d (ε:d∈c):0<d:=(facts d ε).1.ne_zero.bot_lt
   have colspec d n r (ζ:r∈y d n):T<r∧ă Z r∧(Ã (Q*d) r)∧zt 2 r=n:=
     let m:=Θ.1 ζ
     let φ:=Θ.1 m.1
     ⟨φ.2.1,(ę.1 φ.1).2.2,φ.2.2,m.2⟩
   have shape d (ε:d∈c):
       E≤ S^(k^100)∧(Y+1)*H≤ d∧(X:O)^(1/(k:O)^100)≤ Y∧E*Y*S≤16*X∧S≤2*X:=by
     let ⟨_,de,r,ζ,s,θ,ι⟩:=Θ.1 ε
     let ⟨rl,_,_,re⟩:=colspec _ _ _ ζ
     let ⟨sl,_,_,se⟩:=colspec _ _ _ θ
     let ⟨low,μ⟩:=à.1 ι
     let dp:=xpos d ε
     let l:=(Ge (Î bp dp)).1 low
     let top:=(Ĭ dp).1 (ó μ (nk ..))
     let χ:=iU k t B H d r s (by omega) tp F ⟨rl,sl⟩
       (ó μ (min_le_right ..)) (by simpa only[X,ñ,l8,l6] using l)
       (by simpa only[X,ñ] using top) γ
     simpa only[E,Y,S,de,re,se] using χ
   let ⟨d₀,hd₀⟩:=ν
   let w:=shape d₀ hd₀
   have η {d r} (ζ:ă Z r) (ε:d=g):(Ã r d):=by
     subst d
     apply a3
     intro p σ pr pg
     exact ζ p σ (β p (þ.2 ⟨σ,pg,gp.ne'⟩)) pr
   have cop d (ε:d∈c):(Ã (Q*d) g):=qg.mul_left (η (facts d ε).2 rfl)
   let o:=λ d↦Q*g*max 1 d
   let K:=λ d v↦((L v:Γ (o d))-(i.val:Γ (o d))).val
   have nz d:Φ (o d):=⟨(Î (Î υ gp) (Do 1 d)).ne'⟩
   let G:=ck Z S
   have inBound d n r (ζ:r∈y d n):r≤2^(n+1):=by
     let h:=(l5 (by decide:1<2) r).le
     simpa only[(colspec _ _ _ ζ).2.2.2] using h
   have cr d n r (ζ:r∈y d n):(Ã r (Q*g*d)):=by
     let u:=colspec _ _ _ ζ
     let ω:=u.2.2.1.symm
     rw[d0]
     exact ω.mul_right (η u.2.1 rfl)
   have unit d (ε:d∈c) v (κ:v∈q d):(Ã (K d v) d):=by
     let ⟨ξ,e⟩:=Θ.1 κ
     subst d
     let f:=iT ξ
     have rough l p (σ:(Ψ p)) (dv:p∣v l):k≤ p:=
       (ó kz (DS (λ lt↦f.2.2.2.2 l p σ lt dv)))
     let _:Φ (Q*g*∏j,v j):=⟨(Î (Î υ gp) (xpos _ ε)).ne'⟩
     let ψ:=iI (Q:=Q) (b:=b) (a:=a) i v f.2.2.1 f.2.2.2.1 rough (cop _ ε)
     let z (m n x l:W) (e:m=n):
         ((x:Γ m)-(l:Γ m)).val=((x:Γ n)-(l:Γ n)).val:=by subst n;rfl
     change(Ã (((L v:Γ (o (D v)))-(i.val:Γ (o (D v)))).val) (D v))
     rw[z _ (Q*g*D v) (L v) i.val (by dsimp[o];rw[nM (xpos _ ε)])]
     let M:L v=(Û (cop _ ε) (Ő Q b á v) a).val:=jn _
     rw[M]
     exact ψ.1
   have count d (ε:d∈c):#(Ò d)≤3^k+1:=by
     let f:=facts d ε
     let P:Z^#(Ò d)≤ d:=calc
       _=∏_p∈Ò d,Z:=by simp
       _≤∏p∈Ò d,p:=AV (by intros;omega) (λ p V↦
         DS λ h↦f.2 p (BN V) h (BK V))
       _=d:=Fh f.1
     let ⟨_,_,r,ζ,s,θ,ι⟩:=Θ.1 ε
     let pos:=Î (m2 (colspec _ _ _ ζ).1) (m2 (colspec _ _ _ θ).1)
     let N:=(Ĭ (xpos _ ε)).1 ((à.1 ι).2.trans (nk ..))
     exact(jo (ó kp kz)).1 (ó P (ó (Gh d pos) (ó N δ)))
   let J:=iQ X k E Y S Q g h (3^k+1) B i U xp kp (l1 _ 2 (by decide))
     w.2.2.2.2 α w.2.2.1 υ gp V bp (i.isLt.le.trans kx) w.1 w.2.2.2.1
     G c q pop (λ d _ v κ↦(Θ.1 κ).2) (λ d ε↦(facts d ε).1) count
     (λ d _↦y d j.2.1) (λ d _↦y d j.2.2) K
     (λ d ε↦É.2 ⟨xpos d ε,by
       let eq:=(Θ.1 ε).2.1
       simpa only[E,eq] using (l5 (by decide:1<2) d).le⟩)
     (λ s θ↦É.2 ⟨(ę.1 θ).1,(ę.1 θ).2.1⟩)
     (λ d _ _ _ r ζ↦É.2 ⟨m2 (colspec _ _ _ ζ).1,inBound _ _ _ ζ⟩)
     (λ d _ _ _ s θ↦ę.2 ⟨m2 (colspec _ _ _ θ).1,inBound _ _ _ θ,(colspec _ _ _ θ).2.1⟩)
     (λ _ θ↦(ę.1 θ).2.2) (λ d ε↦(facts d ε).2) unit
     (λ _ _ _ _ _ ζ↦cr _ _ _ ζ) (λ _ _ _ _ _ θ↦cr _ _ _ θ)
     (λ d ε↦(ï _ hh).trans (shape d ε).2.1)
     (λ d ε↦by let ⟨_,_,r,_,s,_,ι⟩:=Θ.1 ε;exact(à.1 ι).1.trans_le (à.1 ι).2)
   apply ó (yQ ?_) J
   congr 1
   apply Á rfl
   intro d ε
   apply Á rfl
   intro v κ
   let e:=(Θ.1 κ).2
   apply Á rfl
   intro r _
   apply Á rfl
   intro s _
   let eq:Q*D v*g=o d:=by rw[e];dsimp[o];rw[nM (xpos _ ε),d0]
   let _:=nz d
   rw[eq]
   simp only[iS,dif_neg (ň (o d)),K,k7]
   try rfl
 · rw[not_nonempty_iff_eq_empty.1 ν,sum_empty,norm_zero]
   dsimp only[iW]
   positivity
open Filter
noncomputable def iY {k:W}(i:Fin k)(Q b B X Z T U g h a:W)(j:W×W×W):Λ:=
 let m:=iR Q b X Z k i;let D:=λ v:Ā k↦∏l,v l
 let e:=iX Z T U Q;let o:=λ d↦X/(B*d)
 let n:=λ d↦min (2*X/d) U
 let c:=(m.image D).filter λ d↦zt 2 d=j.1∧
  ∃r∈e d j.2.1,∃s∈e d j.2.2,r*s∈Â (o d) (n d)
 let p:=λ v↦if co:Ã (Q*D v) g then
  (Û co (Ő Q b á v) a).1 else 0
 ∑d∈c,∑v∈(λ d↦(ŋ (λ v↦D v=d) m)) d,∑r∈e d j.2.1,∑s∈(e d j.2.2).filter
  (λ s↦r*s∈Â (o d) (n d)),iS ((Q*D v)*g) X i h (p v) r s
noncomputable def iZ {k:W}(i:Fin k)(Q b B X Z T U H G:W)(d:List W):O:=
 ŭ ((ŋ (λ c↦c.1 i=1) (Ŷ Q b B X Z T U á)).sigma (λ c:(_v:Ā k)×W↦c.2.divisors.filter (λ r↦T<r∧T<c.2/r))) (λ c↦(λ c:(_v:Ā k)×W↦(Q*∏j,c.1 j)*c.2) c.1) (λ c↦ŝ Q b i.1 á c.1) k X H G d
set_option maxHeartbeats 1200000 in
lemma f4 {k:W}(i:Fin k)(Q b B X Z T U H G:W)(m:List W)
  [Φ Q](bp:0<B)(n:8*B≤ T+1)
  (u:∀p∈m,Ψ p∧p<Z∧Ã Q p):
  let J:=400*(k:O)^2;let I:=Æ (zt 2 (2*X)+1)
  iZ i Q b B X Z T U H G m=
   ∑h∈Ä 1 H,‖∑g∈Đ true J G m,(en true J G m g:Λ)*
    ∑a∈đ 1 0 k g,∑j∈I×ˢ (I×ˢ I),iY i Q b B X Z T U g h a j‖:=by
 intro J I
 unfold iZ ŭ
 apply Á rfl
 intro h _
 congr 1
 apply Á rfl
 intro g ζ
 let gs:=Ĉ.ť true J G m (λ p f↦(u p f).1) g ζ
 let _:Φ g:=⟨gs.1.ne'⟩;have sm p (f:p∈Ò g):=(u p (gs.2 p f)).2;let A:=by apply a3;intro p ε ι θ;let f:=þ.2 ⟨ε,θ,gs.1.ne'⟩;exact(ε.coprime_iff_not_dvd.1 (sm p f).2.symm) ι
 let e:=iR Q b X Z k i
 let D:=λ v:Ā k↦∏l,v l
 let V:=λ d↦(ck Z U).filter λ r↦T<r∧Ã (Q*d) r
 let t:=λ d↦X/(B*d)
 let q:=λ d↦min (2*X/d) U
 let y:=λ v a↦if co:Ã (Q*D v) g then
  (Û co (Ő Q b á v) a).1 else 0
 have bound d (hd:d∈e.image D) r (hr:r∈V d) s (hs:s∈V d) (win:r*s∈Â (t d) (q d)):
   d≤2*X∧r≤2*X∧s≤2*X:=by
  obtain ⟨v,η,rfl⟩:=ý.1 hd
  have up:=((à.1 win).2.trans (nk ..))
  have w:=(ę.1 (Θ.1 hr).1).1
  have sp:=(ę.1 (Θ.1 hs).1).1
  have x:=(ó up (j6 ..))
  exact ⟨(ó (Gh _ (Î w sp)) ((Ĭ ((iT η).1.ne_zero.bot_lt)).1 up)),
   (ó (j9 _ sp) x),(ó (Gh _ w) x)⟩
 have one a:=e0 e D V t q X bound
  (λ v r s↦iS ((Q*D v)*g) X i h (y v a) r s)
 let c:=(c5 Q b B X Z T U k g h i bp n A (λ p f↦(sm p f).1)).trans (Á rfl (λ a _↦one a))
 apply Eq.trans _ (Ö (λ z:Λ↦(en true J G m g:Λ)*z) c)
 simp[Ë,zh,Complex.ofReal_mul,cY,ô]
 rfl
set_option maxHeartbeats 1500000 in
lemma d4:
  ∀ᶠ k:W in bg,∀Q b B w:W,0<Q→0<B→2*k<w→1000*(k:O)≤ Δ w→
  ∀β:O,0<β→∀ᶠ t:W in bg,
  let X:=t^(600*k^100);let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊;let T:=t^600;let U:=t^(202*k^100)
  ∀(f:List W) (S:À W) (g:Ā k),
  (w:O)<z→ f.Pairwise (· > ·)→
  (∀p∈f,Ψ p∧w<p∧(p:O)<z∧Ã Q p)→
  (∀p:W,Ψ p→ Z≤ p→ Ã Q p)→
  β/(Δ X)^k≤ ā k f→((X:O)/Q)*(ā k f/8)<#S→
  (∏j,g j)=AU k→ S⊆Â X (2*X)→
  (∀n∈S,∀p∈f,¬n%p<k)→
  (∀n∈S,k≤ n∧n≡b [MOD Q]∧Ð (ź n k)∧ă Z (ź n k)∧∀j:Fin k,g j∣n-j)→
  4*#(S.filter λ n↦∃u,Ŭ B k n g u∧(∀j,u j≤ U)∧∃i r s,u i=r*s∧T<r∧T<s)<#S:=by
 filter_upwards [g5,iH,
  hL 1 1 1 (by norm_num) (by norm_num),ĝ 12] with k ι σ θ ρ
 intro Q b B w qp bp hw lw β lp;let kp:0<k:=by omega
 let y:0< iW k Q:=by unfold iW;positivity
 let n:=600*k^100;let K:0<n:=Î (by decide) (ŕ kp)
 let l:Tendsto (λ t:W↦t^n) bg bg:=nj K.ne'
 filter_upwards [l.eventually (ι Q B (iW k Q) β qp bp y lp),
  σ,l.eventually θ,l.eventually (iC k Q b B w qp bp ρ hw lw β lp),
  l.eventually_ge_atTop (4*k^100),l.eventually_ge_atTop k,ĝ (8*B+2)] with t μ η ζ ε κ kx tb
 intro X z Z T U f S g wz γ ο cop den α pg ψ δ ω;let G:=Z^(400*k^2+2);let H:=G^4;let tp:2≤ t:=by omega
 let kZ:=by let c:=wz.trans_le (Ŏ z);exact ó (by omega:k≤ w) (by exact_mod_cast c.le)
 let M:1<Z:=by omega
 let D:2*X≤ Z^(3^k+1):=by
  let xp:0<(X:O):=by positivity
  let v:=Ħ (bH xp.le _) (Ŏ z) (3^k);let eq:z^(3^k:W)=(X:O):=by rw[← Ay,← Am xp.le];simp
  rw[eq] at v;rw[ğ,ñ];exact ö (by exact_mod_cast v) M
 let m (e:W) (he:e≤ n):t^e≤ X:=î (by omega) he
 let J:4≤ n:=by omega
 let E:=(ó (As η 4) (m 4 J));let q:=by
  calc 2*G^4*B=G^4*(2*B):=by ring
    _≤ t*t:=ö η (by omega)
    _=t^2:=(Eh _).symm
    _≤_:=m 2 (by omega)
 let A:8*B≤ T+1:=by
  let υ:=by simpa[ĥ] using î (n:=t) (by omega) (by decide:1≤600)
  omega
 have primes p (mem:p∈f):Ψ p∧p<Z∧Ã Q p:=
  ⟨(ο p mem).1,(Ţ.2 (ο p mem).2.2.1),(ο p mem).2.2.2⟩
 let _:Φ Q:=⟨qp.ne'⟩
 let x:=μ f (ā k f) #S (λ (i:Fin k) h g a j↦iY i Q b B X Z T U g h a j) (λ p o↦(ο p o).1) γ den α (by
  intro i h ν d τ a _ j _
  let gs:=ť true (400*(k:O)^2) G f (λ p o↦(ο p o).1) d τ
  have sm p (o:p∈Ò d):=(primes p (gs.2 p o)).2;let L:=by apply a3;intro p ξ χ φ;let o:=þ.2 ⟨ξ,φ,gs.1.ne'⟩;exact(ξ.coprime_iff_not_dvd.1 (sm p o).2.symm) χ
  exact f7 k t Q b B d h a H i j (by omega) tp (by omega) qp bp gs.1 L
   (É.1 ν).1 (É.1 ν).2 E κ kZ D kx (λ p o↦(sm p o).1))
 apply ε T U G f S g (ŕ (by omega)) wz ζ.1 ζ.2.1 q A γ ο cop den α pg ψ δ ω
 change 16*(∑i,iZ i Q b B X Z T U H G f)≤(X:O)*#S
 simp_rw[f4 _ Q b B X Z T U H G f bp A primes]
 apply ó _ x.le
 gcongr
 first | positivity | norm_num
lemma f0:
   ∀ᶠ k:W in bg,∀B γ Q w b:W,0<B→0<Q→2*k<w→
     1000*(k:O)≤ Δ w→(∀p:W,Ψ p→ w<p→ (Ã Q p))→
     b6 k γ Q w b→∀g:Ā k,(∏j,g j)=AU k→
     (∀n>k,n≡γ [MOD xz k]→∀j:Fin k,g j∣n-j)→∀ᶠ t:W in bg,
     let X:=t^(600*k^100)
     let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊
     let T:=t^600
     let U:=t^(202*k^100)
     let P:=(ŋ Ψ (Ø (w+1) Z))
     let S:=(ŋ (λ n↦Ð (ź n k)) (io X Q b k (P.sort (·≥·))))
     4*#(S.filter λ n↦∃u,Ŭ B k n g u∧(∀j,u j≤ U)∧∃i r s,u i=r*s∧T<r∧T<s)<#S:=by
 filter_upwards [d4,ĝ 1] with k y kp
 intro B γ Q w b bp ο ν lw δ β g ξ α
 let a:Tendsto (λ t:W↦t^(600*k^100)) bg bg:=nj (by positivity)
 let d:0<((3:O)^k)⁻¹:=by positivity
 let lp:0<Ī k:=i3 _
 filter_upwards [y Q b B w ο bp ν lw (Ī k) lp,a.eventually β,(((Gd d).comp EG).comp a).eventually_gt_atTop (w:O),
   a.eventually_ge_atTop k] with t η v ι kx
 intro X Z T U P S
 let f:=P.sort (·≥·)
 have mem p:p∈f↔p∈P:=Fv _
 have pr p (hp:p∈f):(Ψ p)∧w<p∧(p:O)<(X:O)^((3:O)^k)⁻¹∧Ã Q p:=by
   let ⟨ε,θ⟩:=Θ.1 ((mem p).1 hp)
   let ⟨l,u⟩:=Aw.1 ε
   exact ⟨θ,l,Ţ.1 u,δ p θ l⟩
 let o:=P.sort_nodup (·≥·)
 let eq:ā k f=∏p∈P,(1-(k:O)/p):=by rw[dM _ _ o];congr 1;ext p;exact Ba.trans (mem p)
 let x:=v.2
 change Ī k/(Δ X)^k≤∏p∈P,(1-(k:O)/p)∧_ at x
 rw[← eq] at x
 have spec n (z:n∈S):=Θ.1 z
 apply η f S g ι (kd (pairwise_sort P (·≥·)) o) pr _ x.1 x.2 ξ _ _ _
 · intro p θ μ
   apply δ p θ
   exact(Nat.cast_lt.1 (show (w:O)<(Z:O) from (show (w:O)<(X:O)^((3:O)^k)⁻¹ from ι).trans_le (Ŏ _))).trans_le μ
 · intro n z
   exact(Θ.1 (Θ.1 (spec n z).1).1).1
 · intro n z
   exact(Θ.1 (spec n z).1).2
 · intro n z
   let c:=Θ.1 (v.1 z)
   let m:=kx.trans_lt (à.1 c.1).1
   exact ⟨m.le,(Θ.1 (Θ.1 (spec n z).1).1).2,(spec n z).2,
     λ p θ ζ κ↦(Ţ.1 ζ).not_ge (c.2.2 p θ κ),α n m c.2.1⟩
def b0 (B k t:ℕ)(g:Ā k)(S:À ℕ):Prop:=
 let T:=t^600;let U:=t^(202*k^100);let L:=t^(303*k^100);let W:=t^(300*k^99);let V:=t^(600*k^96)
 16*#(S.filter λ n↦∃u,Ŭ B k n g u∧(∀i,u i≤ L)∧∃i,U<u i)<#S∧
 4*(S.filter λ n↦∃u,Ŭ B k n g u∧(∀i,u i≤ U)∧
  ∃f q:Ā k,(∀i,u i=f i*q i∧f i≤ T^3∧(q i=1∨Ψ (q i)∧T<q i))∧
  ∃i j,i≠j∧W<q j∧q j<q i∧q i≤ U∧(∀l,q l≤ q i)∧(∀l,l≠i→ q l≤ q j)∧
  (∀l,l≠i→ V*q l≤ q i)).card<#S
lemma e6
   (d:∀ B:W,3≤ B→∀ᶠ k:W in bg,∀ γ Q w b:W,
     0<Q→2*k<w→1000*(k:O)≤ Δ w→(∀p:W,Ψ p→ w<p→ (Ã Q p))→
     b6 k γ Q w b→∀g:Ā k,(∀i,B≤ g i)→(∏i,g i)=AU k→
     (∀n>k,n≡γ [MOD xz k]→(∀i:Fin k,g i∣n-i)∧∀p:W,Ψ p→ p≤ k→¬p∣(ź n k))→
     ∀ᶠ N:W in bg,let t:W:=2^N;let X:W:=t^(600*k^100)
     let P:=(ŋ Ψ (Ø (w+1) ⌈(X:O)^((3:O)^k)⁻¹⌉₊))
     b0 B k t g ((io X Q b k (P.sort (·≥·))).filter λ n↦Ð (ź n k))):
   OMA.R_Erdos387_erdos_387_R1.H2:=by
 intro B bp
 let ⟨K,ν⟩:=yC
 let ⟨J,hJ⟩:=eventually_atTop.1 (f0.and (d B bp))
 refine ⟨max 20 (max K J),?_⟩
 intro k hk γ g M gb δ α
 let x:20≤ k:=by omega
 have pr n (ι:k<n) (h:n≡γ [MOD xz k]):=α n ι h
 let ⟨Q,w,b,υ,χ,_,_,lw,φ,η⟩:=xI k γ (by omega) (λ n ι ρ↦(pr n ι ρ).2)
 let s:=(hJ k (by omega)).1 B γ Q w b (by omega) υ χ lw φ η g δ (λ n ι ρ↦(pr n ι ρ).1)
 let z:=(hJ k (by omega)).2 γ Q w b υ χ lw φ η g gb δ pr
 let F:=ν k (by omega) γ Q w b υ χ lw φ η
 let l:=yE B k γ x bp g gb δ pr Q w b υ χ lw φ η
 let o:Tendsto (λ N:W↦2^N) bg bg:=GE (by decide)
 let ⟨N,ε,κ,μ,σ,ht⟩:=
   ((o.eventually l).and (F.and ((o.eventually s).and (z.and (o.eventually_ge_atTop (max (2*B) k)))))).exists
 let t:W:=2^N
 let X:=t^(600*k^100)
 let P:=(ŋ Ψ (Ø (w+1) ⌈(X:O)^((3:O)^k)⁻¹⌉₊))
 let S:=(io X Q b k (P.sort (·≥·))).filter λ n↦Ð (ź n k)
 let ms:b0 B k t g S:=by omega
 let θ {A:Ą} {u v:W} (_:u*#A<v):=A
 let a:=θ ε.2
 let e:=θ ms.1
 let m:=S.filter λ n↦∃u,Ŭ B k n g u∧(∀i,u i≤ t^(202*k^100))∧∃i r s,u i=r*s∧t^600<r∧t^600<s
 let D:4*#m<#S:=by omega
 let c:=θ κ.2
 let p:=θ ms.2
 let G:16*#a<#S:=ε.2
 let L:16*#e<#S:=ms.1
 let H:8*#c<#S:=κ.2
 refine ⟨t,ht,S,![a∪e,m,c,p],?_,?_⟩
 · intro j
   fin_cases j
   · change 4*#(a∪e)<#S
     let h:=FQ (s:=a) (t:=e)
     omega
   · exact D
   · change 4*#c<#S
     omega
   · exact ms.2
 · intro n ι
   let ⟨β,ρ,_⟩:=Θ.1 (ε.1 ι)
   let ⟨ο,hi⟩:=à.1 β
   let E:k≤ t:=(ó (Dp (2*B) k) ht)
   let tp:1≤ t:=by omega
   let tx:t≤ X:=by simpa [X] using î (n:=t) tp (show 1≤600*k^100 from Î (by decide) (ħ (by omega) _))
   let y:k<n:=DW (ó E tx) ο
   refine ⟨y,ó ο.le (Gh _ (by decide:0<2)),hi,ρ,?_⟩
   intro u ω η τ
   let w:Ŭ B k n g u:=⟨ω,η,τ⟩
   refine ⟨?_,λ ζ split↦Θ.2 ⟨ι,u,w,ζ,split⟩,?_⟩
   · intro l
     by_cases ξ:∀j,u j≤ t^(303*k^100)
     · exact zS.2 (Or.inr (Θ.2 ⟨ι,u,w,ξ,l⟩))
     · push Not at ξ
       exact zS.2 (Or.inl (Θ.2 ⟨ι,u,ω,η,τ,ξ⟩))
   · intro ζ f q h i j ij qj lt ub mx nx
     exact ⟨λ ν↦az ι y.le (l1 _ _ tp) ω (pr n y ρ).1 h i j qj lt ub ν,
       λ ψ↦Θ.2 ⟨ι,u,w,ζ,f,q,h,i,j,ij,qj,lt,ub,mx,nx,ψ⟩⟩
end Ď
namespace ą.ċ
open Finset Real
lemma jc (z R X N J P w:W)[Φ P](k:N<P)(zn:z≤ N)
  (h:W→ Prop)(e:∀u,h u→ X/u≤ N)(g:∀u,h u→ u≤ J)
  (K:W→ Ξ→ Λ)(E:O)
  (j:∀U:À W,U⊆Ä 1 J→(∀u∈U,h u)→
   ∀(a:W→ Λ) (b:Ξ→ Λ),(∀u∈U,‖a u‖≤1)→(∀x∈Â (0:Ξ) (0+N),‖b x‖≤1)→
   ‖∑x∈Â (0:Ξ) (0+N),b x*∑u∈U,a u*K u x‖^2≤ E):
  let d:=(ŋ Ψ (Æ z));let r:=λ I:À W↦∏p∈I,p
  let f:=λ p↦(ŋ (p<·) d).powerset.filter λ I↦r I≤ R∧R<p*r I∧h (p*r I)
  ‖∑p∈d,∑I∈f p,((-1:Λ)^#I)*∑m∈(ŋ (λ m↦w<p*r I*m) (Ä 1 (X/(p*r I)))),
    (bv m p:Λ)*K (p*r I) (m:Ξ)‖≤(1+Δ P)*((1+Δ P)*sqrt E):=by
 intro d r f
 let U:=(d.sigma f).image (λ c↦c.1*r c.2)
 let ⟨t,v,l,n⟩:=iP z R h
 have pos u (s:u∈U):=m2 (l u s).1
 have good u (s:u∈U):=(l u s).2.1
 let i:U⊆Ä 1 J:=λ u s↦É.2 ⟨pos _ s,g _ (good _ s)⟩
 rw[n X N w (λ u m↦K u (m:Ξ)) (λ u s↦e _ (good u s))]
 exact iM P N U t w X K E k
  (λ u s↦⟨pos _ s,(l _ s).2.2.1,((l _ s).2.2.2.1.le.trans zn)⟩)
  (j U i good) v (λ u s↦(l _ s).2.2.2.2)
lemma f9 {k:W}(i:Fin k)(v:Ā k)(a M h J N P z R X t:W)
  [Φ M][Φ P](zn:z≤ N)(n:N<P)(g:∀j,a≡j.1 [MOD v j])
  (f:∀j,∀p:W,Ψ p→ p∣v j→ k≤ p):
  let D:=∏j∈Ź univ i,v j
  ∀[Φ D],Ã M D→ Ð D→(∀p∈Ò D,2<p)→
  let C:=(Δ (M*D:W)+(N:O)/(M*D:W))*(4^#(Ò D)*sqrt D*M);let E:=N*((J:O)*N+C*(J*(2*sqrt (D.gcd h)*(J*∑r∈Ł D,1/sqrt r))));let b:=λ u:W↦(h:Γ (M*D))*((a:Γ (M*D))-i.1)*(u:Γ (M*D))⁻¹
  let l:=λ u:W↦u≤ J∧Ã u (M*D)∧X/u≤ N
  let c:=(ŋ Ψ (Æ z));let r:=λ I:À W↦∏p∈I,p
  let d:=λ p↦(ŋ (p<·) c).powerset.filter λ I↦r I≤ R∧R<p*r I∧l (p*r I)
  ‖∑p∈c,∑I∈d p,((-1:Λ)^#I)*∑m∈(ŋ (λ m↦t<p*r I*m) (Ä 1 (X/(p*r I)))),
    (bv m p:Λ)*Ċ (M*D) (b (p*r I)) (m:Γ (M*D))‖≤(1+Δ P)*((1+Δ P)*sqrt E):=by
 intro D _ β δ α C E b l c r d
 let lg:0≤ Δ ((M*D:W):O):=m4 _
 let e:=jc z R X N J P t n zn l (λ u s↦s.2.2) (λ u s↦s.1)
  (λ u x↦Ċ (M*D) (b u) (x:Γ (M*D))) E (by
   intro U w y A B ε γ
   let card:(#U:O)≤ J:=by exact_mod_cast(Þ w).trans_eq (by simp)
   apply(eg i v a M h J U w g f 0 N A B ε γ β δ α
    (λ u s↦(y u s).2.1)).trans
   change(N:O)*(#U*N+C*(#U*(2*sqrt (D.gcd h)*(J*∑r∈Ł D,1/sqrt r))))≤ E
   dsimp[E]
   gcongr)
 simpa[Gm] using e
end ą.ċ
namespace Ď
open Finset ą Ĉ ą.ċ
noncomputable def a8 (q X i h a e:W):Λ:=
 if z:q=0 then 0 else
   haveI:Φ q:=⟨z⟩
   let x:=((q*e:W):O)⁻¹
   (x:Λ)*(∑j∈Â 0 X,Ķ (Â X (3*X)) (h:Ξ) (i+j) x)*
     ž ((h:Γ q)*((a:Γ q)-(i:Γ q))*(e:Γ q)⁻¹)
def a7 (Q b X z k:W) (c:(Ā k)→ Prop):=
 (AO λ _:Fin k↦ck z (2*X)).filter λ v ↦
   Ð (∏j,v j)∧(Ã Q (∏j,v j)) ∧
   (∃a,a≡b [MOD Q]∧∀j:Fin k,a≡j.1 [MOD v j])∧c v
lemma b8 (Q b B X z θ η k g h:ℕ) (i:Fin k)
   (n:(Ā k)→ Prop) (o:(Ā k)→ℕ→ Prop)
   [Φ Q] [Φ g] (x:(Ã Q g)) (l:∀p∈Ò g,p<z) :
   let W:=(Ŷ Q b B X z θ η á).filter λ c ↦ n c.1∧o c.1 c.2
   let D:=λ v:Ā k ↦ ∏j,v j
   let M:=λ v ↦ Q*D v
   let q:=λ c:(_:Ā k)×ℕ ↦ M c.1*c.2
   let d:=λ v ↦ Ő Q b á v
   let f:=λ v ↦ (Ä 1 (2*X/D v)).filter λ e ↦
     ă z e∧X<B*(D v*e)∧8*B≤ e∧θ<e∧e≤ η∧(Ã (M v) e)∧o v e
   let bg:=λ v a ↦ if co:(Ã (M v) g) then (Û co (d v) a).1 else 0
   (∑c∈W,∑a∈đ (q c) (ŝ Q b i.1 á c) k g,
     (((((q c)*g:ℕ):O)⁻¹):Λ)*hO ((q c)*g) X a h) =
     ∑a∈đ 1 0 k g,∑v∈a7 Q b X z k n,∑e∈f v,
       a8 (M v*g) X i.1 h (bg v a) e:=by
 intro W D M q d f bg
 let t:W=(a7 Q b X z k n).sigma f:=by
   ext c
   simp only [W,Ŷ,Θ,mem_sigma,a7,f,D,M]
   tauto
 rw [t,a5,ç (s:=đ 1 0 k g)]
 apply Á rfl
 intro v ν
 let mem:=mem_filter.1 ν
 let dp:0<D v:=mem.2.1.ne_zero.bot_lt
 let mp:=Î (a2 Q) dp
 let _:Φ (M v):=⟨mp.ne'⟩
 let r:(Ã (M v) g):=by
   apply x.mul_left
   apply a3
   intro p ε ξ ζ
   let ⟨j,_,κ⟩:=(ε.prime.dvd_finsetProd_iff v).1 ξ
   exact (ę.1 (Ĳ.1 mem.1 j)).2.2 p ε
     (l _ (þ.2 ⟨ε,ζ,ň g⟩)) κ
 rw [ç (s:=đ 1 0 k g)]
 apply Á rfl
 intro e μ
 let ⟨sz,y,_,_,_,_,me,_⟩:=mem_filter.1 μ
 let u:0<e:=(É.1 sz).1
 let _:Φ e:=⟨u.ne'⟩
 let eg:(Ã e g):=by
   apply a3
   intro p ε ι ζ
   exact y p ε (l p (þ.2 ⟨ε,ζ,ň g⟩)) ι
 let m:=ŝ Q b i.1 á ⟨v,e⟩
 let ae:m=(Û me (d v) i.1).1:=jn me
 let phase:=ho (M v) e g k X h m (d v) i.1 me eg r
   (ae ▸ (Û me (d v) i.1).2.1) (ae ▸ (Û me (d v) i.1).2.2)
 change (∑a∈đ (M v*e) m k g, (((((M v*e)*g:ℕ):O)⁻¹):Λ)*hO ((M v*e)*g) X a h)=_
 rw [← Ë]
 simp only [hO,dif_neg (ň ((M v*e)*g))]
 rw [phase,Ë]
 apply Á rfl
 intro a _
 let eq:M v*e*g=M v*g*e:=by ring
 let w:M v*g ≠ 0:=(Î mp (a2 g)).ne'
 simp only [a8,bg,jn r,dif_neg w,
   eq,cY,i7]
 ac_rfl
open Filter Real
def d1 {k:ℕ} (B n T U W V:ℕ) (g:Ā k) (i:Fin k):Prop:=
 ∃u, Ŭ B k n g u∧(∀l,u l≤ U) ∧
   ∃f q:Ā k, (∀l,u l=f l*q l∧f l≤ T^3∧(q l=1∨(q l).Prime∧T<q l)) ∧
   ∃j, i≠j∧W<q j∧q j<q i∧q i≤ U∧(∀l,q l≤ q i) ∧
     (∀l,l≠i→ q l≤ q j)∧(∀l,l≠i→ V*q l≤ q i)
def a6 {k:ℕ} (T W V:ℕ) (i:Fin k) (v:Ā k) (e:ℕ):Prop:=
 ∃ f q:Ā k, v i=f i∧(∀l,f l≤ T^3) ∧
     (∀l,l≠i→ v l=f l*q l∧(q l=1∨(q l).Prime∧T<q l)) ∧
     ∃j, i≠j∧W<q j∧q j<e∧(∀l,l≠i→ q l≤ q j)∧(∀l,l≠i→ V*q l≤ e)
lemma g1 {k T W V:ℕ} (i:Fin k) (v:Ā k) :
   Monotone (a6 T W V i v):=by
 intro e E le s
 let ⟨f,q,fi,a,b,j,h,g,yQ,d,c⟩:=s
 exact ⟨f,q,fi,a,b,j,h,g,yQ.trans_le le,d,λ l li↦(ó (c l li) le)⟩
lemma d9 {k T W V:ℕ} (i:Fin k) (v:Ā k)
   (b:∃e,a6 T W V i v e) :
   ∃A,a6 T W V i v A∧∀e,a6 T W V i v e↔A≤ e:=by
 refine ⟨Nat.find b,Nat.find_spec b,λ e↦⟨λ h↦Nat.find_min' b h,?_⟩⟩
 exact λ h↦g1 i v h (Nat.find_spec b)
def b7 {k:ℕ} (Q b B X z T U W V:ℕ) (i:Fin k):=
 (Ŷ (l:=k) Q b B X z W U á).filter λ c ↦
   ă T c.2∧a6 T W V i c.1 c.2
lemma c4 {B k n z X Q b T U W V:ℕ} {g:Ā k}
   (s:k≤ n) (m:∏j,g j=AU k) (h:∀j:Fin k,g j∣n-j)
   (w:Ð (ź n k)) (e:ă z (ź n k)) (t:n≡b [MOD Q])
   (v:X<n∧n≤2*X) (tw:1≤ W) (r:8*B≤ W+1)
   (a:∀p:ℕ,Ψ p→ z≤ p→ (Ã Q p)) (i:Fin k)
   (o:d1 B n T U W V g i) :
   ∃c ∈ b7 Q b B X z T U W V i,
     n≡ŝ Q b i.1 á c [MOD (Q*∏l,c.1 l)*c.2]:=by
 let ⟨u,ε,_,f,q,x,j,μ,η,ji,θ,_,y,ζ⟩:=o
 let ⟨κ,ti⟩:(q i).Prime∧T<q i:=(x i).2.2.resolve_left (by omega)
 let L:=c0 s m h ε w e t v i (f i) (q i)
   (x i).1 ⟨η.trans ji,θ⟩ (by omega) a
 refine ⟨⟨ed u i (f i),q i⟩,Θ.2 ⟨L.1,?_,f,q,by simp,λ l↦(x l).2.1,?_,
   j,μ,η,ji,y,ζ⟩,L.2⟩
 · intro p ι ν d
   let eq:=(AX ι κ).1 d
   omega
 · grind
lemma c1 (k Q b B w:ℕ) (e:0<Q) (bp:0<B) (o:12≤ k)
   (kw:2*k<w) (lw:1000*(k:O)≤ Δ w) (y:O) (yp:0<y) :
   ∀ᶠ X:ℕ in bg, let z:=(X:O)^((3:O)^k)⁻¹;let Z:=⌈z⌉₊
   ∀(T U W V G:ℕ) (H:ć) (S:Ą) (g:Ā k),
   let M:=λ c:(_:Ā k)×ℕ ↦ (Q*∏j,c.1 j)*c.2
   let a:=λ i ↦ ŭ (b7 Q b B X Z T U W V i) M
     (ŝ Q b i.1 á) k X (G^4) G H
   0<G→(w:O)<z→ z≤ G→400*(k:O)^2+2≤ Δ G/Δ z→2*G^4*B≤ X →
   1≤ W→8*B≤ W+1→ H.Pairwise (·>·)→(∀p∈H,Ψ p∧w<p∧(p:O)<z∧Ã Q p) →
   (∀p:ℕ,Ψ p→ Z≤ p→ (Ã Q p)) →
   y/(Δ X)^k≤ ā k H→((X:O)/Q)*(ā k H/8)<#S →
   (∏j,g j)=AU k→ S⊆Â X (2*X)→(∀n∈S,∀p∈H,¬n%p<k) →
   (∀n∈S,k≤ n∧n≡b [MOD Q]∧Ð (ź n k)∧ă Z (ź n k)∧∀j:Fin k,g j∣n-j) →
   16*(∑i,a i)≤(X:O)*#S →
   4*#(S.filter λ n↦∃i,d1 B n T U W V g i)<#S:=by
 filter_upwards [ig k k Q b B w k 1 (by decide) e bp o kw lw y yp,ĝ 1] with X ζ xp
 intro z Z T U W V G H S g M a gp wz ω ο σ tw δ ξ ψ τ χ α φ γ ρ υ β
 let A:=λ i ↦ S.filter λ n↦d1 B n T U W V g i
 have one i:(X:O)*#(A i)<X*#S/(64*((k:O)+1))+2*a i:=by
   let F:=λ _:(_:Ā k)×ℕ ↦ ({0}:Ą)
   let l:=ζ á i.1 W U G H S (A i) (b7 Q b B X Z T U W V i) F
     (ĭ ..) (by simp [F]) gp wz ω ο σ ξ ψ χ α
     (ó (ĭ ..) γ) (λ n t↦ρ n (ĭ _ _ t)) (by
       intro n t
       let ⟨v,s⟩:=Θ.1 t
       let ⟨κ,η,ν,r,u⟩:=υ n v
       let ⟨c,μ,θ⟩:=c4 κ φ u ν r η (à.1 (γ v)) tw δ τ i s
       exact ⟨c,μ,singleton_nonempty _,θ⟩)
   simpa [a,M,ŭ,F,a5,sum_singleton] using l
 let E:=S.filter λ n↦∃i,d1 B n T U W V g i
 let ε:E⊆univ.biUnion A:=by
   intro n t
   let ⟨v,i,s⟩:=Θ.1 t
   exact zk.2 ⟨i,ë _,Θ.2 ⟨v,s⟩⟩
 let card:(#E:O)≤∑i:Fin k,(#(A i):O):=mod_cast (ó (Þ ε) jt)
 let m:(X:O)*#E≤∑i:Fin k,((X:O)*#S/(64*((k:O)+1))+2*a i):=by
   apply (Ê card (Ü X)).trans
   rw [Ë]
   exact Å λ i _↦(one i).le
 rw [ł,ò,ì,card_univ,FZ,← Ë] at m
 let x:0<(X:O):=mod_cast xp
 let c:=ő k H (λ p ι↦kw.trans (ψ p ι).2.1)
 let h:=(jd (Ŋ x (by exact_mod_cast e:(0:O)<Q)) (Ŋ c (by norm_num:(0:O)<8))).trans α
 let f:(k:O)*((X:O)*#S/(64*(k+1)))≤ X*#S/64:=by
   rw [← mul_div_assoc,DU (by positivity) (by norm_num)]
   linarith only [í x.le h.le]
 let d:(X:O)*(4*#E)<(X:O)*#S:=by linarith only [m,f,β,jd x h]
 exact_mod_cast (oc d x.le)
end Ď
namespace ą.ċ
open Finset
lemma a9 (q) [Φ q] (a) (u m:W) :
   Ċ q a ((u*m:W):Γ q) =
     if (Ã u q) then Ċ q (a*(u:Γ q)⁻¹) (m:Γ q) else 0:=by
 by_cases b:(Ã u q)
 · let un:=(Fg u q).2 b
   rw [Õ b,š]
   by_cases mn:é (m:Γ q)
   · let c:((u:Γ q)*m)⁻¹=(u:Γ q)⁻¹*(m:Γ q)⁻¹:=by
       apply FV
       calc
         _=((u:Γ q)*(u:Γ q)⁻¹)*((m:Γ q)*(m:Γ q)⁻¹):=by ring
         _=_:=by rw [FU _ un,FU _ mn,Ĩ]
     simp only [Ċ,Õ (un.mul mn),Õ mn,c,ô]
   · simp [Ċ,IsUnit.mul_iff,mn]
 · let un:=mt (Fg u q).1 b
   simp [Ċ,š,IsUnit.mul_iff,un,b]
lemma g7 (q:W) [Φ q] (a:Γ q) (b X u:W)
   (up:0<u) (le:b≤ X) :
   (∑m∈(ŋ (λ m↦b<u*m) (Ä 1 (X/u))),Ċ q a (m:Γ q)) =
     ŗ q a (b/u:W) (X/u-b/u):=by
 have cut m:b<u*m↔b/u < m:=by rw [Ge up,ê m u]
 have d:b/u≤ X/u:=j5 le
 unfold ŗ
 generalize b/u=L at cut d ⊢
 generalize X/u=H at d ⊢
 apply sum_bij' (λ (n:W) _↦(n:Ξ)) (λ (x:Ξ) _↦x.toNat)
 · grind
 · grind
 · intros
   simp
 · grind
 · intro n _
   simp
lemma b2 (q:W) [Φ q] (a:Γ q) (X k z R:W)
   (g:0<R) (le:k≤ X) :
   let P:=(ŋ Ψ (Æ z))
   let r:=λ I:Ą ↦ ∏p∈I,p
   let b:=λ u:W ↦ a*(u:Γ q)⁻¹
   let C:=(l0 P).filter λ I ↦ r I≤ R∧(Ã (r I) q)
   let c:=λ p ↦ (ŋ (p<·) P).powerset.filter λ I ↦
     r I≤ R∧R<p*r I∧(Ã (p*r I) q)
   (∑n∈(ŋ (ă z) (Â k X)),Ċ q a (n:Γ q)) =
     (∑I∈C,(-1:Λ)^#I * ŗ q (b (r I)) (k/r I:W) (X/r I-k/r I)) -
     ∑p∈P,∑I∈c p,(-1:Λ)^#I * ∑m∈(ŋ (λ m↦k<p*r I*m) (Ä 1 (X/(p*r I)))),
       (bv m p:Λ)*Ċ q (b (p*r I)) (m:Γ q):=by
 intro P r b C c
 let F:=λ n:W ↦ if k<n then Ċ q a (n:Γ q) else 0
 let f:(∑n∈Ä 1 X,(bv n z:Λ)*F n)=∑n∈(ŋ (ă z) (Â k X)),Ċ q a (n:Γ q):=by
   let d:(ŋ (ă z) (Â k X))=(Ä 1 X).filter λ n↦ă z n∧k<n:=by
     ext n;simp only [Θ,É,à];by_cases h:ă z n <;> simp [h];omega
   rw [d,ð];apply Á rfl;intro n _
   by_cases h:ă z n <;> by_cases l:k<n <;> simp [F,bv,h,l]
 rw [← f,(f2 X z R g F)];congr 1
 · simp only [C,ð,Int.cast_pow,Int.cast_neg,Int.cast_one]
   apply Á rfl;intro I t
   change (if r I≤ R then _ else _)=_
   by_cases j:r I≤ R
   · by_cases i:(Ã (r I) q)
     · rw [Õ j,Õ ⟨j,i⟩,← g7 q _ k X (r I)
         (AA (λ p s↦(mem_filter.1 ((mem_powerset.1 t) s)).2.pos)) le,ð]
       congr 1;apply Á rfl;intro m _
       dsimp only [r] at i ⊢
       simp only [F,a9,Õ i,b]
     · rw [Õ j,Ý (by tauto:¬(r I≤ R∧(Ã (r I) q)))]
       dsimp only [r] at i ⊢
       simp only [F,a9,Ý i,ite_self,sum_const_zero,mul_zero]
   · simp [j]
 · apply Á rfl;intro p s
   simp only [c,ð,Int.cast_pow,Int.cast_neg,Int.cast_one]
   apply Á rfl;intro I _
   change (if r I≤ R∧R<p*r I then _ else _)=_
   by_cases j:r I≤ R∧R<p*r I
   · by_cases i:(Ã (p*r I) q)
     · rw [Õ j,Õ ⟨j.1,j.2,i⟩]
       congr 1;apply Á rfl;intro m _
       dsimp only [r] at i ⊢
       by_cases lm:k<p*(∏p∈I,p)*m <;> simp only [F,lm,if_true,if_false,b,a9,Õ i,mul_zero]
     · rw [Õ j,Ý (by tauto:¬(r I≤ R∧R<p*r I∧(Ã (p*r I) q)))]
       dsimp only [r] at i ⊢
       simp only [F,a9,Ý i,ite_self,mul_zero,sum_const_zero]
   · let no:¬(r I≤ R∧R<p*r I∧(Ã (p*r I) q)):=λ h↦j ⟨h.1,h.2.1⟩
     rw [Ý j,Ý no]
open Real
lemma f1 {k:W} (i:Fin k) (v:Ā k)
   (a M h J N P z R X y:W) [Φ M] [Φ P]
   (zn:z≤ N) (s:N<P) (q:0<R) (m:y≤ X)
   (l:z*R≤ J) (g:X/R≤ N)
   (f:∀j,a≡j.1 [MOD v j]) (o:∀j,∀p:W,Ψ p→ p∣v j→ k≤ p) :
   let D:=∏j∈Ź univ i,v j
   ∀[Φ D], (Ã M D)→ Ð D→(∀p∈Ò D,2<p) →
   let b:=(h:Γ (M*D))*((a:Γ (M*D))-i.1)
   let C:=(Δ (M*D:W)+(N:O)/(M*D:W))*(4^#(Ò D)*sqrt D*M)
   let E:=N*((J:O)*N+C*(J*(2*sqrt (D.gcd h)*(J*∑r∈Ł D,1/sqrt r))))
   ‖∑e∈(ŋ (ă z) (Â y X)),Ċ (M*D) b (e:Γ (M*D))‖≤
     R*((Δ (M*D:W)+(X:O)/(M*D:W))*(4^#(Ò D)*sqrt D*sqrt (h.gcd D)*M)) +
     (1+Δ P)*((1+Δ P)*sqrt E):=by
 intro D _ α γ β b C E
 let c:=(ŋ Ψ (Æ z))
 let r:=λ I:Ą ↦ ∏p∈I,p
 let first:=f6 i v a M h R X f o α γ β c
   (λ _ ε↦(mem_filter.1 ε).2) (λ I:Ą ↦ ((y/r I:W):Ξ)) (λ I:Ą ↦ X/r I-y/r I) (λ I↦(-1:Λ)^#I)
   (by simp) (λ I _↦(ó (Ev ..) (j6 ..)))
 have boxes p (ε:p∈c) :
     ((ŋ (p<·) c).powerset.filter λ I ↦ r I≤ R∧R<p*r I∧(Ã (p*r I) (M*D))) =
     ((ŋ (p<·) c).powerset.filter λ I ↦ r I≤ R∧R<p*r I ∧
       p*r I≤ J∧(Ã (p*r I) (M*D))∧X/(p*r I)≤ N):=by
   ext I
   simp only [Θ]
   constructor
   · rintro ⟨mem,u,w,x⟩
     exact ⟨mem,u,w,(ó (ö ((è.1 (mem_filter.1 ε).1).le) u) l),x,
       (ó (Nat.div_le_div_left w.le q) g)⟩
   · rintro ⟨mem,u,w,_,x,_⟩
     exact ⟨mem,u,w,x⟩
 rw [b2 _ b X y z R q m]
 apply (ó (EC ..) (û first ?_))
 apply ó (yQ ?_) (f9 i v a M h J N P z R X y zn s f o α γ β)
 congr 1
 apply Á rfl
 intro p ε
 apply Á (boxes p ε)
 intros
 rfl
end ą.ċ
namespace Ď
open Finset ą Ĉ ą.ċ
lemma d6 (Q b B X z t r k H G:ℕ) (i:Fin k)
   (l:(Ā k)→ Prop) (f:(Ā k)→ℕ→ Prop)
   [Φ Q] (m:ć) (n:∀p∈m,Ψ p∧p<z∧Ã Q p) :
   let W:=(Ŷ Q b B X z t r á).filter λ c ↦ l c.1∧f c.1 c.2
   let D:=λ v:Ā k ↦ ∏j,v j
   let M:=λ v ↦ Q*D v
   let q:=λ c:(_:Ā k)×ℕ ↦ M c.1*c.2
   let d:=λ v ↦ (Ä 1 (2*X/D v)).filter λ e ↦
     ă z e∧X<B*(D v*e)∧8*B≤ e∧t<e∧e≤ r∧(Ã (M v) e)∧f v e
   let bg:=λ v g a ↦ if co:(Ã (M v) g) then (Û co (Ő Q b á v) a).1 else 0
   let β:=400*(k:O)^2
   ŭ W q (ŝ Q b i.1 á) k X H G m =
     ∑h∈Ä 1 H,‖∑g∈Đ true β G m,(en true β G m g:Λ)*
       ∑a∈đ 1 0 k g,∑v∈a7 Q b X z k l,∑e∈d v,
         a8 (M v*g) X i.1 h (bg v g a) e‖:=by
 intro W D M q d bg β
 unfold ŭ
 apply Á rfl
 intro h _
 congr 1
 apply Á rfl
 intro g w
 let gs:=Ĉ.ť true β G m (λ p h↦(n p h).1) g w
 let _:Φ g:=⟨gs.1.ne'⟩
 let mg:(Ã Q g):=by
   apply a3
   intro p u ζ ε
   exact (u.coprime_iff_not_dvd.1 (n p (gs.2 p (þ.2 ⟨u,ε,gs.1.ne'⟩))).2.2.symm) ζ
 let eq:=b8 Q b B X z t r k g h i l f mg
   (λ p y↦(n p (gs.2 p y)).2.1)
 apply Eq.trans _ (Ö (λ x:Λ↦(en true β G m g:Λ)*x) eq)
 simp [W,q,M,D,β,Ë,zh,Complex.ofReal_mul,cY,ô]
lemma c2 (q X B i h a z p s:W) [Φ q]
   (xp:0<X) (m:i≤ X) (k:p<s) (c:X≤ B*(q*(p+1))) :
   ∃y, p≤ y∧y≤ s ∧
     ‖∑e∈(ŋ (λ e↦ă z e∧Ã e q) (Â p s)),a8 q X i h a e‖≤
     ‖∑e∈(ŋ (ă z) (Â p y)),Ċ q ((h:Γ q)*((a:Γ q)-i)) (e:Γ q)‖ *
       ((X:O)*(2*(B:O)+12*Ž*(h:O)*(B:O)^2)):=by
 let C:=(ŋ (ă z) (Â p s))
 let n:=λ e:W ↦ e-(p+1)
 let F:=λ e:W ↦ Ċ q ((h:Γ q)*((a:Γ q)-i)) (e:Γ q)
 let u:=λ j:W ↦ ((q:O)*((p:O)+1+j))⁻¹
 let l:0<(q:O):=by simp_all;grind
 let d:Antitone u:=by
   intro x y xy;apply inv_anti₀ (by positivity);gcongr
 have nonneg j:0≤ u j:=by positivity
 let ⟨j,ζ,t⟩:=fl C n F (Â X (3*X)) (Â 0 X) h i (s-(p+1)) u d nonneg
 let f:(ŋ (λ e↦n e<s-(p+1)+1) C)=C:=by grind
 let g:(ŋ (λ e↦n e<j) C)=(ŋ (ă z) (Â p (p+j))):=by grind
 rw [f,g] at t
 refine ⟨p+j,by omega,by omega,ó (yQ ?_) (ó t (Ê ?_ (ã _)))⟩
 · congr 1
   rw [show (ŋ (λ e↦ă z e∧Ã e q) (Â p s))=(ŋ (λ e↦(Ã e q)) C) by
     ext
     simp [C,ny],ð]
   apply Á rfl
   intro e w
   let ⟨ε,_⟩:=mem_filter.1 w
   let eq:p+1+n e=e:=by dsimp [n];have:=à.1 ε;omega
   let ur:u (n e)=((q*e:W):O)⁻¹:=by
     dsimp [u]
     rw [š]
     congr 2
     exact_mod_cast eq
   rw [ur]
   by_cases v:(Ã e q)
   · let b:=(Fg e q).2 v
     simp [Õ v,a8,dif_neg (ň q),F,Ċ,Õ b]
   · let b:=mt (Fg e q).1 v
     simp [Ý v,F,Ċ,Ý b,mul_zero]
 · simpa [u,BB,DP,Gm] using fu X q p B i h xp (a2 q) m c
lemma f3 (B D M g X z m j:W) (bp:0<B) (dp:0<D) [Φ g]
   (a:∀p∈Ò g,p<z) :
   let A:=max m (max (8*B-1) (X/(B*D)))
   let E:=min (2*X/D) j
   ((Ä 1 (2*X/D)).filter λ e↦ă z e∧X<B*(D*e)∧8*B≤ e∧m<e∧e≤ j∧Ã M e) =
     (Â A E).filter λ e↦ă z e∧(Ã e (M*g)):=by
 intro A E
 ext e
 let b:X<B*(D*e)↔X/(B*D)<e:=by rw [Ge (Î bp dp),ê e (B*D),ô]
 simp [Θ,É,à,A,E,b]
 constructor
 · rintro ⟨⟨s,i⟩,c,x,d,l,h,f⟩
   let eg:(Ã e g):=by
     apply a3
     intro p k n r
     exact c p k (a _ (þ.2 ⟨k,r,ň g⟩)) n
   exact ⟨⟨⟨l,by omega,x⟩,i,h⟩,c,f.symm.mul_right eg⟩
 · rintro ⟨⟨⟨l,d,x⟩,i,h⟩,c,f⟩
   exact ⟨⟨by omega,i⟩,c,x,by omega,l,h,(Ã.coprime_dvd_right (DN M g) f).symm⟩
end Ď
namespace ą.ĉ
open Finset Real ą.ċ
structure d5 (t k Q M g q:ℕ) (f:Ā k) (ps:ć)
   (i j:Fin k) (a h:ℕ):Prop where
 rank:3≤ k
 base:4≤ t
 powRank:2^k≤ t
 smallMod:M≤ t
 sieve:g≤ t
 smallFactors:∀j,f j≤(t^600)^3
 prime:(Ψ q)
 primes:∀p∈ps,Ψ p
 nodup:ps.Nodup
 distinct:q∉ps
 count:(Ñ ps)≤ k
 terminal:t^600≤ q∧t^(600*k^96)*q≤ Q
 sizes:∀p∈ps,t^600≤ p∧t^(600*k^96)*p≤ Q
 indices:i≠j
 label:a≡j.1 [MOD q]
 primeLarge:k≤ q
 frequencyPos:0<h
 frequencySmall:h<q
variable {t k Q M g q:ℕ} {f:Ā k} {ps:ć}
 {i j:Fin k} {a h:ℕ} (cfg:d5 t k Q M g q f ps i j a h)
include cfg
lemma e2 (J:W) (jp:0<J) (y:J≤ t^1200) (N P z R X ν:W) [Φ P]
   (o:N≤ Q/J) (zn:z≤ N) (E:N<P) (n:W→ Prop) :
   let s:=M*g*∏l,f l
   let d:=Ĵ q ps
   ∀ [Φ s] [Φ d], (Ã s d) →
   let b:=λ u:W ↦ (h:Γ (s*d))*((a:Γ (s*d))-i.1)*(u:Γ (s*d))⁻¹
   let K:=24*((Q/J:W):O)*(t:O)^(-(1/(2:O)^k))
   let v:=λ u:W ↦ u≤ J∧u<q∧(Ã u (s*d))∧X/u≤ N∧n u
   let c:=(ŋ Ψ (Æ z))
   let r:=λ I:Ą ↦ ∏p∈I,p
   let e:=λ p ↦ (ŋ (p<·) c).powerset.filter λ I ↦
     r I≤ R∧R<p*r I∧v (p*r I)
   ‖∑p∈c,∑I∈e p,((-1:Λ)^#I)*∑m∈(ŋ (λ m↦ν<p*r I*m) (Ä 1 (X/(p*r I)))),
     (bv m p:Λ)*Ċ (s*d) (b (p*r I)) (m:Γ (s*d))‖≤
     (1+Δ P)*((1+Δ P)*sqrt (N*((J:O)*N+(J:O)^2*K))):=by
 let ⟨χ,ξ,σ,φ,ω,υ,ρ,γ,τ,η,μ,ε,ζ,δ,κ,kp,hp,ψ⟩:=cfg
 intro s d _ _ ι b K v c r e
 let w:=b1 t k Q M g J q f χ ξ σ φ ω jp y υ ρ ps γ τ η μ
   ε ζ i j δ a h κ kp hp ψ 0 N o ι
 let B:=jc z R X N J P ν E zn v (λ u θ↦θ.2.2.2.1) (λ u θ↦θ.1)
   (λ u x ↦ Ċ (s*d) (b u) (x:Γ (s*d))) (N*((J:O)*N+(J:O)^2*K)) (by
     intro U β α A D wa ο
     let card:(#U:O)≤ J:=by exact_mod_cast (Þ β).trans_eq (by simp)
     apply (w.2 U A D (λ u θ↦⟨(α u θ).2.1,(α u θ).2.2.1⟩) wa ο).trans
     change (N:O)*(#U*N+#U^2*K)≤ _
     gcongr)
 simpa [Gm] using B
lemma f8 (R:W) (w:R≤ t^1200) (P:Ą) (ζ:∀p∈P,Ψ p) (X ι:W) (xq:X≤ Q) :
   let s:=M*g*∏l,f l
   let d:=Ĵ q ps
   ∀[Φ s] [Φ d], (Ã s d) →
   let b:=λ u:W ↦ (h:Γ (s*d))*((a:Γ (s*d))-i.1)*(u:Γ (s*d))⁻¹
   let r:=λ I:Ą ↦ ∏p∈I,p
   let S:=(l0 P).filter λ I ↦ r I≤ R∧(Ã (r I) (s*d))
   ‖∑I∈S,(-1:Λ)^#I * ŗ (s*d) (b (r I)) (ι/r I:W) (X/r I-ι/r I)‖≤
     (24*(Q:O)*(t:O)^(-(1/(2:O)^k)))*(1+Δ R):=by
 let ⟨β,τ,φ,ω,hg,ψ,υ,γ,χ,θ,σ,z,η,ij,ξ,kp,hp,δ⟩:=cfg
 intro s d _ _ ν b r S
 let ρ:=(t:O)^(-(1/(2:O)^k))
 let K:=24*(Q:O)*ρ
 have x {I} (m:I∈S):=Θ.1 m
 have y {I} (m:I∈S) p (κ:p∈I):=ζ p (mem_powerset.1 (x m).1 κ)
 have pos {I} (m:I∈S):0<r I:=AA (λ p κ↦(y m p κ).pos)
 let c:Ef r (S:Set (Ą)):=by
   intro I ε J α eq
   simpa [r,m0 (y ε),m0 (y α)] using Ö Ò eq
 have μ:S.image r⊆Ä 1 R:=by
   intro u ο
   obtain ⟨I,ε,rfl⟩:=ý.1 ο
   exact É.2 ⟨pos ε,(x ε).2.1⟩
 have one I (ε:I∈S) :
     ‖(-1:Λ)^#I*ŗ (s*d) (b (r I)) (ι/r I:W) (X/r I-ι/r I)‖≤ K*(r I:O)⁻¹:=by
   let o:=(b1 t k Q M g (r I) q f β τ φ ω hg (pos ε)
     ((x ε).2.1.trans w) ψ υ ps γ χ θ σ z η i j ij a h ξ kp hp δ
     (ι/r I:W) _ (ó (Ev (X/r I) (ι/r I)) (j5 xq)) ν).1 (r I) (x ε).2.2
   simp [kN,no,norm_one,one_pow,Ĩ]
   apply o.trans
   let e:((Q/r I:W):O)≤(Q:O)/(r I:O):=by
     apply (ÿ (show (0:O)<r I by exact_mod_cast pos ε)).2
     exact_mod_cast j7 Q (r I)
   calc
     _≤ 24*((Q:O)/(r I:O))*ρ:=by
       apply Ï (Ê e (by norm_num)) (by positivity)
     _=K*(r I:O)⁻¹:=by ring
 apply (ó (å ..) (ó (Å one) ?_))
 rw [← Ë,← jv (f:=λ n:W↦(n:O)⁻¹) c]
 change K*(∑u∈S.image r,(u:O)⁻¹)≤ K*(1+Δ R)
 apply Ê _ (by positivity)
 apply (Fn μ (by intros;positivity)).trans
 simpa [FT,Rat.cast_sum,fz,ex] using harmonic_le_one_add_log R
lemma c6 (R:W) (P z X κ:W) [Φ P] (G:0<z*R) (o:z*R≤ t^1200) (j:z*R<q)
   (xq:2*X≤ Q) (y:z*(z*R)≤ Q) (ι:Q<P) :
   let s:=M*g*∏l,f l
   let d:=Ĵ q ps
   ∀[Φ s] [Φ d], (Ã s d) →
   let b:=λ u:W ↦ (h:Γ (s*d))*((a:Γ (s*d))-i.1)*(u:Γ (s*d))⁻¹
   let c:=(ŋ Ψ (Æ z))
   let r:=λ I:Ą ↦ ∏p∈I,p
   let e:=λ p ↦ (ŋ (p<·) c).powerset.filter λ I ↦
     r I≤ R∧R<p*r I∧(Ã (p*r I) (s*d))
   let J:=λ m ↦ min (2^(m+1)) (z*R)
   let N:=λ m ↦ Q/J m
   let K:=λ m ↦ 24*((N m:W):O)*(t:O)^(-(1/(2:O)^k))
   ‖∑p∈c,∑I∈e p,(-1:Λ)^#I * ∑v∈(ŋ (λ v↦κ<p*r I*v) (Ä 1 (X/(p*r I)))),
     (bv v p:Λ)*Ċ (s*d) (b (p*r I)) (v:Γ (s*d))‖≤
     ∑m∈(ŋ (λ m↦R<J m) (Æ (zt 2 (z*R)+1))),
       (1+Δ P)*((1+Δ P)*sqrt ((N m:O)*((J m:O)*N m+(J m:O)^2*K m))):=by
 intro s d _ _ μ b c r e J N K
 let n:=λ p I ↦ zt 2 (p*r I)
 let F:=λ p I ↦ (-1:Λ)^#I * ∑v∈(ŋ (λ v↦κ<p*r I*v) (Ä 1 (X/(p*r I)))),
   (bv v p:Λ)*Ċ (s*d) (b (p*r I)) (v:Γ (s*d))
 have size p (ε:p∈c) I (α:I∈e p):p*r I≤ z*R:=
   ö (è.1 (mem_filter.1 ε).1).le (mem_filter.1 α).2.1
 have facts p (ε:p∈c) I (α:I∈e p) :
     let u:=p*r I
     let m:=n p I
     u≤ J m∧J m≤2*u∧X/u≤ N m:=by
   intro u m
   let up:0<u:=(yP R).trans_lt (mem_filter.1 α).2.2.1
   let E:2^m≤ u:=l9 2 up.ne'
   let w:u<2^(m+1):=l5 (by decide) _
   let jp:0<J m:=lt_min (by grind) G
   let j2:J m≤2*u:=(ó (nk ..) (by rw [ğ,ê];exact ï _ E))
   refine ⟨le_min w.le (size p ε I α),j2,(Ĭ jp).2 ?_⟩
   calc (X/u)*(J m)≤(X/u)*(2*u):=ï _ j2
        _=2*((X/u)*u):=by ring
        _≤ Q:=(ó (ï 2 (j7 X u)) xq)
 have part p (ε:p∈c) :
     (∑I∈e p,F p I)=∑m∈((Æ (zt 2 (z*R)+1)).filter λ m↦R<J m),∑I∈(ŋ (λ I↦n p I=m) (e p)),F p I:=by
   symm
   apply od
   intro I α
   exact mem_filter.2 ⟨è.2 (ES (l4 (size p ε I α))),
     (mem_filter.1 α).2.2.1.trans_le (facts p ε I α).1⟩
 change ‖∑p∈c,∑I∈e p,F p I‖≤ _
 rw [Á rfl part,ç]
 apply (å ..).trans
 apply Å
 intro m ν
 let jp:0<J m:=lt_min (by grind) G
 let x:J m≤ z*R:=min_le_right ..
 let zn:z≤ N m:=(Ĭ jp).2 (ó (ï _ x) y)
 let D:=e2 cfg (J m) jp (ó x o) (N m) P z R X κ
   ī zn ((j6 ..).trans_lt ι) (λ u↦zt 2 u=m) μ
 apply ó (yQ ?_) D
 congr 1
 apply Á rfl
 intro p ε
 apply Á _ (λ _ _↦rfl)
 ext I
 simp only [Θ,e,n]
 constructor
 · rintro ⟨⟨mem,sz,θ,ζ⟩,eq⟩
   let η:I∈e p:=mem_filter.2 ⟨mem,sz,θ,ζ⟩
   let B:=facts p ε I η
   change p*r I≤ J (zt 2 (p*r I))∧_∧X/(p*r I)≤ N (zt 2 (p*r I)) at B
   rw [eq] at B
   exact ⟨mem,sz,θ,B.1,(size p ε I η).trans_lt j,ζ,B.2.2,eq⟩
 · rintro ⟨mem,sz,θ,_,_,ζ,_,eq⟩
   exact ⟨⟨mem,sz,θ,ζ⟩,eq⟩
omit cfg in
lemma g4 (R J Q:W) (d:0<R) (g:R≤ J) (ρ:O) (l:0≤ ρ) :
   let N:=((Q/J:W):O)
   sqrt (N*((J:O)*N+(J:O)^2*(24*N*ρ)))≤ Q*sqrt (1/R+24*ρ):=by
 intro N
 let nj:N*J≤ Q:=by dsimp [N];exact_mod_cast j7 Q J
 let c:(N*J)^2≤(Q:O)^2:=by gcongr
 let e:(0:O)<R:=by exact_mod_cast d
 let a:N*(J*N)≤(Q:O)^2/R:=by
   apply (ÿ e).2
   calc
     _≤ N*(J*N)*J:=by gcongr
     _=(N*J)^2:=by ring
     _≤ _:=c
 let b:=Ï c (í (by norm_num:(0:O)≤24) l)
 rw [← Real.sqrt_sq (Ü Q),← ii (k9 _)]
 apply Real.sqrt_le_sqrt
 calc _=N*(J*N)+(N*J)^2*(24*ρ):=by ring
      _≤ (Q:O)^2/R+(Q:O)^2*(24*ρ):=û a b
      _=_:=by ring
lemma d3 (R:W) (P z X w:W) [Φ P] (r:0<z) (o:0<R) (c:z*R≤ t^1200) (j:z*R<q)
   (lx:w≤ X) (xq:2*X≤ Q) (n:z*(z*R)≤ Q) (y:Q<P) :
   let s:=M*g*∏l,f l
   let d:=Ĵ q ps
   ∀[Φ s] [Φ d], (Ã s d) →
   let b:=(h:Γ (s*d))*((a:Γ (s*d))-i.1)
   let ρ:=(t:O)^(-(1/(2:O)^k))
   ‖∑e∈(ŋ (ă z) (Â w X)),Ċ (s*d) b (e:Γ (s*d))‖≤
     (24*(Q:O)*ρ)*(1+Δ R)+(zt 2 (z*R)+1:W)*
       ((1+Δ P)*((1+Δ P)*(Q*sqrt (1/R+24*ρ)))):=by
 intro s d _ _ x b ρ
 let ε:=f8 cfg R (ó (Gh R r) c) (ŋ Ψ (Æ z)) (λ _ h↦(Θ.1 h).2)
   X w (by omega) x
 rw [b2 _ b X w z R o lx]
 apply (ó (EC ..) (û ε ((c6 cfg R P z X w (Î r o) c j xq n y x).trans ?_)))
 let U:=(1+Δ P)*((1+Δ P)*(Q*sqrt (1/R+24*ρ)))
 let lg:0≤1+Δ P:=by linarith [m4 P]
 let v:0≤ U:=by positivity
 apply (Å (g:=λ _↦U) ?_).trans
 · rw [ò,ì]
   apply Ï _ v
   exact_mod_cast (Þ (ĭ _ _)).trans_eq (card_range _)
 · intro m ζ
   let bd:=g4 R (min (2^(m+1)) (z*R)) Q o (Θ.1 ζ).2.le ρ (by positivity)
   exact Ê (Ê bd lg) lg
end ą.ĉ
namespace Ď
open Finset ą ą.ĉ
lemma g2 {k T W V A M:ℕ} (i) (v)
   (c:a6 T W V i v A) (d:Ð (∏j,v j))
   (mc:(Ã M (∏j,v j))) (e:1≤ W) :
   ∃(f:Ā k) (j:Fin k) (q:ℕ) (a:ć),
     i≠j∧(∀l,f l≤ T^3)∧Ψ q∧W<q∧q∣v j∧T<q∧V*q≤ A ∧
     (∀p∈a,Ψ p∧T<p∧V*p≤ A)∧a.Nodup∧q∉a∧Ñ a≤ k ∧
     (∏l,v l)=(∏l,f l)*Ĵ q a∧(Ã (M*(∏l,f l)) (Ĵ q a)):=by
 let ⟨f,r,fi,x,s,j,ζ,ι,_,_,ε⟩:=c
 let u:=ed r i 1
 let D:=∏l,u l
 let eq:(∏l,v l)=(∏l,f l)*D:=by
   rw [← prod_mul_distrib]
   apply Bf rfl
   intro l _
   by_cases li:l=i
   · grind
   · grind
 have all l:u l=1∨(u l).Prime∧T<u l∧V*u l≤ A:=by
   by_cases li:l=i
   · grind
   · grind
 let n:=((s j ζ.symm).2).resolve_left (by omega)
 let g:r j∈Ò D:=by
   apply þ.2
   let uj:u j=r j:=i6 ζ.symm ..
   exact ⟨n.1,uj ▸ Fx u (ë j),(d.squarefree_of_dvd (eq ▸ Ň D _)).ne_zero⟩
 let m:Ð D:=d.squarefree_of_dvd (eq ▸ Ň D _)
 have primes p (y:p∈Ò D):∃l,u l=p∧Ψ p∧T<p∧V*p≤ A:=by
   let prime:=BN y
   let ⟨l,_,z⟩:=(prime.prime.dvd_finsetProd_iff u).1 (BK y)
   rcases all l with η | h
   · exact False.elim (prime.not_dvd_one (η ▸ z))
   · let w:=(AX prime h.1).1 z
     exact ⟨l,w.symm,prime,w ▸ h.2⟩
 let S:=(Ź (Ò D) (r j))
 let a:=S.toList
 let b:Ĵ (r j) a=D:=by
   rw [fH]
   change S.toList.prod*r j=D
   rw [prod_toList,ê]
   exact (AI (Ò D) (λ p↦p) g).trans (Fh m)
 refine ⟨f,j,r j,a,ζ,x,n.1,ι,?_,n.2,ε j ζ.symm,?_,S.nodup_toList,?_,?_,b ▸ eq,?_⟩
 · rw [(s j ζ.symm).1]
   exact Ň .. 
 · intro p y
   exact (primes p (FI (mem_toList.1 y))).choose_spec.2
 · intro h
   exact notMem_erase _ _ (mem_toList.1 h)
 · let θ:(Ò D)⊆univ.image u:=by
     intro p y
     let ⟨l,eq,_,_,_⟩:=primes p y
     exact ý.2 ⟨l,ë _,eq⟩
   rw [show Ñ a=#S from length_toList S]
   exact (ó (Þ (erase_subset ..)) (ó (Þ θ) (card_image_le.trans_eq (by simp))))
 · rw [b]
   rw [eq] at mc d
   exact (mc.coprime_dvd_right (Ň D _)).mul_left (GC d)
open Real
lemma e8 {k} (V:À (Ā k)) (X A) (K)
   (h:0≤ K) (F:(Ā k)→ O)
   (b:∀v∈V,Ð (∏j,v j)∧(∏j,v j)≤ X∧(Ò (∏j,v j)).card≤ A)
   (f:∀v∈V,F v≤ K/(∏j,v j:W)) :
   ∑v∈V,F v≤ (K*((2^A)^k:W))*(1+Δ X):=by
 let D:=λ v:Ā k ↦ ∏j,v j
 let a:=λ d ↦ V.filter λ v↦D v=d
 have image v (l:v∈V):D v∈Ä 1 X:=É.2 ⟨(b v l).1.ne_zero.bot_lt,(b v l).2.1⟩
 rw [← od (g:=D) (t:=Ä 1 X) (s:=V) image F]
 have bound d (hd:d∈Ä 1 X):(∑v∈a d,F v)≤(K*((2^A)^k:W))*(d:O)⁻¹:=by
   by_cases m:(Ű (a d))
   · let ⟨u,n⟩:=m
     let ⟨mem,p⟩:=Θ.1 n
     let c:Ð d∧d≤ X∧#(Ò d)≤ A:=p ▸ b u mem
     let card:=eZ c.1 (a d) (λ v l↦(Θ.1 l).2)
     let C:#(a d)≤(2^A)^k:=(ó card (As (î (by decide) c.2.2) k))
     calc
       _≤ ∑_v∈a d,K/d:=Å λ v l↦by
         let e:D v=d:=(Θ.1 l).2
         simpa only [← e] using f v (Θ.1 l).1
       _=#(a d)*(K/d):=by simp
       _≤ ((2^A)^k:W)*(K/d):=by gcongr
       _=_:=by ring
   · rw [not_nonempty_iff_eq_empty.1 m,sum_empty]
     positivity
 apply (Å bound).trans
 rw [← Ë]
 apply Ê _ (by positivity)
 simpa only [FT,Rat.cast_sum,fz,ex] using harmonic_le_one_add_log X
open Filter Ĉ ą.ċ
lemma e9 (A m p:W) (b:O) (bp:0<b) (bt:b<3) :
   ∀ᶠ k:W in bg,∀(Q:W) (C y:O),0<Q→0<C→0<y →
   ∀ᶠ X:W in bg,let Z:=⌈(X:O)^((3:O)^k)⁻¹⌉₊;let G:=Z^(400*k^2+2);let H:=G^4
   let β:=400*(k:O)^2
   ∀(d:ć) (v S:O) (F:(Fin k)→ W→ W→ W→ Λ),
   (∀p∈d,Ψ p)→ d.Pairwise (·>·)→ y/(Δ X)^k≤ v→((X:O)/Q)*(v/8)<S →
   (∀i,∀h∈Ä 1 H,∀g∈Đ true β G d,∀a∈đ 1 0 k g,
     ‖F i h g a‖≤ C*(Δ X)^p*(X:O)^2*((H:O)^A*(X:O)^(-(1/((k:O)^m*b^k))))) →
   64*(∑i,∑h∈Ä 1 H,‖∑g∈Đ true β G d,(en true β G d g:Λ)*∑a∈đ 1 0 k g,F i h g a‖)<X*S:=by
 filter_upwards [b3 (A+3) m p b bp bt,ĝ 1] with k l kp
 intro Q C y γ ε yp
 let ck:0<(k:O)*C:=jd (by exact_mod_cast kp) ε
 filter_upwards [l Q _ y γ ck yp,ĝ 2] with X n xp
 intro Z G H β d v S F δ z w x α
 let xr:0<(X:O):=by positivity
 let f:0<Z:=Nat.ceil_pos.2 (d2 xr _)
 let gp:1≤ G:=ŕ f
 let gh:G≤ H:=by simpa [H,ĥ] using î gp (by decide:1≤4)
 let K:=C*(Δ X)^p*(X:O)^2*((H:O)^A*(X:O)^(-(1/((k:O)^m*b^k))))
 let lg:=m4 X
 let e:0≤ K:=by positivity
 let c:=iB ({0}:Ą) k H G gp d δ z (λ i h g a _↦F i h g a) K e
   (λ i h r g s a u _ _↦α i h r g s a u)
 simp [card_singleton,fr,Ŗ] at c
 apply n v S _ w x (c.trans ?_)
 calc _≤ (k:O)*H*(H:O)^2*K:=by gcongr
      _=_:=by ring
lemma e7 {Q b X z k g:ℕ} {l:Ā k→ Prop} {v:Ā k}
    (u:v∈a7 Q b X z k l) (y:(Ã Q g)) [Φ g]
    (d:∀p∈Ò g,p<z) (a:ℕ) :
    let D:=∏j,v j
    let M:=Q*D
    (Ã M g) ∧ ∀j:Fin k,
      (if c:(Ã M g) then (Û c (Ő Q b á v) a).1 else 0)
        ≡j.1 [MOD v j]:=by
 intro D M
 let ⟨r,_,_,m,_⟩:=Θ.1 u
 let e:(Ã M g):=by
   apply y.mul_left
   apply a3
   intro p n x w
   let ⟨j,_,s⟩:=(n.prime.dvd_finsetProd_iff v).1 x
   exact (ę.1 (Ĳ.1 r j)).2.2 p n
     (d _ (þ.2 ⟨n,w,ň g⟩)) s
 refine ⟨e,λ j↦?_⟩
 rw [jn e]
 apply ((Û e (Ő Q b á v) a).2.1.of_dvd
   ((Fx v (ë j)).trans (Ň D Q))).trans
 simpa [Ő,jn m] using m.choose_spec.2 j
lemma g8 {k:ℕ} (i:Fin k) (v:Ā k) (B D M g X z T U W V A:ℕ)
    (bp:0<B) (dp:0<D) [Φ g] (m:∀p∈Ò g,p<z) (zt:z≤ T)
    (ε:∀e,a6 T W V i v e↔A≤ e) :
   let L:=max (max W (max (8*B-1) (X/(B*D)))) (A-1)
   let E:=min (2*X/D) U
   ((Ä 1 (2*X/D)).filter λ e↦ă z e∧X<B*(D*e)∧8*B≤ e∧W<e∧e≤ U∧
      (Ã M e)∧(ă T e∧a6 T W V i v e)) =
     (Â L E).filter λ e↦ă T e∧(Ã e (M*g)):=by
 intro L E
 ext e
 let d:=Finset.ext_iff.1 (f3 B D M g X z W U bp dp m) e
 simp only [Θ,à,É] at d ⊢
 rw [ε]

 rw [max_lt_iff]
 constructor
 · grind
 · rintro ⟨⟨⟨l,h⟩,n⟩,t,y⟩
   let ⟨s,r,x,b,w,u,c⟩:=d.2 ⟨⟨l,n⟩,λ p ζ ps↦t p ζ (ps.trans_le zt),y⟩
   exact ⟨s,r,x,b,w,u,c,t,by omega⟩
lemma dn (t k:ℕ) (c:1≤ t) :
    let ρ:ℝ:=(t:ℝ)^(-(1/(2:ℝ)^k))
    let σ:ℝ:=(t:ℝ)^(-(1/(2*(2:ℝ)^k)))
    ρ≤ σ ∧ Ó (1/(t:ℝ)+24*ρ)≤5*σ:=by
 intro ρ σ
 let b:(1:ℝ)≤ t:=by exact_mod_cast c
 let pos:(0:ℝ)<t:=by linarith
 let p:(1:ℝ)≤2^k:=DX (by norm_num)
 let l:1/(2:ℝ)^k≤1:=(div_le_one (by positivity)).2 p
 let a:1/(t:ℝ)≤ ρ:=by
   rw [DZ,← Real.rpow_neg_one]
   apply zU b
   linarith
 let e:σ^2=ρ:=by

   rw [← nN pos.le]
   congr 1
   push_cast
   ring
 constructor
 · apply zU b
   let d:(0:ℝ)<2^k:=by positivity
   apply neg_le_neg
   apply Ej d
   linarith
 · apply (eu).2
   exact ⟨by positivity,by linarith only [a,e]⟩
lemma c7 {k t Q b B X z U g h:ℕ} (i:Fin k) (v:Ā k) (a:ℕ)
    {l:Ā k→ Prop} (hv:v∈a7 Q b X z k l)
    (hk:3≤ k) (ht:4≤ t) (kt:2^k≤ t) (qt:Q≤ t) (gt:g≤ t) (δ:0<h) (ht':h≤ t)
    (qp:0<Q) (bp:0<B) (gp:0<g) (xp:0<X) (ix:i.1≤ X)
    (zt:z≤ t^600) (qg:(Ã Q g)) (θ:∀p∈Ò g,p<z) :
    let D:=∏j,v j
    let M:=Q*D
    let T:=t^600
    let W:=t^(300*k^99)
    let V:=t^(600*k^96)
    let P:=4*X+1
    let σ:ℝ:=(t:ℝ)^(-(1/(2*(2:ℝ)^k)))
    let u:=if c:(Ã M g) then (Û c (Ő Q b á v) a).1 else 0
    let ζ:=(Ä 1 (2*X/D)).filter λ e↦ă z e∧X<B*(D*e)∧8*B≤ e∧W<e∧e≤ U∧
      (Ã M e)∧(ă T e∧a6 T W V i v e)
    ‖∑e∈ζ,a8 (M*g) X i.1 h u e‖ ≤
      ((24*(1+Δ t)+5*(Nat.log 2 (T*t)+1:ℕ)*(1+Δ P)^2)*
       σ*(4*X)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by
 intro D M T W V P σ u ζ
 let dp:0<D:=(Θ.1 hv).2.1.ne_zero.bot_lt
 let dr:(0:ℝ)<D:=by positivity
 let lg:0≤ Δ (P:ℝ):=m4 P
 let lt':0≤ Δ (t:ℝ):=m4 t
 let sp:0≤ σ:=bH (by positivity) _
 let nn:0≤((24*(1+Δ t)+5*(Nat.log 2 (T*t)+1:ℕ)*(1+Δ P)^2)*
       σ*(4*X)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by positivity
 by_cases ω:(Ű ζ)
 swap
 · simpa only [not_nonempty_iff_eq_empty.1 ω,sum_empty,norm_zero] using nn
 let ⟨e,he⟩:=ω
 let ⟨μ,_,_,_,_,_,_,_,ι⟩:=Θ.1 he
 let ⟨A,ξ,cut⟩:=d9 i v ⟨e,ι⟩
 let ep:=É.1 μ
 let E:=min (2*X/D) U
 let L:=max (max W (max (8*B-1) (X/(B*D)))) (A-1)
 let Y:=2*(2*X/D)
 let _:Φ g:=⟨gp.ne'⟩
 let _:Φ (M*g):=⟨(Î (Î qp dp) gp).ne'⟩
 let _:Φ P:=⟨Nat.succ_ne_zero _⟩
 let ε:=g8 i v B D M g X z T U W V A bp dp θ zt cut
 change ζ=(ŋ _ (Â L E)) at ε
 let win:=he
 rw [ε] at win
 let w:=à.1 (Θ.1 win).1
 let υ:B*D≤ B*(M*g):=by
   apply ï
   exact (Gh D qp).trans (j9 M gp)
 let dl:X/(B*D)≤ L:=(Dp ..).trans ((Dp ..).trans (Do ..))
 let φ:X≤ B*((M*g)*(L+1)):=by
   rw [← l6]
   exact (Ge (Î bp dp)).1 (ES dl) |>.le.trans
     (by simpa only [ñ (L+1)] using ġ (L+1) υ)
 let ⟨y,ly,ye,d⟩:=c2 (M*g) X B i.1 h u T L E xp ix (w.1.trans_le w.2) φ
 rw [← ε] at d
 let β:1≤ W:=l1 _ _ (by omega)
 let ⟨f,j,q,α,ij,fs,pq,wq,qv,tq,gap,ρ,nd,γ,cnt,prod,co⟩:=
   g2 i v ξ (Θ.1 hv).2.1 (Θ.1 hv).2.2.1 β
 let ⟨r,ν⟩:=e7 hv qg θ a
 let ay:A≤ Y:=((cut e).1 ι).trans (ep.2.trans (by omega))
 let big:600+(600+1)≤600*k^96:=by let p:=î (n:=k) (by omega) (by decide:1≤96);simpa using (show 1201≤600*k^96 by simp only [ĥ] at p;omega)
 let χ:T*(T*t)≤ Y:=by
   let κ (x a:ℕ):x^a*(x^a*x)=x^(a+(a+1)):=by rw [ü x a (a+1),ğ]
   let ο (a b:ℕ) (h:a+(a+1)≤ b):t^a*(t^a*t)≤ t^b:=(κ t a).le.trans (î (by omega) h)
   exact (ο 600 (600*k^96) big).trans ((j9 V pq.pos).trans (gap.trans ay))
 let tc:T*t≤ t^1200:=by
   rw [← ğ]
   apply î (by omega)
   decide
 let wexp:1200≤300*k^99:=by
   let p:=î (n:=k) (by omega) (by decide:2≤99)
   let s:=As hk 2
   omega
 let tt:t≤ T:=by simpa only [ĥ] using î (n:=t) (by omega) (by decide:1≤600)
 let kt':k≤ t:=(Nat.lt_two_pow_self).le.trans kt
 let ψ:d5 t k Y Q g q f α i j u h:=
   ⟨hk,ht,kt,qt,gt,fs,pq,λ p hp↦(ρ p hp).1,nd,γ,cnt,
    ⟨tq.le,gap.trans ay⟩,λ p hp↦⟨(ρ p hp).2.1.le,(ρ p hp).2.2.trans ay⟩,
    ij,(ν j).of_dvd qv,kt'.trans (tt.trans tq.le),δ,ht'.trans_lt (tt.trans_lt tq)⟩
 let yb:2*y≤ Y:=ï _ (ye.trans (nk ..))
 let yp:Y<P:=by let s:=j6 (2*X) D;omega
 let less:T*t<q:=by
   let aux (a b q:ℕ) (p:a+1≤ b) (h:t^b<q):t^a*t<q:=by rw [← ğ];exact (î (n:=t) (by omega) p).trans_lt h
   exact aux 600 (300*k^99) q (by omega) wq
 let eq:M*g=(Q*g*∏l,f l)*Ĵ q α:=by dsimp only [M,D];rw [prod];ring
 let nz:0<(Q*g*∏l,f l)*Ĵ q α:=eq ▸ Î (Î qp dp) gp
 let _:Φ (Q*g*∏l,f l):=⟨(Nat.pos_of_mul_pos_right nz).ne'⟩
 let _:Φ (Ĵ q α):=⟨(Nat.pos_of_mul_pos_left nz).ne'⟩
 let cg:(Ã g (Ĵ q α)):=r.symm.coprime_dvd_right ((prod ▸ Ň _ _).trans (Ň D Q))
 let cg':(Ã (Q*g*∏l,f l) (Ĵ q α)):=by rw [d0];exact co.mul_left cg
 let τ:=d3 ψ t P T y L (ħ (by omega) _) (by omega)
    tc less ly yb χ yp cg'
 let pref:‖∑e∈(ŋ (ă T) (Â L y)),Ċ (M*g)
     ((h:Γ (M*g))*((u:Γ (M*g))-i.1)) (e:Γ (M*g))‖≤(24*(Y:ℝ)*(t:ℝ)^(-(1/(2:ℝ)^k)))*(1+Δ t)+
      (Nat.log 2 (T*t)+1:ℕ)*((1+Δ P)*((1+Δ P)*(Y*sqrt (1/(t:ℝ)+24*((t:ℝ)^(-(1/(2:ℝ)^k))))))) :=by
   let η (m n:ℕ) [Φ m] [Φ n] (mn:m=n):
       (∑e∈(ŋ (ă T) (Â L y)),Ċ m ((h:Γ m)*((u:Γ m)-i.1)) (e:Γ m)) =
       ∑e∈(ŋ (ă T) (Â L y)),Ċ n ((h:Γ n)*((u:Γ n)-i.1)) (e:Γ n):=by subst n;rfl
   rw [η _ _ eq]
   exact τ
 let ⟨rho,root⟩:=dn t k (by omega)
 let yd:(Y:ℝ)*D≤4*X:=by
   exact_mod_cast (show Y*D≤4*X by rw [l6];have:=j7 (2*X) D;omega)
 apply (ÿ dr).2
 apply (Ï (d.trans
   (Ï pref (by positivity))) dr.le).trans
 simp only [Br,fr] at *
 calc
   _ ≤ ((24*(Y:ℝ)*σ)*(1+Δ t)+((Nat.log 2 (T*t):ℝ)+1)*
          ((1+Δ P)*((1+Δ P)*(Y*(5*σ)))))*
          (X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2))*D:=by gcongr
   _ = ((24*(1+Δ t)+5*((Nat.log 2 (T*t):ℝ)+1)*(1+Δ P)^2)*
       σ)*((Y:ℝ)*D)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)):=by ring
   _ ≤ _:=by gcongr
lemma g6 {t d m Y q A l:ℝ} (tp:0<t) (p:0<q)
    (n:0≤ A) (lp:0≤ l) (yp:0≤ Y)
    (c:d*m*t^20≤ Y) (e:d*m*t^20≤ q) :
    (l+Y/q)*(A*d*m)≤(l+1)*A*(Y/t^20):=by
 let s:=(ÿ (by positivity)).2 c
 let b:=(ÿ (by positivity)).2 e
 calc _=(l*(d*m)+(Y/q)*(d*m))*A:=by ring
      _≤(l*(Y/t^20)+(Y/q)*(q/t^20))*A:=by gcongr
      _=_:=by field_simp
lemma g3 {t K S Y J N C F P}
    (tp:1≤ t) (kp:1≤ K) (sp:1≤ S) (yp:0≤ Y) (jp:0≤ J) (w:0≤ N)
    (z:0≤ C) (fp:0≤ F) (r:1≤ P)
    (j:J≤ t^9) (n:N≤ Y/t^8) (c:C≤ K*(Y/t^20)) (f:F≤ t) :
    t^8*(C*F)+P*(P*sqrt (N*(J*N+C*(J*(2*F*(J*S)))))) ≤
      4*K*S*P^2*(Y/t):=by
 let pos:0<t:=by linarith
 let ζ:0≤ K:=by linarith
 let η:0≤ S:=by linarith
 let ε:0≤ P:=by linarith
 let m (a b:ℕ) (ab:a≤ b):t^a≤ t^b:=DJ tp ab
 let d (a b:ℕ) (ab:a≤ b):1/t^b≤1/t^a:=
   Ej (by positivity) (m a b ab)
 let y:=d 2 7 (by decide)
 let x:=d 2 9 (by decide)
 let s:=d 1 11 (by decide)
 let e:N*(J*N)≤ Y^2*(1/t^2):=by
   calc _≤(Y/t^8)*(t^9*(Y/t^8)):=by gcongr
        _=Y^2*(1/t^7):=by field_simp
        _≤_:=by gcongr
 let l:N*(C*(J*(2*F*(J*S))))≤(2*K*S)*Y^2*(1/t^2):=by
   calc _≤(Y/t^8)*((K*(Y/t^20))*(t^9*(2*t*(t^9*S)))):=by gcongr
        _=(2*K*S)*Y^2*(1/t^9):=by field_simp
        _≤_:=by gcongr
 let ks:1≤ K*S:=one_le_mul_of_one_le_of_one_le kp sp
 let p:sqrt (N*(J*N+C*(J*(2*F*(J*S)))))≤2*K*S*(Y/t):=by
   apply Real.sqrt_le_iff.2
   refine ⟨by positivity,?_⟩
   rw [DG]
   let v:1+2*(K*S)≤(2*(K*S))^2:=by linarith only [ks,k9 (K*S-1)]
   calc _≤ Y^2*(1/t^2)+(2*K*S)*Y^2*(1/t^2):=û e l
        _=(1+2*(K*S))*(Y^2*(1/t^2)):=by ring
        _≤(2*(K*S))^2*(Y^2*(1/t^2)):=by gcongr
        _=_:=by ring
 let u:t^8*(C*F)≤ K*(Y/t):=by
   calc _≤ t^8*((K*(Y/t^20))*t):=by gcongr
        _=(K*Y)*(1/t^11):=by field_simp
        _≤(K*Y)*(1/t^1):=by gcongr
        _=_:=by ring
 let α:1≤ S*P^2:=one_le_mul_of_one_le_of_one_le sp (DX r)
 calc _≤ K*(Y/t)+P*(P*(2*K*S*(Y/t))):=by gcongr
      _≤(K*(Y/t))*(S*P^2)+P*(P*(2*K*S*(Y/t))):=û (le_mul_of_one_le_right (by positivity) α) ī
      _≤_:=by linarith only [show 0≤ K*S*P^2*(Y/t) by positivity]
lemma g0 {t n B D e m:ℕ} (z:2≤ t) (ζ:11≤ n) (bt:B≤ t)
    (mt:m≤ t^2) (u:t^(202*n)<e) (l:e≤ t^(303*n))
    (x:t^(600*n)<B*(D*e)) (ε:e*D≤2*t^(600*n)) :
    sqrt (D:ℝ)*m*(t:ℝ)^20 ≤ (e:ℝ) ∧
    sqrt (D:ℝ)*m*(t:ℝ)^20 ≤ ((m*D:ℕ):ℝ):=by
 have w {a b:ℕ} (h:a≤ b):t^a≤ t^b:=î (by omega) h
 let p:t^(202*n)*D≤ t^(202*n)*t^(400*n):=by
   calc _≤ e*D:=ġ _ u.le
        _≤2*t^(600*n):=ε
        _≤ t^1*t^(600*n):=ġ _ (by simpa [ĥ] using z)
        _≤_:=by rw [← ü,← ü];apply w;omega
 let c:D≤ t^(400*n):=iJ p (ħ (by omega) _)
 let r:t^40≤ D:=by
   by_contra! d
   let s:B*(D*e)≤ t^1*(t^40*t^(303*n)):=ö (by simpa [ĥ] using bt) (ö d.le l)
   rw [← ü,← ü] at s
   exact x.not_ge (ó s (w (by omega)))
 let v:sqrt (D:ℝ)≤((t^(200*n):ℕ):ℝ):=by
   apply Real.sqrt_le_iff.2
   refine ⟨by positivity,?_⟩
   exact_mod_cast (show D≤(t^(200*n))^2 by rw [← Ġ];exact (ó c (w (by omega))))
 let y:(t:ℝ)^20≤ sqrt D:=by
   apply k0
   exact_mod_cast (show (t^20)^2≤ D by rw [← Ġ];exact r)
 constructor
 · calc _≤((t^(200*n):ℕ):ℝ)*(t^2:ℕ)*(t:ℝ)^20:=by gcongr
        _≤_:=by exact_mod_cast (show t^(200*n)*t^2*t^20≤ e by rw [← ü,← ü];exact (w (by omega)).trans u.le)
 · push_cast
   calc _≤ sqrt (D:ℝ)*m*sqrt D:=by gcongr
        _=_:=by rw [mul_right_comm,Real.mul_self_sqrt (by positivity),ê]
lemma c8 {D} (c:Ð D) :
    (∑r∈Ł D,1/sqrt (r:ℝ))≤(2:ℝ)^#(Ò D):=by
 let d (r:ℕ) (b:r∈Ł D):(Ò r)∈(Ò D).powerset:=by
   apply mem_powerset.2
   intro p e
   exact þ.2 ⟨BN e,
     (BK e).trans (bf b),c.ne_zero⟩
 let card:=Ga Ò d (by
   intro r b s l eq
   rw [← Fh (c.squarefree_of_dvd (bf b)),
     ← Fh (c.squarefree_of_dvd (bf l))]
   rw [eq])
 calc _≤∑_r∈Ł D,(1:ℝ):=by
        apply Å
        intro r b
        let p:=eY (bf b) c.ne_zero.bot_lt
        let a:1≤ sqrt (r:ℝ):=Real.one_le_sqrt.2 (by exact_mod_cast p)
        exact (div_le_one (by linarith)).2 a
      _≤_:=by simpa using (show (#(Ł D):ℝ)≤ (Ò D).powerset.card by exact_mod_cast card)
lemma f5 {k:ℕ} (i:Fin k) (v:Ā k) (a m h P t z L y Y:ℕ)
    [Φ m] [Φ P] (tp:2≤ t) (Ŧ:z≤ t) (d:0<h) (ε:h≤ t)
    (zy:z≤ Y/t^8) (yp:Y<P) (ly:L≤ y) (yy:y≤ Y)
    (b:∀j:Fin k,a≡j.1 [MOD v j]) (η:∀j,∀p:ℕ,Ψ p→ p∣v j→ k≤ p) :
    let D:=∏j∈Ź univ i,v j
    ∀[Φ D], (Ã m D)→ Ð D→(∀p∈Ò D,2<p)→
    sqrt (D:ℝ)*m*(t:ℝ)^20≤ Y→ sqrt (D:ℝ)*m*(t:ℝ)^20≤(m*D:ℕ)→
    ‖∑e∈(ŋ (ă z) (Â L y)),Ċ (m*D) ((h:Γ (m*D))*((a:Γ (m*D))-i.1)) (e:Γ (m*D))‖≤
    4*((1+Δ (m*D:ℕ))*4^#(Ò D))*(2:ℝ)^#(Ò D)*
      (1+Δ P)^2*((Y:ℝ)/t):=by
 intro D _ δ ι γ α β
 let J:=z*t^8
 let N:=Y/t^8
 let r:=#(Ò D)
 let K:ℝ:=(1+Δ (m*D:ℕ))*4^r
 let S:ℝ:=2^r
 let C:ℝ:=(Δ (m*D:ℕ)+(Y:ℝ)/(m*D:ℕ))*(4^r*sqrt D*m)
 let tn:(1:ℝ)≤ t:=by exact_mod_cast (by omega:1≤ t)
 let tu:0<t:=by omega
 let w:N≤ Y:=j6 .. 
 let n:(N:ℝ)≤(Y:ℝ)/(t:ℝ)^8:=by
   apply (ÿ (by positivity)).2
   exact_mod_cast j7 Y (t^8)
 let j:(J:ℝ)≤(t:ℝ)^9:=by exact_mod_cast (show J≤ t^9 by dsimp [J];rw [ñ];exact ï _ Ŧ)
 let f:sqrt (D.gcd h:ℕ)≤(t:ℝ):=by
   apply Real.sqrt_le_iff.2
   constructor
   · positivity
   · exact_mod_cast (ó (Nat.gcd_le_right D d) (ó ε (by simpa [ĥ] using î (n:=t) tu (by decide:1≤2))))
 let lg:=m4 (m*D)
 let lp:=m4 P
 let kp:1≤ K:=one_le_mul_of_one_le_of_one_le (by linarith) (DX (by norm_num))
 let ζ:0≤ C:=by dsimp [C];positivity
 let c:C≤ K*((Y:ℝ)/(t:ℝ)^20):=by
   dsimp [C,K]
   rw [Ea (1:ℝ)]
   exact g6 (by exact_mod_cast tu) (by exact_mod_cast Î (a2 m) (a2 D)) (by positivity) lg (by positivity) α β
 let cb (x:ℕ) (p:x≤ Y):(Δ (m*D:ℕ)+(x:ℝ)/(m*D:ℕ))*(4^r*sqrt D*m)≤ C:=by
   dsimp [C]
   gcongr
 let s:=g3 tn kp (DX (a:=(2:ℝ)) (by norm_num) : 1≤ S)
    (Ü Y) (Ü J) (Ü N) ζ (sqrt_nonneg (D.gcd h))
    (by linarith:1≤1+Δ P) j n c f
 let l:=f1 i v a m h J N P z (t^8) y L zy (w.trans_lt yp)
    (ħ tu _) ly ī (j5 yy) b η δ ι γ
 apply (ó l (ó ?_ s))
 rw [Nat.gcd_comm h D]
 apply û
 · rw [j3]
   apply Ê _ (by positivity)
   convert Ï (cb y yy) (sqrt_nonneg (D.gcd h)) using 1
   ring
 · let u:=c8 ι
   let θ:=cb N w
   gcongr
set_option maxHeartbeats 3000000 in
lemma e5 {k n t Q b B z g h:ℕ} (i:Fin k) (v:Ā k) (a:ℕ)
    (δ:2≤ t) (hn:11≤ n) (hk:3≤ k) (kz:k≤ z) (zt:z≤ t) (bt:B≤ t)
    (qt:Q≤ t) (gt:g≤ t) (hh:0<h) (ft:h≤ t) (τ:0<Q) (bp:0<B) (gp:0<g)
    (qg:(Ã Q g)) (ζ:∀p∈Ò g,p<z) :
    let X:=t^(600*n)
    let U:=t^(202*n)
    let L:=t^(303*n)
    let D:=∏j,v j
    let M:=Q*D
    let P:=4*X+1
    let u:=if c:(Ã M g) then (Û c (Ő Q b á v) a).1 else 0
    let s:=(Ä 1 (2*X/D)).filter λ e↦ă z e∧X<B*(D*e)∧8*B≤ e∧U<e∧e≤ L∧Ã M e
    ∀l:Ā k→ Prop,v∈a7 Q b X z k l→ v i=1→ i.1≤ X→
    ‖∑e∈s,a8 (M*g) X i.1 h u e‖ ≤
      (8*((1+Δ ((Q*g)*D:ℕ))*4^#(Ò D))*(2:ℝ)^#(Ò D)*
       (1+Δ P)^2*((X:ℝ)/t)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by
 intro X U L D M P u s l ο vi ix
 let mem:=Θ.1 ο
 let γ:Ð D:=mem.2.1
 let dp:=γ.ne_zero.bot_lt
 let dr:(0:ℝ)<D:=by exact_mod_cast dp
 let xp:0<X:=ħ (by omega) _
 let nn:0≤(8*((1+Δ ((Q*g)*D:ℕ))*4^#(Ò D))*(2:ℝ)^#(Ò D)*
       (1+Δ P)^2*((X:ℝ)/t)*(X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)))/D:=by positivity
 by_cases ξ:(Ű s)
 swap
 · simpa [not_nonempty_iff_eq_empty.1 ξ,sum_empty,norm_zero] using nn
 let ⟨e,α⟩:=ξ
 let ⟨η,_,x,_,ue,el,_⟩:=Θ.1 α
 let υ:=É.1 η
 let Y:=2*X/D
 let E:=min Y L
 let A:=max U (max (8*B-1) (X/(B*D)))
 let m:=Q*g
 let _:Φ g:=⟨gp.ne'⟩
 let _:Φ m:=⟨(Î τ gp).ne'⟩
 let _:Φ (M*g):=⟨(Î (Î τ dp) gp).ne'⟩
 let _:Φ P:=⟨Nat.succ_ne_zero _⟩
 let r:=f3 B D M g X z U L bp dp ζ
 change s=(ŋ _ (Â A E)) at r
 let σ:=α
 rw [r] at σ
 let w:=à.1 (Θ.1 σ).1
 let κ:B*D≤ B*(M*g):=ï _ (ó (Gh D τ) (j9 M gp))
 let dl:X/(B*D)≤ A:=(ó (Dp ..) (Dp ..))
 let μ:X≤ B*((M*g)*(A+1)):=by
   rw [← l6]
   exact (Ge (Î bp dp)).1 (ES dl) |>.le.trans
     (by simpa [ñ (A+1)] using ġ (A+1) κ)
 let ⟨y,ay,ye,d⟩:=c2 (M*g) X B i.1 h u z A E xp ix (w.1.trans_le w.2) μ
 rw [← r] at d
 let β (j:Fin k) (p:ℕ) (pp:(Ψ p)) (χ:p∣v j):k≤ p:=by
   apply kz.trans
   exact DS λ h↦(ę.1 (Ĳ.1 mem.1 j)).2.2 p pp h χ
 have prD p (hp:p∈Ò D):2<p:=by
   let ⟨j,_,χ⟩:=((BN hp).prime.dvd_finsetProd_iff v).1 (BK hp)
   have := β j p (BN hp) χ
   omega
 let ω:(∏j∈Ź univ i,v j)=D:=by simpa [vi,Ĩ] using AI Ų v (ë i)
 let ⟨cg,θ⟩:=e7 ο qg ζ a
 let ψ:(Ã m D):=mem.2.2.1.mul_left (cg.symm.coprime_dvd_right (Ň D Q))
 let mt:m≤ t^2:=by simpa [Eh] using ö qt gt
 let ρ:=g0 δ hn bt mt ue el x ((Ĭ dp).1 υ.2)
 let zy:z≤ Y/t^8:=by
   apply (Ĭ (ħ (by omega) _)).2
   calc z*t^8≤ t*t^8:=ġ _ zt
        _=t^9:=by rw [ñ];rfl
        _≤ U:=î (by omega) (by omega)
        _≤ Y:=ue.le.trans υ.2
 let yp:Y<P:=by have :=j6 (2*X) D;omega
 let _:Φ D:=⟨dp.ne'⟩
 let ν:=λ [nz:Φ (∏j∈Ź univ i,v j)]↦@f5 k i v u m h P t z A y Y _ _ δ zt hh ft zy yp ay (ó ye (nk ..)) θ β nz
 rw [ω] at ν
 specialize ν ψ γ prD
 let φ:=ν (ρ.1.trans (by exact_mod_cast υ.2)) ρ.2
 let ι:M*g=m*D:=d0 Q D g
 let ε (j l:ℕ) [Φ j] [Φ l] (eq:j=l):
     (∑e∈(ŋ (ă z) (Â A y)),Ċ j ((h:Γ j)*((u:Γ j)-i.1)) (e:Γ j)) =
     ∑e∈(ŋ (ă z) (Â A y)),Ċ l ((h:Γ l)*((u:Γ l)-i.1)) (e:Γ l):=by subst l;rfl
 rw [ε _ _ ι] at d
 let yd:(Y:ℝ)*D≤2*X:=by exact_mod_cast j7 (2*X) D
 apply (ÿ dr).2
 apply (Ï (ó d (Ï φ (by positivity))) dr.le).trans
 let K:ℝ:=(1+Δ (m*D:ℕ))*4^#(Ò D)*(2:ℝ)^#(Ò D)*(1+Δ P)^2
 let F:ℝ:=X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)
 calc _=(4*K/t*F)*((Y:ℝ)*D):=by ring
      _≤(4*K/t*F)*(2*X):=by gcongr
      _=_:=by ring
lemma e4 {Q b X z k A} {l:Ā k→ Prop}
    (c:Ā k→ À ℕ) (f:(Ā k)→ℕ→ℂ)
    (ι:1<z) (s:2*X≤ z^A) (K) (nn:0≤ K)
    (x:∀v∈a7 Q b X z k l, c v⊆Ä 1 (2*X/(∏j,v j)))
    (r:∀v∈a7 Q b X z k l, (Ű (c v))→
       (∏j,v j)≤2*X→(Ò (∏j,v j)).card≤ A→
       ‖∑e∈c v,f v e‖≤ K/(∏j,v j:ℕ)) :
    ‖∑v∈a7 Q b X z k l,∑e∈c v,f v e‖≤
      (K*((2^A)^k:ℕ))*(1+Δ (2*X:ℕ)):=by
 let R:=a7 Q b X z k l
 let S:=R.filter λ v↦(Ű (c v))
 let eq:(∑v∈R,∑e∈c v,f v e)=∑v∈S,∑e∈c v,f v e:=by
   symm
   apply sum_subset (ĭ ..)
   intro v n m
   rw [not_nonempty_iff_eq_empty.1 (λ h↦m (Θ.2 ⟨n,h⟩)),sum_empty]
 let d (v:Ā k) (n:v∈S):Ð (∏j,v j)∧(∏j,v j)≤2*X∧(Ò (∏j,v j)).card≤ A:=by
   let ⟨mem,e,κ⟩:=Θ.1 n
   let h:=Θ.1 mem
   let D:=∏j,v j
   let ε:=h.2.1
   let ⟨y,w⟩:=É.1 (x v mem κ)
   let u:=(ó (Gh D y) ((Ĭ ε.ne_zero.bot_lt).1 w))
   refine ⟨ε,u,?_⟩
   let ζ:z^#(Ò D)≤ D:=calc
     _=∏_p∈Ò D,z:=by simp
     _≤∏p∈Ò D,p:=by
       apply prod_le_prod'
       intro p θ
       let η:=BN θ
       let ⟨j,_,μ⟩:=(η.prime.dvd_finsetProd_iff v).1 (BK θ)
       exact DS λ lt↦(ę.1 (Ĳ.1 h.1 j)).2.2 p η lt μ
     _=D:=Fh ε
   exact (jo ι).1 (ó ζ (ó u s))
 change ‖∑v∈R,_‖≤_
 rw [eq]
 apply (å ..).trans
 apply e8 S (2*X) A K nn _ d
 grind
def b5 (B A:ℕ):ℝ:=10000*(4:ℝ)^A*2^A*(2*B+12*π*(B:ℝ)^2)
def b4 (B A X H:ℕ) (δ:ℝ):ℝ:=
  b5 B A*(Δ X)^3*(X:ℝ)^2*(H*δ)
lemma h8 {t k:ℕ} (l:2≤ t) (e:3≤ k) :
    let X:=t^(600*k^100)
    let δ:=(X:ℝ)^(-(1/((k:ℝ)^110*2^k)))
    1/(t:ℝ)≤ δ ∧ (t:ℝ)^(-(1/(2*(2:ℝ)^k)))≤ δ:=by
 intro X δ
 let c:(1:ℝ)≤ t:=by simp_all;omega
 let d:(3:ℝ)≤ k:=by exact_mod_cast e
 let kp:(0:ℝ)<k:=by linarith
 let p:=(ó (by norm_num : (1200:ℝ)≤3^10) (Ħ (by norm_num) d _))
 let q:0<(2:ℝ)^k:=by positivity
 let b:δ=(t:ℝ)^(-(600/((k:ℝ)^10*2^k))):=by
   dsimp [X,δ]
   rw [j3,← eF (by positivity)]
   congr 1
   push_cast
   rw [show (k:ℝ)^110=(k:ℝ)^100*(k:ℝ)^10 from ü (k:ℝ) 100 10]
   field_simp
 rw [b]
 let m:600/((k:ℝ)^10*2^k)≤1/(2*2^k):=by
   apply (DU (by positivity) (by positivity)).2
   linarith only [Ï p q.le]
 let u:1/(2*(2:ℝ)^k)≤1:=by
   apply (div_le_one (by positivity)).2
   linarith [DX (by norm_num:1≤(2:ℝ)) (n:=k)]
 constructor
 · rw [DZ,← Real.rpow_neg_one]
   exact zU c (neg_le_neg (ó m u))
 · gcongr
lemma h7 {t X m D:ℕ} (p:8≤ X) (tx:t≤ X)
    (md:m*D≤(4*X+1)^3) (ts:t^600*t≤ X) (mp:0 < m*D) (tp:0<t) :
    let P:=4*X+1
    1≤ Δ (X:ℝ)∧1+Δ (P:ℝ)≤3*Δ X ∧1+Δ (m*D:ℕ)≤7*Δ X∧
    1+Δ (t:ℝ)≤2*Δ X∧(zt 2 (t^600*t)+1:ℕ)≤3*Δ (X:ℝ)∧
    1+Δ (2*X:ℕ)≤3*Δ (X:ℝ):=by
 intro P
 let xp:(0:ℝ)<X:=by positivity
 let l:=Ú (by norm_num:0<(2:ℝ)^3) (by exact_mod_cast p : (2:ℝ)^3≤ X)
 rw [zT] at l
 norm_num only [cE] at l
 let c:1≤ Δ (X:ℝ):=by linarith [cZ]
 let s:0<P:=Nat.succ_pos _
 let e:P≤ X^2:=by dsimp [P];linarith only [p,ġ X p]
 let lg:=Ú (by exact_mod_cast s:0<(P:ℝ)) (by exact_mod_cast e:(P:ℝ)≤(X:ℝ)^2)
 rw [zT] at lg
 norm_num only [cE] at lg
 let b:=Ú (by exact_mod_cast mp:0<((m*D:ℕ):ℝ)) (by exact_mod_cast md:((m*D:ℕ):ℝ)≤(P:ℝ)^3)
 rw [zT] at b
 norm_num only [cE] at b
 let n:=zt 2 (t^600*t)
 let r:0<t^600*t:=Î (ħ tp _) tp
 let d:(2:ℝ)^n≤ X:=by exact_mod_cast (ó (l9 2 r.ne') ts)
 let nl:=Ú (by positivity) d
 rw [zT] at nl
 refine ⟨c,by linarith,by linarith,?_,?_,?_⟩
 · linarith [Ú (by exact_mod_cast tp:0<(t:ℝ)) (by exact_mod_cast tx:(t:ℝ)≤ X)]
 · change ((n+1:ℕ):ℝ)≤_
   push_cast
   linarith only [c,nl,í (Ü n:0≤(n:ℝ)) (show 0≤ Δ 2-1/2 by linarith [cZ])]
 · let tw:2*X≤ P:=by omega
   let u:=Ú (by positivity:0<((2*X:ℕ):ℝ)) (by exact_mod_cast tw:((2*X:ℕ):ℝ)≤ P)
   linarith
lemma h9 {X t m D B h H A k:ℕ} (w:2≤ t) (z:3≤ k)
    (v:X=t^(600*k^100)) (y:8≤ X) (mt:m≤ t^2) (mp:0 < m*D) (dx:D≤2*X)
    (card:#(Ò D)≤ A) (η:h≤ H) (θ:1≤ H) :
    let P:=4*X+1
    let F:ℝ:=X*(2*(B:ℝ)+12*π*h*(B:ℝ)^2)
    let δ:=(X:ℝ)^(-(1/((k:ℝ)^110*2^k)))
    8*((1+Δ (m*D:ℕ))*4^#(Ò D))*(2:ℝ)^#(Ò D)*
       (1+Δ P)^2*((X:ℝ)/t)*F≤ b4 B A X H δ ∧
    (24*(1+Δ t)+5*(zt 2 (t^600*t)+1:ℕ)*(1+Δ P)^2)*
       (t:ℝ)^(-(1/(2*(2:ℝ)^k)))*(4*X)*F≤ b4 B A X H δ:=by
 intro P F δ
 have e {j:ℕ} (b:j≤600*k^100):t^j≤ X:=v ▸ î (by omega) b
 let τ:1≤ k^100:=l1 _ _ (by omega)
 let ξ:2≤ k^100:=by have :=î (n:=k) (by omega) (by decide:1≤100);simpa [ĥ] using (show 2≤ k^100 by simp [ĥ] at *;omega)
 let tx:t≤ X:=by simpa [ĥ] using e (j:=1) (by omega)
 let ts:t^600*t≤ X:=by rw [← ğ];apply e;omega
 let md:m*D≤ P^3:=by
   let l:t≤ P:=(ó tx (by dsimp[P];omega))
   let d:D≤ P:=(ó dx (by dsimp[P];omega))
   exact ö (ó mt (As l 2)) d
 let ⟨xl,σ,ml,tl,dl,_⟩:=h7 y tx md ts mp (by omega)
 let c:=h8 w z
 rw [← v] at c
 let b:ℝ:=2*B+12*π*(B:ℝ)^2
 let s:=Δ (X:ℝ)
 let ν:0≤ s:=xl.trans' (by norm_num: (0:ℝ)≤1)
 let bn:0≤ b:=by dsimp [b];positivity
 let φ:0≤ F:=by dsimp [F];positivity
 let ζ:F≤ X*(b*H):=by
   dsimp [F,b]
   apply Ê _ (by positivity)
   let ι:(h:ℝ)≤ H:=by exact_mod_cast η
   let u:(1:ℝ)≤ H:=by exact_mod_cast θ
   calc _≤(2*(B:ℝ))*H+12*π*H*(B:ℝ)^2:=û (le_mul_of_one_le_right (by positivity) u) (by gcongr)
        _=_:=by ring
 let υ:0≤ δ:=bH (by positivity) _
 let r:(4:ℝ)^#(Ò D)≤4^A:=DJ (by norm_num) card
 let p:(2:ℝ)^#(Ò D)≤2^A:=DJ (by norm_num) card
 let ρ:=m4 P
 let μ:=m4 t
 let κ:=m4 (m*D)
 let x:s≤ s^3:=by simpa [ĥ] using DJ xl (by decide:1≤3)
 let ε:0≤ s^3:=by positivity
 let K1:1≤(4:ℝ)^A*2^A:=one_le_mul_of_one_le_of_one_le (DX (by norm_num)) (DX (by norm_num))
 constructor
 · rw [div_eq_mul_one_div (X:ℝ)]
   calc _≤8*((7*s)*4^A)*(2:ℝ)^A*(3*s)^2*(X*δ)*(X*(b*H)):=by gcongr;exact c.1
        _≤ b4 B A X H δ:=by
          dsimp [b4,b5,b,s]
          apply le_of_sub_nonneg
          ring_nf
          positivity
 · let sum:(24*(1+Δ t)+5*(zt 2 (t^600*t)+1:ℕ)*(1+Δ P)^2:ℝ)≤183*s^3:=by
     calc _≤24*(2*s)+5*(3*s)*(3*s)^2:=by gcongr
          _≤_:=by linarith only [x]
   calc _≤183*s^3*δ*(4*X)*(X*(b*H)):=by gcongr;exact c.2
        _≤(183*s^3*δ*(4*X)*(X*(b*H)))*(4^A*2^A):=le_mul_of_one_le_right (by positivity) K1
        _≤ b4 B A X H δ:=by
          dsimp [b4,b5,b,s]
          apply le_of_sub_nonneg
          ring_nf
          positivity
def c3 (b:Bool) {k:ℕ} (i:Fin k) (v:Ā k):Prop:=
  if b then True else v i=1
def d7 (b:Bool) {k:ℕ} (i:Fin k) (t:ℕ) (v:Ā k) (e:ℕ):Prop:=
  if b then ă (t^600) e∧a6 (t^600) (t^(300*k^99)) (t^(600*k^96)) i v e else True
def h0 (b:Bool) (t k:ℕ):ℕ:=if b then t^(300*k^99) else t^(202*k^100)
def h6 (b:Bool) (t k:ℕ):ℕ:=if b then t^(202*k^100) else t^(303*k^100)
noncomputable def e1 (d:Bool) {k:ℕ} (i:Fin k) (t Q b B X z:ℕ):=
  (Ŷ Q b B X z (h0 d t k) (h6 d t k) á).filter
     λ c↦c3 d i c.1∧d7 d i t c.1 c.2
set_option maxHeartbeats 1200000 in
lemma g9 :
    ∀ᶠ k:ℕ in bg,∀ (Q b B:ℕ) (lam:ℝ),0<Q→0<B→0<lam→∀ᶠ t:ℕ in bg,
    let X:=t^(600*k^100)
    let Z:=⌈(X:ℝ)^((3:ℝ)^k)⁻¹⌉₊
    let G:=Z^(400*k^2+2)
    let H:=G^4
    ∀ (d:ć) (v S:ℝ),k≤ Z→1<Z→2*X≤ Z^(3^k+1)→
    (∀p∈d,Ψ p∧p<Z∧Ã Q p)→ d.Pairwise (·>·)→
    lam/(Δ X)^k≤ v→((X:ℝ)/Q)*(v/8)<S→∀ β:Bool,
    64*(∑i:Fin k, ŭ (e1 β i t Q b B X Z)
      (λ c↦(Q*∏j,c.1 j)*c.2) (ŝ Q b i.1 á) k X H G d)<X*S:=by
 filter_upwards [e9 1 110 4 2 (by norm_num) (by norm_num),iH,
   ĝ 12] with k ε ζ hk
 intro Q b B lam qp bp lp
 let A:=3^k+1
 let C:=3*b5 B A*((2^A)^k:ℕ)
 let θ:0<C:=by dsimp [C,b5];positivity
 let x:Tendsto (λ t:ℕ↦t^(600*k^100)) bg bg:=nj (by positivity)
 filter_upwards [x.eventually (ε Q C lam qp θ lp),ζ,ĝ 8,
   ĝ Q,ĝ B,ĝ (2^k),
   x.eventually_ge_atTop k,x.eventually_ge_atTop 8] with t y z t8 σ bt kt kx ρ
 intro X Z G H d v S kz zp size α γ ο sample β
 let _:Φ Q:=⟨qp.ne'⟩
 let D:=λ u:Ā k↦∏j,u j
 let M:=λ u↦Q*D u
 let η:=λ (u:Ā k) (g a:ℕ)↦if c:(Ã (M u) g) then (Û c (Ő Q b á u) a).1 else 0
 let s:=λ (i:Fin k) (u:Ā k)↦(Ä 1 (2*X/D u)).filter λ e↦
   ă Z e∧X<B*(D u*e)∧8*B≤ e∧h0 β t k < e∧e ≤ h6 β t k∧
     (Ã (M u) e)∧d7 β i t u e
 let F:=λ (i:Fin k) (h g a:ℕ)↦∑u∈a7 Q b X Z k (c3 β i),
   ∑e∈s i u,a8 (M u*g) X i.1 h (η u g a) e
 have eq i:ŭ (e1 β i t Q b B X Z) (λ c↦(Q*∏j,c.1 j)*c.2)
     (ŝ Q b i.1 á) k X H G d =
     ∑h∈Ä 1 H,‖∑g∈Đ true (400*(k:ℝ)^2) G d,(en true (400*(k:ℝ)^2) G d g:ℂ)*
       ∑a∈đ 1 0 k g,F i h g a‖:=d6 _ _ _ _ _ _ _ _ _ _ i _ _ d α
 simp_rw [eq]
 apply y d v S F (λ p h↦(α p h).1) γ ο sample
 intro i h hh g μ a _
 let δ:=(X:ℝ)^(-(1/((k:ℝ)^110*2^k)))
 let K:=b4 B A X H δ
 let K0:0≤ K:=by dsimp [K,b4,b5,δ];positivity
 let r:H≤ t:=z
 let ι:0<Z:=by omega
 let Gp:0<G:=ħ ι _
 let hp:1≤ H:=l1 _ _ Gp
 let ψ:Z≤ G:=by simpa only [ĥ] using î (n:=Z) ι (by omega:1≤400*k^2+2)
 let gh:G≤ H:=by simpa only [ĥ] using î (n:=G) Gp (by decide:1≤4)
 let gs:=ť true (400*(k:ℝ)^2) G d (λ p τ↦(α p τ).1) g μ
 let gb:=jQ true (400*(k:ℝ)^2) G d (by positivity) (λ p τ↦(α p τ).1) γ (by exact_mod_cast Gp) (by simp) g μ
 let gt:g≤ t:=(ó (show g≤ G by exact_mod_cast gb.2) (ó gh r))
 let υ:(Ã Q g):=by
   apply a3
   intro p φ pq pg
   exact (φ.coprime_iff_not_dvd.1 (α p (gs.2 p (þ.2 ⟨φ,pg,gs.1.ne'⟩))).2.2.symm) pq
 have sm p (μ:p∈Ò g):p<Z:=(α p (gs.2 p μ)).2.1
 let κ:=É.1 hh
 let zt:=(ó ψ (ó gh r))
 let tn:11≤ k^100:=by let n:=î (n:=k) (by omega) (by decide:1≤100);simp only [ĥ] at n;omega
 let R:=e4 (l:=c3 β i) (Q:=Q) (b:=b) (X:=X) (s i)
    (λ u e↦a8 (M u*g) X i.1 h (η u g a) e) zp size K K0
    (λ _ _↦ĭ ..) (by
     intro u ν _ dx card
     let dp:0<D u:=(Θ.1 ν).2.1.ne_zero.bot_lt
     let c:=h9 (k:=k) (m:=Q*g) (B:=B) (h:=h) (by omega:2≤ t) (by omega) (rfl:X=t^(600*k^100)) ρ
       (by simpa only [Eh] using ö σ gt) (Î (Î qp gs.1) dp) dx card κ.2 hp
     cases β with
     | false =>
       let ω:c3 false i u:=(Θ.1 ν).2.2.2.2
       let w:=e5 i u a (by omega:2≤ t) tn (by omega) kz zt bt σ gt κ.1 (κ.2.trans r)
          qp bp gs.1 υ sm (c3 false i) ν ω (i.isLt.le.trans kx)
       apply ó _ (Ek c.1 (Ü _))
       simpa only [s,h0,h6,d7,Bool.false_eq_true,if_false,and_true] using w
     | true =>
       let zT:Z≤ t^600:=(ó zt (by simpa only [ĥ] using î (n:=t) (by omega) (by decide:1≤600)))
       let w:=c7 (U:=t^(202*k^100)) i u a ν (by omega) (by omega) kt σ gt κ.1
          (κ.2.trans r) qp bp gs.1 (ħ (by omega) _) (i.isLt.le.trans kx) zT υ sm
       apply ó _ (Ek c.2 (Ü _))
       simpa only [s,h0,h6,d7,if_true] using w)
 let χ:1+Δ (2*X:ℕ)≤3*Δ (X:ℝ):=by
   let ξ:2*X≤ X^2:=by rw [Eh];exact ġ X (by omega)
   let b:=Ú (by positivity:0<((2*X:ℕ):ℝ)) (by exact_mod_cast ξ:((2*X:ℕ):ℝ)≤(X:ℝ)^2)
   rw [Real.log_pow] at b
   norm_num only [cE] at b
   let l:=Ú (by norm_num:0<(2:ℝ)^3) (by exact_mod_cast ρ:(2:ℝ)^3≤ X)
   rw [Real.log_pow] at l
   norm_num only [cE] at l
   linarith [cZ]
 apply R.trans
 calc _≤(K*((2^A)^k:ℕ))*(3*Δ X):=by gcongr
      _=_:=by dsimp [C,K,b4,δ];ring
end Ď
open Ď ą Ĉ Filter Real Finset in
set_option maxHeartbeats 1400000 in
theorem OMA.solution : OMA.R_Erdos387_erdos_387_R1.H2:=by
 apply e6
 intro B bp
 filter_upwards [g9,iH,hL 1 1 1 (by norm_num) (by norm_num),ĝ 12] with k ν ι χ hk
 intro γ Q w b ο kw lw qc δ g _ pg α
 let lp:0<Ī k:=i3 _
 let β:=c9 k Q b B w ο (by omega) hk kw lw (Ī k) lp
 let sep:=c1 k Q b B w ο (by omega) hk kw lw (Ī k) lp
 let tN:Tendsto (λ N:ℕ↦2^N) bg bg:=GE (by decide)
 apply tN.eventually (p:=λ t:ℕ↦let X:=t^(600*k^100);let P:=(ŋ Ψ (Ø (w+1) ⌈(X:ℝ)^((3:ℝ)^k)⁻¹⌉₊));b0 B k t g ((io X Q b k (P.sort (·≥·))).filter λ n↦Ð (ź n k)))
 let xp:Tendsto (λ t:ℕ↦t^(600*k^100)) bg bg:=nj (by positivity)
 let zr:=((Gd (by positivity:0<((3:ℝ)^k)⁻¹)).comp EG).comp xp
 filter_upwards [ν Q b B _ ο (by omega) lp,ι,xp.eventually χ,xp.eventually β,
   xp.eventually sep,xp.eventually δ,zr.eventually_gt_atTop (w:ℝ),xp.eventually_ge_atTop k,
   eventually_ge_atTop (8*B+2)] with t φ ι ρ ξ η ε wz kx tb
 intro X P
 let z:=(X:ℝ)^((3:ℝ)^k)⁻¹
 let Z:=⌈z⌉₊
 let d:=P.sort (·≥·)
 let S:=(io X Q b k d).filter λ n↦Ð (ź n k)
 let G:=Z^(400*k^2+2)
 let H:=G^4
 let U:=t^(202*k^100)
 let W:=t^(300*k^99)
 let V:=t^(600*k^96)
 let T:=t^600
 have mem p:p∈d↔p∈P:=Fv _
 have pr p (ω:p∈d):(Ψ p)∧w<p∧(p:ℝ)<z∧Ã Q p:=by
   let ⟨σ,ψ⟩:=Θ.1 ((mem p).1 ω)
   let ⟨l,u⟩:=Aw.1 σ
   exact ⟨ψ,l,Ţ.1 u,qc p ψ l⟩
 let nd:=P.sort_nodup (·≥·)
 let eq:ā k d=∏p∈P,(1-(k:ℝ)/p):=by rw[dM _ _ nd];congr 1;ext p;exact Ba.trans (mem p)
 let ζ:=ε.2
 change Ī k/(Δ X)^k≤∏p∈P,(1-(k:ℝ)/p)∧_ at ζ
 rw [← eq] at ζ
 let τ:S⊆Â X (2*X):=by intro n κ;exact(Θ.1 (Θ.1 (Θ.1 κ).1).1).1
 have rough n (κ:n∈S):∀p∈d,¬n%p<k:=(Θ.1 (Θ.1 κ).1).2
 have spec n (κ:n∈S):k≤ n∧n≡b [MOD Q]∧Ð (ź n k)∧ă Z (ź n k)∧∀j:Fin k,g j∣n-j:=by
   let c:=Θ.1 (ε.1 κ)
   let m:=kx.trans_lt (à.1 c.1).1
   exact ⟨m.le,(Θ.1 (Θ.1 (Θ.1 κ).1).1).2,(Θ.1 κ).2,
     λ p ψ v dv↦(Ţ.1 v).not_ge (c.2.2 p ψ dv),(α n m c.2.1).1⟩
 let υ:(w:ℝ)<z:=wz
 let wzN:w<Z:=by exact_mod_cast υ.trans_le (Ŏ z)
 let zp:1<Z:=by omega
 have avoid p (ψ:(Ψ p)) (up:Z≤ p):(Ã Q p):=qc p ψ (wzN.trans_le up)
 let sz:2*X≤ Z^(3^k+1):=by
   let pos:0<(X:ℝ):=by exact_mod_cast (ħ (by omega:0<t) (600*k^100))
   let c:=Ħ (bH pos.le _) (Ŏ z) (3^k)
   let e:z^(3^k:ℕ)=(X:ℝ):=by rw[← Ay,← Am pos.le];simp
   rw [e] at c
   rw [ğ,ñ 2 X]
   exact ö (by exact_mod_cast c) (by omega)
 let v:2*H*B≤ X:=by
   calc _=H*(2*B):=by ring
        _≤ t*t:=ö ι (by omega)
        _=t^2:=(Eh _).symm
        _≤_:=î (by omega) (by have :=l1 100 k (by omega);omega)
 have pw {n:ℕ} (np:1≤ n):t≤ t^n:=by simpa only [ĥ] using î (n:=t) (by omega) np
 let wu:t≤ W:=pw (by have :=l1 99 k (by omega);omega)
 let uu:t≤ U:=pw (by have :=l1 100 k (by omega);omega)
 let θ:=kd (pairwise_sort P (·≥·)) nd
 let y:=φ d (ā k d) #S (by omega:k≤ Z) zp sz
   (λ p ω↦⟨(pr p ω).1,Ţ.2 (pr p ω).2.2.1,(pr p ω).2.2.2⟩) θ ζ.1 ζ.2
 let gp:0<G:=ħ (by omega:0<Z) _
 constructor
 · apply ξ U (t^(303*k^100)) G d S g gp υ ρ.1 ρ.2.1 v (by omega) θ pr avoid ζ.1 ζ.2 pg τ rough spec
   simpa only [e1,h0,h6,c3,d7,Bool.false_eq_true,if_false,and_true] using (y false).le
 · let q:=η T U W V G d S g gp υ ρ.1 ρ.2.1 v (by omega) (by omega) θ pr avoid ζ.1 ζ.2 pg τ rough spec
   let h:=y true
   simp only [e1,h0,h6,c3,d7,if_true,Eg] at h
   let μ (x s:ℝ) (p:0≤ x) (b:64*x<s):16*x ≤ s:=by linarith
   apply DW _ (q (μ _ _ (by unfold ą.ċ.ŭ;positivity) (by simpa only [b7,T,U,W,V] using h)))
   apply ï
   apply Þ
   intro n κ
   let ⟨ns,u,a,l,f,r,dec,i,j,hit⟩:=Θ.1 κ
   exact Θ.2 ⟨ns,i,u,a,l,f,r,dec,j,hit⟩
