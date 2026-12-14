import OMAStatements.S_oeis_a363059

/-!
OEIS A363059. Unconditional proof. Extend the divided Maynard sieve
from my A282231 and A358209 with an extra coordinate and an estimate
for the mass lost to small primes, following the strategy of Maynard,
Dense clusters of primes in subsets (Prop. 6.1). Two primes share a
multiplier with bounded total number of prime factors. Auxiliary primes
balance the odd divisor count for its square. The common multiplier idea
is inspired by Amroune, Bellaouar and Boudaoud (2023), whose result
assumes Dickson's conjecture. The factorial estimate is from my A389148.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/390edd58e8a2dfcb9207c7be6c728064eb4f7223/proofs/Erdos6.erdos_6.variants.increasing.lean (via LTS Wiki)
Original analytic attributions follow.
-/
-- Problem: Erdos6.erdos_6.variants.increasing (known)
-- Proves that for every m,there are infinitely many n with strictly increasing
-- consecutive prime gaps d_n < d_{n+1} < ... < d_{n+m},following
-- Banks,Freiberg,and Turnage-Butterbaugh,Consecutive primes in tuples,
-- Acta Arith. 167 (2015),261-266,and Maynard,Small gaps between primes,
-- Ann. of Math. (2) 181 (2015),383-413 / Compos. Math. 152 (2016),Theorem 3.1.
--
-- Attribution:
-- * Bombieri-Vinogradov and Maynard-Tao affine cluster sieve adapted from merged
--   proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean (shortened from
--   Kay0k1),using merged proofs/Erdos5.erdos_5.variants.hildebrand_maier.R2.H1.lean
--   (adapted from OpenAI OAI.NumberTheory.PrimeGaps,commit
--   3344da59991ed94f9ba711217b29c1d760badfa6,Apache 2.0),merged
--   proofs/Erdos6.erdos_6.variants.decreasing.R1.H2.lean (by mucoucah),and merged
--   reductions/Erdos427.erdos_427.variants.shiu.R2.H1.R1.lean.
-- * Exponentially spaced k! * 2^i offsets and CRT covering deduction adapted from
--   merged reductions/Erdos6.erdos_6.variants.increasing.R1.lean (by Need17Bread).
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF,mem_range → mem_rangeF,mem_erase → mem_eraseF,mem_image → mem_imageF,card_le_card → card_le_cardF,mem_Ico → mem_IcoF,mem_insert → mem_insertF,disjoint_left → disjoint_leftF,Ico → IcoF,mem_union → mem_unionF,mem_insert_self → mem_insert_selfF,nonempty_iff_ne_empty → nonempty_iff_ne_emptyF,mem_product → mem_productF,mem_insert_of_mem → mem_insert_of_memF,mem_singleton → mem_singletonF,Icc → IccF,Ioc → IocF,range → rangeF,univ → univF,mem_Icc → memIccF,mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR,log_nonneg → log_nonnegR,log_pos → log_posR,log_pow → log_powR,log → lnR,sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt,zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN,pos_of_ne_zero → pos_of_ne_zeroN,zero_le → zero_leN,le_of_dvd → le_of_dvdN,add_le_add_right → add_le_add_rightN,div_le_self → div_le_selfN,le_succ → le_succN,mul_pos → mul_posN,cast_sub → cast_subN,mod_lt → mod_ltN,div_mul_cancel → div_mul_cancelN,one_le_iff_ne_zero → one_le_iff_ne_zeroN,sub_le → sub_leN,le_div_iff_mul_le → le_div_iff_mul_leN,add_sub_cancel → add_sub_cancelN,div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT,sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
abbrev zDC (q:ℕ):=DirichletCharacter ℂ q
variable {ι:Type*}
variable {E:Type*}
variable {β:Type*}
variable {α:Type*}
variable {Q X q n N L k r p W d ν:ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l:ℝ}
variable {T:Finset ℕ}
variable {s:ℂ}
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
def zDM (k n:ℕ):ℕ:= (arithZeta^k) n
lemma zDM1 (k n:ℕ):
   zDM (k+1) n=∑ d∈ n.divisors,zDM k d:=by
 simp only [zDM,pow_succ,ArithmeticFunction.mul_zeta_apply]
-- Both divisor estimates use the same injection (q,d) ↦ (d,q/d).
lemma zDP (Q:ℕ):
    let s:= (IccF 1 Q).sigma fun q => q.divisors
    let e:=fun x:(a:ℕ) × ℕ => (x.2,x.1/x.2)
    (∀ x∈ s,e x∈(IccF 1 Q) ×ˢ (IccF 1 Q))∧Set.InjOn e s:=by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 constructor
 ·
    rintro ⟨q,d⟩ hx
    obtain ⟨hq,hd⟩:=mem_sigma.mp hx
    obtain ⟨hq1,hqQ⟩:=memIccF.mp hq
    obtain ⟨hdq,hq0⟩:=mem_divisors.mp hd
    have hd0:0 < d:=pos_of_dvd_of_pos hdq hq1
    have hdle:d≤ q:=le_of_dvdN hq1 hdq
    have hdivpos:0 < q/d:=Nat.div_pos hdle hd0
    exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
      memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 ·
    rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
    obtain ⟨hq,hd⟩:=mem_sigma.mp hx
    obtain ⟨hq',hd'⟩:=mem_sigma.mp hy
    have hed:d=d':=congrArg Prod.fst he
    have heq:q/d=q'/d':=congrArg Prod.snd he
    have hdq:d∣ q:= (mem_divisors.mp hd).1
    have hdq':d'∣ q':= (mem_divisors.mp hd').1
    have hqq:q=q':=by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
    subst d'
    subst q'
    rfl
lemma zRD (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈ IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):=by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 obtain ⟨he_mem,he_inj⟩:=zDP Q
 have hsum:(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q:ℝ)) =
     ∑ x∈ s,f (e x).1/(e x).1/(e x).2:=by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div,← cast_mul,Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _=∑ x∈ s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):=by rw [sum_image he_inj]
   _≤∑ x∈ t,f x.1/(x.1:ℝ)/(x.2:ℝ):=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=_:=by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [sum_comm]
lemma zSD (k Q:ℕ):
   (∑ q∈ IccF 1 Q,(zDM k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:=by
 induction k with
 | zero =>
   by_cases hQ:Q=0
   · subst Q; simp
   · have hQ1:=one_le_iff_ne_zeroN.mpr hQ
     simp [zDM,ArithmeticFunction.one_apply,ite_div,hQ1]
 | succ k ih =>
   have h:=zRD (fun n => (zDM k n:ℝ))
     (fun n => cast_nonneg _) Q
   simp [zDM1] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulR_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg fun _ _ => inv_nonneg.mpr (cast_nonneg _))
def zRS (f:ℕ → ℝ) (L U q c:ℕ):ℝ:=
 ∑ n∈(IocF L U).filter (fun n => n % q=c),f n
def zRP (f:ℕ → ℝ) (Y q c:ℕ):ℝ:=
 zRS f 0 Y q c
def zEE (x:ℝ) (q:ℕ):NNReal:=
 (rangeF q).sup fun c => if Nat.Coprime c q then
   NNReal.mk (|zRP mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma zEC (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:Nat.Coprime c q):
   |zRP mangoldt X q c-(X:ℝ)/q.totient| ≤
     (zEE X q:ℝ):=by
 have h:=Finset.le_sup (f:=fun c => if Nat.Coprime c q then
   NNReal.mk (|zRP mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:=NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop,NNReal.coe_mk,floor_natCast,zEE] using hr
def zBV:Prop:=
 ∀ A:ℝ,0 < A → ∃ b:ℝ,0 < b ∧ ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x →
     (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-b)⌋₊,
       (zEE x q:ℝ))≤ M*x*(lnR x)^(-A)
lemma zHL (hQX:Q≤ X) (hL:1≤ lnR (X:ℝ)):
   (harmonic Q:ℝ)≤2*lnR (X:ℝ):=by
 have hmono:(harmonic Q:ℝ)≤(harmonic X:ℝ):=by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:=harmonic_le_one_add_log X
 linarith
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def zPC (x:ℝ) {q:ℕ} (χ:zDC q):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
def zPC1 (x:ℝ) {q:ℕ} (χ:zDC q):ℂ:=
 zPC x χ-if χ=1 then (x:ℂ) else 0
lemma zCP (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q):
   ∑ χ:zDC q,χ (c:ZMod q)⁻¹*zPC x χ=
     (q.totient:ℂ)*(zRP mangoldt ⌊x⌋₊ q c:ℂ):=by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q)↔ n%q=c:=by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold zPC
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp [zRP,zRS,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma zCE (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q):
   ∑ χ:zDC q,χ (c:ZMod q)⁻¹*zPC1 x χ=
     (q.totient:ℂ)*((zRP mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):=by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:=by
   obtain ⟨u,hu⟩:=hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:=by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [zPC1,mul_sub,sum_sub_distrib]
 rw [zCP x hq hc hcop]
 simp [Finset.sum_ite_eq',MulChar.one_apply huinv]
 push_cast
 field_simp
lemma zEC1 (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q):
   |zRP mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:zDC q,‖zPC1 x χ‖)/(q.totient:ℝ):=by
 have hphi:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:=zCE x hq hc hcop
 calc
   _ = ‖(q.totient:ℂ)*((zRP mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:=by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:zDC q,χ (c:ZMod q)⁻¹*zPC1 x χ‖:=congrArg norm hh.symm
   _≤∑ χ:zDC q,‖χ (c:ZMod q)⁻¹*zPC1 x χ‖:=norm_sum_le _ _
   _≤_:=by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def zCM (x:ℝ) (q:ℕ):ℝ:=
 (∑ χ:zDC q,‖zPC1 x χ‖)/(q.totient:ℝ)
lemma zCM1 (x:ℝ) (q:ℕ):0≤ zCM x q:=by
 unfold zCM
 positivity
lemma zEE1 (x:ℝ) {q:ℕ} (hq:0<q):
   (zEE x q:ℝ)≤ zCM x q:=by
 change (zEE x q:ℝ)≤(⟨zCM x q,zCM1 x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (zEC1 x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma zMN (X:ℕ) {q:ℕ} (hq:0<q):
   (∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*lnR q:=by
 classical
 let S:= (IocF 0 X).filter (fun n => ¬Nat.Coprime n q∧mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈ S,mangoldt n:=by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:=by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:=mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:=ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':=Nat.prime_iff.mpr hp
   have hdp:p∣ q:=by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤ Nat.log 2 X:=by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤ p^k:=Nat.pow_le_pow_left hp'.two_le k
       _=n:=hpkn
       _≤ X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n:=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
   _=lnR ((q^(Nat.log 2 X):ℕ):ℝ):=ArithmeticFunction.vonMangoldt_sum
   _=_:=by rw [cast_pow,log_powR]
lemma zPC2 {q:ℕ} (hq:0<q) (χ:zDC q):
   χ.primitiveCharacter=1↔χ=1:=by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma zPC3 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:zDC q):
   ‖zPC x χ-zPC x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have hsame (n:ℕ) (hn:Nat.Coprime n q):
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):=by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0:=
   χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈ IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:=by
     congr 1
     simp only [zPC,sub_mul,sum_sub_distrib]
   _≤∑ n∈ IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:=norm_sum_le _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),mangoldt n:=by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp [if_pos hn,hzero n hn,norm_mul,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:=zMN _ hq
lemma zPC4 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:zDC q):
   ‖zPC1 x χ-zPC1 x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have he:zPC1 x χ-zPC1 x χ.primitiveCharacter=
     zPC x χ-zPC x χ.primitiveCharacter:=by
   simp only [zPC1,zPC2 hq χ]
   ring
 rw [he]
 exact zPC3 x hq χ
lemma zPC5 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:zDC q):
   ‖zPC1 x χ‖≤‖zPC1 x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have hn:=norm_add_le (zPC1 x χ.primitiveCharacter)
   (zPC1 x χ-zPC1 x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (zPC4 x hq χ) _)
lemma zCM2 (x:ℝ) {q:ℕ} (hq:0<q):
   zCM x q≤
     (∑ χ:zDC q,‖zPC1 x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (zDC q)=q.totient:=by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold zCM
 calc
   _≤(∑ χ:zDC q,(‖zPC1 x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q))/(q.totient:ℝ):=
     divRight_le (sum_le_sum (fun χ _ => zPC5 x hq χ)) hphi.le
   _=_:=by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
def zPE (x:ℝ) (d:ℕ):ℝ:=
 ∑ χ∈(univF:Finset (zDC d)).filter DirichletCharacter.IsPrimitive,
   ‖zPC1 x χ‖
lemma zPE1 (x:ℝ) (d:ℕ):0≤ zPE x d:=by
 unfold zPE
 positivity
lemma zIP (x:ℝ) {q:ℕ} (hq:0<q):
   (∑ χ:zDC q,‖zPC1 x χ.primitiveCharacter‖)≤
     ∑ d∈ q.divisors,zPE x d:=by
 classical
 let i:zDC q → Sigma (zDC):=
   fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (zDC) → zDC q:=
   fun p => if h:p.1∣ q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:zDC q):lift (i χ)=χ:=by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:=by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:=q.divisors.sigma (fun d =>
   (univF:Finset (zDC d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:=by
   intro p hp
   obtain ⟨χ,_,rfl⟩:=mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈ univF.image i,‖zPC1 x p.2‖:=by rw [sum_image (fun _ _ _ _ h => hi h)]
   _≤∑ p∈ S,‖zPC1 x p.2‖:=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
   _=_:=by rw [Finset.sum_sigma]; rfl
lemma zEE2 (x:ℝ) {q:ℕ} (hq:0<q):
   (zEE x q:ℝ)≤(∑ d∈ q.divisors,zPE x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=by
 apply (zEE1 x hq).trans
 apply (zCM2 x hq).trans
 exact add_le_add_left (divRight_le (zIP x hq) (cast_nonneg _)) _
lemma zNL (q:ℕ):q≤ q.divisors.card*q.totient:=by
 calc
   q=∑ d∈ q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈ q.divisors,q.totient:=by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:=by simp
lemma zDM2 (q:ℕ):zDM 2 q=q.divisors.card:=by
 rw [show 2=1+1 from rfl,zDM1]
 calc
   _=∑ _d∈ q.divisors,1:=by
     apply sum_congr rfl
     intro d hd
     simp [zDM,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _=_:=by simp
lemma zSP (Q:ℕ):
   (∑ q∈ IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:=by
 apply le_trans (sum_le_sum (g:=fun q => (zDM 2 q:ℝ)/(q:ℝ)) ?_)
   (zSD 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:=by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [zDM2,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast zNL q
lemma zRP1 (f:ℕ → ℝ) (hf:∀ n,0≤ f n) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈ IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:=by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:=fun x => (x.2,x.1/x.2)
 obtain ⟨he_mem,he_inj⟩:=zDP Q
 have hsum:(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈ s,f (e x).1/(e x).1.totient/(e x).2.totient:=by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:=pos_of_dvd_of_pos hdq hq0
   have hk0:=Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤ q.totient:=by
     have hh:=Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _=∑ x∈ s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=by rw [sum_image he_inj]
   _≤∑ x∈ t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=(∑ d∈ IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈ IccF 1 Q,(1:ℝ)/k.totient):=by
     simp [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum]
     rw [sum_comm]
   _≤_:=mulL_le (zSP Q)
     (sum_nonneg (fun _ _ => div_nonneg (hf _) (cast_nonneg _)))
lemma zEE3 (x:ℝ) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(zEE x q:ℝ))≤
     (∑ d∈ IccF 1 Q,zPE x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*lnR Q:=by
 calc
   _≤∑ q∈ IccF 1 Q,((∑ d∈ q.divisors,zPE x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*lnR q):=
     sum_le_sum (fun q hq => zEE2 x (memIccF.mp hq).1)
   _=(∑ q∈ IccF 1 Q,(∑ d∈ q.divisors,zPE x d)/(q.totient:ℝ))+
       ∑ q∈ IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*lnR q:=sum_add_distrib
   _≤_:=by
     apply add_le_add (zRP1 _ (zPE1 x) Q)
     calc
       _≤∑ _q∈ IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*lnR Q:=by
         apply sum_le_sum
         intro q hq
         exact mulL_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _=_:=by simp [mul_assoc]
def zAC (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ:=
 ⟨fun n => if n≤ T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ):
   zAC T f n=if n≤ T then f n else 0:=rfl
lemma zVI (U V:ℕ):
   mangoldt =
     zAC U mangoldt+
     zAC V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     zAC V (moebius:ArithmeticFunction ℝ)*
       zAC U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-zAC V moebius)*
       (mangoldt-zAC U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):=by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1:=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (zAC U mangoldt-mangoldt)*hmu
def zVS (U:ℕ):ArithmeticFunction ℝ:=
 (mangoldt-zAC U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma zVS1 (U n:ℕ):
   zVS U n=
     ∑ d∈ n.divisors,if U<d then mangoldt d else 0:=by
 rw [zVS,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤ U then mangoldt d else 0)=_
 by_cases hd:d≤ U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma zVS2 (U n:ℕ):
   0≤ zVS U n:=by
 rw [zVS1]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma zVS3 (U n:ℕ):
   zVS U n≤ lnR n:=by
 rw [zVS1,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma zVS4 {U n:ℕ} (hn:n≤ U):
   zVS U n=0:=by
 rw [zVS1]
 apply sum_eq_zero
 intro d hd
 have hdle:=le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
open scoped ComplexConjugate
lemma zSK {ι:Type*} (s:Finset ι) (a:ι→ℝ)
   (w:ι→ι→ℝ) (hw:∀ i∈ s,∀ j∈ s,0≤ w i j)
   (hs:∀ i∈ s,∀ j∈ s,w i j=w j i):
   (∑ i∈ s,∑ j∈ s,a i*a j*w i j)≤∑ i∈ s,a i^2*(∑ j∈ s,w i j):=by
 have hh:(∑ i∈ s,∑ j∈ s,a i*a j*w i j)≤
     ∑ i∈ s,∑ j∈ s,(a i^2*w i j+a j^2*w i j)/2:=by
   apply sum_le_sum
   intro i hi
   apply sum_le_sum
   intro j hj
   have h:=mul_nonneg (sq_nonneg (a i-a j)) (hw i hi j hj)
   nlinarith
 have hswap:(∑ i∈ s,∑ j∈ s,a j^2*w i j)=(∑ i∈ s,∑ j∈ s,a i^2*w i j):=by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:=hh
   _=_:=by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma zNS {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ):
   ‖∑ i∈ s,c i • v i‖^2≤∑ i∈ s,‖c i‖^2*(∑ j∈ s,‖inner ℂ (v i) (v j)‖):=by
 calc
   _=∑ i∈ s,∑ j∈ s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:=by
     rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜:=ℂ)]
     simp only [sum_inner,inner_sum,inner_smul_left,inner_smul_right,mul_sum,map_sum]
     rw [sum_comm]
     apply sum_congr rfl
     intro i _
     apply sum_congr rfl
     intro j _
     change (c j*(conj (c i)*inner ℂ (v i) (v j))).re=_
     congr 1
     ring
   _≤∑ i∈ s,∑ j∈ s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:=by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:=zSK s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma zGL {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤ B)
   (hrows:∀ i∈ s,(∑ j∈ s,‖inner ℂ (v i) (v j)‖)≤ B) (x:E):
   (∑ i∈ s,‖inner ℂ (v i) x‖^2)≤ B*‖x‖^2:=by
 let c:ι→ℂ:=fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈ s,c i • v i
 let A:ℝ:= ∑ i∈ s,‖c i‖^2
 have hA:0≤ A:=sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤ B*A:=by
   apply (zNS s v c).trans
   calc
     _≤∑ i∈ s,‖c i‖^2*B:=sum_le_sum
       (fun i hi => mulL_le (hrows i hi) (sq_nonneg _))
     _=B*A:=by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):=by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:=norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:=by nlinarith [norm_nonneg x,norm_nonneg y]
 have hprod:=mulL_le hy (sq_nonneg ‖x‖)
 change A≤ B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:=A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A=A^2:=by ring
     _≤_:=hn2.trans hprod
     _=_:=by ring
def bvExp (x:ℝ):ℂ:=Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:=by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:=by simp [bvExp,Complex.norm_exp]
lemma zBE (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:=by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma zCB (x:ℝ):conj (bvExp x)=bvExp (-x):=by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma zBE1 (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:=by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma zBE2 (hx:|x|≤1/2):
   4*|x|≤‖bvExp x-1‖:=by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤ Real.pi/2:=by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:=Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:=by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:=by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma zES (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0):
   ‖∑ n∈ rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):=by
 have ha:=abs_pos.mpr hx0
 have hden:=zBE2 hx
 have hn:=lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:=geom_sum_mul (bvExp x) N
 have hnorm:=congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖bvExp x^N-1‖≤2:=by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:=norm_sub_le _ _
     _=2:=by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈ rangeF N,bvExp x^n‖*(4*|x|)≤2:=by exact (mulL_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [zBE1]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma zRS1 {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈ s,1≤ t i∧t i≤ D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→1≤|t i-t j|):
   (∑ i∈ s,1/t i)≤(harmonic D:ℝ):=by
 classical
 let r:ι→ℕ:=fun i => ⌊t i⌋₊
 have hr:∀ i∈ s,r i∈ IccF 1 D:=by
   intro i hi
   exact memIccF.mpr ⟨le_floor (by simpa using (ht i hi).1),
     Nat.floor_le_of_le (ht i hi).2⟩
 have hinj:Set.InjOn r s:=by
   intro i hi j hj he
   by_contra hij
   have h:=hsep i hi j hj hij
   have hil:=floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   have hjl:=floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht j hj).1)
   have hiu:=lt_floor_add_one (t i)
   have hju:=lt_floor_add_one (t j)
   change ⌊t i⌋₊=⌊t j⌋₊ at he
   rw [he] at hil hiu
   rcases le_abs.mp h with h|h <;> linarith
 calc
   _≤∑ i∈ s,1/(r i:ℝ):=by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈ s.image r,1/(k:ℝ):= (sum_image (f:=fun k:ℕ => (1:ℝ)/k) hinj).symm
   _≤∑ k∈ IccF 1 D,1/(k:ℝ):=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _ => by positivity)
   _=_:=by simp [harmonic_eq_sum_Icc]
lemma zRS2 {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈ s,1/(D:ℝ)≤ t i∧t i≤1)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→1/(D:ℝ)≤|t i-t j|):
   (∑ i∈ s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):=by
 have hDr:0<(D:ℝ):=by exact_mod_cast hD
 have hh:=zRS1 s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:=mulL_le (ht i hi).1 hDr.le
                    field_simp at h
                    nlinarith,
     by nlinarith [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     nlinarith)
 have hm:=mulL_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _=∑ i∈ s,(D:ℝ)*(1/((D:ℝ)*t i)):=by
     apply sum_congr rfl
     intro i _
     field_simp
   _≤_:=hm
@[simp] lemma bvExp_int (m:ℤ):bvExp m=1:=by
 unfold bvExp
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):=by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma zBE3 (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:=by
 rw [sub_eq_add_neg,zBE]
 have h:bvExp (-(m:ℝ))=1:=by simpa using bvExp_int (-m)
 rw [h,mul_one]
def zBC (x:ℝ):ℝ:=x-(⌊x+1/2⌋:ℤ)
lemma zAB (x:ℝ):|zBC x|≤1/2:=by
 have hl:=Int.floor_le (x+1/2)
 have hu:=Int.lt_floor_add_one (x+1/2)
 dsimp [zBC]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma zBE4 (x:ℝ):bvExp (zBC x)=bvExp x:=zBE3 _ _
lemma zES1 (N:ℕ) (x:ℝ):
   (∑ n∈ rangeF N,bvExp ((n:ℝ)*zBC x))=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*x):=by
 simp_rw [zBE1,zBE4]
lemma zCD {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈ s) (hj:j∈ s) (hij:i≠ j):
   1/(D:ℝ)≤|zBC (θ i-a)-zBC (θ j-a)|:=by
 have h:=hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [zBC]
 convert h using 2
 push_cast
 ring
lemma zEK {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈ s):
   (∑ j∈ s,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
 classical
 let t:=s.erase i
 let r:=fun j => zBC (θ j-θ i)
 have hDr:0<(D:ℝ):=by exact_mod_cast hD
 have hr:∀ j∈ t,1/(D:ℝ)≤|r j|:=by
   intro j hj
   rcases mem_eraseF.mp hj with ⟨hji,hjs⟩
   exact hsep j hjs i hi hji ⌊θ j-θ i+1/2⌋
 have hn:∀ j∈ t,r j≠0:=by
   intro j hj hj0
   have h:=hr j hj
   rw [hj0,abs_zero] at h
   exact (not_le_of_gt (one_div_pos.mpr hDr)) h
 have hpair:∀ j∈ t,∀ k∈ t,j≠ k→1/(D:ℝ)≤|r j-r k|:=by
   intro j hj k hk hjk
   exact zCD s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈ t.filter (fun j => decide (0≤ r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):=by
   intro b
   apply zRS2 _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(zAB _).trans (by norm_num)⟩
   · intro j hj k hk hjk
     have h:=hpair j ((mem_filter.mp hj).1) k ((mem_filter.mp hk).1) hjk
     have hjb:= (mem_filter.mp hj).2
     have hkb:= (mem_filter.mp hk).2
     cases b <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq,not_le] at hjb hkb
     · simpa only [abs_of_neg hjb,abs_of_neg hkb,neg_sub_neg,abs_sub_comm] using h
     · simpa only [abs_of_nonneg hjb,abs_of_nonneg hkb] using h
 have hrec:(∑ j∈ t,1/|r j|)≤2*(D:ℝ)*(harmonic D:ℝ):=by
   have hp:=hhalf true
   have hm:=hhalf false
   simp only [decide_eq_true_eq,decide_eq_false_iff_not] at hp hm
   have he:=Finset.sum_filter_add_sum_filter_not t (fun j => 0≤ r j) (fun j => 1/|r j|)
   linarith
 have hoff:(∑ j∈ t,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
   calc
     _≤∑ j∈ t,1/(2*|r j|):=by
       apply sum_le_sum
       intro j hj
       rw [←zES1]
       exact zES N (zAB _) (hn j hj)
     _=(∑ j∈ t,1/|r j|)/2:=by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:=by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd]
 linarith
def zBE5 (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N):=
 WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
lemma zIB (N:ℕ) (θ η:ℝ):
   inner ℂ (zBE5 N θ) (zBE5 N η)=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ-η)):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,zBE5]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [zCB,←zBE]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):=by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => bvExp ((n:ℝ)*(θ-η))) N
lemma zIB1 (N:ℕ) (θ:ℝ) (a:Fin N→ℂ):
   inner ℂ (zBE5 N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):=by
 simp only [PiLp.inner_apply,RCLike.inner_apply,zBE5]
 apply sum_congr rfl
 intro n _
 rw [zCB]
 congr 2
 ring
lemma zAL {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ):
   (∑ i∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have hH:0≤(harmonic D:ℝ):=by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by positivity
 have hr:∀ i∈ s,(∑ j∈ s,‖inner ℂ (zBE5 N (θ i))
     (zBE5 N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):=by
   intro i hi
   simp_rw [zIB]
   have hh:=zEK s (fun i => -θ i) hD
     (fun j hj k hk hjk m => by
       have h:=hsep j hj k hk hjk (-m)
       have he:-θ j- -θ k-(m:ℝ)=-(θ j-θ k-(-m:ℤ)):=by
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
 have h:=zGL s (fun i => zBE5 N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [zIB1,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma zRA (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:=by
 have hn:r.num≠0:=fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:=by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma zRF {r t:ℚ} {Q:ℕ} (hr:0≤ r∧r<1) (ht:0≤ t∧t<1) (hrt:r≠ t)
   (hrQ:r.den≤ Q) (htQ:t.den≤ Q) (m:ℤ):
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:=by
 have hu0:r-t-(m:ℚ)≠0:=by
   intro he
   have hm0:m=0:=by
     have hlo:(-1:ℚ)<(m:ℚ):=by linarith [hr.1,ht.2]
     have hup:(m:ℚ)<1:=by linarith [ht.1,hr.2]
     have h1:(-1:ℤ) < m:=by exact_mod_cast hlo
     have h2:m<1:=by exact_mod_cast hup
     omega
   simp only [hm0,Int.cast_zero,sub_zero,sub_eq_zero] at he
   exact hrt he
 have hd:(r-t-(m:ℚ)).den≤ Q^2:=by
   rw [Rat.sub_intCast_den]
   calc
     _≤ r.den*t.den:=le_of_dvdN (mul_posN r.den_pos t.den_pos) (Rat.sub_den_dvd _ _)
     _≤ Q*Q:=Nat.mul_le_mul hrQ htQ
     _=_:=by ring
 have hl:=zRA (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma zRA1 (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈ s,0≤ r∧r<1∧r.den≤ Q) (N:ℕ) (a:Fin N→ℂ):
   (∑ r∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 have h:=zAL s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => zRF
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
lemma zCS (a:ZMod q):
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):=by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma zCG (χ:zDC q):
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:zDC q) 1:=by
 simp [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul]
 apply sum_congr rfl
 intro a _
 rw [zCS]
 have h:conj (χ a)=(χ⁻¹) a:=MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma zPG {χ:zDC q} (hχ:χ.IsPrimitive):
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):=by
 have hf:ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):=by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:=congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 simp [smul_eq_mul] at hh
 rw [zCG,mul_comm]
 exact hh
lemma zPG1 {χ:zDC q} (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):=by
 have h:=zPG hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def zCU {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):
   EuclideanSpace ℂ (zDC q):=WithLp.toLp 2 (fun χ => χ u)
lemma zCC (χ:zDC q) (u:(ZMod q)ˣ):
   conj (χ u)=χ (u.val⁻¹):=by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma zIC (u v:(ZMod q)ˣ):
   inner ℂ (zCU u) (zCU v)=if u=v then (q.totient:ℂ) else 0:=by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,zCU]
 simp_rw [zCC]
 have he:(∑ χ:zDC q,χ v*χ (u.val⁻¹))=
     ∑ χ:zDC q,χ (u.val⁻¹)*χ v:=by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma zCT {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ):
   (∑ χ:zDC q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):=by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (zCU u) (zCU v)‖)=(q.totient:ℝ):=by
   intro u
   simp only [zIC]
   simp_rw [apply_ite norm]
   simp
 have h:=zNS univF (fun u:(ZMod q)ˣ => zCU u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,zCU,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def zSC {q N:ℕ} (a:Fin N→ℂ) (χ:zDC q):ℂ:=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def zMF (a:Fin N→ℂ) (u:ZMod q):ℂ:=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma zPI {q:ℕ} {χ:zDC q} (hχ:χ.IsPrimitive):
   (χ⁻¹).IsPrimitive:=by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma zMS (χ:zDC q) (f:ZMod q→ℂ):
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:=by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:=by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma zPC6 (a:Fin N→ℂ) {χ:zDC q} (hχ:χ.IsPrimitive):
   gaussSum (χ⁻¹) ZMod.stdAddChar*zSC a χ=
     ∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*(χ⁻¹) u:=by
 have hg (n:Fin N):=gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (zPI hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold zSC
 rw [mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):=by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*zMF a x:=by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,zMF]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*zMF (q:=q) a (u:ZMod q):=zMS _ _
   _=_:=by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma zPC7 (a:Fin N→ℂ):
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (zDC q)).filter (fun χ => χ.IsPrimitive),
         ‖zSC a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖zMF (q:=q) a (u:ZMod q)‖^2:=by
 classical
 have hφ:(0:ℝ)<q.totient:=by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (zDC q)).filter (fun χ => χ.IsPrimitive),
         ‖zSC a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖zMF (q:=q) a (u:ZMod q)‖^2):=by
   rw [mul_sum]
   calc
     _=∑ χ∈(univF:Finset (zDC q)).filter (fun χ => χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:=congrArg (fun z:ℂ => ‖z‖^2) (zPC6 a hp)
       rwa [norm_mul,mul_pow,zPG1 (zPI hp)] at h
     _≤∑ χ:zDC q,‖∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
     _=∑ χ:zDC q,‖∑ u:(ZMod q)ˣ,zMF (q:=q) a (u:ZMod q)*χ u‖^2:=by
       exact Fintype.sum_bijective (fun χ:zDC q => χ⁻¹)
         inv_involutive.bijective _ _ (fun _ => rfl)
     _≤_:=zCT _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def zUF (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma zUF1 (u:(ZMod q)ˣ):(zUF u).den=q:=by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:zUF u=Rat.divInt (u.val.val:ℤ) (q:ℤ):=by
   rw [Rat.divInt_eq_div]
   simp only [zUF,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma zUF2 (u:(ZMod q)ˣ):
   0≤ zUF u∧zUF u<1:=by
 have hq:(0:ℚ)<q:=by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def zFF (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:=zUF x.2
lemma zFF1 (Q:ℕ):
   Injective (zFF (Q:=Q)):=by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:=congrArg Rat.den he
 simp only [zFF,zUF1] at hd
 have hqr:q=r:=Fin.ext (by omega)
 subst r
 have hv:u=v:=by
   apply Units.val_injective
   apply ZMod.val_injective
   have hq:((q.val+1:ℕ):ℚ)≠0:=by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma zMF1 (a:Fin N→ℂ) (u:(ZMod q)ˣ):
   zMF (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(zUF u:ℝ)):=by
 unfold zMF
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp zUF
 push_cast
 congr 1
 ring
lemma zML (Q N:ℕ) (a:Fin N→ℂ):
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (zDC (q.val+1))).filter (fun χ => χ.IsPrimitive),
       ‖zSC a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):=by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp [zero_pow (by decide:2≠0)]
   positivity
 have hQpos:0<Q:=pos_of_ne_zeroN hQ
 let s:Finset ℚ:=univF.image (zFF (Q:=Q))
 have hs:∀ r∈ s,0≤ r∧r<1∧r.den≤ Q:=by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:=mem_imageF.mp hr
   exact ⟨(zUF2 u).1,(zUF2 u).2,by
     rw [zFF,zUF1]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖zMF (q:=q.val+1) a (u:ZMod (q.val+1))‖^2:=
     sum_le_sum (fun _ _ => zPC7 a)
   _=∑ r∈ s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:=by
     dsimp only [s]
     rw [sum_image (zFF1 Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [zMF1]
     rfl
   _≤_:=zRA1 s hQpos hs N a
lemma zWS {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈ s,0≤ w i):
   (∑ i∈ s,w i*(f i*g i))^2≤(∑ i∈ s,w i*f i^2)*(∑ i∈ s,w i*g i^2):=by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
def zPC8 (Q:ℕ)
   (f:(q:Fin Q)→zDC (q.val+1)→ℝ):ℝ:=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (zDC (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma zPC9 (f:(q:Fin Q)→zDC (q.val+1)→ℝ)
   (hf:∀ q χ,0≤ f q χ):0≤ zPC8 Q f:=by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _ => hf q χ))
lemma zPC10 (f g:(q:Fin Q)→zDC (q.val+1)→ℝ):
   (zPC8 Q (fun q χ=>f q χ*g q χ))^2≤
     zPC8 Q (fun q χ=>f q χ^2)*
     zPC8 Q (fun q χ=>g q χ^2):=by
 classical
 let w:(Σ q:Fin Q,zDC (q.val+1))→ℝ:=fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,zDC (q.val+1)):0≤ w x:=by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→zDC (q.val+1)→ℝ):
     (∑ x:Σ q:Fin Q,zDC (q.val+1),w x*a x.1 x.2)=
       zPC8 Q a:=by
   rw [Fintype.sum_sigma]
   unfold zPC8
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=zWS univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _ => hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
lemma zBM (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ):
   (zPC8 Q (fun _ χ=>‖zSC a χ*zSC b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
 have h:=zPC10 (Q:=Q)
   (fun _ χ=>‖zSC a χ‖) (fun _ χ=>‖zSC b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (zML Q M a) (zML Q N b)
   (zPC9 _ (fun _ _ => sq_nonneg _))
   ((zPC9 _ (fun _ _ => sq_nonneg _)).trans (zML Q M a)))
lemma zEK1 {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈ s,∀ j∈ s,i≠ j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈ s):
   (∑ j∈ s.erase i,‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):=by
 have h:=zEK s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈ rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):=by simp
 rw [hd] at h
 linarith
lemma zRF1 {a b:ZMod q} (hab:a≠ b) (m:ℤ):
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:=by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:=by
   intro he
   have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:=by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:=by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):=by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma zMF2 (u:ZMod q):
   zMF (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈ rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):=by
 unfold zMF
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:=by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
lemma zPP {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (N:ℕ):
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):=by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:=fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:=fun u=>‖∑ n∈ rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):=by
   have h:=zEK1 univF θ (by omega:0<q)
     (fun _ _ _ _ hne m => zRF1 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:=by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=zPC6 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):=by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,zMF (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=by
       simpa only [norm_mul,zSC,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖zMF (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:=norm_sum_le _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):=by
       apply sum_le_sum
       intro u _
       rw [norm_mul,zMF2]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈ univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:=by rw [sum_image Units.val_injective.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x:=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
     _≤_:=hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:=by
   have hs:=zPG1 (zPI hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):=sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):=Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):=by
   calc
     _=(sqrtR (q:ℝ))^2*(harmonic q:ℝ):=by rw [hsq]
     _=_:=by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
lemma zMW (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤ w 0) {B:ℝ} (hB:0≤ B) (N:ℕ)
   (hg:∀ n≤ N,‖∑ i∈ rangeF n,g i‖≤ B):
   ‖∑ i∈ rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:=by
 have hwpos (n:ℕ):0≤ w n:=hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤ w (n+1)-w n:=sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈ rangeF N,g i)‖+
       ‖∑ i∈ rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈ rangeF (i+1),g j)‖:=norm_sub_le _ _
   _≤ w (N-1)*B+(∑ i∈ rangeF (N-1),(w (i+1)-w i)*B):=by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulL_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulL_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:=by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:=by nlinarith
lemma zLN:Monotone (fun n:ℕ=>lnR n):=by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma zPL {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (N:ℕ):
   ‖∑ n∈ rangeF N,(lnR n:ℂ)*χ (n:ZMod q)‖≤
     2*lnR N*(sqrtR q*(harmonic q:ℝ)):=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):=mul_nonneg (sqrt_nonneg _) hH
 have h:=zMW (fun n=>χ (n:ZMod q)) (fun n:ℕ=>lnR n)
   zLN (by simp) hB N (fun n _ => by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact zPP hq hχ n)
 exact h.trans (mulR_le
   (mulL_le (zLN (sub_leN N 1)) (by norm_num)) hB)
lemma zPT {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ):
   ‖∑ d∈ IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈ IccF 1 D,‖a d‖)*
       (2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
 calc
   _≤∑ d∈ IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q))‖:=norm_sum_le _ _
   _≤∑ d∈ IccF 1 D,‖a d‖*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (zPL hq hχ _).trans
         (mulR_le
           (mulL_le (zLN (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:=by rw [sum_mul]
lemma zPT1 {q:ℕ} (hq:1<q) {χ:zDC q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ):
   ‖∑ d∈ IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈ IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):=by
 calc
   _≤∑ d∈ IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈ rangeF (X/d+1),χ (n:ZMod q))‖:=norm_sum_le _ _
   _≤∑ d∈ IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):=by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact zPP hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:=by rw [sum_mul]
def zSS (a:Fin N→ℂ):ℝ:=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma zSS1 (a:Fin N→ℂ):0≤ zSS a:=sqrt_nonneg _
lemma zSS2 (a:Fin N→ℂ):
   zSS a^2=∑ n:Fin N,‖a n‖^2:=sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
def zSM (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ:=
 fun n=>if p n then a n else 0
lemma zSM1 (p:Fin N→Prop) (a:Fin N→ℂ):
   zSS (zSM p a)≤ zSS a:=by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [zSM]
 split <;> simp
lemma zSM2 (p:Fin N→Prop) (a:Fin N→ℂ):
   zSS (zSM p a)^2+zSS (zSM (fun n=>¬p n) a)^2=
     zSS a^2:=by
 rw [zSS2,zSS2,zSS2,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [zSM,h]
lemma zSM3 {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ):
   zSS (zSM p a)*zSS (zSM r b)+
     zSS (zSM (fun m=>¬p m) a)*zSS (zSM (fun n=>¬r n) b) ≤
     zSS a*zSS b:=by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then zSS (zSM p a) else zSS (zSM (fun m=>¬p m) a))
   (fun z=>if z then zSS (zSM r b) else zSS (zSM (fun n=>¬r n) b))
 simp at h
 rw [zSM2,zSM2,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (zSS1 _) (zSS1 _))
   (mul_nonneg (zSS1 _) (zSS1 _))) (mul_nonneg (zSS1 a) (zSS1 b))).mp h
def zSB (Q M N:ℕ):ℝ:=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma zSB1 (Q M N:ℕ):0≤ zSB Q M N:=by
 unfold zSB
 positivity
lemma zBP (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ):
   zPC8 Q (fun _ χ=>‖zSC a χ*zSC b χ‖) ≤
     zSB Q M N*zSS a*zSS b:=by
 have h:=zBM Q M N a b
 have hH:0≤(harmonic (Q^2):ℝ):=by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0≤(M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have hN:0≤(N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):=by positivity
 have he:(zSB Q M N*zSS a*zSS b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):=by
   rw [mul_pow,mul_pow,zSS2,zSS2]
   unfold zSB
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (zPC9 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (zSB1 _ _ _) (zSS1 _))
     (zSS1 _))).mp h
lemma zPC11 {f g:(q:Fin Q)→zDC (q.val+1)→ℝ} (h:∀ q χ,f q χ≤ g q χ):zPC8 Q f≤ zPC8 Q g:=by
 apply sum_le_sum
 intro q _
 exact mulL_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
lemma zPC12 (f g:(q:Fin Q)→zDC (q.val+1)→ℝ):
   zPC8 Q (fun q χ=>f q χ+g q χ)=
     zPC8 Q f+zPC8 Q g:=by
 simp only [zPC8,sum_add_distrib,mul_add]
def zTC {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:zDC q):ℂ:=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma zTC1 {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:zDC q) (H:ℕ):
   zTC a b t χ=
     zTC (zSM (fun m=>t m≤ H) a) (zSM (fun n=>n.val<H) b) t χ+
     zSC (zSM (fun m=>¬t m≤ H) a) χ*
       zSC (zSM (fun n=>n.val<H) b) χ+
     zTC (zSM (fun m=>¬t m≤ H) a) (zSM (fun n=>¬n.val<H) b) t χ:=by
 unfold zTC zSC
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [zSM,hm,hn,ht] <;> (try omega) ; ring
lemma zTC2 {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:zDC q) (hb:∀ n,b n≠0→n.val=L):
   zTC a b t χ=
     zSC (zSM (fun m=>L<t m) a) χ*zSC b χ:=by
 unfold zTC zSC
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,zSM]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [zSM,he,ht] ; ring
lemma zTP (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L≤ n.val∧n.val<L+2^k):
   zPC8 Q (fun _ χ=>‖zTC a b t χ‖) ≤
     ((k:ℝ)+1)*zSB Q M N*zSS a*zSS b:=by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:zDC (q.val+1)):=
     zTC2 a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (zBP Q M N _ _).trans
     (mulR_le
       (mulL_le (zSM1 _ _) (zSB1 _ _ _))
       (zSS1 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:=fun m=>t m≤ H
   let r:Fin N→Prop:=fun n=>n.val<H
   let a₀:=zSM p a
   let a₁:=zSM (fun m=>¬p m) a
   let b₀:=zSM r b
   let b₁:=zSM (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L≤ n.val∧n.val<L+2^k:=by
     intro n hn
     have hn':b n≠0∧n.val<H:=by
       dsimp [b₀,zSM,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H≤ n.val∧n.val<H+2^k:=by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:=by
       dsimp [b₁,zSM,r] at hn
       split at hn <;> simp_all
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:=zPC11 (Q:=Q)
     (f:=fun _ χ=>‖zTC a b t χ‖)
     (g:=fun _ χ=>‖zTC a₀ b₀ t χ‖+
       ‖zSC a₁ χ*zSC b₀ χ‖+
       ‖zTC a₁ b₁ t χ‖) (fun _ χ=>by
         rw [zTC1 a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [zPC12,zPC12] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=zBP Q M N a₁ b₀
   have hpair:=zSM3 p r a b
   have hcross:zSS a₁*zSS b₀≤ zSS a*zSS b:=
     mul_le_mul (zSM1 _ _) (zSM1 _ _)
       (zSS1 _) (zSS1 _)
   have hC:=zSB1 Q M N
   have hk:0≤(k:ℝ)+1:=by positivity
   have hp:=mulL_le hpair (mul_nonneg hk hC)
   have hc:=mulL_le hcross hC
   push_cast
   nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma zTP1 (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ):
   zPC8 Q (fun _ χ=>‖zTC a b t χ‖) ≤
     ((k:ℝ)+1)*zSB Q M N*zSS a*zSS b:=by
 apply zTP Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma zSD1 (X:ℕ) (F:ℕ→ℕ→ℂ):
   (∑ n∈ IccF 1 X,∑ p∈ n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈ IccF 1 X,∑ m∈ IccF 1 (X/d),F d m:=by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:=by
     by_contra hh
     have he:d=0:=by omega
     simp [he] at hdm
     omega
   have hm:0 < m:=by
     by_contra hh
     have he:m=0:=by omega
     simp [he] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m=n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
   have hn': d'*m' = n':= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hy).2).1
   subst d'; subst m'
   have hnn:n=n':=hn.symm.trans hn'
   cases hnn; rfl
 · rintro ⟨d,m⟩ hy
   obtain ⟨hd,hm⟩:=mem_sigma.mp hy
   obtain ⟨hd1,hdX⟩:=memIccF.mp hd
   obtain ⟨hm1,hmX⟩:=memIccF.mp hm
   refine ⟨⟨d*m,(d,m)⟩,?_,rfl⟩
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith,
     by have h: m*d≤ X:=(le_div_iff_mul_leN hd1).mp hmX; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def zAC1 {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:zDC q):ℂ:=
 ∑ n∈ IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma zAC2 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f*g) χ=
     ∑ d∈ IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈ IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):=by
 unfold zAC1
 calc
   _=∑ n∈ IccF 1 X,∑ p∈ n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):=by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _=_:=by
     rw [zSD1 X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f+g) χ=zAC1 X f χ+zAC1 X g χ:=by
 simp [zAC1,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f-g) χ=zAC1 X f χ-zAC1 X g χ:=by
 unfold zAC1
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma zVC {q:ℕ} (X U V:ℕ) (χ:zDC q):
   zAC1 X mangoldt χ=
     zAC1 X (zAC U mangoldt) χ+
     zAC1 X (zAC V moebius*ArithmeticFunction.log) χ-
     zAC1 X (zAC V moebius*
       zAC U mangoldt*arithZeta) χ+
     zAC1 X ((moebius-zAC V moebius)*
       zVS U) χ:=by
 have h:=congrArg (fun f=>zAC1 X f χ) (zVI U V)
 simpa only [arithCharSum_add,arithCharSum_sub,zVS,mul_assoc] using h
lemma zSS3 (a:Fin N→ℂ) {A:ℝ}
   (hA:0≤ A) (ha:∀ n,‖a n‖≤ A):zSS a≤ sqrtR N*A:=by
 have hh:zSS a^2≤(N:ℝ)*A^2:=by
   rw [zSS2]
   calc
     _≤∑ _n:Fin N,A^2:=sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _=_:=by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):=sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (zSS1 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def zVF (V M:ℕ):Fin M→ℂ:=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def zVS5 (U N:ℕ):Fin N→ℂ:=
 fun n=>(zVS U n.val:ℂ)
lemma zVF1 (V M:ℕ) (m:Fin M):
   ‖zVF V M m‖≤1:=by
 unfold zVF
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma zVF2 (V M:ℕ):
   zSS (zVF V M)≤ sqrtR M:=by
 simpa only [mul_one] using zSS3 (zVF V M)
   zero_le_one (zVF1 V M)
lemma zVS6 (U N:ℕ) (n:Fin N):
   ‖zVS5 U N n‖≤ lnR N:=by
 rw [zVS5,norm_real,norm_eq_absR,
   abs_of_nonneg (zVS2 _ _)]
 exact (zVS3 _ _).trans (zLN n.isLt.le)
lemma zVS7 (U N:ℕ):
   zSS (zVS5 U N)≤ sqrtR N*lnR N:=by
 apply zSS3 _ _ (zVS6 U N)
 simpa using zLN (zero_leN N)
lemma zVT (Q X U V M N k:ℕ) (hk:N≤2^k)
   (p:Fin M→Prop) (r:Fin N→Prop):
   zPC8 Q (fun _ χ=>‖zTC
     (zSM p (zVF V M))
     (zSM r (zVS5 U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*zSB Q M N*sqrtR M*(sqrtR N*lnR N):=by
 have h:=zTP1 Q M N k hk
   (zSM p (zVF V M))
   (zSM r (zVS5 U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0≤((k:ℝ)+1)*zSB Q M N:=
   mul_nonneg (by positivity) (zSB1 _ _ _)
 apply mul_le_mul
 · exact mulL_le
     ((zSM1 _ _).trans (zVF2 _ _)) hC
 · exact (zSM1 _ _).trans (zVS7 _ _)
 · exact zSS1 _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma zSI {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ):
   (∑ n∈ IccF 1 N,F n)=∑ n∈ rangeF (N+1),F n:=by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤ n∧n≤ N):=by simpa using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma zSR {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤ N):
   (∑ n∈ rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈ rangeF (K+1),F n:=by
 rw [←sum_filter]
 congr 1
 ext n
 simp
 omega
lemma zAC3 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f*g) χ=
     zTC (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:=by
 rw [zAC2]
 rw [zSI (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈ IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:zTC (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈ rangeF (X+1),∑ n∈ rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold zTC
   trans ∑ m:Fin (X+1),∑ n∈ rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈ rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [zSI (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←zSR (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma zVT1 {q:ℕ} (X U V:ℕ) (χ:zDC q):
   zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ=
     zTC (zVF V (X+1))
       (zVS5 U (X+1)) (fun m=>X/m.val+1) χ:=by
 rw [zAC3]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val≤ V
 · simp [zVF,hm,not_lt_of_ge hm]
 · simp [zVF,hm,lt_of_not_ge hm]
def zAL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ:=
 ∑ n∈ IccF 1 X,|f n|
lemma zAC4 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:zDC q):
   ‖zAC1 X f χ‖≤ zAL1 X f:=by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma zAL2 (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤ A) (hf:∀ n∈ IccF 1 D,|f n|≤ A):
   zAL1 X (zAC D f)≤(D:ℝ)*A:=by
 have he:zAL1 X (zAC D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n≤ D),|f n|:=by
   simp only [zAL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n≤ D) ⊆ IccF 1 D:=by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (fun n=>n≤ D),A:=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _=(((IccF 1 X).filter (fun n=>n≤ D)).card:ℝ)*A:=by simp
   _≤(D:ℝ)*A:=by
     apply mulR_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma zAC5 {q:ℕ} (hq:1 < q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ):
   ‖zAC1 X (f*ArithmeticFunction.log) χ‖ ≤
     zAL1 X f*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):=by
 rw [zAC2]
 have he (d:ℕ):(∑ n∈ IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈ rangeF (X/d+1),(lnR n:ℂ)*χ (n:ZMod q):=by
   exact zSI _ (by simp) _
 simp only [he]
 have h:=zPT hq hχ X X (fun d=>(f d:ℂ))
 simpa only [zAL1,norm_real,norm_eq_absR] using h
lemma zAC6 {q:ℕ} (hq:1 < q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ):
   ‖zAC1 X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     zAL1 X f*(sqrtR q*(harmonic q:ℝ)):=by
 rw [zAC2]
 have he (d:ℕ):(∑ n∈ IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈ rangeF (X/d+1),χ (n:ZMod q):=by
   trans ∑ n∈ IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact zSI _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=zPT1 hq hχ X X (fun d=>(f d:ℂ))
 simpa only [zAL1,norm_real,norm_eq_absR] using h
lemma zAC7 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(zAC U f*zAC V g) n=0:=by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤ U
 · by_cases h2:p.2≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma zVS8 (U V n:ℕ):
   |(zAC V (moebius:ArithmeticFunction ℝ)*
     zAC U mangoldt) n|≤ lnR n:=by
 rw [mul_apply]
 calc
   _≤∑ p∈ n.divisorsAntidiagonal,
       |zAC V (moebius:ArithmeticFunction ℝ) p.1*
         zAC U mangoldt p.2|:=abs_sum_le_sum_abs _ _
   _≤∑ p∈ n.divisorsAntidiagonal,mangoldt p.2:=by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |zAC V (moebius:ArithmeticFunction ℝ) p.1|≤1:=by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |zAC U mangoldt p.2| ≤
         mangoldt p.2:=by
       rw [arithCutoff_apply]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _=_:=by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma zAC8 (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):zAC D f=f:=by
 ext n
 by_cases hn:n≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma zMC (X U:ℕ):
   zAL1 X (zAC U mangoldt)≤(U:ℝ)*lnR U:=by
 apply zAL2
 · simpa using zLN (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (zLN (memIccF.mp hn).2)
lemma zMC1 (X V:ℕ):
   zAL1 X (zAC V (moebius:ArithmeticFunction ℝ))≤ V:=by
 have h:=zAL2 X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma zVS9 (X U V:ℕ):
   zAL1 X (zAC V (moebius:ArithmeticFunction ℝ)*
     zAC U mangoldt)≤(V*U:ℕ)*lnR (V*U:ℕ):=by
 let f:=zAC V (moebius:ArithmeticFunction ℝ)*
   zAC U mangoldt
 have he:zAC (V*U) f=f:=
   zAC8 _ _ (fun n hn=>zAC7 V U n _ _ hn)
 change zAL1 X f≤_
 rw [←he]
 apply zAL2
 · simpa using zLN (zero_leN (V*U))
 · intro n hn
   exact (zVS8 U V n).trans (zLN (memIccF.mp hn).2)
lemma zPV {q:ℕ} (hq:1 < q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X U V:ℕ):
   ‖zAC1 X mangoldt χ‖ ≤
     (U:ℝ)*lnR U+
     (V:ℝ)*(2*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*lnR (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖zTC (zVF V (X+1))
       (zVS5 U (X+1)) (fun m=>X/m.val+1) χ‖:=by
 have hH:0≤(harmonic q:ℝ):=by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0≤ sqrtR q*(harmonic q:ℝ):=mul_nonneg (sqrt_nonneg _) hH
 have hL:0≤(2:ℝ)*lnR (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)):=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1≤ X+1 by omega)))) hK
 have h0:= (zAC4 X (zAC U mangoldt) χ).trans
   (zMC X U)
 have h1:= (zAC5 hq hχ X
   (zAC V (moebius:ArithmeticFunction ℝ))).trans
     (mulR_le (zMC1 X V) hL)
 have h2:= (zAC6 hq hχ X
   (zAC V (moebius:ArithmeticFunction ℝ)*
     zAC U mangoldt)).trans
     (mulR_le (zVS9 X U V) hK)
 rw [zVC,zVT1]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def zHB {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:zDC q):ℂ:=
 ∑ m∈ IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈ rangeF (X/m+1),b n*χ (n:ZMod q))
lemma zHB1 {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:zDC q):
   zHB X D E a b χ=
     zTC (zSM (fun m:Fin E=>D≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:=by
 classical
 have hf:(rangeF E).filter (fun m=>D≤ m)=IcoF D E:=by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:zTC
     (zSM (fun m:Fin E=>D≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈ rangeF E,∑ n∈ rangeF (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:=by
   unfold zTC zSM
   trans ∑ m:Fin E,∑ n∈ rangeF (X/D+1),
     if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈ rangeF (X/D+1),
       if n < X/m+1 then (if D≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold zHB
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D≤ m
 · simp only [hm,ite_true]
   rw [←zSR (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma zSI1 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ):
   (∑ m∈ IcoF 1 (2^k),F m)=
     ∑ j∈ rangeF k,∑ m∈ IcoF (2^j) (2^(j+1)),F m:=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma zVH (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1≤2^k):
   zPC8 Q (fun _ χ=>‖zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*zSB Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*lnR ((X/D+1:ℕ):ℝ)):=by
 have h:=zVT Q X U V E (X/D+1) k hk
   (fun m=>D≤ m.val) (fun _=>True)
 have hr:zSM (fun _:Fin (X/D+1)=>True)
     (zVS5 U (X/D+1))=zVS5 U (X/D+1):=by
   funext n
   simp [zSM]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:zDC (_q.val+1))=>‖zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:zDC (_q.val+1))=>‖zTC
       (zSM (fun m:Fin E=>D≤ m.val) (zVF V E))
       (zVS5 U (X/D+1)) (fun m=>X/m.val+1) χ‖):=by
   funext q χ
   rw [zHB1 X D E hD]
   rfl
 rw [he]
 exact h
lemma zHB2 {q:ℕ} (X E:ℕ) (hE:X+1≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:zDC q):
   zHB X 1 (X+1) a b χ=zHB X 1 E a b χ:=by
 unfold zHB
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:=by
     have h:=mem_IcoF.mp hm
     have hh:¬(1≤ m∧m < X+1):=by simpa only [mem_IcoF] using hm'
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma zAC9 {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:zDC q):
   zAC1 X (f*g) χ=
     ∑ j∈ rangeF k,zHB X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
 rw [zAC2]
 have he:(∑ m∈ IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈ IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     zHB X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:=by
   unfold zHB
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [zSI (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,zHB2 X (2^k) hk _ _ (by simp)]
 exact zSI1 _ k
lemma zVT2 {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:zDC q):
   zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ=
     ∑ j∈ rangeF k,zHB X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(zVS U n:ℂ)) χ:=by
 rw [zAC9 X k hk]
 have hf:(fun m=>(((moebius-
       zAC V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):=by
   funext m
   change (((moebius m:ℝ)-
     (if m≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
lemma zPC13 {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→zDC (q.val+1)→ℝ):
   zPC8 Q (fun q χ=>∑ i∈ s,f i q χ)=
     ∑ i∈ s,zPC8 Q (f i):=by
 induction s using Finset.cons_induction with
 | empty => simp [zPC8]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,zPC12,ih]
lemma zVH1 {q:ℕ} (X U V D E:ℕ)
   (hE:E≤ V+1) (χ:zDC q):
   zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma zVH2 {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D≤ U) (χ:zDC q):
   zHB X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(zVS U n:ℂ)) χ=0:=by
 apply sum_eq_zero
 intro m hm
 have hmD:=(mem_IcoF.mp hm).1
 have hnU:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈ rangeF (X/m+1),(zVS U n:ℂ)*χ (n:ZMod q))=0:=by
   apply sum_eq_zero
   intro n hn
   have hnle:n≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [zVS4 hnle]
 rw [hz,mul_zero]
lemma zVT3 {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:zDC q):
   zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1)∧U < X/2^j),
       zHB X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(zVS U n:ℂ)) χ:=by
 rw [zVT2 X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1 < 2^(j+1)∧U < X/2^j):=by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1 < 2^(j+1)
 · exact zVH2 X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact zVH1 X U V (2^j) (2^(j+1)) (by omega) χ
lemma zVT4 (Q X U V k:ℕ) (hk:X+1≤2^k):
   zPC8 Q (fun _ χ=>‖zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1)∧U < X/2^j),
       ((k:ℝ)+1)*zSB Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*lnR ((X/2^j+1:ℕ):ℝ)):=by
 have h:=zPC11 (Q:=Q)
   (f:=fun _ χ=>‖zAC1 X
     ((moebius-zAC V moebius)*
       zVS U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1)∧U < X/2^j),
     ‖zHB X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(zVS U n:ℂ)) χ‖) (fun _ χ=>by
         rw [zVT3 X U V k hk]
         exact norm_sum_le _ _)
 rw [zPC13] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact zVH Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma zSA (ha:0≤ a) (hb:0≤ b):
   sqrtR (a+b)≤ sqrtR a+sqrtR b:=by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma zSB2 {m n z:ℝ} (hm:0≤ m) (hn:0≤ n) (hz:0≤ z):
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:=by
 have h:=mul_le_mul (zSA hm hz) (zSA hn hz)
   (sqrt_nonneg _) (by positivity:0≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n:=
     mulR_le (mulR_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _=(sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:=by ring
   _=_:=by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma zSP1 (ha:0≤ a) (hb:0≤ b)
   (hx:0≤ x) (hab:a*b≤4*x):
   sqrtR a*sqrtR b≤2*sqrtR x:=by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma zSB3 {m n x t z:ℝ} (hm:0≤ m) (hn:0≤ n) (hx:0≤ x) (ht:0 < t) (hz:0≤ z)
   (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x):
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):=by
 have hmn':=zSP1 hm hn hx hmn
 have hmt':=zSP1 hm ht.le hx hmt
 have hnt':=zSP1 hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t≤8*x:=by
   calc
     _=(sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):=by
       calc
         _=((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:=by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:=by ring
     _≤(2*sqrtR x)*(4*sqrtR x):=
       mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
     _=_:=by nlinarith [sq_sqrt hx]
 have hc:=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (zSB2 hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulL_le hc (sqrt_nonneg _)))
     (mulL_le hmn' hz))
lemma zVA (X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j):
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:=by
 have hD:0 < 2^j:=pow_pos (by omega) _
 have hdiv:=Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:=by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1)≤4*X:=by rw [hpow]; nlinarith
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   nlinarith
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def zVB (Q X T:ℕ):ℝ:=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma zHR (n:ℕ):0≤(harmonic n:ℝ):=by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma zVB1 (Q X T:ℕ):0≤ zVB Q X T:=by
 have hh:=zHR (Q^2)
 unfold zVB
 positivity
lemma zVA1 (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j):
   zSB Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       zVB Q X T:=by
 obtain ⟨hmn,hmt,hnt⟩:=zVA X T j hleft hright
 apply zSB3 (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (zHR _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma zVT5 (Q X T k:ℕ) (hk:X+1≤2^k):
   zPC8 Q (fun _ χ=>‖zAC1 X
     ((moebius-zAC T moebius)*
       zVS T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ):=by
 apply (zVT4 Q X T T k hk).trans
 let K:=((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ)
 have hK:0≤ K:=mul_nonneg
   (mul_nonneg (by positivity) (zVB1 _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1 < 2^(j+1)∧T < X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=zVA1 Q X T j hl hr
   have hlog:lnR ((X/2^j+1:ℕ):ℝ)≤ lnR (X+1:ℕ):=
     zLN (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0≤ lnR ((X/2^j+1:ℕ):ℝ):=
     log_nonnegR (by exact_mod_cast (show 1≤ X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(zSB Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           lnR ((X/2^j+1:ℕ):ℝ):=by ring
     _≤ K:=mul_le_mul (mulL_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (zVB1 _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1 < 2^(j+1)∧T < X/2^j)).card:ℝ)≤ k:=by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulR_le hc hK).trans_eq (by dsimp [K]; ring)
lemma zPC14 {f g:(q:Fin Q)→zDC (q.val+1)→ℝ} (h:∀ q χ,χ.IsPrimitive→f q χ≤ g q χ):
   zPC8 Q f≤ zPC8 Q g:=by
 apply sum_le_sum
 intro q _
 apply mulL_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
lemma zPC15 (Q:ℕ) {A:ℝ} (hA:0≤ A):
   zPC8 Q (fun _ _=>A)≤(Q:ℝ)^2*A:=by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:=by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hcard:Fintype.card (zDC d)=d.totient:=by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (zDC d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤ d.totient:=by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (zDC d)) _).trans_eq
         (by rw [card_univ,hcard])
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A):=
         mulL_le (mulR_le hnum hA) (by positivity)
       _=(d:ℝ)*A:=by field_simp
       _≤(Q:ℝ)*A:=mulR_le (by exact_mod_cast (show d≤ Q by dsimp [d]; omega)) hA
   _=_:=by simp; ring
def zVS10 (Q X T:ℕ):ℝ:=
 let K:=sqrtR Q*(1+lnR Q)
 (T:ℝ)*lnR T+(T:ℝ)*(2*lnR (X+1:ℕ)*K)+
   ((T*T:ℕ)*lnR (T*T:ℕ))*K
lemma zLN1 (n:ℕ):0≤ lnR (n:ℝ):=by simpa using zLN (zero_leN n)
lemma zVS11 (Q X T:ℕ):0≤ zVS10 Q X T:=by
 have hQ:=zLN1 Q
 have hT:=zLN1 T
 have hX:=zLN1 (X+1)
 have hTT:=zLN1 (T*T)
 unfold zVS10
 positivity
lemma zPC16 {q Q:ℕ} (hqQ:q≤ Q):
   sqrtR q*(harmonic q:ℝ)≤ sqrtR Q*(1+lnR Q):=by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (zLN hqQ)))
   (zHR _) (sqrt_nonneg _)
lemma zPV1 {q Q:ℕ} (hq:1 < q) (hqQ:q≤ Q)
   {χ:zDC q} (hχ:χ.IsPrimitive) (X T:ℕ):
   ‖zAC1 X mangoldt χ‖ ≤
     zVS10 Q X T+
     ‖zAC1 X
       ((moebius-zAC T moebius)*
         zVS T) χ‖:=by
 rw [zVT1]
 apply (zPV hq hχ X T T).trans
 apply add_le_add_left
 unfold zVS10
 apply add_le_add
 · apply add_le_add_right
   exact mulL_le (mulL_le (zPC16 hqQ)
     (mul_nonneg (by norm_num) (zLN1 _))) (cast_nonneg _)
 · exact mulL_le (zPC16 hqQ)
     (mul_nonneg (cast_nonneg _) (zLN1 _))
lemma zFV (Q X T k:ℕ) (hk:X+1≤2^k):
   zPC8 Q (fun q χ=>if 1 < q.val+1 then
     ‖zAC1 X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*zVS10 Q X T+
       (k:ℝ)*((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ):=by
 have h:=zPC14 (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖zAC1 X mangoldt χ‖ else 0)
   (g:=fun _ χ=>zVS10 Q X T+
     ‖zAC1 X
       ((moebius-zAC T moebius)*
         zVS T) χ‖) (fun q χ hχ=>by
     by_cases hq:1 < q.val+1
     · rw [if_pos hq]
       exact zPV1 hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (zVS11 _ _ _) (norm_nonneg _))
 rw [zPC12] at h
 exact h.trans (add_le_add (zPC15 _ (zVS11 _ _ _))
   (zVT5 Q X T k hk))
lemma zPN {q:ℕ} (hq:1 < q) {χ:zDC q}
   (hχ:χ.IsPrimitive):χ≠1:=by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma zPC17 {q:ℕ} (X:ℕ) (χ:zDC q):
   zPC (X:ℝ) χ=zAC1 X mangoldt χ:=by
 have he:IocF 0 X=IccF 1 X:=by ext n; simp; omega
 simp only [zPC,zAC1,floor_natCast,he,mul_comm]
lemma zPE2 (X:ℕ) {q:ℕ} (hq:1 < q):
   zPE (X:ℝ) q=
     ∑ χ∈(univF:Finset (zDC q)).filter DirichletCharacter.IsPrimitive,
       ‖zAC1 X mangoldt χ‖:=by
 apply sum_congr rfl
 intro χ hχ
 rw [zPC1,if_neg (zPN hq (mem_filter.mp hχ).2),
   sub_zero,zPC17]
lemma zSI2 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ):
   (∑ d∈ IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):=by
 classical
 apply Finset.sum_bij (fun d hd=>(⟨d-1,by have h:=memIccF.mp hd; omega⟩:Fin Q))
 · intro d hd
   exact mem_univF _
 · intro a ha b hb he
   have hh:=congrArg Fin.val he
   have h1:=memIccF.mp ha
   have h2:=memIccF.mp hb
   dsimp at hh
   omega
 · intro q _
   refine ⟨q.val+1,memIccF.mpr ⟨by omega,by omega⟩,?_⟩
   apply Fin.ext
   simp
 · intro d hd
   have h:=memIccF.mp hd
   simp only [show d-1+1=d by omega]
lemma zCI (Q X T k R:ℕ) (hR:1≤ R)
   (hk:X+1≤2^k):
   (R:ℝ)*(∑ d∈ IocF R Q,zPE (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*zVS10 Q X T+
       (k:ℝ)*((k:ℝ)+1)*zVB Q X T*lnR (X+1:ℕ):=by
 have hf:(IccF 1 Q).filter (fun d=>R < d)=IocF R Q:=by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈ IocF R Q,zPE (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then zPE (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:=by
   rw [←hf,sum_filter,zSI2]
 rw [he,mul_sum]
 apply le_trans (b:=zPC8 Q (fun q χ=>if 1 < q.val+1 then
   ‖zAC1 X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R < q.val+1
   · have hq1:1 < q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←zPE2 X hq1]
     calc
       _≤((q.val+1:ℕ):ℝ)*(zPE (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)):=
         mulR_le (by exact_mod_cast hq.le)
           (div_nonneg (zPE1 _ _) (cast_nonneg _))
       _=_:=by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact zFV Q X T k hk
lemma zVS12 {Q P:ℕ} (hQP:Q≤ P) (X T:ℕ):
   zVS10 Q X T≤ zVS10 P X T:=by
 have hK:sqrtR Q*(1+lnR Q)≤ sqrtR P*(1+lnR P):=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (zLN hQP))
     (by have h:=zLN1 Q; positivity) (sqrt_nonneg _)
 unfold zVS10
 exact add_le_add (add_le_add le_rfl
   (mulL_le (mulL_le hK
     (mul_nonneg (by norm_num) (zLN1 _))) (cast_nonneg _)))
   (mulL_le hK (mul_nonneg (cast_nonneg _) (zLN1 _)))
def zCH (Q:ℕ):ℝ:=1+lnR (Q^2:ℕ)
lemma zCH1 (Q:ℕ):0 < zCH Q:=by
 unfold zCH
 have h:=zLN1 (Q^2)
 linarith
lemma zCH2 {q Q:ℕ} (hqQ:q≤ Q):
   (harmonic (q^2):ℝ)≤ zCH Q:=by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (zLN (Nat.pow_le_pow_left hqQ 2)))
def zHC (Q X T R k:ℕ):ℝ:=
 2*(Q:ℝ)*zVS10 Q X T+
   ((k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (zCH Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*zCH Q*sqrtR X)
lemma zHC1 (Q X T R k:ℕ):
   0≤ zHC Q X T R k:=by
 have hs:=zVS11 Q X T
 have hh:=(zCH1 Q).le
 have hl:=zLN1 (X+1)
 unfold zHC
 positivity
lemma zVB2 (Q X T D:ℕ) (hD:1≤ D) (hQ:2*D≤ Q):
   zVB (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (zCH Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*zCH Q*sqrtR X):=by
 let H:=zCH Q
 have hH:0≤ H:= (zCH1 Q).le
 have hDr:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have hQr:2*(D:ℝ)≤ Q:=by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H:=
   mulL_le (zCH2 hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:=by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):=by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):=by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X):=
       mulR_le hQr (by positivity)
     _=_:=by ring
 unfold zVB
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)):=
     add_le_add (add_le_add le_rfl (mulR_le hs (by positivity)))
       (mulR_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):=add_le_add le_rfl htail
   _=_:=by
     push_cast
     field_simp
     ring
lemma zCD1 (Q X T k D:ℕ) (hD:1≤ D)
   (hQ:2*D≤ Q) (hk:X+1≤2^k):
   (∑ d∈ IocF D (2*D),zPE (X:ℝ) d/(d.totient:ℝ)) ≤
     zHC Q X T D k:=by
 have hDr:0 < (D:ℝ):=by exact_mod_cast (show 0 < D by omega)
 have hdq:((2*D:ℕ):ℝ)≤ Q:=by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):=by nlinarith [show (0:ℝ)≤((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*zVS10 (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*zVS10 Q X T):=by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*zVS10 Q X T:=
       mulL_le (zVS12 hQ X T) (sq_nonneg _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*zVS10 Q X T:=
       mulR_le hsq (zVS11 _ _ _)
     _=_:=by push_cast; ring
 have hbilin:=zVB2 Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ):=by
   have h:=zLN1 (X+1)
   positivity
 have h:=(zCI (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulL_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold zHC
 ring
lemma zHC2 (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤ R) (hRD:R≤ D):
   zHC Q X T D k≤ zHC Q X T R k:=by
 have hdiv:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ):=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ):=by
   have h:=zLN1 (X+1)
   positivity
 unfold zHC
 exact add_le_add le_rfl (mulL_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma zSI3 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ):
   (∑ d∈ IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈ rangeF n,∑ d∈ IocF (2^(r+j)) (2^(r+j+1)),F d:=by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma zHC3 (X T k r n:ℕ) (hk:X+1≤2^k):
   (∑ d∈ IocF (2^r) (2^(r+n)),zPE (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*zHC (2^(r+n)) X T (2^r) k:=by
 rw [zSI3]
 calc
   _≤∑ _j∈ rangeF n,zHC (2^(r+n)) X T (2^r) k:=by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):=one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):=by rw [pow_succ]; omega
     rw [hpow]
     apply (zCD1 (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact zHC2 _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:=by simp
lemma zEE4 (X T k r n:ℕ) (hk:X+1≤2^k):
   (∑ q∈ IccF 1 (2^(r+n)),(zEE (X:ℝ) q:ℝ)) ≤
     ((∑ d∈ IccF 1 (2^r),zPE (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*zHC (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*lnR (2^(r+n):ℕ):=by
 have hR:2^r≤2^(r+n):=pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1≤2^r:=one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):=by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):=by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=zEE3 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulR_le
   (add_le_add le_rfl (zHC3 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma zEE5 (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)):
   (∑ q∈ IccF 1 Q,(zEE (X:ℝ) q:ℝ)) ≤
     ((∑ d∈ IccF 1 (2^r),zPE (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*zHC (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*lnR (2^(r+n):ℕ):=by
 apply le_trans ?_ (zEE4 X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma zEE6 (x:ℝ) (q:ℕ):
   (zEE x q:ℝ)≤(zEE (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by
 have hb:0≤(zEE (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):=by positivity
 change (zEE x q:ℝ) ≤
   ((⟨(zEE (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   calc
     _ ≤ |zRP mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:=abs_sub_le _ _ _
     _≤_:=by
       apply add_le_add (zEC ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤ q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma zSE (x:ℝ) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(zEE x q:ℝ)) ≤
     (∑ q∈ IccF 1 Q,(zEE (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:=by
 apply (sum_le_sum (fun q _ => zEE6 x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈ IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):=by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:=mulL_le (zSP Q) (abs_nonneg _)
lemma zSE1 (hx:0≤ x) (Q:ℕ):
   (∑ q∈ IccF 1 Q,(zEE x q:ℝ)) ≤
     (∑ q∈ IccF 1 Q,(zEE (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:=by
 apply (zSE x Q).trans
 apply add_le_add le_rfl
 have h1:=sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:=by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [one_mul] using mulR_le h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def zSW:Prop:=
 ∀ A B:ℝ,0 < A → 0 < B → ∃ M:ℝ,0 < M ∧ ∃ x₀:ℝ,1 < x₀ ∧
   ∀ x:ℝ,x₀≤ x → ∀ d:ℕ,0 < d → (d:ℝ)≤(lnR x)^B →
     ∀ χ:zDC d,χ.IsPrimitive →
       ‖zPC1 x χ‖≤ M*x*(lnR x)^(-A)
lemma zPE3 (hM:0≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:zDC d,χ.IsPrimitive → ‖zPC1 x χ‖≤ M):
   zPE x d/(d.totient:ℝ)≤ M:=by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0 < (d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (zDC d)=d.totient:=by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _≤∑ _χ∈(univF:Finset (zDC d)).filter
       DirichletCharacter.IsPrimitive,M:=by
     exact sum_le_sum (fun χ hχ => h χ (mem_filter.mp hχ).2)
   _≤∑ _χ:zDC d,M:=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hM)
   _=_:=by simp [hcard,mul_comm]
lemma zSC1 (hM:0≤ M) (R:ℕ)
   (h:∀ d:ℕ,0 < d → d≤ R → ∀ χ:zDC d,
     χ.IsPrimitive → ‖zPC1 x χ‖≤ M):
   (∑ d∈ IccF 1 R,zPE x d/(d.totient:ℝ))≤(R:ℝ)*M:=by
 calc
   _≤∑ _d∈ IccF 1 R,M:=by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0,hdR⟩:=memIccF.mp hd
     exact zPE3 hM (by omega) (h d (by omega) hdR)
   _=_:=by simp
def zDE (x:ℝ):ℕ:=Nat.log 2 ⌊x⌋₊+1
lemma zDE1:Monotone zDE:=by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma zDU (hx:1≤ x):
   x < ((2^(zDE x):ℕ):ℝ)∧((2^(zDE x):ℕ):ℝ)≤2*x:=by
 have hf:=Nat.floor_pos.mpr hx
 have hlo:=Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have hup:=Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold zDE
   rw [pow_succ]
   push_cast
   have hh:=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (floor_le (by linarith))
   push_cast at hh
   nlinarith
lemma zLA (hX:2≤ X):
   lnR (X+1:ℕ)≤2*lnR (X:ℝ):=by
 have hx:(2:ℝ)≤ X:=by exact_mod_cast hX
 calc
   _≤ lnR ((X:ℝ)^2):=log_le_log (by positivity) (by push_cast; nlinarith)
   _=_:=by rw [log_powR]; ring
lemma zVB3 (hX:2≤ X) (hL:1≤ lnR (X:ℝ)):
   X+1≤2^(zDE (X+1:ℕ)) ∧
     (zDE (X+1:ℕ):ℝ)≤6*lnR (X:ℝ):=by
 constructor
 · exact_mod_cast (zDU (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤ X+1))).1.le
 · rw [zDE,floor_natCast]
   push_cast
   have hn:=Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2≤ lnR 2:=by linarith [Real.log_two_gt_d9]
   have hd:lnR (X+1:ℕ)/lnR 2≤4*lnR (X:ℝ):=by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:=zLA hX
     nlinarith
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith
lemma zVS13 {Q X T:ℕ} (hX:2≤ X)
   (hL:1≤ lnR (X:ℝ)) (hQX:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)):
   zVS10 Q X T≤32*(X:ℝ)^(3/8:ℝ)*(lnR (X:ℝ))^2:=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one hx1
 have hL0:0≤ L:=by dsimp [L,x]; linarith
 have htX:(T:ℝ)≤ x:=hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ)≤1))
 have htL:lnR (T:ℝ)≤ L:=zLN (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:lnR (Q:ℝ)≤ L:=zLN hQX
 have hxxL:lnR (X+1:ℕ)≤2*L:=zLA hX
 have hqroot:sqrtR Q≤2*x^(1/4:ℝ):=by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+lnR Q)≤4*x^(1/4:ℝ)*L:=by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):=mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
       (by have hh:=zLN1 Q; linarith) (by positivity)
     _=_:=by ring
 have ht2:((T*T:ℕ):ℝ)≤ x^(1/8:ℝ):=by
   calc
     _=(T:ℝ)^2:=by push_cast; ring
     _≤(x^(1/16:ℝ))^2:=pow_le_pow_left₀ (cast_nonneg T) hT 2
     _=_:=by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:lnR (T*T:ℕ)≤2*L:=by
   calc
     _=2*lnR (T:ℝ):=by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:=by linarith
 have he1:x^(1/16:ℝ)≤ x^(3/8:ℝ):=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤ x^(3/8:ℝ):=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*lnR T≤ x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(3/8:ℝ)*L:=mul_le_mul (hT.trans he1) htL (zLN1 _) (by positivity)
     _≤_:=mulL_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*lnR (X+1:ℕ)*(sqrtR Q*(1+lnR Q))) ≤
     16*x^(3/8:ℝ)*L^2:=by
   calc
     _≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):=by gcongr
     _=16*x^(5/16:ℝ)*L^2:=by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:=by gcongr
 have h3:(((T*T:ℕ):ℝ)*lnR (T*T:ℕ))*(sqrtR Q*(1+lnR Q)) ≤
     8*x^(3/8:ℝ)*L^2:=by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):=by gcongr
     _=_:=by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold zVS10
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 nlinarith [mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma zCH3 (hQ:Q≤ X)
   (hL:1≤ lnR (X:ℝ)):
   zCH Q≤3*lnR (X:ℝ):=by
 unfold zCH
 rw [cast_pow,log_powR]
 have h:=zLN hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma zSC2 (hQ:Q≤ X)
   (hL:1≤ lnR (X:ℝ)):
   sqrtR (zCH Q)≤2*lnR (X:ℝ):=by
 apply (sqrt_le_sqrt (zCH3 hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma zRA2 {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a≤ x^b):x^(1-b)*L^c≤ x*L^(c-a):=by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:=by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b:=
     mulL_le h (by positivity)
   _=_:=by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma zRA3 {x L a b a' b' c:ℝ} (hx:1≤ x) (hL:1≤ L) (h:L^a≤ x^b) (ha:a'≤ a) (hb:b≤ b'):
   x^(1-b')*L^c≤ x*L^(c-a'):=
 zRA2 (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma zEL (a:ℝ) {s:ℝ} (hs:0 < s):
   ∀ᶠ x:ℝ in atTop,(lnR x)^a≤ x^s:=by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith:0≤ x) _),one_mul] using h
lemma zHC4 {Q X T R k:ℕ} {A:ℝ} (hA:0 < A) (hX:2≤ X) (hL:1≤ lnR (X:ℝ)) (hQX:Q≤ X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10))
   (hR:(lnR (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*lnR (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ)≤ sqrtR (T+1:ℕ))
   (hpower:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)):
   zHC Q X T R k ≤
     8000*(X:ℝ)*(lnR (X:ℝ))^(-A-3):=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:0 < x:=lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤ L:=hL
 have hL0:0 < L:=lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10)≤1:=by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith)
 have hQweak:(Q:ℝ)≤4*x^(1/2:ℝ):=by
   apply hQ.trans
   exact (mulL_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:=zVS11 Q X T
 have hHnonneg:= (zCH1 Q).le
 have hshort:=zVS13 hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2≤ x*L^(-A-3):=by
   convert zRA3 (c:=2) hx1 hL1 hpower
     (show A+5≤ A+10 by linarith) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*zVS10 Q X T≤256*x*L^(-A-3):=by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):=by gcongr
     _=256*(x^(7/8:ℝ)*L^2):=by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:=by nlinarith [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ)≤84*L^3:=by
   calc
     _≤(6*L)*(7*L)*(2*L):=by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact zLA hX
     _=_:=by ring
 have hRpos:0 < (R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):=by
   calc
     _≤4*x/L^(A+10):=divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _=4*x*L^(-A-10):=by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have habs2:x^(31/32:ℝ)*L≤ x*L^(-A-6):=by
   convert zRA3 (c:=1) hx1 hL1 hpower
     (show A+7≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (zCH Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):=by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):=by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact zSC2 hQX hL
     _=32*(x^(31/32:ℝ)*L):=by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:=by nlinarith [habs2]
 have hb3:4*(Q:ℝ)*zCH Q*sqrtR X≤48*x*L^(-A-6):=by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):=by
       rw [sqrt_eq_rpow]
       gcongr
       exact zCH3 hQX hL
     _=48*x*L^(-A-9):=by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:=by rw [←rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):=by ring
         _=_:=by rw [hh]
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hbracket:=add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*lnR (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (zCH Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*zCH Q*sqrtR X)≤7056*x*L^(-A-3):=by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):=by
       apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
     _=_:=by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold zHC
 change _≤8000*x*L^(-A-3)
 nlinarith [mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
open Filter Topology
lemma zEV (hA:0 < A) {X:ℕ}
   (hX:16≤ X) (hL:2≤ lnR (X:ℝ))
   (hpower:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)):
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤ X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10) ∧
     (lnR (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(lnR (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*lnR (X:ℝ) ∧
     (k:ℝ)≤6*lnR (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ)≤ sqrtR (T+1:ℕ):=by
 let x:ℝ:=X
 let L:ℝ:=lnR x
 let B:ℝ:=A+10
 let y:ℝ:=2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:=zDE (X+1:ℕ)
 let r:ℕ:=zDE (L^B)
 let m:ℕ:=zDE y
 have hx16:(16:ℝ)≤ x:=by dsimp [x]; exact_mod_cast hX
 have hx1:1≤ x:=by linarith
 have hx:0 < x:=by linarith
 have hL1:1≤ L:=by dsimp [L,x]; linarith
 have hL0:0 < L:=by linarith
 have hB:0 < B:=by dsimp [B]; linarith
 have hLB:1≤ L^B:=one_le_rpow hL1 hB.le
 have hneg:L^(-B)≤1:=by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤ x^(1/2:ℝ):=by
   calc
     _≤ x^(1/32:ℝ)*x^(1/32:ℝ):=mul_le_mul hpower hpower (by positivity) (by positivity)
     _=x^(1/16:ℝ):=by rw [←rpow_add hx]; norm_num
     _≤_:=rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B = -A-10:=by dsimp [B]; ring
 have hyeq:y=2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10):=by simp only [y,heB,L,x]
 have hLy:L^B≤ y:=by
   have he:L^B*L^(-B)=1:=by rw [←rpow_add hL0]; simp
   calc
     _=(L^B*L^B)*L^(-B):=by rw [mul_assoc,he,mul_one]
     _≤ x^(1/2:ℝ)*L^(-B):=mulR_le hLL (by positivity)
     _≤ y:=by dsimp [y]; nlinarith [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1≤ y:=hLB.trans hLy
 have hry:r≤ m:=zDE1 hLy
 have hrbounds:=zDU hLB
 have hmbounds:=zDU hy1
 have hsqrt:4*x^(1/2:ℝ)≤ x:=by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤ x/4:=by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith
   linarith
 have hymX:2*y≤ x:=by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):=by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulL_le hneg (by positivity)).trans_eq (mul_one _)
     _≤_:=hsqrt
 have hmX:2^m≤ X:=by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):=hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y≤(X+1:ℕ):=by
   push_cast
   linarith
 have hmk:m≤ k:=zDE1 hymk
 have hkbounds:=zVB3 (show 2≤ X by omega) (show 1≤ lnR (X:ℝ) by linarith)
 have hrnm:r+(m-r)=m:=Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _≤2*y:=hmbounds.2
     _=_:=by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ)≤ k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:=sqrt_le_sqrt ht
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma zEE7 (hA:0 < A) (hM:0≤ M)
   {X Q:ℕ} (hX:16≤ X) (hL:2≤ lnR (X:ℝ))
   (hpower:(lnR (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*(lnR (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ,0 < d → (d:ℝ)≤(lnR (X:ℝ))^(A+11) →
     ∀ χ:zDC d,χ.IsPrimitive →
       ‖zPC1 (X:ℝ) χ‖≤ M*(X:ℝ)*(lnR (X:ℝ))^(-2*A-14)):
   (∑ q∈ IccF 1 Q,(zEE (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(lnR (X:ℝ))^(-A):=by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩:=
   zEV hA hX hL hpower
 let P:ℕ:=2^(r+n)
 let R:ℕ:=2^r
 let x:ℝ:=X
 let L:ℝ:=lnR x
 have hx1:1≤ x:=by dsimp [x]; exact_mod_cast (by omega:1≤ X)
 have hx:=lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤ L:=by dsimp [L,x]; linarith
 have hL0:=lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q≤ P:=by
   exact_mod_cast hQ.trans hcover
 have hH:=zHL hPX hL1
 have hH2:(harmonic P:ℝ)^2≤4*L^2:=by nlinarith [zHR P]
 have hsmallR:(∑ d∈ IccF 1 R,zPE x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):=by
   apply zSC1 (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ)≤ R:=by exact_mod_cast hdR
     _≤2*L^(A+10):=hRhi
     _≤ L*L^(A+10):=mulR_le hL (by positivity)
     _=_:=by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈ IccF 1 R,zPE x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2≤8*M*x*L^(-A):=by
   calc
     _≤(2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):=by
       apply mul_le_mul (hsmallR.trans (mulR_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _=8*M*x*L^(-A-2):=by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hhi:=zHC4 hA (show 2≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*zHC P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):=by
   calc
     _≤((6*L)*(8000*x*L^(-A-3)))*(4*L^2):=by
       apply mul_le_mul (mul_le_mul hn hhi (zHC1 _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _=_:=by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ)≤6*L:=by
   have hmono:Nat.log 2 X≤ zDE (X+1:ℕ):=by
     unfold zDE
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ)≤(zDE (X+1:ℕ):ℝ)).trans
     (zVB3 (show 2≤ X by omega) hL1).2
 have hlogP:=zLN hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*lnR P≤24*x*L^(-A):=by
   calc
     _≤(4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:=by gcongr
     _=24*x^(1/2:ℝ)*L^(-A-8):=by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _≤_:=by
       have hsx:x^(1/2:ℝ)≤ x:=by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ)≤1))
       apply mul_le_mul (mulL_le hsx (by norm_num:(0:ℝ)≤24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity) (by positivity)
 have hfinite:=zEE5 X T k r n Q hk hQP
 apply hfinite.trans
 rw [add_mul]
 nlinarith [hsmallTotal,hhighTotal,hcost]
lemma zEE8 (hA:0 < A) (hM:0≤ M)
   (hx:0≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2≤ lnR (⌊x⌋₊:ℝ))
   (hpower:(lnR (⌊x⌋₊:ℝ))^(A+10)≤(⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ,0 < d → (d:ℝ)≤(lnR (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:zDC d,χ.IsPrimitive →
       ‖zPC1 (⌊x⌋₊:ℝ) χ‖≤ M*(⌊x⌋₊:ℝ)*(lnR (⌊x⌋₊:ℝ))^(-2*A-14)):
   (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊,(zEE x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(lnR x)^(-A):=by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊
 let L:ℝ:=lnR (X:ℝ)
 have hX16:(16:ℝ)≤ X:=by
   exact_mod_cast hX
 have hX1:(1:ℝ)≤ X:=by linarith
 have hX0:(0:ℝ) < X:=by linarith
 have hfloor:=floor_le hx
 have hceil:=lt_floor_add_one x
 have hL1:1≤ L:=by dsimp [L,X]; linarith
 have hL0:0 < L:=by linarith
 have hloglo:=log_le_log hX0 hfloor
 have hlogx0:=hL0.trans_le hloglo
 have hloghi:lnR x≤2*L:=
   calc
     _≤ lnR (X+1:ℕ):=log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
     _≤_:=zLA (by omega)
 have hroot:x^(1/2:ℝ)≤2*(X:ℝ)^(1/2:ℝ):=by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _≤ sqrtR (4*(X:ℝ)):=sqrt_le_sqrt (by linarith)
     _=_:=by rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4)]; norm_num
 have hQ:(Q:ℝ)≤2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):=by
   calc
     _≤ x^(1/2:ℝ)*(lnR x)^(-(A+10)):=floor_le (by positivity)
     _≤(2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):=mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
     _=_:=by congr 1; congr 1; ring
 have hneg:L^(-A-10)≤1:=by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith)
 have hQX:Q≤ X:=by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ)≤ X:=by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ)≤(X:ℝ)/2:=by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith
     linarith
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10)≤2*(X:ℝ)^(1/2:ℝ):=by
     simpa only [mul_one] using mulL_le hneg
       (by positivity:0≤2*(X:ℝ)^(1/2:ℝ))
   have hh:=hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:=zEE7 hA hM hX hL hpower hQ hsmall
 have hH:=zHL hQX hL1
 have habs:L^2≤(X:ℝ)*L^(-A):=by
   convert zRA3 (c:=2) hX1 hL1 hpower
     (show A+2≤ A+10 by linarith) (show (1/32:ℝ)≤1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈ IccF 1 Q,(zEE x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):=by
   have hh:=zSE1 hx Q
   have hH2:(harmonic Q:ℝ)^2≤4*L^2:=by nlinarith [zHR Q]
   nlinarith [hnat,hh,habs,hH2]
 have hlogscale:L^(-A)≤(2:ℝ)^A*(lnR x)^(-A):=by
   calc
     _≤(lnR x/2)^(-A):=rpow_le_rpow_of_nonpos (by linarith)
       (by linarith) (by linarith)
     _=_:=by
       rw [Real.div_rpow (by linarith:0≤ lnR x) (by norm_num:(0:ℝ)≤2),
         rpow_neg (by norm_num:(0:ℝ)≤2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _≤(8*M+192028)*x*((2:ℝ)^A*(lnR x)^(-A)):=by gcongr
   _=_:=by ring
lemma zBV1 (hs:zSW):zBV:=by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:=hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ => (⌊x⌋₊:ℝ)) atTop atTop:=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈ IccF 1 ⌊x^(1/2:ℝ)*(lnR x)^(-(A+10))⌋₊,(zEE x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(lnR x)^(-A):=by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (zEL (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply zEE8 hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:=eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def zPR (χ:zDC q):ℂ → ℂ:=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction
def zPL1 (χ:zDC q) (s:ℂ):ℂ:=
 -deriv (zPR χ) s/zPR χ s
lemma zPR1 (χ:zDC q):Differentiable ℂ (zPR χ):=by
 unfold zPR
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma zPR2 (χ:zDC q) {s:ℂ} (hs:1≤ s.re):
   zPR χ s≠0:=by
 unfold zPR
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma zPL2 (χ:zDC q) {s:ℂ} (hs:zPR χ s≠0):
   AnalyticAt ℂ (zPL1 χ) s:=by
 have h:= (zPR1 χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma zPL3 (χ:zDC q) {s:ℂ} (hs:1 < s.re):
   zPL1 χ s =
     LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):=by
 have hs1:s≠1:=by intro h; simp [h] at hs
 have hL:=DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ => χ (n:ZMod q))) s /
     LSeries (fun n:ℕ => χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:=DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:zDC q) (.inr hs1) hs.le
   simp [zPL1,zPR]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁,update_of_ne hs1]
   field_simp
   ring
 · simp [zPL1,zPR,hχ]
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def zDT (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ:=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma zDT1 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (hbound:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re):
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):=by
 have hp:(-(s+1)).re < -1:=by simp [neg_re,add_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulR_le (hbound t ht) (norm_nonneg _)
lemma zDT2 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0≤ D)
   (_hA:Measurable A) (hbound:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re):
   ‖zDT A u s‖≤ D*u^(-s.re)/s.re:=by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u,D*t^(-s.re-1):=by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp [neg_re,add_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:=by ring
     rw [he]
     exact mulR_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _=_:=by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma zDT3 {A:ℝ → ℂ} {u:ℝ} (hu:0≤ u) (s:ℂ):
   zDT A u s=mellin ((Ioi u).indicator A) (-s):=by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0=Ioi u:=Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold zDT
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma zDT4 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0≤ D)
   (hA:Measurable A) (hbound:∀ t,u < t → ‖A t‖≤ D) {s:ℂ} (hs:0 < s.re):
   DifferentiableAt ℂ (zDT A u) s:=by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:=hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤ D:=by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0):=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):=by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):=by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:=mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:zDT A u=fun z => mellin B (-z):=funext (zDT3 hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma zPS {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈ range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈ range N,f n‖≤ q:=by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _≤∑ n∈ range N,‖f n‖:=norm_sum_le _ _
       _≤∑ _n∈ range N,(1:ℝ):=sum_le_sum (fun n _ => hb n)
       _=N:=by simp
       _≤ q:=by exact_mod_cast hN.le
   · have he:=Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma zCS1 {χ:zDC q} (hχ:χ≠1):∑ n∈ range q,χ (n:ZMod q)=0:=by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:=he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):=by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:=hz
lemma zCS2 {χ:zDC q} (hχ:χ≠1) (N:ℕ):‖∑ n∈ Icc 1 N,χ (n:ZMod q)‖≤ q+1:=by
 have hr:=zPS (NeZero.pos q)
   (f:=fun n => χ (n:ZMod q)) (by intro n; simp)
   (zCS1 hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n∈ range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q))-χ 0‖:=by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n∈ Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:=norm_sub_le _ _
   _≤ q+1:=add_le_add hr (χ.norm_le_one _)
def zSD2 (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ:=
 (∑ n∈ Icc 1 ⌊t⌋₊,f n)-c*t
lemma zMS1 (f:ℕ → ℂ) (c:ℂ):
   Measurable (zSD2 f c):=by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n∈ Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def zRS3 (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ:=
 c+s*zDT (zSD2 f c) 1 s
lemma zRS4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D) {s:ℂ} (hs:0 < s.re):
   DifferentiableAt ℂ (zRS3 f c) s:=by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (zDT4 zero_lt_one hD (zMS1 f c) hb hs))
lemma zRS5 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,‖f n‖≤1) (hD:0≤ D)
   (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D) {s:ℂ} (hs:1 < s.re):
   zRS3 f c s=LSeries f s-c/(s-1):=by
 have hO:(fun n => ∑ k∈ Icc 1 n,‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):=by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n => ?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _≤∑ _k∈ Icc 1 n,(1:ℝ):=sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:=by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:=zDT1 zero_lt_one hD (zMS1 f c) hb
   (zero_lt_one.trans hs)
 have hi:=integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t):
     (∑ k∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     zSD2 f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):=by
   have ht0:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [zSD2]
   rw [sub_mul,mul_assoc c,ht1]
   ring
 have hs0:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):=by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = -(s-1):=by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [zRS3,zDT]
 field_simp [hs0]
 ring
lemma zSI4 {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ):
   ∑ k∈ Icc 0 N,f k=∑ k∈ Icc 1 N,f k:=by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma zWS1 {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤ N)
   {s:ℂ} (hs:0 < s.re):
   ∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈ Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):=by
 have hNR:(1:ℝ)≤ N:=by exact_mod_cast hN
 have hs0:s≠0:=Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈ Set.Icc 1 (N:ℝ)):
     HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:=by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):=by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)):=
   hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
 have ha:=sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ)=IccF 1 N:=by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ => (t:ℂ)^(-s)) t*∑ k∈ Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈ Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):=by
   rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,zSI4 hf]
   ring
 simp at ha
 rw [hint] at ha
 simp [zSI4 hf] at ha
 conv_lhs => rw [←he,sum_insert (by simp)]
 simp
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma zCS3 {N:ℝ} (hN:1≤ N) (s:ℂ):
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp
   have he:-s+1=1-s:=by ring
   rw [he]
   field_simp
lemma zRS6 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤ D) (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D)
   {N:ℕ} (hN:1≤ N) {s:ℂ} (hs:0 < s.re):
   zRS3 f c s=(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)) -
     zSD2 f c N*(N:ℂ)^(-s) +
     s*zDT (zSD2 f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
 have hNR:(1:ℝ)≤ N:=by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:=by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:=zDT1 zero_lt_one hD (zMS1 f c) hb hs
 have htail:=intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):=by
   intro t ht
   have ht0:(t:ℂ)≠0:=by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N:=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
 have hiA:IntervalIntegrable (fun t:ℝ => zSD2 f c t*(t:ℂ)^(-(s+1))) volume 1 N:=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈ Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,zSD2 f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):=by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [zSD2]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:=zWS1 hf hN hs
 rw [hint,←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):=by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:=zCS3 hNR s
 simp at hc
 dsimp [zRS3,zDT]
 rw [hab]
 simp [zSD2,floor_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma zSC3 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε≤ s.re) {N:ℕ} (_hN:1≤ N):
   ‖∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by
 have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)):=
   Real.summable_nat_rpow.mpr (by linarith)
 calc
   _≤∑ n∈ Icc 1 N,‖f n*(n:ℂ)^(-s)‖:=norm_sum_le _ _
   _≤∑ n∈ Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):=by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ)≤ n:=by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ)≤ N:=by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:=zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ)=((n:ℝ):ℂ):=by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):=by simpa using mulR_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _≤(n:ℝ)^(-1+ε):=rpow_le_rpow_of_exponent_le hn1 (by linarith)
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):=by rw [←rpow_add hn0]; congr 1; ring
       _≤_:=mulL_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _=(∑ n∈ Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):=by rw [sum_mul]
   _≤_:=mulR_le (hsumm.sum_le_tsum _ (fun n _ => rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma zNI {ε N:ℝ} (hε:0 < ε) (hN:1≤ N)
   {s:ℂ} (hs:1-ε≤ s.re):
   ‖∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤ N^ε/ε:=by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:=by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N,t^(-1+ε):=by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
   _=(N^ε-1)/ε:=by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1=ε:=by ring
     simp [he]
   _≤_:=divRight_le (by linarith) hε.le
lemma zRS7 {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ} (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤ D)
   (hb:∀ t,1≤ t → ‖zSD2 f c t‖≤ D)
   (hε:0 < ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤ N) {s:ℂ}
   (hs:1-ε≤ s.re) (hNs:D*(1+‖s‖)≤ N):
   ‖zRS3 f c s‖≤((∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):=by
 have hNR:(1:ℝ)≤ N:=by exact_mod_cast hN
 have hNP:=zero_lt_one.trans_le hNR
 have hs0:0 < s.re:=by linarith
 have hhalf:1/2≤ s.re:=by linarith
 have htail:=zDT2 hNP hD (zMS1 f c)
   (fun t ht => hb t (hNR.trans ht.le)) hs0
 have hboundary:‖zSD2 f c N*(N:ℂ)^(-s)‖≤ D*(N:ℝ)^(-s.re):=by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulR_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖zSD2 f c N*(N:ℂ)^(-s)‖ +
     ‖s*zDT (zSD2 f c) N s‖≤2*(N:ℝ)^ε:=by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):=by
     apply (div_le_iff₀ hs0).mpr
     have hn:=rpow_nonneg hNP.le (-s.re)
     nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:=by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith
   calc
     _≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):=by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulL_le (htail.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):=by
       have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):=by nlinarith
       nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _≤_:=by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:=by
   rw [norm_mul]
   exact (mulR_le hc (norm_nonneg _)).trans (by simpa using zNI hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):=rpow_le_rpow_of_exponent_le hNR (by linarith)
 rw [zRS6 hf0 hD (fun t ht => hb t ht.le) hN hs0]
 calc
   _ ≤ ‖∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖zSD2 f c N*(N:ℂ)^(-s)‖ +
       ‖s*zDT (zSD2 f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=by
     calc
       _ ≤ ‖(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s))-zSD2 f c N*(N:ℂ)^(-s) +
            s*zDT (zSD2 f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=norm_sub_le _ _
       _≤(‖(∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s))-zSD2 f c N*(N:ℂ)^(-s)‖ +
            ‖s*zDT (zSD2 f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:=add_le_add (norm_add_le _ _) le_rfl
       _≤_:=by
         have htri:=norm_sub_le (∑ n∈ Icc 1 N,f n*(n:ℂ)^(-s)) (zSD2 f c N*(N:ℂ)^(-s))
         linarith
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:=add_le_add (add_le_add (zSC3 hf hε hs hN) hsmall) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:=by linarith [divRight_le hp hε.le]
   _=_:=by ring
lemma zRS8 (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0=0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖zSD2 f c t‖≤ D) →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖zRS3 f c s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 let K₀:= (∑' n:ℕ,(n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:=by
   positivity
 refine ⟨K₀*2^(2*ε),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1≤ B:=by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:=le_ceil B
 have hN:1≤ N:=by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ)≤2*B:=by
   have:=Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   linarith
 have hcut:=zRS7 hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖)≤(N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
 calc
   _≤ K₀*(N:ℝ)^(2*ε):=hcut
   _≤ K₀*(2*B)^(2*ε):=mulL_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _=_:=by rw [mul_rpow (by norm_num) (by linarith:0≤ B)]; ring
def zPC18 (f:ℕ → ℂ) (n:ℕ):ℂ:=if n=0 then 0 else f n
lemma zPC19 (f:ℕ → ℂ):zPC18 f 0=0:=by simp [zPC18]
lemma zPC20 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ):
   ‖zPC18 f n‖≤1:=by
 by_cases hn:n=0 <;> simp [zPC18,hn,hf]
lemma zSP2 (f:ℕ → ℂ) (N:ℕ):
   ∑ n∈ Icc 1 N,zPC18 f n=∑ n∈ Icc 1 N,f n:=by
 apply sum_congr rfl
 intro n hn
 simp [zPC18,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma zLE (f:ℕ → ℂ) (s:ℂ):
   LSeries (zPC18 f) s=LSeries f s:=by
 apply LSeries_congr
 intro n hn
 simp [zPC18,hn]
lemma zDC1 {χ:zDC q} (hχ:χ≠1) (t:ℝ):
   ‖zSD2 (zPC18 (fun n => χ (n:ZMod q))) 0 t‖≤ q+1:=by
 simpa [zSD2,zSP2] using zCS2 hχ ⌊t⌋₊
lemma zDC2 (ht:1≤ t):
   ‖zSD2 (zPC18 (fun _ => 1)) 1 t‖≤1:=by
 simp [zSD2,zSP2,sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ)≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:=lt_floor_add_one t
 linarith
lemma zRS9 {χ:zDC q} (hχ:χ≠1) {s:ℂ} (hs:0 < s.re):
   zRS3 (zPC18 (fun n => χ (n:ZMod q))) 0 s=χ.LFunction s:=by
 let f:=zPC18 (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (zRS3 f 0) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (zRS4 (by positivity:(0:ℝ)≤ q+1)
     (fun t _ => zDC1 hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re}:=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:zRS3 f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [zRS5 (zPC20 (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ)≤ q+1) (fun t _ => zDC1 hχ t) hz]
   simp
   rw [zLE,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma zLU (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ≠1 →
     ∀ s:ℂ,1-ε≤ s.re →
     ‖χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=zRS8 hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:=h _ 0 (q+1) (zPC19 _) (zPC20 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => zDC1 hχ t) s hs
 rw [zRS9 hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma zRS10 (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0=0 → (∀ n,‖f n‖≤1) → ‖c‖≤1 → 0≤ D →
     (∀ t,1≤ t → ‖zSD2 f c t‖≤ D) →
     ∀ s:ℂ,1-ε/2≤ s.re →
     ‖deriv (zRS3 f c) s‖≤ K*((D+1)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=zRS8 hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:=by positivity
 have hre (z:ℂ) (hz:dist z s≤ε/2):1-ε≤ z.re:=by
   have hd:=re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (zRS3 f c) (ball s (ε/2)):=by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (zRS4 hD (fun t ht => hb t ht.le) (by
     have:=hre z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z∈ Metric.sphere s (ε/2)):
     ‖zRS3 f c z‖≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):=by
   have hdist:=Metric.mem_sphere.mp hz
   have hzR:=hre z hdist.le
   have hnorm:‖z‖+2≤2*(‖s‖+2):=by
     have:‖z‖≤ dist z s+‖s‖:=by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     nlinarith [norm_nonneg s]
   calc
     _≤ K*((D+1)*(‖z‖+2))^(2*ε):=h f c D hf0 hf hc hD hb z hzR
     _≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):=mulL_le
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _=_:=by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
open Finset
open Complex Filter Topology Finset
lemma zPS1 {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤ M)
   (hr:0 < r) (hz:0≤ z) (hzr:z < r)
   (hb:∀ n,|a n|≤ M/r^n) (N:ℕ):
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤ M*(z/r)^N/(1-z/r):=by
 have hρ:=div_nonneg hz hr.le
 have hρ1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:=by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):=mulR_le (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):=by rw [div_pow]; ring
     _=_:=by rw [pow_add]; ring
 have hn:=hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
 calc
   _ = ‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:=norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:=hn.tsum_le_tsum hbound hg
   _=_:=by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma zRL {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ} (hM:0≤ M) (hr:0 < r) (hz:1 < z) (hzr:z < r)
   (hb:∀ n,|a n|≤ M/r^n) (ha0:1-R≤ a 0)
   (ha:∀ n,-R≤ a n) (hN:1≤ N)
   (hvalue:(∑' n:ℕ,a n*z^n)≤ R/(z-1))
   (htail:M*(z/r)^N/(1-z/r)≤1/2):
   (z-1)/2≤ R*z^N:=by
 have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤ a n*z^n:=by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp [hn]
     nlinarith [mulR_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:=sum_le_sum (s:=range N) (fun n _ => heach n)
 have hzero:(∑ n∈ range N,if n=0 then 1 else (0:ℝ))=1:=by simp [show 0 < N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':=zPS1 hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):=by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith
 have hs:Summable (fun n:ℕ => a n*z^n):=by
   have hρ:0≤ z/r:=by positivity
   have hρ1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:=mulR_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _=_:=by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:=hs.sum_add_tsum_nat_add N
 have hm:1/2≤ R/(z-1)+R*(∑ n∈ range N,z^n):=by linarith
 have hgeom:=geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈ range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n∈ range N,z^n)*(z-1)=R*z^N:=by
   rw [mul_assoc R,hgeom]
   ring
 rw [hid] at hv
 linarith
def zST (H:ℂ → ℂ) (n:ℕ):ℝ:=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma zST1 {H:ℂ → ℂ} {r z:ℝ} (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r):
   HasSum (fun n => zST H n*z^n) (H ((2-z:ℝ):ℂ)).re:=by
 have hmem:((2-z:ℝ):ℂ)∈ ball (2:ℂ) r:=by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [zST]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):=by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:=by ring
 rw [hmul]
 simp [←Complex.ofReal_pow,mul_re]
lemma zST2 {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈ Metric.sphere 2 r,‖H s‖≤ M) (n:ℕ):
   |zST H n|≤ M/r^n:=by
 have hder:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:=Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:=by simp [norm_pow]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):=by gcongr
   _=_:=by field_simp
lemma zST3 (R:ℝ) (n:ℕ):
   zST (fun s:ℂ => (R:ℂ)/(s-1)) n=R:=by
 unfold zST
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ => (s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:=by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:=by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:=by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:=by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):=by ring
     _=_:=by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma zST4 {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ):
   zST (fun s => F s-G s) n=zST F n-zST G n:=by
 unfold zST
 have hd:=iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s => F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma zST5 {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ):
   0≤ zST (LSeries a) n:=by
 have h:=LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:=by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold zST
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):=by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma zLE1 {a:ℕ → ℂ} (ha:∀ n,0≤ a n)
   (ha1:1≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)):
   1≤(LSeries a 2).re:=by
 have hs:LSeriesSummable a 2:=LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:=hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1=a 1:=by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma zST6 {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ} (ha:∀ n,0≤ a n) (ha1:1≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)):
   1-R≤(H 2).re ∧ ∀ n,-R≤ zST H n:=by
 have hL:AnalyticAt ℂ (LSeries a) 2:=LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2:=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:=zLE1 ha ha1 hc
   simp [show (2:ℂ)-1=1 by norm_num,sub_re]
   linarith
 · intro n
   unfold zST
   rw [he.iteratedDeriv_eq]
   change -R≤ zST (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [zST4 hL hP,zST3]
   linarith [zST5 ha hc n]
lemma zRP2 {a:ℕ → ℝ} {R A Q z ε:ℝ} (hA:0≤ A) (hQ:2≤ Q) (hQA:12*A≤ Q)
   (hz:1 < z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (ha0:1-R≤ a 0) (ha:∀ n,-R≤ a n)
   (hv:(∑' n:ℕ,a n*z^n)≤ R/(z-1)):
   ((z-1)/(2*z))*Q^(-ε)≤ R:=by
 have hQ0:0 < Q:=by linarith
 have hQ1:1≤ Q:=by linarith
 have hlogQ:0 < lnR Q:=log_posR (by linarith)
 have hz0:0 < z:=by linarith
 have hlogz:0 < lnR z:=log_posR hz
 let N:ℕ:= ⌈60*lnR Q⌉₊
 have hNlo:60*lnR Q≤(N:ℝ):=le_ceil _
 have hNhi:(N:ℝ) < 60*lnR Q+1:=Nat.ceil_lt_add_one (by positivity)
 have hN:1≤ N:=by
   have:0 < (N:ℝ):=lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤ z/(3/2):=by positivity
 have hρ1:z/(3/2)≤5/6:=by linarith
 have hlogρ:lnR (5/6:ℝ) ≤ -(1/6:ℝ):=by
   have:=Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 5/6)
   linarith
 have hdecay:(z/(3/2))^N≤ Q^(-10:ℝ):=by
   calc
     _≤(5/6:ℝ)^N:=pow_le_pow_left₀ hρ hρ1 N
     _=Real.exp (lnR (5/6:ℝ)*(N:ℝ)):=by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ) < 5/6)]
     _≤ Real.exp (lnR Q*(-10)):=by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ)≤ N:=cast_nonneg N
       nlinarith [mulR_le hlogρ hN0]
     _=_:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:=by
   have hden:0 < 1-z/(3/2):=by linarith
   have hpow:Q^4*Q^(-10:ℝ)≤ Q⁻¹:=by
     calc
       _=Q^(-6:ℝ):=by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _≤ Q^(-1:ℝ):=rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _=Q⁻¹:=Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤ A/Q:=by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):=mulL_le hdecay (by positivity)
       _≤ A*Q⁻¹:=by rw [mul_assoc]; exact mulL_le hpow hA
       _=_:=by rw [div_eq_mul_inv]
   have hAQ:A/Q≤1/12:= (div_le_iff₀ hQ0).mpr (by linarith)
   apply (div_le_iff₀ hden).mpr
   nlinarith
 have hres:=zRL (by positivity:(0:ℝ)≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb ha0 ha hN hv htail
 have hzpow:z^N≤ z*Q^ε:=by
   have hlogz':60*lnR z≤ε:=by
     have:=Real.log_le_sub_one_of_pos hz0
     linarith
   calc
     _=Real.exp (lnR z*(N:ℝ)):=by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _≤ Real.exp (lnR z+(lnR Q)*ε):=by
       apply exp_le_exp.mpr
       have h1:=mulL_le hNhi.le hlogz.le
       have h2:=mulL_le hlogz' hlogQ.le
       nlinarith
     _=_:=by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0≤ R:=by
   by_contra! h
   have:=mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def zZR:ℂ → ℂ:=
 zRS3 (zPC18 (fun _ => 1)) 1
lemma zZR1 (hs:0 < s.re):
   DifferentiableAt ℂ zZR s:=
 zRS4 zero_le_one (fun _ ht => zDC2 ht.le) hs
lemma zZR2 (hs:1 < s.re):
   zZR s=riemannZeta s-1/(s-1):=by
 rw [zZR,zRS5 (zPC20 (by simp))
   zero_le_one (fun _ ht => zDC2 ht.le) hs,zLE]
 rw [show (fun _:ℕ => (1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma zPR3 (hs:0 < s.re):
   LFunctionTrivChar₁ 1 s=(s-1)*zZR s+1:=by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re}:=
   fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*zZR s+1) {s:ℂ | 0 < s.re}:=by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (zZR1 hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ => (s-1)*zZR s+1:=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have hz1:z≠1:=by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     zZR2 hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma zZR3 (hs:0 < s.re) (hs1:s≠1):
   zZR s=riemannZeta s-1/(s-1):=by
 have h:=zPR3 hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:=sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma zRS11 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤ D)
   (hb:∀ t,1 < t → ‖zSD2 f c t‖≤ D) {s:ℂ} (hs:0 < s.re):
   ‖zRS3 f c s‖ ≤ ‖c‖+‖s‖*D/s.re:=by
 have h:=zDT2 zero_lt_one hD (zMS1 f c) hb hs
 simp at h
 calc
   _ ≤ ‖c‖+‖s*zDT (zSD2 f c) 1 s‖:=norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):=by rw [norm_mul]; gcongr
   _=_:=by ring
lemma zCB1 (hs:s∈ closedBall 2 (7/4:ℝ)):
   (1/4:ℝ)≤ s.re ∧ ‖s‖≤4:=by
 have hd:=mem_closedBall.mp hs
 have hr:=re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖≤ dist s 2+‖(2:ℂ)‖:=by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma zZR4 (hs:s∈ closedBall 2 (7/4:ℝ)):
   ‖zZR s‖≤17:=by
 obtain ⟨hre,hnorm⟩:=zCB1 hs
 have hp:0 < s.re:=by linarith
 have h:=zRS11 zero_le_one (fun _ ht => zDC2 ht.le) hp
 change ‖zZR s‖≤_ at h
 norm_num at h
 have hq:‖s‖/s.re≤16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma zLU1 {χ:zDC q} (hχ:χ≠1) {s:ℂ} (hs:s∈ closedBall 2 (7/4:ℝ)):
   ‖χ.LFunction s‖≤16*((q:ℝ)+1):=by
 obtain ⟨hre,hnorm⟩:=zCB1 hs
 have hp:0 < s.re:=by linarith
 have hb:=zRS11 (by positivity:(0:ℝ)≤ q+1)
   (fun t _ => zDC1 hχ t) hp
 rw [zRS9 hχ hp] at hb
 simp at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [cast_nonneg (α:=ℝ) q]
def zRZ (P:ℂ → ℂ) (s:ℂ):ℂ:=
 zZR s*P s+dslope P 1 s
lemma zRZ1 {P:ℂ → ℂ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}):
   DifferentiableOn ℂ (zRZ P) {s:ℂ | 0 < s.re}:=by
 have hs:{s:ℂ | 0 < s.re}∈𝓝 (1:ℂ):=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ zZR {s:ℂ | 0 < s.re}:=
   fun s hs => (zZR1 hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma zRZ2 {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s≠1):
   zRZ P s=riemannZeta s*P s-P 1/(s-1):=by
 rw [zRZ,zZR3 hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma zRZ3 {P:ℂ → ℂ} {B:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0≤ B)
   (hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B):
   DiffContOnCl ℂ (zRZ P) (ball 2 (3/2:ℝ)) ∧
     ∀ s∈ closedBall (2:ℂ) (3/2:ℝ),‖zRZ P s‖≤21*B:=by
 have hsRe (s:ℂ) (hs:s∈ closedBall 2 (7/4:ℝ)):0 < s.re:=by
   have:= (zCB1 hs).1
   linarith
 have hder (s:ℂ) (hs:s∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖≤4*B:=by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):=by
     intro z hz
     have hdist:=dist_triangle z s (2:ℂ)
     have hz':=mem_closedBall.mp hz
     have hs':=mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):=by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ)≠0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:=Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ)∈ closedBall (2:ℂ) (3/2:ℝ):=by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖≤4*B:=by
   by_cases hs1:s=1
   · subst s
     simpa only [dslope_same] using hder 1 hone
   · rw [dslope_of_ne P hs1,slope_def_field,norm_div]
     have hd:= (convex_closedBall (2:ℂ) (3/2:ℝ)).norm_image_sub_le_of_norm_deriv_le
       (fun z hz => (hP z (hsRe z (closedBall_subset_closedBall (by norm_num) hz))).differentiableAt
         ((continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds
           (hsRe z (closedBall_subset_closedBall (by norm_num) hz)))) hder hone hs
     exact (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))).mpr hd
 constructor
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ (by norm_num:(3/2:ℝ)≠0)]
   exact (zRZ1 hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':=closedBall_subset_closedBall (by norm_num:(3/2:ℝ)≤7/4) hs
   calc
     _ ≤ ‖zZR s*P s‖+‖dslope P 1 s‖:=norm_add_le _ _
     _≤17*B+4*B:=by rw [norm_mul]; gcongr; exact zZR4 hs'; exact hb s hs'; exact hdslope s hs
     _=_:=by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def zPP3 (p:ℕ) (f g:ArithmeticFunction ℂ):Prop:=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma zPP3.refl (p:ℕ) (f:ArithmeticFunction ℂ):zPP3 p f f:=fun _ => rfl
lemma zPP3.mul (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:zPP3 p f f') (hg:zPP3 p g g'):zPP3 p (f*g) (f'*g'):=by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma zPP4 (hp:p.Prime) (k:ℕ):
   (arithZeta:ArithmeticFunction ℂ) (p^k)=1:=by
 simp [hp.ne_zero]
lemma zPP5 (hp:p.Prime) (k:ℕ):
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:=by
 cases k with
 | zero => simp
 | succ k =>
   simp [hp.ne_one]
lemma zPP6 {q p:ℕ} (χ:zDC q) (hp:p.Prime) (k:ℕ):
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:=by
 simp [toArithmeticFunction,hp.ne_zero]
lemma zAC10 {f g:ArithmeticFunction ℂ} (hf:∀ n,0≤ f n) (hg:∀ n,0≤ g n) (n:ℕ):0≤(f*g) n:=by
 rw [mul_apply]
 exact sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
def zBC1 {q r:ℕ} (χ:zDC q) (ψ:zDC r):ArithmeticFunction ℂ:=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma zBC2 {q r:ℕ} (χ:zDC q) (ψ:zDC r):
   (zBC1 χ ψ).IsMultiplicative:=by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma zBC3 {q r:ℕ}
   (χ:zDC q) (ψ:zDC r):
   zBC1 χ ψ=zBC1 ψ χ:=by
 unfold zBC1
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma zBP1 {q r p:ℕ}
   (χ:zDC q) (ψ:zDC r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0):
   zPP3 p (zBC1 χ ψ) ψ.zetaMul:=by
 have hf:zPP3 p (toArithmeticFunction (χ ·)) 1:=by
   intro k
   rw [zPP6 χ hp,hχ,zPP5 hp]
 have hh:zPP3 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:=by
   intro k
   rw [pmul_apply,zPP6 χ hp,zPP6 ψ hp,
     hχ,←mul_pow,zero_mul,zPP5 hp]
 have h:= ((zPP3.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (zPP3.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,zBC1,zetaMul] using h
lemma zBP2 {q r p:ℕ}
   (χ:zDC q) (ψ:zDC r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1):
   zPP3 p (zBC1 χ ψ) (ψ.zetaMul*ψ.zetaMul):=by
 have hf:zPP3 p (toArithmeticFunction (χ ·)) arithZeta:=by
   intro k
   rw [zPP6 χ hp,hχ,one_pow,zPP4 hp]
 have hh:zPP3 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):=by
   intro k
   rw [pmul_apply,zPP6 χ hp,hχ,one_pow,one_mul]
 have h:= ((zPP3.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (zPP3.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,zBC1] using h
lemma zBP3 {q r p:ℕ}
   (χ:zDC q) (ψ:zDC r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1):
   zPP3 p (zBC1 χ ψ) (χ.zetaMul*χ.zetaMul):=by
 have hg:zPP3 p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):=by
   intro k
   rw [zPP6 ψ hp,zPP6 χ hp,hχ,hψ]
 have hh:zPP3 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:=by
   intro k
   rw [pmul_apply,zPP6 χ hp,zPP6 ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,zPP4 hp]
 have h:= ((zPP3.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (zPP3.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta=χ.zetaMul*χ.zetaMul:=by
   unfold zetaMul
   ring
 simpa only [he,zBC1] using h
lemma zBC4 {q r:ℕ} {χ:zDC q}
   {ψ:zDC r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ):
   0≤ zBC1 χ ψ n:=by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤ zBC1 χ ψ (p^k):=by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [zBP1 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [zBP2 χ ψ hp h1 k]
     exact zAC10 (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [zBC3 χ ψ,zBP1 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [zBC3 χ ψ,zBP2 ψ χ hp h1 k]
       exact zAC10 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [zBP3 χ ψ hp hm hm' k]
       exact zAC10 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(zBC2 χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     prod_nonneg (fun p hp' => hp p (prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma zQC {q:ℕ} {χ:zDC q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:=by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma zRS12 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤ D)
   (hb:∀ t,1<t → ‖zSD2 f c t‖≤ D) {x:ℝ} (hx:0<x):
   (zRS3 f c x).im=0:=by
 have hi:=zDT1 zero_lt_one hD (zMS1 f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(zDT (zSD2 f c) 1 x).im=0:=by
   unfold zDT
   change RCLike.im (∫ t in Ioi (1:ℝ),zSD2 f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:=by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤ t)]
     rfl
   change (zSD2 f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(zSD2 f c t).im=0:=by simp [zSD2,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [zRS3,mul_im,hc,he]
lemma zQL {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:=by
 rw [←zRS9 hχ hx]
 apply zRS12 _ (by simp) (by positivity:(0:ℝ)≤ q+1)
   (fun t _ => zDC1 hχ t) hx
 intro n
 simp only [zPC18]
 split_ifs <;> simp [zQC hχ2]
lemma zLE2 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:=by
 apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma zLE3 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s=χ.LFunction s:=by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma zLE4 (hs:1<s.re):
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:=by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma zLE5 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:=by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:=by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (zLE2 χ hs),zLE3 χ hs,zLE4 hs]
open scoped ComplexOrder in
lemma zQL1 {χ:zDC q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x):
   0<(χ.LFunction x).re:=by
 have hp:=LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [zLE5 χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma zQL2 {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:=by
 have hc:=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:=by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds:
     Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (zQL1 hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using zQL hχ hχ2 (x:=1) zero_lt_one
lemma zQL3 {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x∈ Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:=by
 by_contra! hn
 have hc:=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:=intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ)∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(zQL2 hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using zQL hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def zPC21 {q r:ℕ} (χ:zDC q)
   (ψ:zDC r):zDC (q*r):=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma zCL {q m:ℕ} (χ:zDC q) (hqm:q∣ m)
   {n:ℕ} (hn:n.Coprime m):
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):=by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma zPC22 {q r n:ℕ} (χ:zDC q)
   (ψ:zDC r):zPC21 χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):=by
 by_cases hn:n.Coprime (q*r)
 · simp only [zPC21,MulChar.mul_apply,zCL _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:=fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma zPC23 {q r:ℕ} {χ:zDC q} {ψ:zDC r} (hχ:χ^2=1) (hψ:ψ^2=1):
   (zPC21 χ ψ)^2=1:=by
 simp [zPC21,mul_pow,←map_pow,hχ,hψ]
lemma zPC24 [NeZero r] {χ:zDC q} {ψ:zDC r} (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠ r):
   zPC21 χ ψ≠1:=by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:=by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):=by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):=by rw [mul_assoc,←pow_two,h2,mul_one]
     _=_:=by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:=congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma zPC25 {q r:ℕ} (χ:zDC q)
   (ψ:zDC r):
   toArithmeticFunction (zPC21 χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):=by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,zPC22]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma zZP {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ} (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤ B) (hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),‖P s‖≤ B)
   (hA:0≤ A) (hQ:2≤ Q) (hQA:12*A≤ Q) (hBQ:21*B≤ A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n,0≤ a n) (ha1:1≤ a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ,1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0):
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:=by
 let H:=zRZ P
 have hR:P 1=((P 1).re:ℂ):=by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:=zRZ3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):=by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:=by intro h; simp [h] at hs
   rw [show H s=zRZ P s from rfl,zRZ2 (by linarith) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):=haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:=zST6 ha ha1 hac he
 have hz:1<2-β:=by linarith
 have hz0:0<2-β:=by linarith
 have hzr:2-β<(3/2:ℝ):=by linarith
 have hv:(∑' n:ℕ,zST H n*(2-β)^n)≤(P 1).re/((2-β)-1):=by
   rw [(zST1 hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:=by linarith
   have hβne:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   rw [zRZ2 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):=by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|zST H n|≤(A*Q^4)/(3/2)^n:=by
   apply (zST2 (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:=zRP2 (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
   (by simpa [zST] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma zZR5 {β:ℝ} (hβ:99/100≤β) (hβ1:β<1):
   (riemannZeta β).re<0:=by
 have hβ0:0<β:=by linarith
 have hβne:(β:ℂ)≠1:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hmem:(β:ℂ)∈ closedBall 2 (7/4:ℝ):=by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:= (re_le_norm (zZR β)).trans (zZR4 hmem)
 rw [zZR3 hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma zLE6 (hs:1<s.re):
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:=by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma zBC5 [NeZero r] (χ:zDC q) (ψ:zDC r) {s:ℂ} (hs:1<s.re):
   LSeriesSummable (zBC1 χ ψ) s:=by
 rw [zBC1,←zPC25]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (zLE6 hs) (zLE2 χ hs))
     (zLE2 ψ hs)) (zLE2 (zPC21 χ ψ) hs)
lemma zLE7 [NeZero r] (χ:zDC q) (ψ:zDC r) {s:ℂ} (hs:1<s.re):
   LSeries (zBC1 χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(zPC21 χ ψ).LFunction s):=by
 have hz:=zLE6 hs
 have hχ:=zLE2 χ hs
 have hψ:=zLE2 ψ hs
 have hp:=zLE2 (zPC21 χ ψ) hs
 rw [zBC1,←zPC25,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,zLE4 hs,
   zLE3 χ hs,zLE3 ψ hs,
   zLE3 (zPC21 χ ψ) hs]
 ring
lemma zQR {χ:zDC q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤ q+1) (hz:∀ x∈ Set.Icc β 1,χ.LFunction x≠0):
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 have hQ:(2:ℝ)≤ q+1:=by linarith
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:=le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:=by
   rw [mul_re,zQL hχ hχ2 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (zZR5 hβ hβ1).le
     (zQL3 hχ hχ2 (by linarith) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply zZP (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs => zLU1 hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp [χ.isMultiplicative_zetaMul.map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
   (fun s hs => zLE5 χ hs) hv
   (by simpa using zQL hχ hχ2 (x:=1) zero_lt_one)
lemma zBN [NeZero r] {χ:zDC q} {ψ:zDC r} (hχ:χ≠1) (hψ:ψ≠1) (hp:zPC21 χ ψ≠1)
   {s:ℂ} (hs:s∈ closedBall 2 (7/4:ℝ)):
   ‖χ.LFunction s*ψ.LFunction s*(zPC21 χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:=by
 have hq0:(0:ℝ)≤ q:=cast_nonneg q
 have hr0:(0:ℝ)≤ r:=cast_nonneg r
 have hp':=zLU1 hp hs
 simp at hp'
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):=by
     simp only [norm_mul]
     gcongr
     · exact zLU1 hχ hs
     · exact zLU1 hψ hs
   _≤_:=by nlinarith [mul_nonneg hq0 hr0]
lemma zBR [NeZero r] {χ:zDC q} {ψ:zDC r} (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:zPC21 ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤ q+1) (hq1:(2:ℝ)≤ q+1)
   (hz:ψ.LFunction β=0):
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(zPC21 ψ χ).LFunction 1‖:=by
 let P:=fun s => ψ.LFunction s*χ.LFunction s*(zPC21 ψ χ).LFunction s
 have hd:Differentiable ℂ P:=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4:=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:=fun s hs => zBN hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:=by simpa using zQL hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:=by simpa using zQL hχ hχ2 (x:=1) zero_lt_one
 have hip:((zPC21 ψ χ).LFunction 1).im=0:=by
   simpa using zQL hp (zPC23 hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:=by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:=zZP (P:=P) (a:=zBC1 ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by nlinarith [mulL_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (zBC4 hψ2 hχ2)
   (by simp [(zBC2 ψ χ).map_one])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => zBC5 ψ χ hs))
   (fun s hs => zLE7 ψ χ hs) (by simp [P,hz]) hreal
 have:=hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma zQS (hε:0<ε) (hε1:ε≤1):
   ∃ c Q₀:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 classical
 let β₀:ℝ:=1-ε/240
 have hβ₀:99/100≤β₀:=by dsimp [β₀]; linarith
 have hβ₀1:β₀<1:=by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ,∃ ψ:zDC (r+1),
     ψ.IsPrimitive∧ψ≠1∧ψ^2=1 ∧ ∃ β∈ Set.Icc β₀ 1,ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:=hex
   have hβ1:β<1:=lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:=hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:=by dsimp [β₀] at hβI; linarith [hβI.1]
   obtain ⟨K,hK,hgrowth⟩:=zLU (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:=3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:=by dsimp [D]; positivity
   have hU:0<U:=by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:=div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤ q+1:=by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤ r:=cast_nonneg r; linarith
   have hqr:r+1≠ q:=by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:zPC21 ψ χ≠1:=
     zPC24 hψprim hχprim hχ2 hqr
   have hl:=zBR hχ hχ2 hψ hψ2 hp
     (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:=hgrowth ((r+1)*q) (zPC21 ψ χ) hp 1 (by simp; linarith)
   have hQ0:0<(q:ℝ)+1:=by positivity
   have he:2*(ε/4)=ε/2:=by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):=by push_cast; nlinarith [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(zPC21 ψ χ).LFunction 1‖≤ K*D^(ε/2)*((q:ℝ)+1)^(ε/2):=by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2)≤ K*(D*((q:ℝ)+1))^(ε/2):=by
         apply mulL_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _=_:=by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(zPC21 ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:=by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):=by gcongr
       _=_:=by dsimp [U]; ring
   have hlow:=hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):=rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):=by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):=by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):=by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply zQR hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma zFP {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈ S,0<f i):∃ c:ℝ,0<c ∧ ∀ i∈ S,c≤ f i:=by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:=ih (fun i hi => hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma zLU2 (N:ℕ):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     q≤ N → χ≠1 → c≤‖χ.LFunction 1‖:=by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:=ih
   obtain ⟨d,hd,hdb⟩:=zFP
     ((univF:Finset (zDC (N+1))).filter (·≠1))
     (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma zQS1 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:=by
 obtain ⟨c,Q₀,hc,hcb⟩:=zQS hε hε1
 obtain ⟨d,hd,hdb⟩:=zLU2 ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulR_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:=by
     have:=le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):=by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:=Real.rpow_le_one_of_one_le_of_nonpos (by have:=cast_nonneg (α:=ℝ) q; linarith) (by linarith)
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma zPS2 {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤ D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈ range q,f n=0)
   (hb:∀ n,‖f n‖≤ D) (N:ℕ):‖∑ n∈ range N,f n‖≤ q*D:=by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈ range N,‖f n‖:=norm_sum_le _ _
       _≤∑ _n∈ range N,D:=sum_le_sum (fun n _ => hb n)
       _=N*D:=by simp
       _≤ q*D:=mulR_le (by exact_mod_cast hN.le) hD
   · have he:=Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def zCM3 {q:ℕ} (χ:zDC q):ℂ:=
 (∑ n∈ range q,χ (n:ZMod q))/(q:ℂ)
lemma zCM4 (χ:zDC q):
   ‖zCM3 χ‖≤1:=by
 rw [zCM3,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈ range q,‖χ (n:ZMod q)‖:=norm_sum_le _ _
   _≤∑ _n∈ range q,(1:ℝ):=sum_le_sum (fun n _ => χ.norm_le_one _)
   _=q:=by simp
lemma zCM5 {χ:zDC q} (hχ:χ≠1):
   zCM3 χ=0:=by simp [zCM3,zCS1 hχ]
lemma zDC3 (χ:zDC q)
   {t:ℝ} (ht:1≤ t):
   ‖zSD2 (zPC18 (fun n => χ (n:ZMod q))) (zCM3 χ) t‖≤2*q+3:=by
 let c:=zCM3 χ
 have hc:=zCM4 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈ range q,(χ (n:ZMod q)-c)=0:=by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,zCM3]
   have hq:(q:ℂ)≠0:=by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:=zPS2 (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈ Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):=by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have ht0:0≤ t:=by linarith
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:=by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:=lt_floor_add_one t
   linarith
 have heq:zSD2 (zPC18 (fun n => χ (n:ZMod q))) c t =
     (∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):=by
   rw [he]
   simp only [zSD2,zSP2,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _ ≤ ‖∑ n∈ range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖:=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:=by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _=_:=by ring
lemma zLU3 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   χ.LFunction s=zRS3 (zPC18 (fun n => χ (n:ZMod q))) (zCM3 χ) s+
     zCM3 χ/(s-1):=by
 rw [zRS5 (zPC20 (fun n => χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht => zDC3 χ ht.le) hs,
   sub_add_cancel,zLE,←χ.LFunction_eq_LSeries hs]
lemma zLU4 (hε:0<ε) (hε1:ε≤1/2):
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ≠1 →
     ∀ s:ℂ,1-ε/2≤ s.re → ‖deriv χ.LFunction s‖≤ K*((q+2)*(‖s‖+2))^(2*ε):=by
 obtain ⟨K,hK,h⟩:=zRS10 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:zRS3 (zPC18 (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
   exact zRS9 hχ hz
 rw [←he.deriv_eq]
 have hb:=h _ 0 (q+1) (zPC19 _) (zPC20 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => zDC1 hχ t) s hs
 convert hb using 1
 congr 3
 ring
def zCR {q:ℕ} (χ:zDC q):ℂ → ℂ:=
 zRS3 (zPC18 (fun n => χ (n:ZMod q))) (zCM3 χ)
lemma zCL1 (hε:0<ε) (hε1:ε≤1/2):
   ∃ K:ℝ,1≤ K ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q) (t:ℝ),
     (∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖zCR χ s‖≤ K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤ K*((q+2)*(|t|+2))^(2*ε)):=by
 obtain ⟨K₀,hK₀,h₀⟩:=zRS8 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=zLU4 hε hε1
 let K:=1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤ K₀*8^(2*ε):=by positivity
 have hp₁:0≤ K₁*4^(2*ε):=by positivity
 have hK:1≤ K:=by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤ q:=cast_nonneg q
 have ht:0≤|t|:=abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):=by positivity
 have he:0≤2*ε:=by positivity
 constructor
 · intro s hs hn
   have hb:=h₀ _ (zCM3 χ) (2*q+3) (zPC19 _)
     (zPC20 (fun n => χ.norm_le_one _)) (zCM4 χ)
     (by positivity) (fun t ht => zDC3 χ ht) s (by linarith)
   change ‖zCR χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):=hb
     _≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       mulL_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _=(K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:=h₁ q χ hχ s (by linarith)
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):=by
     nlinarith [mul_nonneg (show (0:ℝ)≤ q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _≤ K₁*((q+2)*(‖s‖+2))^(2*ε):=hb
     _≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε):=
       mulL_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _=(K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):=by rw [mul_rpow (by norm_num) hp]; ring
     _≤_:=by gcongr; dsimp [K]; linarith
lemma zLG {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)):
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:= {s:ℂ | 1≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma zTF {a D E:ℝ} (ha:0≤ a) (hD:1≤ D) (hE:1≤ E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E):
   1/(256*D^6*E)≤ a:=by
 have hD0:0<D:=by linarith
 have hE0:0<E:=by linarith
 let δ:=1/(256*D^7*E)
 have hδ:0<δ:=by dsimp [δ]; positivity
 have hδ1:δ≤1:=by
   have hp:(1:ℝ)≤ D^7:=one_le_pow₀ hD
   have hp':(1:ℝ)≤ D^7*E:=one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:=by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:=by linarith
 have hh:=h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:=by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:=by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma zLS {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|):
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):=by
 have h:=Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp [add_re,mul_re,I_re,I_im,add_im,mul_im]
 at h
 rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [abs_nonneg t]
lemma zLU5 (χ:zDC q)
   {s:ℂ} (hs:1<s.re):
   ‖χ.LFunction s‖≤‖zCR χ s‖+1/‖s-1‖:=by
 rw [zLU3 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [zCR]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (zCM4 χ) (norm_nonneg _)
lemma zCR1 {χ:zDC q} (hχ:χ≠1) {s:ℂ} (hs:0<s.re):zCR χ s=χ.LFunction s:=by
 rw [zCR,zCM5 hχ,zRS9 hχ hs]
lemma zNL1 {χ:zDC q} (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:zDC q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖):
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 have hhc:0<K+K/c:=by positivity
 have hKP:=one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
   simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):=by norm_num; linarith [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤ c/(2*K*P^2)
 · have hdiff:=zLG (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:=by
     simp
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤ c/(2*P):=by
     calc
       _≤ K*P*|t|:=hdiff
       _≤ K*P*(c/(2*K*P^2)):=mulL_le hsmall.2 (by positivity)
       _=_:=by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:=by
     have htri:=norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):=by ring
     have hsi':=hsi hsmall.1
     rw [he] at hsi'
     linarith
   have hP8:P≤ P^8:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _≤(c/2)/P^8:=divRight_le (min_le_left _ _) (by positivity)
     _≤(c/2)/P:=divLeft_le (by positivity) hP0 hP8
     _=c/(2*P):=by ring
     _≤_:=hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:=by
     apply zTF (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:=by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:=by simp
     have hnδ:=zLS hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         zLS hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:=by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using zLS hδ.le hδ1 (t:=t) (u:=0) (by simp)
       have hreg:=hr (1:zDC q) (1+δ) (by simp; linarith) hn
       have hp:=zLU5 (1:zDC q)
         (s:=1+δ) (by simp; linarith)
       have hden:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:=mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       nlinarith
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:=by
       have hl:=zLG (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:=norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:=by
       by_cases hχ2:χ^2=1
       · have ht:=lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:=zLU5 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:=by
           have h:=abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤ K*P^2/c:=by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         have hP2:P≤ P^2:=by nlinarith
         have h:=hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c≤ K*P^2+K*P^2/c:=add_le_add (mulL_le hP2 hK0.le) le_rfl
           _=_:=by ring
       · have hreg:=hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         rw [zCR1 hχ2 (by rw [hrδ2]; linarith)] at hreg
         have hP2:P≤ P^2:=by nlinarith
         exact hreg.trans (by nlinarith [mulL_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _≤(1/(256*K^6*(K+K/c)))/P^8:=divRight_le (min_le_right _ _) (by positivity)
     _=1/(256*(K*P)^6*((K+K/c)*P^2)):=by field_simp
     _≤_:=hLo
lemma zNL2 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:=by
 obtain ⟨K,hK,hgrowth⟩:=zCL1 (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:=zQS1 (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:=min c₀ 1
 have hc:0<c:=lt_min hc₀ zero_lt_one
 have hc1:c≤1:=min_le_right _ _
 let d:=min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:=by linarith
 have hd:0<d:=by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/8)
 have hX:1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:=by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:=by
   intro hχ2
   have hq:(q:ℝ)+1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P=c*X^(-(ε/8)):=by rw [rpow_neg hX0.le]; rfl
     _≤ c₀*((q:ℝ)+1)^(-(ε/8)):=by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
         (rpow_nonneg hX0.le _) hc₀.le
     _≤_:=hsiegel q χ hχp hχ hχ2
 have hh:=zNL1 hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:=by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma zCI1 (χ:zDC q)
   {t K P δ:ℝ} (hK:1≤ K) (hP:1≤ P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:zDC q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P):
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
 have hKP:1≤ K*P:=one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:=by linarith
 have hb (ψ:zDC q) (u:ℝ) (hu:|u|≤2*|t|):
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:=by
   have hp:=zLU5 ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:=by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have hreg:=hr ψ (1+δ+I*u) (by simp; linarith) (zLS hδ.le hδ1 hu)
   have hfrac:=divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:=mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:=by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:=by simpa using hb (1:zDC q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:=by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):=hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:=by convert hu using 1 <;> ring
 have hv:=le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:=by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma zNS1 {χ:zDC q} (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤ K) (hP:1≤ P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:zDC q,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤ K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖):
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 by_cases hnear:δ≤ c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:=zLS hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hdif:=zLG (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤ c/(2*P):=by
     apply hdif.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=mulL_le hnear (by positivity)
       _=_:=by field_simp
   have htri:=norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤ K^2:=one_le_pow₀ hK
   nlinarith [mulL_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (zCI1 χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤δ/(2*K*P):=divRight_le (le_of_not_ge hnear) (by positivity)
lemma zNS2 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zCL1 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=zNL2 (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:=by
   have hh:=hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:=zNS1 hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:=by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma zZR6 (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,1≤ K ∧ ∀ s:ℂ,1-ε/2≤ s.re →
     ‖zZR s‖≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv zZR s‖≤ K*(‖s‖+2)^(2*ε):=by
 obtain ⟨K₀,hK₀,h₀⟩:=zRS8 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=zRS10 hε hε1
 let K:=1+(K₀+K₁)*2^(2*ε)
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:=h₀ _ 1 1 (zPC19 _) (zPC20 (by simp))
   (by simp) zero_le_one (fun t ht => zDC2 ht) s (by linarith)
 have hb₁:=h₁ _ 1 1 (zPC19 _) (zPC20 (by simp))
   (by simp) zero_le_one (fun t ht => zDC2 ht) s hs
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₀*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε)≤ K:=by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _=(K₁*2^(2*ε))*(‖s‖+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
lemma zZD (hs:0 < s.re) (hs1:s≠1):
   deriv riemannZeta s=deriv zZR s-1/(s-1)^2:=by
 have he:riemannZeta =ᶠ[𝓝 s] fun z => zZR z+1/(z-1):=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [zZR3 hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (zZR1 hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma zHG {f:ℂ → ℂ} {t D:ℝ} (hf:∀ s:ℂ,1≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤ D)
   {z w:ℂ} (hz:1≤ z.re) (hw:1≤ w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)):
   ‖f z-f w‖≤ D*‖z-w‖:=by
 let S:= ({s:ℂ | 1≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:=convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,hzt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:=hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma zZH (hε:0 < ε) (hε1:ε≤1/2):
   ∃ K:ℝ,1≤ K ∧ ∀ t:ℝ,1 ≤ |t| →
     (∀ ψ:zDC 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖zCR ψ s‖≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) →
       ‖deriv riemannZeta s‖≤ K*(|t|+2)^(2*ε)):=by
 obtain ⟨K₀,hK₀,h₀⟩:=zCL1 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:=zZR6 hε hε1
 let K:=K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:=by linarith
 have hK₁':0 < K₁:=by linarith
 have hK:1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity,show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1≤(|t|+2)^(2*ε):=one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε)≤ K:=by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulR_le hc (by positivity:0≤(|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:=by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have hden:1 ≤ ‖s-1‖:=by
     have h:=abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖≤1:=by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [zZD (by linarith) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:=rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0≤2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1≤ K:=by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _≤ K₁*(‖s‖+2)^(2*ε)+1:=add_le_add hd hfrac
     _≤(K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):=by nlinarith
     _=(K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):=by ring
     _≤_:=mulR_le hc (by positivity)
lemma zZH1 (ht:1 ≤ |t|) (hK:1≤ K) (hP:1≤ P)
   (hr:∀ ψ:zDC 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P):
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:=by
 have hK0:0 < K:=by linarith
 have hP0:0 < P:=by linarith
 have hKP:=one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:=by
   apply zTF (norm_nonneg _) hKP (by linarith)
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:=zLS hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖≤2*(K*P)/δ:=by
     have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):=by simpa using zLS hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:=hr 1 (1+δ) (by simp; linarith) hn
     have hp:=zLU5 (1:zDC 1)
       (s:=1+δ) (by simp; linarith)
     have hden:‖(1:ℂ)+δ-1‖=δ:=by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:=mul_le_of_le_one_right (by positivity:0≤ K*P) hδ1
     field_simp
     nlinarith
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:=by
     have hf (s:ℂ) (_hs:1≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:=zHG hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:=by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:=norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have hL2:‖riemannZeta (1+δ+2*I*t)‖≤2*K*P:=by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):=by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         zLS hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:=zLU5 (1:zDC 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have hreg:=hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:=by
       have hb:=abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have hfrac:=div_le_one_of_le₀ hden (norm_nonneg _)
     linarith
   have hprod:= (1:zDC 1).norm_LFunction_product_ge_one hδ t
   simp [LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖≤2*(K*P)/δ:=by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma zZH2 (hε:0 < ε) (hε1:ε≤1):
   ∃ c:ℝ,0 < c ∧ ∀ t:ℝ,1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zZH (by linarith:0 < ε/14) (by linarith:ε/14≤1/2)
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤ P:=one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:=by ring
 have hh:=zZH1 ht hK hP
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:=by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma zZH3 {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤ K) (hP:1≤ P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:zDC 1,∀ s:ℂ,1≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖zCR ψ s‖≤ K*P)
   (hd:∀ s:ℂ,1≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤ K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖):
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:=by
 have hK0:0<K:=by linarith
 have hP0:0<P:=by linarith
 by_cases hnear:δ≤ c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):=by
     simpa using zLS (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:=zLS hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hf (s:ℂ) (_hs:1≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:=by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:=zHG hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:=by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤ c/(2*P):=by
     apply hdif.trans
     calc
       K*P*δ≤ K*P*(c/(2*K*P^2)):=mulL_le hnear (by positivity)
       _=_:=by field_simp
   have htri:=norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:=by
     have he:c/P=2*(c/(2*P)):=by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤ P^3:=by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤ K^2:=one_le_pow₀ hK
   nlinarith [mulL_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:=zCI1 (1:zDC 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):=by field_simp; norm_num
     _≤δ/(2*K*P):=divRight_le (le_of_not_ge hnear) (by positivity)
lemma zZH4 (hε:0<ε) (hε1:ε≤1):
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:=by
 obtain ⟨K,hK,hg⟩:=zZH (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:=zZH2 (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:=by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:=X^(ε/3)
 have hX:1≤ X:=by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0<X:=by linarith
 have hP:1≤ P:=one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:=by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:=by
   have hh:=hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:=zZH3 ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:=by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:=by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma zPD (hs:0 < s.re):
   deriv (zPR (1:zDC 1)) s=zZR s+(s-1)*deriv zZR s:=by
 have he:zPR (1:zDC 1) =ᶠ[𝓝 s] (fun z => (z-1)*zZR z+1):=by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [zPR,ite_true] using zPR3 hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (zZR1 hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma zPD1 (hε:0 < ε) (hε1:ε≤1):
   ∃ K:ℝ,0 < K ∧ ∀ s:ℂ,1-ε/4≤ s.re →
     ‖deriv (zPR (1:zDC 1)) s‖≤ K*(‖s‖+2)*(‖s‖+2)^ε:=by
 obtain ⟨K,hK,hb⟩:=zZR6 (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 have hK0:0 < K:=by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:=hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [zPD (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:=by simpa using norm_sub_le s 1
 calc
   _ ≤ ‖zZR s‖+‖s-1‖*‖deriv zZR s‖:=by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):=by gcongr
   _=_:=by ring
lemma zPS3 (hε:0 < ε) (hε1:ε≤1):
   ∃ c:ℝ,0 < c ∧ ∀ σ t:ℝ,1≤σ → σ≤2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖zPR (1:zDC 1) (σ+I*t)‖:=by
 obtain ⟨c₀,hc₀,hl⟩:=zZH4 hε hε1
 let F:=zPR (1:zDC 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈ S↔1≤ z.re∧z.re≤2 ∧ |z.im|≤1:=by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [abs_le,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:=by
   intro z hz
   exact (((zPR1 1).continuous.continuousAt).inv₀
     (zPR2 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:=hS.exists_bound_of_continuousOn hc
 let D:=max M 1
 have hD:0 < D:=lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:=min (c₀/3) (1/(3*D))
 have hc:0 < c:=by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1≤ z.re:=by simpa [z] using hσ
 have hT:1 ≤ |t|+2:=by linarith [abs_nonneg t]
 have hP:1≤(|t|+2)^ε:=one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:=by intro hh; have hi:=congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:=by
     simp [F,zPR,LFunctionTrivChar₁,update_of_ne hz1,LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:=by
     have hi:=abs_im_le_norm (z-1)
     simp [z] at hi
     linarith
   have hlow:=hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _≤(c₀/3)*(|t|+2)/(|t|+2)^ε:=divRight_le
       (mulR_le (min_le_left _ _) (by positivity)) (by positivity)
     _=((|t|+2)/3)*(c₀/(|t|+2)^ε):=by ring
     _≤_:=mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t|≤1:=le_of_not_ge ht
   have hzS:z∈ S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:=norm_pos_iff.mpr (zPR2 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:=by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   apply le_trans ?_ hlow
   calc
     _≤ c*(|t|+2):=div_le_self (by positivity) hP
     _≤(1/(3*D))*3:=mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _=1/D:=by ring
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
def zLR (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma zNL3 {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r≤1/4)
   (hw:w∈ closedBall z r):
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:=by
 have hd:‖w-z‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:=re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4≤ w.re:=by linarith
 have hw0:w≠0:=by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hna:=hwre.trans (re_le_norm w)
 have hnb:3/4 ≤ ‖w+1‖:=by
   have h:=re_le_norm (w+1)
   simp [add_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:=by
   have ht:=norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith [abs_im_le_norm z]
 have hb:|z.im| ≤ ‖w+1‖+r:=by
   have ht:=norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:=abs_im_le_norm (z+1)
   simp [add_im] at hi
   linarith
 have ha':|z.im|+2≤4*‖w‖:=by linarith
 have hb':|z.im|+2≤4*‖w+1‖:=by linarith
 refine ⟨hw0,hw1,?_⟩
 have hp:=mul_le_mul ha' hb' (by positivity:0 ≤ |z.im|+2) (by positivity:0≤4*‖w‖)
 nlinarith
lemma zLR1 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (hr:0 < r) (hr1:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈ closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z r,‖deriv f w‖≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r≤ m/2):
   (∀ w∈ closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (zLR f) (ball z r) ∧
     ∀ w∈ closedBall z r,‖zLR f w‖≤(32*M/m)/(|z.im|+2)^2:=by
 have hmem:z∈ closedBall z r:=Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈ closedBall z r):m/2 ≤ ‖f w‖:=by
   have hd:=Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖≤ r:=by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':=hd.trans (mulL_le hdist hM)
   have ht:=norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have hne (w:ℂ) (hw:w∈ closedBall z r):f w≠0:=by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:=zNL3 hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:=zNL3 hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:=mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖≤2*M/m:=by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖)≤16/(|z.im|+2)^2:=by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     nlinarith
   simp only [zLR,norm_div,norm_neg,norm_mul]
   calc
     _=(‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):=by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):=mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _=_:=by ring
lemma zLR2 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ} (n:ℕ) (hr:0 < r) (hr1:r≤1/4) (hm:0 < m) (hM:0≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈ closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z r,‖deriv f w‖≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r≤ m/2):
   ‖iteratedDeriv n (zLR f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:=by
 have hh:=zLR1 hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma zLR3 {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d≤1/4) (hKd:K*d≤ c/2) (hz:1≤ z.re)
   (hf:∀ w∈ closedBall z (d/P^2),AnalyticAt ℂ f w)
   (hb:∀ w∈ closedBall z (d/P^2),‖deriv f w‖≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖):
   ‖iteratedDeriv n (zLR f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:=by
 have hP0:0 < P:=by linarith
 have hr1:d/P^2≤1/4:=by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2)≤(c*W/P)/2:=by
   calc
     _=(K*d)*W/P:=by field_simp
     _≤(c/2)*W/P:=divRight_le (mulR_le hKd hW.le) hP0.le
     _=_:=by ring
 have hh:=zLR2 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma zNS3 {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
   (hP:1≤ P) (hd:0≤ d) (hd1:d≤1/4) (hdη:d≤η/4)
   {w:ℂ} (hw:w∈ closedBall ((σ:ℂ)+I*t) (d/P^2)):
   1-η/4≤ w.re ∧ ‖w‖+2≤3*(|t|+2):=by
 have hr:d/P^2≤ d:=div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖≤ d/P^2:=by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:=re_le_norm (((σ:ℂ)+I*t)-w)
 simp [sub_re,add_re,mul_re,I_re,I_im,norm_sub_rev]
 at hre
 have hnorm:=norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:=Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp [add_re,add_im,mul_re,mul_im,I_re,I_im,abs_of_nonneg (by linarith:0≤σ)]
 at hnz
 constructor <;> linarith [abs_nonneg t]
lemma zNL4 (n:ℕ):
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have hε1:ε≤1:=by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=zNS2 hε hε1
 obtain ⟨K₀,hK₀,hb⟩:=zLU4 (by linarith:0 < ε/2) (by linarith:ε/2≤1/2)
 let K:=K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=mulL_le h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0 < X:=by linarith
 have hP:1≤ P:=one_le_rpow hX hε.le
 have hlow:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:=by
   have h:=hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈ closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤ K*1*P:=by
   intro w hw
   obtain ⟨hre,hnorm⟩:=zNS3 hσ hσ2 hP hd.le hd1 hdε hw
   have h:=hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:=by
     dsimp [X]
     nlinarith [mul_nonneg (show (0:ℝ)≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _≤ K₀*((q+2)*(‖w‖+2))^ε:=h
     _≤ K₀*(3*X)^ε:=mulL_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _=K*1*P:=by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:=zLR3 n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp [add_im,mul_im,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (zLR χ.LFunction) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def zRK:ℝ → ℂ:= (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma zHM (hs:0<s.re):
   HasMellin zRK s (1/(s*(s+1))):=by
 have h₀:=hasMellin_one_Ioc hs
 have h₁:=hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:=hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ => (Ioc 0 1).indicator (fun _:ℝ => (1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ => (t:ℂ)^(1:ℂ)) t)=zRK:=by
   ext t
   by_cases ht:t∈ Ioc (0:ℝ) 1 <;> simp [zRK,ht]
 rw [he] at hh
 have hs0:s≠0:=by intro h; simp [h] at hs
 have hs1:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):=by field_simp; ring
 rwa [heval] at hh
lemma zRK1 (hx:0<x):zRK x=(max (1-x) 0:ℝ):=by
 by_cases hx1:x≤1
 · simp [zRK,Set.mem_Ioc,hx,hx1]
 · simp [zRK,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma zRK2 (hx:0<x):ContinuousAt zRK x:=by
 have he:zRK =ᶠ[𝓝 x] (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)):=by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact zRK1 hy
 exact (show ContinuousAt (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma zRD1 (hs:1≤ s.re):
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):=by
 have ha:=hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:=by have h:=re_le_norm (s+1); simp at h; linarith
 have hai:=abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:=by simpa using abs_im_le_norm (s+1)
 have hp:=one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:=by simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma zRD2 (hσ:1≤σ):
   VerticalIntegrable (fun s:ℂ => 1/(s*(s+1))) σ:=by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:=by
   intro h
   have:=congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:=zRD1 (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma zRK3 (hσ:1≤σ) (hx:0<x):
   mellinInv σ (fun s:ℂ => 1/(s*(s+1))) x=zRK x:=by
 have hσ0:(0:ℝ)<σ:=by linarith
 have hm (t:ℝ):mellin zRK (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)):=
   (zHM (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin zRK) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact zRD2 hσ
 rw [←mellinInv_mellin_eq σ zRK hx (zHM (by simpa using hσ0)).1 hF
   (zRK2 hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma zPL4 (n:ℕ):
   ∃ D:ℝ,0 < D ∧ ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR (zPR (1:zDC 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):=by
 let ε:ℝ:=1/(4*(n+1:ℕ))
 have hε:0 < ε:=by dsimp [ε]; positivity
 have hε1:ε≤1:=by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):=by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:=zPS3 hε hε1
 obtain ⟨K₀,hK₀,hb⟩:=zPD1 hε hε1
 let K:=3*K₀*3^ε
 have hK:0 < K:=by dsimp [K]; positivity
 let d:=min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:=by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤ c/2:=by
   have h:=min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤ c/(2*K) at h
   have hh:=mulL_le h hK.le
   have he:K*(c/(2*K))=c/2:=by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:=by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:=X^ε
 have hX:1≤ X:=by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0 < X:=by linarith
 have hP:1≤ P:=one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖zPR (1:zDC 1) (σ+I*t)‖:=hl σ t hσ hσ2
 have hbound:∀ w∈ closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (zPR (1:zDC 1)) w‖≤ K*(|t|+2)*P:=by
   intro w hw
   obtain ⟨hre,hnorm⟩:=zNS3 hσ hσ2 hP hd.le hd1 hdε hw
   have h:=hb w hre
   calc
     _≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:=h
     _≤ K₀*(3*X)*(3*X)^ε:=by gcongr
     _=K*(|t|+2)*P:=by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:=zLR3 n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (zPR1 (1:zDC 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:=by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):=by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp [add_im,mul_im,I_re,I_im]
 at hh
 change ‖iteratedDeriv n (zLR (zPR (1:zDC 1))) (σ+I*t)‖≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:=by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma zPL5 (n:ℕ):
   ∃ D:ℝ,0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR (zPR χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):=by
 obtain ⟨D₀,hD₀,h₀⟩:=zNL4 n
 obtain ⟨D₁,hD₁,h₁⟩:=zPL4 n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):=one_le_rpow (by linarith [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:=by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1≤((1:ℝ)+2)^(1/2:ℝ):=by simpa only [cast_one] using hq
   have hb:=h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):=by
     calc
       D₁≤ max D₀ D₁:=le_max_right _ _
       _≤_:=le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulR_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:=h₀ q χ hχp hχ σ t hσ hσ2
   simp only [zPR,hχ,ite_false]
   apply hb.trans
   exact mulR_le (mulR_le (le_max_left _ _) (by positivity)) (by positivity)
lemma zLR4 (χ:zDC q)
   {s:ℂ} (hs:1≤ s.re):AnalyticAt ℂ (zLR (zPR χ)) s:=by
 have h₀:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:=by
   intro h
   have hh:=congrArg Complex.re h
   simp at hh
   linarith
 exact (zPL2 χ (zPR2 χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma zAA {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ):
   AnalyticAt ℂ (iteratedDeriv n f) z:=by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma zVC1 {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)):
   ContDiff ℝ ⊤ (fun t:ℝ => f (z+a*t)):=by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ => (t:ℂ)) t:=Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma zVI1 {f:ℂ → ℂ} {z a:ℂ} (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ):
   iteratedDeriv n (fun t:ℝ => f (z+a*t)) =
     fun t:ℝ => a^n*iteratedDeriv n f (z+a*t):=by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ => z+a*t) a t:=by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((zAA (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def zDM3 (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma zDM4:Integrable zDM3:=by
 change Integrable (fun t:ℝ => (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma zIO {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*zDM3 t):Integrable g:=by
 exact (zDM4.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma zIN {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤ M*zDM3 t):
   ∫ t,‖g t‖≤ M*(∫ t,zDM3 t):=by
 rw [←integral_const_mul]
 exact integral_mono (zIO hg hb).norm
   (zDM4.const_mul M) hb
lemma zFI {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤ M) (hu:0 < |u|):
   ‖𝓕⁻ g u‖≤ M/|u|^n:=by
 have he:=congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
 have hn:=VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':=hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:=by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:=by linarith [Real.pi_gt_three]
 have hpow:|u|^n≤(2*Real.pi*|u|)^n:=by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulR_le hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma zMI (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ):
   mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:=by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma zMI1 (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ):
   mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*zRK ((n:ℝ)*y):=by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:=zRK3 hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
 rw [←hi]
 simp only [mellinInv,LSeries.term_of_ne_zero hn,smul_eq_mul,real_smul]
 rw [mul_left_comm (a n) ((1/(2*π):ℝ):ℂ)]
 congr 1
 rw [←integral_const_mul]
 apply integral_congr_ae
 filter_upwards [] with t
 rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (cast_nonneg n) hy.le]
 simp only [ofReal_natCast,Complex.cpow_neg]
 ring
lemma zRI (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ):
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:=by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma zRI1 (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   (∀ n:ℕ,Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ => ∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
 have hc (n:ℕ):Continuous (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):=by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:=by
     intro hh; have:=congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (fun t:ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):=by fun_prop
   have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):=by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t => mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ => (0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ => (σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ => ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):=by
   simp_rw [zRI hy]
   exact (zRD2 hσ).norm.const_mul _
 refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
 simp_rw [zRI hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma zMI2 (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*zRK ((n:ℝ)*y):=by
 obtain ⟨hi,hs⟩:=zRI1 hσ hy a ha
 have he:=integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact zMI1 hσ hy a n
def zRS13 (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma zRK4 (hx:0<x) (a:ℕ → ℂ):
   (∑' n:ℕ,if n=0 then 0 else a n*zRK ((n:ℝ)*(1/x)))=zRS13 a x:=by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:=memIocF.mp hn
   have hn0':(0:ℝ)<n:=by exact_mod_cast hn0
   have hnx':= (le_floor_iff hx.le).mp hnx
   have hm0:=mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),zRK,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈ Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):=by
     have hnot:¬n≤⌊x⌋₊:=by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h => hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:=by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,zRK,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma zRS14 (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)):
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=zRS13 a x:=by
 rw [zMI2 hσ (one_div_pos.mpr hx) a ha,zRK4 hx]
open Complex Real Set MeasureTheory Filter Topology
def zPR4 (y:ℝ):ℂ:=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*zRK y-zRK y)
lemma zHM1 (hs:1<s.re):
   HasMellin zPR4 s (1/((s-1)*s*(s+1))):=by
 have h₀:=zHM (s:=s) (by linarith)
 have h₁:=zHM (s:=s+(-1)) (by simp; linarith)
 have hshift:=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:=mellin_cpow_smul zRK s (-1)
 have hh:=hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:=hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):=by
   have hs0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   have hs2:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*zRK t-zRK t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma zPR5 (hy:0<y):
   ContinuousAt zPR4 y:=by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (zRK2 hy)
 apply ContinuousAt.mul _ (zRK2 hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ => (t:ℂ)) y:=continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma zPR6 (hσ:1<σ):
   VerticalIntegrable (fun s:ℂ => 1/((s-1)*s*(s+1))) σ:=by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:=by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
     · intro h; have:=congrArg Complex.re h; simp at this; linarith
   · intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):=
   continuous_const.div (by fun_prop) hn
 apply ((zRD2 hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:=by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):=one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulR_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma zPR7 (hσ:1<σ) (hy:0<y):
   mellinInv σ (fun s:ℂ => 1/((s-1)*s*(s+1))) y=zPR4 y:=by
 have hm (t:ℝ):mellin zPR4 (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)):=
   (zHM1 (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin zPR4) σ:=by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact zPR6 hσ
 rw [←mellinInv_mellin_eq σ zPR4 hy
   (zHM1 (by simpa using hσ)).1 hf (zPR5 hy)]
 simp only [mellinInv,hm]
lemma zPR8 (hx:1≤ x):
   zPR4 (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):=by
 have hx0:0<x:=by linarith
 have hy:=one_div_pos.mpr hx0
 have hy1:= (div_le_one hx0).mpr hx
 rw [zPR4,zRK1 hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:=ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma zMI3 (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ):
   Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):=by
 have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):=by fun_prop
 have hc:=he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,add_re,mul_re,I_re,I_im]
lemma zMI4 (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ):
   mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:=by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (zMI3 hy hf) (zMI3 hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def zLR5 (χ:zDC q)
   (σ t:ℝ):ℂ:=zLR (zPR χ) (σ+2*π*t*I)
lemma zLR6 (χ:zDC q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (zLR5 χ σ):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (zLR (zPR χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply zLR4
   simpa using hσ
 convert zVC1 h using 1
 ext t
 dsimp [zLR5]
 congr 1
 ring
lemma zLR7 (χ:zDC q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ):
   iteratedDeriv n (zLR5 χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (zLR (zPR χ)) (σ+2*π*t*I):=by
 have h:∀ t:ℝ,AnalyticAt ℂ (zLR (zPR χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):=by
   intro t
   apply zLR4
   simpa using hσ
 have he:zLR5 χ σ=(fun t:ℝ => zLR (zPR χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):=by
   ext t
   dsimp [zLR5]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (zVI1 h n) t
lemma zLR8 (n:ℕ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (zLR5 χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*zDM3 t:=by
 obtain ⟨D,hD,hb⟩:=zPL5 n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):=by push_cast; ring
 rw [zLR7 χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:=by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ zDM3 t:=by
   dsimp [zDM3]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))):=
     mulL_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*zDM3 t):=by gcongr
   _=_:=by ring
lemma zLR9 (χ:zDC q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ):
   Integrable (iteratedDeriv n (zLR5 χ σ)):=by
 obtain ⟨D,hD,hb⟩:=zLR8 n
 exact zIO
   ((zLR6 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma zLR10 (n:ℕ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (zLR (zPR χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(lnR x)^n:=by
 obtain ⟨D,hD,hb⟩:=zLR8 n
 let J:ℝ:= ∫ t,zDM3 t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:=by linarith
 have hlog:=log_posR hx
 have hi:=zLR9 χ hp hσ hσ2
 have hg:=zLR6 χ hσ
 have hb':=
   zIN (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:=zFI hg hi n hb' (u:=lnR x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(lnR (1/x))=lnR x:=by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (zLR5 χ σ) (lnR x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J ≤ |J|+1:=by linarith [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):=by positivity
 calc
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|lnR x|^n):=mulL_le hf (by positivity)
   _≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(lnR x)^n):=by
     rw [abs_of_pos hlog]
     gcongr
   _=_:=by ring
open Complex Real Set MeasureTheory Filter Topology
def zPC26 {q:ℕ} (χ:zDC q) (n:ℕ):ℂ:=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def zCM6 {q:ℕ} (χ:zDC q):ℂ:=by
 classical
 exact if χ=1 then 1 else 0
lemma zCM7 {q:ℕ} (χ:zDC q):‖zCM6 χ‖≤1:=by
 unfold zCM6
 split_ifs <;> norm_num
lemma zPC27 {q:ℕ} (χ:zDC q) {s:ℂ} (hs:1<s.re):
   LSeriesSummable (zPC26 χ) s:=DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma zPC28 (χ:zDC q) (n:ℕ):
   ‖zPC26 χ n‖≤ lnR n:=by
 rw [zPC26,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma zPR9 (χ:zDC q) {s:ℂ} (hs:1<s.re):
   LSeries (zPC26 χ) s/(s*(s+1))=
     zLR (zPR χ) s+zCM6 χ*(1/((s-1)*s*(s+1))):=by
 have he:=zPL3 χ hs
 change zPL1 χ s=LSeries (zPC26 χ) s-_ at he
 have hlog:zLR (zPR χ) s=zPL1 χ s/(s*(s+1)):=rfl
 have hs0:s≠0:=by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 have hs2:s+1≠0:=by intro h; have:=congrArg Complex.re h; simp at this; linarith
 rw [hlog,he,zCM6]
 split_ifs <;> field_simp <;> ring
lemma zLR11 (χ:zDC q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2):
   VerticalIntegrable (zLR (zPR χ)) σ:=by
 have hπ:(2*π:ℝ)≠0:=by positivity
 have hi:= (zLR9 χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ => zLR5 χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ => zLR (zPR χ) (σ+t*I)):=by
   ext t
   dsimp [zLR5]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma zPR10 (χ:zDC q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x):
   mellinInv σ (zLR (zPR χ)) (1/x)=
     zRS13 (zPC26 χ) x-zCM6 χ*zPR4 (1/x):=by
 have he:zRS13 (zPC26 χ) x=
     mellinInv σ (zLR (zPR χ)) (1/x)+zCM6 χ*zPR4 (1/x):=by
   rw [←zRS14 hσ.le hx _ (zPC27 χ (by simpa using hσ))]
   calc
     _=mellinInv σ (fun s => zLR (zPR χ) s+
         zCM6 χ*(1/((s-1)*s*(s+1)))) (1/x):=by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [zPR9 χ (by simpa using hσ)]
     _=mellinInv σ (zLR (zPR χ)) (1/x)+
         mellinInv σ (fun s => zCM6 χ*(1/((s-1)*s*(s+1)))) (1/x):=
       zMI4 (one_div_pos.mpr hx)
         (zLR11 χ hp hσ.le hσ2) ((zPR6 hσ).const_mul _)
     _=_:=by rw [zMI,zPR7 hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma zPR11 (n:ℕ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖zRS13 (zPC26 χ) x-zCM6 χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(lnR x)^n+1:=by
 obtain ⟨D,hD,hb⟩:=zLR10 n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:=zPR10 χ hp hσ hσ2 (by linarith:0<x)
 rw [zPR8 hx.le] at he
 have he':zRS13 (zPC26 χ) x-zCM6 χ*(x:ℂ)/2=
     mellinInv σ (zLR (zPR χ)) (1/x)+zCM6 χ*((-1+1/(2*x):ℝ):ℂ):=by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:=by
   rw [abs_le]
   have hx0:0<x:=by linarith
   have ht0:0≤1/(2*x):=by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (zCM7 χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def zWP (a:ℕ → ℂ) (x:ℝ):ℂ:=
 ∑ n∈ IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma zWP1 (hh:0≤ h) (a:ℕ → ℂ):
   zWP a (x+h)-zWP a x=
     (h:ℂ)*(∑ n∈ IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:=by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:=floor_mono (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:=by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):=by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold zWP
 rw [he,sum_union hd]
 have hs:(∑ n∈ IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈ IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈ IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:=by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma zWP2 {x h L:ℝ} (hx:0≤ x) (hh:0≤ h) (hL:0≤ L)
   (a:ℕ → ℂ) (ha:∀ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L):
   ‖∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):=by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:=floor_mono (by linarith)
 have hn (n:ℕ) (hn:n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊):
     0≤ x+h-(n:ℝ)∧x+h-(n:ℝ)≤ h:=by
   obtain ⟨h₁,h₂⟩:=memIocF.mp hn
   have hlo:x<(n:ℝ):=by
     have hn':(⌊x⌋₊:ℝ)+1≤ n:=by exact_mod_cast h₁
     linarith [lt_floor_add_one x]
   have hup:(n:ℝ)≤ x+h:= (le_floor_iff (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤ h+1:=by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:=lt_floor_add_one x
   have hup:=floor_le (by linarith:0≤ x+h)
   linarith
 calc
   _≤∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:=norm_sum_le _ _
   _≤∑ _n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:=by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _=((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):=by simp
   _≤_:=mulR_le hc (mul_nonneg hh hL)
lemma zPU {x h L:ℝ} (hx:0≤ x) (hh:0<h) (hL:0≤ L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤ L):
   ‖(∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖zWP a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖zWP a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:=by
 let T:= ∑ n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):=zWP a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:=by
   have hd:=zWP1 (x:=x) hh.le a
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by
   calc
     _ = ‖(h:ℂ)*((∑ n∈ IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:=by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:=congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖:=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _≤_:=by
       have hT:=zWP2 hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:=by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:=by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma zWP3 (a:ℕ → ℂ) {x:ℝ} (hx:0<x):
   zWP a x=(x:ℂ)*zRS13 a x:=by
 unfold zWP zRS13
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma zRO (hx:1<x):
   x^(1+1/lnR x)=Real.exp 1*x:=by
 have hx0:0<x:=by linarith
 have hlog:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma zPW (a:ℝ):
   ∃ D:ℝ,0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤ lnR x →
       ‖zWP (zPC26 χ) x-zCM6 χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(lnR x)^(-a)+x:=by
 obtain ⟨D,hD,hb⟩:=zPR11 ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:=by linarith
 have hlog:=log_posR hx
 have hσ:1<1+1/lnR x:=by linarith [one_div_pos.mpr hlog]
 have hσ2:1+1/lnR x≤2:=by
   have:1/lnR x≤1:= (div_le_one hlog).mpr hL
   linarith
 have he:zWP (zPC26 χ) x-zCM6 χ*(x:ℂ)^2/2=
     (x:ℂ)*(zRS13 (zPC26 χ) x-zCM6 χ*(x:ℂ)/2):=by
   rw [zWP3 _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/lnR x)/(lnR x)^⌈a⌉₊+1):=
     mulL_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(lnR x)^(-(⌈a⌉₊:ℝ))+x:=by
     rw [zRO hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _≤_:=by
     have hn:=le_ceil a
     gcongr
end LargePrimeGaps
end OAI
namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
lemma zPC29 (A B:ℝ) (hA:0<A) (hB:0<B):
   ∃ M:ℝ,0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:zDC q),χ.IsPrimitive →
     ∀ x:ℝ,2≤ x → 1≤ lnR x → (lnR x)^(2*A+2)≤ x →
       (q:ℝ)≤(lnR x)^B →
       ‖zPC1 x χ‖≤ M*x*(lnR x)^(-A):=by
 obtain ⟨D,hD,hb⟩:=zPW (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:=lnR x
 let K:=A+2
 let a:=B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:=x/L^K
 have hx0:0<x:=by linarith
 have hx1:1<x:=by linarith
 have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:=by dsimp [K]; linarith
 have ha:0<a:=by dsimp [a]; linarith
 have hpK:0<L^K:=rpow_pos_of_pos hL0 _
 have hh0:0<h:=div_pos hx0 hpK
 have hK1:1≤ L^K:=one_le_rpow hL hK.le
 have hhx:h≤ x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤ x:=by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact hpower
 have hh1:1≤ h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤ x+h:=by linarith
 have hy:1<x+h:=by linarith
 have hy2:x+h≤2*x:=by linarith
 have hLy:L≤ lnR (x+h):=log_le_log hx0 hyx
 have hLy1:1≤ lnR (x+h):=hL.trans hLy
 have hLy2:lnR (x+h)≤2*L:=by
   calc
     _≤ lnR (x^2):=log_le_log (by linarith) (by nlinarith)
     _=_:=by rw [log_powR]; rfl
 have hQ0:0≤ Q:=by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:=by
   have hq2:1≤(q:ℝ)+2:=by have:=cast_nonneg (α:=ℝ) q; linarith
   have hqpow:Q≤(q:ℝ)+2:=by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤ L^B:=one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):= ‖zWP (zPC26 χ) y-zCM6 χ*(y:ℂ)^2/2‖
 have hEx:E x≤ D*Q*x^2*L^(-a)+x:=hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:=by
   calc
     _≤ D*Q*(x+h)^2*(lnR (x+h))^(-a)+(x+h):=hb q χ hp (x+h) hy hLy1
     _≤ D*Q*(2*x)^2*L^(-a)+2*x:=by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:=by ring
 have hcoeff (n:ℕ) (hn:n∈ IocF ⌊x⌋₊ ⌊x+h⌋₊):
     ‖zPC26 χ n‖≤2*L:=by
   have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤ x+h:= (le_floor_iff (by linarith:0≤ x+h)).mp (memIocF.mp hn).2
   exact (zPC28 χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:zPC1 x χ=
     (∑ n∈ IocF 0 ⌊x⌋₊,zPC26 χ n)-zCM6 χ*(x:ℂ):=by
   classical
   simp only [zPC1,zPC,zPC26,zCM6]
   split_ifs <;> simp
 rw [heq]
 have hu:=zPU hx0.le hh0 (show 0≤2*L by positivity)
   (zPC26 χ) (zCM6 χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖zCM6 χ‖*h/2 at hu
 have hδ:‖zCM6 χ‖*h/2≤ h:=by
   have:=mulR_le (zCM7 χ) hh0.le
   linarith
 have htail:(h+1)*(2*L)≤4*h*L:=by nlinarith
 have herr:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):=by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:=by
       apply divRight_le _ hh0.le
       linarith
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:=by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:=by ring
     _=15*D*x*L^(-A)+3*L^K:=by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):=by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:=by
       have ht:L^K≤ x*L^(-A):=by
         calc
           _=L^(2*A+2)*L^(-A):=by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _≤_:=mulR_le hpower (by positivity)
       nlinarith [ht]
 have hsmall:h≤ x*L^(-A):=by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulL_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
 have htail':4*h*L≤4*x*L^(-A):=by
   calc
     _=4*x*L^(1-K):=by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _≤_:=mulL_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖zCM6 χ‖*h/2:=hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A):=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _=_:=by ring
lemma zSW1:zSW:=by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:=zPC29 A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop,2≤ x∧1≤ lnR x∧(lnR x)^(2*A+2)≤ x:=by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     zEL (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:=eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:=le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:=hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma zBV2:zBV:=
 zBV1 zSW1
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster
lemma zCE1 (hx:2≤ x) {q c:ℕ} (hc:c < q)
   (hcop:c.Coprime q):
   |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p % q=c),lnR p) -
       x/q.totient|≤(zEE x q:ℝ)+2*√x*lnR x:=by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n => n % q=c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p % q=c)
 have hP:s.filter Nat.Prime=P:=by
   ext n
   simp [s,P]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have hsum:∑ n∈ s.filter Nat.Prime,mangoldt n =
     ∑ p∈ P,lnR p:=by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n∈ s.filter (fun n => ¬ n.Prime),mangoldt n
 have hD:D≤2*√x*lnR x:=by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:=x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
     (fun n _ _ => vonMangoldt_nonneg)
 have hD0:0≤ D:=sum_nonneg fun n _ => vonMangoldt_nonneg
 have hsplit:(∑ p∈ P,lnR p)+D =
     zRP mangoldt ⌊x⌋₊ q c:=by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|zRP mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (zEE x q:ℝ):=by
   have h:=Finset.le_sup (f:=fun r => if Nat.Coprime r q then
     NNReal.mk |zRP mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop,NNReal.coe_mk,zEE] using NNReal.coe_le_coe.mpr h
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1,hsup.2,hsplit,hD,hD0]
end PrimeCluster
namespace PrimeCluster
open Finset Real Filter
lemma zBR1 {X A B:ℝ} (hX:3≤ X) (hA:0<A) (hB:0≤ B):
   ∃ C:ℝ,0≤ C ∧ ∀ x:ℝ,2≤ x → x≤ X → ∀ a:ℕ→ℕ,
     (∑ q∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p%q=a q%q),
         log p-x/(totient q:ℝ)|)≤ C*x/(log x)^A:=by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:=by linarith
 have l2:0<log 2:=log_pos (by norm_num)
 have lX:0<log X:=log_pos (by linarith)
 have T0:0≤ T:=by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0<x:=by linarith
 have lx:0<log x:=log_pos (by linarith)
 have lp:=rpow_pos_of_pos lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤ K:=floor_mono (div_le_div₀ (sqrt_nonneg _)
   (sqrt_le_sqrt hxX) (rpow_pos_of_pos l2 B)
   (rpow_le_rpow l2.le (log_le_log (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p%q=a q%q)).card ≤ ⌊X⌋₊+1:=
   (card_filter_le _ _).trans (by simpa using add_le_add_rightN (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈ Icc 1 Q):
     |∑ p∈(range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p%q=a q%q),
       log p-x/(totient q:ℝ)|≤ T:=by
   let S:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p%q=a q%q)
   have su:(∑ p∈ S,log p)≤((⌊X⌋₊:ℝ)+1)*X:=by
     calc _≤∑ p∈ S,X:=by
            apply sum_le_sum; intro p hp
            have pp:= (mem_filter.mp hp).2.1
            have pn:=mem_range.mp (mem_filter.mp hp).1
            have le:(p:ℝ)≤ x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (floor_le xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _≤_:=by
            rw [sum_const,nsmul_eq_mul]
            exact mulR_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p∈ S,log p:=sum_nonneg (fun p hp =>
     log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):=by exact_mod_cast totient_pos.mpr (mem_Icc.mp hq).1
   have dv:=div_le_self xp.le tq
   change |(∑ p∈ S,log p)-x/(totient q:ℝ)|≤ T
   dsimp only [T]
   rw [abs_le]
   constructor <;> nlinarith [div_nonneg xp.le (by positivity:(0:ℝ)≤ totient q),
     mul_nonneg (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q∈ Icc 1 Q,|∑ p∈(range (⌊x⌋₊+1)).filter
     (fun p => p.Prime∧p%q=a q%q),log p-x/(totient q:ℝ)|)≤ K*T:=by
   calc _≤∑ _q∈ Icc 1 Q,T:=sum_le_sum each
        _≤_:=by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _≤ K*T*(log X)^A:=mul_le_mul est (rpow_le_rpow lx.le (log_le_log xp hxX) hA.le) lp.le (by positivity)
      _≤_:=le_mul_of_one_le_right (by positivity) (by linarith)
end PrimeCluster
namespace PrimeCluster
open OAI.LargePrimeGaps Finset Real Filter
lemma zPB (hbv:zBV):
   ∀ A:ℝ,0 < A → ∃ B C:ℝ,∀ x:ℝ,2≤ x → ∀ a:ℕ → ℕ,
     (∀ q,(a q).Coprime q) →
     (∑ q∈ Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p => p.Prime∧p % q=a q % q),
         log p-x/q.totient|)≤ C*x/(log x)^A:=by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:=hbv A hA
 let B:=max b (A+1)
 let T:=max (max X (exp 1)) 3
 have hT:3≤ T:=le_max_right _ _
 obtain ⟨D,hD,small⟩:=zBR1 hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have hx0:0 < x:=by linarith
 have hl:0 < log x:=log_pos (by linarith)
 by_cases hxT:x≤ T
 · exact (small x hx hxT a).trans (by gcongr; exact le_max_left _ _)
 have hXT:X≤ T:= (le_max_left _ _).trans (le_max_left _ _)
 have heT:exp 1≤ T:= (le_max_right _ _).trans (le_max_left _ _)
 have hl1:1≤ log x:= (le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:= ⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ) ≤ √x/log x^B:=floor_le (by positivity)
 have hB:log x^b≤ log x^B:=rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
 have hBA:log x^(A+1)≤ log x^B:=rpow_le_rpow_of_exponent_le hl1 (le_max_right _ _)
 have hQ:Q ≤ ⌊x^(1/2:ℝ)*log x^(-b)⌋₊:=by
   rw [← sqrt_eq_rpow,rpow_neg hl.le,← div_eq_mul_inv]
   exact floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB)
 have herr:=h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at herr => rw [rpow_neg hl.le,← div_eq_mul_inv]
 have hmain:(∑ q∈ Icc 1 Q,(zEE x q:ℝ))≤ M*x/log x^A:=by
   refine le_trans ?_ herr
   exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _ => NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x) ≤ √x:=by
   have hq:= (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
   rw [rpow_add hl,rpow_one] at hBA
   exact (mulL_le hBA (cast_nonneg _)).trans hq
 have hprimepow:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:=by
   apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
   nlinarith only [mulR_le hQ' (sqrt_nonneg x),sq_sqrt hx0.le]
 calc
   _≤∑ q∈ Icc 1 Q,((zEE x q:ℝ)+2*√x*log x):=by
     apply sum_le_sum
     intro q hq
     exact zCE1 hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _=(∑ q∈ Icc 1 Q,(zEE x q:ℝ))+Q*(2*√x*log x):=by simp [sum_add_distrib]
   _≤ M*x/log x^A+2*x/log x^A:=add_le_add hmain hprimepow
   _≤_:=by rw [← add_div,← add_mul]; gcongr; exact le_max_right _ _
end PrimeCluster
namespace PrimeCluster
end PrimeCluster
namespace MaynardH2
open scoped BigOperators
lemma zSI5 (B:ℕ) (hB:1≤ B):
   1≤∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2≤2-1/(B:ℝ):=by
 induction B with
 | zero => omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1≤ m+1:=by omega
     obtain ⟨hlo,hhi⟩:=ih hm
     rw [sum_range_succ]
     constructor
     · have hnn:(0:ℝ)≤(1:ℝ)/((m+1+1:ℕ):ℝ)^2:=by positivity
       linarith
     · have hstep:(1:ℝ)/((m+1+1:ℕ):ℝ)^2 ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):=by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):=by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):=by positivity
         have hdiff:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):=by
           field_simp
           push_cast
           ring
         rw [hdiff,one_div_le_one_div (by positivity) (by positivity)]
         have hle:((m+1:ℕ):ℝ)≤((m+1+1:ℕ):ℝ):=by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith
lemma zPS4 (hL:1≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ):
   ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL⟩),
     ∏ i∈ univF.erase m,w i (a i) =
   ∏ i∈ univF.erase m,∑ b:Fin L,w i b:=by
 let S:Finset (Fin k):=univF.erase m
 have hprod:∏ i∈ S,∑ b:Fin L,w i b =
     ∑ f∈(univF:Finset (Fin k → Fin L)).filter (fun f => f m=⟨0,hL⟩),
       ∏ i∈ S,w i (f i):=by
   rw [Finset.prod_sum]
   symm
   refine sum_nbij'
     (fun f => fun i _ => f i)
     (fun g => fun i => if hi:i∈ S then g i hi else ⟨0,hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (fun i _ => mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _,by simp [S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i∈ S
     · simp [hi]
     · have him:i=m:=by
         by_contra hne
         exact hi (mem_eraseF.mpr ⟨hne,mem_univF i⟩)
       subst him
       simp [hi,hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (fun i => w i (f i))).symm
 exact hprod.symm
lemma zMW1 (M_target:ℝ) (B k L:ℕ)
   (hB4:4≤ B) (hkB:k=4*B)
   (hS1_gt:8*max M_target 0+16 < ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ))
   (hL_def:L=ceil (2*(k:ℝ) *
     ((∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B):
   ∃ (_:1≤ k) (hL:1≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤ c a) ∧
     (∀ a,L < ∑ i:Fin k,((a i).val+1) → c a=0) ∧
     0 < ∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
 have hB1:1≤ B:=by omega
 set S0:ℝ:= ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:= ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have hS0_bounds:=zSI5 B hB1
 have hS0_ge:1≤ S0:=hS0_bounds.1
 have hS0_lt:S0 < 2:=by
   have hpos:(0:ℝ) < 1/(B:ℝ):=by positivity
   linarith [hS0_bounds.2]
 have hS1_gt16:16 < S1:=by
   have:0≤ max M_target 0:=le_max_right _ _
   linarith
 set mu:ℝ:=S1/S0 with hmu_def
 have hmu_gt8:8 < mu:=by
   rw [hmu_def,lt_div_iff₀ (by linarith)]
   linarith
 have hmu_ge1:1≤ mu:=by linarith
 have hk1:1≤ k:=by omega
 have hL_eq:L=ceil (2*(k:ℝ)*mu)+B:=hL_def
 have hL_ge_2kmu:2*(k:ℝ)*mu≤((L-B:ℕ):ℝ):=by
   have hsub:L-B=ceil (2*(k:ℝ)*mu):=by omega
   rw [hsub]
   exact le_ceil _
 have hL_gt_k:k < L:=by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:=by
     have hkpos:(0:ℝ) < (k:ℝ):=by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu≤(L:ℝ):=by
     calc 2*(k:ℝ)*mu≤(ceil (2*(k:ℝ)*mu):ℝ):=le_ceil _
       _≤(L:ℝ):=by
         have hle:ceil (2*(k:ℝ)*mu)≤ L:=by omega
         exact_mod_cast hle
   exact_mod_cast lt_of_lt_of_le h1 h2
 have hL1:1≤ L:=by omega
 have hBL:B≤ L:=by omega
 have hL_le:(L:ℝ)≤4*(k:ℝ)*mu:=by
   have hceil:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1:=
     Nat.ceil_lt_add_one (by positivity)
   have hLcast:(L:ℝ)=(ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):=by rw [hL_eq]; push_cast; ring
   have hkB_r:(k:ℝ)=4*(B:ℝ):=by rw [hkB]; push_cast; ring
   have hBpos:(4:ℝ)≤(B:ℝ):=by exact_mod_cast hB4
   nlinarith
 let g:Fin L → ℝ:=fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have hg_nonneg:∀ a,0≤ g a:=by
   intro a; dsimp [g]; split_ifs <;> positivity
 have hg_sum_sq:∑ b:Fin L,(g b)^2=S0:=by
   calc ∑ b:Fin L,(g b)^2
       = ∑ j∈ rangeF L,if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:=by
           rw [Fin.sum_univ_eq_sum_range (fun j => (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (fun j _ => ?_)
           split_ifs <;> ring
     _=∑ j∈(rangeF L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ)^2:=by rw [sum_filter]
     _=S0:=by rw [hS0_def]; congr 1; ext j; simp only [mem_filter,mem_rangeF]; omega
 have hg_sum:∑ b:Fin L,g b=S1:=by
   calc ∑ b:Fin L,g b
       = ∑ j∈ rangeF L,if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0:=
           Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _=∑ j∈(rangeF L).filter (· < B),(1:ℝ)/((j+1:ℕ):ℝ):=by rw [sum_filter]
     _=S1:=by rw [hS1_def]; congr 1; ext j; simp only [mem_filter,mem_rangeF]; omega
 have hg_mean:∑ b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2=S1:=by
   have h1:∀ b:Fin L,((b.val+1:ℕ):ℝ)*(g b)^2=g b:=by
     intro b; dsimp [g]; split_ifs
     · have hne:((b.val+1:ℕ):ℝ)≠0:=by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact hg_sum
 have hS0_ne:S0≠0:=by linarith
 have hS1_eq_mu_S0:S1=mu*S0:=by rw [hmu_def,div_mul_cancel₀ _ hS0_ne]
 let c:(Fin k → Fin L) → ℝ:=fun a =>
   if ∑ i:Fin k,((a i).val+1)≤ L then ∏ i:Fin k,g (a i) else 0
 refine ⟨hk1,hL1,c,?_,?_,?_,?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact prod_nonneg (fun i _ => hg_nonneg (a i))
   · linarith
 · intro a hgt
   dsimp [c]
   rw [if_neg (not_le.mpr hgt)]
 · let a0:Fin k → Fin L:=fun _ => ⟨0,hL1⟩
   have ha0:c a0=1:=by
     dsimp [c,a0]
     have hsum:∑ _i:Fin k,(0+1)=k:=by simp
     rw [hsum,if_pos (by omega)]
     refine Finset.prod_eq_one (fun i _ => ?_)
     dsimp [g]; rw [if_pos (by omega)]; norm_num
   have hge:(c a0)^2≤∑ a:Fin k → Fin L,(c a)^2:=
     Finset.single_le_sum (f:=fun a => (c a)^2) (fun a _ => sq_nonneg _) (mem_univF a0)
   rw [ha0] at hge
   linarith
 · have hI_le:∑ a:Fin k → Fin L,(c a)^2≤ S0^k:=by
     calc ∑ a:Fin k → Fin L,(c a)^2
         ≤ ∑ a:Fin k → Fin L,∏ i:Fin k,(g (a i))^2:=by
             refine sum_le_sum (fun a _ => ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2≠0)]
               exact prod_nonneg (fun i _ => sq_nonneg _)
       _=∏ _i:Fin k,∑ b:Fin L,(g b)^2:=by rw [prod_sumT]
       _=S0^k:=by simp [hg_sum_sq]
   have hJm_ge:∀ m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL1⟩),
         (∑ b:Fin L,c (update a m b))^2:=by
     intro m
     let Um:Finset (Fin k → Fin L):=
       (univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL1⟩)
     let Sm:Finset (Fin k):=univF.erase m
     have hSm_card:Sm.card=k-1:=by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:=fun a => ∏ i∈ Sm,(g (a i))^2
     have hW_nonneg:∀ a,0≤ W a:=fun a => prod_nonneg (fun i _ => sq_nonneg _)
     have hW_sum:∑ a∈ Um,W a=S0^(k-1):=by
       calc ∑ a∈ Um,W a
           = ∏ _i∈ Sm,∑ b:Fin L,(g b)^2:=zPS4 hL1 m (fun _ b => (g b)^2)
         _=S0^(k-1):=by simp [hg_sum_sq,hSm_card]
     let Y:(Fin k → Fin L) → ℕ:=fun a => ∑ i∈ Sm,((a i).val+1)
     have hgood:∀ a∈ Um,Y a≤ L-B →
         (∑ b:Fin L,c (update a m b))^2=S1^2*W a:=by
       intro a _ hYa
       have hterm:∀ b:Fin L,c (update a m b) =
           g b*∏ i∈ Sm,g (a i):=by
         intro b
         by_cases hb:b.val < B
         · have hsum_le:∑ i:Fin k,((update a m b i).val+1)≤ L:=by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have heq:∑ i∈ Sm,((update a m b i).val+1)=Y a:=by
               refine sum_congr rfl (fun i hi => ?_)
               have hne:i≠ m:= (mem_eraseF.mp hi).1
               simp [update_of_ne hne]
             simp only [Function.update_self]
             rw [heq]
             omega
           dsimp [c]
           rw [if_pos hsum_le,← mul_prod_erase _ _ (mem_univF m)]
           simp only [Function.update_self]
           congr 1
           refine prod_congr rfl (fun i hi => ?_)
           have hne:i≠ m:= (mem_eraseF.mp hi).1
           simp [update_of_ne hne]
         · have hgb:g b=0:=by dsimp [g]; rw [if_neg hb]
           rw [hgb,zero_mul]
           dsimp [c]
           split_ifs with hle
           · rw [← mul_prod_erase _ _ (mem_univF m)]
             simp [Function.update_self,hgb]
           · rfl
       simp_rw [hterm]
       rw [← sum_mul,hg_sum,mul_pow,← prod_pow]
     have hJm_good:S1^2*∑ a∈ Um.filter (fun a => Y a≤ L-B),W a ≤
         ∑ a∈ Um,(∑ b:Fin L,c (update a m b))^2:=by
       rw [mul_sum]
       calc ∑ a∈ Um.filter (fun a => Y a≤ L-B),S1^2*W a
           = ∑ a∈ Um.filter (fun a => Y a≤ L-B),
               (∑ b:Fin L,c (update a m b))^2:=by
             refine sum_congr rfl (fun a ha => ?_)
             rw [mem_filter] at ha
             exact (hgood a ha.1 ha.2).symm
         _≤∑ a∈ Um,(∑ b:Fin L,c (update a m b))^2:=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
               (fun _ _ _ => sq_nonneg _)
     have hmoment (i:Fin k) (hi:i∈ Sm):
         ∑ a∈ Um,(((a i).val+1:ℕ):ℝ)*W a=mu*S0^(k-1):=by
       let w (r:Fin k) (b:Fin L):=if r=i then ((b.val+1:ℕ):ℝ)*(g b)^2 else (g b)^2
       have split (a:Fin k → Fin L):(((a i).val+1:ℕ):ℝ)*W a=∏ r∈ Sm,w r (a r):=by
         unfold W
         rw [← mul_prod_erase Sm _ hi,← mul_prod_erase Sm (fun r => w r (a r)) hi]
         have rest:=prod_congr (s₁:=Sm.erase i) (s₂:=Sm.erase i) rfl
           (f:=fun r => w r (a r)) (g:=fun r => (g (a r))^2)
           (fun r hr => by simp [w,(mem_eraseF.mp hr).1])
         rw [rest]; simp [w,mul_assoc]
       simp_rw [split]
       rw [zPS4 hL1 m w,← mul_prod_erase Sm _ hi]
       have rest:(∏ r∈ Sm.erase i,∑ b,w r b)=S0^((Sm.erase i).card):=by
         rw [← prod_const]
         exact prod_congr rfl (fun r hr => by simp [w,(mem_eraseF.mp hr).1,hg_sum_sq])
       rw [rest,Finset.card_erase_of_mem hi,hSm_card]
       simp only [w,↓reduceIte,hg_mean,hS1_eq_mu_S0]
       rw [mul_assoc,← pow_succ']
       congr 2
       omega
     have hbad:∑ a∈ Um.filter (fun a => ¬ Y a≤ L-B),W a≤(1/2:ℝ)*S0^(k-1):=by
       let bad:=Um.filter (fun a => ¬ Y a≤ L-B)
       have hkpos:0 < (k:ℝ)*mu:=mul_pos (by positivity) (by linarith)
       have bound:(2*(k:ℝ)*mu)*(∑ a∈ bad,W a)≤(k:ℝ)*(mu*S0^(k-1)):=by
         rw [mul_sum]
         calc
           _≤∑ a∈ bad,(Y a:ℝ)*W a:=by
             apply sum_le_sum
             intro a ha
             have hlt:L-B < Y a:=lt_of_not_ge (mem_filter.mp ha).2
             exact mulR_le (hL_ge_2kmu.trans (by exact_mod_cast hlt.le)) (hW_nonneg a)
           _≤∑ a∈ Um,(Y a:ℝ)*W a:=sum_le_sum_of_subset_of_nonneg
             (filter_subset _ _) (fun a _ _ => mul_nonneg (cast_nonneg _) (hW_nonneg a))
           _=∑ i∈ Sm,∑ a∈ Um,(((a i).val+1:ℕ):ℝ)*W a:=by simp only [Y,Nat.cast_sum,sum_mul]; rw [sum_comm]
           _=((k-1:ℕ):ℝ)*(mu*S0^(k-1)):=by rw [sum_congr rfl hmoment,sum_const,hSm_card,nsmul_eq_mul]
           _≤_:=mulR_le (by exact_mod_cast Nat.sub_le k 1) (mul_nonneg (by linarith:0≤ mu) (pow_nonneg (by linarith:0≤ S0) _))
       change (∑ a∈ bad,W a)≤_
       apply le_of_mul_le_mul_left (a:=2*(k:ℝ)*mu) _ (by linarith only [hkpos])
       linarith only [bound]
     have hsplit:∑ a∈ Um.filter (fun a => Y a≤ L-B),W a +
         ∑ a∈ Um.filter (fun a => ¬ Y a≤ L-B),W a=S0^(k-1):=by
       rw [Finset.sum_filter_add_sum_filter_not,hW_sum]
     have hgood_ge:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a∈ Um.filter (fun a => Y a≤ L-B),W a:=by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):=by ring
       _≤ S1^2*∑ a∈ Um.filter (fun a => Y a≤ L-B),W a:=
           mulL_le hgood_ge (sq_nonneg S1)
       _≤∑ a∈ Um,(∑ b:Fin L,c (update a m b))^2:=hJm_good
   have hsum_Jm:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)) ≤
       ∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL1⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k,((1/2:ℝ)*S1^2*S0^(k-1)):=by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
       _≤_:=sum_le_sum (fun m _ => hJm_ge m)
   have hS0_pow:S0^k=S0*S0^(k-1):=by
     conv_lhs => rw [show k=(k-1)+1 by omega,pow_succ,mul_comm]
   have hLHS:M_target*(∑ a:Fin k → Fin L,(c a)^2)≤(max M_target 0)*S0^k:=by
     have hInn:0≤∑ a:Fin k → Fin L,(c a)^2:=
       sum_nonneg (fun a _ => sq_nonneg _)
     calc M_target*(∑ a:Fin k → Fin L,(c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L,(c a)^2):=
           mulR_le (le_max_left _ _) hInn
       _≤(max M_target 0)*S0^k:=
           mulL_le hI_le (le_max_right _ _)
   have hmid:(max M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):=by
     have hLpos:(0:ℝ) < (L:ℝ):=cast_posN.mpr hL1
     rw [one_div_mul_eq_div,lt_div_iff₀' hLpos]
     have hS0pos:0 < S0^(k-1):=pow_pos (by linarith) (k-1)
     have hkpos:(0:ℝ) < (k:ℝ):=cast_posN.mpr hk1
     have hfac:0 < (k:ℝ)*mu*S0*S0^(k-1):=
       mul_pos (mul_pos (mul_pos hkpos (by linarith)) (by linarith)) hS0pos
     have hkey:(L:ℝ)*((max M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k):=
             mulR_le hL_le
               (mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith) k))
         _=((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):=by rw [hS0_pow]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1):=
             mul_lt_mul_of_pos_left (by linarith) hfac
         _=(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):=by rw [hS1_eq_mu_S0]; ring
     exact hkey
   have hRHS:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))) ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL1⟩),
           (∑ b:Fin L,c (update a m b))^2:=
     mulL_le hsum_Jm (one_div_nonneg.mpr (cast_nonneg L))
   linarith
lemma zEM (M_target:ℝ):
   ∃ (k L:ℕ) (_:1≤ k) (hL:1≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a,0≤ c a) ∧
     (∀ a,L < ∑ i:Fin k,((a i).val+1) → c a=0) ∧
     0 < ∑ a:Fin k → Fin L,(c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L,(c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL⟩),
           (∑ b:Fin L,c (update a m b))^2:=by
 have large:=Real.tendsto_sum_range_one_div_nat_succ_atTop.eventually_gt_atTop (8*max M_target 0+16)
 obtain ⟨B,hB4,hlarge⟩:= ((Filter.eventually_ge_atTop (4:ℕ)).and large).exists
 have hS1_gt:8*max M_target 0+16 < ∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ):=by
   simpa only [Nat.cast_add,Nat.cast_one] using hlarge
 let k:ℕ:=4*B
 let L:ℕ:=ceil (2*(k:ℝ) *
   ((∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j∈ rangeF B,(1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1,hL1,c,hc⟩:=zMW1 M_target B k L hB4 rfl hS1_gt rfl
 exact ⟨k,L,hk1,hL1,c,hc⟩
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
def recip:ArithmeticFunction ℝ:=
 ⟨fun n => (n:ℝ)⁻¹,by simp⟩
lemma zRM (a b:ℕ):
   recip (a*b)=recip a*recip b:=by
 change ((↑(a*b):ℝ))⁻¹=(a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul,mul_inv]
lemma zRM1:recip.IsMultiplicative:=
 ⟨by simp [recip],fun {_ _} _ => zRM _ _⟩
lemma zRP3 (f g:ArithmeticFunction ℝ):
   (f*g).pmul recip=f.pmul recip*g.pmul recip:=by
 ext n
 simp only [pmul_apply,mul_apply,sum_mul]
 refine sum_congr rfl (fun x hx => ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1,zRM]
 ring
def zSP3 (W:ℕ):ArithmeticFunction ℝ:=by
 classical
 exact ⟨fun n => if Squarefree n∧n.Coprime W then ((n.totient:ℝ))⁻¹ else 0,by simp⟩
lemma zSP4 (W:ℕ):(zSP3 W).IsMultiplicative:=by
 classical
 refine ⟨by simp [zSP3],?_⟩
 intro a b hab
 change (if Squarefree (a*b)∧(a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a∧a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b∧b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b)∧(a*b).Coprime W) ↔
     (Squarefree a∧a.Coprime W)∧(Squarefree b∧b.Coprime W):=by
   rw [Nat.squarefree_mul hab,Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul hab,cast_mul,mul_inv]
 by_cases ha:Squarefree a∧a.Coprime W
 · by_cases hb:Squarefree b∧b.Coprime W
   · rw [if_pos (hc.mpr ⟨ha,hb⟩),if_pos ha,if_pos hb]
   · rw [if_neg (fun h => hb (hc.mp h).2),if_pos ha,if_neg hb,mul_zero]
 · rw [if_neg (fun h => ha (hc.mp h).1),if_neg ha,zero_mul]
def zPC30 (W:ℕ):ArithmeticFunction ℝ:=
 ((μ:ArithmeticFunction ℝ).pmul recip)*zSP3 W
lemma zPC31 (W:ℕ):(zPC30 W).IsMultiplicative:=
 (isMultiplicative_moebius.intCast.pmul zRM1).mul (zSP4 W)
lemma zPC32 (W:ℕ):
   zPC30 W*recip=zSP3 W:=by
 have hzeta:(ζ:ArithmeticFunction ℝ).pmul recip=recip:=zeta_pmul _
 have hone:(1:ArithmeticFunction ℝ).pmul recip=1:=by
   ext n
   rw [pmul_apply]
   by_cases hn:n=1 <;> simp [hn,one_apply,recip]
 have hinv:(μ:ArithmeticFunction ℝ).pmul recip*recip=1:=by
   calc
     _=(μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:=by rw [hzeta]
     _=1:=by rw [← zRP3,coe_moebius_mul_coe_zeta,hone]
 rw [zPC30,mul_right_comm,hinv,one_mul]
lemma zCP1 (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (hf₁:f 1=1) (hf:∀ j:ℕ,2≤ j → f (p^j)=0):
   (f*g) (p^(k+1))=g (p^(k+1))+f p*g (p^k):=by
 rw [mul_apply,Nat.sum_divisorsAntidiagonal (fun a b => f a*g b),Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ',Finset.sum_range_succ']
 simp only [pow_zero,hf₁,one_mul,Nat.div_one,zero_add]
 have hzero:∑ j∈ rangeF k,f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1))=0:=by
   exact sum_eq_zero (fun j _ => by rw [hf _ (by omega),zero_mul])
 rw [hzero,zero_add,pow_one,pow_succ,Nat.mul_div_cancel _ hp.pos]
 ac_rfl
lemma zPC33 (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ):
   zPC30 W (p^(k+1)) =
     zSP3 W (p^(k+1))-recip p*zSP3 W (p^k):=by
 unfold zPC30
 rw [zCP1 _ _ hp k]
 · rw [pmul_apply,intCoe_apply,moebius_apply_prime hp,Int.cast_neg,Int.cast_one]
   ring
 · rw [pmul_apply]
   simp [recip]
 · intro j hj
   rw [pmul_apply,intCoe_apply,moebius_apply_prime_pow hp (by omega),if_neg (by omega),
     Int.cast_zero,zero_mul]
lemma zSP5 (W:ℕ):zSP3 W 1=1:=
 (zSP4 W).1
lemma zSP6 (W:ℕ) {p:ℕ} (hp:p.Prime):
   zSP3 W p=if p∣ W then 0 else ((p:ℝ)-1)⁻¹:=by
 classical
 unfold zSP3
 change (if Squarefree p∧p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0)=_
 rw [Nat.totient_prime hp,cast_subN hp.one_le,cast_one]
 by_cases h:p∣ W
 · simp only [if_pos h,if_neg (fun hc:Squarefree p∧p.Coprime W =>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h,if_pos ⟨hp.squarefree,hp.coprime_iff_not_dvd.mpr h⟩]
lemma zSP7 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2≤ k):
   zSP3 W (p^k)=0:=by
 have hsf:¬ Squarefree (p^k):=by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h => by omega
 simp [zSP3,hsf]
lemma zPC34 (W:ℕ) {p:ℕ} (hp:p.Prime):
   zPC30 W p =
     if p∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 have h:=zPC33 W hp 0
 simp at h
 rw [h,zSP5,mul_one,zSP6 W hp]
 change (if p∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹=_
 by_cases hd:p∣ W
 · simp [hd]
 · rw [if_neg hd,if_neg hd]
   have hp':(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
   have ha:(p:ℝ)≠0:=by linarith
   have hb:(p:ℝ)-1≠0:=by linarith
   field_simp
   ring
lemma zPC35 (W:ℕ) {p:ℕ} (hp:p.Prime):
   zPC30 W (p^2) =
     if p∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:=by
 rw [show (2:ℕ)=1+1 by rfl,zPC33 W hp,
   zSP7 W hp (by decide),pow_one,zSP6 W hp]
 change 0-(p:ℝ)⁻¹*(if p∣ W then 0 else ((p:ℝ)-1)⁻¹)=_
 by_cases hd:p∣ W <;> simp [hd,mul_comm]
lemma zPC36 (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3≤ k):zPC30 W (p^k)=0:=by
 obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
 rw [zPC33 W hp,zSP7 W hp (by omega),
   zSP7 W hp (by omega),mul_zero,sub_zero]
lemma zTP2 {f:ℕ → ℝ} {p:ℕ} (hf:∀ k,3≤ k → f (p^k)=0):
   Summable (fun k:ℕ => f (p^k)) ∧
   (∑' k:ℕ,f (p^k))=f 1+f p+f (p^2):=by
 have hzero:∀ k ∉ rangeF 3,f (p^k)=0:=
   fun k hk => hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero hzero,?_⟩
 rw [tsum_eq_sum hzero]
 simp [sum_range_succ]
lemma zPC37 (W:ℕ) {p:ℕ} (hp:p.Prime):
   (∑' k:ℕ,zPC30 W (p^k)) =
     if p∣ W then 1-(p:ℝ)⁻¹ else 1:=by
 rw [(zTP2 (fun _ hk => zPC36 W hp hk)).2,
   (zPC31 W).1,zPC34 W hp,zPC35 W hp]
 by_cases hd:p∣ W <;> simp [hd,sub_eq_add_neg]
lemma zSO {f:ℕ → ℝ} (hf₀:f 0=0) (hf₁:f 1=1)
   (hf:∀ n,0≤ f n) (hmul:∀ {m n},m.Coprime n → f (m*n)=f m*f n)
   {b:ℕ → ℝ} (hb:∀ n,0≤ b n) (hbs:Summable b)
   (hs:∀ p:ℕ,p.Prime → Summable (fun k:ℕ => f (p^k)))
   (hle:∀ p:ℕ,p.Prime → (∑' k:ℕ,f (p^k))≤1+b p):
   Summable f:=by
 classical
 refine summable_of_sum_range_le hf (c:=Real.exp (∑' p,b p)) fun N => ?_
 obtain ⟨hsm,hsum⟩:=EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf₁ (fun {m n} h => hmul h) (fun {p} hp => by simpa only [norm_eq_absR,abs_of_nonneg (hf _)] using hs p hp) N
 have hsub:=hsm.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n∈ S} ↪ N.smoothNumbers:=
   ⟨fun n => ⟨n,Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Finset.mem_of_mem_erase n.2))⟩,
     fun _ _ h => Subtype.ext (congrArg (fun z:N.smoothNumbers => (z:ℕ)) h)⟩
 have hS:∑ n∈ S,f n=∑ n∈ S.attach.map e,f n:=by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n∈ rangeF N,f n=∑ n∈ S,f n:=by
   change _=∑ n∈(rangeF N).erase 0,f n
   by_cases hN:0∈ rangeF N
   · rw [← Finset.sum_erase_add _ f hN,hf₀,add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he,hS]
 calc
   ∑ n∈ S.attach.map e,f n≤∑' n:N.smoothNumbers,f n:=
     hsub.sum_le_tsum _ (fun n _ => hf n)
   _=∏ p∈ N.primesBelow,∑' k:ℕ,f (p^k):=hsum.tsum_eq
   _≤∏ p∈ N.primesBelow,Real.exp (b p):=by
     refine prod_le_prod (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
     exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Real.add_one_le_exp (b p))
   _=Real.exp (∑ p∈ N.primesBelow,b p):=by rw [Real.exp_sum]
   _≤_:=exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _ => hb p)
def zWC (W n:ℕ):ℝ:=
 |zPC30 W n| *(n:ℝ)^(1/4:ℝ)
lemma zWC1 (W n:ℕ):0≤ zWC W n:=
 mul_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg n) _)
lemma zWC2 (W:ℕ):zWC W 1=1:=by simp [zWC,(zPC31 W).1]
lemma zWC3 (W:ℕ) {a b:ℕ} (h:a.Coprime b):
   zWC W (a*b)=zWC W a*zWC W b:=by
 rw [zWC,zWC,zWC,
   (zPC31 W).2 h,abs_mul,cast_mul,
   mul_rpow (cast_nonneg a) (cast_nonneg b)]
 ring
lemma zWC4 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3≤ k):
   zWC W (p^k)=0:=by
 simp [zWC,zPC36 W hp hk]
lemma zWC5 (hW:0 < W) {p:ℕ} (hp:p.Prime):
   (∑' k:ℕ,zWC W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
 rw [(zTP2 (fun _ hk => zWC4 W hp hk)).2,
   zWC2]
 have hp2:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 have hp0:(0:ℝ) < p:=by linarith
 have hp1:(1:ℝ)≤ p:=by linarith
 have ha:(0:ℝ) < p-1:=by linarith
 have hpow:(p:ℝ)^(1/4:ℝ)≤(p:ℝ)^(1/2:ℝ):=
   rpow_le_rpow_of_exponent_le hp1 (by norm_num)
 have hsq:(((p^2:ℕ):ℝ))^(1/4:ℝ)=(p:ℝ)^(1/2:ℝ):=by
   rw [cast_pow,← rpow_natCast,← rpow_mul hp0.le]
   norm_num
 have hnn:0≤(p:ℝ)^(-3/2:ℝ):=rpow_nonneg hp0.le _
 by_cases hd:p∣ W
 · simp [zWC,zPC34 W hp,zPC35 W hp,if_pos hd,abs_neg,abs_of_pos (inv_pos.mpr hp0)]
   have hpW:(p:ℝ)≤ W:=by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)*(p:ℝ)^(-3/2:ℝ):=by
     conv_lhs => rw [← Real.rpow_neg_one,← rpow_add hp0]
     rw [show (-1:ℝ)+1/2=1+-3/2 by norm_num,rpow_add hp0,rpow_one]
   have h:= (mulL_le hpow (inv_nonneg.mpr hp0.le)).trans
     (he.trans_le (mulR_le (hpW.trans (le_max_right (4:ℝ) _)) hnn))
   linarith
 · rw [show zWC W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [zWC,zPC34 W hp,if_neg hd,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
   rw [show zWC W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [zWC,zPC35 W hp,if_neg hd,abs_neg,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)),hsq]]
   have hden:((p:ℝ)*((p:ℝ)-1))⁻¹≤2*((p:ℝ)^2)⁻¹:=by
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
     nlinarith [mul_nonneg hp0.le (show 0≤(p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ)=(p:ℝ)^(-3/2:ℝ):=by
     rw [← rpow_natCast,← rpow_neg hp0.le,← rpow_add hp0]
     norm_num
   have key:=mulR_le hden (rpow_nonneg hp0.le (1/2:ℝ))
   rw [mul_assoc,he] at key
   have hsmall:=mulL_le hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
   have hmax:=mulR_le (le_max_left (4:ℝ) (W:ℝ)) hnn
   linarith
lemma zWC6 (hW:0 < W):
   Summable (zWC W):=by
 apply zSO (by simp [zWC]) (zWC2 W)
   (zWC1 W) (fun h => zWC3 W h)
   (b:=fun p:ℕ => max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
     (rpow_nonneg (cast_nonneg n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp => (zTP2
     (fun _ hk => zWC4 W hp hk)).1
 · exact fun _ hp => zWC5 hW hp
lemma zPC38 (hW:0 < W):
   Summable (fun n:ℕ => |zPC30 W n| *(1+lnR n)):=by
 refine ((zWC6 hW).mul_left 5).of_nonneg_of_le
   (fun n => mul_nonneg (abs_nonneg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n=0
 · subst n
   simp [zWC]
 have hn1:(1:ℝ)≤ n:=by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:=rpow_le_rpow_of_exponent_le hn1 (show (0:ℝ)≤1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:=Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold zWC
 rw [mul_left_comm]
 exact mulL_le (by linarith) (abs_nonneg _)
lemma zPC39 (hW:0 < W):
   Summable (fun n:ℕ => ‖zPC30 W n‖):=by
 refine (zPC38 hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |zPC30 W n|]
 exact mulL_le (by linarith [log_natCast_nonneg n]) (abs_nonneg _)
lemma zPP7 (hW:0 < W):
   ∏ p∈ W.primeFactors,(1-(p:ℝ)⁻¹)=(W.totient:ℝ)/W:=by
 have hprod:(0:ℝ) < ∏ p∈ W.primeFactors,(p:ℝ):=
   prod_pos (fun p hp => cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have hcast:(W.totient:ℝ)*(∏ p∈ W.primeFactors,(p:ℝ)) =
     W*∏ p∈ W.primeFactors,((p-1:ℕ):ℝ):=by
   rw [← cast_prod,← cast_prod,← cast_mul,← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p∈ W.primeFactors,(1-(p:ℝ)⁻¹) =
       ∏ p∈ W.primeFactors,((p-1:ℕ):ℝ)/(p:ℝ):=by
     refine prod_congr rfl (fun p hp => ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le,cast_one]
     have hp0:(p:ℝ)≠0:=cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _=(W.totient:ℝ)/W:=by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff hprod.ne' (cast_ne_zero.mpr hW.ne')).mpr (by linarith only [hcast])
open Filter
open scoped Topology
lemma zPC40 (hW:0 < W):
   (∑' n:ℕ,zPC30 W n)=(W.totient:ℝ)/W:=by
 have ht:= (zPC31 W).eulerProduct (zPC39 hW)
 have he:(fun N:ℕ => ∏ p∈ N.primesBelow,∑' k:ℕ,zPC30 W (p^k))
     =ᶠ[atTop] (fun _ => (W.totient:ℝ)/W):=by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← zPP7 hW]
   have hsub:W.primeFactors ⊆ N.primesBelow:=by
     intro p hp
     obtain ⟨hpp,hd,_⟩:=mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN,hpp⟩
   calc
     ∏ p∈ N.primesBelow,∑' k:ℕ,zPC30 W (p^k) =
         ∏ p∈ W.primeFactors,∑' k:ℕ,zPC30 W (p^k):=by
       symm
       refine Finset.prod_subset hsub (fun p hp hpW => ?_)
       have hpp:=Nat.prime_of_mem_primesBelow hp
       rw [zPC37 W hpp,
         if_neg (fun hd => hpW (mem_primeFactors.mpr ⟨hpp,hd,hW.ne'⟩))]
     _=_:=prod_congr rfl (fun p hp => by
       obtain ⟨hpp,hd,_⟩:=mem_primeFactors.mp hp
       rw [zPC37 W hpp,if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)
lemma zHR1 (N:ℕ):
   ∑ n∈ IocF 0 N,recip n=(harmonic N:ℝ):=by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
 rfl
lemma zHD (hx:1≤ x) {n:ℕ} (hn:0 < n):
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-lnR x|≤1+lnR n:=by
 have hn':(0:ℝ) < n:=cast_posN.mpr hn
 by_cases h:1≤ x/(n:ℝ)
 · have hlo:=log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have hhi:=harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x≠0 by positivity) hn'.ne'] at hlo hhi
   rw [abs_le]
   constructor <;> linarith [log_natCast_nonneg n]
 · have hdiv:x/(n:ℝ) < 1:=lt_of_not_ge h
   have hfloor:⌊x/(n:ℝ)⌋₊ = 0:=Nat.floor_eq_zero.mpr hdiv
   have hle:x≤(n:ℝ):=by
     have:= (div_lt_iff₀ hn').mp hdiv
     linarith
   simp [hfloor,Rat.cast_zero,abs_neg]
   rw [abs_of_nonneg (log_nonnegR hx)]
   linarith [log_le_log (by positivity:0 < x) hle]
lemma zSI6 (hW:0 < W):
   ∃ C:ℝ,∀ x:ℝ,1≤ x →
     |(∑ d∈ IocF 0 ⌊x⌋₊,zSP3 W d) -
       (W.totient:ℝ)/W*lnR x|≤ C:=by
 let g:=zPC30 W
 have hg:=zPC38 hW
 refine ⟨∑' n:ℕ,|g n| *(1+lnR n),fun x hx => ?_⟩
 let F:ℕ → ℝ:=fun n => g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊,F n=0:=by
   intro n hn
   by_cases hn₀:n=0
   · simp [F,g,hn₀]
   · have hgt:⌊x⌋₊ < n:=by
       have:=pos_of_ne_zeroN hn₀
       simp only [memIocF] at hn
       omega
     have hlt:= (Nat.floor_lt (by positivity:0≤ x)).mp hgt
     have hdiv:x/(n:ℝ) < 1:=by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN hn₀)),one_mul]
       exact hlt
     simp [F,Nat.floor_eq_zero.mpr hdiv]
 have he:(∑ d∈ IocF 0 ⌊x⌋₊,zSP3 W d)=∑' n,F n:=by
   rw [tsum_eq_sum hz,← zPC32 W,sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (fun n _ => ?_)
   change _=g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [zHR1,Nat.floor_div_natCast]
 have hsum:= (zPC39 hW).of_norm.mul_right (lnR x)
 rw [he,← zPC40 hW,← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
 have hpoint:∀ n:ℕ,
     ‖F n-g n*lnR x‖ ≤ |g n| *(1+lnR n):=by
   intro n
   rw [norm_eq_absR]
   rw [← mul_sub,abs_mul]
   by_cases hn:n=0
   · simp [g,hn]
   exact mulL_le (zHD hx (pos_of_ne_zeroN hn)) (abs_nonneg _)
 have hn:=hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
 rw [← norm_eq_absR]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)
lemma zCD2 (hd:0 < d) (hdN:d≤ N):
   (N:ℝ)/(d:ℝ)≤2*((N/d:ℕ):ℝ):=by
 have hd':(0:ℝ) < d:=cast_posN.mpr hd
 rw [div_le_iff₀ hd']
 have hq:1≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using hdN)
 have hdq:d≤ N/d*d:=by simpa using Nat.mul_le_mul_right d hq
 have hmod:=mod_ltN N hd
 have hdecomp:=div_add_modN N d
 have hle:N≤2*(N/d*d):=by
   rw [mul_comm d (N/d)] at hdecomp
   omega
 exact_mod_cast (show N≤2*(N/d)*d by rwa [mul_assoc])
lemma zSP8 (N:ℕ) (hN:0 < N):
   ∑ p∈(IocF 0 N).filter Nat.Prime,lnR p/(p:ℝ)≤2*lnR N:=by
 classical
 have he:∑ d∈ IocF 0 N,vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n∈ IocF 0 N,lnR n:=by
   rw [← sum_Ioc_mul_zeta_eq_sum,vonMangoldt_mul_zeta]
   rfl
 have hN':(0:ℝ) < N:=cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ hN'
 rw [mul_sum]
 calc
   ∑ p∈(IocF 0 N).filter Nat.Prime,(N:ℝ)*(lnR p/(p:ℝ)) ≤
       ∑ d∈ IocF 0 N,2*(vonMangoldt d*((N/d:ℕ):ℝ)):=by
     refine (sum_le_sum (fun p hp => ?_)).trans
       (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
         mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (cast_nonneg _))))
     obtain ⟨hpd,hprime⟩:=mem_filter.mp hp
     rw [← mul_div_assoc,mul_comm (N:ℝ),mul_div_assoc,← vonMangoldt_apply_prime hprime]
     have h:=mulL_le
       (zCD2 hprime.pos (memIocF.mp hpd).2) (vonMangoldt_nonneg (n:=p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _=2*∑ n∈ IocF 0 N,lnR n:=by rw [← mul_sum,he]
   _≤(N:ℝ)*(2*lnR N):=by
     have h:=sum_le_sum (s:=IocF 0 N) (g:=fun _ => lnR N)
       (fun n hn => log_le_log (cast_posN.mpr (memIocF.mp hn).1)
         (cast_le.mpr (memIocF.mp hn).2))
     simp [sum_const,Nat.card_Ioc,nsmul_eq_mul] at h
     linarith
lemma zPW1 {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i∈ S,0≤ w i):
   ∑ t∈ S.powerset,(∏ i∈ t,w i)*(∑ i∈ t,L i) =
     (∏ i∈ S,(1+w i))*∑ i∈ S,w i*L i/(1+w i):=by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha,prod_insert ha,sum_insert ha]
   have hins:∀ t∈ S.powerset,
       (∏ i∈ insert a t,w i)*(∑ i∈ insert a t,L i) =
         w a*((∏ i∈ t,w i)*(∑ i∈ t,L i))+w a*L a*(∏ i∈ t,w i):=by
     intro t ht
     have hat:a ∉ t:=fun h => ha (mem_powerset.mp ht h)
     rw [prod_insert hat,sum_insert hat]
     ring
   rw [sum_congr rfl hins,sum_add_distrib,← mul_sum,← mul_sum,
     ih (fun i hi => hw i (mem_insert_of_memF hi)),← prod_one_add]
   have hn:1+w a≠0:=by linarith [hw a (mem_insert_selfF a S)]
   have hcancel:(1+w a)*(w a*L a/(1+w a))=w a*L a:=by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i∈ S,(1+w i)),mul_assoc,mul_add,hcancel]
   ring
lemma zSP9 {s:Finset ℕ} (hprime:∀ p∈ s,p.Prime) (hW:∀ p∈ s,¬ p∣ W):
   zSP3 W (∏ p∈ s,p)=∏ p∈ s,((p:ℝ)-1)⁻¹:=by
 rw [(zSP4 W).map_prod_of_prime s hprime]
 exact prod_congr rfl (fun p hp => by rw [zSP6 W (hprime p hp),if_neg (hW p hp)])
lemma zSS4 (hp:∀ p∈ T,p.Prime) (hc:∀ p∈ T,¬ p∣ W) {x:ℝ}:
   ∑ s∈ T.powerset.filter (fun s:Finset ℕ => (∏ p∈ s,(p:ℝ))≤ x),
       ∏ p∈ s,((p:ℝ)-1)⁻¹ ≤
     ∑ d∈ IocF 0 ⌊x⌋₊,zSP3 W d:=by
 classical
 let S:=T.powerset.filter (fun s:Finset ℕ => (∏ p∈ s,(p:ℝ))≤ x)
 let g:Finset ℕ → ℕ:=fun s => ∏ p∈ s,p
 have hprime:∀ s∈ S,∀ p∈ s,p.Prime:=
   fun s hs p hps => hp p (mem_powerset.mp (mem_filter.mp hs).1 hps)
 have hg:Set.InjOn g S:=by
   intro s hs t ht he
   simpa only [g,primeFactors_prod (hprime s hs),primeFactors_prod (hprime t ht)]
     using congrArg Nat.primeFactors he
 have hsub:S.image g ⊆ IocF 0 ⌊x⌋₊:=by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s,hs,rfl⟩
   refine memIocF.mpr ⟨prod_pos (fun p hp => (hprime s hs p hp).pos),le_floor ?_⟩
   rw [show g s=∏ p∈ s,p from rfl,cast_prod]
   exact (mem_filter.mp hs).2
 calc
   _=∑ s∈ S,zSP3 W (g s):=by
     refine sum_congr rfl (fun s hs => ?_)
     exact (zSP9 (hprime s hs) (fun p hp =>
       hc p (mem_powerset.mp (mem_filter.mp hs).1 hp))).symm
   _=∑ a∈ S.image g,zSP3 W a:= (sum_image hg).symm
   _≤_:=sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
     change 0≤ if Squarefree n∧n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)
lemma zSE2 {W:ℕ} (hW:0 < W):
   ∃ C:ℝ,∀ R:ℝ,2≤ R →
     ∏ p∈((IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*lnR R+C:=by
 classical
 obtain ⟨C,hC⟩:=zSI6 hW
 refine ⟨2*C,fun R hR => ?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p∣ W
 let w:ℕ → ℝ:=fun p => ((p:ℝ)-1)⁻¹
 let A:= ∏ p∈ T,(1+w p)
 let weight:Finset ℕ → ℝ:=fun s => ∏ p∈ s,w p
 let value:Finset ℕ → ℝ:=fun s => ∏ p∈ s,(p:ℝ)
 have hp:∀ p∈ T,p.Prime:=fun p hp => (mem_filter.mp hp).2.1
 have hc:∀ p∈ T,¬ p∣ W:=fun p hp => (mem_filter.mp hp).2.2
 have hw:∀ p∈ T,0≤ w p:=by
   intro p h
   have h':(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
   exact inv_nonneg.mpr (by linarith)
 have hA:0≤ A:=prod_nonneg (fun p h => by linarith [hw p h])
 have hAeq:∑ s∈ T.powerset,weight s=A:= (prod_one_add T).symm
 have hm:∑ s∈ T.powerset,weight s*lnR (value s) =
     A*∑ p∈ T,lnR p/(p:ℝ):=by
   calc
     _=∑ s∈ T.powerset,weight s*(∑ p∈ s,lnR p):=by
       refine sum_congr rfl (fun s hs => ?_)
       rw [Real.log_prod (fun p h => cast_ne_zero.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _=A*∑ p∈ T,w p*lnR p/(1+w p):=
       zPW1 T w (fun p => lnR p) hw
     _=_:=by
       congr 1
       refine sum_congr rfl (fun p h => ?_)
       have h2:(2:ℝ)≤ p:=by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*lnR p/(1+((p:ℝ)-1)⁻¹)=_
       have he:1+((p:ℝ)-1)⁻¹=p/((p:ℝ)-1):=by
         field_simp [show (p:ℝ)-1≠0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ)≠0 by linarith,show (p:ℝ)-1≠0 by linarith]
 have hlog:0 < lnR R:=log_posR (by linarith)
 have hprimeSum:∑ p∈ T,lnR p/(p:ℝ)≤2*lnR R:=by
   have hN1:1 ≤ ⌊R⌋₊:=le_floor (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime:=
     fun p h => mem_filter.mpr ⟨mem_of_mem_filter p h,hp p h⟩
   exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
     div_nonneg (log_natCast_nonneg p) (cast_nonneg _))).trans
     ((zSP8 ⌊R⌋₊ hN1).trans (mulL_le
       (log_le_log (cast_posN.mpr hN1) (floor_le (by linarith))) (by norm_num)))
 let bad:=T.powerset.filter (fun s => ¬ value s≤ R^4)
 have hbad:∑ s∈ bad,weight s≤ A/2:=by
   have hh:(4*lnR R)*∑ s∈ bad,weight s≤ A*(2*lnR R):=by
     rw [mul_sum]
     calc
       _≤∑ s∈ bad,weight s*lnR (value s):=by
         refine sum_le_sum (fun s hs => ?_)
         obtain ⟨hS,hlt⟩:=mem_filter.mp hs
         have hlt':=lt_of_not_ge hlt
         have hpow:0 < R^(4:ℕ):=by positivity
         have hle:=log_le_log hpow hlt'.le
         rw [log_powR] at hle
         rw [mul_comm (4*lnR R)]
         exact mulL_le hle
           (prod_nonneg (fun p hp => hw p (mem_powerset.mp hS hp)))
       _≤∑ s∈ T.powerset,weight s*lnR (value s):=by
         refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s hs _ => ?_)
         have hsT:=mem_powerset.mp hs
         refine mul_nonneg (prod_nonneg (fun p hp => hw p (hsT hp))) (log_nonnegR ?_)
         exact Finset.one_le_prod (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
       _≤_:=hm.trans_le (mulL_le hprimeSum hA)
   apply le_of_mul_le_mul_left (a:=4*lnR R) _ (by positivity)
   calc _≤_:=hh
        _=_:=by ring
 have hsplit:(∑ s∈ T.powerset.filter (fun s => value s≤ R^4),weight s) +
     (∑ s∈ bad,weight s)=A:=by
   rw [show bad=T.powerset.filter (fun s => ¬ value s≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not,hAeq]
 have hpow:(1:ℝ)≤ R^(4:ℕ):=one_le_pow₀ (by linarith)
 have hsmall:=zSS4 (W:=W) (x:=R^4) hp hc
 have hmain:= (abs_le.mp (hC (R^(4:ℕ)) hpow)).2
 rw [log_powR] at hmain
 linarith only [hbad,hsplit,hsmall,hmain]
lemma zAP {ι:Type*} (s:Finset ι) (f g:ι → ℝ):
   |(∏ i∈ s,f i)-∏ i∈ s,g i| ≤
     (∏ i∈ s,(|g i|+|f i-g i|))-∏ i∈ s,|g i|:=by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [prod_insert ha,prod_insert ha,prod_insert ha,prod_insert ha]
   let D:= (∏ i∈ s,(|g i|+|f i-g i|))-∏ i∈ s,|g i|
   have ha':|f a| ≤ |g a|+|f a-g a|:=by
     have h:=abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a)=f a by ring] at h
   have hcalc:f a*(∏ i∈ s,f i)-g a*(∏ i∈ s,g i) =
       f a*((∏ i∈ s,f i)-∏ i∈ s,g i)+(f a-g a)*(∏ i∈ s,g i):=by ring
   rw [hcalc]
   calc
     _ ≤ |f a*((∏ i∈ s,f i)-∏ i∈ s,g i)| +
         |(f a-g a)*(∏ i∈ s,g i)|:=abs_add_le _ _
     _≤(|g a|+|f a-g a|)*D+|f a-g a| *(∏ i∈ s,|g i|):=by
       rw [abs_mul,abs_mul,Finset.abs_prod]
       exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
     _=_:=by unfold D; ring
lemma zPA {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i∈ s,1≤ b i) (hδ:∀ i∈ s,0≤δ i):
   (∏ i∈ s,(b i+δ i))-∏ i∈ s,b i ≤
     (∏ i∈ s,b i)*(Real.exp (∑ i∈ s,δ i)-1):=by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub,mul_one,sub_add_cancel,Real.exp_sum,← prod_mul_distrib]
 refine prod_le_prod (fun i hi => by linarith [hb i hi,hδ i hi]) (fun i hi => ?_)
 calc
   b i+δ i≤ b i*(1+δ i):=by nlinarith [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
   _≤_:=mulL_le
     (by simpa [add_comm] using Real.add_one_le_exp (δ i)) (by linarith [hb i hi])
lemma zAS {α:ι → Type*} [∀ i,Fintype (α i)] (f g:∀ i,α i → ℝ)
   (w:(∀ i,α i) → ℝ) (C:ℝ) (hC₀:0≤ C) (hC:∀ a,|w a|≤ C)
   (b δ:ι → ℝ) (hb:∀ i,b i=∑ a:α i,|g i a|)
   (hδ:∀ i,δ i=∑ a:α i,|f i a-g i a|) (hb₁:∀ i,1≤ b i):
   |(∑ a:∀ i,α i,w a*∏ i,f i (a i)) -
     ∑ a:∀ i,α i,w a*∏ i,g i (a i)| ≤
     C*(∏ i,b i)*(Real.exp (∑ i,δ i)-1):=by
 classical
 let u:(∀ i,α i) → ℝ:=fun a =>
   (∏ i,(|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i,|g i (a i)|
 have hu:∀ a,|(∏ i,f i (a i))-∏ i,g i (a i)|≤ u a:=
   fun a => zAP univF (fun i => f i (a i)) (fun i => g i (a i))
 have htail:∑ a:∀ i,α i,u a≤(∏ i,b i)*(Real.exp (∑ i,δ i)-1):=by
   simp only [u,sum_sub_distrib]
   rw [← prod_sumT (fun i (a:α i) => |g i a|+|f i a-g i a|),
     ← prod_sumT (fun i (a:α i) => |g i a|)]
   simp only [sum_add_distrib,← hb,← hδ]
   exact zPA _ _ _ (fun i _ => hb₁ i)
     (fun i _ => hδ i ▸ sum_nonneg (fun _ _ => abs_nonneg _))
 rw [← sum_sub_distrib]
 calc
   _≤∑ a:∀ i,α i,|w a*(∏ i,f i (a i))-w a*(∏ i,g i (a i))|:=
     abs_sum_le_sum_abs _ _
   _≤∑ a:∀ i,α i,C*u a:=by
     refine sum_le_sum (fun a _ => ?_)
     rw [← mul_sub,abs_mul]
     exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
   _≤_:=by rw [← mul_sum,mul_assoc]; exact mulL_le htail hC₀
lemma zIS (D n:ℕ) (hD:0 < D):
   ∑ j∈ rangeF n,((D+j+1:ℕ):ℝ)⁻¹^2≤(D:ℝ)⁻¹:=by
 have hstrong:∑ j∈ rangeF n,((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:=by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [sum_range_succ]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):=by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):=by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:=by
       field_simp
       push_cast
       ring
     have hmono:=
       inv_anti₀ ha (cast_le.mpr (le_succN _))
     have hstep:=mulR_le hmono (inv_nonneg.mpr hb.le)
     rw [← he,← sq] at hstep
     rw [show D+(n+1)=D+n+1 by omega]
     exact (add_le_add ih hstep).trans_eq (by ring)
 exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (cast_nonneg _)))
def zSM4 {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι:=
 m.elim a (fun i => a.erase i)
lemma zSM5 {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):
   zSM4 m a ⊆ a:=by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _
def zSK1 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ:=
 if ab.1.card≤1∧ab.2.card≤1 then
   let a:=zSM4 m ab.1
   let b:=zSM4 m ab.2
   let q:=m.elim p (fun _ => p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0
def zSD3 {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ:=
 if zSM4 m ab.1=zSM4 m ab.2 then
   w^(ab.1.card+ab.2.card-(zSM4 m ab.1).card)
 else 0
lemma zSK2 {ι:Type*} [DecidableEq ι] {p:ℝ} (hp:3≤ p) (m:Option ι) (ab:Finset ι × Finset ι):
   |zSK1 p m ab-zSD3 ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):=by
 obtain ⟨a,b⟩:=ab
 let w:= (p-1)⁻¹
 let a':=zSM4 m a
 let b':=zSM4 m b
 let q:=m.elim p (fun _ => p-1)
 have hq:0 < q:=by cases m <;> dsimp [q] <;> linarith
 have hw₀:0 < w:=inv_pos.mpr (by linarith)
 have hw₁:w≤1:=inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card≤ a.card:=card_le_cardF (zSM5 _ _)
 have hb:b'.card≤ b.card:=card_le_cardF (zSM5 _ _)
 have hia:(a' ∩ b').card≤ a'.card:=card_le_cardF Finset.inter_subset_left
 have hib:(a' ∩ b').card≤ b'.card:=card_le_cardF Finset.inter_subset_right
 have hsquare:0≤ w^2:=sq_nonneg w
 change |(if a.card≤1∧b.card≤1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' = b' then w^(a.card+b.card-a'.card) else 0)|≤2*w^2
 by_cases hvalid:a.card≤1∧b.card≤1
 · rw [if_pos hvalid]
   obtain hzero | hone | htwo:a'.card+b'.card=0 ∨ a'.card+b'.card=1 ∨
       a'.card+b'.card=2:=by omega
   · have ha₀:a'.card=0:=by omega
     have hb₀:b'.card=0:=by omega
     have he:a' = b':= (Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
     have hi:(a' ∩ b').card=0:=by omega
     rw [hzero,hi,if_pos he,ha₀]
     simp
     linarith only [hsquare]
   · have hi:(a' ∩ b').card=0:=by omega
     have he:a'≠ b':=by intro he; rw [he] at hone; omega
     simp [hone,hi,if_neg he,abs_mul,abs_of_pos (pow_pos hw₀ _)]
     have hcoef:|1+-p/q|≤ w:=by
       cases m with
       | none => dsimp [q]; rw [neg_div,div_self (by linarith),add_neg_cancel,abs_zero]; exact hw₀.le
       | some i =>
         change |1+-p/(p-1)|≤(p-1)⁻¹
         have heq:1+-p/(p-1) =-(p-1)⁻¹:=by
           field_simp [show p-1≠0 by linarith]
           ring
         rw [heq,abs_neg,abs_of_pos hw₀]
     have hexp:2≤ a.card+b.card+1:=by omega
     calc
       _≤ w^(a.card+b.card)*w:=mulL_le hcoef (by positivity)
       _=w^(a.card+b.card+1):= (pow_succ _ _).symm
       _≤ w^2:=pow_le_pow_of_le_one hw₀.le hw₁ hexp
       _≤_:=by linarith
   · have ha₁:a'.card=1:=by omega
     have hb₁:b'.card=1:=by omega
     have hab:a.card+b.card=2:=by omega
     rw [htwo,hab,ha₁]
     norm_num only [Nat.reduceSubDiff,pow_one,Nat.cast_ofNat]
     by_cases he:a' = b'
     · have hi:(a' ∩ b').card=1:=by rw [he,Finset.inter_self,hb₁]
       rw [if_pos he,hi,cast_one,mul_one]
       have hwi:w^2*(p-1)=w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
       have heq:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):=by
         rw [mul_sub,hwi]
       rw [heq,abs_mul,abs_of_nonneg hsquare]
       have hcoef:|1+(p^2-p*2)/q-(p-1)|≤1:=by
         have hp':0 < p-1:=by linarith
         cases m <;> dsimp [q] <;> rw [abs_le] <;> constructor <;>
           field_simp [show 0 < p by linarith,hp'] <;> nlinarith
       exact (mulL_le hcoef hsquare).trans (by linarith)
     · have hi:(a' ∩ b').card=0:=by
         by_contra h
         exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega:
           a'.card≤(a' ∩ b').card)).symm.trans
           (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega:
             b'.card≤(a' ∩ b').card)))
       rw [if_neg he,hi,cast_zero,mul_zero,zero_sub,sub_zero,abs_mul,abs_of_nonneg hsquare]
       have hratio:1≤ p/q∧p/q≤3/2:=by
         have hlo:q≤ p:=by cases m <;> dsimp [q] <;> linarith
         have hhi:p≤3/2*q:=by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using hlo),(div_le_iff₀ hq).mpr hhi⟩
       have hcoef:|1+-(p*2)/q|≤2:=by
         rw [neg_div,mul_comm p (2:ℝ),mul_div_assoc,abs_le]
         constructor <;> linarith [hratio.1,hratio.2]
       simpa only [mul_comm (w^2)] using mulL_le hcoef hsquare
 · rw [if_neg hvalid]
   by_cases he:a' = b'
   · have hexp:2≤ a.card+b.card-a'.card:=by
       rw [← he] at hb
       omega
     rw [if_pos he,zero_sub,abs_neg,abs_of_pos (pow_pos hw₀ _)]
     exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
   · rw [if_neg he,sub_zero,abs_zero]
     positivity
lemma zSD4 {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0≤ zSD3 w m ab:=by
 unfold zSD3
 split
 · exact pow_nonneg hw _
 · exact le_rfl
lemma zSP10 (w:ℝ):
   (∑ a:Finset ι,w^a.card)=(1+w)^Fintype.card ι:=by
 calc
   _=∑ a∈(univF:Finset ι).powerset,∏ _i∈ a,w:=by simp only [Finset.powerset_univ,prod_const]
   _=∏ _i:ι,(1+w):= (prod_one_add _).symm
   _=_:=by rw [prod_const,card_univ]
lemma zEE9 {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι):
   b.erase i=a.erase i↔ b=a.erase i ∨ b=insert i (a.erase i):=by
 constructor
 · intro h
   by_cases hi:i∈ b
   · right
     rw [← h,Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h,Finset.erase_idem]
   · rw [h,Finset.erase_insert (Finset.notMem_erase _ _)]
lemma zSD5 (w:ℝ) (m:Option ι) (a:Finset ι):
   (∑ b:Finset ι,zSD3 w m (a,b)) =
     w^a.card*m.elim 1 (fun _ => 1+w):=by
 classical
 cases m with
 | none =>
   simp [Option.elim_none]
   rw [sum_eq_single a]
   · simp [zSD3,zSM4]
   · intro b _ hb
     exact if_neg (Ne.symm hb)
   · simp
 | some i =>
   let a₀:=a.erase i
   let a₁:=insert i a₀
   have h₀:i ∉ a₀:=Finset.notMem_erase _ _
   have h₁:i∈ a₁:=mem_insert_selfF _ _
   have hne:a₀≠ a₁:=fun he => h₀ (he.symm ▸ h₁)
   have he₀:a₀.erase i=a₀:=erase_eq_of_notMem h₀
   have he₁:a₁.erase i=a₀:=Finset.erase_insert h₀
   have hcard:a₁.card=a₀.card+1:=Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀,a₁}) (s₂:=univF) (subset_univ _)]
   · rw [sum_insert (by simpa using hne),Finset.sum_singleton]
     change (if a₀=a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀=a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [if_pos he₀.symm,if_pos he₁.symm,hcard,
       show a.card+(a₀.card+1)-a₀.card=a.card+1 by omega,
       add_sub_cancelN,pow_succ,mul_add,mul_one]
   · intro b _ hb
     apply if_neg
     intro h
     have he:b.erase i=a.erase i:=h.symm
     exact hb (by simpa [a₀,a₁] using (zEE9 i a b).mp he)
lemma zSD6 {w:ℝ} (hw:0≤ w)
   (m:Option ι):
   (∑ ab:Finset ι × Finset ι,|zSD3 w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (fun _ => 1)):=by
 simp only [abs_of_nonneg (zSD4 hw _ _),sum_prod_type,
   zSD5,← sum_mul,zSP10]
 cases m <;> simp [pow_succ]
lemma zSK3 {p:ℝ} (hp:3≤ p)
   (m:Option ι):
   (∑ ab:Finset ι × Finset ι,|zSK1 p m ab-zSD3 ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):=by
 calc
   _≤∑ _ab:Finset ι × Finset ι,2*((p-1)⁻¹)^(2:ℕ):=
     sum_le_sum (fun ab _ => zSK2 hp m ab)
   _=_:=by rw [sum_const,card_univ,nsmul_eq_mul]; ring
lemma zSI7 (D N:ℕ) (hD:0 < D):
   (∑ j∈ IocF D N,((j:ℝ)⁻¹)^2)≤(D:ℝ)⁻¹:=by
 have he:(∑ j∈ IocF D N,((j:ℝ)⁻¹)^2) =
     ∑ j∈ rangeF (N-D),(((D+j+1:ℕ):ℝ)⁻¹)^2:=by
   symm
   refine sum_nbij' (fun j => D+j+1) (fun j => j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have hj':=mem_rangeF.mp hj
     exact memIocF.mpr ⟨by omega,by omega⟩
   · intro j hj
     obtain ⟨hl,hu⟩:=memIocF.mp hj
     exact mem_rangeF.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl,_⟩:=memIocF.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact zIS D (N-D) hD
def sifted (W:ℕ) (R:ℝ):Finset ℕ:=
 (IocF 0 ⌊R⌋₊).filter (fun p => p.Prime ∧ ¬ p∣ W)
lemma zSP11 (hp:p∈ sifted W R):
   p.Prime:= (mem_filter.mp hp).2.1
lemma zSN (hp:p∈ sifted W R):
   ¬ p∣ W:= (mem_filter.mp hp).2.2
def zLW (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹
lemma zLW1 (hp:p.Prime):0≤ zLW p:=by
 have hp₂:(2:ℝ)≤ p:=by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith)
lemma zSP12 {D W:ℕ} (hD:0 < D)
   (hW:∀ p≤ D,p.Prime → p∣ W) (R:ℝ):
   ∑ p∈ sifted W R,(zLW p)^2≤4/(D:ℝ):=by
 have hsub:sifted W R ⊆ IocF D ⌊R⌋₊:=by
   intro p hp
   have hbound:=lt_of_not_ge (fun h => zSN hp (hW p h (zSP11 hp)))
   exact memIocF.mpr ⟨hbound,(memIocF.mp (mem_of_mem_filter p hp)).2⟩
 have hpoint:∀ p∈ sifted W R,(zLW p)^2≤4*((p:ℝ)⁻¹)^2:=by
   intro p hp
   have hp₂:(2:ℝ)≤ p:=by exact_mod_cast (zSP11 hp).two_le
   have hp₀:(0:ℝ) < p:=by linarith
   have hle:zLW p≤2*(p:ℝ)⁻¹:=by
     unfold zLW
     rw [inv_eq_one_div,inv_eq_one_div,mul_one_div,div_le_div_iff₀ (by linarith) hp₀,one_mul]
     linarith
   have hs:=pow_le_pow_left₀ (zLW1 (zSP11 hp)) hle 2
   exact hs.trans_eq (by ring)
 calc
   _≤∑ p∈ sifted W R,4*((p:ℝ)⁻¹)^2:=sum_le_sum hpoint
   _≤∑ p∈ IocF D ⌊R⌋₊,4*((p:ℝ)⁻¹)^2:=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
   _≤_:=by
     rw [← mul_sum,div_eq_mul_inv]
     exact mulL_le (zSI7 D ⌊R⌋₊ hD) (by norm_num)
lemma zGS {D W:ℕ} (hD:2≤ D) (hW:∀ p≤ D,p.Prime → p∣ W) (R:ℝ) (m:Option ι)
   (v:(sifted W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0≤ C)
   (hv:∀ a,|v a|≤ C):
   |(∑ a:sifted W R → Finset ι × Finset ι,v a*∏ p:sifted W R,zSK1 p m (a p)) -
     ∑ a:sifted W R → Finset ι × Finset ι,
       v a*∏ p:sifted W R,zSD3 (zLW p) m (a p)| ≤
   C*(∏ p∈ sifted W R,(1+zLW p))^(Fintype.card ι+m.elim 0 (fun _ => 1)) *
     (Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):=by
 classical
 let T:=sifted W R
 let K:ℝ:=Fintype.card (Finset ι × Finset ι)
 let n:=Fintype.card ι+m.elim 0 (fun _ => 1)
 let b:T → ℝ:=fun p => (1+zLW p)^n
 let δ:T → ℝ:=fun p => ∑ ab:Finset ι × Finset ι,
   |zSK1 (p:ℕ) m ab-zSD3 (zLW p) m ab|
 have hb:∀ p:T,1≤ b p:=fun p => one_le_pow₀
   (by linarith [zLW1 (zSP11 p.2)])
 have h:=zAS (ι:=T) (α:=fun _ => Finset ι × Finset ι)
   (fun p => zSK1 (p:ℕ) m) (fun p => zSD3 (zLW p) m)
   v C hC hv b δ (fun p => (zSD6
     (zLW1 (zSP11 p.2)) m).symm) (fun _ => rfl) hb
 have hδ:∑ p:T,δ p≤8*K/(D:ℝ):=by
   calc
     _≤∑ p:T,(2*K)*(zLW p)^2:=by
       refine sum_le_sum (fun p _ => ?_)
       have hprime:=zSP11 p.2
       have hdvd:=zSN p.2
       have hgt:=lt_of_not_ge (fun he => hdvd (hW p he hprime))
       have hp3:3≤(p:ℕ):=by omega
       exact zSK3 (by exact_mod_cast hp3) m
     _=2*K*∑ p∈ T,(zLW p)^2:=by
       rw [← mul_sum]
       exact congrArg (fun x:ℝ => 2*K*x)
         (Finset.sum_subtype T (fun _ => Iff.rfl) (fun p => (zLW p)^2)).symm
     _≤2*K*(4/(D:ℝ)):=mulL_le
       (zSP12 (by omega) hW R) (mul_nonneg (by norm_num) (cast_nonneg _))
     _=_:=by ring
 have he:(∏ p:T,b p)=(∏ p∈ T,(1+zLW p))^n:=by
   rw [← prod_pow]
   exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => (1+zLW p)^n)).symm
 rw [he] at h
 exact h.trans (mulL_le
   (sub_le_sub_right (exp_le_exp.mpr hδ) 1)
   (mul_nonneg hC (pow_nonneg (prod_nonneg (fun p hp =>
     by linarith [zLW1 (zSP11 hp)])) _)))
def primeLog (n:ℕ):ℝ:=if n.Prime then lnR n else 0
lemma zPL6 {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i,(n i).Prime → lnR (n i)≤ L):
   ∑ i:ι,primeLog (n i) ≤
     (((univF:Finset ι).filter fun i => (n i).Prime).card:ℝ)*L:=by
 unfold primeLog
 rw [← sum_filter]
 calc
   _≤∑ _i∈(univF:Finset ι).filter (fun i => (n i).Prime),L:=
     sum_le_sum (fun i hi => hL i (mem_filter.mp hi).2)
   _=_:=by rw [sum_const,nsmul_eq_mul]
def zBU (R:ℝ) (j:Fin L):ℝ:=
 R^(((j.val+1:ℕ):ℝ)/L)
def zBL (R:ℝ) (j:Fin L):ℝ:=
 R^((j.val:ℝ)/L)
def zLB (R:ℝ) (j:Fin L):Finset ℕ:=
 IocF (if j.val=0 then 0 else ⌊zBL R j⌋₊) ⌊zBU R j⌋₊
lemma zBL1 (hR:1≤ R) (j:Fin L):
   zBL R j≤ zBU R j:=by
 unfold zBL zBU
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast le_succN j.val) (cast_nonneg L))
lemma zBU1 (hR:1≤ R) (j:Fin L):
   zBU R j≤ R:=by
 unfold zBU
 conv_rhs => rw [← rpow_one R]
 exact rpow_le_rpow_of_exponent_le hR ((div_le_one₀ (cast_posN.mpr
   (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))
lemma zLB1 (hR:1≤ R) (j:Fin L):
   zLB R j ⊆ IocF 0 ⌊R⌋₊:=by
 intro n hn
 obtain ⟨hlo,hhi⟩:=memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt hlo,
   hhi.trans (floor_mono (zBU1 hR j))⟩
lemma zLB2 (hR:1≤ R) {i j:Fin L} (hij:i≠ j):
   Disjoint (zLB R i) (zLB R j):=by
 suffices H:∀ a b:Fin L,a < b → Disjoint (zLB R a) (zLB R b) by
   obtain h | h:=lt_or_gt_of_ne hij
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have hab:=h
 have hb:b.val≠0:=by omega
 unfold zLB
 rw [if_neg hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply floor_mono
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast Nat.succ_le_of_lt hab) (cast_nonneg L))
lemma zLB3 {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i,((a i).val+1)≤ L) (hn:∀ i,n i∈ zLB R (a i)):
   (∏ i,(n i:ℝ))≤ R:=by
 have hR₀:0 < R:=by linarith
 have hexp:(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ))≤1:=by
   rw [← sum_div,div_le_one₀ (cast_posN.mpr hL),← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _≤∏ i,zBU R (a i):=by
     refine prod_le_prod (fun i _ => cast_nonneg _) (fun i _ => ?_)
     exact (cast_le.mpr (memIocF.mp (hn i)).2).trans
       (floor_le (rpow_nonneg hR₀.le _))
   _=R^(∑ i,(((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos hR₀ _ _).symm
   _≤ R:= (rpow_le_rpow_of_exponent_le hR hexp).trans_eq (rpow_one _)
lemma zLB4 (hW:0 < W):
   ∃ C:ℝ,0≤ C ∧ ∀ {L:ℕ} (R:ℝ),1≤ R → ∀ j:Fin L,
     |(∑ d∈ zLB R j,zSP3 W d) -
       (W.totient:ℝ)/(W:ℝ)*lnR R/(L:ℝ)|≤ C:=by
 obtain ⟨C,hC⟩:=zSI6 hW
 have hC₀:0≤ C:= (abs_nonneg _).trans (hC 1 le_rfl)
 refine ⟨2*C,by linarith,fun {L} R hR j => ?_⟩
 have hR₀:0 < R:=by linarith
 have hL:(0:ℝ) < L:=cast_posN.mpr (Nat.zero_lt_of_lt j.isLt)
 have hlo:1≤ zBL R j:=
   one_le_rpow hR (div_nonneg (cast_nonneg _) hL.le)
 have hhi:1≤ zBU R j:=hlo.trans (zBL1 hR j)
 let f:ℝ → ℝ:=fun x => ∑ d∈ IocF 0 ⌊x⌋₊,zSP3 W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (zBU R j)-ρ*lnR (zBU R j)|≤ C:=hC _ hhi
 have hl:|f (zBL R j)-ρ*lnR (zBL R j)|≤ C:=hC _ hlo
 have hlog:lnR (zBU R j)-lnR (zBL R j)=lnR R/(L:ℝ):=by
   unfold zBU zBL
   rw [log_rpow hR₀,log_rpow hR₀,Nat.cast_add,cast_one]
   field_simp
   ring
 by_cases hj:j.val=0
 · have he:lnR (zBU R j)=lnR R/(L:ℝ):=by
     unfold zBU
     rw [log_rpow hR₀,hj]
     push_cast
     ring
   rw [zLB,if_pos hj]
   change |f (zBU R j)-ρ*lnR R/(L:ℝ)|≤_
   rw [mul_div_assoc,← he]
   exact hh.trans (by linarith)
 · rw [zLB,if_neg hj]
   have he:∑ d∈ IocF ⌊zBL R j⌋₊ ⌊zBU R j⌋₊,zSP3 W d =
       f (zBU R j)-f (zBL R j):=by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (floor_mono (zBL1 hR j)),sum_union
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl),add_sub_cancel_left]
   rw [he]
   rw [mul_div_assoc,← hlog,mul_sub]
   have he':f (zBU R j)-f (zBL R j) -
       (ρ*lnR (zBU R j)-ρ*lnR (zBL R j)) =
       (f (zBU R j)-ρ*lnR (zBU R j)) -
       (f (zBL R j)-ρ*lnR (zBL R j)):=by ring
   rw [he']
   have htri:=abs_sub_le (f (zBU R j)-ρ*lnR (zBU R j)) 0
     (f (zBL R j)-ρ*lnR (zBL R j))
   simp only [sub_zero,zero_sub,abs_neg] at htri
   exact htri.trans (by linarith only [hh,hl])
def subsetProd (s:Finset T):ℕ:=
 ∏ p∈ s,(p:ℕ)
def subsetWt (s:Finset T):ℝ:=
 ∏ p∈ s,zLW p
lemma zSS5 (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ IocF 0 ⌊R⌋₊):
   (∑ s∈(univF:Finset (Finset (sifted W R))).filter
     (fun s => subsetProd s∈ A),subsetWt s) =
       ∑ n∈ A,zSP3 W n:=by
 classical
 let T:=sifted W R
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (fun s => subsetProd s∈ A)
 have hprime:∀ s:Finset T,∀ p∈ s.map e,p.Prime:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=mem_map.mp hp
   exact zSP11 p.2
 have hndvd:∀ s:Finset T,∀ p∈ s.map e,¬ p∣ W:=by
   intro s p hp
   obtain ⟨p,_,rfl⟩:=mem_map.mp hp
   exact zSN p.2
 have hval (s:Finset T):(∏ p∈ s.map e,p)=subsetProd s:=by rw [prod_map]; rfl
 have hinj:Injective (subsetProd (T:=T)):=by
   intro s t hst
   apply Finset.map_injective e
   rw [← primeFactors_prod (hprime s),← primeFactors_prod (hprime t),hval,hval,hst]
 have hweight (s:Finset T):zSP3 W (subsetProd s)=subsetWt s:=by
   rw [← hval s,zSP9 (hprime s) (hndvd s),prod_map]
   rfl
 calc
   _=∑ s∈ S,zSP3 W (subsetProd s):=
     sum_congr rfl (fun s _ => (hweight s).symm)
   _=∑ n∈ S.image subsetProd,zSP3 W n:= (sum_image hinj.injOn).symm
   _=_:=by
     refine sum_subset (fun n hn => ?_) (fun n hn hnS => ?_)
     · obtain ⟨s,hs,rfl⟩:=mem_imageF.mp hn
       exact (mem_filter.mp hs).2
     · by_contra hne
       have hgood:Squarefree n∧n.Coprime W:=by
         by_contra h
         exact hne (by simp [zSP3,h])
       have hsub:n.primeFactors ⊆ T:=by
         intro p hp
         obtain ⟨hp',hpd,hn₀⟩:=mem_primeFactors.mp hp
         exact mem_filter.mpr ⟨memIocF.mpr ⟨hp'.pos,
           (le_of_dvdN (pos_of_ne_zeroN hn₀) hpd).trans (memIocF.mp (hA hn)).2⟩,
           hp',hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
       let s:Finset T:=T.attach.filter (fun p => (p:ℕ)∈ n.primeFactors)
       have hs:s.map e=n.primeFactors:=by
         ext p
         constructor
         · intro hx
           obtain ⟨p,hp,rfl⟩:=mem_map.mp hx
           exact (mem_filter.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p,hsub hp⟩,mem_filter.mpr
             ⟨Finset.mem_attach _ _,hp⟩,rfl⟩
       have hsn:subsetProd s=n:=by rw [← hval s,hs,Nat.prod_primeFactors_of_squarefree hgood.1]
       exact hnS (mem_imageF.mpr ⟨s,mem_filter.mpr
         ⟨mem_univF _,hsn.symm ▸ hn⟩,hsn⟩)
def zTS:
   (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
 toFun a i:= (univF.filter (fun p => i∈(a p).1),
   univF.filter (fun p => i∈(a p).2))
 invFun b p:= (univF.filter (fun i => p∈(b i).1),
   univF.filter (fun i => p∈(b i).2))
 left_inv a:=by
   funext p
   apply Prod.ext <;> ext i <;> simp
 right_inv a:=by
   funext i
   apply Prod.ext <;> ext p <;> simp
def zSD7 {ι:Type*} [DecidableEq ι] (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ:=
 if some i=m then
   (if i∈ a then w else 1)*(if i∈ b then w else 1)
 else if (i∈ a↔ i∈ b) then (if i∈ a then w else 1) else 0
lemma zSM6 {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) (i:ι):
   i∈ zSM4 m a↔ some i≠ m∧i∈ a:=by
 cases m <;> simp [zSM4]
lemma zSD8 (w:ℝ) (m:Option ι) (a b:Finset ι):
   zSD3 w m (a,b)=∏ i:ι,zSD7 w m i a b:=by
 classical
 have he:zSM4 m a=zSM4 m b ↔
     ∀ i,some i≠ m → (i∈ a↔ i∈ b):=by
   rw [Finset.ext_iff]
   simp only [zSM6]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i=m
     · simp [hi]
     · simp [hi,h i hi]
 by_cases h:zSM4 m a=zSM4 m b
 · unfold zSD3
   rw [if_pos h]
   have hpoint:∀ i:ι,zSD7 w m i a b =
       (if i∈ a then w else 1)*(if some i=m∧i∈ b then w else 1):=by
     intro i
     by_cases hi:some i=m
     · simp [zSD7,hi]
     · simp [zSD7,hi,(he.mp h) i hi]
   simp only [hpoint,prod_mul_distrib]
   rw [← prod_filter,← prod_filter]
   simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
   have hcard:(univF.filter (fun i:ι => some i=m∧i∈ b)).card =
       b.card-(zSM4 m b).card:=by
     have heq:univF.filter (fun i:ι => some i=m∧i∈ b) =
         b.filter (fun i => some i=m):=by ext i; simp [and_comm]
     rw [heq]
     have herase:b.filter (fun i => some i≠ m)=zSM4 m b:=by
       ext i
       simp [zSM6,and_comm]
     have hsplit:=Finset.card_filter_add_card_filter_not
       (s:=b) (p:=fun i => some i=m)
     rw [herase] at hsplit
     omega
   rw [hcard,← pow_add,← h]
   have hle:=h ▸ card_le_cardF (zSM5 m b)
   congr 1
   omega
 · unfold zSD3
   rw [if_neg h]
   obtain ⟨i,hn⟩:=not_forall.mp (he.not.mp h)
   have hi:some i≠ m:=fun hi => hn (fun hh => (hh hi).elim)
   have hab:¬ (i∈ a↔ i∈ b):=fun hh => hn (fun _ => hh)
   symm
   exact prod_eq_zero (mem_univF i) (by simp [zSD7,hi,hab])
def zCD3 {β ι:Type*} [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ:=
 if some i=m then (∏ p∈ st.1,w p)*(∏ p∈ st.2,w p)
 else if st.1=st.2 then ∏ p∈ st.1,w p else 0
lemma zPS5 (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι):
   (∏ p:β,zSD3 (w p) m (a p)) =
     ∏ i:ι,zCD3 w m i (zTS a i):=by
 classical
 have hc:(∏ p:β,zSD3 (w p) m (a p)) =
     ∏ p:β,∏ i:ι,zSD7 (w p) m i (a p).1 (a p).2:=by
   exact prod_congr rfl (fun p _ => zSD8 _ _ _ _)
 rw [hc,Finset.prod_comm]
 refine prod_congr rfl (fun i _ => ?_)
 let s:Finset β:=univF.filter (fun p => i∈(a p).1)
 let t:Finset β:=univF.filter (fun p => i∈(a p).2)
 change (∏ p:β,zSD7 (w p) m i (a p).1 (a p).2) =
   zCD3 w m i (s,t)
 by_cases hi:some i=m
 · simp only [zSD7,zCD3,if_pos hi,prod_mul_distrib]
   rw [← prod_filter,← prod_filter]
 · simp only [zSD7,zCD3,if_neg hi]
   have he:s=t ↔ ∀ p:β,i∈(a p).1↔ i∈(a p).2:=by
     rw [Finset.ext_iff]
     simp [s,t]
   by_cases h:s=t
   · rw [if_pos h]
     simp only [if_pos (he.mp h _)]
     rw [← prod_filter]
   · rw [if_neg h]
     obtain ⟨p,hp⟩:=not_forall.mp (he.not.mp h)
     exact prod_eq_zero (mem_univF p) (if_neg hp)
lemma zSS6 (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ):
   (∑ a:β → Finset ι × Finset ι,v (zTS a)*∏ p:β,zSD3 (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β,v b*∏ i:ι,zCD3 w m i (b i):=by
 apply sum_equivT zTS
 intro a
 rw [zPS5]
def zRR (N q a:ℕ):Finset ℕ:=
 (rangeF (N+1)).filter (fun n => n ≡ a [MOD q])
lemma zRR1 {N q a:ℕ} (hq:0 < q):
   N/q≤(zRR N q a).card∧(zRR N q a).card≤ N/q+1:=by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (fun j => q*j+a % q) (fun j hj => ?_) ?_
   · change q*j+a % q∈ zRR N q a
     have hj':=mem_rangeF.mp hj
     have hm:=mod_ltN a hq
     have hmul:q*(j+1)≤ q*(N/q):=Nat.mul_le_mul_left q (by omega)
     have hle:=div_add_modN N q
     refine mem_filter.mpr ⟨mem_rangeF.mpr ?_,?_⟩
     · rw [Nat.mul_succ] at hmul
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q=q*j+a % q at h
     have hmul:q*i=q*j:=by omega
     exact Nat.eq_of_mul_eq_mul_left hq hmul
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (fun n => n/q) (fun n hn => ?_) ?_
   · have hn':=mem_rangeF.mp (mem_filter.mp hn).1
     exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q=n/q at h
     have he:m % q=n % q:=
       (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
     rw [← div_add_modN m q,← div_add_modN n q,h,he]
lemma zRR2 (hx:0≤ x) {q a:ℕ} (hq:0 < q):
   |((zRR ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)|≤1:=by
 obtain ⟨hl,hu⟩:=zRR1 (N:= ⌊x⌋₊) (a:=a) hq
 have hnn:0≤ x/(q:ℝ):=div_nonneg hx (cast_nonneg q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have hrl:(↑⌊x/(q:ℝ)⌋₊:ℝ)≤(zRR ⌊x⌋₊ q a).card:=by exact_mod_cast hl
 have hru:((zRR ⌊x⌋₊ q a).card:ℝ)≤↑⌊x/(q:ℝ)⌋₊+1:=by exact_mod_cast hu
 rw [abs_le]
 constructor
 · linarith [lt_floor_add_one (x/(q:ℝ))]
 · linarith [floor_le hnn]
lemma zRI2 (hx:0≤ x) (hxy:x≤ y) {q a:ℕ} (hq:0 < q):
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)|≤2:=by
 have he:zRR ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]))=zRR ⌊y⌋₊ q a:=by
   ext n
   simp only [zRR,mem_unionF,mem_filter,mem_rangeF,memIocF]
   have hh:=floor_mono hxy
   constructor
   · rintro (⟨h,hr⟩ | ⟨⟨_,h⟩,hr⟩)
     · exact ⟨by omega,hr⟩
     · exact ⟨by omega,hr⟩
   · rintro ⟨hn,hr⟩
     by_cases hn':n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega,hr⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hr⟩
 have hdis:Disjoint (zRR ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])):=by
   refine disjoint_leftF.mpr (fun n hn hn' => ?_)
   have hl:=mem_rangeF.mp (mem_filter.mp hn).1
   have hh:= (memIocF.mp (mem_filter.mp hn').1).1
   omega
 have heq:=Finset.card_union_of_disjoint hdis
 rw [he] at heq
 have hcast:=congrArg (fun n:ℕ => (n:ℝ)) heq
 push_cast at hcast
 have hdiff:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((zRR ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((zRR ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):=by
   rw [sub_div]
   linarith only [hcast]
 rw [hdiff]
 have htri:=abs_sub_le (((zRR ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((zRR ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at htri
 exact htri.trans (by
   have h:=add_le_add (zRR2 (hx.trans hxy) (a:=a) hq)
     (zRR2 hx (a:=a) hq)
   norm_num at h ⊢
   exact h)
def zTA (x:ℝ) (q a:ℕ):ℝ:=
 ∑ p∈(rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime∧p ≡ a [MOD q]),lnR p
def zAE (x:ℝ) (q a:ℕ):ℝ:=
 |zTA x q a-x/(q.totient:ℝ)|
def zCR2 (q:ℕ):Finset ℕ:=
 (rangeF (q+2)).filter (fun a => a.Coprime q)
lemma zCR3 (q:ℕ):(zCR2 q).Nonempty:=
 ⟨1,mem_filter.mpr ⟨mem_rangeF.mpr (by omega),Nat.coprime_one_left _⟩⟩
def zWA (x:ℝ) (q:ℕ):ℝ:=
 ((zCR2 q).image (zAE x q)).max'
   ((zCR3 q).image _)
lemma zEW (x:ℝ) (q:ℕ):
   ∃ a:ℕ,a.Coprime q∧zWA x q=zAE x q a:=by
 have h:=Finset.max'_mem ((zCR2 q).image (zAE x q))
   ((zCR3 q).image _)
 obtain ⟨a,ha,he⟩:=mem_imageF.mp h
 exact ⟨a,(mem_filter.mp ha).2,he.symm⟩
lemma zWA1 (x:ℝ) (q:ℕ):0≤ zWA x q:=by
 obtain ⟨a,-,ha⟩:=zEW x q
 exact ha ▸ abs_nonneg _
lemma zAE1 {q a:ℕ} (hq:0 < q) (ha:a.Coprime q):
   zAE x q a≤ zWA x q:=by
 have hcop:(a % q).Coprime q:=by
   change Nat.gcd (a % q) q=1
   rw [← Nat.gcd_rec,Nat.gcd_comm]
   exact ha
 have hamem:a % q∈ zCR2 q:=
   mem_filter.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)),hcop⟩
 have he:zAE x q (a % q)=zAE x q a:=by
   unfold zAE zTA
   have hsets:((rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime∧p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime∧p ≡ a [MOD q]):=by
     ext p
     simp only [mem_filter]
     change (_∧_∧p % q=(a % q) % q)↔(_∧_∧p % q=a % q)
     rw [Nat.mod_mod]
   rw [hsets]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)
lemma zAE2 (hx:2≤ x) {q a:ℕ} (hq:0 < q)
   (hqx:(q:ℝ)≤ x):
   zAE x q a≤(2*lnR x+1)*(x/(q.totient:ℝ)):=by
 have hq':(0:ℝ) < q:=cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:=cast_posN.mpr (totient_pos.mpr hq)
 have hlog:0≤ lnR x:=log_nonnegR (by linarith)
 have hpos:0≤ zTA x q a:=sum_nonneg (fun p _ => log_natCast_nonneg p)
 have hsize:= (abs_le.mp (zRR2 (by linarith:0≤ x) (a:=a) hq)).2
 have hsz:((zRR ⌊x⌋₊ q a).card:ℝ)≤2*(x/(q.totient:ℝ)):=by
   have h₁:1≤ x/(q:ℝ):= (le_div_iff₀ hq').mpr (by simpa using hqx)
   have h₂:x/(q:ℝ)≤ x/(q.totient:ℝ):=
     divLeft_le (by linarith) hφ (cast_le.mpr (Nat.totient_le q))
   linarith
 have ht:zTA x q a≤(2*(x/(q.totient:ℝ)))*lnR x:=by
   have hsub:(rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime∧p ≡ a [MOD q]) ⊆
       zRR ⌊x⌋₊ q a:=fun p hp =>
     mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
   apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)).trans
   have hterm:∀ p∈ zRR ⌊x⌋₊ q a,lnR p≤ lnR x:=by
     intro p hp
     by_cases hp₀:p=0
     · simpa [hp₀] using hlog
     · have hp':=mem_rangeF.mp (mem_filter.mp hp).1
       exact log_le_log (cast_posN.mpr (pos_of_ne_zeroN hp₀))
         ((cast_le.mpr (Nat.le_of_lt_succ hp')).trans (floor_le (by linarith)))
   calc
     _≤∑ _p∈ zRR ⌊x⌋₊ q a,lnR x:=sum_le_sum hterm
     _=((zRR ⌊x⌋₊ q a).card:ℝ)*lnR x:=by simp [nsmul_eq_mul]
     _≤_:=mulR_le hsz hlog
 unfold zAE
 rw [abs_le]
 constructor <;> nlinarith only [hpos,ht,div_nonneg (show 0≤ x by linarith) hφ.le,
   mul_nonneg (div_nonneg (show 0≤ x by linarith) hφ.le) hlog]
lemma zWA2 (hx:2≤ x) {q:ℕ} (hq:0 < q)
   (hqx:(q:ℝ)≤ x):
   zWA x q≤(2*lnR x+1)*(x/(q.totient:ℝ)):=by
 obtain ⟨a,-,ha⟩:=zEW x q
 rw [ha]
 exact zAE2 hx hq hqx
def zHB3:Prop:=
 ∀ A:ℝ,0 < A → ∃ B C:ℝ,∀ x:ℝ,2≤ x →
   ∀ a:ℕ → ℕ,(∀ q,(a q).Coprime q) →
     ∑ q∈ IccF 1 ⌊sqrtR x/lnR x^B⌋₊,zAE x q (a q)
       ≤ C*x/lnR x^A
lemma zSW2 {hbv:zHB3} {A:ℝ} (hA:0 < A):
   ∃ B C:ℝ,∀ x:ℝ,2≤ x → ∀ Q:ℕ,Q ≤ ⌊sqrtR x/lnR x^B⌋₊ →
     ∑ q∈ IccF 1 Q,zWA x q≤ C*x/lnR x^A:=by
 obtain ⟨B,C,h⟩:=hbv A hA
 refine ⟨B,C,fun x hx Q hQ => ?_⟩
 choose a ha he using (zEW x)
 have hsum:=h x hx a ha
 calc
   _≤∑ q∈ IccF 1 ⌊sqrtR x/lnR x^B⌋₊,zWA x q:=
     sum_le_sum_of_subset_of_nonneg
       (fun q hq => memIccF.mpr ⟨(memIccF.mp hq).1,(memIccF.mp hq).2.trans hQ⟩)
       (fun q _ _ => zWA1 x q)
   _≤_:=by simp_rw [he]; exact hsum
def zTB (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ:=
 ∑ a:ι → Fin L,c a*∏ i:ι,(if n i∈ zLB R (a i) then 1 else 0)
lemma zTB1 (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):
   zTB R c n=∑ a∈ univF.filter (fun a => ∀ i,n i∈ zLB R (a i)),c a:=by
 classical
 unfold zTB
 rw [sum_filter]
 refine sum_congr rfl (fun a _ => ?_)
 by_cases ha:∀ i,n i∈ zLB R (a i)
 · simp [ha]
 · obtain ⟨i,hi⟩:=not_forall.mp ha
   have he:(∏ j:ι,(if n j∈ zLB R (a j) then (1:ℝ) else 0))=0:=
     prod_eq_zero (mem_univF i) (if_neg hi)
   rw [he,mul_zero]
   exact (if_neg ha).symm
lemma zAT (hR:1≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0≤ C)
   (hc:∀ a,|c a|≤ C) (n:ι → ℕ):
   |zTB R c n|≤ C:=by
 classical
 rw [zTB1]
 let S:Finset (ι → Fin L):=univF.filter (fun a => ∀ i,n i∈ zLB R (a i))
 have hsub:S.card≤1:=by
   apply card_le_one.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (zLB2 hR hn) ((mem_filter.mp ha).2 i)
     ((mem_filter.mp hb).2 i)
 calc
   _≤∑ a∈ S,|c a|:=abs_sum_le_sum_abs _ _
   _≤∑ _a∈ S,C:=sum_le_sum (fun a _ => hc a)
   _≤ C:=by
     rw [sum_const,nsmul_eq_mul]
     exact (mulR_le (by exact_mod_cast hsub) hC).trans_eq (one_mul _)
lemma zTB2 (hL:0 < L) {R:ℝ} (hR:1≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) (n:ι → ℕ)
   (hn:R < ∏ i,(n i:ℝ)):zTB R c n=0:=by
 classical
 rw [zTB1]
 refine sum_eq_zero (fun a ha => ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (zLB3 hL hR h (mem_filter.mp ha).2)
lemma zIT {σ δ:Type*} [Fintype σ] [Fintype δ] (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ):
   ∑ z:ι → δ,
     (∑ x:ι → σ,a x*∏ i,f i (x i) (z i)) *
       (∑ y:ι → σ,b y*∏ i,g i (y i) (z i))*∏ i,K i (z i) =
     ∑ x:ι → σ,∑ y:ι → σ,a x*b y *
       ∏ i,∑ t:δ,f i (x i) t*g i (y i) t*K i t:=by
 calc
   _=∑ z:ι → δ,∑ x:ι → σ,∑ y:ι → σ,
       a x*b y*∏ i,(f i (x i) (z i)*g i (y i) (z i)*K i (z i)):=by
     refine sum_congr rfl (fun z _ => ?_)
     rw [sum_mul,sum_mul]
     simp only [mul_sum,sum_mul]
     refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
     simp only [prod_mul_distrib]
     ring
   _=_:=by
     rw [sum_comm]
     refine sum_congr rfl (fun x _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun y _ => ?_)
     rw [← mul_sum,← prod_sumT (fun i t => f i (x i) t*g i (y i) t*K i t)]
def zBM1 (W:ℕ) (R:ℝ) (j:Fin L):ℝ:=
 ∑ n∈ zLB R j,zSP3 W n
lemma zSB4 (hR:1≤ R) (j:Fin L):
   (∑ s:Finset (sifted W R),
     (if subsetProd s∈ zLB R j then 1 else 0)*subsetWt s) =
     zBM1 W R j:=by
 simp
 rw [← sum_filter]
 exact zSS5 W R (zLB R j) (zLB1 hR j)
lemma zCD4 {ι:Type*} [DecidableEq ι] {W L:ℕ} {R:ℝ} (hR:1≤ R) (m:Option ι) (i:ι) (a b:Fin L):
   (∑ s:Finset (sifted W R) × Finset (sifted W R),
     (if subsetProd s.1∈ zLB R a then 1 else 0) *
       (if subsetProd s.2∈ zLB R b then 1 else 0) *
       zCD3 (fun p:sifted W R => zLW p) m i s) =
     if some i=m then zBM1 W R a*zBM1 W R b
     else if a=b then zBM1 W R a else 0:=by
 classical
 let T:=sifted W R
 let f:Finset T → ℝ:=fun s => if subsetProd s∈ zLB R a then 1 else 0
 let g:Finset T → ℝ:=fun s => if subsetProd s∈ zLB R b then 1 else 0
 change (∑ s:Finset T × Finset T,f s.1*g s.2 *
   zCD3 (fun p:T => zLW p) m i s)=_
 rw [sum_prod_type]
 by_cases hi:some i=m
 · simp only [zCD3,if_pos hi]
   have hp:∀ s t:Finset T,
       f s*g t*(subsetWt s*subsetWt t) =
       (f s*subsetWt s)*(g t*subsetWt t):=fun _ _ => by ring
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(subsetWt s*subsetWt t))=_
   simp_rw [hp]
   rw [← Finset.sum_mul_sum,zSB4 hR a,zSB4 hR b]
 · simp only [zCD3,if_neg hi]
   change (∑ s:Finset T,∑ t:Finset T,
     f s*g t*(if s=t then subsetWt s else 0))=_
   simp [Finset.sum_ite_eq,if_true]
   by_cases hab:a=b
   · subst b
     rw [if_pos rfl,← zSB4 hR a]
     refine sum_congr rfl (fun s _ => ?_)
     dsimp only [f,g]
     split <;> simp
   · rw [if_neg hab]
     refine sum_eq_zero (fun s _ => ?_)
     by_cases ha:subsetProd s∈ zLB R a
     · have hb:subsetProd s ∉ zLB R b:=fun hb =>
         disjoint_leftF.mp (zLB2 hR hab) ha hb
       simp [f,g,ha,hb]
     · simp [f,g,ha]
def zBM2 (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ:=
 ∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0)
lemma zDE2 (hR:1≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι):
   (∑ z:sifted W R → Finset ι × Finset ι,
     (let z':=zTS z
      zTB R c (fun i => subsetProd (z' i).1) *
      zTB R c (fun i => subsetProd (z' i).2)) *
        ∏ p:sifted W R,zSD3 (zLW p) m (z p)) =
     zBM2 c m (zBM1 W R):=by
 rw [zSS6 (v:=fun z =>
   zTB R c (fun i => subsetProd (z i).1) *
   zTB R c (fun i => subsetProd (z i).2))]
 unfold zTB zBM2
 let T:=sifted W R
 rw [zIT c c
   (fun _ j (s:Finset T × Finset T) => if subsetProd s.1∈ zLB R j then 1 else 0)
   (fun _ j (s:Finset T × Finset T) => if subsetProd s.2∈ zLB R j then 1 else 0)
   (fun i => zCD3 (fun p:T => zLW p) m i)]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 congr 1
 exact prod_congr rfl (fun i _ => zCD4 hR m i (a i) (b i))
lemma zME {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (hcop:Set.Pairwise (S:Set ι) (fun i j => (q i).Coprime (q j))) (a b:ℕ):
   a ≡ b [MOD ∏ i∈ S,q i] ↔ ∀ i∈ S,a ≡ b [MOD q i]:=by
 induction S using Finset.induction with
 | empty => simp [ModEq,Nat.mod_one]
 | insert i S hi ih =>
   have hsub:=
     hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have hcop':=
     Nat.Coprime.prod_right (fun j hj => hcop (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi,← Nat.modEq_and_modEq_iff_modEq_mul hcop',ih hsub]
   simp
lemma zES2 {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p∈ S,p.Prime) (hndvd:∀ p∈ S,¬ p∣ W) (a:ℕ → ℕ):
   ∃ z:ℕ,(∀ n,n ≡ z [MOD W*(∏ p∈ S,p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p∈ S,p∣ n+a p):=by
 classical
 let L:=insert 0 S
 let q:ℕ → ℕ:=fun p => if p=0 then W else p
 let r:ℕ → ℕ:=fun p => if p=0 then ν else p*(a p+1)-a p
 have hzero:0 ∉ S:=fun h => (hp 0 h).ne_zero rfl
 have hq:∀ p∈ L,q p≠0:=by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have hp₀:= (hp p h).ne_zero
     simpa [q,hp₀] using hp₀
 have hcop:Set.Pairwise (L:Set ℕ) (fun p s => (q p).Coprime (q s)):=by
   intro p hpl s hsl hne
   rcases mem_insertF.mp hpl with (rfl | hps) <;>
     rcases mem_insertF.mp hsl with (rfl | hss)
   · exact (hne rfl).elim
   · simpa [q,(hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (hndvd s hss)).symm
   · simpa [q,(hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (hndvd p hps)
   · simpa [q,(hp p hps).ne_zero,(hp s hss).ne_zero] using
       (Nat.coprime_primes (hp p hps) (hp s hss)).mpr hne
 let z:=Nat.chineseRemainderOfFinset r q L hq hcop
 refine ⟨z,fun n => ?_⟩
 have hprod:∏ p∈ L,q p=W*(∏ p∈ S,p):=by
   rw [show L=insert 0 S from rfl,prod_insert hzero]
   simp only [q,if_pos rfl]
   congr 1
   exact prod_congr rfl (fun p h => if_neg (hp p h).ne_zero)
 rw [← hprod,zME L q hcop]
 have hpoint:(∀ p∈ L,n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p∈ L,n ≡ r p [MOD q p]:=
   ⟨fun h p hp => (h p hp).trans (z.2 p hp),fun h p hp => (h p hp).trans (z.2 p hp).symm⟩
 rw [hpoint]
 have hroot:∀ p∈ S,(n ≡ r p [MOD q p])↔ p∣ n+a p:=by
   intro p hps
   have pp:=hp p hps
   have hle:a p≤ p*(a p+1):=by
     have:=Nat.mul_le_mul_right (a p+1) pp.one_le
     omega
   have hdiv:p∣ r p+a p:=by
     rw [show r p=p*(a p+1)-a p from if_neg pp.ne_zero,Nat.sub_add_cancel hle]
     exact dvd_mul_right _ _
   have hz:=modEq_zero_iff_dvd.mpr hdiv
   change (n ≡ r p [MOD if p=0 then W else p])↔_
   rw [if_neg pp.ne_zero,← modEq_zero_iff_dvd]
   exact ⟨fun h => (h.add_right _).trans hz,
     fun h => ModEq.add_right_cancel' _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_,fun p hp => (hroot p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q,r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn,hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q,r] using hn
   · exact (hroot p hp).mpr (hs p hp)
lemma zTA1 (hx:0≤ x) (hxy:x≤ y)
   (q a c:ℕ):
   (∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]),primeLog (n+c)) =
     zTA (y+c) q (a+c)-zTA (x+c) q (a+c):=by
 classical
 let P:ℕ → Prop:=fun p => p.Prime∧p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).filter
   (fun n => (n+c).Prime)
 have he:(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]),primeLog (n+c)) =
     ∑ n∈ S,lnR ((n+c:ℕ):ℝ):=by simp only [S,sum_filter,primeLog]
 rw [he]
 have hbij:(∑ n∈ S,lnR ((n+c:ℕ):ℝ))=∑ p∈ I,lnR p:=by
   refine sum_nbij' (fun n => n+c) (fun p => p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases mem_filter.mp hn with ⟨hn,hprime⟩
     rcases mem_filter.mp hn with ⟨hn,ha⟩
     rcases memIocF.mp hn with ⟨hl,hu⟩
     exact mem_filter.mpr ⟨memIocF.mpr ⟨by omega,by omega⟩,
       hprime,ha.add_right c⟩
   · intro p hp
     obtain ⟨hi,hprime,ha⟩:=mem_filter.mp hp
     obtain ⟨hl,hu⟩:=memIocF.mp hi
     have hpc:p-c+c=p:=by omega
     have hmod:=ModEq.add_right_cancel' c (hpc.symm ▸ ha)
     exact mem_filter.mpr ⟨mem_filter.mpr
       ⟨memIocF.mpr ⟨by omega,by omega⟩,hmod⟩,hpc.symm ▸ hprime⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (mem_filter.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [hbij,zTA,zTA,Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans hxy)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _=(∑ p∈ A,lnR p)-∑ p∈ B,lnR p
 have huu:=floor_mono hxy
 have hu:B ∪ I=A:=by
   ext n
   simp [B,I,A,mem_unionF,memIocF]
   constructor
   · rintro (⟨hl,hp⟩ | ⟨⟨_,hr⟩,hp⟩)
     · exact ⟨by omega,hp⟩
     · exact ⟨by omega,hp⟩
   · rintro ⟨hh,hp⟩
     by_cases h:n ≤ ⌊x⌋₊+c
     · exact Or.inl ⟨by omega,hp⟩
     · exact Or.inr ⟨⟨by omega,by omega⟩,hp⟩
 have hd:Disjoint B I:=by
   apply disjoint_leftF.mpr
   intro p hp hp'
   have hl:=mem_rangeF.mp (mem_filter.mp hp).1
   have hr:= (memIocF.mp (mem_filter.mp hp').1).1
   omega
 rw [← hu,sum_union hd,add_sub_cancel_left]
lemma zPR12 (hx:0≤ x) (hxy:x≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q):
   |(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]),primeLog (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     zWA (y+c) q+zWA (x+c) q:=by
 rw [zTA1 hx hxy]
 have he:zTA (y+c) q (a+c)-zTA (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (zTA (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (zTA (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):=by
   rw [sub_div,add_div,add_div]
   ring
 rw [he]
 have htri:=abs_sub_le
   (zTA (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (zTA (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero,zero_sub,abs_neg] at htri
 exact htri.trans (add_le_add (zAE1 hq ha) (zAE1 hq ha))
lemma zCL2 {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card≤1):
   s = ∅ ∨ ∃ i,s = {i}:=by
 rcases s.eq_empty_or_nonempty with he | ⟨i,hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i,Finset.Subset.antisymm (fun j hj => mem_singletonF.mpr
     (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩
def zLS1 {ι:Type*} [DecidableEq ι] (p:ℝ) (r d:Finset ι):ℝ:=
 if r.card≤1∧d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0
def zPM {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ:=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card=1∧zSM4 m (d ∪ e)=d ∪ e
   then (m.elim p (fun _ => p-1))⁻¹ else 0
lemma zLS2 (p:ℝ) (f:Finset ι → ℝ):
   (∑ d:Finset ι,zLS1 p ∅ d*f d)=f ∅:=by
 rw [sum_eq_single ∅]
 · simp [zLS1]
 · intro d _ hd
   have hn:¬d ⊆ ∅:=fun h => hd (Finset.subset_empty.mp h)
   simp [zLS1,hn]
 · simp
lemma zLS3 (p:ℝ) (i:ι) (f:Finset ι → ℝ):
   (∑ d:Finset ι,zLS1 p {i} d*f d)=(p-1)⁻¹*(f ∅-p*f {i}):=by
 classical
 rw [← sum_subset (s₁:= (univF.filter (fun d:Finset ι => d ⊆ {i})))
   (filter_subset _ _)]
 · have he:(univF.filter (fun d:Finset ι => d ⊆ {i})) = {∅,{i}}:=by
     ext d
     simp [Finset.subset_singleton_iff]
   rw [he,sum_insert (by simp),Finset.sum_singleton]
   simp [zLS1]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:=fun h => hd (mem_filter.mpr ⟨mem_univF _,h⟩)
   simp [zLS1,hn]
lemma zSM7 {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι):
   zSM4 m {i} = if some i=m then ∅ else {i}:=by
 by_cases h:some i=m
 · subst m
   simp [zSM4]
 · cases m with
   | none => simp [zSM4]
   | some j =>
     rw [if_neg h]
     ext a
     have hij:i≠ j:=fun he => h (congrArg some he)
     simp [zSM4,mem_eraseF,mem_singletonF,and_iff_right_of_imp
       (fun ha:a=i => ha ▸ hij)]
lemma zPM1 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι):
   zPM p m (∅:Finset ι) ∅ = 1:=by simp [zPM]
lemma zPM2 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}):
   zPM p m d e=if some i=m then 0 else (m.elim p (fun _ => p-1))⁻¹:=by
 unfold zPM
 rw [h,zSM7]
 by_cases hi:some i=m <;> simp [hi]
lemma zPM3 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (hij:i≠ j):
   zPM p m {i} {j} = 0:=by
 have htwo:({i} ∪ {j}:Finset ι).card=2:=by
   rw [Finset.singleton_union,Finset.card_insert_of_notMem (by simpa using hij)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:=fun h => by simp [h] at htwo
 unfold zPM
 rw [if_neg he,if_neg (fun h => by have:=h.1; omega)]
lemma zLK (p:ℝ) (m:Option ι) (a b:Finset ι):
   (∑ d:Finset ι,∑ e:Finset ι,zLS1 p a d*zLS1 p b e *
     zPM p m d e)=zSK1 p m (a,b):=by
 classical
 by_cases ha:a.card≤1
 · by_cases hb:b.card≤1
   · let q:=m.elim p (fun _ => p-1)
     let M:=zPM p m
     let C:=zLS1 (ι:= ι) p
     have hsum:(∑ d:Finset ι,∑ e:Finset ι,C a d*C b e*M d e) =
         ∑ d:Finset ι,C a d*(∑ e:Finset ι,C b e*M d e):=by
       refine sum_congr rfl (fun d _ => ?_)
       simp only [mul_sum,mul_assoc]
     rw [hsum]
     rcases zCL2 ha with (rfl | ⟨i,rfl⟩) <;>
       rcases zCL2 hb with (rfl | ⟨j,rfl⟩)
     · cases m <;> simp [C,M,zLS2,zPM1,zSK1,zSM4]
     · dsimp only [C,M]
       rw [zLS2,zLS3,zPM1,
         zPM2 p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j=m <;>
         simp [zSK1,zSM7,h,show zSM4 m (∅:Finset ι) = ∅ by cases m <;> simp [zSM4],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [zLS3]
       simp_rw [zLS2]
       rw [zPM1,zPM2 p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i=m <;>
         simp [zSK1,zSM7,h,show zSM4 m (∅:Finset ι) = ∅ by cases m <;> simp [zSM4],
           div_eq_mul_inv] <;> ring_nf <;> simp
     · dsimp only [C,M]
       rw [zLS3]
       simp_rw [zLS3]
       rw [zPM1,
         zPM2 p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         zPM2 p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases hij:i=j
       · subst j
         rw [zPM2 p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i=m <;>
           simp [zSK1,zSM7,hi,div_eq_mul_inv,pow_succ] <;> ring
       · rw [zPM3 p m hij]
         by_cases hi:some i=m <;> by_cases hj:some j=m
         · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [zSK1,zSM7,hi,hj,Ne.symm hij,Finset.inter_singleton,
           div_eq_mul_inv,pow_succ] <;> ring
   · simp [zLS1,zSK1,hb]
 · simp [zLS1,zSK1,ha]
def zES3 (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ:=
 ∑ r:β → Finset ι,y r*∏ j:β,zLS1 (p j) (r j) (d j)
-- Reindex a pair of global configurations by its local pair at each prime.
lemma zSP13 {β α:Type*} [Fintype β] [DecidableEq β] [Fintype α] (F:(β → α) → (β → α) → ℝ):
    (∑ z:β → α × α,F (fun j => (z j).1) (fun j => (z j).2)) =
      ∑ x,∑ y,F x y:=by
  rw [← Fintype.sum_prod_type' F]
  exact sum_equivT (Equiv.arrowProdEquivProdArrow β (fun _ => α) (fun _ => α)) _ _ (fun _ => rfl)
lemma zEM1 (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι):
   (∑ d:β → Finset ι,∑ e:β → Finset ι,
     zES3 p y d*zES3 p y e *
       ∏ j:β,zPM (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι,y (fun j => (a j).1)*y (fun j => (a j).2) *
       ∏ j:β,zSK1 (p j) m (a j):=by
 classical
 rw [← zSP13 (fun d e => zES3 p y d*zES3 p y e *
       ∏ j,zPM (p j) m (d j) (e j))]
 unfold zES3
 rw [zIT y y
       (fun j r (z:Finset ι × Finset ι) => zLS1 (p j) r z.1)
       (fun j s (z:Finset ι × Finset ι) => zLS1 (p j) s z.2)
       (fun j z => zPM (p j) m z.1 z.2)]
 simp_rw [sum_prod_type,zLK]
 exact (zSP13 (fun r s => y r*y s*∏ j,zSK1 (p j) m (r j,s j))).symm
def zTS1 {β ι:Type*} [Fintype β] [DecidableEq ι] (a:β → Finset ι) (i:ι):Finset β:=
 univF.filter (fun p => i∈ a p)
def zSP14 {ι:Type*} [DecidableEq ι] (a:T → Finset ι):Finset T:=
 univF.filter (fun p => a p ≠ ∅)
lemma zSP15 (hT:∀ p∈ T,0 < p) {s t:Finset T} (hst:s ⊆ t):
   subsetProd s≤ subsetProd t:=
 Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _ => hT p p.2)
lemma zSP16 (hT:∀ p∈ T,0 < p) (a:T → Finset ι):
   subsetProd (zSP14 a) ≤
     ∏ i:ι,subsetProd (zTS1 a i):=by
 classical
 unfold subsetProd zSP14 zTS1
 simp only [prod_filter]
 rw [Finset.prod_comm]
 refine Finset.prod_le_prod' (fun p _ => ?_)
 rw [← prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,prod_const]
 by_cases h:a p = ∅
 · simp [h]
 · rw [if_pos h]
   have hc:=Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (Nat.pow_le_pow_right (hT p p.2) hc)
def zBA (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ:=
 zTB R c (fun i => subsetProd (zTS1 a i))
lemma zBA1 (hT:∀ p∈ T,0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0)
   {r:T → Finset ι} (hr:zBA R c r≠0):
   (subsetProd (zSP14 r):ℝ)≤ R:=by
 by_contra! h
 apply hr
 unfold zBA
 apply zTB2 hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast zSP16 hT r
lemma zES4 (hT:∀ p∈ T,0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r,y r≠0 → (subsetProd (zSP14 r):ℝ)≤ R)
   {d:T → Finset ι} (hd:zES3 (fun p:T => (p:ℕ)) y d≠0):
   (∀ p,(d p).card≤1)∧(subsetProd (zSP14 d):ℝ)≤ R:=by
 classical
 obtain ⟨r,hr⟩:∃ r:T → Finset ι,y r*∏ p:T,
     zLS1 (p:ℕ) (r p) (d p)≠0:=by
   by_contra! hh
   exact hd (sum_eq_zero (fun r _ => hh r))
 have hr₁:∀ p:T,(r p).card≤1∧d p ⊆ r p:=by
   intro p
   by_contra h
   have hzero:zLS1 (p:ℕ) (r p) (d p)=0:=if_neg h
   exact hr (by rw [prod_eq_zero (mem_univF p) hzero,mul_zero])
 have hr₂:y r≠0:=fun h => hr (by rw [h,zero_mul])
 have hsub:zSP14 d ⊆ zSP14 r:=by
   intro p hp
   have hd':= (mem_filter.mp hp).2
   apply mem_filter.mpr
   refine ⟨mem_univF _,fun he => ?_⟩
   exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
 exact ⟨fun p => (card_le_cardF (hr₁ p).2).trans (hr₁ p).1,
   (cast_le.mpr (zSP15 hT hsub)).trans (hy r hr₂)⟩
def boxScale (W L:ℕ) (R:ℝ):ℝ:=
 ((W.totient:ℝ)/(W:ℝ))*lnR R/(L:ℝ)
lemma zBS (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R):
   0 < boxScale W L R:=
 div_pos (mul_pos (div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)
lemma zTB3 (hW:0 < W) (hL:0 < L):
   Tendsto (boxScale W L) atTop atTop:=by
 have hρ:(0:ℝ) < W.totient/(W:ℝ):=
   div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW)
 have ht:=tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)
lemma zTB4 (hW:0 < W) (j:Fin L):
   Tendsto (fun R:ℝ => zBM1 W R j/boxScale W L R) atTop (𝓝 1):=by
 obtain ⟨C,_,hC⟩:=zLB4 hW
 have hL:=Nat.zero_lt_of_lt j.isLt
 have habs:∀ᶠ R:ℝ in atTop,|zBM1 W R j-boxScale W L R|≤ C:=by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:=
   tendsto_bdd_div_atTop_nhds_zero
     (habs.mono (fun t h => (abs_le.mp h).1))
     (habs.mono (fun t h => (abs_le.mp h).2))
     (zTB3 hW hL)
 have ht':=ht.add (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(fun R:ℝ => (zBM1 W R j-boxScale W L R)/boxScale W L R+1)
     =ᶠ[atTop] (fun R:ℝ => zBM1 W R j/boxScale W L R):=by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div,div_self (zBS hW hL hR).ne',sub_add_cancel]
 simpa only [zero_add] using ht'.congr' he
def zSD9 {ι:Type*} [Fintype ι] (m:Option ι):ℕ:=
 Fintype.card ι+m.elim 0 (fun _ => 1)
lemma zBM3 (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ):
   zBM2 c m (fun j => u*x j) =
     u^zSD9 m*zBM2 c m x:=by
 classical
 have hprod:(∏ i:ι,u*(if some i=m then u else 1))=u^zSD9 m:=by
   rw [prod_mul_distrib,prod_const,card_univ]
   cases m with
   | none => simp [zSD9]
   | some j =>
     rw [show (∏ i:ι,if some i=some j then u else 1)=u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [zSD9,pow_succ]
 unfold zBM2
 simp only [mul_sum]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 have hpoint:∀ i:ι,
     (if some i=m then (u*x (a i))*(u*x (b i))
       else if a i=b i then u*x (a i) else 0) =
     (u*(if some i=m then u else 1)) *
       (if some i=m then x (a i)*x (b i) else if a i=b i then x (a i) else 0):=by
   intro i
   by_cases hi:some i=m
   · simp only [hi,if_true]
     ring
   · by_cases hab:a i=b i <;> simp [hi,hab]
 simp only [hpoint,prod_mul_distrib,hprod]
 ring
lemma zTN (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι):
   Tendsto (fun R:ℝ => zBM2 c m (fun j => zBM1 W R j/boxScale W L R))
     atTop (𝓝 (zBM2 c m (fun _ => 1))):=by
 unfold zBM2
 apply tendsto_finsetSum _ (fun a _ => ?_)
 apply tendsto_finsetSum _ (fun b _ => ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _ => ?_)
 have h₁:=zTB4 hW (a i)
 have h₂:=zTB4 hW (b i)
 by_cases hi:some i=m
 · simpa only [hi,if_true] using h₁.mul h₂
 · by_cases hab:a i=b i
   · simpa only [hi,if_false,hab,if_true] using h₁
   · simpa only [hi,if_false,hab] using
       (tendsto_const_nhds (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))
lemma zBM4 (c:(ι → Fin L) → ℝ):
   zBM2 c (none:Option ι) (fun _ => 1)=∑ a:ι → Fin L,(c a)^2:=by
 classical
 unfold zBM2
 simp only [Option.some_ne_none,if_false]
 refine sum_congr rfl (fun a _ => ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have hne:¬ ∀ i,a i=b i:=fun h => hb (funext h).symm
   obtain ⟨i,hi⟩:=not_forall.mp hne
   rw [prod_eq_zero (mem_univF i) (if_neg hi),mul_zero]
 · simp
lemma zSA1 {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ):
   (∑ b∈(univF:Finset (ι → σ)).filter (fun b => ∀ i,i≠ m → a i=b i),c b) =
     ∑ j:σ,c (update a m j):=by
 classical
 refine sum_nbij' (fun b:ι → σ => b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact mem_filter.mpr ⟨mem_univF _,fun i hi => (update_of_ne hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact (mem_filter.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i=m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact ((mem_filter.mp hb).2 i hi).symm
lemma zBM5 (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L):
   zBM2 c (some m) (fun _ => 1) =
     ∑ a∈(univF:Finset (ι → Fin L)).filter (fun a => a m=j₀),
       (∑ j:Fin L,c (update a m j))^2:=by
 classical
 unfold zBM2
 have hprod (a b:ι → Fin L):
     (∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0)) =
       if ∀ i,i≠ m → a i=b i then 1 else 0:=by
   by_cases h:∀ i,i≠ m → a i=b i
   · rw [if_pos h]
     apply Finset.prod_eq_one
     intro i _
     by_cases hi:i=m
     · simp [hi]
     · simp [hi,h i hi]
   · rw [if_neg h]
     obtain ⟨i,hh⟩:=not_forall.mp h
     have hi:i≠ m:=fun he => hh (fun hn => (hn he).elim)
     have hab:a i≠ b i:=fun he => hh (fun _ => he)
     exact prod_eq_zero (mem_univF i) (by simp [hi,hab])
 change (∑ a:ι → Fin L,∑ b:ι → Fin L,c a*c b *
   ∏ i:ι,(if some i=some m then (1:ℝ)*1 else if a i=b i then 1 else 0))=_
 simp_rw [hprod,mul_assoc,← mul_sum]
 have hinner (a:ι → Fin L):
     (∑ b:ι → Fin L,c b*(if ∀ i,i≠ m → a i=b i then 1 else 0)) =
       ∑ j:Fin L,c (update a m j):=by
   simp
   rw [← sum_filter]
   exact zSA1 a m c
 simp_rw [hinner]
 let U:= (univF:Finset (ι → Fin L)).filter (fun a => a m=j₀)
 let e:(ι → Fin L) ≃ U × Fin L:=
   { toFun:=fun a => (⟨update a m j₀,by simp [U]⟩,a m)
     invFun:=fun af => update af.1 m af.2
     left_inv:=fun a => by
       funext i
       by_cases hi:i=m <;> simp [hi,update_of_ne]
     right_inv:=fun af => by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:= (mem_filter.mp af.1.2).2
         by_cases hi:i=m <;> simp [hi,ha,update_of_ne]
       · simp }
 have heq:(∑ a:ι → Fin L,c a*∑ j:Fin L,c (update a m j)) =
     ∑ af:U × Fin L,c (update af.1 m af.2) *
       ∑ j:Fin L,c (update af.1 m j):=by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L,c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L,c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [heq,sum_prod_type]
 change _=∑ a∈ U,_
 rw [Finset.sum_subtype U (fun _ => Iff.rfl)]
 refine sum_congr rfl (fun a _ => ?_)
 change (∑ y:Fin L,c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L,c (update (a:ι → Fin L) m j))=_
 rw [← sum_mul,pow_two]
lemma zLS4 {p:ℝ} (hp:2≤ p) (d:Finset ι):
   (∑ r:Finset ι,|zLS1 p r d|)≤(1+(p-1)⁻¹)^Fintype.card ι:=by
 classical
 let w:= (p-1)⁻¹
 have hw:0≤ w:=inv_nonneg.mpr (by linarith)
 by_cases hd:d.card≤1
 · rcases zCL2 hd with (rfl | ⟨i,rfl⟩)
   · rw [← zSP10 w]
     refine sum_le_sum (fun r _ => ?_)
     unfold zLS1
     split
     · rw [Finset.card_empty,pow_zero,mul_one,abs_of_nonneg (pow_nonneg hw _)]
     · rw [abs_zero]
       exact pow_nonneg hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p=1+w:=by
         unfold w
         field_simp [show p-1≠0 by linarith]
         ring
       simp [zLS1,Finset.Subset.rfl,if_true,abs_mul,abs_neg,abs_of_nonneg (show 0≤(p-1)⁻¹ from hw),abs_of_nonneg (show 0≤ p by linarith)]
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card≤1∧({i}:Finset ι) ⊆ r):=by
         rintro ⟨hc,hsub⟩
         exact hr (Finset.eq_of_subset_of_card_le hsub (by simpa using hc)).symm
       rw [zLS1,if_neg h,abs_zero]
     · simp
 · have hz:∀ r:Finset ι,zLS1 p r d=0:=by
     intro r
     unfold zLS1
     rw [if_neg (fun h => hd ((card_le_cardF h.2).trans h.1))]
   simp [hz]
   exact pow_nonneg (by linarith) _
lemma zES5 (hT:∀ p∈ T,2≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0≤ C)
   (hy:∀ r,|y r|≤ C) (d:T → Finset ι):
   |zES3 (fun p:T => (p:ℕ)) y d| ≤
     C*(∏ p:T,(1+zLW p))^Fintype.card ι:=by
 classical
 unfold zES3
 calc
     _≤∑ r:T → Finset ι,|y r*∏ p:T,zLS1 (p:ℕ) (r p) (d p)|:=
       abs_sum_le_sum_abs _ _
     _≤∑ r:T → Finset ι,C*∏ p:T,|zLS1 (p:ℕ) (r p) (d p)|:=by
       refine sum_le_sum (fun r _ => ?_)
       rw [abs_mul,Finset.abs_prod]
       exact mulR_le (hy r) (prod_nonneg (fun _ _ => abs_nonneg _))
     _=C*∏ p:T,(∑ a:Finset ι,|zLS1 (p:ℕ) a (d p)|):=by
       rw [← mul_sum,← prod_sumT (fun (p:T) (r:Finset ι) =>
         |zLS1 (p:ℕ) r (d p)|)]
     _≤_:=by
       rw [← prod_pow]
       apply mulL_le _ hC
       refine prod_le_prod (fun p _ => sum_nonneg (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
       exact zLS4 (by exact_mod_cast hT p p.2) (d p)
lemma zSP17 (hT:∀ p∈ T,0 < p)
   (s t:Finset T):
   subsetProd (s ∪ t)≤ subsetProd s*subsetProd t:=by
 classical
 have he:=Finset.prod_union_inter (s₁:=s) (s₂:=t) (f:=fun p:T => (p:ℕ))
 change subsetProd (s ∪ t)*subsetProd (s ∩ t) =
   subsetProd s*subsetProd t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (prod_pos (fun p _ => hT p p.2))
lemma zCS4 (hT:∀ p∈ T,2≤ p) {R:ℝ} (hR:0≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d∈ S,(∀ p,(d p).card≤1)∧(subsetProd (zSP14 d):ℝ)≤ R):
   (S.card:ℝ)≤ R*(∏ p:T,(1+zLW p))^Fintype.card ι:=by
 classical
 let g:T → Finset ι → ℝ:=fun p d => (zLW p)^d.card
 have hlocal:∀ p:T,0≤ zLW p:=by
   intro p
   have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
   exact inv_nonneg.mpr (by linarith)
 calc
   _=∑ _d∈ S,(1:ℝ):=by simp
   _≤∑ d∈ S,R*∏ p:T,g p (d p):=by
     refine sum_le_sum (fun d hd => ?_)
     obtain ⟨hvalid,hR'⟩:=hS d hd
     have hpos:(0:ℝ) < subsetProd (zSP14 d):=by exact cast_posN.mpr (prod_pos (fun p _ => by have:=hT p p.2; omega))
     have hprod:((subsetProd (zSP14 d):ℕ):ℝ)⁻¹≤∏ p:T,g p (d p):=by
       rw [subsetProd,cast_prod,← prod_inv_distrib,zSP14,prod_filter]
       refine prod_le_prod (fun p _ => by split <;> positivity) (fun p _ => ?_)
       by_cases hp:d p = ∅
       · simp [hp,g]
       · have hc:=le_antisymm (hvalid p)
           (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp [if_pos hp,g,hc]
         have h:(2:ℝ)≤(p:ℕ):=by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1=(subsetProd (zSP14 d):ℝ) *
           (subsetProd (zSP14 d):ℝ)⁻¹:= (mul_inv_cancel₀ hpos.ne').symm
       _≤ R*(∏ p:T,g p (d p)):=mul_le_mul hR' hprod (inv_nonneg.mpr hpos.le) hR
   _≤∑ d:T → Finset ι,R*∏ p:T,g p (d p):=
     sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ =>
       mul_nonneg hR (prod_nonneg (fun p _ => pow_nonneg (hlocal p) _)))
   _=_:=by
     rw [← mul_sum,← prod_sumT g,← prod_pow]
     simp only [g,zSP10]
def zSR1 {ι:Type*} {T:Finset ℕ} (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:=by
 classical
 exact if ∀ p:T,∀ i∈ d p,(p:ℕ)∣ n+h i then 1 else 0
lemma zSR2 {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι):
   zSR1 h n d*zSR1 h n e =
     zSR1 h n (fun p => d p ∪ e p):=by
 classical
 have he:(∀ p:T,∀ i∈ d p ∪ e p,(p:ℕ)∣ n+h i) ↔
     (∀ p:T,∀ i∈ d p,(p:ℕ)∣ n+h i)∧(∀ p:T,∀ i∈ e p,(p:ℕ)∣ n+h i):=by
   constructor
   · exact fun hh => ⟨fun p i hi => hh p i (Finset.mem_union_left _ hi),
       fun p i hi => hh p i (Finset.mem_union_right _ hi)⟩
   · rintro ⟨hd,he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold zSR1
 by_cases hd:∀ p:T,∀ i∈ d p,(p:ℕ)∣ n+h i
 · by_cases he':∀ p:T,∀ i∈ e p,(p:ℕ)∣ n+h i
   · rw [if_pos hd,if_pos he',if_pos (he.mpr ⟨hd,he'⟩),one_mul]
   · rw [if_pos hd,if_neg he',if_neg (fun h => he' (he.mp h).2),mul_zero]
 · rw [if_neg hd,if_neg (fun h => hd (he.mp h).1),zero_mul]
end MaynardH2
end
namespace MaynardH2
section
open Finset
structure Precise (f z W:ℕ):Prop where
  pos:0 < f
  square:f*f∣ W
  dvd:f∣ z
  cop:(z/f).Coprime W
variable {f z W n:ℕ}
lemma Precise.base (h:Precise f z W):f∣ W:= (dvd_mul_right f f).trans h.square
lemma Precise.shift (h:Precise f z W) (he:n ≡ z [MOD W]):Precise f n W:=by
  have hd:= (he.dvd_iff h.base).mpr h.dvd
  have hh:n/f ≡ z/f [MOD W/f]:=by
    apply Nat.ModEq.mul_left_cancel' h.pos.ne'
    rwa [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' h.dvd,Nat.mul_div_cancel' h.base]
  have hw:f∣ W/f:= (Nat.dvd_div_iff_mul_dvd h.base).mpr h.square
  have hc:(n/f).Coprime (W/f):=by
    rw [Nat.coprime_iff_gcd_eq_one,hh.gcd_eq]
    exact h.cop.of_dvd_right (Nat.div_dvd_of_dvd h.base)
  exact ⟨h.pos,h.square,hd,by simpa only [Nat.mul_div_cancel' h.base] using
    (hc.of_dvd_right hw).mul_right hc⟩
lemma Precise.enlarge (h:Precise f z W) {v:ℕ} (hc:z.Coprime v):
    Precise f z (W*v):=
  ⟨h.pos,dvd_mul_of_dvd_left h.square _,h.dvd,
    h.cop.mul_right (hc.of_dvd_left (Nat.div_dvd_of_dvd h.dvd))⟩
lemma Precise.phi (h:Precise f z W):W.totient=f*(W/f).totient:=by
  have hh:=Nat.totient_gcd_mul_totient_mul f (W/f)
  rw [Nat.gcd_eq_left ((Nat.dvd_div_iff_mul_dvd h.base).mpr h.square),Nat.mul_div_cancel' h.base] at hh
  apply Nat.eq_of_mul_eq_mul_left (Nat.totient_pos.mpr h.pos)
  exact hh.trans (by ring)
lemma zDA {x y:ℝ} (hx:0≤ x) (hxy:x≤ y) {a c:ℕ} (hw:0 < W)
    (h:Precise f (a+c) W):
    |(∑ n∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD W]),primeLog ((n+c)/f)) -
      (y-x)/(W.totient:ℝ)| ≤
      zWA ((y+c)/f) (W/f) + zWA ((x+c)/f) (W/f):=by
  have hp:=h.pos
  have hf:(0:ℝ) < f:=by positivity
  have hq:0 < W/f:=Nat.div_pos (Nat.le_of_dvd hw h.base) hp
  have he:=zPR12 (x:= (x+c)/f) (y:= (y+c)/f)
    (by positivity) (by gcongr) (q:=W/f) (a:= (a+c)/f) (c:=0)
    hq (h.cop.of_dvd_right (Nat.div_dvd_of_dvd h.base))
  simp only [Nat.cast_zero,add_zero] at he
  have scale:((y+c)/f-(x+c)/f) / ((W/f).totient:ℝ)=(y-x)/(W.totient:ℝ):=by
    rw [← sub_div,add_sub_add_right_eq_sub,h.phi,Nat.cast_mul,div_mul_eq_div_div]
  rw [scale] at he
  refine le_trans (le_of_eq ?_) he
  congr 2
  have ht (n p:ℕ) (e:p*f=n+c):
      p∈ Ioc ⌊(x+c)/f⌋₊ ⌊(y+c)/f⌋₊↔ n∈ Ioc ⌊x⌋₊ ⌊y⌋₊:=by
    rw [mem_Ioc,mem_Ioc,Nat.floor_div_natCast,Nat.floor_div_natCast,Nat.div_lt_iff_lt_mul hp,
      Nat.le_div_iff_mul_le hp,e,Nat.floor_add_natCast hx _,Nat.floor_add_natCast (hx.trans hxy) _]
    omega
  apply sum_bij' (fun n _ => (n+c)/f) (fun p _ => p*f-c)
  · intro n hn
    obtain ⟨ht',he⟩:=mem_filter.mp hn
    have hd:= (h.shift (he.add_right c)).dvd
    refine mem_filter.mpr ⟨(ht _ _ (Nat.div_mul_cancel hd)).mpr ht',?_⟩
    apply Nat.ModEq.mul_left_cancel' hp.ne'
    rw [Nat.mul_div_cancel' hd,Nat.mul_div_cancel' h.dvd,Nat.mul_div_cancel' h.base]
    exact he.add_right _
  · intro p hp'
    obtain ⟨ht',he⟩:=mem_filter.mp hp'
    have hc:c≤ p*f:=by
      have hh:= (mem_Ioc.mp ht').1
      rw [Nat.floor_div_natCast,Nat.div_lt_iff_lt_mul hp,Nat.floor_add_natCast hx _] at hh
      omega
    refine mem_filter.mpr ⟨(ht _ _ (Nat.sub_add_cancel hc).symm).mp ht',?_⟩
    have hm:=he.mul_left' f
    rw [Nat.mul_div_cancel' h.base,Nat.mul_div_cancel' h.dvd,mul_comm f p] at hm
    apply Nat.ModEq.add_right_cancel' c
    rwa [Nat.sub_add_cancel hc]
  · intro n hn
    rw [Nat.div_mul_cancel (h.shift ((mem_filter.mp hn).2.add_right c)).dvd,Nat.add_sub_cancel]
  · intro p hp'
    have hh:= (mem_Ioc.mp (mem_filter.mp hp').1).1
    rw [Nat.floor_div_natCast,Nat.div_lt_iff_lt_mul hp,Nat.floor_add_natCast hx _] at hh
    rw [Nat.sub_add_cancel (by omega:c≤ p*f),Nat.mul_div_cancel _ hp]
  · intros; rfl
end
end MaynardH2
noncomputable section
open Finset (mem_filter sum_congr sum_le_sum mul_sum sum_le_sum_of_subset_of_nonneg sum_mul sum_nonneg sum_filter sum_const prod_congr mem_sigma sum_comm sum_add_distrib mem_map prod_nonneg sum_sub_distrib sum_eq_zero sum_image mul_prod_erase prod_filter card_univ filter_subset prod_eq_zero prod_pos prod_insert sum_subset prod_const prod_mul_distrib prod_pow prod_le_prod mem_powerset prod_map sum_div abs_sum_le_sum_abs sum_range_succ card_range sum_eq_single sum_union sum_nbij' erase_eq_of_notMem sum_insert prod_one_add mem_of_mem_filter subset_univ card_le_one prod_inv_distrib)
open Finset renaming mem_univ → mem_univF,mem_range → mem_rangeF,mem_erase → mem_eraseF,mem_image → mem_imageF,card_le_card → card_le_cardF,mem_Ico → mem_IcoF,mem_insert → mem_insertF,disjoint_left → disjoint_leftF,Ico → IcoF,mem_union → mem_unionF,mem_insert_self → mem_insert_selfF,nonempty_iff_ne_empty → nonempty_iff_ne_emptyF,mem_product → mem_productF,mem_insert_of_mem → mem_insert_of_memF,mem_singleton → mem_singletonF,Icc → IccF,Ioc → IocF,range → rangeF,univ → univF,mem_Icc → memIccF,mem_Ioc → memIocF
open Real (rpow_add rpow_le_rpow_of_exponent_le rpow_nonneg rpow_one log_le_log sq_sqrt rpow_neg sqrt_nonneg one_le_rpow mul_rpow rpow_pos_of_pos rpow_natCast sqrt_eq_rpow rpow_le_rpow sqrt_le_sqrt rpow_mul_natCast log_natCast_nonneg pi_pos rpow_mul rpow_le_rpow_of_nonpos rpow_def_of_pos rpow_zero tendsto_log_atTop exp_le_exp log_rpow)
open Real renaming norm_eq_abs → norm_eq_absR,log_nonneg → log_nonnegR,log_pos → log_posR,log_pow → log_powR,log → lnR,sqrt → sqrtR
open ArithmeticFunction (vonMangoldt moebius vonMangoldt_nonneg LSeriesSummable_mul mul_apply pmul_apply LSeries_mul')
open ArithmeticFunction renaming vonMangoldt → mangoldt,zeta → arithZeta
open Complex (norm_real re_le_norm ofReal_re ofReal_im mul_im sub_re mul_re I_re I_im abs_im_le_norm ofReal_natCast add_im ofReal_one norm_cpow_eq_rpow_re_of_pos ofReal_sub add_re real_smul neg_re continuous_ofReal ofReal_ne_zero)
open DirichletCharacter (differentiable_LFunction zetaMul_nonneg LFunctionTrivChar₁ LFunctionTrivChar LFunction_modOne_eq isMultiplicative_toArithmeticFunction zetaMul LFunction_apply_one_ne_zero)
open DirichletCharacter renaming LFunction → charL
open Nat (cast_nonneg floor_le mem_divisors totient_pos cast_mul nth cast_one cast_le lt_floor_add_one floor_mono ceil modEq_zero_iff_dvd cast_ne_zero cast_prod floor_natCast cast_zero mem_divisorsAntidiagonal le_ceil ModEq prime_of_mem_primeFactors totient primeFactors_prod cast_pow le_floor mem_primeFactors pos_of_dvd_of_pos le_floor_iff)
open Nat renaming cast_pos → cast_posN,pos_of_ne_zero → pos_of_ne_zeroN,zero_le → zero_leN,le_of_dvd → le_of_dvdN,add_le_add_right → add_le_add_rightN,div_le_self → div_le_selfN,le_succ → le_succN,mul_pos → mul_posN,cast_sub → cast_subN,mod_lt → mod_ltN,div_mul_cancel → div_mul_cancelN,one_le_iff_ne_zero → one_le_iff_ne_zeroN,sub_le → sub_leN,le_div_iff_mul_le → le_div_iff_mul_leN,add_sub_cancel → add_sub_cancelN,div_add_mod → div_add_modN
open Fintype (sum_prod_type)
open Fintype renaming prod_sum → prod_sumT,sum_equiv → sum_equivT
open Function (update Injective update_of_ne)
open Metric (closedBall mem_closedBall ball closedBall_subset_closedBall)
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
open _root_ renaming div_le_div_of_nonneg_right → divRight_le
open _root_ renaming div_le_div_of_nonneg_left → divLeft_le
variable {ι:Type*}
variable {E:Type*}
variable {β:Type*}
variable {α:Type*}
variable {Q X q n N L k r p W d ν:ℕ}
variable {x M A a b m z t P c R D ε B K σ y h C l:ℝ}
variable {T:Finset ℕ}
variable {s:ℂ}
variable [NeZero q]
variable [Fintype ι]
variable [DecidableEq ι]
variable [Fintype E]
variable [DecidableEq E]
variable [Fintype β]
variable [DecidableEq β]
variable [Fintype α]
variable [DecidableEq α]
namespace MaynardH2
open scoped BigOperators
open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction
open Filter
open scoped Topology
def zSO1 {ι:Type*} (g h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ:=
 m.elim 1 (fun i => primeLog ((n+h i)/g i))
def zSO2 (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ:=
 ∑ d:T → Finset ι,coeff d*zSR1 h n d
lemma zSO3 (g h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι):
   (∑ n∈ S,zSO2 h coeff n^2*zSO1 g h m n) =
     ∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
       ∑ n∈ S,zSR1 h n (fun p => d p ∪ e p)*zSO1 g h m n:=by
 classical
 calc
   _=∑ n∈ S,∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
         (zSR1 h n (fun p => d p ∪ e p)*zSO1 g h m n):=by
     refine sum_congr rfl (fun n _ => ?_)
     rw [pow_two,zSO2,Finset.sum_mul_sum,sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
     rw [← zSR2]
     ring
   _=_:=by
     rw [sum_comm]
     refine sum_congr rfl (fun d _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun e _ => ?_)
     rw [mul_sum]
def zSM8 {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (W:ℕ) (d:T → Finset ι):ℕ:=
 W*subsetProd (zSP14 d)
lemma zPS6 (hp:∀ p∈ T,p.Prime) (hndvd:∀ p∈ T,¬ p∣ W) (s:Finset T):
   (W*subsetProd s).totient=W.totient*∏ p∈ s,((p:ℕ)-1):=by
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have hmap:subsetProd s=∏ p∈ s.map e,p:=by rw [prod_map]; rfl
 have hprime:∀ p∈ s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=mem_map.mp pp
   exact hp p p.2
 have hcop:W.Coprime (subsetProd s):=
   Nat.Coprime.prod_right (fun p _ => ((hp p p.2).coprime_iff_not_dvd.mpr (hndvd p p.2)).symm)
 rw [Nat.totient_mul hcop,hmap,Nat.totient_eq_div_primeFactors_mul (∏ p∈ s.map e,p),
   primeFactors_prod hprime,Nat.div_self (prod_pos (fun p hp => (hprime p hp).pos)),
   one_mul,prod_map]
 rfl
lemma zSM9 {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ} (hW:0 < W) (hp:∀ p∈ T,p.Prime) (d:T → Finset ι):
   0 < zSM8 W d:=
 mul_posN hW (prod_pos (fun p _ => (hp p p.2).pos))
def zST7 {ι:Type*} (g h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ:=
 m.elim 2 (fun i => zWA ((y+h i)/g i) (q/g i)+zWA ((x+h i)/g i) (q/g i))
lemma zST8 {ι:Type*} (g h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0≤ zST7 g h m x y q:=by
 cases m with
 | none => norm_num [zST7]
 | some i => exact add_nonneg (zWA1 _ _) (zWA1 _ _)
lemma zSS7 {ι:Type*} [DecidableEq ι] {W ν:ℕ} (hW:0 < W) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   {R x y:ℝ} (hx:0≤ x) (hxy:x≤ y) (hRx:∀ i,R*(g i:ℝ)≤ x)
   (hsep:∀ p∈ sifted W R,Injective (fun i => h i % p))
   (m:Option ι) (d:sifted W R → Finset ι):
   |(∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
     zSR1 h n d*zSO1 g h m n) -
     ((y-x)/(m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))) *
     (∏ p:sifted W R,zPM (p:ℕ) m (d p) ∅)| ≤
     zST7 g h m x y (zSM8 W d):=by
 classical
 let T:=sifted W R
 let P:=zSP14 d
 let Q:=zSM8 W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have hp:∀ p∈ T,p.Prime:=fun p hp => zSP11 hp
 have hn:∀ p∈ T,¬ p∣ W:=fun p hp => zSN hp
 by_cases hg:∀ p:T,(d p).card≤1∧zSM4 m (d p)=d p
 · let iₚ:(p:T) → p∈ P → ι:=fun p hp =>
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose
   have hip (p:T) (hp:p∈ P):iₚ p hp∈ d p:=
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose_spec
   let a:ℕ → ℕ:=fun p =>
     if hp:p∈ T then if hs:(⟨p,hp⟩:T)∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p∈ P):a p=h (iₚ p hs):=by
     unfold a
     rw [dif_pos p.2,dif_pos hs]
   have hQ:Q=W*∏ p∈ P.map e,p:=by
     rw [prod_map]
     rfl
   obtain ⟨z,hz⟩:=zES2 (ν:= ν) hW (P.map e)
     (fun p hp' => by obtain ⟨p,_,rfl⟩:=mem_map.mp hp'; exact hp p p.2)
     (fun p hp' => by obtain ⟨p,_,rfl⟩:=mem_map.mp hp'; exact hn p p.2) a
   rw [← hQ] at hz
   have hroot:∀ n:ℕ,
       (∀ p:T,∀ j∈ d p,(p:ℕ)∣ n+h j) ↔
         ∀ p∈ P.map e,p∣ n+a p:=by
     intro n
     constructor
     · intro hh p hp'
       obtain ⟨p,hs,rfl⟩:=mem_map.mp hp'
       change (p:ℕ)∣ n+a p
       rw [ha p hs]
       exact hh p _ (hip p hs)
     · intro hh p j hj
       have hs:p∈ P:=mem_filter.mpr ⟨mem_univF _,
         fun h => by simpa [h] using hj⟩
       have hdiv:=hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at hdiv
       rwa [card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at hdiv
   have hsum:(∑ n∈ I,zSR1 h n d*zSO1 g h m n) =
       ∑ n∈(IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]),zSO1 g h m n:=by
     have heq:I.filter (fun n => ∀ p:T,∀ j∈ d p,(p:ℕ)∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]):=by
       ext n
       simp only [I,mem_filter,hroot,hz,and_assoc]
     simp only [zSR1,ite_mul,one_mul,zero_mul]
     rw [← sum_filter,heq]
   have hmean:(∏ p:T,zPM (p:ℕ) m (d p) ∅) =
       ∏ p∈ P,(m.elim (p:ℝ) (fun _ => (p:ℝ)-1))⁻¹:=by
     rw [show P=univF.filter (fun p => d p ≠ ∅) from rfl,prod_filter]
     refine prod_congr rfl (fun p _ => ?_)
     by_cases hu:d p = ∅
     · simp [hu,zPM1]
     · have hc:(d p).card=1:=le_antisymm (hg p).1
         (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [zPM,hu,hc,(hg p).2]
   rw [hsum,hmean]
   have hQpos:=zSM9 hW hp d
   cases m with
   | none =>
     simp only [zSO1,zST7,Option.elim_none,sum_const,nsmul_eq_mul,mul_one]
     have hscale:(y-x)/(W:ℝ)*∏ p∈ P,(↑(p:ℕ):ℝ)⁻¹=(y-x)/(Q:ℝ):=by
       rw [prod_inv_distrib,div_eq_mul_inv,mul_assoc,← mul_inv]
       congr 1
       simp only [Q,zSM8,subsetProd,P,cast_mul,cast_prod]
     rw [hscale]
     exact zRI2 hx hxy hQpos
   | some j =>
     simp only [zSO1,zST7,Option.elim_some]
     have hscale:(y-x)/(W.totient:ℝ)*∏ p∈ P,((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):=by
       rw [prod_inv_distrib,div_eq_mul_inv,mul_assoc,← mul_inv]
       congr 1
       rw [show Q=W*subsetProd P from rfl,zPS6 hp hn,
         cast_mul,cast_prod]
       congr 1
       apply congrArg (fun x:ℝ => (W.totient:ℝ)*x)
       exact prod_congr rfl (fun p _ => by rw [cast_subN (hp p p.2).one_le,cast_one])
     rw [hscale]
     apply zDA hx hxy hQpos
     change Precise (g j) (z+h j) Q
     rw [hQ]
     have hzm:= (hz z).mp (ModEq.refl _)
     apply ((hcop j).shift (hzm.1.add_right (h j))).enlarge
     apply Nat.Coprime.prod_right
     intro u hu
     have hup:u.Prime:=by
       obtain ⟨p,_,rfl⟩:=mem_map.mp hu
       exact hp p p.2
     rw [Nat.coprime_comm,hup.coprime_iff_not_dvd]
     intro hd
     have hne:a u % u≠ h j % u:=by
       obtain ⟨p,hp',rfl⟩:=mem_map.mp hu
       change a p % (p:ℕ)≠ h j % (p:ℕ)
       rw [ha p hp']
       intro he
       have hj:iₚ p hp' = j:=hsep p p.2 he
       have hi:=hip p hp'
       rw [hj,← (hg p).2,zSM6] at hi
       exact hi.1 rfl
     exact hne (Nat.ModEq.add_left_cancel' z ((modEq_zero_iff_dvd.mpr (hzm.2 u hu)).trans
       (modEq_zero_iff_dvd.mpr hd).symm))
 · obtain ⟨p,hpbad⟩:=not_forall.mp hg
   have hne:d p ≠ ∅:=by
     intro h
     apply hpbad
     rw [h]
     cases m <;> simp [zSM4]
   have hpzero:zPM (p:ℕ) m (d p) ∅ = 0:=by
     simp only [zPM,Finset.union_empty,if_neg hne]
     rw [if_neg (fun hh => hpbad ⟨hh.1.le,hh.2⟩)]
   have hzero:∑ n∈ I,zSR1 h n d*zSO1 g h m n=0:=by
     refine sum_eq_zero (fun n hnI => ?_)
     by_cases hs:∀ q:T,∀ i∈ d q,(q:ℕ)∣ n+h i
     · rw [zSR1,if_pos hs,one_mul]
       have hc:(d p).card≤1:=card_le_one.mpr (fun i hi j hj => by
         apply hsep p p.2
         exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have hmask:zSM4 m (d p)≠ d p:=fun he => hpbad ⟨hc,he⟩
       cases m with
       | none => exact (hmask rfl).elim
       | some j =>
         have hj:j∈ d p:=by
           by_contra h
           exact hmask (erase_eq_of_notMem h)
         have hdvd:=hs p j hj
         have hnlarge:x < (n:ℝ):=
           (Nat.floor_lt hx).mp (memIocF.mp (mem_filter.mp hnI).1).1
         have hpR:((p:ℕ):ℝ)≤ R:=
           (cast_le.mpr (memIocF.mp (mem_of_mem_filter _ p.2)).2).trans
             (floor_le (by
               by_contra! hneg
               have h0:=Nat.floor_eq_zero.mpr (show R < 1 by linarith)
               have hmem:= (memIocF.mp (mem_of_mem_filter _ p.2)).2
               have hpos:= (hp p p.2).pos
               omega))
         have hd:= (hcop j).shift ((mem_filter.mp hnI).2.add_right (h j))
         have hgt:(p:ℕ)*g j < n:=by
           exact_mod_cast (mulR_le hpR (cast_nonneg (g j))).trans_lt ((hRx j).trans_lt hnlarge)
         have hnprime:¬ ((n+h j)/g j).Prime:=by
           intro hprime
           have hdiv:(p:ℕ)∣ g j * ((n+h j)/g j):=by rwa [Nat.mul_div_cancel' hd.dvd]
           have hq:= ((hp p p.2).dvd_mul.mp hdiv).resolve_left (fun h => hn p p.2 (h.trans hd.base))
           have he:= ((Nat.dvd_prime hprime).mp hq).resolve_left (hp p p.2).ne_one
           rw [he,Nat.div_mul_cancel hd.dvd] at hgt
           omega
         exact if_neg hnprime
     · rw [zSR1,if_neg hs,zero_mul]
   rw [hzero,prod_eq_zero (mem_univF p) hpzero,mul_zero,sub_zero,abs_zero]
   exact zST8 _ _ _ _ _ _
lemma zWP4 {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α × α → ℝ) {B:ℝ} (hB:0≤ B) (hc:∀ d,|coeff d|≤ B)
   (he:∀ d,|obs d-pred d|≤ err d):
   |(∑ d:α × α,coeff d.1*coeff d.2*obs d) -
     ∑ d:α × α,coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d∈(univF.filter (fun d => coeff d≠0)) ×ˢ
       (univF.filter (fun d => coeff d≠0)),err d:=by
 classical
 let S:= (univF:Finset α).filter (fun d => coeff d≠0)
 let f:α × α → ℝ:=fun d => coeff d.1*coeff d.2*(obs d-pred d)
 have hdiff:(∑ d:α × α,coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α,coeff d.1*coeff d.2*pred d)=∑ d:α × α,f d:=by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (fun _ _ => (mul_sub ..).symm)
 rw [hdiff,← sum_subset (s₁:=S ×ˢ S) (s₂:=univF) (subset_univ _)]
 · calc
     _≤∑ d∈ S ×ˢ S,|f d|:=abs_sum_le_sum_abs _ _
     _≤∑ d∈ S ×ˢ S,B^2*err d:=by
       refine sum_le_sum (fun d _ => ?_)
       simp only [f,abs_mul,pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (abs_nonneg _) hB) (he d) (abs_nonneg _)
         (mul_nonneg hB hB)
     _=_:= (mul_sum ..).symm
 · intro d _ hd
   have hzero:coeff d.1=0 ∨ coeff d.2=0:=by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨mem_filter.mpr ⟨mem_univF _,hn.1⟩,
       mem_filter.mpr ⟨mem_univF _,hn.2⟩⟩)
   rcases hzero with h | h <;> simp [f,h]
lemma zPM4 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) (d e:Finset ι):
   zPM p m d e=zPM p m (d ∪ e) ∅:=by
 simp [zPM]
def zSM10 (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:Option ι):ℝ:=
 ∑ a:sifted W R → Finset ι × Finset ι,y (fun p => (a p).1)*y (fun p => (a p).2) *
   ∏ p:sifted W R,zSK1 (p:ℕ) m (a p)
set_option maxHeartbeats 1500000 in
lemma zSO4 (hW:0 < W) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   {R x y:ℝ} (hx:0≤ x) (hxy:x≤ y) (hRx:∀ i,R*(g i:ℝ)≤ x)
   (hsep:∀ p∈ sifted W R,Injective (fun i => h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0≤ B)
   (hcoeff:∀ d,|zES3 (fun p:sifted W R => (p:ℕ)) a d|≤ B):
   let T:=sifted W R;
   let coeff:=zES3 (fun p:T => (p:ℕ)) a;
   let S:Finset (T → Finset ι):=univF.filter (fun d => coeff d≠0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]);
   |(∑ n∈ I,zSO2 h coeff n^2*zSO1 g h m n) -
     ((y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))*zSM10 W R a m| ≤
     B^2*(∑ de∈ S ×ˢ S,zST7 g h m x y (zSM8 W (fun p => de.1 p ∪ de.2 p))):=by
 classical
 dsimp only
 let T:=sifted W R
 let coeff:=zES3 (fun p:T => (p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   ∑ n∈ I,zSR1 h n (fun p => de.1 p ∪ de.2 p)*zSO1 g h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   F*∏ p:T,zPM (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   zST7 g h m x y (zSM8 W (fun p => de.1 p ∪ de.2 p))
 have he:∀ de,|obs de-pred de|≤ err de:=by
   intro de
   unfold obs pred err
   have he':(∏ p:T,zPM (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T,zPM (p:ℕ) m (de.1 p ∪ de.2 p) ∅:=
     prod_congr rfl (fun p _ => zPM4 _ _ _ _)
   rw [he']
   exact zSS7 hW g h hcop hx hxy hRx hsep m _
 rw [zSO3,zSM10,← zEM1]
 have hobs:(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e*obs (d,e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι),coeff de.1*coeff de.2*obs de:=
   (Fintype.sum_prod_type' (fun (d e:T → Finset ι) => coeff d*coeff e*obs (d,e))).symm
 have hpred:F*(∑ d:T → Finset ι,∑ e:T → Finset ι,coeff d*coeff e *
     ∏ p:T,zPM (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι),coeff de.1*coeff de.2*pred de:=by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => by unfold pred; ring))
 rw [hobs,hpred]
 exact zWP4 coeff obs pred err hB hcoeff he
lemma zSP18 {ι:Type*} [DecidableEq ι] {T:Finset ℕ} (d e:T → Finset ι):
   zSP14 (fun p => d p ∪ e p)=zSP14 d ∪ zSP14 e:=by
 classical
 ext p
 simp [zSP14,Finset.union_eq_empty]
 tauto
lemma zSP19 (hT:∀ p∈ T,0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d∈ S,(subsetProd (zSP14 d):ℝ)≤ R)
   (E:ℕ → ℝ) (hE:∀ q,0≤ E q):
   (∑ de∈ S ×ˢ S,E (zSM8 W (fun p => de.1 p ∪ de.2 p))) ≤
     ∑ s∈(univF:Finset (Finset T)).filter (fun s => (subsetProd s:ℝ)≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*subsetProd s):=by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T:=
   fun de => zSP14 de.1 ∪ zSP14 de.2
 let Z:= (univF:Finset (Finset T)).filter (fun s => (subsetProd s:ℝ)≤ R^2)
 have hmap:∀ de∈ S ×ˢ S,P de∈ Z:=by
   intro de hde
   obtain ⟨hd,he⟩:=mem_productF.mp hde
   have hna:=cast_nonneg (α:= ℝ) (subsetProd (zSP14 de.2))
   have hR:=hna.trans (hS _ he)
   refine mem_filter.mpr ⟨mem_univF _,?_⟩
   have hu:= (cast_le.mpr (zSP17 hT _ _):
     ((subsetProd (P de):ℕ):ℝ) ≤
       ↑(subsetProd (zSP14 de.1)*subsetProd (zSP14 de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
 simp only [zSM8,zSP18]
 rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun s => E (W*subsetProd s))]
 refine sum_le_sum (fun s _ => ?_)
 let F:= (S ×ˢ S).filter (fun de => P de=s)
 rw [sum_const,nsmul_eq_mul]
 apply mulR_le _ (hE _)
 have hinj:Injective (fun de:F =>
     fun p:s => ((de.val.1 p,de.val.2 p):Finset ι × Finset ι)):=by
   intro de de' h
   apply Subtype.ext
   have hs:= (mem_filter.mp de.2).2
   have hs':= (mem_filter.mp de'.2).2
   have hzero (de:(T → Finset ι) × (T → Finset ι)) (he:P de=s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:=by
     have hh:=he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univF _,hd⟩))
     · by_contra hd
       exact hh (Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univF _,hd⟩))
   have hpt (p:T):(de.val.1 p,de.val.2 p)=(de'.val.1 p,de'.val.2 p):=by
     by_cases hp:p∈ s
     · exact congrFun h ⟨p,hp⟩
     · obtain ⟨h₁,h₂⟩:=hzero _ hs hp
       obtain ⟨h₃,h₄⟩:=hzero _ hs' hp
       rw [h₁,h₂,h₃,h₄]
   exact Prod.ext (funext (fun p => congrArg Prod.fst (hpt p)))
     (funext (fun p => congrArg Prod.snd (hpt p)))
 have hcard:=Fintype.card_le_of_injective _ hinj
 rw [Fintype.card_fun,Fintype.card_coe,Fintype.card_coe] at hcard
 exact_mod_cast hcard
lemma zSP20 (hp:∀ p∈ T,p.Prime):
   Injective (subsetProd (T:=T)):=by
 let e:T ↪ ℕ:= ⟨Subtype.val,Subtype.val_injective⟩
 have hprime (s:Finset T):∀ p∈ s.map e,p.Prime:=by
   intro p pp
   obtain ⟨p,_,rfl⟩:=mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(subsetProd s).primeFactors=s.map e:=by
   rw [show subsetProd s=∏ p∈ s.map e,p by rw [prod_map]; rfl,
     primeFactors_prod (hprime s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he,← he,h]
lemma zPM5 (hW:0 < W) (hp:∀ p∈ T,p.Prime) (hndvd:∀ p∈ T,¬ p∣ W)
   (K:ℕ) (Z:Finset (Finset T)):
   (∑ s∈ Z,((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T,(1+zLW p))^(K^2):=by
 let w:T → ℝ:=fun p => zLW p
 let z:T → ℝ:=fun p => (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:=cast_posN.mpr (totient_pos.mpr hW)
 have hw:∀ p:T,0≤ w p:=fun p => zLW1 (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*subsetProd s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p∈ s,z p:=by
   rw [zPS6 hp hndvd,cast_mul,cast_prod]
   have hprod:(∏ p∈ s,(((p:ℕ)-1:ℕ):ℝ))=(∏ p∈ s,(((p:ℕ):ℝ)-1)):=by
     refine prod_congr (rfl:s=s) (fun (p:T) _ => ?_)
     rw [cast_subN (hp p p.2).one_le,cast_one]
   rw [hprod]
   unfold z w zLW
   rw [prod_mul_distrib,prod_const,prod_inv_distrib,
     ← pow_mul,mul_comm s.card 2,pow_mul,div_eq_mul_inv,mul_inv,one_div]
   ring
 simp_rw [he,← mul_sum]
 apply mulL_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _≤∑ s:Finset T,∏ p∈ s,z p:=
     sum_le_sum_of_subset_of_nonneg (subset_univ _)
       (fun s _ _ => prod_nonneg (fun p _ => mul_nonneg (sq_nonneg _) (hw p)))
   _=∏ p:T,(1+z p):=by simpa only [Finset.powerset_univ] using (prod_one_add (f:=z) univF).symm
   _≤_:=by
     rw [← prod_pow]
     refine prod_le_prod (fun p _ => add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hw p))) (fun p _ => ?_)
     have h:=one_add_mul_le_pow (a:=w p) (show -2≤ w p by linarith [hw p]) (K^2)
     simpa [z,cast_pow] using h
lemma zWA3 {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2≤ x) {Q:ℕ}
   (hQ:(Q:ℝ)≤ x) (hmap:∀ s∈ S,q s∈ IccF 1 Q):
   (∑ s∈ S,w s*zWA x (q s))^2 ≤
     (∑ q∈ IccF 1 Q,zWA x q)*((2*lnR x+1)*x) *
     ∑ s∈ S,(w s)^2/((q s).totient:ℝ):=by
 classical
 let E:=zWA x
 have hE:∀ j,0≤ E j:=zWA1 x
 have hs:∑ s∈ S,E (q s)≤∑ j∈ IccF 1 Q,E j:=by
   rw [← sum_image hq]
   exact sum_le_sum_of_subset_of_nonneg
     (fun j hj => by obtain ⟨s,hs,rfl⟩:=mem_imageF.mp hj; exact hmap s hs)
     (fun j _ _ => hE j)
 have hg:∑ s∈ S,(w s)^2*E (q s) ≤
     ((2*lnR x+1)*x)*∑ s∈ S,(w s)^2/((q s).totient:ℝ):=by
   rw [mul_sum]
   refine sum_le_sum (fun s hs => ?_)
   obtain ⟨hl,hu⟩:=memIccF.mp (hmap s hs)
   have h:=zWA2 hx hl ((cast_le.mpr hu).trans hQ)
   exact (mulL_le h (sq_nonneg _)).trans_eq (by ring)
 calc
   _≤(∑ s∈ S,E (q s))*∑ s∈ S,(w s)^2*E (q s):=by
     exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _ => hE (q s))
       (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))) (fun s _ => by ring_nf; exact le_rfl)
   _≤_:=by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))))
       (sum_nonneg (fun j _ => hE j))
lemma zWB {d j:ℕ} (hx:0≤ x) (hl:1≤ l) (hC:0≤ C) (hD:0≤ D)
   (hA:0≤ A) (hB:0≤ B)
   (ha:A≤ C*x/l^(d+2*j+1)) (hb:B≤ D*l^d)
   (hz:z^2≤ A*((2*l+1)*x)*B):
   z≤ sqrtR (3*C*D)*(x/l^j):=by
 have hl₀:0 < l:=by linarith
 have hcl:0≤ C*x/l^(d+2*j+1):=div_nonneg (mul_nonneg hC hx) (by positivity)
 have hm:(2*l+1)*x≤3*l*x:=mulR_le (by linarith) hx
 have hbound:z^2≤(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):=by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) hcl) hb hB
     (mul_nonneg hcl (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:=by
   have hlp:l^(2*j)=(l^j)^2:=by rw [← pow_mul,Nat.mul_comm]
   rw [pow_add,pow_add,hlp,pow_one,div_pow]
   field_simp
 rw [he] at hbound
 have hnn:0≤3*C*D:=by positivity
 have hright:0≤ sqrtR (3*C*D)*(x/l^j):=by positivity
 apply le_of_abs_le
 rw [← abs_of_nonneg hright,← sq_le_sq]
 rw [mul_pow,sq_sqrt hnn]
 exact hbound
lemma zWA4 (hbv:zHB3) (d j:ℕ):
   ∃ B C:ℝ,0≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ},2≤ t → 1≤ lnR t → (Q:ℝ)≤ t →
     Q ≤ ⌊sqrtR t/lnR t^B⌋₊ →
     Set.InjOn q S → (∀ s∈ S,q s∈ IccF 1 Q) → 0≤ D →
     (∑ s∈ S,(w s)^2/((q s).totient:ℝ))≤ D*(lnR t)^d →
     ∑ s∈ S,w s*zWA t (q s) ≤
       sqrtR (3*C*D)*(t/(lnR t)^j):=by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):=by positivity
 obtain ⟨B,C,h⟩:=zSW2 (hbv:=hbv) hA
 refine ⟨B,max C 0,le_max_right _ _,?_⟩
 intro α S q w t D Q ht hlog hQt hQ hinj hmap hD htot
 have ha:=h t ht Q hQ
 rw [rpow_natCast] at ha
 have ham:∑ q∈ IccF 1 Q,zWA _ q ≤
     max C 0*t/(lnR t)^(d+2*j+1):=ha.trans
   (divRight_le (mulR_le (le_max_left _ _) (by linarith)) (by positivity))
 exact zWB (show 0≤ t by linarith) hlog (le_max_right _ _) hD
   (sum_nonneg (fun _ _ => zWA1 _ _))
   (sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (cast_nonneg _)))
   ham htot (zWA3 S q hinj w ht hQt hmap)
def zCB2 {α:Type*} [Fintype α] (c:α → ℝ):ℝ:=
 1+∑ a:α,|c a|
lemma zCB3 {α:Type*} [Fintype α] (c:α → ℝ):
   0 < zCB2 c:=by
 unfold zCB2
 linarith [sum_nonneg (s:= (univF:Finset α)) (fun a _ => abs_nonneg (c a))]
lemma zAC11 {α:Type*} [Fintype α] (c:α → ℝ) (a:α):
   |c a|≤ zCB2 c:=
 (Finset.single_le_sum (fun a _ => abs_nonneg (c a)) (mem_univF a)).trans
   (by unfold zCB2; linarith)
def zSE3 (W:ℕ) (R:ℝ):ℝ:=
 ∏ p∈ sifted W R,(1+zLW p)
lemma zSE4 (W:ℕ) (R:ℝ):1≤ zSE3 W R:=
 Finset.one_le_prod (fun p hp => by linarith [zLW1 (zSP11 hp)])
lemma zSE5 (W:ℕ) (R:ℝ):
   (∏ p:sifted W R,(1+zLW p))=zSE3 W R:=
 (Finset.prod_subtype (sifted W R) (fun _ => Iff.rfl) (fun p => 1+zLW p)).symm
lemma zES6 (hW:0 < W):
   ∃ A:ℝ,0 < A ∧ ∀ R:ℝ,2≤ R → zSE3 W R≤ A*lnR R:=by
 obtain ⟨C,hC⟩:=zSE2 hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0≤ρ:=by positivity
 let A:=8*ρ+max C 0/lnR 2+1
 have hl₂:0 < lnR 2:=log_posR (by norm_num)
 refine ⟨A,by dsimp [A]; positivity,fun R hR => ?_⟩
 have hl:0≤ lnR R:=log_nonnegR (by linarith)
 have hc:max C 0≤ max C 0/lnR 2*lnR R:=by
   calc
     _=max C 0/lnR 2*lnR 2:= (div_mul_cancel₀ _ hl₂.ne').symm
     _≤_:=mulL_le (log_le_log (by norm_num) hR)
       (div_nonneg (le_max_right _ _) hl₂.le)
 have hh:zSE3 W R≤8*ρ*lnR R+C:=hC R hR
 dsimp [A]
 linarith [le_max_left C 0]
lemma zES7 (hW:0 < W) (hL:0 < L):
   ∀ᶠ R:ℝ in atTop,zSE3 W R≤(9*(L:ℝ))*boxScale W L R:=by
 obtain ⟨C,hC⟩:=zSE2 hW
 have hg:= (zTB3 (L:=1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ),hg] with R hR hc
 have hmain:zSE3 W R≤8*((W.totient:ℝ)/W)*lnR R+C:=hC R hR
 simp [boxScale] at hc
 have hl:(L:ℝ)≠0:=cast_ne_zero.mpr hL.ne'
 have he:9*(L:ℝ)*boxScale W L R=9*((W.totient:ℝ)/W)*lnR R:=by
   unfold boxScale
   calc
     _=9*((((W.totient:ℝ)/W)*lnR R/L)*L):=by ring
     _=_:=by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc,hmain]
lemma zNE {a b A U K C ε:ℝ} {n:ℕ} (hU:0 < U) (hA:0≤ A) (hK:0≤ K) (hC:0≤ C) (hε:0≤ε)
   (h:|a-b|≤ C*A^n*ε) (hAK:A≤ K*U):
   |a/U^n-b/U^n|≤ C*K^n*ε:=by
 rw [← sub_div,abs_div,abs_of_pos (pow_pos hU _),div_le_iff₀ (pow_pos hU _)]
 calc
   _≤ C*A^n*ε:=h
   _≤ C*(K*U)^n*ε:=
     mulR_le (mulL_le (pow_le_pow_left₀ hA hAK _) hC) hε
   _=_:=by rw [mul_pow]; ring
lemma zES8 (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε):
   ∃ D:ℕ,2≤ D ∧ ∀ W:ℕ,0 < W → (∀ p≤ D,p.Prime → p∣ W) →
     ∀ᶠ R:ℝ in atTop,∀ m:Option ι,
       |zSM10 W R (zBA R c) m/boxScale W L R^zSD9 m -
         zBM2 c m (fun _ => 1)|≤ε:=by
 classical
 let C:=zCB2 c
 let K:ℝ:=8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:=C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0≤ B:=by dsimp [B]; positivity
 have ht:Tendsto (fun D:ℕ => K/(D:ℝ)) atTop (𝓝 0):=
   (tendsto_natCast_atTop_atTop (R:= ℝ)).const_div_atTop K
 have ht':Tendsto (fun D:ℕ => B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):=by
   have he:=Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Function.comp_def,sub_self,mul_zero] using (he.sub (tendsto_const_nhds (x:= (1:ℝ)))).const_mul B
 obtain ⟨D,hD,hsmall⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (ht'.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D,hD,fun W hW hWD => ?_⟩
 apply eventually_all.mpr
 intro m
 let n:=zSD9 m
 let U:=boxScale W L
 let Tail:=Real.exp (K/(D:ℝ))-1
 have hTail:0≤ Tail:=sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ)≤9*(L:ℝ):=by
   have hh:(1:ℝ)≤ L:=by exact_mod_cast hL
   linarith
 have hn:n≤ Fintype.card ι+1:=by cases m <;> simp [n,zSD9]
 have hlim:=zTN hW c m
 have herr:∀ᶠ R:ℝ in atTop,
     |zBM2 c m (fun j => zBM1 W R j/U R) -
       zBM2 c m (fun _ => 1)| < ε/2:=by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ),zES7 hW hL,herr]
   with R hR hA hlimR
 have hU:0 < U R:=zBS hW hL hR
 have hUn:0 < U R^n:=pow_pos hU _
 have hC:0≤ C:= (zCB3 c).le
 let T:=sifted W R
 let v:(T → Finset ι × Finset ι) → ℝ:=fun z =>
   zBA R c (fun p => (z p).1)*zBA R c (fun p => (z p).2)
 have hv:∀ z,|v z|≤ C^2:=by
   intro z
   dsimp only [v]
   rw [abs_mul,pow_two]
   exact mul_le_mul
     (zAT hR.le c hC (zAC11 c) _)
     (zAT hR.le c hC (zAC11 c) _) (abs_nonneg _) hC
 have h:=zGS hD hWD R m v (sq_nonneg C) hv
 have hd:(∑ z:T → Finset ι × Finset ι,v z *
     ∏ p:T,zSD3 (zLW p) m (z p))=zBM2 c m (zBM1 W R):=
   zDE2 hR.le c m
 rw [hd] at h
 have hlhs:|zSM10 W R (zBA R c) m -
     zBM2 c m (zBM1 W R)|≤ C^2*zSE3 W R^n*Tail:=h
 have hpoly:zBM2 c m (fun j => zBM1 W R j/U R) =
     zBM2 c m (zBM1 W R)/U R^n:=by
   have he:zBM1 W R=fun j:Fin L => U R*(zBM1 W R j/U R):=by
     funext j
     rw [mul_div_left_comm,div_self hU.ne',mul_one]
   have hm:=zBM3 c m (U R) (fun j => zBM1 W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have hnorm:=zNE hU (le_trans zero_le_one (zSE4 W R))
   (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
 rw [← hpoly] at hnorm
 have hnorm':_≤ B*Tail:=hnorm.trans
   (mulR_le (mulL_le (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
 have htri:=abs_sub_le
   (zSM10 W R (zBA R c) m/U R^n)
   (zBM2 c m (fun j => zBM1 W R j/U R))
   (zBM2 c m (fun _ => 1))
 exact htri.trans (by linarith only [hnorm',hlimR,hsmall])
def sieveRadius (X:ℝ):ℝ:=X^(1/8:ℝ)
lemma tendsto_sieveRadius:Tendsto sieveRadius atTop atTop:=
 tendsto_rpow_atTop (by norm_num)
lemma zSR3 {X:ℝ} (hX:0≤ X):
   sieveRadius X^(2:ℕ)=X^(1/4:ℝ):=by
 unfold sieveRadius
 rw [← rpow_natCast,← rpow_mul hX]
 norm_num
lemma zES9:
   ∀ᶠ X:ℝ in atTop,2≤ sieveRadius X∧sieveRadius X≤ X/2:=by
 have hlarge:= (tendsto_rpow_atTop (y:=7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2,hlarge,eventually_ge_atTop (0:ℝ)]
   with X hX hpow hX₀
 refine ⟨hX,(le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   sieveRadius X*2≤ X^(1/8:ℝ)*X^(7/8:ℝ):=
     mulL_le hpow (by exact zero_le_two.trans hX)
   _=X:=by rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]; norm_num
lemma zRM2 (g:ι → ℕ):
   ∀ᶠ X:ℝ in atTop,∀ i,sieveRadius X * (g i:ℝ)≤ X/2:=by
 rw [Filter.eventually_all]
 intro i
 have hlarge:= (tendsto_rpow_atTop (y:=7/8) (by norm_num)).eventually_ge_atTop (g i * (2:ℝ))
 filter_upwards [tendsto_sieveRadius.eventually_ge_atTop 2,hlarge,eventually_ge_atTop (0:ℝ)]
   with X hX hpow hX₀
 apply (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr
 rw [mul_assoc]
 exact (mulL_le hpow (by exact zero_le_two.trans hX)).trans_eq (by
   change X^(1/8:ℝ)*X^(7/8:ℝ)=X
   rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]
   norm_num)
lemma zEL1 (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c):
   ∀ᶠ t:ℝ in atTop,lnR t^a≤ c*t^b:=by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht,eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:=log_nonnegR ht₁
 simpa only [Real.norm_of_nonneg (rpow_nonneg hn _),
   Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans ht₁) _)] using h
lemma zER (hA:0 < A):
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ)≤ t∧A*t^(1/4:ℝ)≤ sqrtR t/lnR t^B:=by
 have h₁:= (tendsto_rpow_atTop (y:=3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:=zEL1 B (b:=1/4) (by norm_num) (inv_pos.mpr hA)
 filter_upwards [h₁,h₂,eventually_gt_atTop (1:ℝ)] with t ht₁ ht₂ ht
 have ht₀:0 < t:=by linarith
 have hpow:0≤ t^(1/4:ℝ):=rpow_nonneg ht₀.le _
 constructor
 · calc
     A*t^(1/4:ℝ)≤ t^(3/4:ℝ)*t^(1/4:ℝ):=
       mulR_le ht₁ hpow
     _=t:=by rw [← rpow_add ht₀]; norm_num
 · rw [le_div_iff₀ (rpow_pos_of_pos (log_posR ht) _),sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*lnR t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)):=
       mulL_le ht₂ (mul_nonneg hA.le hpow)
     _=t^(1/4:ℝ)*t^(1/4:ℝ):=by rw [mul_mul_mul_comm,mul_inv_cancel₀ hA.ne',one_mul]
     _=t^(1/2:ℝ):=by rw [← rpow_add ht₀]; norm_num
lemma zQG {X t f:ℝ} (hf:1≤ f) (hX:0≤ X) (ht:X/2≤ t*f):
   sieveRadius X^(2:ℕ)≤2*f*t^(1/4:ℝ):=by
 have hp:0 < f:=by linarith
 have ht':0≤ t:=nonneg_of_mul_nonneg_left (by linarith:0≤ t*f) hp
 rw [zSR3 hX]
 calc
   X^(1/4:ℝ)≤(2*f*t)^(1/4:ℝ):=
     rpow_le_rpow hX (by nlinarith) (by norm_num)
   _=(2*f)^(1/4:ℝ)*t^(1/4:ℝ):=mul_rpow (by positivity) ht'
   _≤_:=by
     refine mulR_le ?_ (rpow_nonneg ht' _)
     exact Real.rpow_le_self_of_one_le (by linarith) (by norm_num)
lemma zTE {η:ℝ} (hη:0 < η) (c:ℕ):
   Tendsto (fun X:ℝ => η*X+(c:ℝ)) atTop atTop:=
 (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds
lemma zEB (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ)≤η) (c:ℕ) {f:ℕ} (hf:0 < f):
   ∀ᶠ X:ℝ in atTop,
     let t:= (η*X+(c:ℝ))/f
     (⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ)≤ t ∧
     ⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/lnR t^B⌋₊:=by
 have hη':0 < η:=by linarith
 have hW':(0:ℝ) < W:=cast_posN.mpr hW
 have hf₁:(1:ℝ)≤ f:=by exact_mod_cast hf
 have h:= ((zTE hη' c).atTop_div_const (by positivity:(0:ℝ)<f)).eventually
   (zER (B:=B) (show 0 < 2*f*(W:ℝ) by positivity))
 filter_upwards [h,eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= (η*X+(c:ℝ))/f
 have ht:X/2≤ t*f:=by
   dsimp [t]
   rw [div_mul_cancel₀ _ (by positivity)]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη) hX,cast_nonneg (α:= ℝ) c]
 have hbound:(W:ℝ)*sieveRadius X^(2:ℕ)≤(2*f*(W:ℝ))*t^(1/4:ℝ):=by
   have hmul:=mulL_le (zQG hf₁ hX ht) hW'.le
   exact hmul.trans_eq (by ring)
 have hf:(⌊(W:ℝ)*sieveRadius X^(2:ℕ)⌋₊:ℝ)≤(W:ℝ)*sieveRadius X^(2:ℕ):=
   floor_le (by positivity)
 exact ⟨hf.trans (hbound.trans hQ.1),le_floor (hf.trans (hbound.trans hQ.2))⟩
def zSW3 (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ:=
 zSO2 h (zES3 (fun p:sifted W R => (p:ℕ)) (zBA R c))
def zSI8 (W ν:ℕ) (X:ℝ):Finset ℕ:=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n => n ≡ ν [MOD W])
def zOM (g:ι → ℕ) (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ:=
 ∑ n∈ zSI8 W ν X,zSW3 W (sieveRadius X) c h n^2*zSO1 g h m n
lemma zAO (hW:0 < W) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W) {X:ℝ}
   (hX:0≤ X) (hR:1≤ sieveRadius X) (hRX:∀ i,sieveRadius X*(g i:ℝ)≤ X/2)
   (hsep:∀ p,p.Prime → ¬ p∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι):
   let R:=sieveRadius X;
   let T:=sifted W R;
   let coeff:=zES3 (fun p:T => (p:ℕ)) (zBA R c);
   let S:Finset (T → Finset ι):=univF.filter (fun d => coeff d≠0);
   |zOM g W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
       zSM10 W R (zBA R c) m| ≤
     (zCB2 c*zSE3 W R^Fintype.card ι)^2 *
       (∑ de∈ S ×ˢ S,zST7 g h m (X/2) X (zSM8 W (fun p => de.1 p ∪ de.2 p))):=by
 classical
 dsimp only
 let R:=sieveRadius X
 let T:=sifted W R
 let C:=zCB2 c
 let A:=zSE3 W R
 have hC:= (zCB3 c).le
 have hA:= (zSE4 W R).trans' zero_le_one
 have ha:∀ d,|zES3 (fun p:T => (p:ℕ)) (zBA R c) d|≤ C*A^Fintype.card ι:=by
   intro d
   change _≤ C*zSE3 W R^Fintype.card ι
   rw [← zSE5 W R]
   exact zES5 (fun p hp => (zSP11 hp).two_le)
     (zBA R c) hC (fun a => zAT hR c hC (zAC11 c) _) d
 have he:=zSO4 hW g h hcop (show 0≤ X/2 by linarith)
   (show X/2≤ X by linarith) hRX
   (fun p hp => hsep p (zSP11 hp) (zSN hp))
   (zBA R c) m (mul_nonneg hC (pow_nonneg hA _)) ha
 dsimp only at he
 rw [show X-X/2=X/2 by ring] at he
 exact he
lemma zEO (hW:0 < W) (hL:0 < L) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   (hsep:∀ p,p.Prime → ¬ p∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0):
   ∀ᶠ X:ℝ in atTop,
     |zOM g W ν X c h none -
       (X/2/(W:ℝ)) *
       zSM10 W (sieveRadius X) (zBA (sieveRadius X) c) none|≤ X:=by
 classical
 obtain ⟨A₀,hA₀,hA⟩:=zES6 hW
 let k:=Fintype.card ι
 let C:=zCB2 c
 let K:=2*C^2*A₀^(4*k)
 have hK:0 < K:=by
   have hC:0 < C:=zCB3 c
   dsimp [K]
   positivity
 have hlog:=zEL1 (↑(4*k:ℕ)) (b:=1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [zES9,eventually_ge_atTop (1:ℝ),hlog,zRM2 g] with X hgeom hX hlogX hrad
 let R:=sieveRadius X
 let A:=zSE3 W R
 let T:=sifted W R
 let coeff:=zES3 (fun p:T => (p:ℕ)) (zBA R c)
 let S:Finset (T → Finset ι):=univF.filter (fun d => coeff d≠0)
 have hR1:1≤ R:=one_le_two.trans hgeom.1
 have hR0:0≤ R:=zero_le_one.trans hR1
 have hA':0≤ A:=zero_le_one.trans (zSE4 W R)
 have hp:∀ p∈ T,Nat.Prime p:=fun p hp => zSP11 hp
 have hcount:=zCS4 (T:=T) (fun p hp' => (hp p hp').two_le) hR0 S
   (fun d hd => zES4 (fun p hp' => (hp p hp').pos)
     (zBA R c) R (fun _ hr => zBA1 (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2)
 rw [zSE5] at hcount
 have herror:=zAO hW g h hcop (zero_le_one.trans hX) hR1 hrad hsep c none
 dsimp only at herror
 have hsum:(∑ de∈ S ×ˢ S,zST7 g h none (X/2) X
     (zSM8 W (fun p => de.1 p ∪ de.2 p)))=2*(S.card:ℝ)^2:=by
   simp [zST7,Option.elim_none,sum_const,nsmul_eq_mul,Finset.card_product]
   ring
 have h₁:=herror.trans (show (C*A^k)^2 *
     (∑ de∈ S ×ˢ S,zST7 g h none (X/2) X
       (zSM8 W (fun p => de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [hsum]
     calc
       _≤(C*A^k)^2*(2*(R*A^k)^2):=
         mulL_le (mulL_le
           (pow_le_pow_left₀ (cast_nonneg _) hcount 2) (by norm_num)) (sq_nonneg _)
       _=_:=by rw [pow_mul]; ring)
 have hlogR:lnR R≤ lnR X:=log_le_log (by linarith) (by linarith only [hgeom.2,hX])
 have hAx:A≤ A₀*lnR X:= (hA R hgeom.1).trans (mulL_le hlogR hA₀.le)
 rw [rpow_natCast] at hlogX
 apply h₁.trans
 calc
   _≤2*C^2*R^2*(A₀*lnR X)^(4*k):=
     mulL_le (pow_le_pow_left₀ hA' hAx _) (by positivity)
   _=K*(R^2*lnR X^(4*k)):=by unfold K; rw [mul_pow]; ring
   _≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):=by exact mulL_le (mulL_le hlogX (sq_nonneg _)) hK.le
   _=X^(3/4:ℝ):=by
     rw [show R^2=X^(1/4:ℝ) from zSR3 (by linarith)]
     calc
       _=(K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):=by ring
       _=_:=by rw [mul_inv_cancel₀ hK.ne',one_mul,← rpow_add (by linarith)]; norm_num
   _≤ X:= (rpow_le_rpow_of_exponent_le hX (by norm_num:(3/4:ℝ)≤1)).trans_eq (rpow_one _)
lemma zBC6 (hl:0 < l) (k:ℕ):
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):=by
 have he:l^(2*k)=(l^k)^2:=by rw [← pow_mul,Nat.mul_comm]
 rw [mul_pow,pow_add,he]
 field_simp
 ring
lemma zEE10 {X t l K:ℝ} (hX:0≤ X) (ht:0≤ t) (htX:t≤2*X)
   (hl:1≤ l) (hK:0≤ K) (hKl:4*K≤ l):K*(t/l^2)≤ X/2:=by
 have hl₀:0 < l:=by linarith
 have hl':l≤ l^2:=by nlinarith [mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
 rw [← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hl₀)]
 have h₁:=mulL_le htX hK
 have h₂:=mulR_le (hKl.trans hl') (show 0≤ X/2 by linarith)
 nlinarith only [h₁,h₂]
lemma zEE11 (hW:0 < W) (hbv:zHB3) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (hη₀:(1/2:ℝ)≤η) (hη₁:η≤1) (v:ℕ) {f:ℕ} (hf:0 < f) (hd:f∣ W):
   ∀ᶠ X:ℝ in atTop,
     let R:=sieveRadius X;
     let t:= (η*X+(v:ℝ))/f;
     (zCB2 c*zSE3 W R^Fintype.card ι)^2 *
       (∑ s∈(univF:Finset (Finset (sifted W R))).filter
         (fun s => (subsetProd s:ℝ)≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         zWA t (W*subsetProd s/f))≤ X/2:=by
 classical
 let k:=Fintype.card ι
 let K:=Fintype.card (Finset ι × Finset ι)
 let j:=2*k+2
 let d:=K^2
 let C:=zCB2 c
 have hC:0≤ C:= (zCB3 c).le
 obtain ⟨A₀,hA₀,hEuler⟩:=zES6 hW
 obtain ⟨B,Cbv,hCbv,hbound⟩:=zWA4 hbv d j
 have hf₁:(1:ℝ)≤ f:=by exact_mod_cast hf
 have hwf:=Nat.div_pos (Nat.le_of_dvd hW hd) hf
 let D:= (1/((W/f).totient:ℝ))*A₀^d
 have hD:0≤ D:=by dsimp [D]; positivity
 let N:=sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have hTail:0≤ Tail:=by dsimp [Tail,N]; positivity
 have hη:0 < η:=by linarith
 have ht:= (zTE hη v).atTop_div_const (by positivity:(0:ℝ)<f)
 have hlog:=tendsto_log_atTop.comp ht
 filter_upwards [zES9,eventually_ge_atTop ((v:ℝ)+1),
   zEB hW B hη₀ v hf,ht.eventually_ge_atTop 2,
   hlog.eventually_ge_atTop 1,hlog.eventually_ge_atTop (4*Tail),zRM2 (fun _:Unit => f)] with X hgeom hX hcut ht₂ hlog₁ hlogTail hrad
 dsimp only [Function.comp_apply] at ht₂ hlog₁ hlogTail hrad
 dsimp only
 let R:=sieveRadius X
 let T:=sifted W R
 let A:=zSE3 W R
 let t:ℝ:= (η*X+v)/f
 let Z:= (univF:Finset (Finset T)).filter (fun s => (subsetProd s:ℝ)≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:=fun s => W/f*subsetProd s
 let w:Finset T → ℝ:=fun s => (K:ℝ)^s.card
 have hX₀:0≤ X:=by linarith [cast_nonneg (α:= ℝ) v]
 have ht₀:0≤ t:=by linarith only [ht₂]
 have htX:t≤2*X:=by
   dsimp only [t]
   apply le_trans (div_le_self (by positivity) hf₁)
   have hmul:=mulR_le hη₁ hX₀
   linarith only [hmul,hX]
 have hRt:R≤ t:=by
   dsimp [t]
   apply (le_div_iff₀ (by positivity)).mpr
   exact (hrad ()).trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hX₀,cast_nonneg (α:= ℝ) v])
 have hA:0≤ A:=zero_le_one.trans (zSE4 W R)
 have hAbound:A≤ A₀*lnR t:= (hEuler R hgeom.1).trans
   (mulL_le (log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
 have hp:∀ p∈ T,p.Prime:=fun p hp => zSP11 hp
 have hnot:∀ p∈ T,¬ p∣ W:=fun p hp => zSN hp
 have hinj:Injective q:=fun s t he =>
   zSP20 hp (Nat.eq_of_mul_eq_mul_left hwf he)
 have hmap:∀ s∈ Z,q s∈ IccF 1 Q:=by
   intro s hs
   have hp₀:0 < subsetProd s:=prod_pos (fun p _ => (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hwf hp₀,le_floor ?_⟩
   rw [cast_mul]
   exact mul_le_mul (cast_le.mpr (Nat.div_le_self _ _)) (mem_filter.mp hs).2
     (cast_nonneg _) (cast_nonneg _)
 have htot:=zPM5 hwf hp (fun p hp => fun h => hnot p hp (h.trans (Nat.div_dvd_of_dvd hd))) K Z
 rw [zSE5] at htot
 have htotal:∑ s∈ Z,(w s)^2/((q s).totient:ℝ)≤ D*lnR t^d:=
   htot.trans (by
     calc
       _≤(1/((W/f).totient:ℝ))*(A₀*lnR t)^d:=
         mulL_le (pow_le_pow_left₀ hA hAbound _) (by positivity)
       _=_:=by dsimp [D]; rw [mul_pow]; ring)
 have hBV:∑ s∈ Z,w s*zWA t (q s)≤ N*(t/(lnR t)^j):=
   hbound Z q w ht₂ hlog₁ hcut.1 hcut.2 hinj.injOn hmap hD htotal
 have hE:0≤∑ s∈ Z,w s*zWA t (q s):=
   sum_nonneg (fun s _ => mul_nonneg (pow_nonneg (cast_nonneg K) _) (zWA1 _ _))
 have hcoef:(C*A^k)^2≤(C*(A₀*lnR t)^k)^2:=
   pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
     (mulL_le (pow_le_pow_left₀ hA hAbound _) hC) 2
 have eq (b:ℕ):W*b/f=W/f*b:=by
   rw [mul_comm W b,Nat.mul_div_assoc b hd,mul_comm]
 simp only [eq]
 calc
   _≤(C*(A₀*lnR t)^k)^2*(N*(t/(lnR t)^j)):=
     mul_le_mul hcoef hBV hE (sq_nonneg _)
   _=Tail*(t/lnR t^2):=zBC6 (by linarith) k
   _≤_:=zEE10 hX₀ ht₀ htX hlog₁ hTail hlogTail
lemma zEO1 (hW:0 < W) (hL:0 < L) (hbv:zHB3)
   (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   (hsep:∀ p,p.Prime → ¬ p∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) (m:ι):
   ∀ᶠ X:ℝ in atTop,
     |zOM g W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       zSM10 W (sieveRadius X) (zBA (sieveRadius X) c) (some m)|≤ X:=by
 classical
 have he₁:=zEE11 hW hbv c (η:=1) (by norm_num) le_rfl (h m) (hcop m).pos (hcop m).base
 have he₂:=zEE11 hW hbv c (η:=1/2) le_rfl (by norm_num) (h m) (hcop m).pos (hcop m).base
 filter_upwards [zES9,eventually_ge_atTop (0:ℝ),he₁,he₂,zRM2 g]
   with X hgeom hX he₁ he₂ hrad
 dsimp only at he₁ he₂
 let R:=sieveRadius X
 let T:=sifted W R
 let coeff:=zES3 (fun p:T => (p:ℕ)) (zBA R c)
 let S:Finset (T → Finset ι):=univF.filter (fun d => coeff d≠0)
 let F:= (zCB2 c*zSE3 W R^Fintype.card ι)^2
 have hR1:1≤ R:=one_le_two.trans hgeom.1
 have hp:∀ p∈ T,Nat.Prime p:=fun p hp => zSP11 hp
 have hs:∀ d∈ S,(subsetProd (zSP14 d):ℝ)≤ R:=fun d hd =>
   (zES4 (fun p hp' => (hp p hp').pos)
     (zBA R c) R (fun _ hr => zBA1 (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2).2
 have hs₁:=zSP19 (fun p hp' => (hp p hp').pos) S W hs
   (fun q => zWA ((X+h m)/g m) (q/g m)) (fun _ => zWA1 _ _)
 have hs₂:=zSP19 (fun p hp' => (hp p hp').pos) S W hs
   (fun q => zWA ((X/2+h m)/g m) (q/g m)) (fun _ => zWA1 _ _)
 have herror:=zAO hW g h hcop hX hR1 hrad hsep c (some m)
 dsimp only at herror
 refine herror.trans ?_
 change F*(∑ de∈ S ×ˢ S,
   (zWA ((X+h m)/g m) (zSM8 W (fun p => de.1 p ∪ de.2 p)/g m) +
   zWA ((X/2+h m)/g m) (zSM8 W (fun p => de.1 p ∪ de.2 p)/g m)))≤ X
 rw [sum_add_distrib,mul_add]
 rw [one_mul] at he₁
 rw [show (1/2:ℝ)*X=X/2 by ring] at he₂
 have hF:0≤ F:=sq_nonneg _
 have hb₁:= (mulL_le hs₁ hF).trans he₁
 have hb₂:= (mulL_le hs₂ hF).trans he₂
 linarith only [hb₁,hb₂]
def zSM11 {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ:=
 (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
   boxScale W L (sieveRadius X)^zSD9 m
lemma zSM12 {ι:Type*} [Fintype ι] {W L:ℕ} (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι):
   zSM11 W L X (some m) =
   zSM11 W L X (none:Option ι)*(lnR X/(8*(L:ℝ))):=by
 simp [zSM11,zSD9,Option.elim_some,Option.elim_none,pow_succ]
 have he:boxScale W L (sieveRadius X) =
     ((W.totient:ℝ)/W)*(lnR X/(8*(L:ℝ))):=by
   unfold boxScale sieveRadius
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp
lemma zCM8 {e X α U a b c:ℝ} {d:ℕ} (hα:0≤α) (hU:0 < U) (hX:X≤ e*(α*U^d))
   (hab:|a-α*b|≤ X) (hbc:|b/U^d-c|≤ e):
   (c-2*e)*(α*U^d)≤ a∧a≤(c+2*e)*(α*U^d):=by
 have hU':0 < U^d:=pow_pos hU _
 obtain ⟨hl,hu⟩:=abs_le.mp hbc
 have hlo:(c-e)*U^d≤ b:= (le_div_iff₀ hU').mp (by linarith)
 have hhi:b≤(c+e)*U^d:= (div_le_iff₀ hU').mp (by linarith)
 have hlo':=mulL_le hlo hα
 have hhi':=mulL_le hhi hα
 obtain ⟨hal,hau⟩:=abs_le.mp hab
 constructor <;> nlinarith only [hlo',hhi',hal,hau,hX]
lemma zES10 [Nonempty ι] {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:zHB3)
   (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   (hsep:∀ p,p.Prime → ¬ p∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0) {ε:ℝ} (hε:0 < ε)
   (hmodel:∀ᶠ R:ℝ in atTop,∀ m:Option ι,
     |zSM10 W R (zBA R c) m/boxScale W L R^zSD9 m -
       zBM2 c m (fun _ => 1)|≤ε):
   ∀ᶠ X:ℝ in atTop,∀ m:Option ι,
     (zBM2 c m (fun _ => 1)-2*ε)*zSM11 W L X m
       ≤ zOM g W ν X c h m ∧
     zOM g W ν X c h m
       ≤ (zBM2 c m (fun _ => 1)+2*ε)*zSM11 W L X m:=by
 let U:ℝ → ℝ:=fun X => boxScale W L (sieveRadius X)
 have hU:= (zTB3 hW hL).comp tendsto_sieveRadius
 have hobs:∀ᶠ X:ℝ in atTop,∀ m:Option ι,
     |zOM g W ν X c h m -
       (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
         zSM10 W (sieveRadius X) (zBA (sieveRadius X) c) m|≤ X:=by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact zEO hW hL g h hcop hsep c hc
   | some m => exact zEO1 hW hL hbv g h hcop hsep c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_sieveRadius.eventually hmodel,
   hU.eventually_ge_atTop (1:ℝ),hU.eventually_ge_atTop (2*(W:ℝ)/ε),hobs]
   with X hX hb hU₁ hU₂ ha
 intro m
 let P:=m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 have hP:0 < P:=by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (totient_pos.mpr hW)
 have hPW:P≤(W:ℝ):=by
   cases m
   · exact le_rfl
   · exact cast_le.mpr (Nat.totient_le W)
 have hdeg:1≤ zSD9 m:=by
   have hk:=Fintype.card_pos_iff.mpr (inferInstance:Nonempty ι)
   unfold zSD9
   omega
 have hUpos:0 < U X:=lt_of_lt_of_le zero_lt_one hU₁
 have hpow:U X≤ U X^zSD9 m:=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ hU₁ hdeg)
 have hεpow:2*P≤ε*U X^zSD9 m:=by
   have h₁:2*(W:ℝ)≤ U X*ε:= (div_le_iff₀ hε).mp hU₂
   have h₂:=mulR_le hpow hε.le
   have h₃:=mulL_le hPW (by norm_num:(0:ℝ)≤2)
   linarith only [h₁,h₂,h₃]
 have hα:0≤ X/2/P:=div_nonneg
   (div_nonneg hX.le (show (0:ℝ)≤2 by norm_num)) hP.le
 have hXs:X≤ε*(X/2/P*U X^zSD9 m):=by
   have hh:=mulL_le hεpow hα
   have he:X/2/P*(2*P)=X:=by
     calc
       _=(X/2*2/P)*P:=by ring
       _=X/2*2:=div_mul_cancel₀ _ hP.ne'
       _=X:=by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact zCM8 hα hUpos hXs (ha m) (hb m)
lemma zMM {r I J L s ℓ b c:ℝ} (hr:0≤ r) (hI:0 < I) (hL:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b≤2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L)))≤ c):
   r*(2*ℓ)*b < c:=by
 have hfac:=mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:=by nlinarith only [hJ,hI,mul_nonneg hr hI.le]
 have hh:=mul_lt_mul_of_pos_right hj hfac
 have he:(J/L)/16*(s*ℓ)=(J/2)*(s*(ℓ/(8*L))):=by ring
 calc
   _≤(r*(2*ℓ))*(2*I*s):=
     mulL_le hb (mul_nonneg hr (by positivity))
   _=(4*r*I)*(s*ℓ):=by ring
   _ < (J/2)*(s*(ℓ/(8*L))):=hh.trans_eq he
   _≤_:=hc
lemma zSE6 {I:ℝ} (hI:0 < I):
   ∃ ε:ℝ,0 < ε∧2*ε≤ I∧(k:ℝ)*(2*ε)≤ I/2:=by
 have hk:(0:ℝ)≤ k:=cast_nonneg k
 let ε:=I/(4*((k:ℝ)+1))
 have hden:(0:ℝ) < 4*((k:ℝ)+1):=by linarith
 refine ⟨ε,div_pos hI hden,?_,?_⟩
 · change 2*(I/(4*((k:ℝ)+1)))≤ I
   rw [← mul_div_assoc,div_le_iff₀ hden]
   nlinarith [mul_nonneg hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1))))≤ I/2
   rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hden]
   ring_nf
   linarith
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {p w:ℝ}
lemma zSS8 (f:Finset ι → ℝ) (hf:∀ a,1 < a.card → f a=0):
    ∑ a,f a=f ∅ + ∑ j:ι,f {j}:=by
  let S:=univ.image (fun i:ι => ({i}:Finset ι))
  rw [← sum_subset (subset_univ (insert ∅ S)),sum_insert,sum_image]
  · exact fun i _ j _ h => by simpa using h
  · simp [S]
  · intro a _ ha
    apply hf
    by_contra! h
    rcases zCL2 h with rfl | ⟨i,rfl⟩ <;> simp [S] at ha
def K0 (p:ℝ) (a:Finset ι × Finset ι):=zSK1 p none a
lemma zRO1 (hp:2≤ p) (i:ι):
    ∑ b,|K0 p ({i},b)| = (p-1)⁻¹ + ((Fintype.card ι:ℝ)-1)*((p-1)⁻¹)^2:=by
  let w:= (p-1)⁻¹
  have hw:0≤ w:=by exact inv_nonneg.mpr (by linarith)
  have hp0:0 < p:=by linarith
  have hp1:0 < p-1:=by linarith
  rw [zSS8]
  · have hh (j:ι):|K0 p ({i},{j})| = (if i=j then w - w^2 else 0) + w^2:=by
      by_cases h:i=j
      · subst j
        rw [if_pos rfl,sub_add_cancel]
        have e:K0 p ({i},{i})=w:=by
          simp [K0,zSK1,zSM4,w]
          field_simp
          ring
        rw [e,abs_of_nonneg hw]
      · rw [if_neg h,zero_add]
        have e:K0 p ({i},{j}) = -(w^2):=by
          simp [K0,zSK1,zSM4,Ne.symm h,w]
          field_simp
          ring
        rw [e,abs_neg,abs_of_nonneg (sq_nonneg _)]
    have e:K0 p ({i},∅)=0:=by
      simp [K0,zSK1,zSM4,hp0.ne']
    simp_rw [hh,e,sum_add_distrib]
    simp [w]
    ring
  · intro a ha
    simp [K0,zSK1,not_le.mpr ha]
lemma zRN (hp:2≤ p):
    ∑ b,|K0 p ((∅:Finset ι),b)| = 1:=by
  have hp0:p≠0:=by linarith
  rw [zSS8]
  · simp [K0,zSK1,zSM4,hp0]
  · intro a ha
    simp [K0,zSK1,not_le.mpr ha]
def guardMass (k:ℕ) (w:ℝ):= (1+w)^(k-1) * Real.exp ((k:ℝ)^2*w^2)
lemma zRM3 (hp:2≤ p) (i:ι) (P:Prop) [Decidable P]:
    (∑ a:Finset ι × Finset ι,if (i∈ a.1↔ P) then |K0 p a| else 0) ≤
      guardMass (Fintype.card ι) (p-1)⁻¹ * (if P then (p-1)⁻¹ else 1):=by
  let k:=Fintype.card ι
  let w:= (p-1)⁻¹
  have hw:0≤ w:=inv_nonneg.mpr (by linarith)
  have hk:1≤ k:=Fintype.card_pos_iff.mpr ⟨i⟩
  have hk':(1:ℝ)≤ k:=by exact_mod_cast hk
  let r:=w + ((k:ℝ)-1)*w^2
  have hr:r≤ guardMass k w * w:=by
    have h:=one_add_mul_le_pow (show -2≤ w by linarith) (k-1)
    rw [Nat.cast_sub hk,Nat.cast_one] at h
    have he:=Real.add_one_le_exp ((k:ℝ)^2*w^2)
    have h0:1≤(1+w)^(k-1):=one_le_pow₀ (by linarith)
    unfold guardMass r
    rw [mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_right h hw,mul_le_mul_of_nonneg_right
      (show 1≤ Real.exp ((k:ℝ)^2*w^2) by linarith [sq_nonneg ((k:ℝ)*w)]) hw,
      mul_nonneg (by linarith:0≤(1+w)^(k-1)) (mul_nonneg
        (show 0≤ Real.exp ((k:ℝ)^2*w^2)-1 by linarith [sq_nonneg ((k:ℝ)*w)]) hw)]
  have he:1 + ((k:ℝ)-1)*r≤ guardMass k w:=by
    have h:=one_add_mul_le_pow (show -2≤ w by linarith) (k-1)
    rw [Nat.cast_sub hk,Nat.cast_one] at h
    have he:=Real.add_one_le_exp ((k:ℝ)^2*w^2)
    have h0:1≤(1+w)^(k-1):=one_le_pow₀ (by linarith)
    unfold guardMass r
    nlinarith only [h,he,mul_nonneg (sub_nonneg.mpr h0)
      (sub_nonneg.mpr (show 1≤ Real.exp ((k:ℝ)^2*w^2) by linarith [sq_nonneg ((k:ℝ)*w)])),
      mul_nonneg (show 0≤2*(k:ℝ)-1 by linarith) (sq_nonneg w)]
  rw [Fintype.sum_prod_type,zSS8]
  · simp only [← ite_sum_zero,zRN hp,zRO1 hp,notMem_empty,mem_singleton]
    by_cases h:P
    · simpa [h,k,w,r] using hr
    · have hsum:(∑ j:ι,if i≠ j then r else 0)=(k:ℝ)*r-r:=by
        rw [← sum_filter]
        rw [show (univ.filter (fun j:ι => i≠ j))=univ.erase i by ext; simp [ne_comm]]
        rw [sum_const,nsmul_eq_mul,card_erase_of_mem (mem_univ i),card_univ,Nat.cast_sub hk,Nat.cast_one,sub_mul,one_mul]
      simp only [h,iff_false,if_true,if_false,mul_one]
      change 1 + (∑ j:ι,if i≠ j then r else 0)≤ guardMass k w
      rw [hsum]
      linarith only [he]
  · intro a ha
    simp [K0,zSK1,not_le.mpr ha]
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
abbrev Config (ι:Type*):=Finset ι × Finset ι
def coord (i:ι) (a:T → Config ι):Finset T:=zTS1 (fun q => (a q).1) i
def absK (a:T → Config ι):= ∏ q:T,|K0 (q:ℕ) (a q)|
def bulk (T:Finset ℕ) (k:ℕ):= ∏ q:T,guardMass k (zLW q)
lemma zFM (hp:∀ q∈ T,Nat.Prime q) (i:ι) (s:Finset T):
    (∑ a:T → Config ι,if coord i a=s then absK a else 0) ≤
      bulk T (Fintype.card ι) * subsetWt s:=by
  classical
  let f (q:T) (z:Config ι):=if (i∈ z.1↔ q∈ s) then |K0 (q:ℕ) z| else 0
  have he (a:T → Config ι):(if coord i a=s then absK a else 0) =
      ∏ q,f q (a q):=by
    have hh:coord i a=s ↔ ∀ q,i∈(a q).1↔ q∈ s:=by
      simp only [coord,zTS1,Finset.ext_iff,mem_filter,mem_univ,true_and]
    simp only [hh]
    split
    · rename_i h
      exact prod_congr rfl fun q _ => (if_pos (h q):f q (a q)=_).symm
    · rename_i h
      obtain ⟨q,hq⟩:=not_forall.mp h
      exact (prod_eq_zero (mem_univ q) (if_neg hq:f q (a q)=0)).symm
  simp_rw [he]
  rw [← Fintype.prod_sum f,bulk,subsetWt,← show univ.filter (fun q:T => q∈ s)=s by ext; simp]
  rw [prod_filter,← prod_mul_distrib]
  exact prod_le_prod (fun q _ => sum_nonneg fun z _ => by unfold f; split <;> simp)
    (fun q _ => zRM3 (by exact_mod_cast (hp q q.property).two_le) i (q∈ s))
lemma zMR (hp:∀ q∈ T,Nat.Prime q) (i:ι) (P:ℕ → Prop) [DecidablePred P]:
    (∑ a:T → Config ι,if P (subsetProd (coord i a)) then absK a else 0) ≤
      bulk T (Fintype.card ι) * ∑ s:Finset T,if P (subsetProd s) then subsetWt s else 0:=by
  classical
  rw [← sum_fiberwise univ (coord i),mul_sum]
  refine sum_le_sum fun s _ => ?_
  simp_rw [sum_filter]
  by_cases hs:P (subsetProd s)
  · rw [if_pos hs]
    refine le_trans (le_of_eq ?_) (zFM hp i s)
    refine sum_congr rfl fun a _ => ?_
    by_cases h:coord i a=s <;> simp [h,hs]
  · rw [if_neg hs,mul_zero]
    exact le_of_eq (sum_eq_zero fun a _ => by by_cases h:coord i a=s <;> simp [h,hs])
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} {T:Finset ℕ}
def pin (p:ℝ) (i:ι) (a:Finset ι):=
  ∑ d,zLS1 p a d * (if d ⊆ {i} then 1 else 0)
lemma pinMean (p:ℝ) (i:ι) (d e:Finset ι):
    zPM p none (insert i (d ∪ e)) ∅ =
    (if d ⊆ {i} then 1 else 0) * (if e ⊆ {i} then 1 else 0) * p⁻¹:=by
  have he:(insert i (d ∪ e)).card=1↔ d ⊆ {i} ∧ e ⊆ {i}:=by
    rw [← union_subset_iff,card_eq_one]
    constructor
    · rintro ⟨j,h⟩
      have h':i∈({j}:Finset ι):=h ▸ mem_insert_self _ _
      obtain rfl:=mem_singleton.mp h'
      exact h ▸ subset_insert _ _
    · exact fun h => ⟨i,by ext j; simp only [mem_insert,mem_singleton]; exact or_iff_left_of_imp (fun h' => mem_singleton.mp (h h'))⟩
  simp only [zPM,union_empty,insert_ne_empty,if_false,he,zSM4,Option.elim_none]
  split_ifs <;> simp_all
lemma pinKernel (p:ℝ) (i:ι) (a b:Finset ι):
    (∑ d,∑ e,zLS1 p a d * zLS1 p b e *
       zPM p none (insert i (d ∪ e)) ∅)=pin p i a * pin p i b * p⁻¹:=by
  simp only [pinMean,pin,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun e _ => by ring
lemma pinEval (hp:2≤ p) (i:ι) (f:Finset ι → ℝ):
    (∑ a,f a * pin p i a)=f ∅ - f {i} + (p-1)⁻¹ * ∑ j∈ univ.erase i,f {j}:=by
  have he (j:ι):pin p i {j} = if j=i then -1 else (p-1)⁻¹:=by
    unfold pin
    rw [zLS3]
    by_cases h:j=i
    · simp [h]
      have hp1:0 < p-1:=by linarith
      field_simp
      <;> ring
    · simp [h]
  rw [zSS8]
  · have h0:pin p i ∅ = 1:=by unfold pin; rw [zLS2]; simp
    rw [h0,← add_sum_erase _ _ (mem_univ i),he,if_pos rfl,mul_sum]
    have hs:(∑ j∈ univ.erase i,f {j} * pin p i {j}) =
        ∑ j∈ univ.erase i,(p-1)⁻¹ * f {j}:=by
      exact sum_congr rfl fun j hj => by rw [he,if_neg (mem_erase.mp hj).1,mul_comm]
    rw [hs]
    ring
  · intro a ha
    simp [pin,zLS1,not_le.mpr ha]
lemma zPE4 (hp:2≤ p) (i:ι) {C:ℝ} (f:Finset ι → ℝ) (hf:∀ a,|f a|≤ C):
    |∑ a,f a * pin p i a| ≤ |f ∅ - f {i}| + (p-1)⁻¹ * (Fintype.card ι * C):=by
  have hw:0≤(p-1)⁻¹:=inv_nonneg.mpr (by linarith)
  rw [pinEval hp]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul,abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  refine (abs_sum_le_sum_abs ..).trans ?_
  rw [← card_univ,← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum (fun j _ => hf {j})).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (abs_nonneg _).trans (hf ∅)))
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Function
variable {ι β α:Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype α] [DecidableEq α] {T:Finset ℕ}
lemma zSE7 (f:(β → α) → ℝ) (q:β) (z:α):
    ∑ a,f a=∑ a∈ univ.filter (fun a:β → α => a q=z),∑ b,f (update a q b):=by
  classical
  rw [← sum_product' ]
  refine sum_bij' (fun a _ => (update a q z,a q)) (fun x _ => update x.1 q x.2)
    (fun a _ => by simp) (fun _ _ => mem_univ _) (fun a _ => by simp) ?_ (fun _ _ => by simp)
  rintro ⟨a,b⟩ h
  have ha:a q=z:=by simpa using h
  simp [← ha]
def zS (i:ι) (q:T) (p:T) (z:Config ι):ℝ:=
  if p=q then pin (q:ℕ) i z.1 * pin (q:ℕ) i z.2 * (q:ℝ)⁻¹ else K0 (p:ℕ) z
def hitModel (i:ι) (q:T) (y:(T → Finset ι) → ℝ):=
  ∑ a:T → Config ι,y (fun p => (a p).1) * y (fun p => (a p).2) *
    ∏ p,zS i q p (a p)
def zP (i:ι) (q:T) (y:(T → Finset ι) → ℝ) (a:T → Finset ι):=
  ∑ b,y (update a q b) * pin (q:ℕ) i b
lemma hitEq (i:ι) (q:T) (y:(T → Finset ι) → ℝ):
    hitModel i q y =
    ∑ a∈ univ.filter (fun a:T → Config ι => a q=(∅,∅)),
      zP i q y (fun p => (a p).1) * zP i q y (fun p => (a p).2) *
      (q:ℝ)⁻¹ * ∏ p:T,K0 (p:ℕ) (a p):=by
  classical
  unfold hitModel
  rw [zSE7 _ q (∅,∅)]
  refine sum_congr rfl fun a ha => ?_
  have h:= (mem_filter.mp ha).2
  rw [Fintype.sum_prod_type,zP,zP,sum_mul_sum,sum_mul,sum_mul]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_mul,sum_mul]
  refine sum_congr rfl fun c _ => ?_
  have e1:(fun p => (update a q (b,c) p).1)=update (fun p => (a p).1) q b:=by
    funext p; by_cases e:p=q <;> simp [e]
  have e2:(fun p => (update a q (b,c) p).2)=update (fun p => (a p).2) q c:=by
    funext p; by_cases e:p=q <;> simp [e]
  have e3:(∏ p,zS i q p (update a q (b,c) p)) =
      (pin (q:ℕ) i b * pin (q:ℕ) i c * (q:ℝ)⁻¹) * ∏ p:T,K0 (p:ℕ) (a p):=by
    rw [← mul_prod_erase _ _ (mem_univ q),← mul_prod_erase _ (fun p:T => K0 (p:ℕ) (a p)) (mem_univ q)]
    have he:K0 (q:ℕ) (a q)=1:=by simp [h,K0,zSK1,zSM4]
    rw [he,one_mul,update_self,zS,if_pos rfl]
    congr 1
    exact prod_congr rfl fun p hp => by simp [zS,(mem_erase.mp hp).1]
  rw [e1,e2,e3]
  ring
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
def zFA (i:ι) (q:T) (p:T):Finset ι:=if p=q then {i} else ∅
def zPM6 (i:ι) (q:T) (p:T) (d e:Finset ι):=
  zPM (p:ℕ) none ((d ∪ e) ∪ zFA i q p) ∅
set_option maxHeartbeats 900000 in
lemma zEH (i:ι) (q:T) (y:(T → Finset ι) → ℝ):
   (∑ d:T → Finset ι,∑ e:T → Finset ι,
     zES3 (fun p:T => (p:ℕ)) y d * zES3 (fun p:T => (p:ℕ)) y e *
       ∏ p:T,zPM6 i q p (d p) (e p))=hitModel i q y:=by
 classical
 let P:=fun p:T => ((p:ℕ):ℝ)
 have h (p:T) (a b:Finset ι):
     (∑ d,∑ e,zLS1 (P p) a d * zLS1 (P p) b e *
       zPM6 i q p d e)=zS i q p (a,b):=by
   by_cases e:p=q
   · subst p
     rw [zS,if_pos rfl]
     refine Eq.trans ?_ (pinKernel (P q) i a b)
     exact sum_congr rfl fun d _ => sum_congr rfl fun t _ => by
       rw [zPM6,zFA,if_pos rfl,Finset.union_singleton]
   · rw [zS,if_neg e]
     refine Eq.trans ?_ (zLK (P p) none a b)
     exact sum_congr rfl fun d _ => sum_congr rfl fun t _ => by
       rw [zPM6,zFA,if_neg e,union_empty,← zPM4]
 rw [← zSP13 (fun d e => zES3 P y d * zES3 P y e *
       ∏ p,zPM6 i q p (d p) (e p))]
 unfold zES3
 rw [zIT y y
       (fun j r (z:Config ι) => zLS1 (P j) r z.1)
       (fun j s (z:Config ι) => zLS1 (P j) s z.2)
       (fun j z => zPM6 i q j z.1 z.2)]
 simp_rw [Fintype.sum_prod_type,h]
 exact (zSP13 (fun r s => y r*y s*∏ j,zS i q j (r j,s j))).symm
lemma zOH (hW:0 < W) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   {x y:ℝ} (hx:0≤ x) (hxy:x≤ y) (hRx:∀ i,R*(g i:ℝ)≤ x)
   (hsep:∀ p∈ sifted W R,Injective (fun i => h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (i:ι) (q:sifted W R) {B:ℝ} (hB:0≤ B)
   (hcoeff:∀ d,|zES3 (fun p:sifted W R => (p:ℕ)) a d|≤ B):
   let T:=sifted W R
   let coeff:=zES3 (fun p:T => (p:ℕ)) a
   let S:Finset (T → Finset ι):=univ.filter (fun d => coeff d≠0)
   let I:= (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
   |(∑ n∈ I,zSO2 h coeff n^2 * zSR1 h n (zFA i q)) -
     ((y-x)/(W:ℝ))*hitModel i q a|≤ B^2*(2*(S.card:ℝ)^2):=by
 classical
 dsimp only
 let T:=sifted W R
 let coeff:=zES3 (fun p:T => (p:ℕ)) a
 let I:= (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let F:= (y-x)/(W:ℝ)
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   ∑ n∈ I,zSR1 h n (fun p => de.1 p ∪ de.2 p ∪ zFA i q p)
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:=fun de =>
   F*∏ p:T,zPM6 i q p (de.1 p) (de.2 p)
 have he:∀ de,|obs de-pred de|≤2:=by
   intro de
   have e:=zSS7 hW g h hcop hx hxy hRx hsep none
     (fun p => de.1 p ∪ de.2 p ∪ zFA i q p)
   simpa only [zSO1,Option.elim_none,mul_one,zST7] using! e
 have he':=zWP4 coeff obs pred (fun _ => 2) hB hcoeff he
 rw [← zEH]
 convert he' using 1
 · congr 1
   congr 1
   · rw [Fintype.sum_prod_type]
     simp only [zSO2,pow_two,sum_mul_sum,obs]
     simp only [sum_mul]
     rw [sum_comm]
     refine sum_congr rfl fun d _ => ?_
     rw [sum_comm]
     refine sum_congr rfl fun e _ => ?_
     rw [mul_sum]
     refine sum_congr rfl fun n _ => ?_
     rw [← zSR2,← zSR2]
     unfold coeff; ring
   · rw [Fintype.sum_prod_type]
     simp only [mul_sum]
     exact sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => by unfold pred F; ring))
 · rw [sum_const,nsmul_eq_mul,card_product,Nat.cast_mul]
   ring
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
def shell (R:ℝ) (q:ℕ) (j:Fin L):=Ioc ⌊zBU R j / q⌋₊ ⌊zBU R j⌋₊
def zF (L:ℕ) (R:ℝ) (q:ℕ):=univ.biUnion (shell (L:=L) R q)
lemma zSB5 (hR:1≤ R) (q d:ℕ) (hq:0 < q) (j:Fin L) (hd:d ∉ zF L R q):
    (d∈ zLB R j↔ q*d∈ zLB R j):=by
  have he (k:Fin L):d ≤ ⌊zBU R k⌋₊↔ q*d ≤ ⌊zBU R k⌋₊:=by
    refine ⟨fun h => ?_,fun h => (Nat.le_mul_of_pos_left d hq).trans h⟩
    have hu:d ≤ ⌊zBU R k/q⌋₊:=le_of_not_gt fun h' =>
      hd (mem_biUnion.mpr ⟨k,mem_univ _,mem_Ioc.mpr ⟨h',h⟩⟩)
    apply Nat.le_floor
    have hq':0 < (q:ℝ):=by exact_mod_cast hq
    have hx:0≤ zBU R k:=by
      exact (Nat.cast_nonneg d).trans ((Nat.cast_le.mpr h).trans (Nat.floor_le (by
        unfold zBU; exact Real.rpow_nonneg (by linarith) _)))
    rw [Nat.cast_mul,mul_comm]
    exact (le_div_iff₀ hq').mp ((Nat.cast_le.mpr hu).trans (Nat.floor_le (by positivity)))
  rw [zLB,mem_Ioc,mem_Ioc,he j]
  by_cases hj:j.val=0
  · simp [hj,hq]
  · let k:Fin L:= ⟨j.val-1,by omega⟩
    have hb:zBL R j=zBU R k:=by
      unfold zBL zBU
      rw [show k.val+1=j.val by dsimp [k]; omega]
    simp only [if_neg hj,hb,← not_le,he k]
lemma zSW4 (hR:1≤ R) (hT:∀ p∈ T,Nat.Prime p) (c:(ι → Fin L) → ℝ)
    (a:T → Finset ι) (i:ι) (q:T) (ha:a q = ∅)
    (hd:subsetProd (zTS1 a i) ∉ zF L R q):
    zBA R c (update a q ∅)=zBA R c (update a q {i}):=by
  have hu:update a q ∅ = a:=by rw [← ha,update_eq_self]
  rw [hu]
  unfold zBA zTB
  refine sum_congr rfl fun b _ => congrArg (c b * ·) (prod_congr rfl fun j _ => ?_)
  by_cases hj:j=i
  · subst j
    have he:zTS1 (update a q {i}) i=insert q (zTS1 a i):=by
      ext p; by_cases h:p=q <;> simp [zTS1,h]
    have hn:q ∉ zTS1 a i:=by simp [zTS1,ha]
    simp only [he,show subsetProd (insert q (zTS1 a i)) =
       (q:ℕ)*subsetProd (zTS1 a i) from prod_insert hn]
    simp only [zSB5 hR _ _ (hT q q.property).pos (b i) hd]
  · have he:zTS1 (update a q {i}) j=zTS1 a j:=by
      ext p; by_cases h:p=q <;> simp [zTS1,h,hj,ha]
    simp only [he]
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
def density (W:ℕ):ℝ:= (W.totient:ℝ) / W
lemma zSB6 (hR:1≤ R) {q:ℕ} (hq:1≤(q:ℝ)) (hqR:(q:ℝ)≤ R^(1/(L:ℝ)))
    (hC:∀ x:ℝ,1≤ x → |(∑ d∈ Ioc 0 ⌊x⌋₊,zSP3 W d) - density W * Real.log x|≤ C)
    (j:Fin L):
    ∑ d∈ shell R q j,zSP3 W d≤ density W * Real.log q + 2*C:=by
  let x:=zBU R j
  have hx:(q:ℝ)≤ x:=hqR.trans (Real.rpow_le_rpow_of_exponent_le hR
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos j.val) (Nat.cast_nonneg L)))
  have hx':=hq.trans hx
  have hq0:0 < (q:ℝ):=by linarith
  have hlo:1≤ x/q:= (one_le_div hq0).mpr hx
  have hhi:=div_le_self (show 0≤ x by linarith) hq
  have e:(∑ d∈ Ioc 0 ⌊x⌋₊,zSP3 W d) =
      (∑ d∈ Ioc 0 ⌊x/q⌋₊,zSP3 W d) + ∑ d∈ shell R q j,zSP3 W d:=by
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le _) (Nat.floor_mono hhi),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    rfl
  have h1:= (abs_le.mp (hC x hx')).2
  have h2:= (abs_le.mp (hC _ hlo)).1
  rw [Real.log_div (by linarith:x≠0) hq0.ne'] at h2
  linarith only [e,h1,h2]
lemma zFB (hR:1≤ R) {q:ℕ} (hq:1≤(q:ℝ)) (hqR:(q:ℝ)≤ R^(1/(L:ℝ)))
    (hC:∀ x:ℝ,1≤ x → |(∑ d∈ Ioc 0 ⌊x⌋₊,zSP3 W d) - density W * Real.log x|≤ C):
    (∑ s:Finset (sifted W R),if subsetProd s∈ zF L R q then subsetWt s else 0)
     ≤ L * (density W * Real.log q + 2*C):=by
  classical
  have hsub:zF L R q ⊆ Ioc 0 ⌊R⌋₊:=by
    intro n hn
    obtain ⟨j,_,hj⟩:=mem_biUnion.mp hn
    obtain ⟨hl,hu⟩:=mem_Ioc.mp hj
    exact mem_Ioc.mpr ⟨Nat.zero_le _ |>.trans_lt hl,hu.trans (Nat.floor_mono (zBU1 hR j))⟩
  have hf (d:ℕ):0≤ zSP3 W d:=by simp [zSP3]; split <;> positivity
  rw [← sum_filter,zSS5 W R _ hsub]
  let S:=zF L R q
  calc
    _≤∑ d∈ S,∑ j:Fin L,if d∈ shell R q j then zSP3 W d else 0:=by
      refine sum_le_sum fun d hd => ?_
      obtain ⟨j,hj,h⟩:=mem_biUnion.mp hd
      exact (le_of_eq (if_pos h).symm).trans
        (single_le_sum (f:=fun a => if d∈ shell R q a then zSP3 W d else 0)
          (fun _ _ => by split; exact hf _; exact le_rfl) hj)
    _=∑ j:Fin L,∑ d∈ shell R q j,zSP3 W d:=by
      rw [sum_comm]
      refine sum_congr rfl fun j hj => ?_
      rw [← sum_filter,show S.filter (fun d => d∈ shell R q j)=shell R q j from
        filter_mem_eq_inter.trans (inter_eq_right.mpr (fun d hd => mem_biUnion.mpr ⟨j,hj,hd⟩))]
    _≤∑ _j:Fin L,(density W * Real.log q + 2*C):=
      sum_le_sum fun j _ => zSB6 hR hq hqR hC j
    _=_:=by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
lemma zBN1 (hp:∀ q∈ T,Nat.Prime q) (k:ℕ):0≤ bulk T k:=by
  apply prod_nonneg
  intro q _
  have:=zLW1 (hp q q.property)
  unfold guardMass
  positivity
lemma zFM1 (i:ι):
    (∑ a:sifted W R → Config ι,absK a) ≤
      bulk (sifted W R) (Fintype.card ι) * zSE3 W R:=by
  have e:(∑ s:Finset (sifted W R),subsetWt s)=zSE3 W R:=by
    rw [← zSE5,prod_one_add,powerset_univ]
    rfl
  simpa only [if_true,e] using zMR (T:=sifted W R)
    (fun p hp => zSP11 hp) i (fun _ => True)
lemma zPA1 (hp:∀ q∈ T,Nat.Prime q) (i:ι) (q:T)
    (y:(T → Finset ι) → ℝ) (hy:∀ a,|y a|≤ C) (a:T → Finset ι):
    |zP i q y a|≤2*C + zLW q * (Fintype.card ι * C):=by
  have h:=zPE4 (by exact_mod_cast (hp q q.property).two_le:2≤((q:ℕ):ℝ))
    i (fun b => y (update a q b)) (fun b => hy _)
  apply h.trans
  refine add_le_add ?_ le_rfl
  exact (abs_sub ..).trans ((add_le_add (hy _) (hy _)).trans_eq (two_mul _).symm)
lemma roughPrice (hR:1≤ R) (hp:∀ q∈ T,Nat.Prime q) (i:ι) (q:T)
    (c:(ι → Fin L) → ℝ) (a:T → Config ι) (ha:a q=(∅,∅)):
    let y:=zBA (T:=T) R c
    let B:=zCB2 c
    let k:ℝ:=Fintype.card ι
    let loss:= (if subsetProd (coord i a)∈ zF L R q then 2*B else 0) +
        zLW q * (k*B)
    |zP i q y (fun p => (a p).1) * zP i q y (fun p => (a p).2) *
      (q:ℝ)⁻¹ * ∏ p:T,K0 (p:ℕ) (a p)| ≤
      loss * ((2+k)*B) * (q:ℝ)⁻¹ * absK a:=by
  classical
  intro y B k loss
  have hb:0≤ B:= (zCB3 c).le
  have hy:∀ z,|y z|≤ B:=fun z => zAT hR c hb (zAC11 c) _
  have hq:2≤((q:ℕ):ℝ):=by exact_mod_cast (hp q q.property).two_le
  have hw:zLW q≤1:=inv_le_one_of_one_le₀ (by linarith)
  have hl:|zP i q y (fun p => (a p).1)|≤ loss:=by
    unfold loss
    split
    · exact zPA1 hp i q y hy _
    · rename_i h
      have he:=zSW4 hR hp c (fun p => (a p).1) i q (by simp [ha]) h
      have h':=zPE4 hq i (fun b => y (update (fun p => (a p).1) q b)) (fun b => hy _)
      change y _=y _ at he
      simp only [he,sub_self,abs_zero] at h'
      exact h'
  have hr:|zP i q y (fun p => (a p).2)|≤(2+k)*B:=by
    apply (zPA1 hp i q y hy _).trans
    rw [add_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_left (by positivity) hw)
  have hkn:0≤ absK a:=prod_nonneg fun _ _ => abs_nonneg _
  rw [abs_mul,abs_mul,abs_mul,abs_inv,abs_of_nonneg (Nat.cast_nonneg (q:ℕ):0≤(q:ℝ)),Finset.abs_prod]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul hl hr (abs_nonneg _) ((abs_nonneg _).trans hl)) (by positivity)) hkn
lemma zHU (hR:1≤ R) (i:ι) (q:sifted W R) (c:(ι → Fin L) → ℝ)
    (hqR:(q:ℝ)≤ R^(1/(L:ℝ)))
    (hC:∀ x:ℝ,1≤ x → |(∑ d∈ Ioc 0 ⌊x⌋₊,zSP3 W d) - density W * Real.log x|≤ C):
    let k:=Fintype.card ι
    let B:=zCB2 c
    hitModel i q (zBA R c) ≤
      ((2+(k:ℝ))*B^2 * bulk (sifted W R) k) *
        (2*L*(density W*Real.log q + 2*C) + zLW q*k*zSE3 W R) * (q:ℝ)⁻¹:=by
  classical
  intro k B
  let T:=sifted W R
  let E:=bulk T k
  let A:=zSE3 W R
  let G:=fun a:T → Config ι => subsetProd (coord i a)∈ zF L R q
  let U:= (2+(k:ℝ))*B
  let V:=zLW q * ((k:ℝ)*B)
  have hp:∀ p∈ T,Nat.Prime p:=fun p h => zSP11 h
  have hb:0≤ B:= (zCB3 c).le
  have he:0≤ E:=zBN1 hp k
  have hw:=zLW1 (hp q q.property)
  have hu:0≤ U:=by unfold U; positivity
  have hv:0≤ V:=by unfold V; positivity
  have hq:1≤(q:ℝ):=by exact_mod_cast (hp q q.property).pos
  have hg:(∑ a:T → Config ι,if G a then absK a else 0) ≤
      E * (L * (density W * Real.log q + 2*C)):=
    (zMR hp i (fun d => d∈ zF L R q)).trans
      (mul_le_mul_of_nonneg_left (zFB hR hq hqR hC) he)
  rw [hitEq]
  let F (a:T → Config ι):=
    ((2*B)*(if G a then absK a else 0) + V * absK a)*U*(q:ℝ)⁻¹
  apply le_trans (b:= ∑ a,F a)
  · refine le_trans (b:= ∑ a∈ univ.filter (fun a:T → Config ι => a q=(∅,∅)),F a)
      (sum_le_sum fun a ha => (le_abs_self _).trans ((roughPrice hR hp i q c a
        (mem_filter.mp ha).2).trans_eq ?_)) ?_
    · change ((if G a then 2*B else 0)+V)*U*(q:ℝ)⁻¹*absK a=F a
      unfold F
      split <;> ring
    · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ => ?_
      have hk:0≤ absK a:=prod_nonneg fun _ _ => abs_nonneg _
      unfold F
      split <;> positivity
  · unfold F
    rw [← sum_mul,← sum_mul,sum_add_distrib,← mul_sum,← mul_sum]
    refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
        (mul_le_mul_of_nonneg_left (zFM1 i) hv)) hu) (by positivity)) ?_
    unfold E V U T
    exact le_of_eq (by ring)
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
lemma zLF {X:ℕ} (hx:0 < X):
    ∑ p∈ X.primesLE,(↑(X/p:ℕ):ℝ)*Real.log p≤ X * Real.log (X:ℝ):=by
  have he:X.primesLE=X.factorial.primeFactors:=by
    ext p
    rw [Nat.mem_primesLE,Nat.mem_primeFactors]
    by_cases h:p.Prime
    · simp [h,h.dvd_factorial,Nat.factorial_ne_zero]
    · simp [h]
  have h1:=Nat.prod_primeFactors_pow_factorization (Nat.factorial_ne_zero X)
  rw [← he] at h1
  have h2:=Real.log_le_log (by exact_mod_cast Nat.factorial_pos X:(0:ℝ) < X.factorial)
    (show (X.factorial:ℝ)≤(X:ℝ)^X by exact_mod_cast Nat.factorial_le_pow X)
  rw [Real.log_pow] at h2
  conv_lhs at h2 => rw [h1,Nat.cast_prod,Real.log_prod (by
    intro p hp
    have:= (Nat.mem_primesLE.mp hp).2.pos
    positivity)]
  apply le_trans _ h2
  apply sum_le_sum
  intro p hp
  rw [Nat.cast_pow,Real.log_pow]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
  apply Nat.cast_le.mpr
  obtain ⟨hl,pr⟩:=Nat.mem_primesLE.mp hp
  rw [Nat.factorization_factorial pr (Nat.lt_succ_self _)]
  simpa using single_le_sum (f:=fun i => X/p^i) (fun _ _ => Nat.zero_le _)
    (show 1∈ Ico 1 (Nat.log p X + 1) from mem_Ico.mpr ⟨le_rfl,by have:=Nat.log_pos pr.one_lt hl; omega⟩)
lemma zWS2 (Z:ℝ) (hz:1≤ Z) (S:Finset ℕ)
    (hs:∀ p∈ S,Nat.Prime p∧(p:ℝ)≤ Z):
    ∑ p∈ S,Real.log p * (p:ℝ)⁻¹≤2*Real.log Z:=by
  let N:= ⌊Z⌋₊
  have hn:0 < N:=Nat.floor_pos.mpr hz
  have hs':S ⊆ N.primesLE:=fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_floor (hs p hp).2,(hs p hp).1⟩
  have hn':0 < (N:ℝ):=by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ hn'
  calc
    _≤2 * ∑ p∈ S,(↑(N/p:ℕ):ℝ)*Real.log p:=by
      rw [mul_sum,mul_sum]
      refine sum_le_sum fun p hp => ?_
      have he:(N:ℝ) * (p:ℝ)⁻¹≤2 * ↑(N/p:ℕ):=by
        have h1:=Nat.lt_floor_add_one ((N:ℝ)/p)
        rw [Nat.floor_div_natCast,Nat.floor_natCast] at h1
        have h2:(1:ℝ)≤↑(N/p:ℕ):=by
          exact_mod_cast Nat.div_pos (Nat.mem_primesLE.mp (hs' hp)).1 (hs p hp).1.pos
        rw [← div_eq_mul_inv]
        linarith
      nlinarith only [mul_le_mul_of_nonneg_right he (Real.log_natCast_nonneg p)]
    _≤2 * (N * Real.log (N:ℝ)):=by
      exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hs'
        (fun p _ _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))).trans
        (zLF hn)) (by norm_num)
    _≤_:=by
      nlinarith only [mul_le_mul_of_nonneg_left
        (Real.log_le_log hn' (Nat.floor_le (by linarith:0≤ Z))) hn'.le]
lemma tinyCost {ρ:ℝ} (hr:0 < ρ) (hC:0≤ C):
    ∀ᶠ Z:ℝ in atTop,∀ S:Finset ℕ,(∀ p∈ S,Nat.Prime p∧(p:ℝ)≤ Z) →
    ∑ p∈ S,(ρ * Real.log p + 2*C) * (p:ℝ)⁻¹≤5*ρ*Real.log Z:=by
  let M:= ⌊Real.exp (2*C/ρ)⌋₊
  let f (p:ℕ):=2*C*(p:ℝ)⁻¹
  let A:= ∑ p∈ Iic M,f p
  filter_upwards [eventually_ge_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (A/ρ)]
    with Z hz ha S hs
  calc
    _≤∑ p∈ S,(2*ρ*(Real.log p * (p:ℝ)⁻¹) + if p≤ M then f p else 0):=by
      refine sum_le_sum fun p hp => ?_
      split
      · unfold f
        nlinarith only [mul_nonneg (mul_nonneg hr.le (Real.log_natCast_nonneg p))
          (inv_nonneg.mpr (Nat.cast_nonneg p:(0:ℝ)≤ p))]
      · rename_i h
        have hp':(0:ℝ) < p:=by exact_mod_cast (hs p hp).1.pos
        have hel:Real.exp (2*C/ρ)≤ p:=le_of_not_gt fun h' => h (Nat.le_floor h'.le)
        have h':= (div_le_iff₀ hr).mp ((Real.exp_le_exp.mp
          (by rwa [Real.exp_log hp']:Real.exp (2*C/ρ)≤ Real.exp (Real.log p))))
        nlinarith only [mul_le_mul_of_nonneg_right h' (inv_nonneg.mpr hp'.le)]
    _≤2*ρ*(2*Real.log Z)+A:=by
      rw [sum_add_distrib,← mul_sum,← sum_filter]
      refine add_le_add (mul_le_mul_of_nonneg_left (zWS2 Z hz S hs) (by positivity)) ?_
      exact sum_le_sum_of_subset_of_nonneg (fun p hp => mem_Iic.mpr (mem_filter.mp hp).2)
        (fun p _ _ => by unfold f; positivity)
    _≤_:=by linarith [(div_le_iff₀ hr).mp ha]
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
variable {D k:ℕ}
lemma bulkBound (hD:1≤ D) (hw:∀ p≤ D,Nat.Prime p → p∣ W) (R:ℝ) (k:ℕ):
    bulk (sifted W R) k≤(zSE3 W R)^(k-1) * Real.exp ((k:ℝ)^2*4):=by
  unfold bulk guardMass
  rw [prod_mul_distrib,prod_pow,zSE5,← Real.exp_sum,← mul_sum]
  have ha:=zSE4 W R
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (by linarith) _)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [← sum_subtype (sifted W R) (fun _ => Iff.rfl) (fun p => (zLW p)^2)]
  exact (zSP12 hD hw R).trans (div_le_self (by norm_num) (by exact_mod_cast hD))
def zSS9 (W:ℕ) (R Z:ℝ):= (sifted W R).filter (fun p:ℕ => (p:ℝ)≤ Z)
def smallPr (W:ℕ) (R Z:ℝ):=
  univ.filter (fun p:sifted W R => ((p:ℕ):ℝ)≤ Z)
lemma zT (W:ℕ) (R Z:ℝ) (f:ℕ → ℝ):
    ∑ p∈ smallPr W R Z,f p=∑ p∈ zSS9 W R Z,f p:=by
  rw [smallPr,zSS9,sum_filter,sum_filter]
  exact (sum_subtype (sifted W R) (fun _ => Iff.rfl)
    (fun p => if (p:ℝ)≤ Z then f p else 0)).symm
lemma zCC1 (hD:1≤ D) (hw:∀ p≤ D,Nat.Prime p → p∣ W)
    {Z:ℝ} (k L:ℕ)
    (ht:∑ p∈ zSS9 W R Z,(density W * Real.log p + 2*C) * (p:ℝ)⁻¹ ≤
      5*density W * Real.log Z):
    ∑ q∈ smallPr W R Z,
      (2*L*(density W*Real.log q + 2*C) + zLW q*k*zSE3 W R) * (q:ℝ)⁻¹ ≤
      2*L*(5*density W*Real.log Z) + (4/(D:ℝ))*k*zSE3 W R:=by
  have he:(∑ p∈ zSS9 W R Z,zLW p * (p:ℝ)⁻¹)≤4/(D:ℝ):=by
    refine le_trans (b:= ∑ p∈ sifted W R,(zLW p)^2) ?_ (zSP12 hD hw R)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show zSS9 W R Z ⊆ sifted W R from filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    refine sum_le_sum fun p hp => ?_
    have hp':=zSP11 (mem_filter.mp hp).1
    have hu:(2:ℝ)≤ p:=by exact_mod_cast hp'.two_le
    rw [sq]
    apply mul_le_mul_of_nonneg_left _ (zLW1 hp')
    unfold zLW
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have ha:=zSE4 W R
  rw [zT W R Z (fun q => (2*L*(density W*Real.log q + 2*C) +
    zLW q*k*zSE3 W R) * (q:ℝ)⁻¹)]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity:(0:ℝ)≤2*L))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg k)) (by linarith:0≤ zSE3 W R)))
  rw [mul_sum,sum_mul,sum_mul,← sum_add_distrib]
  exact sum_congr rfl fun p _ => by ring
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
variable {D:ℕ}
def tiny (W D:ℕ) (R:ℝ):=smallPr W R (R ^ (1/(D:ℝ)))
def price (c:(ι → Fin L) → ℝ):=
  let k:=Fintype.card ι
  (2+(k:ℝ)) * (zCB2 c)^2 * ((9*(L:ℝ))^(k-1) * Real.exp ((k:ℝ)^2*4)) *
    (10*(L:ℝ)^2 + 36*k*L)
lemma totalHit (hL:0 < L) (hD:L≤ D) (hw:∀ p≤ D,Nat.Prime p → p∣ W)
    (hW:0 < W) (i:ι) (c:(ι → Fin L) → ℝ):
    ∀ᶠ R:ℝ in atTop,(∑ q∈ tiny W D R,hitModel i q (zBA R c)) ≤
      price c / D * boxScale W L R ^ Fintype.card ι:=by
  let k:=Fintype.card ι
  let B:=zCB2 c
  have hk:1≤ k:=Fintype.card_pos_iff.mpr ⟨i⟩
  have hl:(0:ℝ) < L:=by exact_mod_cast hL
  have hd:(0:ℝ) < D:=by exact_mod_cast hL.trans_le hD
  have hρ:0 < density W:=div_pos (by exact_mod_cast Nat.totient_pos.mpr hW) (by positivity)
  obtain ⟨C,hC⟩:=zSI6 hW
  have hc:= (abs_nonneg _).trans (hC 1 le_rfl)
  have ht:= (tendsto_rpow_atTop (by positivity:0 < 1 / (D:ℝ))).eventually (tinyCost hρ hc)
  filter_upwards [ht,zES7 hW hL,eventually_gt_atTop (1:ℝ)]
    with R hsum ha hr
  let Z:=R^(1/(D:ℝ))
  let A:=zSE3 W R
  let U:=boxScale W L R
  let E:=bulk (sifted W R) k
  let M:= (2+(k:ℝ))*B^2
  have hm:0≤ M:=by unfold M; positivity
  have he:0≤ E:=zBN1 (fun p hp => zSP11 hp) _
  have hu:0 < U:=zBS hW hL hr
  have ha0:0≤ A:=le_trans zero_le_one (zSE4 _ _)
  have hd':=hL.trans_le hD
  have hs:=zCC1 hd' hw (R:=R) (Z:=Z) k L (hsum _ (fun p hp =>
    ⟨zSP11 (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩))
  have hz:Z≤ R^(1/(L:ℝ)):=Real.rpow_le_rpow_of_exponent_le hr.le
    (one_div_le_one_div_of_le hl (by exact_mod_cast hD))
  have hE:E≤(9*L*U)^(k-1)*Real.exp ((k:ℝ)^2*4):=
    (bulkBound hd' hw R k).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha0 ha _) (Real.exp_pos _).le)
  have hZ:density W*Real.log Z=U*L/D:=by
    unfold Z U boxScale density
    rw [Real.log_rpow (by linarith)]
    field_simp
  have hF:2*L*(5*density W*Real.log Z) + (4/(D:ℝ))*k*A ≤
      (10*(L:ℝ)^2 + 36*k*L)*U/D:=by
    have hh:=mul_le_mul_of_nonneg_left ha (by positivity:0≤(4/(D:ℝ))*k)
    rw [mul_assoc (5:ℝ),hZ]
    exact (add_le_add le_rfl hh).trans_eq (by unfold U; ring)
  refine le_trans (b:=M*E*_) ?_ (le_trans
    (mul_le_mul_of_nonneg_left (hs.trans hF) (mul_nonneg hm he)) ?_)
  · rw [mul_sum]
    refine sum_le_sum fun q hq => ?_
    have h:=zHU hr.le i q c (le_trans (mem_filter.mp hq).2 hz) hC
    exact h.trans_eq (by dsimp only [M,E,k,B]; ring)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hm) (by positivity)).trans_eq ?_
    change M * _ * _=price c / D * U^k
    have ht':U^k=U^(k-1)*U:=by rw [← pow_succ,Nat.sub_add_cancel hk]
    rw [ht',mul_pow]
    unfold price M k B
    ring
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Filter Finset Real Function
open Finset renaming univ → univF,mem_Ioc → memIocF,mem_univ → mem_univF
open Real renaming log → lnR,log_pos → log_posR,log_pow → log_powR
open Nat (cast_nonneg cast_le floor_le)
open _root_.Nat renaming cast_pos → cast_posN
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {W L ν k:ℕ}
def zPO (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (i:ι)
    (q:sifted W (sieveRadius X)):=
  ∑ n∈ zSI8 W ν X,zSW3 W (sieveRadius X) c h n^2*zSR1 h n (zFA i q)
lemma zPA2 (hW:0 < W) (hL:0 < L) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   (hsep:∀ p,p.Prime → ¬ p∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0):
   ∀ᶠ X:ℝ in atTop,∀ i:ι,∀ q:sifted W (sieveRadius X),
     |zPO W ν X c h i q -
       (X/2/(W:ℝ)) *
       hitModel i q (zBA (sieveRadius X) c)|≤ X^(3/4:ℝ):=by
 classical
 obtain ⟨A₀,hA₀,hA⟩:=zES6 hW
 let k:=Fintype.card ι
 let C:=zCB2 c
 let K:=2*C^2*A₀^(4*k)
 have hK:0 < K:=by
   have hC:0 < C:=zCB3 c
   dsimp [K]
   positivity
 have hlog:=zEL1 (↑(4*k:ℕ)) (b:=1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [zES9,eventually_ge_atTop (1:ℝ),hlog,zRM2 g] with X hgeom hX hlogX hrad
 intro i q
 let R:=sieveRadius X
 let A:=zSE3 W R
 let T:=sifted W R
 let coeff:=zES3 (fun p:T => (p:ℕ)) (zBA R c)
 let S:Finset (T → Finset ι):=univF.filter (fun d => coeff d≠0)
 have hR1:1≤ R:=one_le_two.trans hgeom.1
 have hR0:0≤ R:=zero_le_one.trans hR1
 have hA':0≤ A:=zero_le_one.trans (zSE4 W R)
 have hp:∀ p∈ T,Nat.Prime p:=fun p hp => zSP11 hp
 have hcount:=zCS4 (T:=T) (fun p hp' => (hp p hp').two_le) hR0 S
   (fun d hd => zES4 (fun p hp' => (hp p hp').pos)
     (zBA R c) R (fun _ hr => zBA1 (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2)
 rw [zSE5] at hcount
 have ha:∀ d,|zES3 (fun p:T => (p:ℕ)) (zBA R c) d|≤ C*A^Fintype.card ι:=by
   intro d
   change _≤ C*zSE3 W R^Fintype.card ι
   rw [← zSE5 W R]
   exact zES5 (fun p hp => (zSP11 hp).two_le)
     (zBA R c) (zCB3 c).le (fun a => zAT hR1 c (zCB3 c).le (zAC11 c) _) d
 have he:=zOH hW g h hcop (show 0≤ X/2 by linarith)
   (show X/2≤ X by linarith) hrad
   (fun p hp => hsep p (zSP11 hp) (zSN hp))
   (zBA R c) i q (mul_nonneg (zCB3 c).le (pow_nonneg hA' _)) ha
 dsimp only at he
 rw [show X-X/2=X/2 by ring] at he
 have h₁:=he.trans (show (C*A^k)^2 * (2*(S.card:ℝ)^2)≤2*C^2*R^2*A^(4*k) by
     calc
       _≤(C*A^k)^2*(2*(R*A^k)^2):=
         mulL_le (mulL_le
           (pow_le_pow_left₀ (cast_nonneg _) hcount 2) (by norm_num)) (sq_nonneg _)
       _=_:=by rw [pow_mul]; ring)
 have hlogR:lnR R≤ lnR X:=log_le_log (by linarith) (by linarith only [hgeom.2,hX])
 have hAx:A≤ A₀*lnR X:= (hA R hgeom.1).trans (mulL_le hlogR hA₀.le)
 rw [rpow_natCast] at hlogX
 apply h₁.trans
 calc
   _≤2*C^2*R^2*(A₀*lnR X)^(4*k):=
     mulL_le (pow_le_pow_left₀ hA' hAx _) (by positivity)
   _=K*(R^2*lnR X^(4*k)):=by unfold K; rw [mul_pow]; ring
   _≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):=by exact mulL_le (mulL_le hlogX (sq_nonneg _)) hK.le
   _=X^(3/4:ℝ):=by
     rw [show R^2=X^(1/4:ℝ) from zSR3 (by linarith)]
     calc
       _=(K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):=by ring
       _=_:=by rw [mul_inv_cancel₀ hK.ne',one_mul,← rpow_add (by linarith)]; norm_num
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
variable {D:ℕ}
lemma zCT1 (W D:ℕ) {R:ℝ} (hr:0≤ R):((tiny W D R).card:ℝ)≤ R:=by
  refine le_trans (b:= (⌊R⌋₊:ℝ)) ?_ (Nat.floor_le hr)
  apply Nat.cast_le.mpr
  apply (card_le_card (filter_subset _ _)).trans
  rw [card_univ,Fintype.card_coe]
  apply (card_le_card (filter_subset _ _)).trans
  simp
lemma totalPin (hW:0 < W) (hL:0 < L) (g h:ι → ℕ) (hcop:∀ i,Precise (g i) (ν+h i) W)
   (hsep:∀ p,p.Prime → ¬ p∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a,L < ∑ i,((a i).val+1) → c a=0)
   (hD:L≤ D) (hw:∀ p≤ D,Nat.Prime p → p∣ W) (i:ι)
   {ε:ℝ} (he:0 < ε) (hd:price c / D≤ε):
   ∀ᶠ X:ℝ in atTop,(∑ q∈ tiny W D (sieveRadius X),zPO W ν X c h i q) ≤
      2*ε*zSM11 W L X (none:Option ι):=by
  have hU:= (zTB3 hW hL).comp tendsto_sieveRadius
  filter_upwards [zPA2 hW hL g h hcop hsep c hc,
    tendsto_sieveRadius.eventually (totalHit hL hD hw hW i c),
    hU.eventually_ge_atTop (1:ℝ),hU.eventually_ge_atTop (2*W/ε),eventually_ge_atTop (1:ℝ)]
    with X hx hm hu hv hX
  let R:=sieveRadius X
  let U:=boxScale W L R
  let k:=Fintype.card ι
  have hu':1≤ U:=hu
  have h0:0≤ X:=by linarith
  have hk:1≤ k:=Fintype.card_pos_iff.mpr ⟨i⟩
  have hcost:X≤ε*(X/2/W*U^k):=by
    have hl:= (div_le_iff₀ he).mp (show (2*(W:ℝ)/ε)≤ U from hv)
    have hpow:U≤ U^k:= (pow_one U).symm.trans_le (pow_le_pow_right₀ hu' hk)
    have h':=mul_le_mul_of_nonneg_left (hl.trans (mul_le_mul_of_nonneg_right hpow he.le))
      (show 0≤ X/2/(W:ℝ) by positivity)
    rw [show X/2/(W:ℝ)*(2*W)=X by field_simp] at h'
    exact h'.trans_eq (by ring)
  have hc':(↑(tiny W D R).card:ℝ)*X^(3/4:ℝ)≤ X:=by
    refine (mul_le_mul_of_nonneg_right (zCT1 W D (Real.rpow_nonneg h0 (1/8:ℝ)))
      (Real.rpow_nonneg h0 _)).trans ?_
    rw [← Real.rpow_add (by linarith:0 < X)]
    exact (Real.rpow_le_rpow_of_exponent_le hX (by norm_num:(1/8:ℝ)+3/4≤1)).trans_eq (Real.rpow_one _)
  have hsum:=sum_le_sum (s:=tiny W D R) fun q _ => (sub_le_iff_le_add.mp (abs_le.mp (hx i q)).2)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at hsum
  refine (hsum.trans (add_le_add (hc'.trans hcost)
    (mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_right hd
      (pow_nonneg (zero_le_one.trans hu') _))) (by positivity)))).trans_eq ?_
  change ε*(X/2/W*U^k) + X/2/W*(ε*U^k)=2*ε*(X/2/W*U^k)
  ring
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Finset Filter Function
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
  {W ν L:ℕ} {R X C:ℝ}
variable {D k:ℕ}
lemma zFV1 (q:T) (h:ι → ℕ) (i:ι) (n:ℕ):
    zSR1 h n (zFA i q)=if (q:ℕ)∣ n+h i then 1 else 0:=by
  classical
  have he:(∀ p:T,∀ j∈ zFA i q p,(p:ℕ)∣ n+h j)↔(q:ℕ)∣ n+h i:=by
    refine ⟨fun a => a q i (by simp [zFA]),?_⟩
    intro a p j hj
    by_cases b:p=q
    · subst p
      simp [zFA] at hj
      exact hj ▸ a
    · simp [zFA,b] at hj
  simp only [zSR1,he]
lemma extractClean (i:Fin k) (h:Fin k → ℕ) (S:Finset ℕ) (s:Finset T)
    (u:ℕ → ℝ) (f:ℕ → Fin k → ℕ) {I ε A l:ℝ} (hi:0 < I) (ha:0 < A)
    (hl:0 < l) (he:(k:ℝ)*(2*ε)≤ I/2)
    (hp:(∑ q∈ s,∑ n∈ S,u n^2 * zSR1 h n (zFA i q))≤2*ε*A)
    (h1:∑ n∈ S,u n^2≤2*I*A)
    (h2:4*l*(2*I*A) < ∑ n∈ S,u n^2 * ∑ j,primeLog (f n j))
    (hlog:∀ n∈ S,∀ j,(f n j).Prime → Real.log (f n j)≤ l):
    ∃ n∈ S,3≤(univ.filter (fun j => (f n j).Prime)).card ∧
       ∀ q∈ s,¬ (q:ℕ)∣ n+h i:=by
  classical
  by_contra! hbad
  rw [sum_comm] at hp
  have hpt (n:ℕ) (hn:n∈ S):
      u n^2 * (∑ j,primeLog (f n j))≤3*l*u n^2 +
        (k:ℝ)*l*(∑ q∈ s,u n^2 * zSR1 h n (zFA i q)):=by
    have hc:=zPL6 (f n) (hlog n hn)
    have hnn (q:T) (_:q∈ s):0≤ u n^2 * zSR1 h n (zFA i q):=by
      rw [zFV1]
      split <;> positivity
    apply (mul_le_mul_of_nonneg_left hc (sq_nonneg _)).trans
    by_cases h3:3≤(univ.filter (fun j => (f n j).Prime)).card
    · obtain ⟨q,hq,hd⟩:=hbad n hn h3
      have hh:=single_le_sum hnn hq
      rw [zFV1,if_pos hd,mul_one] at hh
      have hk:((univ.filter (fun j => (f n j).Prime)).card:ℝ)≤ k:=by
        exact_mod_cast (card_filter_le _ _).trans_eq (by simp)
      rw [mul_comm (u n^2)]
      exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul
        (mul_le_mul_of_nonneg_right hk hl.le) hh (sq_nonneg _) (by positivity))
    · have hlt:((univ.filter (fun j => (f n j).Prime)).card:ℝ)≤3:=by
        exact_mod_cast (lt_of_not_ge h3).le
      rw [mul_comm (u n^2)]
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlt hl.le) (sq_nonneg _))
        (mul_nonneg (by positivity) (sum_nonneg hnn))
  have hs:=sum_le_sum hpt
  rw [sum_add_distrib,← mul_sum,← mul_sum] at hs
  have hb:=hs.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity))
    (mul_le_mul_of_nonneg_left hp (by positivity)))
  nlinarith only [h2,hb,mul_le_mul_of_nonneg_right he (mul_pos hl ha).le,
    mul_pos hi (mul_pos hl ha)]
end MaynardH2
end
noncomputable section
namespace MaynardH2
open Filter Finset Real Function
open Finset renaming univ → univF,mem_Ioc → memIocF,mem_univ → mem_univF
open Real renaming log → lnR,log_pos → log_posR,log_pow → log_powR
open Nat (cast_nonneg cast_le floor_le)
open _root_.Nat renaming cast_pos → cast_posN
open _root_ renaming mul_le_mul_of_nonneg_left → mulL_le
open _root_ renaming mul_le_mul_of_nonneg_right → mulR_le
variable {ι:Type*} [Fintype ι] [DecidableEq ι] {W L ν k:ℕ}
lemma zRF2 (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a,L < ∑ i:Fin k,((a i).val+1) → c a=0)
   (hI:0 < ∑ a:Fin k → Fin L,(c a)^2)
   (hvar:128*((4:ℝ)+1)*(∑ a:Fin k → Fin L,(c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a∈(univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL⟩),
         (∑ j:Fin L,c (update a m j))^2)
   (hbv:zHB3):∃ D:ℕ,0 < D ∧ ∀ {W ν:ℕ} (g h:Fin k → ℕ) (b:Fin k),0<W → (∀ p≤ D,p.Prime → p∣ W) →
     (∀ i,Precise (g i) (ν+h i) W) →
     (∀ p,p.Prime → ¬p∣ W → Injective (fun i => h i % p)) →
     ∀ N:ℕ,∃ n,N<n∧n ≡ ν [MOD W] ∧ 3≤((univF:Finset (Fin k)).filter
       (fun i => ((n+h i)/g i).Prime)).card ∧ ∃ X:ℝ,2≤ X∧(n:ℝ)≤ X ∧
       ∀ q∈ tiny W D (sieveRadius X),¬ (q:ℕ)∣ n+h b:=by
 classical
 letI:Nonempty (Fin k):= ⟨⟨0,hk⟩⟩
 let I:= ∑ a:Fin k → Fin L,(c a)^2
 let Jm:Fin k → ℝ:=fun m => ∑ a ∈
   (univF:Finset (Fin k → Fin L)).filter (fun a => a m=⟨0,hL⟩),
   (∑ j:Fin L,c (update a m j))^2
 let J:= ∑ m:Fin k,Jm m
 have hIJ:128*((4:ℝ)+1)*I < J/(L:ℝ):=by
   rwa [one_div_mul_eq_div] at hvar
 have hL':(0:ℝ) < L:=cast_posN.mpr hL
 have hI':0 < I:=hI
 have hr:(0:ℝ)≤4:=by norm_num
 have hI_J:I≤ J:=by
   have h₁:= (lt_div_iff₀ hL').mp hIJ
   have hL1:(1:ℝ)≤ L:=by exact_mod_cast hL
   have h₂:(1:ℝ)≤128*((4:ℝ)+1)*L:=by
     have h₃:=one_le_mul_of_one_le_of_one_le (show (1:ℝ)≤128*((4:ℝ)+1) by linarith) hL1
     exact h₃
   have hh:=mulR_le h₂ hI'.le
   nlinarith only [h₁,hh]
 obtain ⟨ε,hε,hεI,hεJ⟩:=zSE6 (k:=k) hI'
 obtain ⟨D₀,_,hmodel⟩:=zES8 hL c hε
 obtain ⟨d,hd⟩:=exists_nat_gt (price c / ε)
 let D:=D₀ + L + d
 have hD:0 < D:=by unfold D; omega
 have hpr:price c / D≤ε:=by
   rw [div_le_iff₀ (by exact_mod_cast hD),mul_comm]
   exact ((div_lt_iff₀ hε).mp hd).le.trans
     (mul_le_mul_of_nonneg_right (by exact_mod_cast (show d≤ D by unfold D; omega)) hε.le)
 refine ⟨D,hD,?_⟩
 intro W ν g h b hW hWD hcop hsep N
 have hpin:=totalPin hW hL g h hcop hsep c hc (show L≤ D by unfold D; omega) hWD b hε hpr
 have he:=zES10 hW hL hbv g h hcop hsep c hc hε (hmodel W hW (fun p hp => hWD p (by unfold D; omega)))
 let B:ℕ:=univF.sup h
 have hB:∀ i,h i≤ B:=fun i => Finset.le_sup (f:=h) (mem_univF i)
 have hall:∀ᶠ X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (zBM2 c m (fun _ => 1)-2*ε)*zSM11 W L X m
         ≤ zOM g W ν X c h m ∧
       zOM g W ν X c h m
         ≤ (zBM2 c m (fun _ => 1)+2*ε)*zSM11 W L X m) ∧
     2≤ sieveRadius X∧2≤ X∧(B:ℝ)≤ X∧2*((N:ℕ):ℝ)≤ X:=by
   filter_upwards [he,zES9,eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ),eventually_ge_atTop (2*((N:ℕ):ℝ))]
     with X hmom hR hX hBX hXN
   exact ⟨hmom,hR.1,hX,hBX,hXN⟩
 obtain ⟨X,hloss,hmom,hR,hX,hBX,hXN⟩:= (hpin.and hall).exists
 have hX₀:0 < X:=by linarith
 have hℓ:0 < lnR X:=log_posR (by linarith)
 let s:=zSM11 W L X (none:Option (Fin k))
 have hs:0 < s:=by
   unfold s zSM11
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos hX₀ (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (zBS hW hL (by linarith)) _)
 let v:=s*(lnR X/(8*(L:ℝ)))
 have hv:0≤ v:=mul_nonneg hs.le (div_nonneg hℓ.le (by positivity))
 have hs1:zOM g W ν X c h none≤2*I*s:=by
   have hh:= (hmom (none:Option (Fin k))).2
   rw [zBM4] at hh
   exact hh.trans (mulR_le (by linarith only [hεI]) hs.le)
 have hpoint (m:Fin k):(Jm m-2*ε)*v≤ zOM g W ν X c h (some m):=by
   have hh:= (hmom (some m)).1
   rw [zBM5 c m ⟨0,hL⟩,zSM12 hW hL hX₀] at hh
   exact hh
 have hs2:(J/2)*v≤∑ m:Fin k,zOM g W ν X c h (some m):=by
   have hh:=sum_le_sum (fun m (_:m∈(univF:Finset (Fin k))) => hpoint m)
   rw [← sum_mul,sum_sub_distrib,sum_const,
     card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
   exact (mulR_le
     (show J/2≤ J-(k:ℝ)*(2*ε) by linarith only [hI_J,hεJ]) hv).trans hh
 have hgap:=zMM hr hI' hL' hs hℓ hIJ le_rfl hs2
 let S:=zSI8 W ν X
 let u:=zSW3 W (sieveRadius X) c h
 have hnone:zOM g W ν X c h none=∑ n∈ S,u n^2:=by
   simp [zOM,zSO1,Option.elim_none,S,u]
 have hsome:(∑ m:Fin k,zOM g W ν X c h (some m)) =
     ∑ n∈ S,u n^2*∑ i:Fin k,primeLog ((n+h i)/g i):=by
   simp only [zOM,zSO1,Option.elim_some,S,u]
   rw [sum_comm]
   exact sum_congr rfl (fun n _ => (mul_sum ..).symm)
 rw [hsome] at hgap
 rw [hnone] at hs1
 have hlog:∀ n∈ S,∀ i,((n+h i)/g i).Prime → lnR (((n+h i)/g i:ℕ):ℝ)≤2*lnR X:=by
   intro n hn i hp
   have hnX:(n:ℝ)≤ X:= (cast_le.mpr (memIocF.mp (mem_filter.mp hn).1).2).trans
     (floor_le hX₀.le)
   have hiX:(h i:ℝ)≤ X:= (cast_le.mpr (hB i)).trans hBX
   have hsum:((n+h i:ℕ):ℝ)≤ X^(2:ℕ):=by
     rw [Nat.cast_add]
     nlinarith [mul_nonneg hX₀.le (sub_nonneg.mpr hX)]
   have hs':=le_trans (Nat.cast_le.mpr (Nat.div_le_self (n+h i) (g i))) hsum
   have hh:=log_le_log (cast_posN.mpr hp.pos) hs'
   rw [log_powR] at hh
   exact hh
 obtain ⟨n,hn,hrn,hrough⟩:=extractClean b h S (tiny W D (sieveRadius X)) u
   (fun n i => (n+h i)/g i) hI' hs (by positivity:0 < 2*lnR X) hεJ hloss hs1 hgap hlog
 refine ⟨n,?_,(mem_filter.mp hn).2,hrn,X,hX,?_,hrough⟩
 swap
 · exact (cast_le.mpr (memIocF.mp (mem_filter.mp hn).1).2).trans (floor_le hX₀.le)
 have hlt:= (Nat.floor_lt (show 0≤ X/2 by positivity)).mp
   (memIocF.mp (mem_filter.mp hn).1).1
 exact_mod_cast (show ((N:ℕ):ℝ) < n by linarith)
lemma rough_many:∃ k:ℕ,0<k ∧ ∃ D:ℕ,0 < D ∧ ∀ {W ν:ℕ} (g h:Fin k → ℕ) (b:Fin k),0<W → (∀ p≤ D,p.Prime → p∣ W) →
     (∀ i,Precise (g i) (ν+h i) W) →
     (∀ p,p.Prime → ¬p∣ W → Injective (fun i => h i % p)) →
     ∀ N:ℕ,∃ n,N<n∧n ≡ ν [MOD W] ∧ 3≤((univF:Finset (Fin k)).filter
       (fun i => ((n+h i)/g i).Prime)).card ∧ ∃ X:ℝ,2≤ X∧(n:ℝ)≤ X ∧
       ∀ q∈ tiny W D (sieveRadius X),¬ (q:ℕ)∣ n+h b:=by
 obtain ⟨k,L,hk,hL,c,_,hc,hI,hvar⟩:=
   zEM (128*((4:ℝ)+1))
 exact ⟨k,hk,zRF2 hk hL c hc hI hvar
   (PrimeCluster.zPB OAI.LargePrimeGaps.zBV2)⟩
end MaynardH2
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}

lemma multiplierBound {X : ℝ} (hD : 0 < D) (hx : 2 ≤ X) (ht : 0 < t) (htx : (t:ℝ) ≤ X)
    (hp : ∀ p ∈ t.primeFactors, (sieveRadius X)^(1/(D:ℝ)) ≤ (p:ℝ)) :
    (t^2).divisors.card ≤ 3^(8*D) := by
  let Z := (sieveRadius X)^(1/(D:ℝ))
  have hz : 1 < Z := Real.one_lt_rpow (Real.one_lt_rpow (by linarith : 1 < X)
    (by norm_num : (0:ℝ) < 1/8)) (by positivity)
  have he : Z^(8*D) = X := by
    unfold Z sieveRadius
    rw [← Real.rpow_mul_natCast (by positivity),← Real.rpow_mul (by linarith)]
    rw [show (1/8:ℝ)*(1/D*((8*D:ℕ):ℝ))=1 by push_cast; field_simp, Real.rpow_one]
  have hsum : (∑ p ∈ t.primeFactors, t.factorization p) ≤ 8*D := by
    apply (pow_le_pow_iff_right₀ hz).mp
    rw [he,← prod_pow_eq_pow_sum]
    refine le_trans (b := ∏ p ∈ t.primeFactors, (p:ℝ)^(t.factorization p))
      (prod_le_prod (fun p _ => pow_nonneg (by linarith : 0 ≤ Z) _)
        (fun p h => pow_le_pow_left₀ (by linarith) (hp p h) _)) ?_
    have ht' := congrArg (Nat.cast : ℕ → ℝ) (Nat.prod_primeFactors_pow_factorization ht.ne')
    push_cast at ht'
    exact ht'.symm.trans_le htx
  have h3 (n : ℕ) : 2*n+1 ≤ 3^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ]; omega
  rw [Nat.card_divisors (pow_ne_zero _ ht.ne'),Nat.primeFactors_pow t (by decide : 2 ≠ 0)]
  refine le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 3) hsum)
  rw [← prod_pow_eq_pow_sum]
  exact prod_le_prod' fun p _ => by simpa [Nat.factorization_pow] using h3 (t.factorization p)

lemma largeParam (hD : 0 < D) (B : ℕ) : ∃ N : ℕ, ∀ X : ℝ, (N:ℝ) ≤ X →
    (B:ℝ) < sieveRadius X ^ (1/(D:ℝ)) := by
  obtain ⟨N,h⟩ := Filter.eventually_atTop.1
    (((tendsto_rpow_atTop (by positivity : 0 < 1/(D:ℝ))).comp tendsto_sieveRadius).eventually
      (Filter.eventually_gt_atTop (B:ℝ)))
  exact ⟨⌈N⌉₊,fun X hx => h X ((Nat.le_ceil N).trans hx)⟩
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}

def base (Y A : ℕ) := Y.factorial*(Y.factorial*A)
def coeff (Y A j : ℕ) := Y.factorial/j*(Y.factorial*A)
def modDiv (F j : ℕ) := if j = 0 then F else j

lemma coeffEq {A j : ℕ} (hj : 0 < j) (hy : j ≤ Y) :
    j * coeff Y A j = base Y A := by
  rw [coeff,← mul_assoc,Nat.mul_div_cancel' (Nat.dvd_factorial hj hy)]
  rfl

lemma exactForms {A : ℕ} (ha : 0 < A) {j : ℕ} (hy : j ≤ Y) :
    let F := base Y A
    Precise (modDiv F j) (F+j) (F*F) := by
  intro F
  have hf : 0 < F := by unfold F base; positivity
  by_cases hj : j = 0
  · rw [hj,modDiv,if_pos rfl,add_zero]
    exact ⟨hf,dvd_refl _,dvd_refl _,by rw [Nat.div_self hf]; simp⟩
  rw [modDiv,if_neg hj]
  have h := coeffEq (A:=A) (Nat.pos_of_ne_zero hj) hy
  have hd : j ∣ F := ⟨_,h.symm⟩
  refine ⟨Nat.pos_of_ne_zero hj,mul_dvd_mul hd hd,dvd_add hd (dvd_refl _),?_⟩
  rw [show (F+j)/j = coeff Y A j+1 by
    conv_lhs => rw [show F = j*coeff Y A j from h.symm,← mul_add_one, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hj)]]
  suffices hh : (coeff Y A j+1).Coprime F from hh.mul_right hh
  apply Nat.coprime_of_dvd
  intro p hp h1 h2
  have hc : p ∣ Y.factorial*A := by
    rcases hp.dvd_mul.mp (show p ∣ Y.factorial*(Y.factorial*A) from h2) with e|e
    · exact dvd_mul_of_dvd_left e _
    · exact e
  have hx : p ∣ coeff Y A j := dvd_mul_of_dvd_right hc _
  exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right hx).mpr h1))

lemma roughParam {X : ℝ} (hD : 0 < D) (hX : 2 ≤ X) (hF : 0 < F)
    (ht : 0 < t) (hx : ((F*t:ℕ):ℝ) ≤ X)
    (hc : F*t ≡ F [MOD F*F])
    (hr : ∀ q ∈ tiny (F*F) D (sieveRadius X), ¬ (q:ℕ) ∣ F*t+0)
    (hb : (B:ℝ) < sieveRadius X ^ (1/(D:ℝ))) :
    (t^2).divisors.card ≤ 3^(8*D) ∧ ∀ p ∈ t.primeFactors, B < p := by
  have hmod : t ≡ 1 [MOD F] := Nat.ModEq.mul_left_cancel' hF.ne' (by rwa [mul_one])
  have hg (p : ℕ) (hp : p ∈ t.primeFactors) :
      sieveRadius X ^ (1/(D:ℝ)) ≤ p := by
    have pr := Nat.prime_of_mem_primeFactors hp
    have hd := (Nat.mem_primeFactors.mp hp).2.1
    have hne : ¬ p ∣ F*F := by
      intro h
      have hh := (pr.dvd_mul.mp h).elim id id
      exact pr.ne_one (Nat.dvd_one.mp ((hmod.dvd_iff hh).mp hd))
    by_contra! h
    have hle : sieveRadius X ^ (1/(D:ℝ)) ≤ sieveRadius X := by
      have hR : 1 ≤ sieveRadius X := Real.one_le_rpow (by linarith : 1 ≤ X) (by norm_num)
      exact (Real.rpow_le_rpow_of_exponent_le hR (one_div_le_one_div_of_le
        (by norm_num : (0:ℝ) < 1) (by exact_mod_cast hD))).trans_eq (by simp)
    have hmem : p ∈ sifted (F*F) (sieveRadius X) :=
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨pr.pos,Nat.le_floor (h.le.trans hle)⟩,pr,hne⟩
    exact hr ⟨p,hmem⟩ (mem_filter.mpr ⟨mem_univ _,h.le⟩) (by simpa using dvd_mul_of_dvd_right hd F)
  exact ⟨multiplierBound hD hX ht ((Nat.cast_le.mpr (Nat.le_mul_of_pos_left t hF)).trans hx) hg,
    fun p hp => Nat.cast_lt.mp (hb.trans_le (hg p hp))⟩
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}

def Good (Y A t p : ℕ) :=
  p.Prime ∧ t < p ∧ ∃ a : ℕ, a ∣ Y.factorial ∧ p-1 = a*(Y.factorial*A)*t

lemma pairSupply :
    ∃ B M : ℕ, ∀ Y ≥ B, ∀ A : ℕ, 0 < A → ∀ N : ℕ, ∃ t : ℕ,
      N < t ∧ (t^2).divisors.card ≤ M ∧ (∀ p ∈ t.primeFactors, 2*Y < p) ∧
      ∃ p q, Good Y A t p ∧ Good Y A t q ∧ p ≠ q := by
  obtain ⟨k,hk,D,hD,hm⟩ := rough_many
  refine ⟨k+D,3^(8*D),?_⟩
  intro Y hy A ha N
  let F := base Y A
  have hf : 0 < F := by unfold F base; positivity
  let b : Fin k := ⟨0,hk⟩
  let g (i : Fin k) := modDiv F i
  let h (i : Fin k) := i.val
  have hw (p : ℕ) (hp : p ≤ Y) (hp' : p.Prime) : p ∣ F*F :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_factorial hp'.pos hp) _) _
  have hs (p : ℕ) (hp : p.Prime) (hn : ¬ p ∣ F*F) : Injective (fun i => h i % p) := by
    have hu : Y < p := lt_of_not_ge fun h => hn (hw p h hp)
    intro i j hh
    exact Fin.ext ((show i.val ≡ j.val [MOD p] from hh).eq_of_lt_of_lt (by omega) (by omega))
  obtain ⟨n₀,h₀⟩ := largeParam hD (2*Y)
  obtain ⟨n,hn,hc,hpr,X,hx,hnx,hr⟩ := hm (W:=F*F) (ν:=F) g h b (by positivity)
    (fun p hp => hw p (by omega)) (fun i => exactForms ha (by omega)) hs (n₀+F*N)
  have hd : F ∣ n := (hc.dvd_iff (dvd_mul_right _ _)).mpr (dvd_refl _)
  obtain ⟨t,rfl⟩ := hd
  have ht : N < t := lt_of_not_ge fun he => (Nat.mul_le_mul_left F he).not_gt (by omega)
  obtain ⟨ht1,ht2⟩ := roughParam hD hx hf (by omega : 0 < t) hnx hc hr
    (h₀ X ((Nat.cast_le.mpr (by omega : n₀ ≤ F*t)).trans hnx))
  refine ⟨t,ht,ht1,ht2,?_⟩
  let P (i : Fin k) := (F*t+h i)/g i
  let S := univ.filter (fun i => (P i).Prime)
  have hcnt : 3 ≤ S.card := hpr
  have hcnt' : 1 < (S.erase b).card := by
    by_cases h : b ∈ S
    · rw [card_erase_of_mem h]; omega
    · rw [erase_eq_of_notMem h]; omega
  obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp hcnt'
  have H (l : Fin k) (hl : l ∈ S.erase b) : Good Y A t (P l) ∧ l.val*(P l-1)=F*t := by
    have hl0 : l.val ≠ 0 := fun h => (mem_erase.mp hl).1 (Fin.ext h)
    have hlY : l.val ≤ Y := by omega
    have he : l.val*coeff Y A l = F := coeffEq (Nat.pos_of_ne_zero hl0) hlY
    have hpos : 0 < coeff Y A l := Nat.pos_of_ne_zero fun h => by rw [h,mul_zero] at he; omega
    have e : P l = coeff Y A l*t+1 := by
      change (F*t+l.val)/modDiv F l.val = _
      rw [modDiv,if_neg hl0,← he,mul_assoc,← mul_add_one,Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hl0)]
    refine ⟨⟨(mem_filter.mp (mem_erase.mp hl).2).2,?_,Y.factorial/l.val,
      Nat.div_dvd_of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero hl0) hlY),?_⟩,?_⟩
    · rw [e]; exact Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hpos)
    · rw [e,Nat.add_sub_cancel]; rfl
    · rw [e,Nat.add_sub_cancel,← mul_assoc,he]
  refine ⟨P i,P j,(H i hi).1,(H j hj).1,fun e => hij (Fin.ext ?_)⟩
  have hei := (H i hi).2
  rw [e] at hei
  exact Nat.eq_of_mul_eq_mul_right (by have := (H j hj).1.1.two_le; omega) (hei.trans (H j hj).2.symm)
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}

lemma room (B m : ℕ) (hb : 0 < B) :
    ∃ Y ≥ B, m ≤ ((2*Y).primesLE \ Y.primesLE).card := by
  classical
  by_contra! h
  let f (p : ℕ) : ℝ := 1/p
  let A := (∑ p ∈ B.primesLE, f p) + 2*m
  have hh (n : ℕ) :
      let Y := B*2^n
      (∑ p ∈ Y.primesLE, f p) + 2*m/Y ≤ A := by
    induction n with
    | zero =>
      simp only [pow_zero,mul_one]
      exact add_le_add le_rfl (div_le_self (by positivity) (by exact_mod_cast hb))
    | succ n ih =>
      let y := B*2^n
      have hy : 0 < y := by unfold y; positivity
      have hy' : B ≤ y := Nat.le_mul_of_pos_right _ (by positivity)
      let S := (2*y).primesLE \ y.primesLE
      have hs : ∑ p ∈ S, f p ≤ m*(1/(y:ℝ)) := by
        calc
          _ ≤ ∑ _p ∈ S, (1/(y:ℝ)) := by
            refine sum_le_sum fun p hp => ?_
            obtain ⟨hl,hu⟩ := mem_sdiff.mp hp
            have he : y ≤ p := le_of_not_gt fun hh =>
              hu (Nat.mem_primesLE.mpr ⟨hh.le,(Nat.mem_primesLE.mp hl).2⟩)
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast he)
          _ ≤ _ := by
            rw [sum_const,nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast (h y hy').le) (by positivity)
      have hs' : y.primesLE ⊆ (2*y).primesLE := fun p hp =>
        Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hp).1.trans (by omega),(Nat.mem_primesLE.mp hp).2⟩
      change (∑ p ∈ (B*2^(n+1)).primesLE, f p) + 2*m/((B*2^(n+1):ℕ):ℝ) ≤ A
      rw [show B*2^(n+1) = 2*y by unfold y; ring, Nat.cast_mul,Nat.cast_ofNat]
      unfold S at hs
      rw [sum_sdiff_eq_sub hs'] at hs
      change (∑ p ∈ y.primesLE, f p) + 2*m/y ≤ A at ih
      rw [show 2*(m:ℝ)/(2*y) = m*(1/(y:ℝ)) by ring]
      linarith only [hs,ih,show 2*(m:ℝ)/y = 2*(m*(1/(y:ℝ))) by ring]
  apply not_summable_one_div_on_primes
  refine summable_of_sum_le (c:=A) (fun p => by simp [Set.indicator]; split <;> positivity) fun u => ?_
  let n := u.sup id
  have hn : n ≤ B*2^n := (Nat.lt_two_pow_self (n:=n)).le.trans (Nat.le_mul_of_pos_left _ hb)
  rw [sum_indicator_eq_sum_filter]
  refine le_trans (b := ∑ p ∈ (B*2^n).primesLE, f p) ?_ ((le_add_of_nonneg_right
    (by positivity)).trans (hh n))
  exact sum_le_sum_of_subset_of_nonneg (fun p hp => Nat.mem_primesLE.mpr
    ⟨(le_sup (f:=id) (mem_filter.mp hp).1).trans hn,(mem_filter.mp hp).2⟩)
    (fun p _ _ => by positivity)
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}
variable {S H Z J : Finset ℕ} {m z e A : ℕ}

def value (S : Finset ℕ) (f : ℕ → ℕ) := ∏ p ∈ S, p ^ f p

lemma posVal (hs : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ) : 0 < value S f :=
  prod_pos fun p hp => pow_pos (hs p hp).pos _

lemma valExp (hs : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ) (p : ℕ) :
    (value S f).factorization p = if p ∈ S then f p else 0 := by
  rw [value, Nat.factorization_prod_apply (fun q hq => pow_ne_zero _ (hs q hq).ne_zero)]
  refine Eq.trans (sum_congr rfl fun q hq => ?_) (sum_ite_eq S p f)
  rw [(hs q hq).factorization_pow,Finsupp.single_apply]
  by_cases h : q = p <;> simp [h, Ne.symm]

lemma supported {n : ℕ} : n.primeFactors ⊆ S ↔ ∀ p, p ∉ S → n.factorization p = 0 := by
  simp only [← Nat.support_factorization, Finset.subset_iff, Finsupp.mem_support_iff]
  exact ⟨fun h p hp => Classical.byContradiction fun he => hp (h he),fun h p hp => Classical.byContradiction fun he => hp (h p he)⟩

lemma countOn {n : ℕ} (hn : 0 < n) (h : n.primeFactors ⊆ S) :
    n.divisors.card = ∏ p ∈ S, (n.factorization p+1) := by
  rw [Nat.card_divisors hn.ne']
  exact prod_subset h fun p _ hp => by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff,not_not] at hp
    rw [hp,zero_add]

lemma countTot (hs : ∀ p ∈ S, Nat.Prime p) (f : ℕ → ℕ) (hf : ∀ p ∈ S, 0 < f p)
    (ht : 0 < t) (hm : 0 < m) (hm' : m.primeFactors ⊆ S) (ht' : Disjoint S t.primeFactors)
    (hc : ∏ p ∈ S, (p-1) = m*t^2) :
    let n := value S f
    (n^2).divisors.card = (∏ p ∈ S, (2*f p+1)) ∧
    n.totient.divisors.card = (∏ p ∈ S, (f p + m.factorization p)) * (t^2).divisors.card := by
  intro n
  have hn : 0 < n := posVal hs f
  have he : n.primeFactors = S := by
    ext p
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]
    unfold n
    rw [valExp hs]
    by_cases h : p ∈ S <;> simp [h]
    exact (hf p h).ne'
  constructor
  · rw [Nat.card_divisors (pow_ne_zero _ hn.ne'),Nat.primeFactors_pow n (by decide : 2 ≠ 0),he]
    exact prod_congr rfl fun p hp => by
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,n,valExp hs,if_pos hp]
  let g := fun p => f p-1
  let a := value S g*m
  have ha := Nat.mul_pos (posVal hs g) hm
  have hA (p : ℕ) : a.factorization p = (if p ∈ S then g p else 0) + m.factorization p := by
    rw [show a=value S g*m from rfl, Nat.factorization_mul (posVal hs g).ne' hm.ne',Finsupp.add_apply,valExp hs]
  have hsub : a.primeFactors ⊆ S := supported.mpr fun p hp => by
    rw [hA,if_neg hp,(supported.mp hm') p hp,add_zero]
  have hphi : n.totient = a*t^2 := by
    rw [Nat.totient_eq_prod_factorization hn.ne',Finsupp.prod,Nat.support_factorization,he,
      prod_mul_distrib,hc,← mul_assoc]
    exact congrArg (fun u => u*m*t^2) (prod_congr rfl fun p hp => by
      simp only [n,valExp hs,if_pos hp,g])
  have hac : a.Coprime (t^2) := by
    apply Nat.coprime_of_dvd
    intro p hp hpa hpt
    exact disjoint_left.mp ht' (hsub (Nat.mem_primeFactors.mpr ⟨hp,hpa,ha.ne'⟩))
      (Nat.mem_primeFactors.mpr ⟨hp,hp.dvd_of_dvd_pow hpt,ht.ne'⟩)
  rw [hphi,hac.card_divisors_mul,countOn ha hsub]
  refine congrArg (· * (t^2).divisors.card) (prod_congr rfl fun p hp => ?_)
  rw [hA,if_pos hp]
  unfold g
  have := hf p hp
  omega

end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}
variable {S H Z J : Finset ℕ} {m z e A : ℕ}

lemma balance (hs : ∀ p ∈ H ∪ J, Nat.Prime p) (hd : Disjoint H J)
    (ht : 0 < t) (hm : 0 < m) (hm' : m.primeFactors ⊆ H)
    (ht' : Disjoint (H ∪ J) t.primeFactors)
    (hc : ∏ p ∈ H ∪ J, (p-1) = m*t^2)
    (hz : z ∈ H) (he : 0 < e) (hcost : ∀ p ∈ H, 2 ≤ m.factorization p)
    (hmatch : (2*e+1) * 3^J.card = (e+m.factorization z)*(t^2).divisors.card)
    (hq : q ∈ J) :
    ∃ n : ℕ, q ≤ n ∧ 0 < n ∧ (n^2).divisors.card = n.totient.divisors.card := by
  let f (p : ℕ) := if p = z then e else if p ∈ H then m.factorization p - 1 else 1
  have hf (p : ℕ) (hp : p ∈ H ∪ J) : 0 < f p := by
    unfold f
    split
    · exact he
    split
    · rename_i h; have := hcost p h; omega
    · exact one_pos
  obtain ⟨hl,hr⟩ := countTot hs f hf ht hm (hm'.trans subset_union_left) ht' hc
  have hq' := mem_union_right H hq
  have hfj (p : ℕ) (hp : p ∈ J) : f p = 1 := by
    have h : p ∉ H := disjoint_right.mp hd hp
    have ne : p ≠ z := fun e => h (e.symm ▸ hz)
    simp [f,h,ne]
  refine ⟨value (H ∪ J) f,Nat.le_of_dvd (posVal hs f) ?_,posVal hs f,?_⟩
  · have hh := dvd_prod_of_mem (fun p => p^f p) hq'
    rw [hfj q hq,pow_one] at hh
    exact hh
  have hj1 : (∏ p ∈ J, (2*f p+1)) = 3^J.card := by
    rw [← prod_const]
    exact prod_congr rfl fun p hp => by rw [hfj p hp]
  have hj2 : (∏ p ∈ J, (f p+m.factorization p)) = 1 := by
    exact prod_eq_one fun p hp => by rw [hfj p hp,(supported.mp hm') _ (disjoint_right.mp hd hp),add_zero]
  have hh : (∏ p ∈ H.erase z, (2*f p+1)) = ∏ p ∈ H.erase z, (f p+m.factorization p) := by
    refine prod_congr rfl fun p hp => ?_
    obtain ⟨hne,hp⟩ := mem_erase.mp hp
    simp only [f,if_neg hne,if_pos hp]
    have := hcost p hp
    omega
  rw [hl,hr,prod_union hd,prod_union hd,hj1,hj2,mul_one,← mul_prod_erase _ _ hz,
    ← mul_prod_erase _ (fun p => f p + m.factorization p) hz,hh,show f z=e by simp [f]]
  rw [mul_right_comm _ _ (3^J.card),hmatch,mul_right_comm]

lemma oddCount (ht : 0 < t) : Odd (t^2).divisors.card := by
  rw [Nat.card_divisors (pow_ne_zero _ ht.ne')]
  generalize (t^2).primeFactors = S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp]
    exact Odd.mul (by simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
                      exact ⟨_,rfl⟩) ih
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}
variable {S H Z J : Finset ℕ} {m z e A : ℕ}

lemma tune {b M : ℕ} (hb : b = 3*M+4) (hm : m ≤ M) (ho : Odd m) :
    ∃ a e l : ℕ, 0 < a ∧ a ≤ 3^b ∧ 0 < e ∧ 2 ≤ l ∧ l ≤ b ∧
      (2*e+1)*3^l = (e+2*a)*m := by
  obtain ⟨r,hr⟩ := ho
  have hp := Nat.lt_pow_self (n:=b) (by decide : 1 < 3)
  have he : ∃ e l : ℕ, Odd e ∧ e < 3^b ∧ 2 ≤ l ∧ l ≤ b ∧ (2*e+1)*3^l = 3^b*m := by
    by_cases h : r%2 = 1
    · exact ⟨r,b,⟨r/2, by omega⟩,by omega,by omega,le_rfl,by rw [← hr,mul_comm]⟩
    · refine ⟨3*r+1,b-1,⟨3*(r/2),by omega⟩,by omega,by omega,by omega,?_⟩
      conv_rhs => rw [show b=b-1+1 by omega, pow_succ,hr]
      ring
  obtain ⟨e,l,⟨x,hx⟩,hle,hl,hl',he⟩ := he
  obtain ⟨w,hw⟩ : Odd (3^b : ℕ) := (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  exact ⟨w-x,e,l,by omega,by omega,by omega,hl,hl',by rw [show e+2*(w-x)=3^b by omega, he]⟩

lemma reserve (B b : ℕ) : ∃ (Y : ℕ) (Z R : Finset ℕ) (A : ℕ),
    B ≤ Y ∧ 2 ≤ Y ∧ 0 < A ∧
    (∀ p ∈ Z ∪ R, Nat.Prime p ∧ Y < p ∧ p ≤ 2*Y) ∧ Disjoint Z R ∧ b ≤ R.card ∧
    A.primeFactors ⊆ Z ∧ (∀ p ∈ Z, 0 < A.factorization p) ∧
    ∀ a : ℕ, 0 < a → a ≤ 3^b → ∃ z ∈ Z, A.factorization z = a := by
  obtain ⟨Y,hy,hc⟩ := room (B+2) (3^b+b) (by omega)
  let T := (2*Y).primesLE \ Y.primesLE
  obtain ⟨Z,hz,he⟩ := exists_subset_card_eq (show 3^b ≤ T.card by unfold T; omega)
  let R := T \ Z
  let f (p : ℕ) := if hp : p ∈ Z then (Z.equivFin ⟨p,hp⟩).val+1 else 0
  have hu : ∀ p ∈ Z ∪ R, Nat.Prime p ∧ Y < p ∧ p ≤ 2*Y := by
    intro p hp
    have hh : p ∈ T := (mem_union.mp hp).elim (fun h => hz h) fun h => (mem_sdiff.mp h).1
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hh
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    exact ⟨h4,lt_of_not_ge fun h => h2 (Nat.mem_primesLE.mpr ⟨h,h4⟩),h3⟩
  have hzp (p : ℕ) (hp : p ∈ Z) : Nat.Prime p := (hu p (mem_union_left R hp)).1
  refine ⟨Y,Z,R,value Z f,by omega,by omega,posVal hzp f,hu,disjoint_left.mpr
    (fun p hp h => (mem_sdiff.mp h).2 hp),?_,?_,?_,?_⟩
  · rw [show R=T \ Z from rfl,card_sdiff_of_subset hz,he]
    change 3^b+b ≤ T.card at hc
    omega
  · exact supported.mpr fun p hp => by rw [valExp hzp,if_neg hp]
  · intro p hp
    simp [valExp hzp,f,hp]
  · intro a ha ha'
    let j : Fin Z.card := ⟨a-1,by omega⟩
    let x := Z.equivFin.symm j
    refine ⟨x,x.property,?_⟩
    rw [valExp hzp,if_pos x.property]
    unfold f
    rw [dif_pos x.property]
    change (Z.equivFin (Z.equivFin.symm j)).val+1 = a
    rw [Equiv.apply_symm_apply]
    exact Nat.sub_add_cancel ha
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}
variable {S H Z J : Finset ℕ} {m z e A : ℕ}

lemma below {u r : ℕ} (hu : Nat.Prime u) (hs : u ≤ 2*Y)
    (hr : Nat.Prime r) (hy : Y < r) : ¬ r ∣ u-1 := by
  intro hd
  rcases hu.eq_two_or_odd with h|h
  · rw [h] at hd
    exact hr.ne_one (Nat.dvd_one.mp hd)
  have he : u-1 = r := by
    obtain ⟨j,hj⟩ := hd
    have := hu.two_le
    have h1 : j ≤ 1 := by
      by_contra! h2
      have := Nat.mul_le_mul_left r (show 2 ≤ j by omega)
      omega
    interval_cases j <;> simp_all <;> omega
  have := hr.eq_two_or_odd
  omega

lemma supplyCost {a b : ℕ}
    (hs : ∀ u ∈ S, Nat.Prime u ∧ u ≤ 2*Y)
    (ha : a ∣ Y.factorial) (hb : b ∣ Y.factorial) (hA : 0 < A)
    (hz : ∀ p ∈ Z, Y < p ∧ 0 < A.factorization p) (hz' : A.primeFactors ⊆ Z) :
    let m := (∏ u ∈ S, (u-1))*a*b*(Y.factorial*A)^2
    0 < m ∧ m.primeFactors ⊆ Y.primesLE ∪ Z ∧
    (∀ p ∈ Y.primesLE ∪ Z, 2 ≤ m.factorization p) ∧
    ∀ z ∈ Z, m.factorization z = 2*A.factorization z := by
  intro m
  let v := ∏ u ∈ S, (u-1)
  have hu (u : ℕ) (h : u ∈ S) : u-1 ≠ 0 := by have := (hs u h).1.two_le; omega
  have hv : 0 < v := prod_pos fun u h => Nat.pos_of_ne_zero (hu u h)
  have h1 := Nat.pos_of_dvd_of_pos ha (Nat.factorial_pos Y)
  have h2 := Nat.pos_of_dvd_of_pos hb (Nat.factorial_pos Y)
  have he (p : ℕ) : m.factorization p = (v*a*b).factorization p +
      2*(Y.factorial.factorization p + A.factorization p) := by
    change (v*a*b*(Y.factorial*A)^2).factorization p = _
    rw [Nat.factorization_mul (by positivity) (by positivity),Finsupp.add_apply,Nat.factorization_pow,
      Finsupp.smul_apply,smul_eq_mul,Nat.factorization_mul (by positivity) hA.ne',Finsupp.add_apply]
  have hi (p : ℕ) (hp : Y < p) : m.factorization p = 2*A.factorization p := by
    by_cases h : Nat.Prime p
    · have hnot : ¬ p ∣ Y.factorial := fun h' => hp.not_ge (h.dvd_factorial.mp h')
      have hno : ¬ p ∣ v := by
        have hcp : p.Coprime v := Nat.coprime_prod_right_iff.mpr fun u h' =>
          h.coprime_iff_not_dvd.mpr (below (hs u h').1 (hs u h').2 h hp)
        exact h.coprime_iff_not_dvd.mp hcp
      have hno' : ¬ p ∣ v*a*b := by
        simp only [h.dvd_mul,hno, false_or]
        exact fun e => hnot (e.elim (fun d => d.trans ha) (fun d => d.trans hb))
      rw [he,Nat.factorization_eq_zero_of_not_dvd hno',Nat.factorization_eq_zero_of_not_dvd hnot,
        zero_add,zero_add]
    · simp [Nat.factorization_eq_zero_of_not_prime _ h]
  refine ⟨show 0 < v*a*b*(Y.factorial*A)^2 by positivity,?_,?_,fun p hp => hi p (hz p hp).1⟩
  · intro p hp
    have h := Nat.prime_of_mem_primeFactors hp
    by_cases hy : p ≤ Y
    · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨hy,h⟩)
    · apply mem_union_right
      by_contra hh
      rw [← Nat.support_factorization,Finsupp.mem_support_iff,hi p (lt_of_not_ge hy),
        supported.mp hz' p hh,mul_zero] at hp
      exact hp rfl
  · intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp h
      have hn : Y.factorial.factorization p ≠ 0 := by
        simp [Nat.factorization_eq_zero_iff,pr,pr.dvd_factorial,hl,Nat.factorial_ne_zero]
      rw [he]
      omega
    · rw [hi p (hz p h).1]
      have := (hz p h).2
      omega
end TotMatch
end

noncomputable section
namespace TotMatch
open Finset Function MaynardH2
variable {Y D k F B t p q : ℕ}
variable {S H Z J : Finset ℕ} {m z e A : ℕ}

theorem solve : {n : ℕ | 0 < n ∧ (n^2).divisors.card = n.totient.divisors.card}.Infinite := by
  obtain ⟨B,M,hm⟩ := pairSupply
  let b := 3*M+4
  obtain ⟨Y,Z,R,A,hy,hy',ha,hu,hd,hcard,hz,hz',hfind⟩ := reserve B b
  let H := Y.primesLE ∪ Z
  have hh (p : ℕ) (hp : p ∈ H ∪ R) : Nat.Prime p ∧ p ≤ 2*Y := by
    rw [show H = Y.primesLE ∪ Z from rfl,union_assoc] at hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨hl,pr⟩ := Nat.mem_primesLE.mp h
      exact ⟨pr,by omega⟩
    · exact ⟨(hu _ h).1,(hu _ h).2.2⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨t,ht,htm,hlarge,p,q,⟨hp,hp',x,hx,hxp⟩,⟨hq,hq',y,hyr,hyq⟩,hne⟩ :=
    hm Y hy A ha (N+2*Y)
  have ht0 : 0 < t := by omega
  obtain ⟨a,e,l,ha0,hal,he,hl,hl',hbal⟩ := tune (b:=b) rfl htm (oddCount ht0)
  obtain ⟨z,hz0,hza⟩ := hfind a ha0 hal
  obtain ⟨L,hL,hLc⟩ := exists_subset_card_eq (show l-2 ≤ R.card by omega)
  let J := insert p (insert q L)
  have hL' (r : ℕ) (hr : r ∈ H ∪ L) : Nat.Prime r ∧ r ≤ 2*Y :=
    hh r ((union_subset_union_right hL) hr)
  have pn : p ∉ H ∪ L := fun h => by have := (hL' p h).2; omega
  have qn : q ∉ H ∪ L := fun h => by have := (hL' q h).2; omega
  have hd' : Disjoint H J := by
    apply disjoint_left.mpr
    intro r hr hr'
    rcases mem_insert.mp hr' with rfl|h
    · exact pn (mem_union_left _ hr)
    rcases mem_insert.mp h with rfl|h
    · exact qn (mem_union_left _ hr)
    rcases mem_union.mp hr with hr|hr
    · have h1 := (Nat.mem_primesLE.mp hr).1
      have h2 := (hu _ (mem_union_right Z (hL h))).2.1
      omega
    · exact disjoint_left.mp hd hr (hL h)
  have hJ : J.card = l := by
    have h1 : p ∉ L := fun h => pn (mem_union_right _ h)
    have h2 : q ∉ L := fun h => qn (mem_union_right _ h)
    unfold J
    rw [card_insert_of_notMem (by simp [hne,h1]),card_insert_of_notMem h2,hLc]
    omega
  have heq : H ∪ J = insert p (insert q (H ∪ L)) := by ext; simp [J]
  have hs : ∀ r ∈ H ∪ J, Nat.Prime r := by
    rw [heq]
    intro r hr
    rcases mem_insert.mp hr with rfl|h
    · exact hp
    rcases mem_insert.mp h with rfl|h
    · exact hq
    exact (hL' r h).1
  have hdis : Disjoint (H ∪ J) t.primeFactors := by
    rw [heq]
    refine disjoint_left.mpr fun r hr hr' => ?_
    have h1 := Nat.le_of_dvd ht0 (Nat.mem_primeFactors.mp hr').2.1
    have h2 := hlarge r hr'
    rcases mem_insert.mp hr with rfl|h
    · omega
    rcases mem_insert.mp h with rfl|h
    · omega
    have := (hL' r h).2
    omega
  let m := (∏ u ∈ H ∪ L, (u-1))*x*y*(Y.factorial*A)^2
  obtain ⟨hm0,hm',hcost,hfixed⟩ := supplyCost hL' hx hyr ha
    (fun p h => ⟨(hu p (mem_union_left R h)).2.1,hz' p h⟩) hz
  have hc : ∏ r ∈ H ∪ J, (r-1) = m*t^2 := by
    rw [heq,prod_insert (by simp [hne,pn]),prod_insert qn,hxp,hyq]
    unfold m
    ring
  have hmatch : (2*e+1)*3^J.card = (e+m.factorization z)*(t^2).divisors.card := by
    rw [hJ,show m.factorization z = 2*a by rw [← hza]; exact hfixed z hz0]
    exact hbal
  obtain ⟨n,hn,hn0,heq'⟩ := balance hs hd' ht0 hm0 hm' hdis hc
    (mem_union_right _ hz0) he hcost hmatch (show p ∈ J from mem_insert_self _ _)
  exact ⟨n,⟨hn0,heq'⟩,by omega⟩
end TotMatch
end

theorem OMA.solution : type_of% @OMA.S_oeis_a363059.main := by
  exact TotMatch.solve
