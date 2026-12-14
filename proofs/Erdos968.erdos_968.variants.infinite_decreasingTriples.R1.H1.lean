import OMAReductions.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1
import Mathlib

/-! The Bombieri–Vinogradov analysis uses the merged proof of
Erdos5.erdos_5.variants.hildebrand_maier.R2.H1, adapted there from
OpenAI's OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
under Apache 2.0. The discrete sieve is from the merged proof of
Erdos6.erdos_6.variants.decreasing.R1.H2 by mucoucah. The bounded-range estimate is
from the merged reduction Erdos427.erdos_427.variants.shiu.R2.H1.R1.
The bounded-interval and zero-density lemmas are adapted from the merged
Erdos968.erdos_968.variants.infinite_decreasingTriples.R2 and its step H2.
The submitted file shortens the local declaration names and removes the H2-sector
lemmas that are unreachable from OMA.solution. -/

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



namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def divMult (k n:ℕ):ℕ:= (arithZeta^k) n
lemma Xd4 (k n:ℕ) :
   divMult (k+1) n = ∑ d ∈ n.divisors, divMult k d:= by
 simp only [divMult, pow_succ, ArithmeticFunction.mul_zeta_apply]
lemma Xd8 (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 have he_mem:∀ x ∈ s, e x ∈ t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq, hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0 < d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d ≤ q:= le_of_dvdN hq1 hdq
   have hdivpos:0 < q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0, hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos, (div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d = d':= congrArg Prod.fst he
   have heq:q/d = q'/d':= congrArg Prod.snd he
   have hdq:d ∣ q:= (mem_divisors.mp hd).1
   have hdq':d' ∣ q':= (mem_divisors.mp hd').1
   have hqq:q = q':= by rw [← div_mul_cancelN hdq, ← div_mul_cancelN hdq', heq, hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q:ℝ)) =
     ∑ x ∈ s, f (e x).1/(e x).1/(e x).2:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_congr rfl
   intro q hq
   rw [sum_div]
   apply sum_congr rfl
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   dsimp only [e]
   rw [div_div, ← cast_mul, Nat.mul_div_cancel' hdq]
 rw [hsum]
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _ ≤ ∑ x ∈ t, f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _ = _:= by
     simp only [t, Finset.sum_product, div_eq_mul_inv, sum_mul, mul_sum,
       harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     rw [sum_comm]
lemma Yu1 (k Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (divMult k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have hQ1:1 ≤ Q:= one_le_iff_ne_zeroN.mpr hQ
     simp [divMult, ArithmeticFunction.one_apply, ite_div, hQ1]
 | succ k ih =>
   have h:= Xd8 (fun n => (divMult k n:ℝ))
     (fun n => cast_nonneg _) Q
   simp only [Xd4, Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     exact sum_nonneg fun _ _ => inv_nonneg.mpr (cast_nonneg _))
def Xd5 (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n ∈ (IocF L U).filter (fun n => n % q = c), f n
def Zg3 (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 Xd5 f 0 Y q c
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def Zc1 (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c => if Nat.Coprime c q then
   NNReal.mk (|Zg3 mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma Yz5 (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:Nat.Coprime c q) :
   |Zg3 mangoldt X q c-(X:ℝ)/q.totient| ≤
     (Zc1 X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c => if Nat.Coprime c q then
   NNReal.mk (|Zg3 mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop, NNReal.coe_mk, floor_natCast, Zc1] using hr
def Zs5:Prop :=
 ∀ A:ℝ, 0 < A → ∃ b:ℝ, 0 < b ∧ ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x →
     (∑ q ∈ IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (Zc1 x q:ℝ)) ≤ M*x*(realLog x)^(-A)
lemma Yj5 {Q X:ℕ} (hQX:Q ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   (harmonic Q:ℝ) ≤ 2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):= by
   simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
def Zf5 (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, χ (n:ZMod q)*(mangoldt n:ℂ)
def Za3 (x:ℝ) {q:ℕ} (χ:DirChar q):ℂ :=
 Zf5 x χ-if χ=1 then (x:ℂ) else 0
lemma Yh9 (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*Zf5 x χ=
     (q.totient:ℂ)*(Zg3 mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold Zf5
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [Zg3,Xd5,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma Yj6 (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:DirChar q, χ (c:ZMod q)⁻¹*Za3 x χ=
     (q.totient:ℂ)*((Zg3 mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [Za3,mul_sub,sum_sub_distrib]
 rw [Yh9 x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp
lemma Yc8 (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zg3 mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:DirChar q, ‖Za3 x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= Yj6 x hq hc hcop
 calc
   _ = ‖(q.totient:ℂ)*((Zg3 mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:DirChar q, χ (c:ZMod q)⁻¹*Za3 x χ‖:= congrArg norm hh.symm
   _ ≤ ∑ χ:DirChar q, ‖χ (c:ZMod q)⁻¹*Za3 x χ‖:= norm_sum_le _ _
   _ ≤ _:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def Zo8 (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:DirChar q, ‖Za3 x χ‖)/(q.totient:ℝ)
lemma Yu2 (x:ℝ) (q:ℕ):0≤Zo8 x q:= by
 unfold Zo8
 positivity
lemma Yc9 (x:ℝ) {q:ℕ} (hq:0<q) :
   (Zc1 x q:ℝ)≤Zo8 x q:= by
 change (Zc1 x q:ℝ)≤(⟨Zo8 x q,Yu2 x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (Yc8 x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma Yf2 (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n => ¬Nat.Coprime n q ∧ mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n => ¬Nat.Coprime n q),
     mangoldt n)=∑ n∈S,mangoldt n:= by
   simp only [S,sum_filter]
   apply sum_congr rfl
   intro n _
   by_cases hcop:Nat.Coprime n q <;> by_cases hn:mangoldt n=0 <;> simp [hcop,hn]
 rw [he]
 have hsub:S⊆(q^(Nat.log 2 X)).divisors:= by
   intro n hn
   obtain ⟨hnI,hnq,hnv⟩:= mem_filter.mp hn
   obtain ⟨p,k,hp,_hk,hpkn⟩:= ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnv
   have hp':p.Prime:= Nat.prime_iff.mpr hp
   have hdp:p∣q:= by
     by_contra hd
     have hc:= (hp'.coprime_iff_not_dvd).mpr hd
     exact hnq (hpkn ▸ hc.pow_left k)
   have hkX:k≤Nat.log 2 X:= by
     apply Nat.le_log_of_pow_le (by norm_num:1<2)
     calc
       2^k≤p^k:= Nat.pow_le_pow_left hp'.two_le k
       _ = n:= hpkn
       _ ≤ X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _ ≤ ∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vonMangoldt_nonneg)
   _ = realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _ = _:= by rw [cast_pow,log_powR]
lemma Yx3 {q:ℕ} (hq:0<q) (χ:DirChar q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma Zv1 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖Zf5 x χ-Zf5 x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h => hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _ = ‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [Zf5,sub_mul,sum_sub_distrib]
   _ ≤ ∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _ ≤ ∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n => ¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _ ≤ _:= Yf2 _ hq
lemma Zw3 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖Za3 x χ-Za3 x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:Za3 x χ-Za3 x χ.primitiveCharacter=
     Zf5 x χ-Zf5 x χ.primitiveCharacter:= by
   simp only [Za3,Yx3 hq χ]
   ring
 rw [he]
 exact Zv1 x hq χ
lemma Yp2 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:DirChar q) :
   ‖Za3 x χ‖≤‖Za3 x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (Za3 x χ.primitiveCharacter)
   (Za3 x χ-Za3 x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (Zw3 x hq χ) _)
lemma Zx9 (x:ℝ) {q:ℕ} (hq:0<q) :
   Zo8 x q≤
     (∑ χ:DirChar q,‖Za3 x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (DirChar q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold Zo8
 calc
   _ ≤ (∑ χ:DirChar q,(‖Za3 x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _ => Yp2 x hq χ)) hphi.le
   _ = _:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
def Zb8 (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive,
   ‖Za3 x χ‖
lemma Zz8 (x:ℝ) (d:ℕ):0≤Zb8 x d:= by
 unfold Zb8
 positivity
lemma Yx4 (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:DirChar q,‖Za3 x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,Zb8 x d:= by
 classical
 let i:DirChar q → Sigma (DirChar) :=
   fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (DirChar) → DirChar q :=
   fun p => if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:DirChar q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (DirChar d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈univF.image i,‖Za3 x p.2‖:= by rw [sum_image (fun _ _ _ _ h => hi h)]
   _ ≤ ∑ p∈S,‖Za3 x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
   _ = _:= by rw [Finset.sum_sigma]; rfl
lemma Yj7 (x:ℝ) {q:ℕ} (hq:0<q) :
   (Zc1 x q:ℝ)≤(∑ d∈q.divisors,Zb8 x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (Yc9 x hq).trans
 apply (Zx9 x hq).trans
 exact add_le_add_left (divRight_le (Yx4 x hq) (cast_nonneg _)) _
lemma Yj8 (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q = ∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _ ≤ ∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _ = _:= by simp
lemma Xj1 (q:ℕ):divMult 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,Xd4]
 calc
   _ = ∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [divMult,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _ = _:= by simp
lemma Yo7 (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q => (divMult 2 q:ℝ)/(q:ℝ)) ?_)
   (Yu1 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [Xj1,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast Yj8 q
lemma Yu3 (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     (∑ d ∈ IccF 1 Q, f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q => q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ) × ℕ → ℕ × ℕ:= fun x => (x.2, x.1/x.2)
 have he_mem:∀ x ∈ s, e x ∈ t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq, hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0 < d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d ≤ q:= le_of_dvdN hq1 hdq
   have hdivpos:0 < q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0, hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos, (div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d = d':= congrArg Prod.fst he
   have heq:q/d = q'/d':= congrArg Prod.snd he
   have hdq:d ∣ q:= (mem_divisors.mp hd).1
   have hdq':d' ∣ q':= (mem_divisors.mp hd').1
   have hqq:q = q':= by rw [← div_mul_cancelN hdq, ← div_mul_cancelN hdq', heq, hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q ∈ IccF 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     ∑ x ∈ s, f (e x).1/(e x).1.totient/(e x).2.totient:= by
   dsimp only [s]
   rw [Finset.sum_sigma]
   apply sum_le_sum
   intro q hq
   rw [sum_div]
   apply sum_le_sum
   intro d hd
   have hdq:= (mem_divisors.mp hd).1
   have hq0:0<q:= (memIccF.mp hq).1
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq0
   have hk0:0<q/d:= Nat.div_pos (le_of_dvdN hq0 hdq) hd0
   have ht:(d.totient:ℝ)*(q/d).totient≤q.totient:= by
     have hh:= Nat.totient_super_multiplicative d (q/d)
     rw [Nat.mul_div_cancel' hdq] at hh
     exact_mod_cast hh
   dsimp only [e]
   rw [div_div]
   exact divLeft_le (hf d) (mul_pos
     (by exact_mod_cast totient_pos.mpr hd0) (by exact_mod_cast totient_pos.mpr hk0)) ht
 apply hsum.trans
 calc
   _ = ∑ x ∈ s.image e, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _ ≤ ∑ x ∈ t, f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _ => div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _ = (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [sum_comm]
   _ ≤ _:= mulLeft_le (Yo7 Q)
     (sum_nonneg (fun _ _ => div_nonneg (hf _) (cast_nonneg _)))
lemma Ya6 (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Zc1 x q:ℝ))≤
     (∑ d∈IccF 1 Q,Zb8 x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _ ≤ ∑ q∈IccF 1 Q,((∑ d∈q.divisors,Zb8 x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq => Yj7 x (memIccF.mp hq).1)
   _ = (∑ q∈IccF 1 Q,(∑ d∈q.divisors,Zb8 x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _ ≤ _:= by
     apply add_le_add (Yu3 _ (Zz8 x) Q)
     calc
       _ ≤ ∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _ = _:= by simp [mul_assoc]
def Za2 (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] lemma arithCutoff_apply (T n:ℕ) (f:ArithmeticFunction ℝ) :
   Za2 T f n=if n≤T then f n else 0:= rfl
lemma Xd9 (U V:ℕ) :
   mangoldt =
     Za2 U mangoldt+
     Za2 V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     Za2 V (moebius:ArithmeticFunction ℝ)*
       Za2 U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-Za2 V moebius)*
       (mangoldt-Za2 U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (Za2 U mangoldt-mangoldt)*hmu
def Za1 (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-Za2 U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma Zn5 (U n:ℕ) :
   Za1 U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [Za1,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma Yi0 (U n:ℕ) :
   0≤Za1 U n:= by
 rw [Zn5]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma Yi1 (U n:ℕ) :
   Za1 U n≤realLog n:= by
 rw [Zn5,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma Zy0 {U n:ℕ} (hn:n≤U) :
   Za1 U n=0:= by
 rw [Zn5]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma Yj9 {ι:Type*} (s:Finset ι) (a:ι→ℝ)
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
lemma Zr7 {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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
   _ ≤ _:= Yj9 s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma Xe0 {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (Zr7 s v c).trans
   calc
     _ ≤ ∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi => mulLeft_le (hrows i hi) (sq_nonneg _))
     _ = B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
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
     _ = (B*‖x‖^2)*A:= by ring
def bvExp (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:bvExp 0=1:= by simp [bvExp]
@[simp] lemma norm_bvExp (x:ℝ):‖bvExp x‖=1:= by simp [bvExp,Complex.norm_exp]
lemma Xi3 (x y:ℝ):bvExp (x+y)=bvExp x*bvExp y:= by
 unfold bvExp
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma Xg9 (x:ℝ):conj (bvExp x)=bvExp (-x):= by
 unfold bvExp
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
 push_cast
 ring
lemma Yz6 (n:ℕ) (x:ℝ):bvExp ((n:ℝ)*x)=bvExp x^n:= by
 unfold bvExp
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma Yx5 {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖bvExp x-1‖:= by
 rw [bvExp,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith [pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have hpi:Real.pi≠0:= ne_of_gt pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith
lemma Yr0 (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,bvExp ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= Yx5 hx
 have hn:0<‖bvExp x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (bvExp x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖bvExp x^N-1‖≤2:= by
   calc
     _ ≤ ‖bvExp x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,bvExp x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [Yz6]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma Xc0 {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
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
lemma Yk0 {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= Xc0 s (fun i => (D:ℝ)*t i) D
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
lemma Xh1 (x:ℝ) (m:ℤ):bvExp (x-m)=bvExp x:= by
 rw [sub_eq_add_neg,Xi3]
 have h:bvExp (-(m:ℝ))=1:= by simpa using bvExp_int (-m)
 rw [h,mul_one]
def Zr8 (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma Yk1 (x:ℝ):|Zr8 x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [Zr8]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma Xg2 (x:ℝ):bvExp (Zr8 x)=bvExp x:= Xh1 _ _
lemma Yk2 (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,bvExp ((n:ℝ)*Zr8 x))=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*x):= by
 simp_rw [Yz6,Xg2]
lemma Zy1 {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|Zr8 (θ i-a)-Zr8 (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [Zr8]
 convert h using 2
 push_cast
 ring
lemma Zm8 {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j => Zr8 (θ j-θ i)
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
   exact Zy1 s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply Yk0 _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(Yk1 _).trans (by norm_num)⟩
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
       rw [←Yk2]
       exact Yr0 N (Yk1 _) (hn j hj)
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
def Zf6 (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n => bvExp (-((n:ℕ):ℝ)*θ))
lemma Yi2 (N:ℕ) (θ η:ℝ) :
   inner ℂ (Zf6 N θ) (Zf6 N η)=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zf6]
 simp_rw [mul_comm (bvExp _)]
 simp_rw [Xg9,←Xi3]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => bvExp ((n:ℝ)*(θ-η))) N
lemma Zt9 (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (Zf6 N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zf6]
 apply sum_congr rfl
 intro n _
 rw [Xg9]
 congr 2
 ring
lemma Yu4 {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (Zf6 N (θ i))
     (Zf6 N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [Yi2]
   have hh:= Zm8 s (fun i => -θ i) hD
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
 have h:= Xe0 s (fun i => Zf6 N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [Zt9,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma Xh2 (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma Zy2 {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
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
 have hl:= Xh2 (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma Zy3 (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= Yu4 s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => Zy2
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma Xf3 {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma Ya7 {q:ℕ} [NeZero q] (χ:DirChar q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:DirChar q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [Xf3]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma Yk3 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:DirChar q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [Ya7,mul_comm]
 exact hh
lemma Yh1 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= Yk3 hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def Zk5 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (DirChar q):= WithLp.toLp 2 (fun χ => χ u)
lemma Xg3 {q:ℕ} [NeZero q] (χ:DirChar q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma Yu5 {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (Zk5 u) (Zk5 v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zk5]
 simp_rw [Xg3]
 have he:(∑ χ:DirChar q,χ v*χ (u.val⁻¹))=
     ∑ χ:DirChar q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma Xc1 {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ, f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (Zk5 u) (Zk5 v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [Yu5]
   simp_rw [apply_ite norm]
   simp
 have h:= Zr7 univF (fun u:(ZMod q)ˣ => Zk5 u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,Zk5,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def Zf4 {q N:ℕ} (a:Fin N→ℂ) (χ:DirChar q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def Zb6 {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma Yr1 {q:ℕ} {χ:DirChar q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma Yz7 {q:ℕ} [NeZero q] (χ:DirChar q) (f:ZMod q→ℂ) :
   (∑ x:ZMod q,χ x*f x)=∑ u:(ZMod q)ˣ,χ u*f u:= by
 symm
 apply Fintype.sum_of_injective Units.val Units.val_injective
 · intro x hx
   have hu:¬IsUnit x:= by
     rintro ⟨u,rfl⟩
     exact hx ⟨u,rfl⟩
   rw [MulChar.map_nonunit _ hu,zero_mul]
 · intro u
   rfl
lemma Zp5 {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:DirChar q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*Zf4 a χ=
     ∑ u:(ZMod q)ˣ,Zb6 (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (Yr1 hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold Zf4
 rw [mul_sum]
 calc
   _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _ = ∑ x:ZMod q,(χ⁻¹) x*Zb6 a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,Zb6]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*Zb6 (q:=q) a (u:ZMod q):= Yz7 _ _
   _ = _:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma Yx6 {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (fun χ => χ.IsPrimitive),
         ‖Zf4 a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖Zb6 (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (DirChar q)).filter (fun χ => χ.IsPrimitive),
         ‖Zf4 a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖Zb6 (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _ = ∑ χ∈(univF:Finset (DirChar q)).filter (fun χ => χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,Zb6 (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ => ‖z‖^2) (Zp5 a hp)
       rwa [norm_mul,mul_pow,Yh1 (Yr1 hp)] at h
     _ ≤ ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,Zb6 (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
     _ = ∑ χ:DirChar q,‖∑ u:(ZMod q)ˣ,Zb6 (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:DirChar q => χ⁻¹)
         inv_involutive.bijective _ _ (fun _ => rfl)
     _ ≤ _:= Xc1 _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def Zk1 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma Yk4 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(Zk1 u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:Zk1 u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [Zk1,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma Zz9 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤Zk1 u ∧ Zk1 u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def Zw1 {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= Zk1 x.2
lemma Yk5 (Q:ℕ) :
   Injective (Zw1 (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [Zw1,Yk4] at hd
 have hqr:q=r:= Fin.ext (by omega)
 subst r
 have hv:u=v:= by
   apply Units.val_injective
   apply ZMod.val_injective
   change (u.val.val:ℚ)/(q.val+1:ℕ)=(v.val.val:ℚ)/(q.val+1:ℕ) at he
   have hq:((q.val+1:ℕ):ℚ)≠0:= by positivity
   have he':= (div_left_inj' hq).mp he
   exact_mod_cast he'
 subst v
 rfl
lemma Yf3 {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   Zb6 (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(Zk1 u:ℝ)):= by
 unfold Zb6
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp Zk1
 push_cast
 congr 1
 ring
lemma Zj9 (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (fun χ => χ.IsPrimitive),
       ‖Zf4 a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (Zw1 (Q:=Q))
 have hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(Zz9 u).1,(Zz9 u).2,by
     rw [Zw1,Yk4]
     omega⟩
 calc
   _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖Zb6 (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _ => Yx6 a)
   _ = ∑ r∈s,‖∑ n:Fin N,a n*bvExp (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (Yk5 Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [Yf3]
     rfl
   _ ≤ _:= Zy3 s hQpos hs N a
lemma Yz8 {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
def Zb1 (Q:ℕ)
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (DirChar (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma Zq8 {Q:ℕ}
   (f:(q:Fin Q)→DirChar (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤Zb1 Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _ => hf q χ))
lemma Yx7 {Q:ℕ}
   (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   (Zb1 Q (fun q χ=>f q χ*g q χ))^2≤
     Zb1 Q (fun q χ=>f q χ^2)*
     Zb1 Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,DirChar (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,DirChar (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,DirChar (q.val+1),w x*a x.1 x.2)=
       Zb1 Q a:= by
   rw [Fintype.sum_sigma]
   unfold Zb1
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=Yz8 univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _ => hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
lemma Zq9 (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (Zb1 Q (fun _ χ=>‖Zf4 a χ*Zf4 b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=Yx7 (Q:=Q)
   (fun _ χ=>‖Zf4 a χ‖) (fun _ χ=>‖Zf4 b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (Zj9 Q M a) (Zj9 Q N b)
   (Zq8 _ (fun _ _ => sq_nonneg _))
   ((Zq8 _ (fun _ _ => sq_nonneg _)).trans (Zj9 Q M a)))
lemma Zp6 {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=Zm8 s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,bvExp ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith
lemma Ya8 {q:ℕ} [NeZero q] {a b:ZMod q}
   (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ => (t:ZMod q)) he
   simp only [Int.cast_sub,Int.cast_natCast,Int.cast_mul,ZMod.natCast_self,mul_zero,
     sub_zero,Int.cast_zero,ZMod.natCast_zmod_val] at h
   exact hab (sub_eq_zero.mp h)
 have hnum:(1:ℝ)≤|(((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℝ)|:= by exact_mod_cast Int.one_le_abs hz
 have hq:(0:ℝ)<q:= by exact_mod_cast NeZero.pos q
 have he:(a.val:ℝ)/q-(b.val:ℝ)/q-m=
     ((((a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)):ℤ):ℝ)/(q:ℝ):= by
   push_cast
   field_simp
 rw [he,abs_div,abs_of_pos hq]
 simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
   divRight_le hnum hq.le
lemma Yr2 {q N:ℕ} [NeZero q] (u:ZMod q) :
   Zb6 (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,bvExp ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold Zb6
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold bvExp
 push_cast
 congr 1
 ring
lemma Zw4 {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,bvExp ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=Zp6 univF θ (by omega:0<q)
     (fun _ _ _ _ hne m => Ya8 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=Zp5 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,Zb6 (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,Zf4,one_mul] using congrArg norm hg
     _ ≤ ∑ u:(ZMod q)ˣ,‖Zb6 (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,Yr2]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _ ≤ ∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
     _ ≤ _:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=Yh1 (Yr1 hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _ = (sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _ = _:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma Yf4 (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _ ≤ ‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _ ≤ w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _ = w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _ ≤ _:= by nlinarith
lemma Zb4:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma Yx8 {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=Yf4 (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   Zb4 (by simp) hB N (fun n _ => by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact Zw4 hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (Zb4 (sub_leN N 1)) (by norm_num)) hB)
lemma Yu6 {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (Yx8 hq hχ _).trans
         (mulRight_le
           (mulLeft_le (Zb4 (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
lemma Xe1 {q:ℕ} (hq:1<q) {χ:DirChar q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _ ≤ ∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _ ≤ ∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact Zw4 hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
def seqSize {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma Ze8 {N:ℕ} (a:Fin N→ℂ):0 ≤ seqSize a:= sqrt_nonneg _
lemma Yc7 {N:ℕ} (a:Fin N→ℂ) :
   seqSize a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
def seqMask {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
lemma Zn6 {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a) ≤ seqSize a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [seqMask]
 split <;> simp
lemma Zu9 {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   seqSize (seqMask p a)^2+seqSize (seqMask (fun n=>¬p n) a)^2=
     seqSize a^2:= by
 rw [Yc7,Yc7,Yc7,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [seqMask,h]
lemma Xg4 {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   seqSize (seqMask p a)*seqSize (seqMask r b)+
     seqSize (seqMask (fun m=>¬p m) a)*seqSize (seqMask (fun n=>¬r n) b) ≤
     seqSize a*seqSize b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then seqSize (seqMask p a) else seqSize (seqMask (fun m=>¬p m) a))
   (fun z=>if z then seqSize (seqMask r b) else seqSize (seqMask (fun n=>¬r n) b))
 simp at h
 rw [Zu9,Zu9,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (Ze8 _) (Ze8 _))
   (mul_nonneg (Ze8 _) (Ze8 _))) (mul_nonneg (Ze8 a) (Ze8 b))).mp h
def Zb7 (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma Zi1 (Q M N:ℕ):0 ≤ Zb7 Q M N:= by
 unfold Zb7
 positivity
lemma Zw5 (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Zb1 Q (fun _ χ=>‖Zf4 a χ*Zf4 b χ‖) ≤
     Zb7 Q M N*seqSize a*seqSize b:= by
 have h:=Zq9 Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(Zb7 Q M N*seqSize a*seqSize b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,Yc7,Yc7]
   unfold Zb7
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (Zq8 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (Zi1 _ _ _) (Ze8 _))
     (Ze8 _))).mp h
lemma Yk6 {Q:ℕ}
   {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ}
   (h:∀ q χ,f q χ ≤ g q χ):Zb1 Q f ≤ Zb1 Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
lemma Zq7 {Q:ℕ}
   (f g:(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   Zb1 Q (fun q χ=>f q χ+g q χ)=
     Zb1 Q f+Zb1 Q g:= by
 simp only [Zb1,sum_add_distrib,mul_add]
def Ze9 {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma Xe2 {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (H:ℕ) :
   Ze9 a b t χ=
     Ze9 (seqMask (fun m=>t m ≤ H) a) (seqMask (fun n=>n.val<H) b) t χ+
     Zf4 (seqMask (fun m=>¬t m ≤ H) a) χ*
       Zf4 (seqMask (fun n=>n.val<H) b) χ+
     Ze9 (seqMask (fun m=>¬t m ≤ H) a) (seqMask (fun n=>¬n.val<H) b) t χ:= by
 unfold Ze9 Zf4
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [seqMask,hm,hn,ht] <;> (try omega) ; ring
lemma Xc2 {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:DirChar q) (hb:∀ n,b n≠0→n.val=L) :
   Ze9 a b t χ=
     Zf4 (seqMask (fun m=>L<t m) a) χ*Zf4 b χ:= by
 unfold Ze9 Zf4
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,seqMask]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [seqMask,he,ht] ; ring
lemma Yu7 (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   Zb1 Q (fun _ χ=>‖Ze9 a b t χ‖) ≤
     ((k:ℝ)+1)*Zb7 Q M N*seqSize a*seqSize b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:DirChar (q.val+1)) :=
     Xc2 a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (Zw5 Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (Zn6 _ _) (Zi1 _ _ _))
       (Ze8 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=seqMask p a
   let a₁:=seqMask (fun m=>¬p m) a
   let b₀:=seqMask r b
   let b₁:=seqMask (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,seqMask,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,seqMask,r] at hn
       split at hn <;> simp_all
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= Yk6 (Q:=Q)
     (f:=fun _ χ=>‖Ze9 a b t χ‖)
     (g:=fun _ χ=>‖Ze9 a₀ b₀ t χ‖+
       ‖Zf4 a₁ χ*Zf4 b₀ χ‖+
       ‖Ze9 a₁ b₁ t χ‖) (fun _ χ=>by
         rw [Xe2 a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [Zq7,Zq7] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=Zw5 Q M N a₁ b₀
   have hpair:=Xg4 p r a b
   have hcross:seqSize a₁*seqSize b₀ ≤ seqSize a*seqSize b :=
     mul_le_mul (Zn6 _ _) (Zn6 _ _)
       (Ze8 _) (Ze8 _)
   have hC:=Zi1 Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*Zb7 Q M N*
     (seqSize a₀*seqSize b₀+seqSize a₁*seqSize b₁) ≤ _ at hp
   push_cast
   nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma Xe3 (Q M N k:ℕ) (hk:N ≤ 2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   Zb1 Q (fun _ χ=>‖Ze9 a b t χ‖) ≤
     ((k:ℝ)+1)*Zb7 Q M N*seqSize a*seqSize b:= by
 apply Yu7 Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma Zw6 (X:ℕ) (F:ℕ→ℕ→ℂ) :
   (∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,F p.1 p.2)=
     ∑ d∈IccF 1 X,∑ m∈IccF 1 (X/d),F d m:= by
 rw [Finset.sum_sigma',Finset.sum_sigma']
 apply Finset.sum_bij (fun x _ => (⟨x.2.1,x.2.2⟩:(d:ℕ)×ℕ))
 · rintro ⟨n,d,m⟩ hx
   obtain ⟨hn,hdm⟩:=mem_sigma.mp hx
   obtain ⟨hn1,hnX⟩:=memIccF.mp hn
   obtain ⟨hdm,hn0⟩:=mem_divisorsAntidiagonal.mp hdm
   dsimp only at hn1 hnX hdm hn0
   have hd:0 < d:= by
     by_contra hh
     have he:d=0:= by omega
     simp only [he,zero_mul] at hdm
     omega
   have hm:0 < m:= by
     by_contra hh
     have he:m=0:= by omega
     simp only [he,mul_zero] at hdm
     omega
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by nlinarith)⟩⟩
 · rintro ⟨n,d,m⟩ hx ⟨n',d',m'⟩ hy he
   have hv:(d,m)=(d',m'):=by simpa using congrArg (fun x:(d:ℕ)×ℕ=>(x.1,x.2)) he
   have hd:d=d':=congrArg Prod.fst hv
   have hm:m=m':=congrArg Prod.snd hv
   have hn: d*m = n:= (mem_divisorsAntidiagonal.mp (mem_sigma.mp hx).2).1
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
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; nlinarith⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def Za5 {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:DirChar q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma Zi7 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   Za5 X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold Za5
 calc
   _ = ∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
       (f p.1:ℂ)*χ (p.1:ZMod q)*((g p.2:ℂ)*χ (p.2:ZMod q)):= by
     apply sum_congr rfl
     intro n _
     rw [mul_apply]
     push_cast
     rw [sum_mul]
     apply sum_congr rfl
     intro p hp
     have he: p.1*p.2=n:= (mem_divisorsAntidiagonal.mp hp).1
     rw [←he,cast_mul,map_mul]
     ring
   _ = _:= by
     rw [Zw6 X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma arithCharSum_add {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   Za5 X (f+g) χ=Za5 X f χ+Za5 X g χ:= by
 simp [Za5,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma arithCharSum_sub {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   Za5 X (f-g) χ=Za5 X f χ-Za5 X g χ:= by
 unfold Za5
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma Yr3 {q:ℕ} (X U V:ℕ) (χ:DirChar q) :
   Za5 X mangoldt χ=
     Za5 X (Za2 U mangoldt) χ+
     Za5 X (Za2 V moebius*ArithmeticFunction.log) χ-
     Za5 X (Za2 V moebius*
       Za2 U mangoldt*arithZeta) χ+
     Za5 X ((moebius-Za2 V moebius)*
       Za1 U) χ:= by
 have h:=congrArg (fun f=>Za5 X f χ) (Xd9 U V)
 simpa only [arithCharSum_add,arithCharSum_sub,Za1,mul_assoc] using h
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma Zw7 {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):seqSize a ≤ sqrtR N*A:= by
 have hh:seqSize a^2 ≤ (N:ℝ)*A^2:= by
   rw [Yc7]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (Ze8 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def Zf7 (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def Zg2 (U N:ℕ):Fin N→ℂ :=
 fun n=>(Za1 U n.val:ℂ)
lemma Yn1 (V M:ℕ) (m:Fin M) :
   ‖Zf7 V M m‖ ≤ 1:= by
 unfold Zf7
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma Yn2 (V M:ℕ) :
   seqSize (Zf7 V M) ≤ sqrtR M:= by
 simpa only [mul_one] using Zw7 (Zf7 V M)
   zero_le_one (Yn1 V M)
lemma Yk7 (U N:ℕ) (n:Fin N) :
   ‖Zg2 U N n‖ ≤ realLog N:= by
 rw [Zg2,norm_real,norm_eq_absR,
   abs_of_nonneg (Yi0 _ _)]
 exact (Yi1 _ _).trans (Zb4 n.isLt.le)
lemma Yk8 (U N:ℕ) :
   seqSize (Zg2 U N) ≤ sqrtR N*realLog N:= by
 apply Zw7 _ _ (Yk7 U N)
 simpa using Zb4 (zero_leN N)
lemma Yi3 (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   Zb1 Q (fun _ χ=>‖Ze9
     (seqMask p (Zf7 V M))
     (seqMask r (Zg2 U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*Zb7 Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=Xe3 Q M N k hk
   (seqMask p (Zf7 V M))
   (seqMask r (Zg2 U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*Zb7 Q M N :=
   mul_nonneg (by positivity) (Zi1 _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((Zn6 _ _).trans (Yn2 _ _)) hC
 · exact (Zn6 _ _).trans (Yk8 _ _)
 · exact Ze8 _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma Zf3 {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1 ≤ n ∧ n ≤ N):=by simpa using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma Zs6 {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K ≤ N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma Ya9 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   Za5 X (f*g) χ=
     Ze9 (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [Zi7]
 rw [Zf3 (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:Ze9 (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold Ze9
   trans ∑ m:Fin (X+1),∑ n∈rangeF (X+1),
     if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>
       if n<X/m.val+1 then (f m.val:ℂ)*(g n:ℂ)*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) _
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 apply sum_congr rfl
 intro m _
 rw [Zf3 (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←Zs6 (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma Ya0 {q:ℕ} (X U V:ℕ) (χ:DirChar q) :
   Za5 X
     ((moebius-Za2 V moebius)*
       Za1 U) χ=
     Ze9 (Zf7 V (X+1))
       (Zg2 U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [Ya9]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [Zf7,hm,not_lt_of_ge hm]
 · simp [Zf7,hm,lt_of_not_ge hm]
def arithL1 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma Yz9 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:DirChar q) :
   ‖Za5 X f χ‖ ≤ arithL1 X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma Zv2 (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0 ≤ A) (hf:∀ n∈IccF 1 D,|f n| ≤ A) :
   arithL1 X (Za2 D f) ≤ (D:ℝ)*A:= by
 have he:arithL1 X (Za2 D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n ≤ D),|f n|:= by
   simp only [arithL1,arithCutoff_apply,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n ≤ D) ⊆ IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _ ≤ ∑ _n∈(IccF 1 X).filter (fun n=>n ≤ D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _ = (((IccF 1 X).filter (fun n=>n ≤ D)).card:ℝ)*A:= by simp
   _ ≤ (D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa using card_le_cardF hs)
lemma Zs2 {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Za5 X (f*ArithmeticFunction.log) χ‖ ≤
     arithL1 X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [Zi7]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact Zf3 _ (by simp) _
 simp only [he]
 have h:=Yu6 hq hχ X X (fun d=>(f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma Zr0 {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Za5 X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     arithL1 X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [Zi7]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact Zf3 _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=Xe1 hq hχ X X (fun d=>(f d:ℂ))
 simpa only [arithL1,norm_real,norm_eq_absR] using h
lemma Yn3 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(Za2 U f*Za2 V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1 ≤ U
 · by_cases h2:p.2 ≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [arithCutoff_apply,h2]
 · simp [arithCutoff_apply,h1]
lemma Yk9 (U V n:ℕ) :
   |(Za2 V (moebius:ArithmeticFunction ℝ)*
     Za2 U mangoldt) n| ≤ realLog n:= by
 rw [mul_apply]
 calc
   _ ≤ ∑ p∈n.divisorsAntidiagonal,
       |Za2 V (moebius:ArithmeticFunction ℝ) p.1*
         Za2 U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |Za2 V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [arithCutoff_apply]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |Za2 U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [arithCutoff_apply]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _ = _:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma Yi4 (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):Za2 D f=f:= by
 ext n
 by_cases hn:n ≤ D
 · simp [arithCutoff_apply,hn]
 · simp [arithCutoff_apply,hn,hf n (lt_of_not_ge hn)]
lemma Xa0 (X U:ℕ) :
   arithL1 X (Za2 U mangoldt) ≤ (U:ℝ)*realLog U:= by
 apply Zv2
 · simpa using Zb4 (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (Zb4 (memIccF.mp hn).2)
lemma Xc3 (X V:ℕ) :
   arithL1 X (Za2 V (moebius:ArithmeticFunction ℝ)) ≤ V:= by
 have h:=Zv2 X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma Yu8 (X U V:ℕ) :
   arithL1 X (Za2 V (moebius:ArithmeticFunction ℝ)*
     Za2 U mangoldt) ≤ (V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=Za2 V (moebius:ArithmeticFunction ℝ)*
   Za2 U mangoldt
 have he:Za2 (V*U) f=f :=
   Yi4 _ _ (fun n hn=>Yn3 V U n _ _ hn)
 change arithL1 X f ≤ _
 rw [←he]
 apply Zv2
 · simpa using Zb4 (zero_leN (V*U))
 · intro n hn
   exact (Yk9 U V n).trans (Zb4 (memIccF.mp hn).2)
lemma Xa1 {q:ℕ} (hq:1 < q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖Za5 X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖Ze9 (Zf7 V (X+1))
       (Zg2 U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (Yz9 X (Za2 U mangoldt) χ).trans
   (Xa0 X U)
 have h1:= (Zs2 hq hχ X
   (Za2 V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (Xc3 X V) hL)
 have h2:= (Zr0 hq hχ X
   (Za2 V (moebius:ArithmeticFunction ℝ)*
     Za2 U mangoldt)).trans
     (mulRight_le (Yu8 X U V) hK)
 rw [Yr3,Ya0]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def Zd4 {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:DirChar q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma Yf5 {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:DirChar q) :
   Zd4 X D E a b χ=
     Ze9 (seqMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:Ze9
     (seqMask (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold Ze9 seqMask
   trans ∑ m:Fin E,∑ n∈rangeF (X/D+1),
     if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0
   · apply sum_congr rfl
     intro m _
     by_cases hm:D ≤ m.val <;>
       simpa only [hm,ite_true,ite_false] using
         (Fin.sum_univ_eq_sum_range (fun n:ℕ=>
           if n < X/m.val+1 then (if D ≤ m.val then a m.val else 0)*b n*χ (m.val:ZMod q)*χ (n:ZMod q) else 0) (X/D+1))
   · exact Fin.sum_univ_eq_sum_range (fun m:ℕ=>∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0) _
 rw [he]
 unfold Zd4
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←Zs6 (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma Yx9 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma Yd0 (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   Zb1 Q (fun _ χ=>‖Zd4 X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Za1 U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*Zb7 Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=Yi3 Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:seqMask (fun _:Fin (X/D+1)=>True)
     (Zg2 U (X/D+1))=Zg2 U (X/D+1):= by
   funext n
   simp [seqMask]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:DirChar (_q.val+1))=>‖Zd4 X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Za1 U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:DirChar (_q.val+1))=>‖Ze9
       (seqMask (fun m:Fin E=>D ≤ m.val) (Zf7 V E))
       (Zg2 U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [Yf5 X D E hD]
   rfl
 rw [he]
 exact h
lemma Yr4 {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:DirChar q) :
   Zd4 X 1 (X+1) a b χ=Zd4 X 1 E a b χ:= by
 unfold Zd4
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp [Nat.div_eq_of_lt hx,hb]
lemma Zv3 {q:ℕ} (X k:ℕ)
   (hk:X+1 ≤ 2^k) (f g:ArithmeticFunction ℝ) (χ:DirChar q) :
   Za5 X (f*g) χ=
     ∑ j∈rangeF k,Zd4 X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [Zi7]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     Zd4 X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold Zd4
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [Zf3 (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,Yr4 X (2^k) hk _ _ (by simp)]
 exact Yx9 _ k
lemma Yr5 {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DirChar q) :
   Za5 X
     ((moebius-Za2 V moebius)*
       Za1 U) χ=
     ∑ j∈rangeF k,Zd4 X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Za1 U n:ℂ)) χ:= by
 rw [Zv3 X k hk]
 have hf:(fun m=>(((moebius-
       Za2 V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma Xe4 {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→DirChar (q.val+1)→ℝ) :
   Zb1 Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,Zb1 Q (f i):= by
 induction s using Finset.cons_induction with
 | empty => simp [Zb1]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,Zq7,ih]
lemma Zu0 {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:DirChar q) :
   Zd4 X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Za1 U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma Zs7 {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:DirChar q) :
   Zd4 X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Za1 U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(Za1 U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [Zy0 hnle]
 rw [hz,mul_zero]
lemma Yb0 {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:DirChar q) :
   Za5 X
     ((moebius-Za2 V moebius)*
       Za1 U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       Zd4 X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(Za1 U n:ℂ)) χ:= by
 rw [Yr5 X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1 < 2^(j+1)
 · exact Zs7 X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact Zu0 X U V (2^j) (2^(j+1)) (by omega) χ
lemma Yf6 (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   Zb1 Q (fun _ χ=>‖Za5 X
     ((moebius-Za2 V moebius)*
       Za1 U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*Zb7 Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=Yk6 (Q:=Q)
   (f:=fun _ χ=>‖Za5 X
     ((moebius-Za2 V moebius)*
       Za1 U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖Zd4 X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Za1 U n:ℂ)) χ‖) (fun _ χ=>by
         rw [Yb0 X U V k hk]
         exact norm_sum_le _ _)
 rw [Xe4] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact Yd0 Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma Zp7 {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma Yn4 {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (Zp7 hm hz) (Zp7 hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _ ≤ ((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _ = _:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma Zn7 {a b x:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
   (hx:0 ≤ x) (hab:a*b ≤ 4*x) :
   sqrtR a*sqrtR b ≤ 2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma Zw8 {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n ≤ 4*x) (hmt:m*t ≤ 4*x) (hnt:n*t ≤ 4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= Zn7 hm hn hx hmn
 have hmt':= Zn7 hm ht.le hx hmt
 have hnt':= Zn7 hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t ≤ 8*x:= by
   calc
     _ = (sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _ = ((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _ = _:= by ring
     _ ≤ (2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith) (by positivity) (by positivity)
     _ = _:= by nlinarith [sq_sqrt hx]
 have hc:m*sqrtR n+n*sqrtR m ≤ 8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (Yn4 hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma Yi5 (X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   (2^(j+1))*(X/2^j+1) ≤ 4*X ∧
   (2^(j+1))*(T+1) ≤ 4*X ∧ (X/2^j+1)*(T+1) ≤ 4*X:= by
 have hD:0 < 2^j:= pow_pos (by omega) _
 have hprod:(T+1)*2^j ≤ X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j ≤ X:= by nlinarith
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1) ≤ 4*X:= by rw [hpow]; nlinarith
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   nlinarith
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def Zd8 (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma Zl8 (n:ℕ):0 ≤ (harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma Zn8 (Q X T:ℕ):0 ≤ Zd8 Q X T:= by
 have hh:=Zl8 (Q^2)
 unfold Zd8
 positivity
lemma Zy4 (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   Zb7 Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       Zd8 Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=Yi5 X T j hleft hright
 apply Zw8 (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (Zl8 _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma Zu1 (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   Zb1 Q (fun _ χ=>‖Za5 X
     ((moebius-Za2 T moebius)*
       Za1 T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*Zd8 Q X T*realLog (X+1:ℕ):= by
 apply (Yf6 Q X T T k hk).trans
 let K:=((k:ℝ)+1)*Zd8 Q X T*realLog (X+1:ℕ)
 have hK:0 ≤ K:= mul_nonneg
   (mul_nonneg (by positivity) (Zn8 _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=Zy4 Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ) ≤ realLog (X+1:ℕ) :=
     Zb4 (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0 ≤ realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(Zb7 Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _ ≤ K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (Zn8 _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
lemma Yp3 {Q:ℕ}
   {f g:(q:Fin Q)→DirChar (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
   Zb1 Q f ≤ Zb1 Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
lemma Yr6 (Q:ℕ) {A:ℝ} (hA:0 ≤ A) :
   Zb1 Q (fun _ _=>A) ≤ (Q:ℝ)^2*A:= by
 classical
 calc
   _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0 < (d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (DirChar d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (DirChar d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (DirChar d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive,A) ≤ _
     rw [sum_const,nsmul_eq_mul]
     calc
       _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _ = (d:ℝ)*A:= by field_simp
       _ ≤ (Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
   _ = _:= by simp; ring
def Zb0 (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma Zd5 (n:ℕ):0 ≤ realLog (n:ℝ):= by simpa using Zb4 (zero_leN n)
lemma Zh5 (Q X T:ℕ):0 ≤ Zb0 Q X T:= by
 have hQ:=Zd5 Q
 have hT:=Zd5 T
 have hX:=Zd5 (X+1)
 have hTT:=Zd5 (T*T)
 unfold Zb0
 positivity
lemma Yw9 {q Q:ℕ} (hqQ:q ≤ Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (Zb4 hqQ)))
   (Zl8 _) (sqrt_nonneg _)
lemma Yf7 {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:DirChar q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖Za5 X mangoldt χ‖ ≤
     Zb0 Q X T+
     ‖Za5 X
       ((moebius-Za2 T moebius)*
         Za1 T) χ‖:= by
 rw [Ya0]
 apply (Xa1 hq hχ X T T).trans
 apply add_le_add_left
 unfold Zb0
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (Yw9 hqQ)
     (mul_nonneg (by norm_num) (Zd5 _))) (cast_nonneg _)
 · exact mulLeft_le (Yw9 hqQ)
     (mul_nonneg (cast_nonneg _) (Zd5 _))
lemma Yl0 (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   Zb1 Q (fun q χ=>if 1 < q.val+1 then
     ‖Za5 X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*Zb0 Q X T+
       (k:ℝ)*((k:ℝ)+1)*Zd8 Q X T*realLog (X+1:ℕ):= by
 have h:=Yp3 (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖Za5 X mangoldt χ‖ else 0)
   (g:=fun _ χ=>Zb0 Q X T+
     ‖Za5 X
       ((moebius-Za2 T moebius)*
         Za1 T) χ‖) (fun q χ hχ=>by
     by_cases hq:1 < q.val+1
     · rw [if_pos hq]
       exact Yf7 hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (Zh5 _ _ _) (norm_nonneg _))
 rw [Zq7] at h
 exact h.trans (add_le_add (Yr6 _ (Zh5 _ _ _))
   (Zu1 Q X T k hk))
lemma Xj2 {q:ℕ} (hq:1 < q) {χ:DirChar q}
   (hχ:χ.IsPrimitive):χ ≠ 1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma Yy0 {q:ℕ} (X:ℕ) (χ:DirChar q) :
   Zf5 (X:ℝ) χ=Za5 X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [Zf5,Za5,floor_natCast,he,mul_comm]
lemma Zy5 (X:ℕ) {q:ℕ} (hq:1 < q) :
   Zb8 (X:ℝ) q=
     ∑ χ∈(univF:Finset (DirChar q)).filter DirichletCharacter.IsPrimitive,
       ‖Za5 X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [Za3,if_neg (Xj2 hq (mem_filter.mp hχ).2),
   sub_zero,Yy0]
lemma Yp4 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
   (∑ d∈IccF 1 Q,F d)=∑ q:Fin Q,F (q.val+1):= by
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
lemma Zw9 (Q X T k R:ℕ) (hR:1 ≤ R)
   (hk:X+1 ≤ 2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,Zb8 (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*Zb0 Q X T+
       (k:ℝ)*((k:ℝ)+1)*Zd8 Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R < d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,Zb8 (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then Zb8 (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,Yp4]
 rw [he,mul_sum]
 apply le_trans (b:=Zb1 Q (fun q χ=>if 1 < q.val+1 then
   ‖Za5 X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R < q.val+1
   · have hq1:1 < q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←Zy5 X hq1]
     have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
     calc
       _ ≤ ((q.val+1:ℕ):ℝ)*(Zb8 (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (Zz8 _ _) (cast_nonneg _))
       _ = _:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact Yl0 Q X T k hk
lemma Yp5 {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   Zb0 Q X T ≤ Zb0 P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (Zb4 hQP))
     (by have h:=Zd5 Q; positivity) (sqrt_nonneg _)
 unfold Zb0
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (Zd5 _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (Zd5 _)))
def Ze5 (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma Zv4 (Q:ℕ):0 < Ze5 Q:= by
 unfold Ze5
 have h:=Zd5 (Q^2)
 linarith
lemma Xi4 {q Q:ℕ} (hqQ:q ≤ Q) :
   (harmonic (q^2):ℝ) ≤ Ze5 Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (Zb4 (Nat.pow_le_pow_left hqQ 2)))
def Zb5 (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*Zb0 Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (Ze5 Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*Ze5 Q*sqrtR X)
lemma Yi6 (Q X T R k:ℕ) :
   0 ≤ Zb5 Q X T R k:= by
 have hs:=Zh5 Q X T
 have hh:=(Zv4 Q).le
 have hl:=Zd5 (X+1)
 unfold Zb5
 positivity
lemma Zy6 (Q X T D:ℕ) (hD:1 ≤ D) (hQ:2*D ≤ Q) :
   Zd8 (2*D) X T ≤ (D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (Ze5 Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*Ze5 Q*sqrtR X):= by
 let H:=Ze5 Q
 have hH:0 ≤ H:= (Zv4 Q).le
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hQr:2*(D:ℝ) ≤ Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (Xi4 hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _ = (2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _ ≤ (Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _ = _:= by ring
 unfold Zd8
 calc
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _ ≤ 4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _ = _:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
lemma Yp6 (Q X T k D:ℕ) (hD:1 ≤ D)
   (hQ:2*D ≤ Q) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF D (2*D),Zb8 (X:ℝ) d/(d.totient:ℝ)) ≤
     Zb5 Q X T D k:= by
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hdq:((2*D:ℕ):ℝ) ≤ Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*Zb0 (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*Zb0 Q X T):= by
   calc
     _ ≤ (((2*D:ℕ):ℝ)^2)*Zb0 Q X T :=
       mulLeft_le (Yp5 hQ X T) (sq_nonneg _)
     _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*Zb0 Q X T :=
       mulRight_le hsq (Zh5 _ _ _)
     _ = _:= by push_cast; ring
 have hbilin:=Zy6 Q X T D hD hQ
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=Zd5 (X+1)
   positivity
 have h:=(Zw9 (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold Zb5
 ring
lemma Zs3 (Q X T k:ℕ) {R D:ℕ}
   (hR:1 ≤ R) (hRD:R ≤ D) :
   Zb5 Q X T D k ≤ Zb5 Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast hRD)
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=Zd5 (X+1)
   positivity
 unfold Zb5
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma Xg5 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r ≤ 2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma Xa2 (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),Zb8 (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*Zb5 (2^(r+n)) X T (2^r) k:= by
 rw [Xg5]
 calc
   _ ≤ ∑ _j∈rangeF n,Zb5 (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1 ≤ 2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (Yp6 (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact Zs3 _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:= by simp
lemma Zp1 (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(Zc1 (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Zb8 (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Zb5 (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r ≤ 2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1 ≤ 2^r:= one_le_pow₀ (by omega)
 have he:IccF 1 (2^(r+n))=IccF 1 (2^r)∪IocF (2^r) (2^(r+n)):= by
   ext d
   simp only [memIccF,mem_unionF,memIocF]
   omega
 have hd:Disjoint (IccF 1 (2^r)) (IocF (2^r) (2^(r+n))):= by
   apply disjoint_leftF.mpr
   intro d h1 h2
   have h1':=memIccF.mp h1
   have h2':=memIocF.mp h2
   omega
 have h:=Ya6 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (Xa2 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma Zl4 (X T k r n Q:ℕ)
   (hk:X+1 ≤ 2^k) (hQ:Q ≤ 2^(r+n)) :
   (∑ q∈IccF 1 Q,(Zc1 (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Zb8 (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Zb5 (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (Zp1 X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma Yy1 (x:ℝ) (q:ℕ) :
   (Zc1 x q:ℝ) ≤ (Zc1 (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0 ≤ (Zc1 (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (Zc1 x q:ℝ) ≤
   ((⟨(Zc1 (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |Zg3 mangoldt ⌊x⌋₊ q c-x/q.totient| ≤ _
   calc
     _ ≤ |Zg3 mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _ ≤ (Zc1 (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (Yz5 ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma Yn5 (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Zc1 x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Zc1 (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _ => Yy1 x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _ ≤ _:= mulLeft_le (Yo7 Q) (abs_nonneg _)
lemma Zu2 {x:ℝ} (hx:0 ≤ x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Zc1 x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Zc1 (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (Yn5 x Q).trans
 apply add_le_add le_rfl
 have h1:0 ≤ x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def Xa3:Prop :=
 ∀ A B:ℝ, 0 < A → 0 < B → ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x → ∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog x)^B →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖Za3 x χ‖ ≤ M*x*(realLog x)^(-A)
lemma Yu9 {x M:ℝ} (hM:0 ≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:DirChar d, χ.IsPrimitive → ‖Za3 x χ‖ ≤ M) :
   Zb8 x d/(d.totient:ℝ) ≤ M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0 < (d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (DirChar d) = d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _ ≤ ∑ _χ ∈ (univF:Finset (DirChar d)).filter
       DirichletCharacter.IsPrimitive, M:= by
     exact sum_le_sum (fun χ hχ => h χ (mem_filter.mp hχ).2)
   _ ≤ ∑ _χ:DirChar d, M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hM)
   _ = _:= by simp [hcard, mul_comm]
lemma Xa4 {x M:ℝ} (hM:0 ≤ M) (R:ℕ)
   (h:∀ d:ℕ, 0 < d → d ≤ R → ∀ χ:DirChar d,
     χ.IsPrimitive → ‖Za3 x χ‖ ≤ M) :
   (∑ d ∈ IccF 1 R, Zb8 x d/(d.totient:ℝ)) ≤ (R:ℝ)*M:= by
 calc
   _ ≤ ∑ _d ∈ IccF 1 R, M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0, hdR⟩:= memIccF.mp hd
     exact Yu9 hM (by omega) (h d (by omega) hdR)
   _ = _:= by simp
def Zf0 (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma Yd1:Monotone Zf0:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma Zs8 {x:ℝ} (hx:1 ≤ x) :
   x < ((2^(Zf0 x):ℕ):ℝ) ∧ ((2^(Zf0 x):ℕ):ℝ) ≤ 2*x:= by
 have hf:0 < ⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊ ≠ 0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold Zf0
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (floor_le (by linarith))
   push_cast at hh
   nlinarith
lemma Zk8 {X:ℕ} (hX:2 ≤ X) :
   realLog (X+1:ℕ) ≤ 2*realLog (X:ℝ):= by
 have hx:(2:ℝ) ≤ X:= by exact_mod_cast hX
 calc
   _ ≤ realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith)
   _ = _:= by rw [log_powR]; ring
lemma Zm9 {X:ℕ} (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   X+1 ≤ 2^(Zf0 (X+1:ℕ)) ∧
     (Zf0 (X+1:ℕ):ℝ) ≤ 6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (Zs8 (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega:1 ≤ X+1))).1.le
 · rw [Zf0, floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2 ≤ realLog 2:= by linarith [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2 ≤ 4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= Zk8 hX
     nlinarith
   norm_num only [Real.logb, Nat.cast_ofNat] at hn
   linarith
lemma Yf8 {Q X T:ℕ} (hX:2 ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
   Zb0 Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0 ≤ L:= by dsimp [L,x]; linarith
 have htX:(T:ℝ) ≤ x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ) ≤ 1))
 have htL:realLog (T:ℝ) ≤ L:= Zb4 (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ) ≤ L:= Zb4 hQX
 have hxxL:realLog (X+1:ℕ) ≤ 2*L:= Zk8 hX
 have hqroot:sqrtR Q ≤ 2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4), sqrt_eq_rpow,
     sqrt_eq_rpow, ←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q) ≤ 4*x^(1/4:ℝ)*L:= by
   calc
     _ ≤ (2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
       (by have hh:=Zd5 Q; linarith) (by positivity)
     _ = _:= by ring
 have ht2:((T*T:ℕ):ℝ) ≤ x^(1/8:ℝ):= by
   calc
     _ = (T:ℝ)^2:= by push_cast; ring
     _ ≤ (x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _ = _:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ) ≤ 2*L:= by
   calc
     _ = 2*realLog (T:ℝ):= by rw [cast_mul, ←pow_two,log_powR]; norm_num
     _ ≤ _:= by linarith
 have he1:x^(1/16:ℝ) ≤ x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ) ≤ x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T ≤ x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (Zd5 _) (by positivity)
     _ ≤ _:= mulLeft_le (by dsimp [L,x] at *; nlinarith) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _ = 16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _ ≤ _:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _ ≤ (x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _ = _:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold Zb0
 dsimp only
 change _ ≤ 32*x^(3/8:ℝ)*L^2
 nlinarith [mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma Yo8 {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   Ze5 Q ≤ 3*realLog (X:ℝ):= by
 unfold Ze5
 rw [cast_pow,log_powR]
 have h:= Zb4 hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma Yr7 {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   sqrtR (Ze5 Q) ≤ 2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (Yo8 hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma Xf4 {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a ≤ x^b):x^(1-b)*L^c ≤ x*L^(c-a):= by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _ ≤ (x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _ = _:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma Zj1 {x L a b a' b' c:ℝ}
   (hx:1 ≤ x) (hL:1 ≤ L) (h:L^a ≤ x^b) (ha:a' ≤ a) (hb:b ≤ b') :
   x^(1-b')*L^c ≤ x*L^(c-a') :=
 Xf4 (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma Zn9 (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop, (realLog x)^a ≤ x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR, abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith:0≤x) _),one_mul] using h
lemma Yi7 {Q X T R k:ℕ} {A:ℝ}
   (hA:0 < A) (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10) ≤ (R:ℝ))
   (hk:(k:ℝ) ≤ 6*realLog (X:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   Zb5 Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= hL
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith)
 have hQweak:(Q:ℝ) ≤ 4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= Zh5 Q X T
 have hHnonneg:= (Zv4 Q).le
 have hshort:= Yf8 hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3):= by
   convert Zj1 (c:=2) hx1 hL1 hpower
     (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*Zb0 Q X T ≤ 256*x*L^(-A-3):= by
   calc
     _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num, rpow_add hx]; ring
     _ ≤ _:= by nlinarith [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ) ≤ 84*L^3:= by
   calc
     _ ≤ (6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact Zk8 hX
     _ = _:= by ring
 have hRpos:0 < (R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ) ≤ 4*x*L^(-A-6):= by
   calc
     _ ≤ 4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _ = 4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have habs2:x^(31/32:ℝ)*L ≤ x*L^(-A-6):= by
   convert Zj1 (c:=1) hx1 hL1 hpower
     (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (Ze5 Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _ ≤ 16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact Yr7 hQX hL
     _ = 32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _ ≤ _:= by nlinarith [habs2]
 have hb3:4*(Q:ℝ)*Ze5 Q*sqrtR X ≤ 48*x*L^(-A-6):= by
   calc
     _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact Yo8 hQX hL
     _ = 48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _ = 48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _ = _:= by rw [hh]
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (Ze5 Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*Ze5 Q*sqrtR X) ≤ 7056*x*L^(-A-3):= by
   calc
     _ ≤ (84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
     _ = _:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold Zb5
 change _ ≤ 8000*x*L^(-A-3)
 nlinarith [mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
lemma Zy7 {A:ℝ} (hA:0 < A) {X:ℕ}
   (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1 ≤ 2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ≤ ((2^(r+n):ℕ):ℝ) ∧
     2^(r+n) ≤ X ∧
     ((2^(r+n):ℕ):ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10) ≤ ((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ) ≤ 2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (k:ℝ) ≤ 6*realLog (X:ℝ) ∧
     (T:ℝ) ≤ (X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= Zf0 (X+1:ℕ)
 let r:ℕ:= Zf0 (L^B)
 let m:ℕ:= Zf0 y
 have hx16:(16:ℝ) ≤ x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1 ≤ x:= by linarith
 have hx:0 < x:= by linarith
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith
 have hL0:0 < L:= by linarith
 have hB:0 < B:= by dsimp [B]; linarith
 have hLB:1 ≤ L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B) ≤ 1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B ≤ x^(1/2:ℝ):= by
   calc
     _ ≤ x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _ = x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _ ≤ _:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B = -A-10:= by dsimp [B]; ring
 have hyeq:y = 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B ≤ y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _ = (L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _ ≤ x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _ ≤ y:= by dsimp [y]; nlinarith [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1 ≤ y:= hLB.trans hLy
 have hry:r ≤ m:= Yd1 hLy
 have hrbounds:= Zs8 hLB
 have hmbounds:= Zs8 hy1
 have hsqrt:4*x^(1/2:ℝ) ≤ x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x ≤ x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith
   linarith
 have hymX:2*y ≤ x:= by
   calc
     _ = 4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _ ≤ 4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _ ≤ _:= hsqrt
 have hmX:2^m ≤ X:= by
   have hh:((2^m:ℕ):ℝ) ≤ (X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y ≤ (X+1:ℕ):= by
   have hy0:0 ≤ y:= by positivity
   have hyx:y ≤ x:= by linarith
   push_cast
   change y ≤ x+1
   linarith
 have hmk:m ≤ k:= Yd1 hymk
 have hkbounds:= Zm9 (show 2 ≤ X by omega) (show 1 ≤ realLog (X:ℝ) by linarith)
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _ ≤ 2*y:= hmbounds.2
     _ = _:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ) ≤ k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma Yf9 {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖Za3 (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(Zc1 (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   Zy7 hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans hcover
 have hH:(harmonic P:ℝ) ≤ 2*L:= Yj5 hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith [Zl8 P]
 have hsmallR:(∑ d∈IccF 1 R,Zb8 x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply Xa4 (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,Zb8 x d/(d.totient:ℝ)) *
     (harmonic P:ℝ)^2 ≤ 8*M*x*L^(-A):= by
   calc
     _ ≤ (2*L^(A+10)*(M*x*L^(-2*A-14)))*(4*L^2):= by
       apply mul_le_mul (hsmallR.trans (mulRight_le hRhi (by positivity))) hH2
         (sq_nonneg _) (by positivity)
     _ = 8*M*x*L^(-A-2):= by
       conv_rhs => rw [show -A-2=(A+10)+(-2*A-14)+2 by ring,
         rpow_add hL0,rpow_add hL0,Real.rpow_two]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity)
 have hhi:= Yi7 hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*Zb5 P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (Yi6 _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ Zf0 (X+1:ℕ):= by
     unfold Zf0
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (Zf0 (X+1:ℕ):ℝ)).trans
     (Zm9 (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= Zb4 hPX
 have hcost:(P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ 24*x*L^(-A):= by
   calc
     _ ≤ (4*x^(1/2:ℝ)*L^(-A-10))*(6*L)*L:= by gcongr
     _ = 24*x^(1/2:ℝ)*L^(-A-8):= by
       rw [show -A-8=(-A-10)+1+1 by ring,rpow_add hL0,rpow_add hL0,rpow_one]
       ring
     _ ≤ _:= by
       have hsx:x^(1/2:ℝ) ≤ x:= by
         simpa only [rpow_one] using (rpow_le_rpow_of_exponent_le hx1
           (by norm_num:(1/2:ℝ) ≤ 1))
       apply mul_le_mul (mulLeft_le hsx (by norm_num:(0:ℝ) ≤ 24))
         (rpow_le_rpow_of_exponent_le hL1 (by linarith)) (by positivity) (by positivity)
 have hfinite:= Zl4 X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,Zb8 x d/(d.totient:ℝ))+
   (n:ℝ)*Zb5 P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 nlinarith [hsmallTotal,hhighTotal,hcost]
lemma Yd2 {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:DirChar d, χ.IsPrimitive →
       ‖Za3 (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Zc1 x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith
 have hX0:(0:ℝ) < X:= by linarith
 have hfloor:(X:ℝ) ≤ x:= floor_le hx
 have hceil:x < (X:ℝ)+1:= lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith
 have hL0:0 < L:= by linarith
 have hloglo:L ≤ realLog x:= log_le_log hX0 hfloor
 have hlogx0:0 < realLog x:= hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith)
     _ ≤ _:= Zk8 (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith)
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith)) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith)
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith
     linarith
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= Yf9 hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= Yj5 hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert Zj1 (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(Zc1 x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= Zu2 hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith [Zl8 Q]
   nlinarith [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith)
       (by linarith) (by linarith)
     _ = _:= by
       rw [Real.div_rpow (by linarith:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma Zr1 (hs:Xa3):Zs5:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Zc1 x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (Zn9 (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply Yd2 hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex Filter Topology
def Za4 {q:ℕ} [NeZero q] (χ:DirChar q):ℂ → ℂ :=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def Zf1 {q:ℕ} [NeZero q]
   (χ:DirChar q) (s:ℂ):ℂ :=
 -deriv (Za4 χ) s/Za4 χ s
lemma Zv5 {q:ℕ} [NeZero q]
   (χ:DirChar q):Differentiable ℂ (Za4 χ):= by
 unfold Za4
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma Zp2 {q:ℕ} [NeZero q]
   (χ:DirChar q) {s:ℂ} (hs:1 ≤ s.re) :
   Za4 χ s ≠ 0:= by
 unfold Za4
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁, update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma Zs4 {q:ℕ} [NeZero q]
   (χ:DirChar q) {s:ℂ} (hs:Za4 χ s ≠ 0) :
   AnalyticAt ℂ (Zf1 χ) s:= by
 have h:= (Zv5 χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma Yb1 {q:ℕ} [NeZero q]
   (χ:DirChar q) {s:ℂ} (hs:1 < s.re) :
   Zf1 χ s =
     LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ = 1 then 1/(s-1) else 0):= by
 have hs1:s ≠ 1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ => χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ => χ (n:ZMod q))) s /
     LSeries (fun n:ℕ => χ (n:ZMod q)) s at hL
 rw [hL, ← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ = 1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:DirChar q) (.inr hs1) hs.le
   simp only [Zf1, Za4, ↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁, update_of_ne hs1]
   change -((s-1)*deriv (charL (1:DirChar q)) s +
     charL (1:DirChar q) s) /
     ((s-1)*charL (1:DirChar q) s) = _
   field_simp
   ring
 · simp [Zf1, Za4, hχ]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
def Zj0 (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma Zp3 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma Yl1 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (_hD:0 ≤ D)
   (_hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖Zj0 A u s‖ ≤ D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu).const_mul D
 calc
   _ ≤ ∫ t in Ioi u, D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re = -s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _ = _:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith:-s.re-1 < -1) hu]
     ring_nf
lemma Yy2 {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   Zj0 A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold Zj0
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma Xe5 {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (Zj0 A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t, ‖B t‖ ≤ D:= by
   intro t
   by_cases ht:u < t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ => t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ => t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re < 0) hbot (by simp:-s.re-1 < (-s).re)
 have he:Zj0 A u = fun z => mellin B (-z):= funext (Yy2 hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma Yv0 {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
   (hp:∀ n, f (q+n) = f n) (hz:∑ n ∈ range q, f n = 0)
   (hb:∀ n, ‖f n‖ ≤ 1) (N:ℕ):‖∑ n ∈ range N, f n‖ ≤ q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N < q
   · calc
       _ ≤ ∑ n ∈ range N, ‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n ∈ range N, (1:ℝ):= sum_le_sum (fun n _ => hb n)
       _ = N:= by simp
       _ ≤ q:= by exact_mod_cast hN.le
   · have he:q+(N-q) = N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he, sum_range_add, hz, zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma Yd3 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1):∑ n ∈ range q, χ (n:ZMod q) = 0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero => exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1), χ i) = 0 at hz
   calc
     _ = ∑ i:Fin (q+1), χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _ = 0:= hz
lemma Yv1 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= Yv0 (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (Yd3 hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
def Za6 (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma Zg9 (f:ℕ → ℂ) (c:ℂ) :
   Measurable (Za6 f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def Zc2 (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*Zj0 (Za6 f c) 1 s
lemma Zp4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖Za6 f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (Zc2 f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (Xe5 zero_lt_one hD (Zg9 f c) hb hs))
lemma Zj2 {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖Za6 f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   Zc2 f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= Zp3 zero_lt_one hD (Zg9 f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     Za6 f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [Za6]
   rw [sub_mul, mul_assoc c, ht1]
   ring
 have hs0:s-1 ≠ 0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hv:∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one, one_cpow]
   have he:-s+1 = -(s-1):= by ring
   rw [he, neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c), integral_const_mul, hv]
 dsimp [Zc2,Zj0]
 field_simp [hs0]
 ring
lemma Yr8 {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
   ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma Xh3 {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
   {s:ℂ} (hs:0 < s.re) :
   ∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s) =
     (∑ n ∈ Icc 1 N, f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hs0:s ≠ 0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t ∈ Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ => (t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1) = -s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ => (-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ => (t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht => (hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht => (hd t (by simpa using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ) = IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ => (t:ℂ)^(-s)) t*∑ k ∈ Icc 0 ⌊t⌋₊, f k) =
     (-s)*∫ t in (1:ℝ)..N, (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR, ←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Yr8 hf]
   ring
 simp only [cast_one, ofReal_natCast, ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,Yr8 hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs => rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma Yd4 {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
   (N:ℂ)^(1-s)-1 = (1-s)*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 by_cases hs:s = 1
 · subst s
   simp
 · have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1 = 1-s:= by ring
   rw [he]
   field_simp
lemma Yv2 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
   (hD:0 ≤ D) (hb:∀ t, 1 < t → ‖Za6 f c t‖ ≤ D)
   {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
   Zc2 f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
     Za6 f c N*(N:ℂ)^(-s) +
     s*Zj0 (Za6 f c) N s -
     c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hn0:(N:ℂ) ≠ 0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= Zp3 zero_lt_one hD (Zg9 f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t ∈ Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ => (t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp))
 have hiA:IntervalIntegrable (fun t:ℝ => Za6 f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N, Za6 f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [Za6]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= Xh3 hf hN hs
 rw [hint, ←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= Yd4 hNR s
 simp only [ofReal_natCast] at hc
 dsimp [Zc2,Zj0]
 rw [hab]
 simp only [Za6,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma Xe6 {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ => (n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith)
 calc
   _ ≤ ∑ n ∈ Icc 1 N, ‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _ ≤ ∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ) ≤ n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ) ≤ N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ) = ((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _ ≤ (n:ℝ)^(-s.re):= by simpa using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith)
       _ = (n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _ ≤ _:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _ = (∑ n ∈ Icc 1 N, (n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _ ≤ _:= mulRight_le (hsumm.sum_le_tsum _ (fun n _ => rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma Yl2 {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith)
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith) hε.le
lemma Yi8 {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0 = 0) (hf:∀ n, ‖f n‖ ≤ 1) (hc:‖c‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 ≤ t → ‖Za6 f c t‖ ≤ D)
   (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖Zc2 f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith
 have hhalf:1/2 ≤ s.re:= by linarith
 have htail:= Yl1 hNP hD (Zg9 f c)
   (fun t ht => hb t (hNR.trans ht.le)) hs0
 have hboundary:‖Za6 f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):= by
   rw [norm_mul, ←ofReal_natCast N, norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖Za6 f c N*(N:ℂ)^(-s)‖ +
     ‖s*Zj0 (Za6 f c) N s‖ ≤ 2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re ≤ 2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     nlinarith [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re) ≤ (N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith
   calc
     _ ≤ D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _ ≤ 2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D ≤ 2*(N:ℝ):= by nlinarith
       nlinarith [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _ ≤ _:= by nlinarith [he]
 have hi:‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ (N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa using Yl2 hε hNR hs)
 have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith)
 rw [Yv2 hf0 hD (fun t ht => hb t ht.le) hN hs0]
 calc
   _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
       (‖Za6 f c N*(N:ℂ)^(-s)‖ +
       ‖s*Zj0 (Za6 f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= by
     calc
       _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-Za6 f c N*(N:ℂ)^(-s) +
            s*Zj0 (Za6 f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= norm_sub_le _ _
       _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-Za6 f c N*(N:ℂ)^(-s)‖ +
            ‖s*Zj0 (Za6 f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _ ≤ _:= by
         have htri:= norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (Za6 f c N*(N:ℂ)^(-s))
         linarith
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (Xe6 hf hε hs hN) hsmall) hi
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith [divRight_le hp hε.le]
   _ = _:= by ring
lemma Zg6 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Za6 f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖Zc2 f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (fun n => rpow_nonneg n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith [norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:B ≤ (N:ℝ):= le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith
 have hcut:= Yi8 hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def Zb9 (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma Zj6 (f:ℕ → ℂ):Zb9 f 0 = 0:= by simp [Zb9]
lemma Zd6 {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖Zb9 f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [Zb9,hn,hf]
lemma Zs9 (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, Zb9 f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [Zb9,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma Zm4 (f:ℕ → ℂ) (s:ℂ) :
   LSeries (Zb9 f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [Zb9,hn]
lemma Zk0 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖Za6 (Zb9 (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [Za6,Zs9] using Yv1 hχ ⌊t⌋₊
lemma Zk9 {t:ℝ} (ht:1 ≤ t) :
   ‖Za6 (Zb9 (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [Za6,Zs9,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma Zi6 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   Zc2 (Zb9 (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= Zb9 (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (Zc2 f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (Zp4 (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => Zk0 hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:Zc2 f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [Zj2 (Zd6 (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => Zk0 hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [Zm4,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma Yg0 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zg6 hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (Zj6 _) (Zd6 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => Zk0 hχ t) s hs
 rw [Zi6 hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma Zj4 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Za6 f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (Zc2 f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zg6 hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (Zc2 f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (Zp4 hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖Zc2 f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     nlinarith [norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open Asymptotics
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
open Finset
open Complex Filter Topology Finset
lemma Yn6 {a:ℕ → ℝ} {M r z:ℝ} (_hM:0 ≤ M)
   (hr:0 < r) (hz:0 ≤ z) (hzr:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (N:ℕ) :
   |∑' n:ℕ, a (n+N)*z^(n+N)| ≤ M*(z/r)^N/(1-z/r):= by
 have hρ:0 ≤ z/r:= div_nonneg hz hr.le
 have hρ1:z/r < 1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖ ≤ (M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _ ≤ (M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _ = M*(z/r)^(n+N):= by rw [div_pow]; ring
     _ = _:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hbound
 calc
   _ = ‖∑' n:ℕ, a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _ ≤ ∑' n:ℕ, ‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _ ≤ ∑' n:ℕ, (M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _ = _:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma Zy8 {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0 ≤ M) (hr:0 < r) (hz:1 < z) (hzr:z < r)
   (hb:∀ n, |a n| ≤ M/r^n) (ha0:1-R ≤ a 0)
   (ha:∀ n, -R ≤ a n) (hN:1 ≤ N)
   (hvalue:(∑' n:ℕ, a n*z^n) ≤ R/(z-1))
   (htail:M*(z/r)^N/(1-z/r) ≤ 1/2) :
   (z-1)/2 ≤ R*z^N:= by
 have heach:∀ n, (if n=0 then 1 else (0:ℝ))-R*z^n ≤ a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp only [hn,↓reduceIte,zero_sub]
     nlinarith [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _ => heach n)
 have hzero:(∑ n ∈ range N, if n=0 then 1 else (0:ℝ)) = 1:= by simp [show 0 < N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= Yn6 hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ) ≤ ∑' n:ℕ, a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith
 have hs:Summable (fun n:ℕ => a n*z^n):= by
   have hρ:0 ≤ z/r:= by positivity
   have hρ1:z/r < 1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _ ≤ (M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _ = M*(z/r)^n:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2 ≤ R/(z-1)+R*(∑ n ∈ range N, z^n):= by linarith
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ) ≤ (R+R*(∑ n ∈ range N, z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n ∈ range N, z^n)*(z-1) = R*z^N:= by
   rw [mul_assoc R, hgeom]
   ring
 rw [hid] at hv
 linarith
def Zb2 (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma Yl3 {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (fun n => Zb2 H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ) ∈ ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Zb2]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
 rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma Yb2 {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n:ℕ) :
   |Zb2 H n| ≤ M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ) ≠ 0:= by positivity
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp [norm_pow]
   _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _ = _:= by field_simp
lemma Yp7 (R:ℝ) (n:ℕ) :
   Zb2 (fun s:ℂ => (R:ℂ)/(s-1)) n = R:= by
 unfold Zb2
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ => (s-1)⁻¹) 2 = (-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow, show (2:ℂ)-1=1 by norm_num, one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ) ≠ 0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n = 1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial)) = R:= by
   calc
     _ = ((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _ = _:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma Yr9 {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   Zb2 (fun s => F s-G s) n = Zb2 F n-Zb2 G n:= by
 unfold Zb2
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma Zu3 {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0 ≤ Zb2 (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ) ≤ (n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold Zb2
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma Ys0 {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (ha1:1 ≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1 ≤ (LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1 = a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma Zu4 {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n, 0 ≤ a n) (ha1:1 ≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ Zb2 H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= Ys0 ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith
 · intro n
   unfold Zb2
   rw [he.iteratedDeriv_eq]
   change -R ≤ Zb2 (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [Yr9 hL hP,Yp7]
   linarith [Zu3 ha hc n]
lemma Xa5 {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0 ≤ A) (hQ:2 ≤ Q) (hQA:12*A ≤ Q)
   (hz:1 < z) (hz1:z ≤ 5/4) (hzε:60*(z-1) ≤ ε)
   (hb:∀ n, |a n| ≤ (A*Q^4)/(3/2)^n)
   (ha0:1-R ≤ a 0) (ha:∀ n, -R ≤ a n)
   (hv:(∑' n:ℕ, a n*z^n) ≤ R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε) ≤ R:= by
 have hQ0:0 < Q:= by linarith
 have hQ1:1 ≤ Q:= by linarith
 have hlogQ:0 < realLog Q:= log_posR (by linarith)
 have hz0:0 < z:= by linarith
 have hlogz:0 < realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q ≤ (N:ℝ):= le_ceil _
 have hNhi:(N:ℝ) < 60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1 ≤ N:= by
   have:0 < (N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1 ≤ N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0 ≤ z/(3/2):= by positivity
 have hρ1:z/(3/2) ≤ 5/6:= by linarith
 have hlogρ:realLog (5/6:ℝ) ≤ -(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 5/6)
   linarith
 have hdecay:(z/(3/2))^N ≤ Q^(-10:ℝ):= by
   calc
     _ ≤ (5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _ = Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ) < 5/6)]
     _ ≤ Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ) ≤ N:= cast_nonneg N
       nlinarith [mulRight_le hlogρ hN0]
     _ = _:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2)) ≤ 1/2:= by
   have hden:0 < 1-z/(3/2):= by linarith
   have hpow:Q^4*Q^(-10:ℝ) ≤ Q⁻¹:= by
     calc
       _ = Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _ ≤ Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _ = Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N ≤ A/Q:= by
     calc
       _ ≤ (A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _ ≤ A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _ = _:= by rw [div_eq_mul_inv]
   have hAQ:A/Q ≤ 1/12:= (div_le_iff₀ hQ0).mpr (by linarith)
   apply (div_le_iff₀ hden).mpr
   nlinarith
 have hres:= Zy8 (by positivity:(0:ℝ) ≤ A*Q^4)
   (by norm_num:(0:ℝ) < 3/2) hz (by linarith:z < 3/2) hb ha0 ha hN hv htail
 have hzpow:z^N ≤ z*Q^ε:= by
   have hlogz':60*realLog z ≤ ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith
   calc
     _ = Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _ ≤ Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       nlinarith
     _ = _:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0 ≤ R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith
 have hres':(z-1)/2 ≤ R*(z*Q^ε):= hres.trans (mulLeft_le hzpow hR)
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ) < 2*z)).mpr
 nlinarith
open Complex Filter Topology Finset Set MeasureTheory
def Zc5:ℂ → ℂ :=
 Zc2 (Zb9 (fun _ => 1)) 1
lemma Zn0 {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ Zc5 s :=
 Zp4 zero_le_one (fun _ ht => Zk9 ht.le) hs
lemma Yd5 {s:ℂ} (hs:1 < s.re) :
   Zc5 s = riemannZeta s-1/(s-1):= by
 rw [Zc5,Zj2 (Zd6 (by simp))
   zero_le_one (fun _ ht => Zk9 ht.le) hs,Zm4]
 rw [show (fun _:ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma Yh2 {s:ℂ} (hs:0 < s.re) :
   LFunctionTrivChar₁ 1 s = (s-1)*Zc5 s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re} :=
   fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*Zc5 s+1) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (Zn0 hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ => (s-1)*Zc5 s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have hz1:z ≠ 1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     Yd5 hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma Yi9 {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   Zc5 s = riemannZeta s-1/(s-1):= by
 have h:= Yh2 hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1 ≠ 0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma Zp8 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖Za6 f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖Zc2 f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= Yl1 zero_lt_one hD (Zg9 f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*Zj0 (Za6 f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
lemma Zm5 {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma Zl9 {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖Zc5 s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= Zm5 hs
 have hp:0 < s.re:= by linarith
 have h:= Zp8 zero_le_one (fun _ ht => Zk9 ht.le) hp
 change ‖Zc5 s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma Zl5 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= Zm5 hs
 have hp:0 < s.re:= by linarith
 have hb:= Zp8 (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => Zk0 hχ t) hp
 rw [Zi6 hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [cast_nonneg (α:=ℝ) q]
def Zd7 (P:ℂ → ℂ) (s:ℂ):ℂ :=
 Zc5 s*P s+dslope P 1 s
lemma Zy9 {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (Zd7 P) {s:ℂ | 0 < s.re}:= by
 have hs:{s:ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ Zc5 {s:ℂ | 0 < s.re} :=
   fun s hs => (Zn0 hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma Zp9 {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   Zd7 P s = riemannZeta s*P s-P 1/(s-1):= by
 rw [Zd7,Yi9 hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma Yb3 {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (Zd7 P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖Zd7 P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (Zm5 hs).1
   linarith
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith
   have hdiff:DiffContOnCl ℂ P (ball s (1/4:ℝ)):= by
     apply DifferentiableOn.diffContOnCl
     rw [closure_ball _ (by norm_num:(1/4:ℝ) ≠ 0)]
     exact hP.mono (fun z hz => hsRe z (hsub hz))
   have h:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num:(0:ℝ) < 1/4)
     hdiff (fun z hz => hb z (hsub (Metric.sphere_subset_closedBall hz)))
   convert h using 1; ring
 have hone:(1:ℂ) ∈ closedBall (2:ℂ) (3/2:ℝ):= by norm_num [mem_closedBall,dist_eq_norm]
 have hdslope (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖dslope P 1 s‖ ≤ 4*B:= by
   by_cases hs1:s = 1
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
   rw [closure_ball _ (by norm_num:(3/2:ℝ) ≠ 0)]
   exact (Zy9 hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖Zc5 s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact Zl9 hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def Zc6 (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ, f (p^k) = g (p^k)
lemma Zc6.refl (p:ℕ) (f:ArithmeticFunction ℂ):Zc6 p f f:= fun _ => rfl
lemma Zc6.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:Zc6 p f f') (hg:Zc6 p g g'):Zc6 p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma Ys1 {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:= by
 simp [hp.ne_zero]
lemma Yx0 {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:= by
 cases k with
 | zero => simp
 | succ k =>
   have hn:p^(k+1) ≠ 1:= by
     have h:1 < p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma Zh7 {q p:ℕ} (χ:DirChar q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma Zl0 {f g:ArithmeticFunction ℂ}
   (hf:∀ n, 0 ≤ f n) (hg:∀ n, 0 ≤ g n) (n:ℕ):0 ≤ (f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
def Ze1 {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma Zo0 {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r) :
   (Ze1 χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma Yl4 {q r:ℕ}
   (χ:DirChar q) (ψ:DirChar r) :
   Ze1 χ ψ = Ze1 ψ χ:= by
 unfold Ze1
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma Yl5 {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 0) :
   Zc6 p (Ze1 χ ψ) ψ.zetaMul:= by
 have hf:Zc6 p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [Zh7 χ hp, hχ,Yx0 hp]
 have hh:Zc6 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,Zh7 χ hp,Zh7 ψ hp,
     hχ,←mul_pow,zero_mul,Yx0 hp]
 have h:= ((Zc6.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (Zc6.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,Ze1,zetaMul] using h
lemma Yo9 {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 1) :
   Zc6 p (Ze1 χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:Zc6 p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [Zh7 χ hp,hχ,one_pow,Ys1 hp]
 have hh:Zc6 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,Zh7 χ hp,hχ,one_pow,one_mul]
 have h:= ((Zc6.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (Zc6.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,Ze1] using h
lemma Yv3 {q r p:ℕ}
   (χ:DirChar q) (ψ:DirChar r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   Zc6 p (Ze1 χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:Zc6 p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [Zh7 ψ hp,Zh7 χ hp,hχ,hψ]
 have hh:Zc6 p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,Zh7 χ hp,Zh7 ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,Ys1 hp]
 have h:= ((Zc6.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (Zc6.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta = χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,Ze1] using h
lemma Yy3 {q r:ℕ} {χ:DirChar q}
   {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0 ≤ Ze1 χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0 ≤ Ze1 χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [Yl5 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [Yo9 χ ψ hp h1 k]
     exact Zl0 (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [Yl4 χ ψ,Yl5 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [Yl4 χ ψ,Yo9 ψ χ hp h1 k]
       exact Zl0 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [Yv3 χ ψ hp hm hm' k]
       exact Zl0 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(Zo0 χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod, Nat.support_factorization] using
     prod_nonneg (fun p hp' => hp p (prime_of_mem_primeFactors hp') _)
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma Xi5 {q:ℕ} {χ:DirChar q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma Ys2 {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, (f n).im=0) (hc:c.im=0) (hD:0 ≤ D)
   (hb:∀ t, 1<t → ‖Za6 f c t‖ ≤ D) {x:ℝ} (hx:0<x) :
   (Zc2 f c x).im=0:= by
 have hi:= Zp3 zero_lt_one hD (Zg9 f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(Zj0 (Za6 f c) 1 x).im=0:= by
   unfold Zj0
   change RCLike.im (∫ t in Ioi (1:ℝ), Za6 f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (Za6 f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(Za6 f c t).im=0:= by simp [Za6,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [Zc2,mul_im,hc,he]
lemma Zh9 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←Zi6 hχ hx]
 apply Ys2 _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _ => Zk0 hχ t) hx
 intro n
 simp only [Zb9]
 split_ifs <;> simp [Xi5 hχ2]
lemma Zi0 {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma Zt0 {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s = χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma Zt1 {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma Yh3 {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (Zi0 χ hs),Zt0 χ hs,Zt1 hs]
open scoped ComplexOrder in
lemma Zv6 {q:ℕ} [NeZero q]
   {χ:DirChar q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [Yh3 χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma Yj0 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ => (χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (Zv6 hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using Zh9 hχ hχ2 (x:=1) zero_lt_one
lemma Zu5 {q:ℕ} [NeZero q]
   {χ:DirChar q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ => (χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(Yj0 hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using Zh9 hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def Zd9 {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r):DirChar (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma Yy4 {q m:ℕ} (χ:DirChar q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma Xc4 {q r n:ℕ} (χ:DirChar q)
   (ψ:DirChar r):Zd9 χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [Zd9,MulChar.mul_apply,Yy4 _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma Xe7 {q r:ℕ} {χ:DirChar q}
   {ψ:DirChar r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (Zd9 χ ψ)^2=1:= by
 simp [Zd9,mul_pow,←map_pow,hχ,hψ]
lemma Zv7 {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DirChar q} {ψ:DirChar r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   Zd9 χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r) = ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _ = (χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _ = _:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma Zo1 {q r:ℕ} (χ:DirChar q)
   (ψ:DirChar r) :
   toArithmeticFunction (Zd9 χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,Xc4]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma Zo9 {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= Zd7 P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= Yb3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=Zd7 P s from rfl,Zp9 (by linarith) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= Zu4 ha ha1 hac he
 have hz:1<2-β:= by linarith
 have hz0:0<2-β:= by linarith
 have hzr:2-β<(3/2:ℝ):= by linarith
 have hv:(∑' n:ℕ, Zb2 H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(Yl3 hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   change (Zd7 P β).re≤_
   rw [Zp9 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|Zb2 H n|≤(A*Q^4)/(3/2)^n:= by
   apply (Yb2 (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= Xa5 (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
   (by simpa [Zb2] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma Yv4 {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hmem:(β:ℂ) ∈ closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:= (re_le_norm (Zc5 β)).trans (Zl9 hmem)
 rw [Yi9 hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma Zq0 {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma Xc5 {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (Ze1 χ ψ) s:= by
 rw [Ze1,←Zo1]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (Zq0 hs) (Zi0 χ hs))
     (Zi0 ψ hs)) (Zi0 (Zd9 χ ψ) hs)
lemma Xc6 {q r:ℕ} [NeZero q] [NeZero r]
   (χ:DirChar q) (ψ:DirChar r) {s:ℂ} (hs:1<s.re) :
   LSeries (Ze1 χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(Zd9 χ ψ).LFunction s):= by
 have hz:= Zq0 hs
 have hχ:= Zi0 χ hs
 have hψ:= Zi0 ψ hs
 have hp:= Zi0 (Zd9 χ ψ) hs
 rw [Ze1,←Zo1,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,Zt1 hs,
   Zt0 χ hs,Zt0 ψ hs,
   Zt0 (Zd9 χ ψ) hs]
 ring
lemma Zz0 {q:ℕ} [NeZero q]
   {χ:DirChar q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,Zh9 hχ hχ2 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (Yv4 hβ hβ1).le
     (Zu5 hχ hχ2 (by linarith) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply Zo9 (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs => Zl5 hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
   (fun s hs => Yh3 χ hs) hv
   (by simpa using Zh9 hχ hχ2 (x:=1) zero_lt_one)
lemma Xc7 {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DirChar q} {ψ:DirChar r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:Zd9 χ ψ≠1)
   {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(Zd9 χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= Zl5 hp hs
 simp only [cast_mul] at hp'
 calc
   _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact Zl5 hχ hs
     · exact Zl5 hψ hs
   _ ≤ _:= by nlinarith [mul_nonneg hq0 hr0]
lemma Yb4 {q r:ℕ} [NeZero q] [NeZero r]
   {χ:DirChar q} {ψ:DirChar r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:Zd9 ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(Zd9 ψ χ).LFunction 1‖:= by
 let P:= fun s => ψ.LFunction s*χ.LFunction s*(Zd9 ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs => Xc7 hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using Zh9 hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using Zh9 hχ hχ2 (x:=1) zero_lt_one
 have hip:((Zd9 ψ χ).LFunction 1).im=0:= by
   simpa using Zh9 hp (Xe7 hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= Zo9 (P:=P) (a:=Ze1 ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by nlinarith [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (Yy3 hψ2 hχ2)
   (by simp only [(Zo0 ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => Xc5 ψ χ hs))
   (fun s hs => Xc6 ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma Yv5 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ, ∃ ψ:DirChar (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith [hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= Yg0 (by linarith:0<ε/4)
     (by linarith:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith) (by linarith)) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith
   have hp:Zd9 ψ χ≠1 :=
     Zv7 hψprim hχprim hχ2 hqr
   have hl:= Yb4 hχ hχ2 hψ hψ2 hp
     (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (Zd9 ψ χ) hp 1 (by simp; linarith)
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; nlinarith [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(Zd9 ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(Zd9 ψ χ).LFunction 1‖≤
       U*((q:ℝ)+1)^(ε/2)*‖χ.LFunction 1‖:= by
     calc
       _ ≤ ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*(K*D^(ε/2)*((q:ℝ)+1)^(ε/2)):= by gcongr
       _ = _:= by dsimp [U]; ring
   have hlow:= hl.trans hupper
   have hQp:0<((q:ℝ)+1)^(ε/2):= rpow_pos_of_pos hQ0 _
   have hexp:((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)=((q:ℝ)+1)^(-(ε/2)):= by rw [←rpow_add hQ0]; congr 1; ring
   have hfinal:U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) ≤
       U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by
     calc
       U*(c*((q:ℝ)+1)^(-ε)*((q:ℝ)+1)^(ε/2)) =
           ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-(ε/2)):= by
         rw [mul_assoc c,hexp]
         dsimp [c]
         field_simp
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_assoc,mul_left_comm,mul_comm] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith) (by linarith),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply Zz0 hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma Ys3 {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ, 0<c ∧ ∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty => exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi => hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma Yg1 (N:ℕ) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= Ys3
     ((univF:Finset (DirChar (N+1))).filter (·≠1))
     (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma Xj3 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= Yv5 hε hε1
 obtain ⟨d,hd,hdb⟩:= Yg1 ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith) (by linarith)
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
section
open Complex Filter Topology Set MeasureTheory Finset
lemma Yl6 {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _ ≤ ∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _ ≤ ∑ _n∈range N,D:= sum_le_sum (fun n _ => hb n)
       _ = N*D:= by simp
       _ ≤ q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def Zt2 {q:ℕ} (χ:DirChar q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma Zz1 {q:ℕ} [NeZero q] (χ:DirChar q) :
   ‖Zt2 χ‖≤1:= by
 rw [Zt2,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _ => χ.norm_le_one _)
   _ = q:= by simp
lemma Xe8 {q:ℕ} [NeZero q] {χ:DirChar q} (hχ:χ≠1) :
   Zt2 χ=0:= by simp [Zt2,Yd3 hχ]
lemma Ya1 {q:ℕ} [NeZero q] (χ:DirChar q)
   {t:ℝ} (ht:1≤t) :
   ‖Za6 (Zb9 (fun n => χ (n:ZMod q))) (Zt2 χ) t‖≤2*q+3:= by
 let c:= Zt2 χ
 have hc:‖c‖≤1:= Zz1 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,Zt2]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= Yl6 (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n => χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp
   ring
 have ht0:0≤t:= by linarith
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith
 have heq:Za6 (Zb9 (fun n => χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [Za6,Zs9,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _ ≤ ‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _ ≤ (q:ℝ)*2+2+1:= by
     gcongr
     · simpa using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _ = _:= by ring
lemma Zu6 {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = Zc2 (Zb9 (fun n => χ (n:ZMod q))) (Zt2 χ) s+
     Zt2 χ/(s-1):= by
 rw [Zj2 (Zd6 (fun n => χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht => Ya1 χ ht.le) hs,
   sub_add_cancel,Zm4,←χ.LFunction_eq_LSeries hs]
lemma Zk7 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zj4 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:Zc2 (Zb9 (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
   exact Zi6 hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (Zj6 _) (Zd6 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => Zk0 hχ t) s hs
 convert hb using 1
 congr 3
 ring
def Zi9 {q:ℕ} (χ:DirChar q):ℂ → ℂ :=
 Zc2 (Zb9 (fun n => χ (n:ZMod q))) (Zt2 χ)
lemma Zz2 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖Zi9 χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zg6 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Zk7 hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (Zt2 χ) (2*q+3) (Zj6 _)
     (Zd6 (fun n => χ.norm_le_one _)) (Zz1 χ)
     (by positivity) (fun t ht => Ya1 χ ht) s (by linarith)
   change ‖Zi9 χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith)
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     nlinarith [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith
lemma Zo2 {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp [mem_closedBall,dist_zero_right]; linarith⟩
     ⟨hz,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
end
lemma Ya2 {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith
 have hE0:0<E:= by linarith
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith
open Complex Filter Topology Finset
lemma Zd2 {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [abs_nonneg t]
lemma Zd1 {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖Zi9 χ s‖+1/‖s-1‖:= by
 rw [Zu6 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [Zi9]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (Zz1 χ) (norm_nonneg _)
lemma Yd6 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):Zi9 χ s=χ.LFunction s:= by
 rw [Zi9,Xe8 hχ,Zi6 hχ hs]
lemma Yd7 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖Zi9 ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa using Zd2 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= Zo2 (differentiable_LFunction hχ) hd
     (z:=1) (w:=1+I*t) (by simp) (by simp) hn1 hn0
   have hnorm:‖(1:ℂ)-(1+I*t)‖=|t|:= by
     rw [show (1:ℂ)-(1+I*t)=-(I*t) by ring,norm_neg,norm_mul,Complex.norm_I,one_mul,
       norm_real,norm_eq_absR]
   rw [hnorm] at hdiff
   have hdiff':‖χ.LFunction 1-χ.LFunction (1+I*t)‖≤c/(2*P):= by
     calc
       _ ≤ K*P*|t|:= hdiff
       _ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hsmall.2 (by positivity)
       _ = _:= by field_simp
   have hval:c/(2*P)≤‖χ.LFunction (1+I*t)‖:= by
     have htri:= norm_add_le (χ.LFunction 1-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
     rw [sub_add_cancel] at htri
     have he:c/P=2*(c/(2*P)):= by ring
     have hsi':= hsi hsmall.1
     rw [he] at hsi'
     linarith
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply Ya2 (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= Zd2 hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         Zd2 hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa using Zd2 hδ.le hδ1 (t:=t) (u:=0) (by simp)
       have hreg:= hr (1:DirChar q) (1+δ) (by simp; linarith) hn
       have hp:= Zd1 (1:DirChar q)
         (s:=1+δ) (by simp; linarith)
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:DirChar q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       nlinarith
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= Zo2 (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= Zd1 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa [abs_mul] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           nlinarith
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         have hP2:P≤P^2:= by nlinarith
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith) hnδ2
         rw [Yd6 hχ2 (by rw [hrδ2]; linarith)] at hreg
         have hP2:P≤P^2:= by nlinarith
         exact hreg.trans (by nlinarith [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma Yn7 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= Zz2 (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= Xj3 (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= Yd7 hχ hc hc1 hK hP
   (fun ψ s hs hn => by simpa only [he] using (hgrowth q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hgrowth q χ t).2 hχ s hs hn) hsi
 have hP8:P^8=X^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le]
   congr 1
   norm_num
 change d/P^8≤_ at hh
 rw [hP8] at hh
 change d*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
lemma Yd8 {q:ℕ} [NeZero q] (χ:DirChar q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖Zi9 ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith
 have hb (ψ:DirChar q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= Zd1 ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith) (Zd2 hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:DirChar q) 0 (by simp)
 have h2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤2*K*P/δ:= by
   simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using hb (χ^2) (2*t) (by rw [abs_mul]; norm_num)
 have hh:= χ.norm_LFunction_product_ge_one hδ t
 simp only [norm_mul,norm_pow] at hh
 have hu:1≤(2*K*P/δ)^3*‖χ.LFunction (1+δ+I*t)‖^4*(2*K*P/δ):= hh.trans (by gcongr)
 have hp:(1:ℝ)^4≤((2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖)^4:= by convert hu using 1 <;> ring
 have hv:= le_of_pow_le_pow_left₀ (by norm_num:(4:ℕ)≠0) (by positivity) hp
 apply (div_le_iff₀ (by positivity:0<2*K*P)).mpr
 have he:(2*K*P/δ)*‖χ.LFunction (1+δ+I*t)‖=(‖χ.LFunction (1+δ+I*t)‖*(2*K*P))/δ:= by ring
 rw [he] at hv
 simpa only [one_mul] using (le_div_iff₀ hδ).mp hv
lemma Yb5 {q:ℕ} [NeZero q] {χ:DirChar q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:DirChar q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖Zi9 ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using Zd2 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= Zd2 hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hdif:= Zo2 (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (χ.LFunction (1+I*t)-χ.LFunction (1+δ+I*t)) (χ.LFunction (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (Yd8 χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma Yl7 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= Zz2 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= Yn7 (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= Yb5 hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
lemma Yh4 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖Zc5 s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv Zc5 s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zg6 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Zj4 hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (Zj6 _) (Zd6 (by simp))
   (by simp) zero_le_one (fun t ht => Zk9 ht) s (by linarith)
 have hb₁:= h₁ _ 1 1 (Zj6 _) (Zd6 (by simp))
   (by simp) zero_le_one (fun t ht => Zk9 ht) s hs
 change ‖Zc5 s‖ ≤ _ at hb₀
 change ‖deriv Zc5 s‖ ≤ _ at hb₁
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith [rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Ys4 {s:ℂ} (hs:0 < s.re) (hs1:s≠1) :
   deriv riemannZeta s = deriv Zc5 s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z => Zc5 z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [Yi9 hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (Zn0 hs).hasDerivAt.add hd
 simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma Zo3 {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2 ≤ 4*(|t|+2)) (hwn:‖w‖+2 ≤ 4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz => hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
   ⟨⟨hz,hzt⟩,by simp [mem_closedBall,dist_zero_right]; linarith⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith)
lemma Zx0 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖Zi9 ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zz2 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Yh4 hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith
 have hK₁':0 < K₁:= by linarith
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith)).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [Ys4 (by linarith) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Yl8 {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:DirChar 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖Zi9 ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith
 have hP0:0 < P:= by linarith
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply Ya2 (norm_nonneg _) hKP (by linarith)
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa using Zd2 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= Zd2 hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using Zd2 hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith) hn
     have hp:= Zd1 (1:DirChar 1)
       (s:=1+δ) (by simp; linarith)
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:DirChar 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     nlinarith
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= Zo3 hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         Zd2 hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= Zd1 (1:DirChar 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith
   have hprod:= (1:DirChar 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma Yv6 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ t:ℝ, 1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= Zx0 (by linarith:0 < ε/14) (by linarith:ε/14 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1 ≤ P:= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= Yl8 ht hK hP
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma Yj1 {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:DirChar 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖Zi9 ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using Zd2 (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= Zd2 hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= Zo3 hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ ≤ K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _ = _:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith [mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= Yd8 (1:DirChar 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma Ys5 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= Zx0 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= Yv6 (by linarith:0<ε/3) (by linarith:ε/3≤1)
 have hK0:0<K:= by linarith
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0<X:= by linarith
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= Yj1 ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma Yg2 {s:ℂ} (hs:0 < s.re) :
   deriv (Za4 (1:DirChar 1)) s = Zc5 s+(s-1)*deriv Zc5 s:= by
 have he:Za4 (1:DirChar 1) =ᶠ[𝓝 s] (fun z => (z-1)*Zc5 z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [Za4,ite_true] using Yh2 hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (Zn0 hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma Yp8 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (Za4 (1:DirChar 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= Yh4 (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [Yg2 (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _ ≤ ‖Zc5 s‖+‖s-1‖*‖deriv Zc5 s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _ = _:= by ring
lemma Ys6 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖Za4 (1:DirChar 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= Ys5 hε hε1
 let F:= Za4 (1:DirChar 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa [abs_le,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((Zv5 1).continuous.continuousAt).inv₀
     (Zp2 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,Za4,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
       LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith
   have hlow:= hl σ t hσ hσ2 ht
   rw [rpow_neg (by positivity:0 ≤ |t|+2),←div_eq_mul_inv] at hlow
   change c*(|t|+2)/( |t|+2)^ε ≤ ‖F z‖
   rw [he,norm_mul]
   calc
     _ ≤ (c₀/3)*(|t|+2)/(|t|+2)^ε:= divRight_le
       (mulRight_le (min_le_left _ _) (by positivity)) (by positivity)
     _ = ((|t|+2)/3)*(c₀/(|t|+2)^ε):= by ring
     _ ≤ _:= mul_le_mul hnorm hlow (by positivity) (norm_nonneg _)
 · have ht1:|t| ≤ 1:= le_of_not_ge ht
   have hzS:z∈S:= (hmem z).mpr ⟨hz,by simpa [z] using hσ2,by simpa [z] using ht1⟩
   have hb:= (hM z hzS).trans (le_max_left M 1)
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (Zp2 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     nlinarith
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith) (by positivity) (by positivity)
     _ = 1/D:= by ring
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Filter Topology
def Zg7 (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma Zx1 {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r ≤ 1/4)
   (hw:w∈closedBall z r) :
   w≠0 ∧ w+1≠0 ∧ (|z.im|+2)^2 ≤ 16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4 ≤ w.re:= by linarith
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hna:3/4 ≤ ‖w‖:= hwre.trans (re_le_norm w)
 have hnb:3/4 ≤ ‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith
 have ha:|z.im| ≤ ‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith [abs_im_le_norm z]
 have hb:|z.im| ≤ ‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith
 have ha':|z.im|+2 ≤ 4*‖w‖:= by linarith
 have hb':|z.im|+2 ≤ 4*‖w+1‖:= by linarith
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0 ≤ |z.im|+2) (by positivity:0 ≤ 4*‖w‖)
 nlinarith
lemma Xg6 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (Zg7 f) (ball z r) ∧
     ∀ w∈closedBall z r,‖Zg7 f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= Zx1 hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= Zx1 hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     nlinarith
   simp only [Zg7,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma Yb6 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (Zg7 f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= Xg6 hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma Ya3 {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (Zg7 f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= Yb6 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma Yd9 {σ t d P η:ℝ} (hσ:1 ≤ σ) (hσ2:σ ≤ 2)
   (hP:1 ≤ P) (hd:0 ≤ d) (hd1:d ≤ 1/4) (hdη:d ≤ η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4 ≤ w.re ∧ ‖w‖+2 ≤ 3*(|t|+2):= by
 have hr:d/P^2 ≤ d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖ ≤ d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith:0 ≤ σ)] at hnz
 constructor <;> linarith [abs_nonneg t]
lemma Ye0 (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (Zg7 χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= Yl7 hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Zk7 (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; nlinarith [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0 < X:= by linarith
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*1/P ≤ ‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε) ≤ _ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2), ‖deriv χ.LFunction w‖ ≤ K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= Yd9 hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2) ≤ 3*X:= by
     dsimp [X]
     nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _ ≤ K₀*((q+2)*(‖w‖+2))^ε:= h
     _ ≤ K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _ = K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= Ya3 n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (differentiable_LFunction hχ).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (Zg7 χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
end LargePrimeGaps
end OAI

namespace OAI
namespace LargePrimeGaps
open Complex Real Set MeasureTheory Filter Topology
def Zc7:ℝ → ℂ:= (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma Zk2 {s:ℂ} (hs:0<s.re) :
   HasMellin Zc7 s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ => (Ioc 0 1).indicator (fun _:ℝ => (1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ => (t:ℂ)^(1:ℂ)) t)=Zc7:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [Zc7,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma Yh5 {x:ℝ} (hx:0<x):Zc7 x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp [Zc7,Set.mem_Ioc,hx,hx1]
 · simp [Zc7,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma Zl1 {x:ℝ} (hx:0<x):ContinuousAt Zc7 x:= by
 have he:Zc7 =ᶠ[𝓝 x] (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact Yh5 hy
 exact (show ContinuousAt (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma Yp9 {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith
 have hai:|s.im|≤‖s‖:= abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:= one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq, sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 nlinarith
lemma Zh3 {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ => 1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith
 have hm:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= Yp9 (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma Ys7 {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ => 1/(s*(s+1))) x=Zc7 x:= by
 have hσ0:(0:ℝ)<σ:= by linarith
 have hm (t:ℝ):mellin Zc7 (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (Zk2 (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin Zc7) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact Zh3 hσ
 rw [←mellinInv_mellin_eq σ Zc7 hx (Zk2 (by simpa using hσ0)).1 hF
   (Zl1 hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma Yl9 (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (Zg7 (Za4 (1:DirChar 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= Ys6 hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Yp8 hε hε1
 let K:= 3*K₀*3^ε
 have hK:0 < K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0 < d:= by dsimp [d]; positivity
 have hd1:d ≤ 1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d ≤ ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d ≤ c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d ≤ c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0 < D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro σ t hσ hσ2
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^ε
 have hX:1 ≤ X:= by dsimp [X]; linarith [abs_nonneg t]
 have hX0:0 < X:= by linarith
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖Za4 (1:DirChar 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (Za4 (1:DirChar 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= Yd9 hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= Ya3 n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (Zv5 (1:DirChar 1)).analyticAt w) hbound hlow
 have he:ε*(2*n+2:ℕ)=1/2:= by
   dsimp [ε]
   push_cast
   field_simp
   ring
 have hpow:P^(2*n+2)=X^(1/2:ℝ):= by
   dsimp [P]
   rw [←rpow_mul_natCast hX0.le,he]
 simp only [add_im,ofReal_im,mul_im,I_re,I_im,
   zero_mul,one_mul,zero_add] at hh
 change ‖iteratedDeriv n (Zg7 (Za4 (1:DirChar 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma Yy5 (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q),
     χ.IsPrimitive → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (Zg7 (Za4 χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= Ye0 n
 obtain ⟨D₁,hD₁,h₁⟩:= Yl9 n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1 ≤ ((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1 ≤ ((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0 ≤ (|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [Za4,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma Zm0 {q:ℕ} [NeZero q] (χ:DirChar q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (Zg7 (Za4 χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith
 exact (Zs4 χ (Zp2 χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma Yb7 {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma Xc8 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ => f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ => (t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma Yq0 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ => f (z+a*t)) =
     fun t:ℝ => a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero => ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ => z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((Yb7 (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def Zj3 (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma Zr9:Integrable Zj3:= by
 change Integrable (fun t:ℝ => (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma Zq1 {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*Zj3 t):Integrable g:= by
 exact (Zr9.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma Yg3 {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*Zj3 t) :
   ∫ t, ‖g t‖ ≤ M*(∫ t, Zj3 t):= by
 rw [←integral_const_mul]
 exact integral_mono (Zq1 hg hb).norm
   (Zr9.const_mul M) hb
lemma Xe9 {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ, Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t, ‖iteratedDeriv n g t‖) ≤ M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖ ≤ M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _ => hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖ ≤ _ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ) ≤ 2*Real.pi:= by linarith [Real.pi_gt_three]
 have hpow:|u|^n ≤ (2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 nlinarith [mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]
open Complex Real Set MeasureTheory Filter Topology
lemma Yy6 (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma Yv7 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*Zc7 ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:= Ys7 hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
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
lemma Zn1 {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma Yb8 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ, Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ => ∫ t:ℝ, ‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith
   have hd:Continuous (fun t:ℝ => ((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):= by fun_prop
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
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [Zn1 hy]
   exact (Zh3 hσ).norm.const_mul _
 refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
 simp_rw [Zn1 hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma Yn8 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ, if n=0 then 0 else a n*Zc7 ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= Yb8 hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact Yv7 hσ hy a n
def Yb9 (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma Yy7 {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ, if n=0 then 0 else a n*Zc7 ((n:ℝ)*(1/x)))=Yb9 a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),Zc7,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h => hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,Zc7,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma Xa6 {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=Yb9 a x:= by
 rw [Yn8 hσ (one_div_pos.mpr hx) a ha,Yy7 hx]
open Complex Real Set MeasureTheory Filter Topology
def Zh0 (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*Zc7 y-Zc7 y)
lemma Zq2 {s:ℂ} (hs:1<s.re) :
   HasMellin Zh0 s (1/((s-1)*s*(s+1))):= by
 have h₀:= Zk2 (s:=s) (by linarith)
 have h₁:= Zk2 (s:=s+(-1)) (by simp; linarith)
 have hshift:MellinConvergent (fun t:ℝ => (t:ℂ)^(-1:ℂ) • Zc7 t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul Zc7 s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ) • (1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*Zc7 t-Zc7 t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma Yc0 {y:ℝ} (hy:0<y) :
   ContinuousAt Zh0 y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Zl1 hy)
 apply ContinuousAt.mul _ (Zl1 hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ => (t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma Zn2 {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ => 1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
   · intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((Zh3 hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:= by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1):= one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma Yy8 {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ => 1/((s-1)*s*(s+1))) y=Zh0 y:= by
 have hm (t:ℝ):mellin Zh0 (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (Zq2 (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin Zh0) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact Zn2 hσ
 rw [←mellinInv_mellin_eq σ Zh0 hy
   (Zq2 (by simpa using hσ)).1 hf (Yc0 hy)]
 simp only [mellinInv,hm]
lemma Yy9 {x:ℝ} (hx:1≤x) :
   Zh0 (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [Zh0,Yh5 hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma Ya4 {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ => (y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ => -((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖ ≤ y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma Zr2 {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (Ya4 hy hf) (Ya4 hy hg),mul_add]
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
def Ze6 {q:ℕ} [NeZero q] (χ:DirChar q)
   (σ t:ℝ):ℂ:= Zg7 (Za4 χ) (σ+2*π*t*I)
lemma Zq3 {q:ℕ} [NeZero q] (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (Ze6 χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (Zg7 (Za4 χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Zm0
   simpa using hσ
 convert Xc8 h using 1
 ext t
 dsimp [Ze6]
 congr 1
 ring
lemma Zx2 {q:ℕ} [NeZero q] (χ:DirChar q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (Ze6 χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (Zg7 (Za4 χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (Zg7 (Za4 χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Zm0
   simpa using hσ
 have he:Ze6 χ σ=(fun t:ℝ => Zg7 (Za4 χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [Ze6]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (Yq0 h n) t
lemma Zv0 (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ t:ℝ, 1≤σ → σ≤2 →
       ‖iteratedDeriv n (Ze6 χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*Zj3 t:= by
 obtain ⟨D,hD,hb⟩:= Yy5 n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [Zx2 χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ)) ≤ Zj3 t:= by
   dsimp [Zj3]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*Zj3 t):= by gcongr
   _ = _:= by ring
lemma Zo4 {q:ℕ} [NeZero q] (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (Ze6 χ σ)):= by
 obtain ⟨D,hD,hb⟩:= Zv0 n
 exact Zq1
   ((Zq3 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma Ym0 (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (Zg7 (Za4 χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= Zv0 n
 let J:ℝ:= ∫ t, Zj3 t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith
 have hlog:0<realLog x:= log_posR hx
 have hi:= Zo4 χ hp hσ hσ2
 have hg:= Zq3 χ hσ
 have hb':(∫ t, ‖iteratedDeriv n (Ze6 χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   Yg3 (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= Xe9 hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (Ze6 χ σ) (realLog x)‖ ≤ _
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J ≤ |J|+1:= by linarith [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _ ≤ x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _ = _:= by ring
open Complex Real Set MeasureTheory Filter Topology
def Zf8 {q:ℕ} (χ:DirChar q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def Zi2 {q:ℕ} (χ:DirChar q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma Yp0 {q:ℕ} (χ:DirChar q):‖Zi2 χ‖≤1:= by
 unfold Zi2
 split_ifs <;> norm_num
lemma Xf0 {q:ℕ} (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (Zf8 χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma Yz0 {q:ℕ} [NeZero q] (χ:DirChar q) (n:ℕ) :
   ‖Zf8 χ n‖≤realLog n:= by
 rw [Zf8,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma Yz1 {q:ℕ} [NeZero q] (χ:DirChar q) {s:ℂ} (hs:1<s.re) :
   LSeries (Zf8 χ) s/(s*(s+1))=
     Zg7 (Za4 χ) s+Zi2 χ*(1/((s-1)*s*(s+1))):= by
 have he:= Yb1 χ hs
 change Zf1 χ s=LSeries (Zf8 χ) s-_ at he
 have hlog:Zg7 (Za4 χ) s=Zf1 χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 rw [hlog,he,Zi2]
 split_ifs <;> field_simp <;> ring
lemma Ye1 {q:ℕ} [NeZero q] (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (Zg7 (Za4 χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (Zo4 χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ => Ze6 χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ => Zg7 (Za4 χ) (σ+t*I)):= by
   ext t
   dsimp [Ze6]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma Yv8 {q:ℕ} [NeZero q] (χ:DirChar q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (Zg7 (Za4 χ)) (1/x)=
     Yb9 (Zf8 χ) x-Zi2 χ*Zh0 (1/x):= by
 have he:Yb9 (Zf8 χ) x=
     mellinInv σ (Zg7 (Za4 χ)) (1/x)+Zi2 χ*Zh0 (1/x):= by
   rw [←Xa6 hσ.le hx _ (Xf0 χ (by simpa using hσ))]
   calc
     _ = mellinInv σ (fun s => Zg7 (Za4 χ) s+
         Zi2 χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [Yz1 χ (by simpa using hσ)]
     _ = mellinInv σ (Zg7 (Za4 χ)) (1/x)+
         mellinInv σ (fun s => Zi2 χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       Zr2 (one_div_pos.mpr hx)
         (Ye1 χ hp hσ.le hσ2) ((Zn2 hσ).const_mul _)
     _ = _:= by rw [Yy6,Yy8 hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma Yq1 (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1<σ → σ≤2 → 1<x →
       ‖Yb9 (Zf8 χ) x-Zi2 χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= Ym0 n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= Yv8 χ hp hσ hσ2 (by linarith:0<x)
 rw [Yy9 hx.le] at he
 have he':Yb9 (Zf8 χ) x-Zi2 χ*(x:ℂ)/2=
     mellinInv σ (Zg7 (Za4 χ)) (1/x)+Zi2 χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith)
   constructor <;> linarith
 exact (mul_le_mul (Yp0 χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def Zj5 (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma Ys8 {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   Zj5 a (x+h)-Zj5 a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith)
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊ ∪ IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold Zj5
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊, a n)+
     ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma Ys9 {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n‖ ≤ (h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith)
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ) ∧ x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith [lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith)).mp h₂
   constructor <;> linarith
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ) ≤ h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith:0≤x+h)
   linarith
 calc
   _ ≤ ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _ = ((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp
   _ ≤ _:= mulRight_le hc (mul_nonneg hh hL)
lemma Xa7 {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖Zj5 a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖Zj5 a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= Zj5 a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= Ys8 (x:=x) hh.le a
   change Zj5 a (x+h)-Zj5 a x = _+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _ = ‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _ = ‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _ ≤ ‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _ ≤ (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= Ys9 hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h, mul_comm _ h, hd]
 exact hn
open Complex Real Set MeasureTheory Filter Topology
lemma Yg4 (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   Zj5 a x=(x:ℂ)*Yb9 a x:= by
 unfold Zj5 Yb9
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma Yv9 {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma Yt0 (a:ℝ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 1<x → 1≤realLog x →
       ‖Zj5 (Zf8 χ) x-Zi2 χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= Yq1 ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith
 have he:Zj5 (Zf8 χ) x-Zi2 χ*(x:ℂ)^2/2=
     (x:ℂ)*(Yb9 (Zf8 χ) x-Zi2 χ*(x:ℂ)/2):= by
   rw [Yg4 _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [Yv9 hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _ ≤ _:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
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
lemma Ym1 (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ, 0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:DirChar q), χ.IsPrimitive →
     ∀ x:ℝ, 2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖Za3 x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= Yt0 (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith
 have hx1:1<x:= by linarith
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith
 have ha:0<a:= by dsimp [a]; linarith
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith)).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith
 have hy:1<x+h:= by linarith
 have hy2:x+h≤2*x:= by linarith
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _ ≤ realLog (x^2):= log_le_log (by linarith) (by nlinarith)
     _ = _:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith
 let E (y:ℝ):= ‖Zj5 (Zf8 χ) y-Zi2 χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _ ≤ D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _ ≤ D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _ = _:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖Zf8 χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith:0≤x+h)).mp (memIocF.mp hn).2
   exact (Yz0 χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:Za3 x χ=
     (∑ n∈IocF 0 ⌊x⌋₊, Zf8 χ n)-Zi2 χ*(x:ℂ):= by
   classical
   simp only [Za3,Zf5,Zf8,Zi2]
   split_ifs <;> simp
 rw [heq]
 have hu:= Xa7 hx0.le hh0 (show 0≤2*L by positivity)
   (Zf8 χ) (Zi2 χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zi2 χ‖*h/2 at hu
 have hδ:‖Zi2 χ‖*h/2≤h:= by
   have:= mulRight_le (Yp0 χ) hh0.le
   linarith
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith
 have herr:(E (x+h)+E x)/h ≤ 15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _ ≤ (5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith
     _ ≤ (5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _ = (15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _ = 15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _ ≤ _:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _ = L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _ ≤ _:= mulRight_le hpower (by positivity)
       nlinarith [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith)) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _ = 4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _ ≤ _:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith)) (by positivity)
 calc
   _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖Zi2 χ‖*h/2:= hu
   _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _ = _:= by ring
lemma Xh4:Xa3:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= Ym1 A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop, 2≤x ∧ 1≤realLog x ∧ (realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     Zn9 (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma Xa8:Zs5 :=
 Zr1 Xh4
end LargePrimeGaps
end OAI

open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster

lemma Xj4 {x:ℝ} (hx:2 ≤ x) {q c:ℕ} (hc:c < q)
   (hcop:c.Coprime q) :
   |(∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = c), realLog p) -
       x/q.totient| ≤ (Zc1 x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n => n % q = c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = c)
 have hP:s.filter Nat.Prime = P:= by
   ext n
   simp only [s, P, mem_filter, mem_Ioc, mem_range]
   constructor
   · rintro ⟨⟨⟨_, hb⟩, hm⟩, hp⟩
     exact ⟨by omega, hp, hm⟩
   · rintro ⟨hb, hp, hm⟩
     exact ⟨⟨⟨hp.pos, by omega⟩, hm⟩, hp⟩
 have hsum:∑ n ∈ s.filter Nat.Prime, mangoldt n =
     ∑ p ∈ P, realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n ∈ s.filter (fun n => ¬ n.Prime), mangoldt n
 have hD:D ≤ 2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1, (mem_filter.mp hn).2⟩)
     (fun n _ _ => vonMangoldt_nonneg)
 have hD0:0 ≤ D:= sum_nonneg fun n _ => vonMangoldt_nonneg
 have hsplit:(∑ p ∈ P, realLog p)+D =
     Zg3 mangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|Zg3 mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (Zc1 x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r => if Nat.Coprime r q then
     NNReal.mk |Zg3 mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop, NNReal.coe_mk, Zc1] using NNReal.coe_le_coe.mpr h
 change |(∑ p ∈ P, realLog p)-x/q.totient| ≤ _
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1, hsup.2, hsplit, hD, hD0]

end PrimeCluster

namespace PrimeCluster
open Finset Real Filter
lemma Xh5 {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
   ∃ C:ℝ, 0≤C ∧ ∀ x:ℝ, 2≤x → x≤X → ∀ a:ℕ→ℕ,
     (∑ q ∈ Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q),
         log p-x/(totient q:ℝ)|) ≤ C*x/(log x)^A:= by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:= by linarith
 have l2:0<log 2:= log_pos (by norm_num)
 have lX:0<log X:= log_pos (by linarith)
 have T0:0≤T:= by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0<x:= by linarith
 have lx:0<log x:= log_pos (by linarith)
 have lp:= rpow_pos_of_pos lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= floor_mono (div_le_div₀ (sqrt_nonneg _)
   (sqrt_le_sqrt hxX) (rpow_pos_of_pos l2 B)
   (rpow_le_rpow l2.le (log_le_log (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q)).card ≤ ⌊X⌋₊+1 :=
   (card_filter_le _ _).trans (by simpa using add_le_add_rightN (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q),
       log p-x/(totient q:ℝ)| ≤ T:= by
   let S:= (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p%q=a q%q)
   have su:(∑ p ∈ S, log p) ≤ ((⌊X⌋₊:ℝ)+1)*X:= by
     calc _ ≤ ∑ p ∈ S, X:= by
            apply sum_le_sum; intro p hp
            have pp:= (mem_filter.mp hp).2.1
            have pn:= mem_range.mp (mem_filter.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (floor_le xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _ ≤ _:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p ∈ S, log p:= sum_nonneg (fun p hp =>
     log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast totient_pos.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p ∈ S, log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [abs_le]
   constructor <;> nlinarith [div_nonneg xp.le (by positivity:(0:ℝ)≤totient q),
     mul_nonneg (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q ∈ Icc 1 Q, |∑ p ∈ (range (⌊x⌋₊+1)).filter
     (fun p => p.Prime ∧ p%q=a q%q), log p-x/(totient q:ℝ)|) ≤ K*T:= by
   calc _ ≤ ∑ _q ∈ Icc 1 Q, T:= sum_le_sum each
        _ ≤ _:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _ ≤ K*T*(log X)^A:= mul_le_mul est (rpow_le_rpow lx.le (log_le_log xp hxX) hA.le) lp.le (by positivity)
      _ ≤ _:= le_mul_of_one_le_right (by positivity) (by linarith)

end PrimeCluster

namespace PrimeCluster

open OAI.LargePrimeGaps Finset Real Filter

lemma primeBV (hbv:Zs5) :
   ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ a:ℕ → ℕ,
     (∀ q, (a q).Coprime q) →
     (∑ q ∈ Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = a q % q),
         log p-x/q.totient|) ≤ C*x/(log x)^A:= by
 intro A hA
 obtain ⟨b, hb, M, hM, X, _, h⟩:= hbv A hA
 let B:= max b (A+1)
 let T:= max (max X (exp 1)) 3
 have hT:3 ≤ T:= le_max_right _ _
 obtain ⟨D, hD, small⟩:= Xh5 hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B, max D (M+2), ?_⟩
 intro x hx a ha
 have hx0:0 < x:= by linarith
 have hl:0 < log x:= log_pos (by linarith)
 by_cases hxT:x ≤ T
 · exact (small x hx hxT a).trans (by gcongr; exact le_max_left _ _)
 have hXT:X ≤ T:= (le_max_left _ _).trans (le_max_left _ _)
 have heT:exp 1 ≤ T:= (le_max_right _ _).trans (le_max_left _ _)
 have hl1:1 ≤ log x:= (le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:= ⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ) ≤ √x/log x^B:= floor_le (by positivity)
 have hB:log x^b ≤ log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
 have hBA:log x^(A+1) ≤ log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_right _ _)
 have hQ:Q ≤ ⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow, rpow_neg hl.le, ← div_eq_mul_inv]
   exact floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB)
 have herr:= h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at herr => rw [rpow_neg hl.le, ← div_eq_mul_inv]
 have hmain:(∑ q ∈ Icc 1 Q, (Zc1 x q:ℝ)) ≤ M*x/log x^A:= by
   refine le_trans ?_ herr
   exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _ => NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x) ≤ √x:= by
   have hq:= (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
   rw [rpow_add hl, rpow_one] at hBA
   exact (mulLeft_le hBA (cast_nonneg _)).trans hq
 have hprimepow:(Q:ℝ)*(2*√x*log x) ≤ 2*x/log x^A:= by
   apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
   nlinarith only [mulRight_le hQ' (sqrt_nonneg x), sq_sqrt hx0.le]
 calc
   _ ≤ ∑ q ∈ Icc 1 Q, ((Zc1 x q:ℝ)+2*√x*log x):= by
     apply sum_le_sum
     intro q hq
     exact Xj4 hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _ = (∑ q ∈ Icc 1 Q, (Zc1 x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _ ≤ M*x/log x^A+2*x/log x^A:= add_le_add hmain hprimepow
   _ ≤ _:= by rw [← add_div, ← add_mul]; gcongr; exact le_max_right _ _

end PrimeCluster

namespace PrimeCluster
open Erdos968 Filter
def Xa9:Prop :=
 ∀ r:ℕ, ∃ k:ℕ, ∀ (H:Finset ℕ) (M b:ℕ), k ≤ H.card → 0 < M →
   (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M*x+b+a) →
   ∀ N:ℕ, ∃ x, N < x ∧ r ≤ (H.filter fun a => (M*x+b+a).Prime).card

lemma Ye2 {k M b:ℕ} {H:Finset ℕ}
   (hcard:H.card = k) (hfac:∀ a ∈ H, k.factorial ∣ a)
   (hcop:∀ p, p.Prime → p ∣ M → ∀ a ∈ H, ¬ p ∣ b+a) :
   ∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M*x+b+a:= by
 classical
 intro p hp
 by_cases hM:p ∣ M
 · refine ⟨0, ?_⟩
   simpa using hcop p hp hM
 let:Fact p.Prime:= ⟨hp⟩
 have hM':(M:ZMod p) ≠ 0:= fun h => hM ((ZMod.natCast_eq_zero_iff M p).mp h)
 obtain ⟨r, hr⟩:∃ r:ZMod p, ∀ a ∈ H, r+(a:ZMod p) ≠ 0:= by
   by_cases hpk:p ≤ k
   · refine ⟨1, ?_⟩
     intro a ha
     have hd:= (Nat.dvd_factorial hp.pos hpk).trans (hfac a ha)
     rw [(ZMod.natCast_eq_zero_iff a p).mpr hd, add_zero]
     exact one_ne_zero
   · let T:Finset (ZMod p):= H.image (fun a:ℕ => -(a:ZMod p))
     have hT:T.card < Fintype.card (ZMod p):= by
       rw [ZMod.card p]
       exact Finset.card_image_le.trans_lt (hcard.symm ▸ Nat.lt_of_not_ge hpk)
     obtain ⟨r, hr⟩:∃ r:ZMod p, r ∉ T:= by
       by_contra h
       push Not at h
       have heq:T = univF:= Finset.eq_univ_of_forall h
       rw [heq, card_univ] at hT
       exact (lt_irrefl _ hT)
     refine ⟨r, fun a ha h => hr ?_⟩
     exact mem_imageF.mpr ⟨a, ha, (eq_neg_of_add_eq_zero_left h).symm⟩
 let t:ZMod p:= (M:ZMod p)⁻¹*(r-(b:ZMod p))
 refine ⟨t.val, ?_⟩
 intro a ha hd
 have hz:= (ZMod.natCast_eq_zero_iff _ p).mpr hd
 push_cast at hz
 rw [ZMod.natCast_zmod_val] at hz
 have heq:(M:ZMod p)*t+(b:ZMod p) = r:= by
   dsimp [t]
   rw [← mul_assoc, mul_inv_cancel₀ hM', one_mul, sub_add_cancel]
 rw [heq] at hz
 exact hr a ha hz

lemma Zz3 (hmay:Xa9) :
   ∃ B:ℕ, ∀ X:ℕ, ∃ m ≥ X,
     3 ≤ ((IccF m (m+B)).filter Nat.Prime).card:= by
 obtain ⟨k, hk⟩:= hmay 3
 let K:= k.factorial
 let H:Finset ℕ:= (rangeF k).image fun i => (i+1)*K
 have hK:0 < K:= Nat.factorial_pos k
 have hcard:H.card = k:= by
   dsimp [H]
   rw [Finset.card_image_of_injective]
   · exact card_range k
   · intro i j hij
     have hmul:= Nat.mul_right_cancel hK hij
     omega
 have hfac:∀ a ∈ H, k.factorial ∣ a:= by
   intro a ha
   dsimp [H] at ha
   obtain ⟨i, _, rfl⟩:= mem_imageF.mp ha
   exact dvd_mul_left K (i+1)
 have hcop:∀ p, p.Prime → p ∣ 1 → ∀ a ∈ H, ¬ p ∣ 1+a:= by
   intro p hp hp1
   have hle:= le_of_dvdN (by omega:0 < 1) hp1
   have hp2:= hp.two_le
   omega
 have admissible:∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ 1*x+1+a:= by
   simpa using Ye2 (M:= 1) (b:= 1) hcard hfac hcop
 refine ⟨k*K, ?_⟩
 intro X
 obtain ⟨x, hx, hthree⟩:= hk H 1 1 hcard.ge (by omega) admissible X
 let m:= x+1+K
 refine ⟨m, by omega, ?_⟩
 have hinj:Set.InjOn (fun a => x+1+a) (H.filter fun a => (1*x+1+a).Prime):= by
   intro a _ b _ hab
   exact Nat.add_left_cancel hab
 have hmap:∀ a ∈ H.filter (fun a => (1*x+1+a).Prime),
     x+1+a ∈ (IccF m (m+k*K)).filter Nat.Prime:= by
   intro a ha
   obtain ⟨haH, hpa⟩:= mem_filter.mp ha
   dsimp [H] at haH
   obtain ⟨i, hi, rfl⟩:= mem_imageF.mp haH
   have hik:i+1 ≤ k:= Nat.succ_le_of_lt (mem_rangeF.mp hi)
   have hlower:m ≤ x+1+(i+1)*K:= by
     dsimp [m]
     exact Nat.add_le_add_left (Nat.le_mul_of_pos_left K (Nat.succ_pos i)) _
   have hupper:x+1+(i+1)*K ≤ m+k*K:= by
     dsimp [m]
     have hle:(i+1)*K ≤ k*K:= Nat.mul_le_mul_right K hik
     omega
   refine mem_filter.mpr ⟨memIccF.mpr ⟨hlower, hupper⟩, ?_⟩
   simpa using hpa
 have hle:= Finset.card_le_card_of_injOn (fun a => x+1+a) hmap hinj
 exact hthree.trans hle

end PrimeCluster

namespace MaynardH2

open scoped BigOperators

lemma Xf5 (n:ℕ) :
   1+(n:ℝ)/2 ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((j+1:ℕ):ℝ):= by
 induction n with
 | zero => simp
 | succ n ih =>
   have hpow:2^(n+1) = 2^n+2^n:= by ring
   rw [hpow, Finset.sum_range_add]
   have htail:(1:ℝ)/2 ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
     have hterm:∀ j ∈ rangeF (2^n),
         (1:ℝ)/(2*(2^n:ℝ)) ≤ (1:ℝ)/((2^n+j+1:ℕ):ℝ):= by
       intro j hj
       have hjlt:j < 2^n:= mem_rangeF.mp hj
       have hpos:(0:ℝ) < ((2^n+j+1:ℕ):ℝ):= by positivity
       rw [one_div_le_one_div (by positivity) hpos]
       have hle:2^n+j+1 ≤ 2*2^n:= by omega
       exact_mod_cast hle
     calc (1:ℝ)/2
         = (2^n:ℝ)*((1:ℝ)/(2*(2^n:ℝ))):= by
             have hne:(2^n:ℝ) ≠ 0:= by positivity
             field_simp
       _ = ∑ _j ∈ rangeF (2^n), (1:ℝ)/(2*(2^n:ℝ)):= by simp [sum_const, nsmul_eq_mul]
       _ ≤ ∑ j ∈ rangeF (2^n), (1:ℝ)/((2^n+j+1:ℕ):ℝ) :=
             sum_le_sum hterm
   have hcast:((n+1:ℕ):ℝ) = (n:ℝ)+1:= by push_cast; ring
   rw [hcast]
   linarith

lemma Xc9 (B:ℕ) (hB:1 ≤ B) :
   1 ≤ ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ∧
   ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 ≤ 2-1/(B:ℝ):= by
 induction B with
 | zero => omega
 | succ n ih =>
   cases n with
   | zero =>
     norm_num
   | succ m =>
     have hm:1 ≤ m+1:= by omega
     obtain ⟨hlo, hhi⟩:= ih hm
     rw [sum_range_succ]
     constructor
     · have hnn:(0:ℝ) ≤ (1:ℝ)/((m+1+1:ℕ):ℝ)^2:= by positivity
       linarith
     · have hstep:(1:ℝ)/((m+1+1:ℕ):ℝ)^2 ≤
           1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ):= by
         have h1:(0:ℝ) < ((m+1:ℕ):ℝ):= by positivity
         have h2:(0:ℝ) < ((m+1+1:ℕ):ℝ):= by positivity
         have hdiff:1/((m+1:ℕ):ℝ)-1/((m+1+1:ℕ):ℝ) =
             1/(((m+1:ℕ):ℝ)*((m+1+1:ℕ):ℝ)):= by
           field_simp
           push_cast
           ring
         rw [hdiff, one_div_le_one_div (by positivity) (by positivity)]
         have hle:((m+1:ℕ):ℝ) ≤ ((m+1+1:ℕ):ℝ):= by exact_mod_cast le_succN (m+1)
         nlinarith
       linarith

lemma Zz4 {k L:ℕ} (hL:1 ≤ L) (m:Fin k)
   (w:Fin k → Fin L → ℝ) :
   ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
     ∏ i ∈ univF.erase m, w i (a i) =
   ∏ i ∈ univF.erase m, ∑ b:Fin L, w i b:= by
 let S:Finset (Fin k):= univF.erase m
 have hprod:∏ i ∈ S, ∑ b:Fin L, w i b =
     ∑ f ∈ (univF:Finset (Fin k → Fin L)).filter (fun f => f m = ⟨0, hL⟩),
       ∏ i ∈ S, w i (f i):= by
   rw [Finset.prod_sum]
   symm
   refine sum_nbij'
     (fun f => fun i _ => f i)
     (fun g => fun i => if hi:i ∈ S then g i hi else ⟨0, hL⟩)
     ?_ ?_ ?_ ?_ ?_
   · intro f _
     exact Finset.mem_pi.mpr (fun i _ => mem_univF (f i))
   · intro g _
     rw [mem_filter]
     exact ⟨mem_univF _, by simp [S]⟩
   · intro f hf
     rw [mem_filter] at hf
     funext i
     by_cases hi:i ∈ S
     · simp [hi]
     · have him:i = m:= by
         by_contra hne
         exact hi (mem_eraseF.mpr ⟨hne, mem_univF i⟩)
       subst him
       simp [hi, hf.2]
   · intro g _
     funext i hi
     simp [hi]
   · intro f _
     exact (Finset.prod_attach S (fun i => w i (f i))).symm
 exact hprod.symm

lemma Yn9 (M_target:ℝ) (B k L:ℕ)
   (hB4:4 ≤ B) (hkB:k = 4*B)
   (hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ))
   (hL_def:L = ceil (2*(k:ℝ) *
     ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
      (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B) :
   ∃ (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 have hB1:1 ≤ B:= by omega
 set S0:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2 with hS0_def
 set S1:ℝ:= ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ) with hS1_def
 have hS0_bounds:= Xc9 B hB1
 have hS0_ge:1 ≤ S0:= hS0_bounds.1
 have hS0_lt:S0 < 2:= by
   have hpos:(0:ℝ) < 1/(B:ℝ):= by positivity
   linarith [hS0_bounds.2]
 have hS1_gt16:16 < S1:= by
   have:0 ≤ max M_target 0:= le_max_right _ _
   linarith
 set mu:ℝ:= S1/S0 with hmu_def
 have hmu_gt8:8 < mu:= by
   rw [hmu_def, lt_div_iff₀ (by linarith)]
   linarith
 have hmu_ge1:1 ≤ mu:= by linarith
 have hk1:1 ≤ k:= by omega
 have hL_eq:L = ceil (2*(k:ℝ)*mu)+B:= hL_def
 have hL_ge_2kmu:2*(k:ℝ)*mu ≤ ((L-B:ℕ):ℝ):= by
   have hsub:L-B = ceil (2*(k:ℝ)*mu):= by omega
   rw [hsub]
   exact le_ceil _
 have hL_gt_k:k < L:= by
   have h1:(k:ℝ) < 2*(k:ℝ)*mu:= by
     have hkpos:(0:ℝ) < (k:ℝ):= by positivity
     nlinarith
   have h2:2*(k:ℝ)*mu ≤ (L:ℝ):= by
     calc 2*(k:ℝ)*mu ≤ (ceil (2*(k:ℝ)*mu):ℝ):= le_ceil _
       _ ≤ (L:ℝ):= by
         have hle:ceil (2*(k:ℝ)*mu) ≤ L:= by omega
         exact_mod_cast hle
   exact_mod_cast lt_of_lt_of_le h1 h2
 have hL1:1 ≤ L:= by omega
 have hBL:B ≤ L:= by omega
 have hL_le:(L:ℝ) ≤ 4*(k:ℝ)*mu:= by
   have hceil:(ceil (2*(k:ℝ)*mu):ℝ) < 2*(k:ℝ)*mu+1 :=
     Nat.ceil_lt_add_one (by positivity)
   have hLcast:(L:ℝ) = (ceil (2*(k:ℝ)*mu):ℝ)+(B:ℝ):= by rw [hL_eq]; push_cast; ring
   have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
   have hBpos:(4:ℝ) ≤ (B:ℝ):= by exact_mod_cast hB4
   nlinarith
 let g:Fin L → ℝ:= fun a => if a.val < B then (1:ℝ)/((a.val+1:ℕ):ℝ) else 0
 have hg_nonneg:∀ a, 0 ≤ g a:= by
   intro a; dsimp [g]; split_ifs <;> positivity
 have hg_sum_sq:∑ b:Fin L, (g b)^2 = S0:= by
   calc ∑ b:Fin L, (g b)^2
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ)^2 else 0:= by
           rw [Fin.sum_univ_eq_sum_range (fun j => (if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0)^2) L]
           refine sum_congr rfl (fun j _ => ?_)
           split_ifs <;> ring
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ)^2:= by rw [sum_filter]
     _ = S0:= by rw [hS0_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_sum:∑ b:Fin L, g b = S1:= by
   calc ∑ b:Fin L, g b
       = ∑ j ∈ rangeF L, if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0 :=
           Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ)/((j+1:ℕ):ℝ) else 0) L
     _ = ∑ j ∈ (rangeF L).filter (· < B), (1:ℝ)/((j+1:ℕ):ℝ):= by rw [sum_filter]
     _ = S1:= by rw [hS1_def]; congr 1; ext j; simp only [mem_filter, mem_rangeF]; omega
 have hg_mean:∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = S1:= by
   have h1:∀ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2 = g b:= by
     intro b; dsimp [g]; split_ifs
     · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
       field_simp
     · ring
   simp_rw [h1]
   exact hg_sum
 have hS0_ne:S0 ≠ 0:= by linarith
 have hS1_eq_mu_S0:S1 = mu*S0:= by rw [hmu_def, div_mul_cancel₀ _ hS0_ne]
 have hg_centered:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 = 0:= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) -
       mu*(∑ b:Fin L, (g b)^2):= by
     rw [mul_sum, ← sum_sub_distrib]
     refine sum_congr rfl (fun b _ => by ring)
   rw [h1, hg_mean, hg_sum_sq, hS1_eq_mu_S0]
   ring
 have hg_var:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 ≤ (B:ℝ):= by
   have h1:∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 =
       (∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2) -
       2*mu*(∑ b:Fin L, ((b.val+1:ℕ):ℝ)*(g b)^2) +
       mu^2*(∑ b:Fin L, (g b)^2):= by
     simp_rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
     refine sum_congr rfl (fun b _ => by ring)
   have hsq:∑ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 = (B:ℝ):= by
     have hterm:∀ b:Fin L, ((b.val+1:ℕ):ℝ)^2*(g b)^2 =
         if b.val < B then (1:ℝ) else 0:= by
       intro b; dsimp [g]; split_ifs
       · have hne:((b.val+1:ℕ):ℝ) ≠ 0:= by positivity
         field_simp
       · ring
     simp_rw [hterm]
     rw [Fin.sum_univ_eq_sum_range (fun j => if j < B then (1:ℝ) else 0) L]
     rw [← sum_filter]
     have heq:(rangeF L).filter (· < B) = rangeF B:= by
       ext j; simp only [mem_filter, mem_rangeF]; omega
     rw [heq]
     rw [sum_const, card_range, nsmul_eq_mul, mul_one]
   rw [h1, hsq, hg_mean, hg_sum_sq, hS1_eq_mu_S0]
   have hnn:0 ≤ mu^2*S0:= mul_nonneg (sq_nonneg _) (by linarith)
   linarith
 let c:(Fin k → Fin L) → ℝ:= fun a =>
   if ∑ i:Fin k, ((a i).val+1) ≤ L then ∏ i:Fin k, g (a i) else 0
 refine ⟨hk1, hL1, c, ?_, ?_, ?_, ?_⟩
 · intro a; dsimp [c]; split_ifs
   · exact prod_nonneg (fun i _ => hg_nonneg (a i))
   · linarith
 · intro a hgt
   dsimp [c]
   rw [if_neg (not_le.mpr hgt)]
 · let a0:Fin k → Fin L:= fun _ => ⟨0, hL1⟩
   have ha0:c a0 = 1:= by
     dsimp [c, a0]
     have hsum:∑ _i:Fin k, (0+1) = k:= by simp
     rw [hsum, if_pos (by omega)]
     refine Finset.prod_eq_one (fun i _ => ?_)
     dsimp [g]; rw [if_pos (by omega)]; norm_num
   have hge:(c a0)^2 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
     Finset.single_le_sum (f:= fun a => (c a)^2) (fun a _ => sq_nonneg _) (mem_univF a0)
   rw [ha0] at hge
   linarith
 · have hI_le:∑ a:Fin k → Fin L, (c a)^2 ≤ S0^k:= by
     calc ∑ a:Fin k → Fin L, (c a)^2
         ≤ ∑ a:Fin k → Fin L, ∏ i:Fin k, (g (a i))^2:= by
             refine sum_le_sum (fun a _ => ?_)
             dsimp [c]; split_ifs
             · rw [prod_pow]
             · rw [zero_pow (by norm_num:2 ≠ 0)]
               exact prod_nonneg (fun i _ => sq_nonneg _)
       _ = ∏ _i:Fin k, ∑ b:Fin L, (g b)^2:= by rw [prod_sumT]
       _ = S0^k:= by simp [hg_sum_sq]
   have hJm_ge:∀ m:Fin k,
       (1/2:ℝ)*S1^2*S0^(k-1) ≤
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
         (∑ b:Fin L, c (update a m b))^2:= by
     intro m
     let Um:Finset (Fin k → Fin L) :=
       (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩)
     let Sm:Finset (Fin k):= univF.erase m
     have hSm_card:Sm.card = k-1:= by simp [Sm]
     let W:(Fin k → Fin L) → ℝ:= fun a => ∏ i ∈ Sm, (g (a i))^2
     have hW_nonneg:∀ a, 0 ≤ W a:= fun a => prod_nonneg (fun i _ => sq_nonneg _)
     have hW_sum:∑ a ∈ Um, W a = S0^(k-1):= by
       calc ∑ a ∈ Um, W a
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= Zz4 hL1 m (fun _ b => (g b)^2)
         _ = S0^(k-1):= by simp [hg_sum_sq, hSm_card]
     let Y:(Fin k → Fin L) → ℕ:= fun a => ∑ i ∈ Sm, ((a i).val+1)
     have hgood:∀ a ∈ Um, Y a ≤ L-B →
         (∑ b:Fin L, c (update a m b))^2 = S1^2*W a:= by
       intro a _ hYa
       have hterm:∀ b:Fin L, c (update a m b) =
           g b*∏ i ∈ Sm, g (a i):= by
         intro b
         by_cases hb:b.val < B
         · have hsum_le:∑ i:Fin k, ((update a m b i).val+1) ≤ L:= by
             rw [← Finset.add_sum_erase _ _ (mem_univF m)]
             have heq:∑ i ∈ Sm, ((update a m b i).val+1) = Y a:= by
               refine sum_congr rfl (fun i hi => ?_)
               have hne:i ≠ m:= (mem_eraseF.mp hi).1
               simp [update_of_ne hne]
             simp only [Function.update_self]
             rw [heq]
             omega
           dsimp [c]
           rw [if_pos hsum_le, ← mul_prod_erase _ _ (mem_univF m)]
           simp only [Function.update_self]
           congr 1
           refine prod_congr rfl (fun i hi => ?_)
           have hne:i ≠ m:= (mem_eraseF.mp hi).1
           simp [update_of_ne hne]
         · have hgb:g b = 0:= by dsimp [g]; rw [if_neg hb]
           rw [hgb, zero_mul]
           dsimp [c]
           split_ifs with hle
           · rw [← mul_prod_erase _ _ (mem_univF m)]
             simp [Function.update_self, hgb]
           · rfl
       simp_rw [hterm]
       rw [← sum_mul, hg_sum, mul_pow, ← prod_pow]
     have hJm_good:S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a ≤
         ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= by
       rw [mul_sum]
       calc ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), S1^2*W a
           = ∑ a ∈ Um.filter (fun a => Y a ≤ L-B),
               (∑ b:Fin L, c (update a m b))^2:= by
             refine sum_congr rfl (fun a ha => ?_)
             rw [mem_filter] at ha
             exact (hgood a ha.1 ha.2).symm
         _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2 :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
               (fun _ _ _ => sq_nonneg _)
     have hvar_sum:∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a ≤
         (k:ℝ)*(B:ℝ)*S0^(k-1):= by
       have hY_rewrite:∀ a, (Y a:ℝ)-((k-1:ℕ):ℝ)*mu =
           ∑ i ∈ Sm, ((((a i).val+1:ℕ):ℝ)-mu):= by
         intro a
         dsimp [Y]
         rw [Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hSm_card]
       simp_rw [hY_rewrite, sq, Finset.sum_mul_sum, sum_mul]
       rw [sum_comm]
       have hinner:∀ i ∈ Sm,
           ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a ≤
           (B:ℝ)*S0^(k-2):= by
         intro i hi
         rw [sum_comm]
         have hpair:∀ j ∈ Sm,
             ∑ a ∈ Um,
               ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
             if j = i then
               (∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2)*S0^(k-2)
             else 0:= by
           intro j hj
           by_cases hji:j = i
           · subst j
             rw [if_pos rfl]
             let w:Fin k → Fin L → ℝ:= fun r b =>
               if r = i then (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2 else (g b)^2
             have hrew:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a i).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r => (g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r => w r (a r)) hi]
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)^2*(g (a i))^2:= by simp [w]
               have h2:∏ r ∈ Sm.erase i, w r (a r) = ∏ r ∈ Sm.erase i, (g (a r))^2:= by
                 refine prod_congr rfl (fun r hr => ?_)
                 have hne:r ≠ i:= (mem_eraseF.mp hr).1
                 simp [w, hne]
               rw [h1, h2]; ring
             simp_rw [hrew]
             rw [Zz4 hL1 m w]
             rw [← mul_prod_erase Sm _ hi]
             have h1:∑ b:Fin L, w i b =
                 ∑ b:Fin L, (((b.val+1:ℕ):ℝ)-mu)^2*(g b)^2:= by
               simp only [w, ↓reduceIte]
             have h2:∏ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0^(k-2):= by
               have heq:∀ r ∈ Sm.erase i, ∑ b:Fin L, w r b = S0:= by
                 intro r hr
                 have hne:r ≠ i:= (mem_eraseF.mp hr).1
                 simp only [w, hne, ↓reduceIte, hg_sum_sq]
               rw [prod_congr rfl heq, prod_const]
               have hcard2:(Sm.erase i).card = k-2:= by rw [Finset.card_erase_of_mem hi, hSm_card]; omega
               rw [hcard2]
             rw [h1, h2]
           · rw [if_neg hji]
             let w:Fin k → Fin L → ℝ:= fun r b =>
               if r = i ∨ r = j then (((b.val+1:ℕ):ℝ)-mu)*(g b)^2 else (g b)^2
             have hrew:∀ a,
                 ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a =
                 ∏ r ∈ Sm, w r (a r):= by
               intro a
               dsimp [W]
               rw [← mul_prod_erase Sm (fun r => (g (a r))^2) hi]
               rw [← mul_prod_erase Sm (fun r => w r (a r)) hi]
               have hj':j ∈ Sm.erase i:= mem_eraseF.mpr ⟨hji, hj⟩
               rw [← mul_prod_erase (Sm.erase i) (fun r => (g (a r))^2) hj']
               rw [← mul_prod_erase (Sm.erase i) (fun r => w r (a r)) hj']
               have h1:w i (a i) = ((((a i).val+1:ℕ):ℝ)-mu)*(g (a i))^2:= by simp [w]
               have h2:w j (a j) = ((((a j).val+1:ℕ):ℝ)-mu)*(g (a j))^2:= by simp [w]
               have h3:∏ r ∈ (Sm.erase i).erase j, w r (a r) =
                   ∏ r ∈ (Sm.erase i).erase j, (g (a r))^2:= by
                 refine prod_congr rfl (fun r hr => ?_)
                 have hnej:r ≠ j:= (mem_eraseF.mp hr).1
                 have hnei:r ≠ i:= (mem_eraseF.mp (mem_eraseF.mp hr).2).1
                 simp [w, hnei, hnej]
               rw [h1, h2, h3]; ring
             simp_rw [hrew]
             rw [Zz4 hL1 m w]
             refine prod_eq_zero hi ?_
             simp only [w, true_or, ↓reduceIte]
             exact hg_centered
         rw [sum_congr rfl hpair]
         simp only [Finset.sum_ite_eq', hi, ↓reduceIte]
         exact mulRight_le hg_var (pow_nonneg (by linarith) _)
       calc ∑ i ∈ Sm, ∑ a ∈ Um, ∑ j ∈ Sm,
             ((((a i).val+1:ℕ):ℝ)-mu)*((((a j).val+1:ℕ):ℝ)-mu)*W a
           ≤ ∑ _i ∈ Sm, (B:ℝ)*S0^(k-2):= sum_le_sum hinner
         _ = ((k-1:ℕ):ℝ)*((B:ℝ)*S0^(k-2)):= by rw [sum_const, hSm_card, nsmul_eq_mul]
         _ ≤ (k:ℝ)*((B:ℝ)*S0^(k-1)):= by
             have hk_le:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
             have hpow_le:S0^(k-2) ≤ S0^(k-1) :=
               pow_le_pow_right₀ hS0_ge (by omega)
             have hBnn:(0:ℝ) ≤ (B:ℝ):= cast_nonneg B
             have hpnn:0 ≤ S0^(k-2):= pow_nonneg (by linarith) (k-2)
             exact mul_le_mul hk_le (mulLeft_le hpow_le hBnn)
               (mul_nonneg hBnn hpnn) (cast_nonneg k)
         _ = (k:ℝ)*(B:ℝ)*S0^(k-1):= by ring
     have hbad:∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤ (1/2:ℝ)*S0^(k-1):= by
       have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
       have hBpos:(0:ℝ) < (B:ℝ):= cast_posN.mpr hB1
       have hkmu_pos:0 < (k:ℝ)*mu:= mul_pos hkpos (by linarith)
       have hmarkov:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
         rw [mul_sum]
         calc ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), ((k:ℝ)*mu)^2*W a
             ≤ ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B),
                 ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a:= by
               refine sum_le_sum (fun a ha => ?_)
               rw [mem_filter] at ha
               have hYgt:((L-B:ℕ):ℝ) < (Y a:ℝ):= by exact_mod_cast not_le.mp ha.2
               have hdiff:(k:ℝ)*mu ≤ (Y a:ℝ)-((k-1:ℕ):ℝ)*mu:= by
                 have hksub:((k-1:ℕ):ℝ) ≤ (k:ℝ):= by exact_mod_cast sub_leN k 1
                 have hmul:((k-1:ℕ):ℝ)*mu ≤ (k:ℝ)*mu :=
                   mulRight_le hksub (by linarith)
                 linarith
               have hsq:((k:ℝ)*mu)^2 ≤ ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2:= by
                 rw [sq, sq]
                 exact mul_self_le_mul_self (le_of_lt hkmu_pos) hdiff
               exact mulRight_le hsq (hW_nonneg a)
           _ ≤ ∑ a ∈ Um, ((Y a:ℝ)-((k-1:ℕ):ℝ)*mu)^2*W a :=
               sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
                 (fun a _ _ => mul_nonneg (sq_nonneg _) (hW_nonneg a))
       have hcomb:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           (k:ℝ)*(B:ℝ)*S0^(k-1):= hmarkov.trans hvar_sum
       have hkB_r:(k:ℝ) = 4*(B:ℝ):= by rw [hkB]; push_cast; ring
       have hden:(0:ℝ) < ((k:ℝ)*mu)^2:= sq_pos_of_pos hkmu_pos
       have hle1:(k:ℝ)*(B:ℝ) ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
         have hmu2:1 ≤ mu^2:= by rw [sq]; exact one_le_mul_of_one_le_of_one_le hmu_ge1 hmu_ge1
         have hk2:(k:ℝ)*(B:ℝ) = (1/4:ℝ)*(k:ℝ)^2:= by rw [hkB_r]; ring
         have h1:(1/4:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*(k:ℝ)^2:= by
           have:= sq_nonneg (k:ℝ); linarith
         have h2:(1/2:ℝ)*(k:ℝ)^2 ≤ (1/2:ℝ)*((k:ℝ)*mu)^2:= by
           rw [mul_pow]
           have h3:(k:ℝ)^2*1 ≤ (k:ℝ)^2*mu^2 :=
             mulLeft_le hmu2 (sq_nonneg _)
           linarith
         linarith
       have hcomb2:((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a ≤
           ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by
         calc ((k:ℝ)*mu)^2*∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a
             ≤ (k:ℝ)*(B:ℝ)*S0^(k-1):= hcomb
           _ ≤ (1/2:ℝ)*((k:ℝ)*mu)^2*S0^(k-1) :=
               mulRight_le hle1 (pow_nonneg (by linarith) _)
           _ = ((k:ℝ)*mu)^2*((1/2:ℝ)*S0^(k-1)):= by ring
       exact le_of_mul_le_mul_left hcomb2 hden
     have hsplit:∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a +
         ∑ a ∈ Um.filter (fun a => ¬ Y a ≤ L-B), W a = S0^(k-1):= by
       rw [Finset.sum_filter_add_sum_filter_not, hW_sum]
     have hgood_ge:(1/2:ℝ)*S0^(k-1) ≤
         ∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a:= by linarith
     calc (1/2:ℝ)*S1^2*S0^(k-1)
         = S1^2*((1/2:ℝ)*S0^(k-1)):= by ring
       _ ≤ S1^2*∑ a ∈ Um.filter (fun a => Y a ≤ L-B), W a :=
           mulLeft_le hgood_ge (sq_nonneg S1)
       _ ≤ ∑ a ∈ Um, (∑ b:Fin L, c (update a m b))^2:= hJm_good
   have hsum_Jm:(k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)) ≤
       ∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
     calc (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))
         = ∑ _m:Fin k, ((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
       _ ≤ _:= sum_le_sum (fun m _ => hJm_ge m)
   have hS0_pow:S0^k = S0*S0^(k-1):= by
     conv_lhs => rw [show k = (k-1)+1 by omega, pow_succ, mul_comm]
   have hLHS:M_target*(∑ a:Fin k → Fin L, (c a)^2) ≤ (max M_target 0)*S0^k:= by
     have hInn:0 ≤ ∑ a:Fin k → Fin L, (c a)^2 :=
       sum_nonneg (fun a _ => sq_nonneg _)
     calc M_target*(∑ a:Fin k → Fin L, (c a)^2)
         ≤ (max M_target 0)*(∑ a:Fin k → Fin L, (c a)^2) :=
           mulRight_le (le_max_left _ _) hInn
       _ ≤ (max M_target 0)*S0^k :=
           mulLeft_le hI_le (le_max_right _ _)
   have hmid:(max M_target 0)*S0^k <
       (1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))):= by
     have hLpos:(0:ℝ) < (L:ℝ):= cast_posN.mpr hL1
     rw [one_div_mul_eq_div, lt_div_iff₀' hLpos]
     have hS0pos:0 < S0^(k-1):= pow_pos (by linarith) (k-1)
     have hkpos:(0:ℝ) < (k:ℝ):= cast_posN.mpr hk1
     have hfac:0 < (k:ℝ)*mu*S0*S0^(k-1) :=
       mul_pos (mul_pos (mul_pos hkpos (by linarith)) (by linarith)) hS0pos
     have hkey:(L:ℝ)*((max M_target 0)*S0^k) <
         (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by
       calc (L:ℝ)*((max M_target 0)*S0^k)
           ≤ (4*(k:ℝ)*mu)*((max M_target 0)*S0^k) :=
             mulRight_le hL_le
               (mul_nonneg (le_max_right _ _) (pow_nonneg (by linarith) k))
         _ = ((k:ℝ)*mu*S0*S0^(k-1))*(4*max M_target 0):= by rw [hS0_pow]; ring
         _ < ((k:ℝ)*mu*S0*S0^(k-1))*((1/2:ℝ)*S1) :=
             mul_lt_mul_of_pos_left (by linarith) hfac
         _ = (k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1)):= by rw [hS1_eq_mu_S0]; ring
     exact hkey
   have hRHS:(1/(L:ℝ))*((k:ℝ)*((1/2:ℝ)*S1^2*S0^(k-1))) ≤
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL1⟩),
           (∑ b:Fin L, c (update a m b))^2 :=
     mulLeft_le hsum_Jm (one_div_nonneg.mpr (cast_nonneg L))
   linarith

lemma Xb0 (M_target:ℝ) :
   ∃ (k L:ℕ) (_:1 ≤ k) (hL:1 ≤ L) (c:(Fin k → Fin L) → ℝ),
     (∀ a, 0 ≤ c a) ∧
     (∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0) ∧
     0 < ∑ a:Fin k → Fin L, (c a)^2 ∧
     M_target*(∑ a:Fin k → Fin L, (c a)^2) <
       (1/(L:ℝ))*∑ m:Fin k,
         ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
           (∑ b:Fin L, c (update a m b))^2:= by
 let n:ℕ:= max 2 (ceil (16*max M_target 0+32))
 let B:ℕ:= 2^n
 have hn2:2 ≤ n:= le_max_left _ _
 have hB4:4 ≤ B:= by
   calc 4 = 2^2:= by norm_num
     _ ≤ 2^n:= Nat.pow_le_pow_right (by norm_num) hn2
 have hS1_gt:8*max M_target 0+16 < ∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ):= by
   have h1:= Xf5 n
   have h2:16*max M_target 0+32 ≤ (n:ℝ):= by
     calc 16*max M_target 0+32
         ≤ (ceil (16*max M_target 0+32):ℝ):= le_ceil _
       _ ≤ (n:ℝ):= by exact_mod_cast le_max_right 2 _
   linarith
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1, hL1, c, hc⟩:= Yn9 M_target B k L hB4 rfl hS1_gt rfl
 exact ⟨k, L, hk1, hL1, c, hc⟩

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

def recip:ArithmeticFunction ℝ :=
 ⟨fun n => (n:ℝ)⁻¹, by simp⟩

lemma Xi6 (a b:ℕ) :
   recip (a*b) = recip a*recip b:= by
 change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul, mul_inv]

lemma Xj5:recip.IsMultiplicative :=
 ⟨by simp [recip], fun {_ _} _ => Xi6 _ _⟩

lemma Yq2 (f g:ArithmeticFunction ℝ) :
   (f*g).pmul recip = f.pmul recip*g.pmul recip:= by
 ext n
 simp only [pmul_apply, mul_apply, sum_mul]
 refine sum_congr rfl (fun x hx => ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1, Xi6]
 ring

def Ze2 (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0, by simp⟩

lemma Yj2 (W:ℕ):(Ze2 W).IsMultiplicative:= by
 classical
 refine ⟨by simp [Ze2], ?_⟩
 intro a b hab
 change (if Squarefree (a*b) ∧ (a*b).Coprime W
     then (↑(a*b).totient:ℝ)⁻¹ else 0) =
   (if Squarefree a ∧ a.Coprime W then (↑a.totient:ℝ)⁻¹ else 0) *
   (if Squarefree b ∧ b.Coprime W then (↑b.totient:ℝ)⁻¹ else 0)
 have hc:(Squarefree (a*b) ∧ (a*b).Coprime W) ↔
     (Squarefree a ∧ a.Coprime W) ∧ (Squarefree b ∧ b.Coprime W):= by
   rw [Nat.squarefree_mul hab, Nat.coprime_mul_iff_left]
   tauto
 rw [Nat.totient_mul hab, cast_mul, mul_inv]
 by_cases ha:Squarefree a ∧ a.Coprime W
 · by_cases hb:Squarefree b ∧ b.Coprime W
   · rw [if_pos (hc.mpr ⟨ha, hb⟩), if_pos ha, if_pos hb]
   · rw [if_neg (fun h => hb (hc.mp h).2), if_pos ha, if_neg hb, mul_zero]
 · rw [if_neg (fun h => ha (hc.mp h).1), if_neg ha, zero_mul]

def phiCorr (W:ℕ):ArithmeticFunction ℝ :=
 ((μ:ArithmeticFunction ℝ).pmul recip)*Ze2 W

lemma Yh6 (W:ℕ):(phiCorr W).IsMultiplicative :=
 (isMultiplicative_moebius.intCast.pmul Xj5).mul (Yj2 W)

lemma Yz2 (W:ℕ) :
   phiCorr W*recip = Ze2 W:= by
 have hzeta:(ζ:ArithmeticFunction ℝ).pmul recip = recip:= zeta_pmul _
 have hone:(1:ArithmeticFunction ℝ).pmul recip = 1:= by
   ext n
   rw [pmul_apply]
   by_cases hn:n = 1 <;> simp [hn, one_apply, recip]
 have hinv:(μ:ArithmeticFunction ℝ).pmul recip*recip = 1:= by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul recip*(ζ:ArithmeticFunction ℝ).pmul recip:= by rw [hzeta]
     _ = 1:= by rw [← Yq2, coe_moebius_mul_coe_zeta, hone]
 rw [phiCorr, mul_right_comm, hinv, one_mul]

lemma Yg5 (f g:ArithmeticFunction ℝ) {p:ℕ}
   (hp:p.Prime) (k:ℕ)
   (hf₁:f 1 = 1) (hf:∀ j:ℕ, 2 ≤ j → f (p^j) = 0) :
   (f*g) (p^(k+1)) = g (p^(k+1))+f p*g (p^k):= by
 rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => f a*g b), Nat.sum_divisors_prime_pow hp,
   Finset.sum_range_succ', Finset.sum_range_succ']
 simp only [pow_zero, hf₁, one_mul, Nat.div_one, zero_add]
 have hzero:∑ j ∈ rangeF k, f (p^(j+1+1))*g (p^(k+1)/p^(j+1+1)) = 0:= by
   exact sum_eq_zero (fun j _ => by rw [hf _ (by omega), zero_mul])
 rw [hzero, zero_add, pow_one, pow_succ, Nat.mul_div_cancel _ hp.pos]
 ac_rfl

lemma Zm6 (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   phiCorr W (p^(k+1)) =
     Ze2 W (p^(k+1))-recip p*Ze2 W (p^k):= by
 unfold phiCorr
 rw [Yg5 _ _ hp k]
 · rw [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
   ring
 · rw [pmul_apply]
   simp [recip]
 · intro j hj
   rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
     Int.cast_zero, zero_mul]

lemma Xh6 (W:ℕ):Ze2 W 1 = 1 :=
 (Yj2 W).1

lemma Ye3 (W:ℕ) {p:ℕ} (hp:p.Prime) :
   Ze2 W p = if p ∣ W then 0 else ((p:ℝ)-1)⁻¹:= by
 classical
 unfold Ze2
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0) = _
 rw [Nat.totient_prime hp, cast_subN hp.one_le, cast_one]
 by_cases h:p ∣ W
 · simp only [if_pos h, if_neg (fun hc:Squarefree p ∧ p.Coprime W =>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h, if_pos ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]

lemma Zr3 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2 ≤ k) :
   Ze2 W (p^k) = 0:= by
 have hsf:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h => by omega
 simp [Ze2, hsf]

lemma Yo0 (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W p =
     if p ∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= Zm6 W hp 0
 simp only [pow_zero, zero_add, pow_one] at h
 rw [h, Xh6, mul_one, Ye3 W hp]
 change (if p ∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p ∣ W
 · simp [hd]
 · rw [if_neg hd, if_neg hd]
   have hp':(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
   have ha:(p:ℝ) ≠ 0:= by linarith
   have hb:(p:ℝ)-1 ≠ 0:= by linarith
   field_simp
   ring

lemma Zz5 (W:ℕ) {p:ℕ} (hp:p.Prime) :
   phiCorr W (p^2) =
     if p ∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 rw [show (2:ℕ) = 1+1 by rfl, Zm6 W hp,
   Zr3 W hp (by decide), pow_one, Ye3 W hp]
 change 0-(p:ℝ)⁻¹*(if p ∣ W then 0 else ((p:ℝ)-1)⁻¹) = _
 by_cases hd:p ∣ W <;> simp [hd, mul_comm]

lemma Zp0 (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3 ≤ k):phiCorr W (p^k) = 0:= by
 obtain ⟨j, rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega:k ≠ 0)
 rw [Zm6 W hp, Zr3 W hp (by omega),
   Zr3 W hp (by omega), mul_zero, sub_zero]

lemma Zl2 {f:ℕ → ℝ} {p:ℕ}
   (hf:∀ k, 3 ≤ k → f (p^k) = 0) :
   Summable (fun k:ℕ => f (p^k)) ∧
   (∑' k:ℕ, f (p^k)) = f 1+f p+f (p^2):= by
 have hzero:∀ k ∉ rangeF 3, f (p^k) = 0 :=
   fun k hk => hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
 rw [tsum_eq_sum hzero]
 simp [sum_range_succ]

lemma Yh7 (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, phiCorr W (p^k)) =
     if p ∣ W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(Zl2 (fun _ hk => Zp0 W hp hk)).2,
   (Yh6 W).1, Yo0 W hp, Zz5 W hp]
 by_cases hd:p ∣ W <;> simp [hd, sub_eq_add_neg]

lemma Ym2 {f:ℕ → ℝ} (hf₀:f 0 = 0) (hf₁:f 1 = 1)
   (hf:∀ n, 0 ≤ f n) (hmul:∀ {m n}, m.Coprime n → f (m*n) = f m*f n)
   {b:ℕ → ℝ} (hb:∀ n, 0 ≤ b n) (hbs:Summable b)
   (hs:∀ p:ℕ, p.Prime → Summable (fun k:ℕ => f (p^k)))
   (hle:∀ p:ℕ, p.Prime → (∑' k:ℕ, f (p^k)) ≤ 1+b p) :
   Summable f:= by
 classical
 refine summable_of_sum_range_le hf (c:= Real.exp (∑' p, b p)) fun N => ?_
 obtain ⟨hsm, hsum⟩:= EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
   hf₁ (fun {m n} h => hmul h) (fun {p} hp => by simpa only [norm_eq_absR, abs_of_nonneg (hf _)] using hs p hp) N
 have hsub:Summable (fun n:N.smoothNumbers => f n):= hsm.of_norm
 let S:= (rangeF N).erase 0
 let e:{n // n ∈ S} ↪ N.smoothNumbers :=
   ⟨fun n => ⟨n, Nat.mem_smoothNumbers_of_lt
     (pos_of_ne_zeroN (mem_eraseF.mp n.2).1)
     (mem_rangeF.mp (Finset.mem_of_mem_erase n.2))⟩,
     fun _ _ h => Subtype.ext (congrArg (fun z:N.smoothNumbers => (z:ℕ)) h)⟩
 have hS:∑ n ∈ S, f n = ∑ n ∈ S.attach.map e, f n:= by
   rw [Finset.sum_map]
   exact (Finset.sum_attach S f).symm
 have he:∑ n ∈ rangeF N, f n = ∑ n ∈ S, f n:= by
   change _ = ∑ n ∈ (rangeF N).erase 0, f n
   by_cases hN:0 ∈ rangeF N
   · rw [← Finset.sum_erase_add _ f hN, hf₀, add_zero]
   · rw [erase_eq_of_notMem hN]
 rw [he, hS]
 calc
   ∑ n ∈ S.attach.map e, f n ≤ ∑' n:N.smoothNumbers, f n :=
     hsub.sum_le_tsum _ (fun n _ => hf n)
   _ = ∏ p ∈ N.primesBelow, ∑' k:ℕ, f (p^k):= hsum.tsum_eq
   _ ≤ ∏ p ∈ N.primesBelow, Real.exp (b p):= by
     refine prod_le_prod (fun p _ => tsum_nonneg (fun _ => hf _)) (fun p hp => ?_)
     exact (hle p (Nat.prime_of_mem_primesBelow hp)).trans (by simpa [add_comm] using Real.add_one_le_exp (b p))
   _ = Real.exp (∑ p ∈ N.primesBelow, b p):= by rw [Real.exp_sum]
   _ ≤ Real.exp (∑' p, b p):= exp_le_exp.mpr (hbs.sum_le_tsum _ fun p _ => hb p)

def Zi3 (W n:ℕ):ℝ :=
 |phiCorr W n| *(n:ℝ)^(1/4:ℝ)

lemma Xf6 (W n:ℕ):0 ≤ Zi3 W n :=
 mul_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg n) _)

lemma Xd7 (W:ℕ):Zi3 W 1 = 1:= by simp [Zi3, (Yh6 W).1]

lemma Xi7 (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   Zi3 W (a*b) = Zi3 W a*Zi3 W b:= by
 rw [Zi3, Zi3, Zi3,
   (Yh6 W).2 h, abs_mul, cast_mul,
   mul_rpow (cast_nonneg a) (cast_nonneg b)]
 ring

lemma Zx3 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3 ≤ k) :
   Zi3 W (p^k) = 0:= by
 simp [Zi3, Zp0 W hp hk]

lemma Yq3 {W:ℕ} (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, Zi3 W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(Zl2 (fun _ hk => Zx3 W hp hk)).2,
   Xd7]
 have hp2:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 have hp0:(0:ℝ) < p:= by linarith
 have hp1:(1:ℝ) ≤ p:= by linarith
 have ha:(0:ℝ) < p-1:= by linarith
 have hpow:(p:ℝ)^(1/4:ℝ) ≤ (p:ℝ)^(1/2:ℝ) :=
   rpow_le_rpow_of_exponent_le hp1 (by norm_num)
 have hsq:(((p^2:ℕ):ℝ))^(1/4:ℝ) = (p:ℝ)^(1/2:ℝ):= by
   rw [cast_pow, ← rpow_natCast, ← rpow_mul hp0.le]
   norm_num
 have hnn:0 ≤ (p:ℝ)^(-3/2:ℝ):= rpow_nonneg hp0.le _
 by_cases hd:p ∣ W
 · simp only [Zi3, Yo0 W hp, Zz5 W hp,
     if_pos hd, abs_neg, abs_of_pos (inv_pos.mpr hp0), abs_zero, zero_mul, add_zero]
   have hpW:(p:ℝ) ≤ W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs => rw [← Real.rpow_neg_one, ← rpow_add hp0]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num, rpow_add hp0, rpow_one]
   have h:= (mulLeft_le hpow (inv_nonneg.mpr hp0.le)).trans
     (he.trans_le (mulRight_le (hpW.trans (le_max_right (4:ℝ) _)) hnn))
   linarith
 · rw [show Zi3 W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [Zi3, Yo0 W hp, if_neg hd,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
   rw [show Zi3 W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [Zi3, Zz5 W hp, if_neg hd, abs_neg,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha)), hsq]]
   have hden:((p:ℝ)*((p:ℝ)-1))⁻¹ ≤ 2*((p:ℝ)^2)⁻¹:= by
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (mul_pos hp0 ha) (sq_pos_of_pos hp0)]
     nlinarith [mul_nonneg hp0.le (show 0 ≤ (p:ℝ)-2 by linarith)]
   have he:((p:ℝ)^2)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)^(-3/2:ℝ):= by
     rw [← rpow_natCast, ← rpow_neg hp0.le, ← rpow_add hp0]
     norm_num
   have key:= mulRight_le hden (rpow_nonneg hp0.le (1/2:ℝ))
   rw [mul_assoc, he] at key
   have hsmall:= mulLeft_le hpow (inv_nonneg.mpr (mul_nonneg hp0.le ha.le))
   have hmax:= mulRight_le (le_max_left (4:ℝ) (W:ℝ)) hnn
   linarith

lemma Xh7 {W:ℕ} (hW:0 < W) :
   Summable (Zi3 W):= by
 apply Ym2 (by simp [Zi3]) (Xd7 W)
   (Xf6 W) (fun h => Xi7 W h)
   (b:= fun p:ℕ => max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
     (rpow_nonneg (cast_nonneg n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp => (Zl2
     (fun _ hk => Zx3 W hp hk)).1
 · exact fun _ hp => Yq3 hW hp

lemma Ye4 {W:ℕ} (hW:0 < W) :
   Summable (fun n:ℕ => |phiCorr W n| *(1+realLog n)):= by
 refine ((Xh7 hW).mul_left 5).of_nonneg_of_le
   (fun n => mul_nonneg (abs_nonneg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [Zi3]
 have hn1:(1:ℝ) ≤ n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= rpow_le_rpow_of_exponent_le hn1 (show (0:ℝ) ≤ 1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold Zi3
 rw [mul_left_comm]
 exact mulLeft_le (by linarith) (abs_nonneg _)

lemma Ym3 {W:ℕ} (hW:0 < W) :
   Summable (fun n:ℕ => ‖phiCorr W n‖):= by
 refine (Ye4 hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |phiCorr W n|]
 exact mulLeft_le (by linarith [log_natCast_nonneg n]) (abs_nonneg _)

lemma Ym4 {W:ℕ} (hW:0 < W) :
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) = (W.totient:ℝ)/W:= by
 have hprod:(0:ℝ) < ∏ p ∈ W.primeFactors, (p:ℝ) :=
   prod_pos (fun p hp => cast_posN.mpr (Nat.pos_of_mem_primeFactors hp))
 have hcast:(W.totient:ℝ)*(∏ p ∈ W.primeFactors, (p:ℝ)) =
     W*∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ):= by
   rw [← cast_prod, ← cast_prod, ← cast_mul, ← cast_mul,
     Nat.totient_mul_prod_primeFactors]
 calc
   ∏ p ∈ W.primeFactors, (1-(p:ℝ)⁻¹) =
       ∏ p ∈ W.primeFactors, ((p-1:ℕ):ℝ)/(p:ℝ):= by
     refine prod_congr rfl (fun p hp => ?_)
     rw [cast_subN (prime_of_mem_primeFactors hp).one_le, cast_one]
     have hp0:(p:ℝ) ≠ 0:= cast_ne_zero.mpr (prime_of_mem_primeFactors hp).ne_zero
     field_simp
   _ = (W.totient:ℝ)/W:= by
     rw [Finset.prod_div_distrib]
     exact (div_eq_div_iff hprod.ne' (cast_ne_zero.mpr hW.ne')).mpr (by linarith only [hcast])

open Filter
open scoped Topology

lemma Xi8 {W:ℕ} (hW:0 < W) :
   (∑' n:ℕ, phiCorr W n) = (W.totient:ℝ)/W:= by
 have ht:= (Yh6 W).eulerProduct (Ym3 hW)
 have he:(fun N:ℕ => ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k))
     =ᶠ[atTop] (fun _ => (W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← Ym4 hW]
   have hsub:W.primeFactors ⊆ N.primesBelow:= by
     intro p hp
     obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN, hpp⟩
   calc
     ∏ p ∈ N.primesBelow, ∑' k:ℕ, phiCorr W (p^k) =
         ∏ p ∈ W.primeFactors, ∑' k:ℕ, phiCorr W (p^k):= by
       symm
       refine Finset.prod_subset hsub (fun p hp hpW => ?_)
       have hpp:= Nat.prime_of_mem_primesBelow hp
       rw [Yh7 W hpp,
         if_neg (fun hd => hpW (mem_primeFactors.mpr ⟨hpp, hd, hW.ne'⟩))]
     _ = _:= prod_congr rfl (fun p hp => by
       obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
       rw [Yh7 W hpp, if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

lemma Xj6 (N:ℕ) :
   ∑ n ∈ IocF 0 N, recip n = (harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
 rfl

lemma Xb1 {x:ℝ} (hx:1 ≤ x) {n:ℕ} (hn:0 < n) :
   |(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-realLog x| ≤ 1+realLog n:= by
 have hn':(0:ℝ) < n:= cast_posN.mpr hn
 by_cases h:1 ≤ x/(n:ℝ)
 · have hlo:= log_le_harmonic_floor (x/(n:ℝ)) (by positivity)
   have hhi:= harmonic_floor_le_one_add_log (x/(n:ℝ)) h
   rw [Real.log_div (show x ≠ 0 by positivity) hn'.ne'] at hlo hhi
   rw [abs_le]
   constructor <;> linarith [log_natCast_nonneg n]
 · have hdiv:x/(n:ℝ) < 1:= lt_of_not_ge h
   have hfloor:⌊x/(n:ℝ)⌋₊ = 0:= Nat.floor_eq_zero.mpr hdiv
   have hle:x ≤ (n:ℝ):= by
     have:= (div_lt_iff₀ hn').mp hdiv
     linarith
   simp only [hfloor, harmonic_zero, Rat.cast_zero, zero_sub, abs_neg]
   rw [abs_of_nonneg (log_nonnegR hx)]
   linarith [log_le_log (by positivity:0 < x) hle]

lemma Ym5 {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ x:ℝ, 1 ≤ x →
     |(∑ d ∈ IocF 0 ⌊x⌋₊, Ze2 W d) -
       (W.totient:ℝ)/W*realLog x| ≤ C:= by
 let g:= phiCorr W
 have hg:= Ye4 hW
 refine ⟨∑' n:ℕ, |g n| *(1+realLog n), fun x hx => ?_⟩
 let F:ℕ → ℝ:= fun n => g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
 have hz:∀ n ∉ IocF 0 ⌊x⌋₊, F n = 0:= by
   intro n hn
   by_cases hn₀:n = 0
   · simp [F, g, hn₀]
   · have hgt:⌊x⌋₊ < n:= by
       have:= pos_of_ne_zeroN hn₀
       simp only [memIocF] at hn
       omega
     have hlt:= (Nat.floor_lt (by positivity:0 ≤ x)).mp hgt
     have hdiv:x/(n:ℝ) < 1:= by
       rw [div_lt_iff₀ (cast_posN.mpr (pos_of_ne_zeroN hn₀)), one_mul]
       exact hlt
     simp [F, Nat.floor_eq_zero.mpr hdiv]
 have he:(∑ d ∈ IocF 0 ⌊x⌋₊, Ze2 W d) = ∑' n, F n:= by
   rw [tsum_eq_sum hz, ← Yz2 W, sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (fun n _ => ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [Xj6, Nat.floor_div_natCast]
 have hsum:= (Ym3 hW).of_norm.mul_right (realLog x)
 rw [he, ← Xi8 hW, ← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
 have hpoint:∀ n:ℕ,
     ‖F n-g n*realLog x‖ ≤ |g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*realLog x| ≤ _
   rw [← mul_sub, abs_mul]
   by_cases hn:n = 0
   · simp [g, hn]
   exact mulLeft_le (Xb1 hx (pos_of_ne_zeroN hn)) (abs_nonneg _)
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
 rw [← norm_eq_absR]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)

lemma Yw0 {N d:ℕ} (hd:0 < d) (hdN:d ≤ N) :
   (N:ℝ)/(d:ℝ) ≤ 2*((N/d:ℕ):ℝ):= by
 have hd':(0:ℝ) < d:= cast_posN.mpr hd
 rw [div_le_iff₀ hd']
 have hq:1 ≤ N/d:= (le_div_iff_mul_leN hd).mpr (by simpa using hdN)
 have hdq:d ≤ N/d*d:= by simpa using Nat.mul_le_mul_right d hq
 have hmod:= mod_ltN N hd
 have hdecomp:= div_add_modN N d
 have hle:N ≤ 2*(N/d*d):= by
   rw [mul_comm d (N/d)] at hdecomp
   omega
 exact_mod_cast (show N ≤ 2*(N/d)*d by rwa [mul_assoc])

lemma Ye5 (N:ℕ) (hN:0 < N) :
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, realLog p/(p:ℝ) ≤ 2*realLog N:= by
 classical
 have he:∑ d ∈ IocF 0 N, vonMangoldt d*((N/d:ℕ):ℝ) =
     ∑ n ∈ IocF 0 N, realLog n:= by
   rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
   rfl
 have hN':(0:ℝ) < N:= cast_posN.mpr hN
 apply le_of_mul_le_mul_left (a:= (N:ℝ)) _ hN'
 rw [mul_sum]
 calc
   ∑ p ∈ (IocF 0 N).filter Nat.Prime, (N:ℝ)*(realLog p/(p:ℝ)) ≤
       ∑ d ∈ IocF 0 N, 2*(vonMangoldt d*((N/d:ℕ):ℝ)):= by
     refine (sum_le_sum (fun p hp => ?_)).trans
       (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun d _ _ =>
         mul_nonneg (by norm_num) (mul_nonneg vonMangoldt_nonneg (cast_nonneg _))))
     obtain ⟨hpd, hprime⟩:= mem_filter.mp hp
     rw [← mul_div_assoc, mul_comm (N:ℝ), mul_div_assoc, ← vonMangoldt_apply_prime hprime]
     have h:= mulLeft_le
       (Yw0 hprime.pos (memIocF.mp hpd).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n ∈ IocF 0 N, realLog n:= by rw [← mul_sum, he]
   _ ≤ (N:ℝ)*(2*realLog N):= by
     have h:= sum_le_sum (s:= IocF 0 N) (g:= fun _ => realLog N)
       (fun n hn => log_le_log (cast_posN.mpr (memIocF.mp hn).1)
         (cast_le.mpr (memIocF.mp hn).2))
     simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
     linarith

lemma Xd0 {ι:Type*} [DecidableEq ι] (S:Finset ι)
   (w L:ι → ℝ) (hw:∀ i ∈ S, 0 ≤ w i) :
   ∑ t ∈ S.powerset, (∏ i ∈ t, w i)*(∑ i ∈ t, L i) =
     (∏ i ∈ S, (1+w i))*∑ i ∈ S, w i*L i/(1+w i):= by
 induction S using Finset.induction_on with
 | empty => simp
 | insert a S ha ih =>
   rw [Finset.sum_powerset_insert ha, prod_insert ha, sum_insert ha]
   have hins:∀ t ∈ S.powerset,
       (∏ i ∈ insert a t, w i)*(∑ i ∈ insert a t, L i) =
         w a*((∏ i ∈ t, w i)*(∑ i ∈ t, L i))+w a*L a*(∏ i ∈ t, w i):= by
     intro t ht
     have hat:a ∉ t:= fun h => ha (mem_powerset.mp ht h)
     rw [prod_insert hat, sum_insert hat]
     ring
   rw [sum_congr rfl hins, sum_add_distrib, ← mul_sum, ← mul_sum,
     ih (fun i hi => hw i (mem_insert_of_memF hi)), ← prod_one_add]
   have hn:1+w a ≠ 0:= by linarith [hw a (mem_insert_selfF a S)]
   have hcancel:(1+w a)*(w a*L a/(1+w a)) = w a*L a:= by field_simp
   conv_rhs =>
     rw [mul_comm (1+w a) (∏ i ∈ S, (1+w i)), mul_assoc, mul_add, hcancel]
   ring

lemma Zx4 {W:ℕ} {s:Finset ℕ}
   (hprime:∀ p ∈ s, p.Prime) (hW:∀ p ∈ s, ¬ p ∣ W) :
   Ze2 W (∏ p ∈ s, p) = ∏ p ∈ s, ((p:ℝ)-1)⁻¹:= by
 rw [(Yj2 W).map_prod_of_prime s hprime]
 exact prod_congr rfl (fun p hp => by rw [Ye3 W (hprime p hp), if_neg (hW p hp)])

lemma Yt1 {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hc:∀ p ∈ T, ¬ p ∣ W) {x:ℝ} :
   ∑ s ∈ T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x),
       ∏ p ∈ s, ((p:ℝ)-1)⁻¹ ≤
     ∑ d ∈ IocF 0 ⌊x⌋₊, Ze2 W d:= by
 classical
 let S:= T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x)
 let g:Finset ℕ → ℕ:= fun s => ∏ p ∈ s, p
 have hprime:∀ s ∈ S, ∀ p ∈ s, p.Prime :=
   fun s hs p hps => hp p (mem_powerset.mp (mem_filter.mp hs).1 hps)
 have hg:Set.InjOn g S:= by
   intro s hs t ht he
   simpa only [g, primeFactors_prod (hprime s hs), primeFactors_prod (hprime t ht)]
     using congrArg Nat.primeFactors he
 have hsub:S.image g ⊆ IocF 0 ⌊x⌋₊:= by
   intro a ha
   rcases mem_imageF.mp ha with ⟨s, hs, rfl⟩
   refine memIocF.mpr ⟨prod_pos (fun p hp => (hprime s hs p hp).pos), le_floor ?_⟩
   rw [show g s = ∏ p ∈ s, p from rfl, cast_prod]
   exact (mem_filter.mp hs).2
 calc
   _ = ∑ s ∈ S, Ze2 W (g s):= by
     refine sum_congr rfl (fun s hs => ?_)
     exact (Zx4 (hprime s hs) (fun p hp =>
       hc p (mem_powerset.mp (mem_filter.mp hs).1 hp))).symm
   _ = ∑ a ∈ S.image g, Ze2 W a:= (sum_image hg).symm
   _ ≤ _:= sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
     change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)

lemma Zt3 {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ R:ℝ, 2 ≤ R →
     ∏ p ∈ ((IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*realLog R+C:= by
 classical
 obtain ⟨C, hC⟩:= Ym5 hW
 refine ⟨2*C, fun R hR => ?_⟩
 let T:= (IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W
 let w:ℕ → ℝ:= fun p => ((p:ℝ)-1)⁻¹
 let A:= ∏ p ∈ T, (1+w p)
 let weight:Finset ℕ → ℝ:= fun s => ∏ p ∈ s, w p
 let value:Finset ℕ → ℝ:= fun s => ∏ p ∈ s, (p:ℝ)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => (mem_filter.mp hp).2.1
 have hc:∀ p ∈ T, ¬ p ∣ W:= fun p hp => (mem_filter.mp hp).2.2
 have hw:∀ p ∈ T, 0 ≤ w p:= by
   intro p h
   have h':(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
   exact inv_nonneg.mpr (by linarith)
 have hA:0 ≤ A:= prod_nonneg (fun p h => by linarith [hw p h])
 have hAeq:∑ s ∈ T.powerset, weight s = A:= (prod_one_add T).symm
 have hm:∑ s ∈ T.powerset, weight s*realLog (value s) =
     A*∑ p ∈ T, realLog p/(p:ℝ):= by
   calc
     _ = ∑ s ∈ T.powerset, weight s*(∑ p ∈ s, realLog p):= by
       refine sum_congr rfl (fun s hs => ?_)
       rw [Real.log_prod (fun p h => cast_ne_zero.mpr
         (hp p (mem_powerset.mp hs h)).ne_zero)]
     _ = A*∑ p ∈ T, w p*realLog p/(1+w p) :=
       Xd0 T w (fun p => realLog p) hw
     _ = _:= by
       congr 1
       refine sum_congr rfl (fun p h => ?_)
       have h2:(2:ℝ) ≤ p:= by exact_mod_cast (hp p h).two_le
       change ((p:ℝ)-1)⁻¹*realLog p/(1+((p:ℝ)-1)⁻¹) = _
       have he:1+((p:ℝ)-1)⁻¹ = p/((p:ℝ)-1):= by
         field_simp [show (p:ℝ)-1 ≠ 0 by linarith]
         ring
       rw [he]
       field_simp [show (p:ℝ) ≠ 0 by linarith, show (p:ℝ)-1 ≠ 0 by linarith]
 have hlog:0 < realLog R:= log_posR (by linarith)
 have hprimeSum:∑ p ∈ T, realLog p/(p:ℝ) ≤ 2*realLog R:= by
   have hN1:1 ≤ ⌊R⌋₊:= le_floor (by norm_num; linarith)
   have hs:T ⊆ (IocF 0 ⌊R⌋₊).filter Nat.Prime :=
     fun p h => mem_filter.mpr ⟨mem_of_mem_filter p h, hp p h⟩
   exact (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ =>
     div_nonneg (log_natCast_nonneg p) (cast_nonneg _))).trans
     ((Ye5 ⌊R⌋₊ hN1).trans (mulLeft_le
       (log_le_log (cast_posN.mpr hN1) (floor_le (by linarith))) (by norm_num)))
 let bad:= T.powerset.filter (fun s => ¬ value s ≤ R^4)
 have hbad:∑ s ∈ bad, weight s ≤ A/2:= by
   have hh:(4*realLog R)*∑ s ∈ bad, weight s ≤ A*(2*realLog R):= by
     rw [mul_sum]
     calc
       _ ≤ ∑ s ∈ bad, weight s*realLog (value s):= by
         refine sum_le_sum (fun s hs => ?_)
         obtain ⟨hS, hlt⟩:= mem_filter.mp hs
         have hlt':= lt_of_not_ge hlt
         have hpow:0 < R^(4:ℕ):= by positivity
         have hle:= log_le_log hpow hlt'.le
         rw [log_powR] at hle
         rw [mul_comm (4*realLog R)]
         exact mulLeft_le hle
           (prod_nonneg (fun p hp => hw p (mem_powerset.mp hS hp)))
       _ ≤ ∑ s ∈ T.powerset, weight s*realLog (value s):= by
         refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun s hs _ => ?_)
         have hsT:= mem_powerset.mp hs
         refine mul_nonneg (prod_nonneg (fun p hp => hw p (hsT hp))) (log_nonnegR ?_)
         exact Finset.one_le_prod (fun p h => by exact_mod_cast (hp p (hsT h)).one_le)
       _ ≤ _:= hm.trans_le (mulLeft_le hprimeSum hA)
   apply le_of_mul_le_mul_left (a:= 4*realLog R) _ (by positivity)
   calc _ ≤ _:= hh
        _ = _:= by ring
 have hsplit:(∑ s ∈ T.powerset.filter (fun s => value s ≤ R^4), weight s) +
     (∑ s ∈ bad, weight s) = A:= by
   rw [show bad = T.powerset.filter (fun s => ¬ value s ≤ R^4) from rfl,
     Finset.sum_filter_add_sum_filter_not, hAeq]
 have hpow:(1:ℝ) ≤ R^(4:ℕ):= one_le_pow₀ (by linarith)
 have hsmall:= Yt1 (W:= W) (x:= R^4) hp hc
 change (∑ s ∈ T.powerset.filter (fun s => value s ≤ R^4), weight s) ≤ _ at hsmall
 have hmain:= (abs_le.mp (hC (R^(4:ℕ)) hpow)).2
 rw [log_powR] at hmain
 change A ≤ _
 linarith only [hbad, hsplit, hsmall, hmain]

lemma Yw1 {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
   |(∏ i ∈ s, f i)-∏ i ∈ s, g i| ≤
     (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|:= by
 classical
 induction s using Finset.induction with
 | empty => simp
 | insert a s ha ih =>
   rw [prod_insert ha, prod_insert ha, prod_insert ha, prod_insert ha]
   let D:= (∏ i ∈ s, (|g i|+|f i-g i|))-∏ i ∈ s, |g i|
   have hD:0 ≤ D:= (abs_nonneg _).trans ih
   have ha':|f a| ≤ |g a|+|f a-g a|:= by
     have h:= abs_add_le (g a) (f a-g a)
     rwa [show g a+(f a-g a) = f a by ring] at h
   have hcalc:f a*(∏ i ∈ s, f i)-g a*(∏ i ∈ s, g i) =
       f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)+(f a-g a)*(∏ i ∈ s, g i):= by ring
   rw [hcalc]
   calc
     _ ≤ |f a*((∏ i ∈ s, f i)-∏ i ∈ s, g i)| +
         |(f a-g a)*(∏ i ∈ s, g i)|:= abs_add_le _ _
     _ ≤ (|g a|+|f a-g a|)*D+|f a-g a| *(∏ i ∈ s, |g i|):= by
       rw [abs_mul, abs_mul, Finset.abs_prod]
       exact add_le_add (mul_le_mul ha' ih (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _))) le_rfl
     _ = _:= by unfold D; ring

lemma Yw2 {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
   (hb:∀ i ∈ s, 1 ≤ b i) (hδ:∀ i ∈ s, 0 ≤ δ i) :
   (∏ i ∈ s, (b i+δ i))-∏ i ∈ s, b i ≤
     (∏ i ∈ s, b i)*(Real.exp (∑ i ∈ s, δ i)-1):= by
 apply sub_le_iff_le_add.mpr
 rw [mul_sub, mul_one, sub_add_cancel, Real.exp_sum, ← prod_mul_distrib]
 refine prod_le_prod (fun i hi => by linarith [hb i hi, hδ i hi]) (fun i hi => ?_)
 calc
   b i+δ i ≤ b i*(1+δ i):= by nlinarith [mul_nonneg (sub_nonneg.mpr (hb i hi)) (hδ i hi)]
   _ ≤ b i*Real.exp (δ i):= mulLeft_le
     (by simpa [add_comm] using Real.add_one_le_exp (δ i)) (by linarith [hb i hi])

lemma Yc1 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {α:ι → Type*} [∀ i, Fintype (α i)] (f g:∀ i, α i → ℝ)
   (w:(∀ i, α i) → ℝ) (C:ℝ) (hC₀:0 ≤ C) (hC:∀ a, |w a| ≤ C)
   (b δ:ι → ℝ) (hb:∀ i, b i = ∑ a:α i, |g i a|)
   (hδ:∀ i, δ i = ∑ a:α i, |f i a-g i a|) (hb₁:∀ i, 1 ≤ b i) :
   |(∑ a:∀ i, α i, w a*∏ i, f i (a i)) -
     ∑ a:∀ i, α i, w a*∏ i, g i (a i)| ≤
     C*(∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
 classical
 let u:(∀ i, α i) → ℝ:= fun a =>
   (∏ i, (|g i (a i)|+|f i (a i)-g i (a i)|))-∏ i, |g i (a i)|
 have hu:∀ a, |(∏ i, f i (a i))-∏ i, g i (a i)| ≤ u a :=
   fun a => Yw1 univF (fun i => f i (a i)) (fun i => g i (a i))
 have htail:∑ a:∀ i, α i, u a ≤ (∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
   simp only [u, sum_sub_distrib]
   rw [← prod_sumT (fun i (a:α i) => |g i a|+|f i a-g i a|),
     ← prod_sumT (fun i (a:α i) => |g i a|)]
   simp only [sum_add_distrib, ← hb, ← hδ]
   exact Yw2 _ _ _ (fun i _ => hb₁ i)
     (fun i _ => hδ i ▸ sum_nonneg (fun _ _ => abs_nonneg _))
 rw [← sum_sub_distrib]
 calc
   _ ≤ ∑ a:∀ i, α i, |w a*(∏ i, f i (a i))-w a*(∏ i, g i (a i))| :=
     abs_sum_le_sum_abs _ _
   _ ≤ ∑ a:∀ i, α i, C*u a:= by
     refine sum_le_sum (fun a _ => ?_)
     rw [← mul_sub, abs_mul]
     exact mul_le_mul (hC a) (hu a) (abs_nonneg _) hC₀
   _ ≤ _:= by rw [← mul_sum, mul_assoc]; exact mulLeft_le htail hC₀

lemma Xb2 (D n:ℕ) (hD:0 < D) :
   ∑ j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤ (D:ℝ)⁻¹:= by
 have hstrong:∑ j ∈ rangeF n, ((D+j+1:ℕ):ℝ)⁻¹^2 ≤
     (D:ℝ)⁻¹-((D+n:ℕ):ℝ)⁻¹:= by
   induction n with
   | zero => simp
   | succ n ih =>
     rw [sum_range_succ]
     have ha:(0:ℝ) < ((D+n:ℕ):ℝ):= by positivity
     have hb:(0:ℝ) < ((D+n+1:ℕ):ℝ):= by positivity
     have he:((D+n:ℕ):ℝ)⁻¹-((D+n+1:ℕ):ℝ)⁻¹ =
         ((D+n:ℕ):ℝ)⁻¹*((D+n+1:ℕ):ℝ)⁻¹:= by
       field_simp
       push_cast
       ring
     have hmono:((D+n+1:ℕ):ℝ)⁻¹ ≤ ((D+n:ℕ):ℝ)⁻¹ :=
       inv_anti₀ ha (cast_le.mpr (le_succN _))
     have hstep:= mulRight_le hmono (inv_nonneg.mpr hb.le)
     rw [← he, ← sq] at hstep
     rw [show D+(n+1) = D+n+1 by omega]
     exact (add_le_add ih hstep).trans_eq (by ring)
 exact hstrong.trans (sub_le_self _ (inv_nonneg.mpr (cast_nonneg _)))

def Zc8 {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι :=
 m.elim a (fun i => a.erase i)

lemma Zz6 {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   Zc8 m a ⊆ a:= by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _

def Zf9 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
   let a:= Zc8 m ab.1
   let b:= Zc8 m ab.2
   let q:= m.elim p (fun _ => p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0

def Zd0 {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if Zc8 m ab.1 = Zc8 m ab.2 then
   w^(ab.1.card+ab.2.card-(Zc8 m ab.1).card)
 else 0

lemma Ye6 {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3 ≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |Zf9 p m ab-Zd0 ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):= by
 obtain ⟨a, b⟩:= ab
 let w:= (p-1)⁻¹
 let a':= Zc8 m a
 let b':= Zc8 m b
 let q:= m.elim p (fun _ => p-1)
 have hq:0 < q:= by cases m <;> dsimp [q] <;> linarith
 have hw₀:0 < w:= inv_pos.mpr (by linarith)
 have hw₁:w ≤ 1:= inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card ≤ a.card:= card_le_cardF (Zz6 _ _)
 have hb:b'.card ≤ b.card:= card_le_cardF (Zz6 _ _)
 have hia:(a' ∩ b').card ≤ a'.card:= card_le_cardF Finset.inter_subset_left
 have hib:(a' ∩ b').card ≤ b'.card:= card_le_cardF Finset.inter_subset_right
 have hsquare:0 ≤ w^2:= sq_nonneg w
 change |(if a.card ≤ 1 ∧ b.card ≤ 1 then
     w^(a.card+b.card) *
       (1+(p^2*(a' ∩ b').card-p*(a'.card+b'.card:ℕ))/q)
     else 0) -
   (if a' = b' then w^(a.card+b.card-a'.card) else 0)| ≤ 2*w^2
 by_cases hvalid:a.card ≤ 1 ∧ b.card ≤ 1
 · rw [if_pos hvalid]
   obtain hzero | hone | htwo:a'.card+b'.card = 0 ∨ a'.card+b'.card = 1 ∨
       a'.card+b'.card = 2:= by omega
   · have ha₀:a'.card = 0:= by omega
     have hb₀:b'.card = 0:= by omega
     have he:a' = b':= (Finset.card_eq_zero.mp ha₀).trans (Finset.card_eq_zero.mp hb₀).symm
     have hi:(a' ∩ b').card = 0:= by omega
     rw [hzero, hi, if_pos he, ha₀]
     simp only [cast_zero, mul_zero, sub_self, zero_div, add_zero, mul_one, Nat.sub_zero, abs_zero]
     linarith only [hsquare]
   · have hi:(a' ∩ b').card = 0:= by omega
     have he:a' ≠ b':= by intro he; rw [he] at hone; omega
     simp only [hone, hi, cast_one, cast_zero, mul_zero, mul_one, zero_sub,
       if_neg he, sub_zero, abs_mul, abs_of_pos (pow_pos hw₀ _)]
     have hcoef:|1+-p/q| ≤ w:= by
       cases m with
       | none => dsimp [q]; rw [neg_div, div_self (by linarith), add_neg_cancel, abs_zero]; exact hw₀.le
       | some i =>
         change |1+-p/(p-1)| ≤ (p-1)⁻¹
         have heq:1+-p/(p-1) =-(p-1)⁻¹:= by
           field_simp [show p-1 ≠ 0 by linarith]
           ring
         rw [heq, abs_neg, abs_of_pos hw₀]
     have hexp:2 ≤ a.card+b.card+1:= by omega
     calc
       _ ≤ w^(a.card+b.card)*w:= mulLeft_le hcoef (by positivity)
       _ = w^(a.card+b.card+1):= (pow_succ _ _).symm
       _ ≤ w^2:= pow_le_pow_of_le_one hw₀.le hw₁ hexp
       _ ≤ _:= by linarith
   · have ha₁:a'.card = 1:= by omega
     have hb₁:b'.card = 1:= by omega
     have hab:a.card+b.card = 2:= by omega
     rw [htwo, hab, ha₁]
     norm_num only [Nat.reduceSubDiff, pow_one, Nat.cast_ofNat]
     by_cases he:a' = b'
     · have hi:(a' ∩ b').card = 1:= by rw [he, Finset.inter_self, hb₁]
       rw [if_pos he, hi, cast_one, mul_one]
       have hwi:w^2*(p-1) = w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
       have heq:w^2*(1+(p^2-p*2)/q)-w =
           w^2*(1+(p^2-p*2)/q-(p-1)):= by
         rw [mul_sub, hwi]
       rw [heq, abs_mul, abs_of_nonneg hsquare]
       have hcoef:|1+(p^2-p*2)/q-(p-1)| ≤ 1:= by
         cases m with
         | none =>
           have heq:1+(p^2-p*2)/p-(p-1) = 0:= by
             field_simp [show p ≠ 0 by linarith]
             ring
           rw [show q = p by rfl, heq, abs_zero]; norm_num
         | some i =>
           have heq:1+(p^2-p*2)/(p-1)-(p-1) = (p-2)/(p-1):= by
             field_simp [show p-1 ≠ 0 by linarith]
             ring
           rw [show q = p-1 by rfl, heq, abs_of_nonneg (div_nonneg (by linarith) (by linarith))]
           exact (div_le_one₀ (by linarith)).mpr (by linarith)
       exact (mulLeft_le hcoef hsquare).trans (by linarith)
     · have hi:(a' ∩ b').card = 0:= by
         by_contra h
         have hi₁:(a' ∩ b').card = 1:= by omega
         exact he ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega :
           a'.card ≤ (a' ∩ b').card)).symm.trans
           (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega :
             b'.card ≤ (a' ∩ b').card)))
       rw [if_neg he, hi, cast_zero, mul_zero, zero_sub, sub_zero, abs_mul, abs_of_nonneg hsquare]
       have hratio:1 ≤ p/q ∧ p/q ≤ 3/2:= by
         have hlo:q ≤ p:= by cases m <;> dsimp [q] <;> linarith
         have hhi:p ≤ 3/2*q:= by cases m <;> dsimp [q] <;> linarith
         exact ⟨(le_div_iff₀ hq).mpr (by simpa using hlo), (div_le_iff₀ hq).mpr hhi⟩
       have hcoef:|1+-(p*2)/q| ≤ 2:= by
         rw [neg_div, mul_comm p (2:ℝ), mul_div_assoc, abs_le]
         constructor <;> linarith [hratio.1, hratio.2]
       simpa only [mul_comm (w^2)] using mulLeft_le hcoef hsquare
 · rw [if_neg hvalid]
   by_cases he:a' = b'
   · have hexp:2 ≤ a.card+b.card-a'.card:= by
       rw [← he] at hb
       omega
     rw [if_pos he, zero_sub, abs_neg, abs_of_pos (pow_pos hw₀ _)]
     exact (pow_le_pow_of_le_one hw₀.le hw₁ hexp).trans (by linarith)
   · rw [if_neg he, sub_zero, abs_zero]
     positivity

lemma Yw3 {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0 ≤ Zd0 w m ab:= by
 unfold Zd0
 split
 · exact pow_nonneg hw _
 · exact le_rfl

lemma Zr4 {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ) :
   (∑ a:Finset ι, w^a.card) = (1+w)^Fintype.card ι:= by
 calc
   _ = ∑ a ∈ (univF:Finset ι).powerset, ∏ _i ∈ a, w:= by simp only [Finset.powerset_univ, prod_const]
   _ = ∏ _i:ι, (1+w):= (prod_one_add _).symm
   _ = _:= by rw [prod_const, card_univ]

lemma Xh8 {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
   b.erase i = a.erase i ↔ b = a.erase i ∨ b = insert i (a.erase i):= by
 constructor
 · intro h
   by_cases hi:i ∈ b
   · right
     rw [← h, Finset.insert_erase hi]
   · left
     simpa only [erase_eq_of_notMem hi] using h
 · rintro (h | h)
   · rw [h, Finset.erase_idem]
   · rw [h, Finset.erase_insert (Finset.notMem_erase _ _)]

lemma Yz3 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι, Zd0 w m (a, b)) =
     w^a.card*m.elim 1 (fun _ => 1+w):= by
 classical
 cases m with
 | none =>
   simp only [Option.elim_none, mul_one]
   rw [sum_eq_single a]
   · simp [Zd0, Zc8]
   · intro b _ hb
     exact if_neg (Ne.symm hb)
   · simp
 | some i =>
   let a₀:= a.erase i
   let a₁:= insert i a₀
   have h₀:i ∉ a₀:= Finset.notMem_erase _ _
   have h₁:i ∈ a₁:= mem_insert_selfF _ _
   have hne:a₀ ≠ a₁:= fun he => h₀ (he.symm ▸ h₁)
   have he₀:a₀.erase i = a₀:= erase_eq_of_notMem h₀
   have he₁:a₁.erase i = a₀:= Finset.erase_insert h₀
   have hcard:a₁.card = a₀.card+1:= Finset.card_insert_of_notMem h₀
   rw [← sum_subset (s₁:= {a₀, a₁}) (s₂:= univF) (subset_univ _)]
   · rw [sum_insert (by simpa using hne), Finset.sum_singleton]
     change (if a₀ = a₀.erase i then w^(a.card+a₀.card-a₀.card) else 0) +
       (if a₀ = a₁.erase i then w^(a.card+a₁.card-a₀.card) else 0) =
       w^a.card*(1+w)
     rw [if_pos he₀.symm, if_pos he₁.symm, hcard,
       show a.card+(a₀.card+1)-a₀.card = a.card+1 by omega,
       add_sub_cancelN, pow_succ, mul_add, mul_one]
   · intro b _ hb
     apply if_neg
     intro h
     have he:b.erase i = a.erase i:= h.symm
     exact hb (by simpa [a₀, a₁] using (Xh8 i a b).mp he)

lemma Xb3 {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |Zd0 w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (fun _ => 1)):= by
 simp only [abs_of_nonneg (Yw3 hw _ _), sum_prod_type,
   Yz3, ← sum_mul, Zr4]
 cases m <;> simp [pow_succ]

lemma Yc2 {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3 ≤ p)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |Zf9 p m ab-Zd0 ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):= by
 calc
   _ ≤ ∑ _ab:Finset ι × Finset ι, 2*((p-1)⁻¹)^(2:ℕ) :=
     sum_le_sum (fun ab _ => Ye6 hp m ab)
   _ = _:= by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma Yt2 (D N:ℕ) (hD:0 < D) :
   (∑ j ∈ IocF D N, ((j:ℝ)⁻¹)^2) ≤ (D:ℝ)⁻¹:= by
 have he:(∑ j ∈ IocF D N, ((j:ℝ)⁻¹)^2) =
     ∑ j ∈ rangeF (N-D), (((D+j+1:ℕ):ℝ)⁻¹)^2:= by
   symm
   refine sum_nbij' (fun j => D+j+1) (fun j => j-(D+1)) ?_ ?_ ?_ ?_ ?_
   · intro j hj
     have hj':= mem_rangeF.mp hj
     exact memIocF.mpr ⟨by omega, by omega⟩
   · intro j hj
     obtain ⟨hl, hu⟩:= memIocF.mp hj
     exact mem_rangeF.mpr (by omega)
   · intro j _
     omega
   · intro j hj
     obtain ⟨hl, _⟩:= memIocF.mp hj
     omega
   · intro _ _
     rfl
 rw [he]
 exact Xb2 D (N-D) hD

def sifted (W:ℕ) (R:ℝ):Finset ℕ :=
 (IocF 0 ⌊R⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ W)

lemma Zg0 {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ sifted W R) :
   p.Prime:= (mem_filter.mp hp).2.1

lemma Zm1 {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ sifted W R) :
   ¬ p ∣ W:= (mem_filter.mp hp).2.2

def localWt (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹

lemma Zm2 {p:ℕ} (hp:p.Prime):0 ≤ localWt p:= by
 have hp₂:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith)

lemma Yo1 {D W:ℕ} (hD:0 < D)
   (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) :
   ∑ p ∈ sifted W R, (localWt p)^2 ≤ 4/(D:ℝ):= by
 have hsub:sifted W R ⊆ IocF D ⌊R⌋₊:= by
   intro p hp
   have hbound:D < p:= lt_of_not_ge (fun h => Zm1 hp (hW p h (Zg0 hp)))
   exact memIocF.mpr ⟨hbound, (memIocF.mp (mem_of_mem_filter p hp)).2⟩
 have hpoint:∀ p ∈ sifted W R, (localWt p)^2 ≤ 4*((p:ℝ)⁻¹)^2:= by
   intro p hp
   have hp₂:(2:ℝ) ≤ p:= by exact_mod_cast (Zg0 hp).two_le
   have hp₀:(0:ℝ) < p:= by linarith
   have hle:localWt p ≤ 2*(p:ℝ)⁻¹:= by
     unfold localWt
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hp₀, one_mul]
     linarith
   have hs:= pow_le_pow_left₀ (Zm2 (Zg0 hp)) hle 2
   exact hs.trans_eq (by ring)
 calc
   _ ≤ ∑ p ∈ sifted W R, 4*((p:ℝ)⁻¹)^2:= sum_le_sum hpoint
   _ ≤ ∑ p ∈ IocF D ⌊R⌋₊, 4*((p:ℝ)⁻¹)^2 :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
   _ ≤ _:= by
     rw [← mul_sum, div_eq_mul_inv]
     exact mulLeft_le (Yt2 D ⌊R⌋₊ hD) (by norm_num)

lemma Zx5 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2 ≤ D) (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) (m:Option ι)
   (v:(sifted W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hv:∀ a, |v a| ≤ C) :
   |(∑ a:sifted W R → Finset ι × Finset ι, v a*∏ p:sifted W R, Zf9 p m (a p)) -
     ∑ a:sifted W R → Finset ι × Finset ι,
       v a*∏ p:sifted W R, Zd0 (localWt p) m (a p)| ≤
   C*(∏ p ∈ sifted W R, (1+localWt p))^(Fintype.card ι+m.elim 0 (fun _ => 1)) *
     (Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):= by
 classical
 let T:= sifted W R
 let K:ℝ:= Fintype.card (Finset ι × Finset ι)
 let n:= Fintype.card ι+m.elim 0 (fun _ => 1)
 let b:T → ℝ:= fun p => (1+localWt p)^n
 let δ:T → ℝ:= fun p => ∑ ab:Finset ι × Finset ι,
   |Zf9 (p:ℕ) m ab-Zd0 (localWt p) m ab|
 have hb:∀ p:T, 1 ≤ b p:= fun p => one_le_pow₀
   (by linarith [Zm2 (Zg0 p.2)])
 have h:= Yc1 (ι:= T) (α:= fun _ => Finset ι × Finset ι)
   (fun p => Zf9 (p:ℕ) m) (fun p => Zd0 (localWt p) m)
   v C hC hv b δ (fun p => (Xb3
     (Zm2 (Zg0 p.2)) m).symm) (fun _ => rfl) hb
 have hδ:∑ p:T, δ p ≤ 8*K/(D:ℝ):= by
   calc
     _ ≤ ∑ p:T, (2*K)*(localWt p)^2:= by
       refine sum_le_sum (fun p _ => ?_)
       have hprime:= Zg0 p.2
       have hdvd:= Zm1 p.2
       have hgt:D < (p:ℕ):= lt_of_not_ge (fun he => hdvd (hW p he hprime))
       have hp3:3 ≤ (p:ℕ):= by omega
       exact Yc2 (by exact_mod_cast hp3) m
     _ = 2*K*∑ p ∈ T, (localWt p)^2:= by
       rw [← mul_sum]
       exact congrArg (fun x:ℝ => 2*K*x)
         (Finset.sum_subtype T (fun _ => Iff.rfl) (fun p => (localWt p)^2)).symm
     _ ≤ 2*K*(4/(D:ℝ)):= mulLeft_le
       (Yo1 (by omega) hW R) (mul_nonneg (by norm_num) (cast_nonneg _))
     _ = _:= by ring
 have he:(∏ p:T, b p) = (∏ p ∈ T, (1+localWt p))^n:= by
   rw [← prod_pow]
   exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => (1+localWt p)^n)).symm
 rw [he] at h
 exact h.trans (mulLeft_le
   (sub_le_sub_right (exp_le_exp.mpr hδ) 1)
   (mul_nonneg hC (pow_nonneg (prod_nonneg (fun p hp =>
     by linarith [Zm2 (Zg0 hp)])) _)))

lemma Yo2 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (h:ι → ℕ) (hh:Injective h) {M b:ℕ} (hM:0 < M)
   (hadm:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i) (D:ℕ) :
   ∃ W ν:ℕ, 0 < W ∧ M ∣ W ∧ ν < W ∧ ν ≡ b [MOD M] ∧
     (∀ p ≤ D, p.Prime → p ∣ W) ∧
     (∀ i, (ν+h i).Coprime W) ∧
     (∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p)):= by
 classical
 let δ:ι × ι → ℕ:= fun ij => if ij.1 = ij.2 then 1 else Nat.dist (h ij.1) (h ij.2)
 let W:= M*(D.factorial*∏ ij:ι × ι, δ ij)
 have hδ:∀ ij, 0 < δ ij:= by
   intro ij
   unfold δ
   split_ifs with hi
   · exact Nat.one_pos
   · exact Nat.dist_pos_of_ne (hh.ne hi)
 have hW:0 < W:= mul_posN hM (mul_posN (Nat.factorial_pos D)
   (prod_pos (fun ij _ => hδ ij)))
 have hMW:M ∣ W:= dvd_mul_right _ _
 have hpW:∀ p ≤ D, p.Prime → p ∣ W:= by
   intro p hp hp'
   exact ((hp'.dvd_factorial.mpr hp).trans (dvd_mul_right _ _)).trans (dvd_mul_left _ _)
 let a:ℕ → ℕ:= fun p => if hp:p.Prime then Classical.choose (hadm p hp) else 0
 have ha:∀ p, p.Prime → ∀ i, ¬ p ∣ M*a p+b+h i:= by
   intro p hp i
   rw [show a p = Classical.choose (hadm p hp) by exact dif_pos hp]
   exact Classical.choose_spec (hadm p hp) i
 let z:= Nat.chineseRemainderOfFinset a id W.primeFactors
   (fun p hp => (prime_of_mem_primeFactors hp).ne_zero)
   (fun p hp q hq hpq => (Nat.coprime_primes (prime_of_mem_primeFactors hp)
     (prime_of_mem_primeFactors hq)).mpr hpq)
 let ν:= (M*(z:ℕ)+b) % W
 refine ⟨W, ν, hW, hMW, mod_ltN _ hW, ?_, hpW, ?_, ?_⟩
 · exact ((Nat.mod_modEq _ _).of_dvd hMW).trans (Nat.modEq_modulus_mul_add_iff.mp (ModEq.refl _))
 · intro i
   by_contra hc
   obtain ⟨p, hp, hdiv, hdW⟩:= Nat.Prime.not_coprime_iff_dvd.mp hc
   have hz:(z:ℕ) ≡ a p [MOD p]:= z.2 p (mem_primeFactors.mpr ⟨hp, hdW, hW.ne'⟩)
   have hmod:ν+h i ≡ M*a p+b+h i [MOD p] :=
     (((Nat.mod_modEq _ _).of_dvd hdW).add_right (h i)).trans
       (((hz.mul_left M).add_right b).add_right (h i))
   exact ha p hp i (modEq_zero_iff_dvd.mp (hmod.symm.trans (modEq_zero_iff_dvd.mpr hdiv)))
 · intro p hp hnp i j hij
   by_contra hne
   have hdist:p ∣ Nat.dist (h i) (h j):= by
     obtain hle | hle:= le_total (h i) (h j)
     · rw [Nat.dist_eq_sub_of_le hle]
       exact (Nat.modEq_iff_dvd' hle).mp hij
     · rw [Nat.dist_eq_sub_of_le_right hle]
       exact (Nat.modEq_iff_dvd' hle).mp (Eq.symm hij)
   have hd:δ (i, j) ∣ ∏ ij:ι × ι, δ ij :=
     Finset.dvd_prod_of_mem δ (mem_univF (i, j))
   have hv:δ (i, j) = Nat.dist (h i) (h j):= if_neg hne
   exact hnp (((hv ▸ hdist:p ∣ δ (i, j)).trans hd).trans
     ((dvd_mul_left _ _).trans (dvd_mul_left _ _)))

def Yc3 (n:ℕ):ℝ:= if n.Prime then realLog n else 0

lemma Yw4 {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i, (n i).Prime → realLog (n i) ≤ L) :
   ∑ i:ι, Yc3 (n i) ≤
     (((univF:Finset ι).filter fun i => (n i).Prime).card:ℝ)*L:= by
 unfold Yc3
 rw [← sum_filter]
 calc
   _ ≤ ∑ _i ∈ (univF:Finset ι).filter (fun i => (n i).Prime), L :=
     sum_le_sum (fun i hi => hL i (mem_filter.mp hi).2)
   _ = _:= by rw [sum_const, nsmul_eq_mul]

lemma Zz7 {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0 ≤ L)
   (hlog:∀ n ∈ S, ∀ i, (f n i).Prime → realLog (f n i) ≤ L)
   (h:(r:ℝ)*L*(∑ n ∈ S, u n^2) <
     ∑ n ∈ S, u n^2*∑ i:ι, Yc3 (f n i)) :
   ∃ n ∈ S, r ≤ ((univF:Finset ι).filter fun i => (f n i).Prime).card:= by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [mul_sum]
 refine sum_le_sum (fun n hnS => ?_)
 have hcard:(((univF:Finset ι).filter fun i => (f n i).Prime).card:ℝ) ≤ r :=
   cast_le.mpr (hn n hnS).le
 rw [mul_comm ((r:ℝ)*L)]
 exact mulLeft_le ((Yw4 (f n) (hlog n hnS)).trans
   (mulRight_le hcard hL)) (sq_nonneg _)

lemma Yo3 {M b n N:ℕ} (h:M*N+b < n)
   (hmod:n ≡ b [MOD M]) :
   ∃ x, N < x ∧ n = M*x+b:= by
 have hbn:b ≤ n:= by omega
 obtain ⟨x, hx⟩:= (Nat.modEq_iff_dvd' hbn).mp hmod.symm
 have hnx:n = M*x+b:= by omega
 refine ⟨x, ?_, hnx⟩
 by_contra! hle
 exact (not_le_of_gt h) (hnx ▸ add_le_add_rightN (Nat.mul_le_mul_left _ hle) _)

def Zh8 {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^(((j.val+1:ℕ):ℝ)/L)

def Zk3 {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^((j.val:ℝ)/L)

def logBox {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ :=
 IocF (if j.val = 0 then 0 else ⌊Zk3 R j⌋₊) ⌊Zh8 R j⌋₊

lemma Ym6 {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   Zk3 R j ≤ Zh8 R j:= by
 unfold Zk3 Zh8
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast le_succN j.val) (cast_nonneg L))

lemma Xh9 {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   Zh8 R j ≤ R:= by
 unfold Zh8
 conv_rhs => rw [← rpow_one R]
 exact rpow_le_rpow_of_exponent_le hR ((div_le_one₀ (cast_posN.mpr
   (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))

lemma Xi0 {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   logBox R j ⊆ IocF 0 ⌊R⌋₊:= by
 intro n hn
 obtain ⟨hlo, hhi⟩:= memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt hlo,
   hhi.trans (floor_mono (Xh9 hR j))⟩

lemma Xf7 {L:ℕ} {R:ℝ} (hR:1 ≤ R) {i j:Fin L} (hij:i ≠ j) :
   Disjoint (logBox R i) (logBox R j):= by
 suffices H:∀ a b:Fin L, a < b → Disjoint (logBox R a) (logBox R b) by
   obtain h | h:= lt_or_gt_of_ne hij
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have hab:a.val < b.val:= h
 have hb:b.val ≠ 0:= by omega
 unfold logBox
 rw [if_neg hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply floor_mono
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast Nat.succ_le_of_lt hab) (cast_nonneg L))

lemma Xd1 {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1 ≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i, ((a i).val+1) ≤ L) (hn:∀ i, n i ∈ logBox R (a i)) :
   (∏ i, (n i:ℝ)) ≤ R:= by
 have hR₀:0 < R:= by linarith
 have hexp:(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)) ≤ 1:= by
   rw [← sum_div, div_le_one₀ (cast_posN.mpr hL), ← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _ ≤ ∏ i, Zh8 R (a i):= by
     refine prod_le_prod (fun i _ => cast_nonneg _) (fun i _ => ?_)
     exact (cast_le.mpr (memIocF.mp (hn i)).2).trans
       (floor_le (rpow_nonneg hR₀.le _))
   _ = R^(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos hR₀ _ _).symm
   _ ≤ R:= (rpow_le_rpow_of_exponent_le hR hexp).trans_eq (rpow_one _)

lemma Xd2 {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, 0 ≤ C ∧ ∀ {L:ℕ} (R:ℝ), 1 ≤ R → ∀ j:Fin L,
     |(∑ d ∈ logBox R j, Ze2 W d) -
       (W.totient:ℝ)/(W:ℝ)*realLog R/(L:ℝ)| ≤ C:= by
 obtain ⟨C, hC⟩:= Ym5 hW
 have hC₀:0 ≤ C:= (abs_nonneg _).trans (hC 1 le_rfl)
 refine ⟨2*C, by linarith, fun {L} R hR j => ?_⟩
 have hR₀:0 < R:= by linarith
 have hL:(0:ℝ) < L:= cast_posN.mpr (Nat.zero_lt_of_lt j.isLt)
 have hlo:1 ≤ Zk3 R j :=
   one_le_rpow hR (div_nonneg (cast_nonneg _) hL.le)
 have hhi:1 ≤ Zh8 R j:= hlo.trans (Ym6 hR j)
 let f:ℝ → ℝ:= fun x => ∑ d ∈ IocF 0 ⌊x⌋₊, Ze2 W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (Zh8 R j)-ρ*realLog (Zh8 R j)| ≤ C:= hC _ hhi
 have hl:|f (Zk3 R j)-ρ*realLog (Zk3 R j)| ≤ C:= hC _ hlo
 have hlog:realLog (Zh8 R j)-realLog (Zk3 R j) = realLog R/(L:ℝ):= by
   unfold Zh8 Zk3
   rw [log_rpow hR₀, log_rpow hR₀, Nat.cast_add, cast_one]
   field_simp
   ring
 by_cases hj:j.val = 0
 · have he:realLog (Zh8 R j) = realLog R/(L:ℝ):= by
     unfold Zh8
     rw [log_rpow hR₀, hj]
     push_cast
     ring
   rw [logBox, if_pos hj]
   change |f (Zh8 R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← he]
   exact hh.trans (by linarith)
 · rw [logBox, if_neg hj]
   have he:∑ d ∈ IocF ⌊Zk3 R j⌋₊ ⌊Zh8 R j⌋₊, Ze2 W d =
       f (Zh8 R j)-f (Zk3 R j):= by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (floor_mono (Ym6 hR j)), sum_union
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]
   rw [he]
   change |f (Zh8 R j)-f (Zk3 R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← hlog, mul_sub]
   have he':f (Zh8 R j)-f (Zk3 R j) -
       (ρ*realLog (Zh8 R j)-ρ*realLog (Zk3 R j)) =
       (f (Zh8 R j)-ρ*realLog (Zh8 R j)) -
       (f (Zk3 R j)-ρ*realLog (Zk3 R j)):= by ring
   rw [he']
   have htri:= abs_sub_le (f (Zh8 R j)-ρ*realLog (Zh8 R j)) 0
     (f (Zk3 R j)-ρ*realLog (Zk3 R j))
   simp only [sub_zero, zero_sub, abs_neg] at htri
   exact htri.trans (by linarith only [hh, hl])

def Za0 {T:Finset ℕ} (s:Finset T):ℕ :=
 ∏ p ∈ s, (p:ℕ)

def Zl6 {T:Finset ℕ} (s:Finset T):ℝ :=
 ∏ p ∈ s, localWt p

lemma Yt3 (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ IocF 0 ⌊R⌋₊) :
   (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
     (fun s => Za0 s ∈ A), Zl6 s) =
       ∑ n ∈ A, Ze2 W n:= by
 classical
 let T:= sifted W R
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (fun s => Za0 s ∈ A)
 have hprime:∀ s:Finset T, ∀ p ∈ s.map e, p.Prime:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact Zg0 p.2
 have hndvd:∀ s:Finset T, ∀ p ∈ s.map e, ¬ p ∣ W:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact Zm1 p.2
 have hval (s:Finset T):(∏ p ∈ s.map e, p) = Za0 s:= by rw [prod_map]; rfl
 have hinj:Injective (Za0 (T:= T)):= by
   intro s t hst
   apply Finset.map_injective e
   rw [← primeFactors_prod (hprime s), ← primeFactors_prod (hprime t), hval, hval, hst]
 have hweight (s:Finset T):Ze2 W (Za0 s) = Zl6 s:= by
   rw [← hval s, Zx4 (hprime s) (hndvd s), prod_map]
   rfl
 change (∑ s ∈ S, Zl6 s) = _
 calc
   _ = ∑ s ∈ S, Ze2 W (Za0 s) :=
     sum_congr rfl (fun s _ => (hweight s).symm)
   _ = ∑ n ∈ S.image Za0, Ze2 W n:= (sum_image hinj.injOn).symm
   _ = _:= by
     refine sum_subset (fun n hn => ?_) (fun n hn hnS => ?_)
     · obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hn
       exact (mem_filter.mp hs).2
     · by_contra hne
       have hgood:Squarefree n ∧ n.Coprime W:= by
         by_contra h
         exact hne (by simp [Ze2, h])
       have hsub:n.primeFactors ⊆ T:= by
         intro p hp
         obtain ⟨hp', hpd, hn₀⟩:= mem_primeFactors.mp hp
         exact mem_filter.mpr ⟨memIocF.mpr ⟨hp'.pos,
           (le_of_dvdN (pos_of_ne_zeroN hn₀) hpd).trans (memIocF.mp (hA hn)).2⟩,
           hp', hp'.coprime_iff_not_dvd.mp (hgood.2.coprime_dvd_left hpd)⟩
       let s:Finset T:= T.attach.filter (fun p => (p:ℕ) ∈ n.primeFactors)
       have hs:s.map e = n.primeFactors:= by
         ext p
         constructor
         · intro hx
           obtain ⟨p, hp, rfl⟩:= mem_map.mp hx
           exact (mem_filter.mp hp).2
         · intro hp
           exact mem_map.mpr ⟨⟨p, hsub hp⟩, mem_filter.mpr
             ⟨Finset.mem_attach _ _, hp⟩, rfl⟩
       have hsn:Za0 s = n:= by rw [← hval s, hs, Nat.prod_primeFactors_of_squarefree hgood.1]
       exact hnS (mem_imageF.mpr ⟨s, mem_filter.mpr
         ⟨mem_univF _, hsn.symm ▸ hn⟩, hsn⟩)

def Zn3 {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] :
   (β → Finset ι × Finset ι) ≃ (ι → Finset β × Finset β) where
 toFun a i:= (univF.filter (fun p => i ∈ (a p).1),
   univF.filter (fun p => i ∈ (a p).2))
 invFun b p:= (univF.filter (fun i => p ∈ (b i).1),
   univF.filter (fun i => p ∈ (b i).2))
 left_inv a:= by
   funext p
   apply Prod.ext <;> ext i <;> simp
 right_inv a:= by
   funext i
   apply Prod.ext <;> ext p <;> simp

def Zg4 {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ :=
 if some i = m then
   (if i ∈ a then w else 1)*(if i ∈ b then w else 1)
 else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0

lemma Yo4 {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι) :
   i ∈ Zc8 m a ↔ some i ≠ m ∧ i ∈ a:= by
 cases m <;> simp [Zc8]

lemma Yq4 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι) :
   Zd0 w m (a, b) = ∏ i:ι, Zg4 w m i a b:= by
 classical
 have he:Zc8 m a = Zc8 m b ↔
     ∀ i, some i ≠ m → (i ∈ a ↔ i ∈ b):= by
   rw [Finset.ext_iff]
   simp only [Yo4]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i = m
     · simp [hi]
     · simp [hi, h i hi]
 by_cases h:Zc8 m a = Zc8 m b
 · unfold Zd0
   rw [if_pos h]
   have hpoint:∀ i:ι, Zg4 w m i a b =
       (if i ∈ a then w else 1)*(if some i = m ∧ i ∈ b then w else 1):= by
     intro i
     by_cases hi:some i = m
     · simp [Zg4, hi]
     · simp [Zg4, hi, (he.mp h) i hi]
   simp only [hpoint, prod_mul_distrib]
   rw [← prod_filter, ← prod_filter]
   simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
   have hcard:(univF.filter (fun i:ι => some i = m ∧ i ∈ b)).card =
       b.card-(Zc8 m b).card:= by
     have heq:univF.filter (fun i:ι => some i = m ∧ i ∈ b) =
         b.filter (fun i => some i = m):= by ext i; simp [and_comm]
     rw [heq]
     have herase:b.filter (fun i => some i ≠ m) = Zc8 m b:= by
       ext i
       simp [Yo4, and_comm]
     have hsplit:= Finset.card_filter_add_card_filter_not
       (s:= b) (p:= fun i => some i = m)
     rw [herase] at hsplit
     omega
   rw [hcard, ← pow_add, ← h]
   have hle:(Zc8 m a).card ≤ b.card:= h ▸ card_le_cardF (Zz6 m b)
   congr 1
   omega
 · unfold Zd0
   rw [if_neg h]
   obtain ⟨i, hn⟩:= not_forall.mp (he.not.mp h)
   have hi:some i ≠ m:= fun hi => hn (fun hh => (hh hi).elim)
   have hab:¬ (i ∈ a ↔ i ∈ b):= fun hh => hn (fun _ => hh)
   symm
   exact prod_eq_zero (mem_univF i) (by simp [Zg4, hi, hab])

def Ze0 {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ :=
 if some i = m then (∏ p ∈ st.1, w p)*(∏ p ∈ st.2, w p)
 else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0

lemma Yc4 {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β, Zd0 (w p) m (a p)) =
     ∏ i:ι, Ze0 w m i (Zn3 a i):= by
 classical
 have hc:(∏ p:β, Zd0 (w p) m (a p)) =
     ∏ p:β, ∏ i:ι, Zg4 (w p) m i (a p).1 (a p).2:= by
   exact prod_congr rfl (fun p _ => Yq4 _ _ _ _)
 rw [hc, Finset.prod_comm]
 refine prod_congr rfl (fun i _ => ?_)
 let s:Finset β:= univF.filter (fun p => i ∈ (a p).1)
 let t:Finset β:= univF.filter (fun p => i ∈ (a p).2)
 change (∏ p:β, Zg4 (w p) m i (a p).1 (a p).2) =
   Ze0 w m i (s, t)
 by_cases hi:some i = m
 · simp only [Zg4, Ze0, if_pos hi, prod_mul_distrib]
   rw [← prod_filter, ← prod_filter]
 · simp only [Zg4, Ze0, if_neg hi]
   have he:s = t ↔ ∀ p:β, i ∈ (a p).1 ↔ i ∈ (a p).2:= by
     rw [Finset.ext_iff]
     simp [s, t]
   by_cases h:s = t
   · rw [if_pos h]
     simp only [if_pos (he.mp h _)]
     rw [← prod_filter]
   · rw [if_neg h]
     obtain ⟨p, hp⟩:= not_forall.mp (he.not.mp h)
     exact prod_eq_zero (mem_univF p) (if_neg hp)

lemma Ye7 {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ) :
   (∑ a:β → Finset ι × Finset ι, v (Zn3 a)*∏ p:β, Zd0 (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β, v b*∏ i:ι, Ze0 w m i (b i):= by
 apply sum_equivT Zn3
 intro a
 rw [Yc4]

def Zd3 (N q a:ℕ):Finset ℕ :=
 (rangeF (N+1)).filter (fun n => n ≡ a [MOD q])

lemma Ym7 {N q a:ℕ} (hq:0 < q) :
   N/q ≤ (Zd3 N q a).card ∧ (Zd3 N q a).card ≤ N/q+1:= by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (fun j => q*j+a % q) (fun j hj => ?_) ?_
   · change q*j+a % q ∈ Zd3 N q a
     have hj':= mem_rangeF.mp hj
     have hm:= mod_ltN a hq
     have hmul:q*(j+1) ≤ q*(N/q):= Nat.mul_le_mul_left q (by omega)
     have hle:= div_add_modN N q
     refine mem_filter.mpr ⟨mem_rangeF.mpr ?_, ?_⟩
     · rw [Nat.mul_succ] at hmul
       omega
     · exact (Nat.modEq_modulus_mul_add_iff.mpr (Nat.mod_modEq _ _).symm).symm
   · intro i _ j _ h
     change q*i+a % q = q*j+a % q at h
     have hmul:q*i = q*j:= by omega
     exact Nat.eq_of_mul_eq_mul_left hq hmul
 · rw [← card_range (N/q+1)]
   refine Finset.card_le_card_of_injOn (fun n => n/q) (fun n hn => ?_) ?_
   · have hn':= mem_rangeF.mp (mem_filter.mp hn).1
     exact mem_rangeF.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
   · intro m hm n hn h
     change m/q = n/q at h
     have he:m % q = n % q :=
       (mem_filter.mp hm).2.trans (mem_filter.mp hn).2.symm
     rw [← div_add_modN m q, ← div_add_modN n q, h, he]

lemma Zt4 {x:ℝ} (hx:0 ≤ x) {q a:ℕ} (hq:0 < q) :
   |((Zd3 ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)| ≤ 1:= by
 obtain ⟨hl, hu⟩:= Ym7 (N:= ⌊x⌋₊) (a:= a) hq
 have hnn:0 ≤ x/(q:ℝ):= div_nonneg hx (cast_nonneg q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have hrl:(↑⌊x/(q:ℝ)⌋₊:ℝ) ≤ (Zd3 ⌊x⌋₊ q a).card:= by exact_mod_cast hl
 have hru:((Zd3 ⌊x⌋₊ q a).card:ℝ) ≤ ↑⌊x/(q:ℝ)⌋₊+1:= by exact_mod_cast hu
 rw [abs_le]
 constructor
 · linarith [lt_floor_add_one (x/(q:ℝ))]
 · linarith [floor_le hnn]

lemma Yt4 {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) {q a:ℕ} (hq:0 < q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)| ≤ 2:= by
 have he:Zd3 ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])) = Zd3 ⌊y⌋₊ q a:= by
   ext n
   simp only [Zd3, mem_unionF, mem_filter, mem_rangeF, memIocF]
   have hh:= floor_mono hxy
   constructor
   · rintro (⟨h, hr⟩ | ⟨⟨_, h⟩, hr⟩)
     · exact ⟨by omega, hr⟩
     · exact ⟨by omega, hr⟩
   · rintro ⟨hn, hr⟩
     by_cases hn':n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega, hr⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩
 have hdis:Disjoint (Zd3 ⌊x⌋₊ q a)
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])):= by
   refine disjoint_leftF.mpr (fun n hn hn' => ?_)
   have hl:= mem_rangeF.mp (mem_filter.mp hn).1
   have hh:= (memIocF.mp (mem_filter.mp hn').1).1
   omega
 have heq:= Finset.card_union_of_disjoint hdis
 rw [he] at heq
 have hcast:= congrArg (fun n:ℕ => (n:ℝ)) heq
 push_cast at hcast
 have hdiff:(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ) =
   (((Zd3 ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((Zd3 ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):= by
   rw [sub_div]
   linarith only [hcast]
 rw [hdiff]
 have htri:= abs_sub_le (((Zd3 ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((Zd3 ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (by
   have h:= add_le_add (Zt4 (hx.trans hxy) (a:= a) hq)
     (Zt4 hx (a:= a) hq)
   norm_num at h ⊢
   exact h)

def thetaAP (x:ℝ) (q a:ℕ):ℝ :=
 ∑ p ∈ (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), realLog p

def apError (x:ℝ) (q a:ℕ):ℝ :=
 |thetaAP x q a-x/(q.totient:ℝ)|

def Zt5 (q:ℕ):Finset ℕ :=
 (rangeF (q+2)).filter (fun a => a.Coprime q)

lemma Zs0 (q:ℕ):(Zt5 q).Nonempty :=
 ⟨1, mem_filter.mpr ⟨mem_rangeF.mpr (by omega), Nat.coprime_one_left _⟩⟩

def Zc0 (x:ℝ) (q:ℕ):ℝ :=
 ((Zt5 q).image (apError x q)).max'
   ((Zs0 q).image _)

lemma Zl7 (x:ℝ) (q:ℕ) :
   ∃ a:ℕ, a.Coprime q ∧ Zc0 x q = apError x q a:= by
 have h:= Finset.max'_mem ((Zt5 q).image (apError x q))
   ((Zs0 q).image _)
 obtain ⟨a, ha, he⟩:= mem_imageF.mp h
 exact ⟨a, (mem_filter.mp ha).2, he.symm⟩

lemma Zg1 (x:ℝ) (q:ℕ):0 ≤ Zc0 x q:= by
 obtain ⟨a, -, ha⟩:= Zl7 x q
 exact ha ▸ abs_nonneg _

lemma Yp1 {x:ℝ} {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   apError x q a ≤ Zc0 x q:= by
 have hcop:(a % q).Coprime q:= by
   change Nat.gcd (a % q) q = 1
   rw [← Nat.gcd_rec, Nat.gcd_comm]
   exact ha
 have hamem:a % q ∈ Zt5 q :=
   mem_filter.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)), hcop⟩
 have he:apError x q (a % q) = apError x q a:= by
   unfold apError thetaAP
   have hsets:((rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a % q [MOD q])) =
       (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]):= by
     ext p
     simp only [mem_filter]
     change (_ ∧ _ ∧ p % q = (a % q) % q) ↔ (_ ∧ _ ∧ p % q = a % q)
     rw [Nat.mod_mod]
   rw [hsets]
 rw [← he]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)

lemma Xi1 {x:ℝ} (hx:2 ≤ x) {q a:ℕ} (hq:0 < q)
   (hqx:(q:ℝ) ≤ x) :
   apError x q a ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 have hq':(0:ℝ) < q:= cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:= cast_posN.mpr (totient_pos.mpr hq)
 have hlog:0 ≤ realLog x:= log_nonnegR (by linarith)
 have hpos:0 ≤ thetaAP x q a:= sum_nonneg (fun p _ => log_natCast_nonneg p)
 have hsize:= (abs_le.mp (Zt4 (by linarith:0 ≤ x) (a:= a) hq)).2
 have hsz:((Zd3 ⌊x⌋₊ q a).card:ℝ) ≤ 2*(x/(q.totient:ℝ)):= by
   have h₁:1 ≤ x/(q:ℝ):= (le_div_iff₀ hq').mpr (by simpa using hqx)
   have h₂:x/(q:ℝ) ≤ x/(q.totient:ℝ) :=
     divLeft_le (by linarith) hφ (cast_le.mpr (Nat.totient_le q))
   linarith
 have ht:thetaAP x q a ≤ (2*(x/(q.totient:ℝ)))*realLog x:= by
   have hsub:(rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) ⊆
       Zd3 ⌊x⌋₊ q a:= fun p hp =>
     mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
   apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)).trans
   have hterm:∀ p ∈ Zd3 ⌊x⌋₊ q a, realLog p ≤ realLog x:= by
     intro p hp
     by_cases hp₀:p = 0
     · simpa [hp₀] using hlog
     · have hp':= mem_rangeF.mp (mem_filter.mp hp).1
       exact log_le_log (cast_posN.mpr (pos_of_ne_zeroN hp₀))
         ((cast_le.mpr (Nat.le_of_lt_succ hp')).trans (floor_le (by linarith)))
   calc
     _ ≤ ∑ _p ∈ Zd3 ⌊x⌋₊ q a, realLog x:= sum_le_sum hterm
     _ = ((Zd3 ⌊x⌋₊ q a).card:ℝ)*realLog x:= by simp [nsmul_eq_mul]
     _ ≤ _:= mulRight_le hsz hlog
 unfold apError
 rw [abs_le]
 constructor <;> nlinarith only [hpos, ht, div_nonneg (show 0 ≤ x by linarith) hφ.le,
   mul_nonneg (div_nonneg (show 0 ≤ x by linarith) hφ.le) hlog]

lemma Xb4 {x:ℝ} (hx:2 ≤ x) {q:ℕ} (hq:0 < q)
   (hqx:(q:ℝ) ≤ x) :
   Zc0 x q ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 obtain ⟨a, -, ha⟩:= Zl7 x q
 rw [ha]
 exact Xi1 hx hq hqx

def Ze3:Prop :=
 ∀ A:ℝ, 0 < A → ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x →
   ∀ a:ℕ → ℕ, (∀ q, (a q).Coprime q) →
     ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, apError x q (a q)
       ≤ C*x/realLog x^A

lemma Xf1 {hbv:Ze3} {A:ℝ} (hA:0 < A) :
   ∃ B C:ℝ, ∀ x:ℝ, 2 ≤ x → ∀ Q:ℕ, Q ≤ ⌊sqrtR x/realLog x^B⌋₊ →
     ∑ q ∈ IccF 1 Q, Zc0 x q ≤ C*x/realLog x^A:= by
 obtain ⟨B, C, h⟩:= hbv A hA
 refine ⟨B, C, fun x hx Q hQ => ?_⟩
 choose a ha he using (Zl7 x)
 have hsum:= h x hx a ha
 calc
   _ ≤ ∑ q ∈ IccF 1 ⌊sqrtR x/realLog x^B⌋₊, Zc0 x q :=
     sum_le_sum_of_subset_of_nonneg
       (fun q hq => memIccF.mpr ⟨(memIccF.mp hq).1, (memIccF.mp hq).2.trans hQ⟩)
       (fun q _ _ => Zg1 x q)
   _ ≤ _:= by simp_rw [he]; exact hsum

def Zm3 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ :=
 ∑ a:ι → Fin L, c a*∏ i:ι, (if n i ∈ logBox R (a i) then 1 else 0)

lemma Zs1 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   Zm3 R c n = ∑ a ∈ univF.filter (fun a => ∀ i, n i ∈ logBox R (a i)), c a:= by
 classical
 unfold Zm3
 rw [sum_filter]
 refine sum_congr rfl (fun a _ => ?_)
 by_cases ha:∀ i, n i ∈ logBox R (a i)
 · simp [ha]
 · obtain ⟨i, hi⟩:= not_forall.mp ha
   have he:(∏ j:ι, (if n j ∈ logBox R (a j) then (1:ℝ) else 0)) = 0 :=
     prod_eq_zero (mem_univF i) (if_neg hi)
   rw [he, mul_zero]
   exact (if_neg ha).symm

lemma Zv8 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hc:∀ a, |c a| ≤ C) (n:ι → ℕ) :
   |Zm3 R c n| ≤ C:= by
 classical
 rw [Zs1]
 let S:Finset (ι → Fin L):= univF.filter (fun a => ∀ i, n i ∈ logBox R (a i))
 have hsub:S.card ≤ 1:= by
   apply card_le_one.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (Xf7 hR hn) ((mem_filter.mp ha).2 i)
     ((mem_filter.mp hb).2 i)
 change |∑ a ∈ S, c a| ≤ C
 calc
   _ ≤ ∑ a ∈ S, |c a|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ _a ∈ S, C:= sum_le_sum (fun a _ => hc a)
   _ ≤ C:= by
     rw [sum_const, nsmul_eq_mul]
     exact (mulRight_le (by exact_mod_cast hsub) hC).trans_eq (one_mul _)

lemma Xb5 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0 < L) {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (n:ι → ℕ)
   (hn:R < ∏ i, (n i:ℝ)):Zm3 R c n = 0:= by
 classical
 rw [Zs1]
 refine sum_eq_zero (fun a ha => ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (Xd1 hL hR h (mem_filter.mp ha).2)

lemma Zq4 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {σ δ:Type*} [Fintype σ] [Fintype δ]
   (a b:(ι → σ) → ℝ) (f g:ι → σ → δ → ℝ) (K:ι → δ → ℝ) :
   ∑ z:ι → δ,
     (∑ x:ι → σ, a x*∏ i, f i (x i) (z i)) *
       (∑ y:ι → σ, b y*∏ i, g i (y i) (z i))*∏ i, K i (z i) =
     ∑ x:ι → σ, ∑ y:ι → σ, a x*b y *
       ∏ i, ∑ t:δ, f i (x i) t*g i (y i) t*K i t:= by
 calc
   _ = ∑ z:ι → δ, ∑ x:ι → σ, ∑ y:ι → σ,
       a x*b y*∏ i, (f i (x i) (z i)*g i (y i) (z i)*K i (z i)):= by
     refine sum_congr rfl (fun z _ => ?_)
     rw [sum_mul, sum_mul]
     simp only [mul_sum, sum_mul]
     refine sum_congr rfl (fun x _ => sum_congr rfl (fun y _ => ?_))
     simp only [prod_mul_distrib]
     ring
   _ = _:= by
     rw [sum_comm]
     refine sum_congr rfl (fun x _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun y _ => ?_)
     rw [← mul_sum, ← prod_sumT (fun i t => f i (x i) t*g i (y i) t*K i t)]

def boxMass {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ :=
 ∑ n ∈ logBox R j, Ze2 W n

lemma Ye8 {L W:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   (∑ s:Finset (sifted W R),
     (if Za0 s ∈ logBox R j then 1 else 0)*Zl6 s) =
     boxMass W R j:= by
 simp only [ite_mul, one_mul, zero_mul]
 rw [← sum_filter]
 exact Yt3 W R (logBox R j) (Xi0 hR j)

lemma Yg6 {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (sifted W R) × Finset (sifted W R),
     (if Za0 s.1 ∈ logBox R a then 1 else 0) *
       (if Za0 s.2 ∈ logBox R b then 1 else 0) *
       Ze0 (fun p:sifted W R => localWt p) m i s) =
     if some i = m then boxMass W R a*boxMass W R b
     else if a = b then boxMass W R a else 0:= by
 classical
 let T:= sifted W R
 let f:Finset T → ℝ:= fun s => if Za0 s ∈ logBox R a then 1 else 0
 let g:Finset T → ℝ:= fun s => if Za0 s ∈ logBox R b then 1 else 0
 change (∑ s:Finset T × Finset T, f s.1*g s.2 *
   Ze0 (fun p:T => localWt p) m i s) = _
 rw [sum_prod_type]
 by_cases hi:some i = m
 · simp only [Ze0, if_pos hi]
   have hp:∀ s t:Finset T,
       f s*g t*(Zl6 s*Zl6 t) =
       (f s*Zl6 s)*(g t*Zl6 t):= fun _ _ => by ring
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(Zl6 s*Zl6 t)) = _
   simp_rw [hp]
   rw [← Finset.sum_mul_sum, Ye8 hR a, Ye8 hR b]
 · simp only [Ze0, if_neg hi]
   have hs:∀ s:Finset T,
        (∑ t:Finset T, f s*g t*(if s = t then Zl6 s else 0)) =
          f s*g s*Zl6 s:= by
     intro s
     rw [sum_eq_single s]
     · rw [if_pos rfl]
     · intro t _ ht
       rw [if_neg ht.symm, mul_zero]
     · simp
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(if s = t then Zl6 s else 0)) = _
   simp_rw [hs]
   by_cases hab:a = b
   · subst b
     rw [if_pos rfl, ← Ye8 hR a]
     refine sum_congr rfl (fun s _ => ?_)
     change (if Za0 s ∈ logBox R a then (1:ℝ) else 0) *
         (if Za0 s ∈ logBox R a then (1:ℝ) else 0)*Zl6 s =
       (if Za0 s ∈ logBox R a then (1:ℝ) else 0)*Zl6 s
     split <;> simp
   · rw [if_neg hab]
     refine sum_eq_zero (fun s _ => ?_)
     by_cases ha:Za0 s ∈ logBox R a
     · have hb:Za0 s ∉ logBox R b:= fun hb =>
         disjoint_leftF.mp (Xf7 hR hab) ha hb
       simp [f, g, ha, hb]
     · simp [f, g, ha]

def Za9 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ :=
 ∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0)

lemma Yj3 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:sifted W R → Finset ι × Finset ι,
     (let z':= Zn3 z
      Zm3 R c (fun i => Za0 (z' i).1) *
      Zm3 R c (fun i => Za0 (z' i).2)) *
        ∏ p:sifted W R, Zd0 (localWt p) m (z p)) =
     Za9 c m (boxMass W R):= by
 rw [Ye7 (v:= fun z =>
   Zm3 R c (fun i => Za0 (z i).1) *
   Zm3 R c (fun i => Za0 (z i).2))]
 unfold Zm3 Za9
 let T:= sifted W R
 rw [Zq4 c c
   (fun _ j (s:Finset T × Finset T) => if Za0 s.1 ∈ logBox R j then 1 else 0)
   (fun _ j (s:Finset T × Finset T) => if Za0 s.2 ∈ logBox R j then 1 else 0)
   (fun i => Ze0 (fun p:T => localWt p) m i)]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 congr 1
 exact prod_congr rfl (fun i _ => Yg6 hR m i (a i) (b i))

lemma Xg7 {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
   (hcop:Set.Pairwise (S:Set ι) (fun i j => (q i).Coprime (q j))) (a b:ℕ) :
   a ≡ b [MOD ∏ i ∈ S, q i] ↔ ∀ i ∈ S, a ≡ b [MOD q i]:= by
 induction S using Finset.induction with
 | empty => simp [ModEq, Nat.mod_one]
 | insert i S hi ih =>
   have hsub:Set.Pairwise (S:Set ι) (fun i j => (q i).Coprime (q j)) :=
     hcop.mono (Finset.coe_subset.mpr (Finset.subset_insert i S))
   have hcop':(q i).Coprime (∏ j ∈ S, q j) :=
     Nat.Coprime.prod_right (fun j hj => hcop (mem_insert_selfF i S)
       (mem_insert_of_memF hj) (by
         intro h
         exact hi (h ▸ hj)))
   rw [prod_insert hi, ← Nat.modEq_and_modEq_iff_modEq_mul hcop', ih hsub]
   simp

lemma Yw5 {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (hndvd:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ) :
   ∃ z:ℕ, (∀ n, n ≡ z [MOD W*(∏ p ∈ S, p)] ↔
     n ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ n+a p):= by
 classical
 let L:= insert 0 S
 let q:ℕ → ℕ:= fun p => if p = 0 then W else p
 let r:ℕ → ℕ:= fun p => if p = 0 then ν else p*(a p+1)-a p
 have hzero:0 ∉ S:= fun h => (hp 0 h).ne_zero rfl
 have hq:∀ p ∈ L, q p ≠ 0:= by
   intro p h
   rcases mem_insertF.mp h with (rfl | h)
   · simpa [q] using hW.ne'
   · have hp₀:= (hp p h).ne_zero
     simp [q, hp₀]
 have hcop:Set.Pairwise (L:Set ℕ) (fun p s => (q p).Coprime (q s)):= by
   intro p hpl s hsl hne
   rcases mem_insertF.mp hpl with (rfl | hps) <;>
     rcases mem_insertF.mp hsl with (rfl | hss)
   · exact (hne rfl).elim
   · simpa [q, (hp s hss).ne_zero] using ((hp s hss).coprime_iff_not_dvd.mpr (hndvd s hss)).symm
   · simpa [q, (hp p hps).ne_zero] using (hp p hps).coprime_iff_not_dvd.mpr (hndvd p hps)
   · simpa [q, (hp p hps).ne_zero, (hp s hss).ne_zero] using
       (Nat.coprime_primes (hp p hps) (hp s hss)).mpr hne
 let z:= Nat.chineseRemainderOfFinset r q L hq hcop
 refine ⟨z, fun n => ?_⟩
 have hprod:∏ p ∈ L, q p = W*(∏ p ∈ S, p):= by
   rw [show L = insert 0 S from rfl, prod_insert hzero]
   simp only [q, if_pos rfl]
   congr 1
   exact prod_congr rfl (fun p h => if_neg (hp p h).ne_zero)
 rw [← hprod, Xg7 L q hcop]
 have hpoint:(∀ p ∈ L, n ≡ (z:ℕ) [MOD q p]) ↔ ∀ p ∈ L, n ≡ r p [MOD q p] :=
   ⟨fun h p hp => (h p hp).trans (z.2 p hp), fun h p hp => (h p hp).trans (z.2 p hp).symm⟩
 rw [hpoint]
 have hroot:∀ p ∈ S, (n ≡ r p [MOD q p]) ↔ p ∣ n+a p:= by
   intro p hps
   have pp:= hp p hps
   have hle:a p ≤ p*(a p+1):= by
     have:= Nat.mul_le_mul_right (a p+1) pp.one_le
     omega
   have hdiv:p ∣ r p+a p:= by
     rw [show r p = p*(a p+1)-a p from if_neg pp.ne_zero, Nat.sub_add_cancel hle]
     exact dvd_mul_right _ _
   have hz:= modEq_zero_iff_dvd.mpr hdiv
   change (n ≡ r p [MOD if p = 0 then W else p]) ↔ _
   rw [if_neg pp.ne_zero, ← modEq_zero_iff_dvd]
   exact ⟨fun h => (h.add_right _).trans hz,
     fun h => ModEq.add_right_cancel' _ (h.trans hz.symm)⟩
 constructor
 · intro h
   refine ⟨?_, fun p hp => (hroot p hp).mp (h p (mem_insert_of_memF hp))⟩
   simpa [q, r] using h 0 (mem_insert_selfF _ _)
 · rintro ⟨hn, hs⟩ p hp
   rcases mem_insertF.mp hp with (rfl | hp)
   · simpa [q, r] using hn
   · exact (hroot p hp).mpr (hs p hp)

lemma Ye9 {W ν:ℕ} (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (_:∀ p ∈ S, ¬ p ∣ W) (a:ℕ → ℕ)
   {z c:ℕ} (hz:z ≡ ν [MOD W] ∧ ∀ p ∈ S, p ∣ z+a p)
   (hc:(ν+c).Coprime W)
   (hsep:∀ p ∈ S, a p % p ≠ c % p) :
   (z+c).Coprime (W*∏ p ∈ S, p):= by
 apply (Nat.coprime_mul_iff_right).mpr
 constructor
 · by_contra h
   obtain ⟨p, hpp, hdc, hdW⟩:= Nat.Prime.not_coprime_iff_dvd.mp h
   have hmod:= ((hz.1.of_dvd hdW).add_right c).symm.trans (modEq_zero_iff_dvd.mpr hdc)
   exact hpp.not_dvd_one (Nat.dvd_gcd (modEq_zero_iff_dvd.mp hmod) hdW |>.trans (by rw [hc.gcd_eq_one]))
 · apply Nat.Coprime.prod_right
   intro p hpS
   rw [Nat.coprime_comm, (hp p hpS).coprime_iff_not_dvd]
   intro hdc
   have h₁:= modEq_zero_iff_dvd.mpr (hz.2 p hpS)
   have h₂:= modEq_zero_iff_dvd.mpr hdc
   exact hsep p hpS (ModEq.add_left_cancel' z (h₁.trans h₂.symm))

lemma Xf2 {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   (q a c:ℕ) :
   (∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), Yc3 (n+c)) =
     thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c):= by
 classical
 let P:ℕ → Prop:= fun p => p.Prime ∧ p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).filter
   (fun n => (n+c).Prime)
 have he:(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), Yc3 (n+c)) =
     ∑ n ∈ S, realLog ((n+c:ℕ):ℝ):= by simp only [S, sum_filter, Yc3]
 rw [he]
 have hbij:(∑ n ∈ S, realLog ((n+c:ℕ):ℝ)) = ∑ p ∈ I, realLog p:= by
   refine sum_nbij' (fun n => n+c) (fun p => p-c) ?_ ?_ ?_ ?_ ?_
   · intro n hn
     rcases mem_filter.mp hn with ⟨hn, hprime⟩
     rcases mem_filter.mp hn with ⟨hn, ha⟩
     rcases memIocF.mp hn with ⟨hl, hu⟩
     exact mem_filter.mpr ⟨memIocF.mpr ⟨by omega, by omega⟩,
       hprime, ha.add_right c⟩
   · intro p hp
     obtain ⟨hi, hprime, ha⟩:= mem_filter.mp hp
     obtain ⟨hl, hu⟩:= memIocF.mp hi
     have hpc:p-c+c = p:= by omega
     have hmod:p-c ≡ a [MOD q]:= ModEq.add_right_cancel' c (hpc.symm ▸ ha)
     exact mem_filter.mpr ⟨mem_filter.mpr
       ⟨memIocF.mpr ⟨by omega, by omega⟩, hmod⟩, hpc.symm ▸ hprime⟩
   · intro n _
     omega
   · intro p hp
     have hl:= (memIocF.mp (mem_filter.mp hp).1).1
     omega
   · intro _ _
     rfl
 rw [hbij, thetaAP, thetaAP, Nat.floor_add_natCast hx,
   Nat.floor_add_natCast (hx.trans hxy)]
 let B:= (rangeF (⌊x⌋₊+c+1)).filter P
 let A:= (rangeF (⌊y⌋₊+c+1)).filter P
 change _ = (∑ p ∈ A, realLog p)-∑ p ∈ B, realLog p
 have huu:= floor_mono hxy
 have hu:B ∪ I = A:= by
   ext n
   simp only [B, I, A, mem_unionF, mem_filter, mem_rangeF, memIocF]
   constructor
   · rintro (⟨hl, hp⟩ | ⟨⟨_, hr⟩, hp⟩)
     · exact ⟨by omega, hp⟩
     · exact ⟨by omega, hp⟩
   · rintro ⟨hh, hp⟩
     by_cases h:n ≤ ⌊x⌋₊+c
     · exact Or.inl ⟨by omega, hp⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hp⟩
 have hd:Disjoint B I:= by
   apply disjoint_leftF.mpr
   intro p hp hp'
   have hl:= mem_rangeF.mp (mem_filter.mp hp).1
   have hr:= (memIocF.mp (mem_filter.mp hp').1).1
   omega
 rw [← hu, sum_union hd, add_sub_cancel_left]

lemma Yg7 {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), Yc3 (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     Zc0 (y+c) q+Zc0 (x+c) q:= by
 rw [Xf2 hx hxy]
 have he:thetaAP (y+c) q (a+c)-thetaAP (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [sub_div, add_div, add_div]
   ring
 rw [he]
 have htri:= abs_sub_le
   (thetaAP (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (thetaAP (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (add_le_add (Yp1 hq ha) (Yp1 hq ha))

lemma Zv9 {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card ≤ 1) :
   s = ∅ ∨ ∃ i, s = {i}:= by
 rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i, Finset.Subset.antisymm (fun j hj => mem_singletonF.mpr
     (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩

def Za7 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ :=
 if r.card ≤ 1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0

def Zg8 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card = 1 ∧ Zc8 m (d ∪ e) = d ∪ e
   then (m.elim p (fun _ => p-1))⁻¹ else 0

lemma Zo5 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, Za7 p ∅ d*f d) = f ∅:= by
 rw [sum_eq_single ∅]
 · simp [Za7]
 · intro d _ hd
   have hn:¬d ⊆ ∅:= fun h => hd (Finset.subset_empty.mp h)
   simp [Za7, hn]
 · simp

lemma Zi4 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, Za7 p {i} d*f d) = (p-1)⁻¹*(f ∅-p*f {i}):= by
 classical
 rw [← sum_subset (s₁:= (univF.filter (fun d:Finset ι => d ⊆ {i})))
   (filter_subset _ _)]
 · have he:(univF.filter (fun d:Finset ι => d ⊆ {i})) = {∅, {i}}:= by
     ext d
     simp only [mem_filter, mem_univF, true_and, mem_insertF, mem_singletonF]
     constructor
     · intro hd
       by_cases hi:i ∈ d
       · exact Or.inr (Finset.Subset.antisymm hd (Finset.singleton_subset_iff.mpr hi))
       · exact Or.inl (Finset.eq_empty_iff_forall_notMem.mpr
           (fun j hj => hi ((mem_singletonF.mp (hd hj)) ▸ hj)))
     · rintro (rfl | rfl) <;> simp
   rw [he, sum_insert (by simp), Finset.sum_singleton]
   simp [Za7]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:= fun h => hd (mem_filter.mpr ⟨mem_univF _, h⟩)
   simp [Za7, hn]

lemma Zj7 {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   Zc8 m {i} = if some i = m then ∅ else {i}:= by
 by_cases h:some i = m
 · subst m
   simp [Zc8]
 · cases m with
   | none => simp [Zc8]
   | some j =>
     rw [if_neg h]
     ext a
     have hij:i ≠ j:= fun he => h (congrArg some he)
     simp [Zc8, mem_eraseF, mem_singletonF, and_iff_right_of_imp
       (fun ha:a = i => ha ▸ hij)]

lemma Zq5 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   Zg8 p m (∅:Finset ι) ∅ = 1:= by simp [Zg8]

lemma Zh6 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
   Zg8 p m d e = if some i = m then 0 else (m.elim p (fun _ => p-1))⁻¹:= by
 unfold Zg8
 rw [h, Zj7]
 by_cases hi:some i = m <;> simp [hi]

lemma Xi9 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (hij:i ≠ j) :
   Zg8 p m {i} {j} = 0:= by
 have htwo:({i} ∪ {j}:Finset ι).card = 2:= by
   rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using hij)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:= fun h => by simp [h] at htwo
 unfold Zg8
 rw [if_neg he, if_neg (fun h => by have:= h.1; omega)]

lemma Yj4 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι, ∑ e:Finset ι, Za7 p a d*Za7 p b e *
     Zg8 p m d e) = Zf9 p m (a, b):= by
 classical
 by_cases ha:a.card ≤ 1
 · by_cases hb:b.card ≤ 1
   · let q:= m.elim p (fun _ => p-1)
     let M:= Zg8 p m
     let C:= Za7 (ι:= ι) p
     have hsum:(∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) =
         ∑ d:Finset ι, C a d*(∑ e:Finset ι, C b e*M d e):= by
       refine sum_congr rfl (fun d _ => ?_)
       simp only [mul_sum, mul_assoc]
     change (∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) = _
     rw [hsum]
     rcases Zv9 ha with (rfl | ⟨i, rfl⟩) <;>
       rcases Zv9 hb with (rfl | ⟨j, rfl⟩)
     · cases m <;> simp [C, M, Zo5, Zq5, Zf9, Zc8]
     · dsimp only [C, M]
       rw [Zo5, Zi4, Zq5,
         Zh6 p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j = m <;>
         simp [Zf9, Zj7, h, show Zc8 m (∅:Finset ι) = ∅ by cases m <;> simp [Zc8],
           div_eq_mul_inv] ; ring_nf ; simp
     · dsimp only [C, M]
       rw [Zi4]
       simp_rw [Zo5]
       rw [Zq5, Zh6 p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i = m <;>
         simp [Zf9, Zj7, h, show Zc8 m (∅:Finset ι) = ∅ by cases m <;> simp [Zc8],
           div_eq_mul_inv] ; ring_nf ; simp
     · dsimp only [C, M]
       rw [Zi4]
       simp_rw [Zi4]
       rw [Zq5,
         Zh6 p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         Zh6 p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases hij:i = j
       · subst j
         rw [Zh6 p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i = m <;>
           simp [Zf9, Zj7, hi, div_eq_mul_inv, pow_succ] ; ring
       · rw [Xi9 p m hij]
         by_cases hi:some i = m <;> by_cases hj:some j = m
         · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
         all_goals simp [Zf9, Zj7, hi, hj, Ne.symm hij,
           div_eq_mul_inv, pow_succ] ; ring
   · simp [Za7, Zf9, hb]
 · simp [Za7, Zf9, ha]

def Zb3 {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ :=
 ∑ r:β → Finset ι, y r*∏ j:β, Za7 (p j) (r j) (d j)

def Yx1 (β ι:Type*) :
   ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
 toFun d j:= (d.1 j, d.2 j)
 invFun z:= (fun j => (z j).1, fun j => (z j).2)
 left_inv _:= Prod.ext rfl rfl
 right_inv _:= funext (fun _ => Prod.eta _)

lemma Zx6 {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι, ∑ e:β → Finset ι,
     Zb3 p y d*Zb3 p y e *
       ∏ j:β, Zg8 (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι, y (fun j => (a j).1)*y (fun j => (a j).2) *
       ∏ j:β, Zf9 (p j) m (a j):= by
 classical
 rw [← Fintype.sum_prod_type' (fun (d e:β → Finset ι) =>
   Zb3 p y d*Zb3 p y e *
     ∏ j:β, Zg8 (p j) m (d j) (e j))]
 calc
   (∑ d:(β → Finset ι) × (β → Finset ι), Zb3 p y d.1 *
     Zb3 p y d.2*∏ j:β, Zg8 (p j) m (d.1 j) (d.2 j)) =
       ∑ z:β → Finset ι × Finset ι,
         Zb3 p y (fun j => (z j).1)*Zb3 p y (fun j => (z j).2) *
           ∏ j:β, Zg8 (p j) m (z j).1 (z j).2:= by
     exact sum_equivT (Yx1 β ι) _ _ (fun _ => rfl)
   _ = ∑ r:β → Finset ι, ∑ s:β → Finset ι, y r*y s *
       ∏ j:β, Zf9 (p j) m (r j, s j):= by
     unfold Zb3
     rw [Zq4 y y
       (fun j r (z:Finset ι × Finset ι) => Za7 (p j) r z.1)
       (fun j s (z:Finset ι × Finset ι) => Za7 (p j) s z.2)
       (fun j z => Zg8 (p j) m z.1 z.2)]
     refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
     congr 1
     refine prod_congr rfl (fun j _ => ?_)
     rw [sum_prod_type]
     exact Yj4 (p j) m (r j) (s j)
   _ = _:= by
     rw [← Fintype.sum_prod_type' (fun (r s:β → Finset ι) =>
       y r*y s*∏ j:β, Zf9 (p j) m (r j, s j))]
     exact sum_equivT (Yx1 β ι) _ _ (fun _ => rfl)

def Zt6 {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β → Finset ι) (i:ι):Finset β :=
 univF.filter (fun p => i ∈ a p)

def Ze4 {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T → Finset ι):Finset T :=
 univF.filter (fun p => a p ≠ ∅)

lemma Xf8 {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {s t:Finset T} (hst:s ⊆ t) :
   Za0 s ≤ Za0 t :=
 Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _ => hT p p.2)

lemma Yw6 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p) (a:T → Finset ι) :
   Za0 (Ze4 a) ≤
     ∏ i:ι, Za0 (Zt6 a i):= by
 classical
 unfold Za0 Ze4 Zt6
 simp only [prod_filter]
 rw [Finset.prod_comm]
 refine Finset.prod_le_prod' (fun p _ => ?_)
 rw [← prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
 by_cases h:a p = ∅
 · simp [h]
 · rw [if_pos h]
   have hc:1 ≤ (a p).card:= Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr h)
   exact (pow_one (p:ℕ)).symm.trans_le
     (Nat.pow_le_pow_right (hT p p.2) hc)

def Zf2 {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ :=
 Zm3 R c (fun i => Za0 (Zt6 a i))

lemma Yh8 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1 ≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0)
   {r:T → Finset ι} (hr:Zf2 R c r ≠ 0) :
   (Za0 (Ze4 r):ℝ) ≤ R:= by
 by_contra! h
 apply hr
 unfold Zf2
 apply Xb5 hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast Yw6 hT r

lemma Zt7 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r, y r ≠ 0 → (Za0 (Ze4 r):ℝ) ≤ R)
   {d:T → Finset ι} (hd:Zb3 (fun p:T => (p:ℕ)) y d ≠ 0) :
   (∀ p, (d p).card ≤ 1) ∧ (Za0 (Ze4 d):ℝ) ≤ R:= by
 classical
 obtain ⟨r, hr⟩:∃ r:T → Finset ι, y r*∏ p:T,
     Za7 (p:ℕ) (r p) (d p) ≠ 0:= by
   by_contra! hh
   exact hd (sum_eq_zero (fun r _ => hh r))
 have hr₁:∀ p:T, (r p).card ≤ 1 ∧ d p ⊆ r p:= by
   intro p
   by_contra h
   have hzero:Za7 (p:ℕ) (r p) (d p) = 0:= if_neg h
   exact hr (by rw [prod_eq_zero (mem_univF p) hzero, mul_zero])
 have hr₂:y r ≠ 0:= fun h => hr (by rw [h, zero_mul])
 have hsub:Ze4 d ⊆ Ze4 r:= by
   intro p hp
   have hd':= (mem_filter.mp hp).2
   apply mem_filter.mpr
   refine ⟨mem_univF _, fun he => ?_⟩
   exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
 exact ⟨fun p => (card_le_cardF (hr₁ p).2).trans (hr₁ p).1,
   (cast_le.mpr (Xf8 hT hsub)).trans (hy r hr₂)⟩

def Zi5 (W L:ℕ) (R:ℝ):ℝ :=
 ((W.totient:ℝ)/(W:ℝ))*realLog R/(L:ℝ)

lemma Yt5 {W L:ℕ} (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < Zi5 W L R :=
 div_pos (mul_pos (div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)

lemma Zm7 {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   Tendsto (Zi5 W L) atTop atTop:= by
 have hρ:(0:ℝ) < W.totient/(W:ℝ) :=
   div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW)
 have ht:= tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)

lemma Zq6 {W L:ℕ} (hW:0 < W) (j:Fin L) :
   Tendsto (fun R:ℝ => boxMass W R j/Zi5 W L R) atTop (𝓝 1):= by
 obtain ⟨C, _, hC⟩:= Xd2 hW
 have hL:0 < L:= Nat.zero_lt_of_lt j.isLt
 have habs:∀ᶠ R:ℝ in atTop, |boxMass W R j-Zi5 W L R| ≤ C:= by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (fun R:ℝ =>
     (boxMass W R j-Zi5 W L R)/Zi5 W L R) atTop (𝓝 0) :=
   tendsto_bdd_div_atTop_nhds_zero
     (habs.mono (fun t h => (abs_le.mp h).1))
     (habs.mono (fun t h => (abs_le.mp h).2))
     (Zm7 hW hL)
 have ht':= ht.add (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(fun R:ℝ => (boxMass W R j-Zi5 W L R)/Zi5 W L R+1)
     =ᶠ[atTop] (fun R:ℝ => boxMass W R j/Zi5 W L R):= by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div, div_self (Yt5 hW hL hR).ne', sub_add_cancel]
 simpa only [zero_add] using ht'.congr' he

def Zh4 {ι:Type*} [Fintype ι] (m:Option ι):ℕ :=
 Fintype.card ι+m.elim 0 (fun _ => 1)

lemma Yz4 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   Za9 c m (fun j => u*x j) =
     u^Zh4 m*Za9 c m x:= by
 classical
 have hprod:(∏ i:ι, u*(if some i = m then u else 1)) = u^Zh4 m:= by
   rw [prod_mul_distrib, prod_const, card_univ]
   cases m with
   | none => simp [Zh4]
   | some j =>
     rw [show (∏ i:ι, if some i = some j then u else 1) = u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [Zh4, pow_succ]
 unfold Za9
 simp only [mul_sum]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 have hpoint:∀ i:ι,
     (if some i = m then (u*x (a i))*(u*x (b i))
       else if a i = b i then u*x (a i) else 0) =
     (u*(if some i = m then u else 1)) *
       (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0):= by
   intro i
   by_cases hi:some i = m
   · simp only [hi, if_true]
     ring
   · by_cases hab:a i = b i <;> simp [hi, hab]
 simp only [hpoint, prod_mul_distrib, hprod]
 ring

lemma Yc5 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (fun R:ℝ => Za9 c m (fun j => boxMass W R j/Zi5 W L R))
     atTop (𝓝 (Za9 c m (fun _ => 1))):= by
 unfold Za9
 apply tendsto_finsetSum _ (fun a _ => ?_)
 apply tendsto_finsetSum _ (fun b _ => ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _ => ?_)
 have h₁:= Zq6 hW (a i)
 have h₂:= Zq6 hW (b i)
 by_cases hi:some i = m
 · simpa only [hi, if_true] using h₁.mul h₂
 · by_cases hab:a i = b i
   · simpa only [hi, if_false, hab, if_true] using h₁
   · simpa only [hi, if_false, hab] using
       (tendsto_const_nhds (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))

lemma Yq5 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) :
   Za9 c (none:Option ι) (fun _ => 1) = ∑ a:ι → Fin L, (c a)^2:= by
 classical
 unfold Za9
 simp only [Option.some_ne_none, if_false]
 refine sum_congr rfl (fun a _ => ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have hne:¬ ∀ i, a i = b i:= fun h => hb (funext h).symm
   obtain ⟨i, hi⟩:= not_forall.mp hne
   rw [prod_eq_zero (mem_univF i) (if_neg hi), mul_zero]
 · simp

lemma Ym8 {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
   (a:ι → σ) (m:ι) (c:(ι → σ) → ℝ) :
   (∑ b ∈ (univF:Finset (ι → σ)).filter (fun b => ∀ i, i ≠ m → a i = b i), c b) =
     ∑ j:σ, c (update a m j):= by
 classical
 refine sum_nbij' (fun b:ι → σ => b m) (update a m) ?_ ?_ ?_ ?_ ?_
 · simp
 · intro j _
   exact mem_filter.mpr ⟨mem_univF _, fun i hi => (update_of_ne hi j a).symm⟩
 · intro b hb
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact (mem_filter.mp hb).2 i hi
 · simp
 · intro b hb
   congr
   funext i
   by_cases hi:i = m
   · subst i
     simp
   · rw [update_of_ne hi]
     exact ((mem_filter.mp hb).2 i hi).symm

lemma Yq6 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   Za9 c (some m) (fun _ => 1) =
     ∑ a ∈ (univF:Finset (ι → Fin L)).filter (fun a => a m = j₀),
       (∑ j:Fin L, c (update a m j))^2:= by
 classical
 unfold Za9
 have hprod (a b:ι → Fin L) :
     (∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) =
       if ∀ i, i ≠ m → a i = b i then 1 else 0:= by
   by_cases h:∀ i, i ≠ m → a i = b i
   · rw [if_pos h]
     apply Finset.prod_eq_one
     intro i _
     by_cases hi:i = m
     · simp [hi]
     · simp [hi, h i hi]
   · rw [if_neg h]
     obtain ⟨i, hh⟩:= not_forall.mp h
     have hi:i ≠ m:= fun he => hh (fun hn => (hn he).elim)
     have hab:a i ≠ b i:= fun he => hh (fun _ => he)
     exact prod_eq_zero (mem_univF i) (by simp [hi, hab])
 change (∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = some m then (1:ℝ)*1 else if a i = b i then 1 else 0)) = _
 simp_rw [hprod, mul_assoc, ← mul_sum]
 have hinner (a:ι → Fin L) :
     (∑ b:ι → Fin L, c b*(if ∀ i, i ≠ m → a i = b i then 1 else 0)) =
       ∑ j:Fin L, c (update a m j):= by
   simp only [mul_ite, mul_one, mul_zero]
   rw [← sum_filter]
   exact Ym8 a m c
 simp_rw [hinner]
 let U:= (univF:Finset (ι → Fin L)).filter (fun a => a m = j₀)
 let e:(ι → Fin L) ≃ U × Fin L :=
   { toFun:= fun a => (⟨update a m j₀, by simp [U]⟩, a m)
     invFun:= fun af => update af.1 m af.2
     left_inv:= fun a => by
       funext i
       by_cases hi:i = m <;> simp [hi, update_of_ne]
     right_inv:= fun af => by
       apply Prod.ext
       · apply Subtype.ext
         funext i
         have ha:(af.1:ι → Fin L) m = j₀:= (mem_filter.mp af.1.2).2
         by_cases hi:i = m <;> simp [hi, ha, update_of_ne]
       · simp }
 have heq:(∑ a:ι → Fin L, c a*∑ j:Fin L, c (update a m j)) =
     ∑ af:U × Fin L, c (update af.1 m af.2) *
       ∑ j:Fin L, c (update af.1 m j):= by
   apply sum_equivT e
   intro a
   change c a*(∑ j:Fin L, c (update a m j)) =
     c (update (update a m j₀) m (a m)) *
       ∑ j:Fin L, c (update (update a m j₀) m j)
   simp [Function.update_idem]
 rw [heq, sum_prod_type]
 change _ = ∑ a ∈ U, _
 rw [Finset.sum_subtype U (fun _ => Iff.rfl)]
 refine sum_congr rfl (fun a _ => ?_)
 change (∑ y:Fin L, c (update (a:ι → Fin L) m y) *
   ∑ j:Fin L, c (update (a:ι → Fin L) m j)) = _
 rw [← sum_mul, pow_two]

lemma Yg8 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2 ≤ p) (d:Finset ι) :
   (∑ r:Finset ι, |Za7 p r d|) ≤ (1+(p-1)⁻¹)^Fintype.card ι:= by
 classical
 let w:= (p-1)⁻¹
 have hw:0 ≤ w:= inv_nonneg.mpr (by linarith)
 by_cases hd:d.card ≤ 1
 · rcases Zv9 hd with (rfl | ⟨i, rfl⟩)
   · rw [← Zr4 w]
     refine sum_le_sum (fun r _ => ?_)
     unfold Za7
     split
     · rw [Finset.card_empty, pow_zero, mul_one, abs_of_nonneg (pow_nonneg hw _)]
     · rw [abs_zero]
       exact pow_nonneg hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p = 1+w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
         ring
       simp only [Za7, Finset.card_singleton, le_refl, and_self,
         if_true, pow_one, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (p-1)⁻¹ from hw), abs_of_nonneg (show 0 ≤ p by linarith)]
       change w*p ≤ (1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card ≤ 1 ∧ ({i}:Finset ι) ⊆ r):= by
         rintro ⟨hc, hsub⟩
         exact hr (Finset.eq_of_subset_of_card_le hsub (by simpa using hc)).symm
       rw [Za7, if_neg h, abs_zero]
     · simp
 · have hz:∀ r:Finset ι, Za7 p r d = 0:= by
     intro r
     unfold Za7
     rw [if_neg (fun h => hd ((card_le_cardF h.2).trans h.1))]
   simp only [hz, abs_zero, Finset.sum_const_zero]
   exact pow_nonneg (by linarith) _

lemma Yq7 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hy:∀ r, |y r| ≤ C) (d:T → Finset ι) :
   |Zb3 (fun p:T => (p:ℕ)) y d| ≤
     C*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 unfold Zb3
 calc
     _ ≤ ∑ r:T → Finset ι, |y r*∏ p:T, Za7 (p:ℕ) (r p) (d p)| :=
       abs_sum_le_sum_abs _ _
     _ ≤ ∑ r:T → Finset ι, C*∏ p:T, |Za7 (p:ℕ) (r p) (d p)|:= by
       refine sum_le_sum (fun r _ => ?_)
       rw [abs_mul, Finset.abs_prod]
       exact mulRight_le (hy r) (prod_nonneg (fun _ _ => abs_nonneg _))
     _ = C*∏ p:T, (∑ a:Finset ι, |Za7 (p:ℕ) a (d p)|):= by
       rw [← mul_sum, ← prod_sumT (fun (p:T) (r:Finset ι) =>
         |Za7 (p:ℕ) r (d p)|)]
     _ ≤ _:= by
       rw [← prod_pow]
       apply mulLeft_le _ hC
       refine prod_le_prod (fun p _ => sum_nonneg (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
       exact Yg8 (by exact_mod_cast hT p p.2) (d p)

lemma Ym9 {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p)
   (s t:Finset T) :
   Za0 (s ∪ t) ≤ Za0 s*Za0 t:= by
 classical
 have he:= Finset.prod_union_inter (s₁:= s) (s₂:= t) (f:= fun p:T => (p:ℕ))
 change Za0 (s ∪ t)*Za0 (s ∩ t) =
   Za0 s*Za0 t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (prod_pos (fun p _ => hT p p.2))

lemma Yw7 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) {R:ℝ} (hR:0 ≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d ∈ S, (∀ p, (d p).card ≤ 1) ∧ (Za0 (Ze4 d):ℝ) ≤ R) :
   (S.card:ℝ) ≤ R*(∏ p:T, (1+localWt p))^Fintype.card ι:= by
 classical
 let g:T → Finset ι → ℝ:= fun p d => (localWt p)^d.card
 have hlocal:∀ p:T, 0 ≤ localWt p:= by
   intro p
   have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
   exact inv_nonneg.mpr (by linarith)
 calc
   _ = ∑ _d ∈ S, (1:ℝ):= by simp
   _ ≤ ∑ d ∈ S, R*∏ p:T, g p (d p):= by
     refine sum_le_sum (fun d hd => ?_)
     obtain ⟨hvalid, hR'⟩:= hS d hd
     have hpos:(0:ℝ) < Za0 (Ze4 d):= by exact cast_posN.mpr (prod_pos (fun p _ => by have:= hT p p.2; omega))
     have hprod:((Za0 (Ze4 d):ℕ):ℝ)⁻¹ ≤ ∏ p:T, g p (d p):= by
       rw [Za0, cast_prod, ← prod_inv_distrib, Ze4, prod_filter]
       refine prod_le_prod (fun p _ => by split <;> positivity) (fun p _ => ?_)
       by_cases hp:d p = ∅
       · simp [hp, g]
       · have hc:(d p).card = 1:= le_antisymm (hvalid p)
           (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp only [if_pos hp, g, hc, pow_one]
         have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1 = (Za0 (Ze4 d):ℝ) *
           (Za0 (Ze4 d):ℝ)⁻¹:= (mul_inv_cancel₀ hpos.ne').symm
       _ ≤ R*(∏ p:T, g p (d p)):= mul_le_mul hR' hprod (inv_nonneg.mpr hpos.le) hR
   _ ≤ ∑ d:T → Finset ι, R*∏ p:T, g p (d p) :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ =>
       mul_nonneg hR (prod_nonneg (fun p _ => pow_nonneg (hlocal p) _)))
   _ = _:= by
     rw [← mul_sum, ← prod_sumT g, ← prod_pow]
     simp only [g, Zr4]

def Zk4 {ι:Type*} {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:= by
 classical
 exact if ∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i then 1 else 0

lemma Xi2 {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   Zk4 h n d*Zk4 h n e =
     Zk4 h n (fun p => d p ∪ e p):= by
 classical
 have he:(∀ p:T, ∀ i ∈ d p ∪ e p, (p:ℕ) ∣ n+h i) ↔
     (∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i) ∧ (∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i):= by
   constructor
   · exact fun hh => ⟨fun p i hi => hh p i (Finset.mem_union_left _ hi),
       fun p i hi => hh p i (Finset.mem_union_right _ hi)⟩
   · rintro ⟨hd, he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold Zk4
 by_cases hd:∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i
 · by_cases he':∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i
   · rw [if_pos hd, if_pos he', if_pos (he.mpr ⟨hd, he'⟩), one_mul]
   · rw [if_pos hd, if_neg he', if_neg (fun h => he' (he.mp h).2), mul_zero]
 · rw [if_neg hd, if_neg (fun h => hd (he.mp h).1), zero_mul]

def Zc9 {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ :=
 m.elim 1 (fun i => Yc3 (n+h i))

def Zo6 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ :=
 ∑ d:T → Finset ι, coeff d*Zk4 h n d

lemma Yf0 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n ∈ S, Zo6 h coeff n^2*Zc9 h m n) =
     ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
       ∑ n ∈ S, Zk4 h n (fun p => d p ∪ e p)*Zc9 h m n:= by
 classical
 calc
   _ = ∑ n ∈ S, ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
         (Zk4 h n (fun p => d p ∪ e p)*Zc9 h m n):= by
     refine sum_congr rfl (fun n _ => ?_)
     rw [pow_two, Zo6, Finset.sum_mul_sum, sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
     rw [← Xi2]
     ring
   _ = _:= by
     rw [sum_comm]
     refine sum_congr rfl (fun d _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun e _ => ?_)
     rw [mul_sum]

def selMod {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T → Finset ι):ℕ :=
 W*Za0 (Ze4 d)

lemma Xh0 {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hndvd:∀ p ∈ T, ¬ p ∣ W) (s:Finset T) :
   (W*Za0 s).totient = W.totient*∏ p ∈ s, ((p:ℕ)-1):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hmap:Za0 s = ∏ p ∈ s.map e, p:= by rw [prod_map]; rfl
 have hprime:∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have hcop:W.Coprime (Za0 s) :=
   Nat.Coprime.prod_right (fun p _ => ((hp p p.2).coprime_iff_not_dvd.mpr (hndvd p p.2)).symm)
 rw [Nat.totient_mul hcop, hmap, Nat.totient_eq_div_primeFactors_mul (∏ p ∈ s.map e, p),
   primeFactors_prod hprime, Nat.div_self (prod_pos (fun p hp => (hprime p hp).pos)),
   one_mul, prod_map]
 rfl

lemma Xj7 {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (d:T → Finset ι) :
   0 < selMod W d :=
 mul_posN hW (prod_pos (fun p _ => (hp p p.2).pos))

def Zh1 {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ :=
 m.elim 2 (fun i => Zc0 (y+h i) q+Zc0 (x+h i) q)

lemma Yt6 {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0 ≤ Zh1 h m x y q:= by
 cases m with
 | none => norm_num [Zh1]
 | some i => exact add_nonneg (Zg1 _ _) (Zg1 _ _)

lemma Yt7 {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ sifted W R, Injective (fun i => h i % p))
   (m:Option ι) (d:sifted W R → Finset ι) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
     Zk4 h n d*Zc9 h m n) -
     ((y-x)/(m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))) *
     (∏ p:sifted W R, Zg8 (p:ℕ) m (d p) ∅)| ≤
     Zh1 h m x y (selMod W d):= by
 classical
 let T:= sifted W R
 let P:= Ze4 d
 let Q:= selMod W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hp:∀ p ∈ T, p.Prime:= fun p hp => Zg0 hp
 have hn:∀ p ∈ T, ¬ p ∣ W:= fun p hp => Zm1 hp
 by_cases hg:∀ p:T, (d p).card ≤ 1 ∧ Zc8 m (d p) = d p
 · let iₚ:(p:T) → p ∈ P → ι:= fun p hp =>
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose
   have hip (p:T) (hp:p ∈ P):iₚ p hp ∈ d p :=
     (nonempty_iff_ne_emptyF.mpr (mem_filter.mp hp).2).choose_spec
   let a:ℕ → ℕ:= fun p =>
     if hp:p ∈ T then if hs:(⟨p, hp⟩:T) ∈ P then h (iₚ _ hs) else 0 else 0
   have ha (p:T) (hs:p ∈ P):a p = h (iₚ p hs):= by
     unfold a
     rw [dif_pos p.2, dif_pos hs]
   have hQ:Q = W*∏ p ∈ P.map e, p:= by
     rw [prod_map]
     rfl
   obtain ⟨z, hz⟩:= Yw5 (ν:= ν) hW (P.map e)
     (fun p hp' => by obtain ⟨p, _, rfl⟩:= mem_map.mp hp'; exact hp p p.2)
     (fun p hp' => by obtain ⟨p, _, rfl⟩:= mem_map.mp hp'; exact hn p p.2) a
   rw [← hQ] at hz
   have hroot:∀ n:ℕ,
       (∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) ↔
         ∀ p ∈ P.map e, p ∣ n+a p:= by
     intro n
     constructor
     · intro hh p hp'
       obtain ⟨p, hs, rfl⟩:= mem_map.mp hp'
       change (p:ℕ) ∣ n+a p
       rw [ha p hs]
       exact hh p _ (hip p hs)
     · intro hh p j hj
       have hs:p ∈ P:= mem_filter.mpr ⟨mem_univF _,
         fun h => by simp [h] at hj⟩
       have hdiv:= hh p (Finset.mem_map_of_mem _ hs)
       rw [ha p hs] at hdiv
       rwa [card_le_one.mp (hg p).1 _ (hip p hs) _ hj] at hdiv
   have hsum:(∑ n ∈ I, Zk4 h n d*Zc9 h m n) =
       ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]), Zc9 h m n:= by
     have heq:I.filter (fun n => ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]):= by
       ext n
       simp only [I, mem_filter, hroot, hz, and_assoc]
     simp only [Zk4, ite_mul, one_mul, zero_mul]
     rw [← sum_filter, heq]
   have hmean:(∏ p:T, Zg8 (p:ℕ) m (d p) ∅) =
       ∏ p ∈ P, (m.elim (p:ℝ) (fun _ => (p:ℝ)-1))⁻¹:= by
     rw [show P = univF.filter (fun p => d p ≠ ∅) from rfl, prod_filter]
     refine prod_congr rfl (fun p _ => ?_)
     by_cases hu:d p = ∅
     · simp [hu, Zq5]
     · have hc:(d p).card = 1:= le_antisymm (hg p).1
         (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [Zg8, hu, hc, (hg p).2]
   rw [hsum, hmean]
   have hQpos:= Xj7 hW hp d
   cases m with
   | none =>
     simp only [Zc9, Zh1, Option.elim_none, sum_const, nsmul_eq_mul, mul_one]
     have hscale:(y-x)/(W:ℝ)*∏ p ∈ P, (↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       simp only [Q, selMod, Za0, P, cast_mul, cast_prod]
     rw [hscale]
     exact Yt4 hx hxy hQpos
   | some j =>
     simp only [Zc9, Zh1, Option.elim_some]
     have hscale:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       rw [show Q = W*Za0 P from rfl, Xh0 hp hn,
         cast_mul, cast_prod]
       congr 1
       apply congrArg (fun x:ℝ => (W.totient:ℝ)*x)
       exact prod_congr rfl (fun p _ => by rw [cast_subN (hp p p.2).one_le, cast_one])
     rw [hscale]
     apply Yg7 hx hxy hQpos
     change (z+h j).Coprime Q
     rw [hQ]
     have hzm:= (hz z).mp (ModEq.refl _)
     apply Ye9 _ (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hp p p.2) (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hn p p.2) a hzm (hcop j)
     intro p hs
     obtain ⟨p, hp', rfl⟩:= mem_map.mp hs
     change a p % (p:ℕ) ≠ h j % (p:ℕ)
     rw [ha p hp']
     intro he
     have hj:iₚ p hp' = j:= hsep p p.2 he
     have hi:= hip p hp'
     rw [hj, ← (hg p).2, Yo4] at hi
     exact hi.1 rfl
 · obtain ⟨p, hpbad⟩:= not_forall.mp hg
   have hne:d p ≠ ∅:= by
     intro h
     apply hpbad
     rw [h]
     cases m <;> simp [Zc8]
   have hpzero:Zg8 (p:ℕ) m (d p) ∅ = 0:= by
     simp only [Zg8, Finset.union_empty, if_neg hne]
     rw [if_neg (fun hh => hpbad ⟨hh.1.le, hh.2⟩)]
   have hzero:∑ n ∈ I, Zk4 h n d*Zc9 h m n = 0:= by
     refine sum_eq_zero (fun n hnI => ?_)
     by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
     · rw [Zk4, if_pos hs, one_mul]
       have hc:(d p).card ≤ 1:= card_le_one.mpr (fun i hi j hj => by
         apply hsep p p.2
         exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have hmask:Zc8 m (d p) ≠ d p:= fun he => hpbad ⟨hc, he⟩
       cases m with
       | none => exact (hmask rfl).elim
       | some j =>
         have hj:j ∈ d p:= by
           by_contra h
           exact hmask (erase_eq_of_notMem h)
         have hdvd:= hs p j hj
         have hnlarge:x < (n:ℝ) :=
           (Nat.floor_lt hx).mp (memIocF.mp (mem_filter.mp hnI).1).1
         have hpR:((p:ℕ):ℝ) ≤ R :=
           (cast_le.mpr (memIocF.mp (mem_of_mem_filter _ p.2)).2).trans
             (floor_le (by
               by_contra! hneg
               have h0:= Nat.floor_eq_zero.mpr (show R < 1 by linarith)
               have hmem:= (memIocF.mp (mem_of_mem_filter _ p.2)).2
               have hpos:= (hp p p.2).pos
               omega))
         have hlt:(p:ℕ) < n+h j:= by
           have hpn:(p:ℕ) < n:= by exact_mod_cast hpR.trans_lt (hRx.trans_lt hnlarge)
           omega
         have hnprime:¬ (n+h j).Prime:= by
           intro hprime
           rcases (Nat.dvd_prime hprime).mp hdvd with h1 | he
           · exact (hp p p.2).ne_one h1
           · omega
         exact if_neg hnprime
     · rw [Zk4, if_neg hs, zero_mul]
   rw [hzero, prod_eq_zero (mem_univF p) hpzero, mul_zero, sub_zero, abs_zero]
   exact Yt6 _ _ _ _ _

lemma Xf9 {α:Type*} [Fintype α] (coeff:α → ℝ)
   (obs pred err:α × α → ℝ) {B:ℝ} (hB:0 ≤ B) (hc:∀ d, |coeff d| ≤ B)
   (he:∀ d, |obs d-pred d| ≤ err d) :
   |(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     ∑ d:α × α, coeff d.1*coeff d.2*pred d| ≤
     B^2*∑ d ∈ (univF.filter (fun d => coeff d ≠ 0)) ×ˢ
       (univF.filter (fun d => coeff d ≠ 0)), err d:= by
 classical
 let S:= (univF:Finset α).filter (fun d => coeff d ≠ 0)
 let f:α × α → ℝ:= fun d => coeff d.1*coeff d.2*(obs d-pred d)
 have hdiff:(∑ d:α × α, coeff d.1*coeff d.2*obs d) -
     (∑ d:α × α, coeff d.1*coeff d.2*pred d) = ∑ d:α × α, f d:= by
   rw [← sum_sub_distrib]
   exact sum_congr rfl (fun _ _ => (mul_sub ..).symm)
 rw [hdiff, ← sum_subset (s₁:= S ×ˢ S) (s₂:= univF) (subset_univ _)]
 · calc
     _ ≤ ∑ d ∈ S ×ˢ S, |f d|:= abs_sum_le_sum_abs _ _
     _ ≤ ∑ d ∈ S ×ˢ S, B^2*err d:= by
       refine sum_le_sum (fun d _ => ?_)
       simp only [f, abs_mul, pow_two]
       exact mul_le_mul (mul_le_mul (hc _) (hc _) (abs_nonneg _) hB) (he d) (abs_nonneg _)
         (mul_nonneg hB hB)
     _ = _:= (mul_sum ..).symm
 · intro d _ hd
   have hzero:coeff d.1 = 0 ∨ coeff d.2 = 0:= by
     by_contra! hn
     exact hd (mem_productF.mpr ⟨mem_filter.mpr ⟨mem_univF _, hn.1⟩,
       mem_filter.mpr ⟨mem_univF _, hn.2⟩⟩)
   rcases hzero with h | h <;> simp [f, h]

lemma Xg8 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι) :
   Zg8 p m d e = Zg8 p m (d ∪ e) ∅:= by
 simp only [Zg8, Finset.union_empty]

def Ze7 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(sifted W R → Finset ι) → ℝ) (m:Option ι):ℝ :=
 ∑ a:sifted W R → Finset ι × Finset ι, y (fun p => (a p).1)*y (fun p => (a p).2) *
   ∏ p:sifted W R, Zf9 (p:ℕ) m (a p)

set_option maxHeartbeats 1500000 in
lemma Yc6 {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ sifted W R, Injective (fun i => h i % p))
   (a:(sifted W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0 ≤ B)
   (hcoeff:∀ d, |Zb3 (fun p:sifted W R => (p:ℕ)) a d| ≤ B) :
   let T:= sifted W R;
   let coeff:= Zb3 (fun p:T => (p:ℕ)) a;
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]);
   |(∑ n ∈ I, Zo6 h coeff n^2*Zc9 h m n) -
     ((y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))*Ze7 W R a m| ≤
     B^2*(∑ de ∈ S ×ˢ S, Zh1 h m x y (selMod W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let T:= sifted W R
 let coeff:= Zb3 (fun p:T => (p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   ∑ n ∈ I, Zk4 h n (fun p => de.1 p ∪ de.2 p)*Zc9 h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   F*∏ p:T, Zg8 (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   Zh1 h m x y (selMod W (fun p => de.1 p ∪ de.2 p))
 have he:∀ de, |obs de-pred de| ≤ err de:= by
   intro de
   unfold obs pred err
   have he':(∏ p:T, Zg8 (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T, Zg8 (p:ℕ) m (de.1 p ∪ de.2 p) ∅ :=
     prod_congr rfl (fun p _ => Xg8 _ _ _ _)
   rw [he']
   exact Yt7 hW h hcop hx hxy hRx hsep m _
 change |(∑ n ∈ I, Zo6 h coeff n^2*Zc9 h m n) -
   F*Ze7 W R a m| ≤ _
 rw [Yf0, Ze7, ← Zx6]
 have hobs:(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*obs de :=
   (Fintype.sum_prod_type' (fun (d e:T → Finset ι) => coeff d*coeff e*obs (d, e))).symm
 have hpred:F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, Zg8 (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*pred de:= by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => by unfold pred; ring))
 change |(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) -
   F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, Zg8 (p:ℕ) m (d p) (e p))| ≤ _
 rw [hobs, hpred]
 exact Xf9 coeff obs pred err hB hcoeff he

lemma Xb6 {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T → Finset ι) :
   Ze4 (fun p => d p ∪ e p) = Ze4 d ∪ Ze4 e:= by
 classical
 ext p
 simp [Ze4, Finset.union_eq_empty]
 tauto

lemma Yf1 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d ∈ S, (Za0 (Ze4 d):ℝ) ≤ R)
   (E:ℕ → ℝ) (hE:∀ q, 0 ≤ E q) :
   (∑ de ∈ S ×ˢ S, E (selMod W (fun p => de.1 p ∪ de.2 p))) ≤
     ∑ s ∈ (univF:Finset (Finset T)).filter (fun s => (Za0 s:ℝ) ≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*Za0 s):= by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T :=
   fun de => Ze4 de.1 ∪ Ze4 de.2
 let Z:= (univF:Finset (Finset T)).filter (fun s => (Za0 s:ℝ) ≤ R^2)
 have hmap:∀ de ∈ S ×ˢ S, P de ∈ Z:= by
   intro de hde
   obtain ⟨hd, he⟩:= mem_productF.mp hde
   have hna:= cast_nonneg (α:= ℝ) (Za0 (Ze4 de.2))
   have hR:0 ≤ R:= hna.trans (hS _ he)
   refine mem_filter.mpr ⟨mem_univF _, ?_⟩
   have hu:= (cast_le.mpr (Ym9 hT _ _) :
     ((Za0 (P de):ℕ):ℝ) ≤
       ↑(Za0 (Ze4 de.1)*Za0 (Ze4 de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
 simp only [selMod, Xb6]
 change (∑ de ∈ S ×ˢ S, E (W*Za0 (P de))) ≤ _
 rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun s => E (W*Za0 s))]
 refine sum_le_sum (fun s _ => ?_)
 let F:= (S ×ˢ S).filter (fun de => P de = s)
 change (∑ _de ∈ F, E (W*Za0 s)) ≤ _
 rw [sum_const, nsmul_eq_mul]
 apply mulRight_le _ (hE _)
 have hinj:Injective (fun de:F =>
     fun p:s => ((de.val.1 p, de.val.2 p):Finset ι × Finset ι)):= by
   intro de de' h
   apply Subtype.ext
   have hs:P de.val = s:= (mem_filter.mp de.2).2
   have hs':P de'.val = s:= (mem_filter.mp de'.2).2
   have hzero (de:(T → Finset ι) × (T → Finset ι)) (he:P de = s) {p:T}
       (hp:p ∉ s):de.1 p = ∅ ∧ de.2 p = ∅:= by
     have hh:p ∉ P de:= he.symm ▸ hp
     constructor
     · by_contra hd
       exact hh (Finset.mem_union_left _ (mem_filter.mpr ⟨mem_univF _, hd⟩))
     · by_contra hd
       exact hh (Finset.mem_union_right _ (mem_filter.mpr ⟨mem_univF _, hd⟩))
   have hpt (p:T):(de.val.1 p, de.val.2 p) = (de'.val.1 p, de'.val.2 p):= by
     by_cases hp:p ∈ s
     · exact congrFun h ⟨p, hp⟩
     · obtain ⟨h₁, h₂⟩:= hzero _ hs hp
       obtain ⟨h₃, h₄⟩:= hzero _ hs' hp
       rw [h₁, h₂, h₃, h₄]
   exact Prod.ext (funext (fun p => congrArg Prod.fst (hpt p)))
     (funext (fun p => congrArg Prod.snd (hpt p)))
 have hcard:= Fintype.card_le_of_injective _ hinj
 rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at hcard
 exact_mod_cast hcard

lemma Yw8 {T:Finset ℕ} (hp:∀ p ∈ T, p.Prime) :
   Injective (Za0 (T:= T)):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hprime (s:Finset T):∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(Za0 s).primeFactors = s.map e:= by
   rw [show Za0 s = ∏ p ∈ s.map e, p by rw [prod_map]; rfl,
     primeFactors_prod (hprime s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he, ← he, h]

lemma Yt8 {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (hndvd:∀ p ∈ T, ¬ p ∣ W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s ∈ Z, ((K:ℝ)^s.card)^2/((W*Za0 s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T, (1+localWt p))^(K^2):= by
 let w:T → ℝ:= fun p => localWt p
 let z:T → ℝ:= fun p => (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:= cast_posN.mpr (totient_pos.mpr hW)
 have hw:∀ p:T, 0 ≤ w p:= fun p => Zm2 (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*Za0 s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p ∈ s, z p:= by
   rw [Xh0 hp hndvd, cast_mul, cast_prod]
   have hprod:(∏ p ∈ s, (((p:ℕ)-1:ℕ):ℝ)) = (∏ p ∈ s, (((p:ℕ):ℝ)-1)):= by
     refine prod_congr (rfl:s = s) (fun (p:T) _ => ?_)
     rw [cast_subN (hp p p.2).one_le, cast_one]
   rw [hprod]
   unfold z w localWt
   rw [prod_mul_distrib, prod_const, prod_inv_distrib,
     ← pow_mul, mul_comm s.card 2, pow_mul, div_eq_mul_inv, mul_inv, one_div]
   ring
 simp_rw [he, ← mul_sum]
 apply mulLeft_le _ (one_div_nonneg.mpr hφ.le)
 calc
   _ ≤ ∑ s:Finset T, ∏ p ∈ s, z p :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _)
       (fun s _ _ => prod_nonneg (fun p _ => mul_nonneg (sq_nonneg _) (hw p)))
   _ = ∏ p:T, (1+z p):= by simpa only [Finset.powerset_univ] using (prod_one_add (f:= z) univF).symm
   _ ≤ _:= by
     rw [← prod_pow]
     refine prod_le_prod (fun p _ => add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (hw p))) (fun p _ => ?_)
     have h:= one_add_mul_le_pow (a:= w p) (show -2 ≤ w p by linarith [hw p]) (K^2)
     simpa [z, cast_pow] using h

lemma Yo5 {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2 ≤ x) {Q:ℕ}
   (hQ:(Q:ℝ) ≤ x) (hmap:∀ s ∈ S, q s ∈ IccF 1 Q) :
   (∑ s ∈ S, w s*Zc0 x (q s))^2 ≤
     (∑ q ∈ IccF 1 Q, Zc0 x q)*((2*realLog x+1)*x) *
     ∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
 classical
 let E:= Zc0 x
 have hE:∀ j, 0 ≤ E j:= Zg1 x
 have hs:∑ s ∈ S, E (q s) ≤ ∑ j ∈ IccF 1 Q, E j:= by
   rw [← sum_image hq]
   exact sum_le_sum_of_subset_of_nonneg
     (fun j hj => by obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hj; exact hmap s hs)
     (fun j _ _ => hE j)
 have hg:∑ s ∈ S, (w s)^2*E (q s) ≤
     ((2*realLog x+1)*x)*∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
   rw [mul_sum]
   refine sum_le_sum (fun s hs => ?_)
   obtain ⟨hl, hu⟩:= memIccF.mp (hmap s hs)
   have h:= Xb4 hx hl ((cast_le.mpr hu).trans hQ)
   exact (mulLeft_le h (sq_nonneg _)).trans_eq (by ring)
 have hlog:0 ≤ realLog x:= log_nonnegR (by linarith)
 calc
   _ ≤ (∑ s ∈ S, E (q s))*∑ s ∈ S, (w s)^2*E (q s):= by
     exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S (fun s _ => hE (q s))
       (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))) (fun s _ => by ring_nf; exact le_rfl)
   _ ≤ _:= by
     rw [mul_assoc]
     exact mul_le_mul hs hg (sum_nonneg (fun s _ => mul_nonneg (sq_nonneg _) (hE (q s))))
       (sum_nonneg (fun j _ => hE j))

lemma Xg0 {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0 ≤ x) (hl:1 ≤ l) (hC:0 ≤ C) (hD:0 ≤ D)
   (_:0 ≤ A) (hB:0 ≤ B)
   (ha:A ≤ C*x/l^(d+2*j+1)) (hb:B ≤ D*l^d)
   (hz:z^2 ≤ A*((2*l+1)*x)*B) :
   z ≤ sqrtR (3*C*D)*(x/l^j):= by
 have hl₀:0 < l:= by linarith
 have hcl:0 ≤ C*x/l^(d+2*j+1):= div_nonneg (mul_nonneg hC hx) (by positivity)
 have hdl:0 ≤ D*l^d:= mul_nonneg hD (pow_nonneg hl₀.le _)
 have hm:(2*l+1)*x ≤ 3*l*x:= mulRight_le (by linarith) hx
 have hbound:z^2 ≤ (C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d):= by
   apply hz.trans
   exact mul_le_mul (mul_le_mul ha hm (by positivity) hcl) hb hB
     (mul_nonneg hcl (by positivity))
 have he:(C*x/l^(d+2*j+1))*(3*l*x)*(D*l^d) =
     (3*C*D)*(x/l^j)^2:= by
   have hlp:l^(2*j) = (l^j)^2:= by rw [← pow_mul, Nat.mul_comm]
   rw [pow_add, pow_add, hlp, pow_one, div_pow]
   field_simp
 rw [he] at hbound
 have hnn:0 ≤ 3*C*D:= by positivity
 have hright:0 ≤ sqrtR (3*C*D)*(x/l^j):= by positivity
 apply le_of_abs_le
 rw [← abs_of_nonneg hright, ← sq_le_sq]
 rw [mul_pow, sq_sqrt hnn]
 exact hbound

lemma Xg1 (hbv:Ze3) (d j:ℕ) :
   ∃ B C:ℝ, 0 ≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ}, 2 ≤ t → 1 ≤ realLog t → (Q:ℝ) ≤ t →
     Q ≤ ⌊sqrtR t/realLog t^B⌋₊ →
     Set.InjOn q S → (∀ s ∈ S, q s ∈ IccF 1 Q) → 0 ≤ D →
     (∑ s ∈ S, (w s)^2/((q s).totient:ℝ)) ≤ D*(realLog t)^d →
     ∑ s ∈ S, w s*Zc0 t (q s) ≤
       sqrtR (3*C*D)*(t/(realLog t)^j):= by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):= by positivity
 obtain ⟨B, C, h⟩:= Xf1 (hbv:= hbv) hA
 refine ⟨B, max C 0, le_max_right _ _, ?_⟩
 intro α S q w t D Q ht hlog hQt hQ hinj hmap hD htot
 have ha:= h t ht Q hQ
 rw [rpow_natCast] at ha
 have ham:∑ q ∈ IccF 1 Q, Zc0 _ q ≤
     max C 0*t/(realLog t)^(d+2*j+1):= ha.trans
   (divRight_le (mulRight_le (le_max_left _ _) (by linarith)) (by positivity))
 exact Xg0 (show 0 ≤ t by linarith) hlog (le_max_right _ _) hD
   (sum_nonneg (fun _ _ => Zg1 _ _))
   (sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (cast_nonneg _)))
   ham htot (Yo5 S q hinj w ht hQt hmap)

def Zl3 {α:Type*} [Fintype α] (c:α → ℝ):ℝ :=
 1+∑ a:α, |c a|

lemma Zw2 {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < Zl3 c:= by
 unfold Zl3
 linarith [sum_nonneg (s:= (univF:Finset α)) (fun a _ => abs_nonneg (c a))]

lemma Zt8 {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a| ≤ Zl3 c :=
 (Finset.single_le_sum (fun a _ => abs_nonneg (c a)) (mem_univF a)).trans
   (by unfold Zl3; linarith)

def Zc3 (W:ℕ) (R:ℝ):ℝ :=
 ∏ p ∈ sifted W R, (1+localWt p)

lemma Zi8 (W:ℕ) (R:ℝ):1 ≤ Zc3 W R :=
 Finset.one_le_prod (fun p hp => by linarith [Zm2 (Zg0 hp)])

lemma Zk6 (W:ℕ) (R:ℝ) :
   (∏ p:sifted W R, (1+localWt p)) = Zc3 W R :=
 (Finset.prod_subtype (sifted W R) (fun _ => Iff.rfl) (fun p => 1+localWt p)).symm

lemma Zj8 {W:ℕ} (hW:0 < W) :
   ∃ A:ℝ, 0 < A ∧ ∀ R:ℝ, 2 ≤ R → Zc3 W R ≤ A*realLog R:= by
 obtain ⟨C, hC⟩:= Zt3 hW
 let ρ:= (W.totient:ℝ)/W
 have hρ:0 ≤ ρ:= by positivity
 let A:= 8*ρ+max C 0/realLog 2+1
 have hl₂:0 < realLog 2:= log_posR (by norm_num)
 refine ⟨A, by dsimp [A]; positivity, fun R hR => ?_⟩
 have hl:0 ≤ realLog R:= log_nonnegR (by linarith)
 have hc:max C 0 ≤ max C 0/realLog 2*realLog R:= by
   calc
     _ = max C 0/realLog 2*realLog 2:= (div_mul_cancel₀ _ hl₂.ne').symm
     _ ≤ _:= mulLeft_le (log_le_log (by norm_num) hR)
       (div_nonneg (le_max_right _ _) hl₂.le)
 have hh:Zc3 W R ≤ 8*ρ*realLog R+C:= hC R hR
 dsimp [A]
 linarith [le_max_left C 0]

lemma Zr5 {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop, Zc3 W R ≤ (9*(L:ℝ))*Zi5 W L R:= by
 obtain ⟨C, hC⟩:= Zt3 hW
 have hg:= (Zm7 (L:= 1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ), hg] with R hR hc
 have hmain:Zc3 W R ≤ 8*((W.totient:ℝ)/W)*realLog R+C:= hC R hR
 simp only [Zi5, cast_one, div_one] at hc
 have hl:(L:ℝ) ≠ 0:= cast_ne_zero.mpr hL.ne'
 have he:9*(L:ℝ)*Zi5 W L R = 9*((W.totient:ℝ)/W)*realLog R:= by
   unfold Zi5
   calc
     _ = 9*((((W.totient:ℝ)/W)*realLog R/L)*L):= by ring
     _ = _:= by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc, hmain]

lemma Yq8 {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0 < U) (hA:0 ≤ A) (_:0 ≤ K) (hC:0 ≤ C) (hε:0 ≤ ε)
   (h:|a-b| ≤ C*A^n*ε) (hAK:A ≤ K*U) :
   |a/U^n-b/U^n| ≤ C*K^n*ε:= by
 rw [← sub_div, abs_div, abs_of_pos (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
 calc
   _ ≤ C*A^n*ε:= h
   _ ≤ C*(K*U)^n*ε :=
     mulRight_le (mulLeft_le (pow_le_pow_left₀ hA hAK _) hC) hε
   _ = _:= by rw [mul_pow]; ring

lemma Zu7 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ, 2 ≤ D ∧ ∀ W:ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
     ∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
       |Ze7 W R (Zf2 R c) m/Zi5 W L R^Zh4 m -
         Za9 c m (fun _ => 1)| ≤ ε:= by
 classical
 let C:= Zl3 c
 let K:ℝ:= 8*Fintype.card (Finset ι × Finset ι)
 let B:ℝ:= C^2*(9*(L:ℝ))^(Fintype.card ι+1)
 have hB:0 ≤ B:= by dsimp [B]; positivity
 have ht:Tendsto (fun D:ℕ => K/(D:ℝ)) atTop (𝓝 0) :=
   (tendsto_natCast_atTop_atTop (R:= ℝ)).const_div_atTop K
 have ht':Tendsto (fun D:ℕ => B*(Real.exp (K/(D:ℝ))-1)) atTop (𝓝 0):= by
   have he:= Real.tendsto_exp_nhds_zero_nhds_one.comp ht
   simpa only [Function.comp_def, sub_self, mul_zero] using (he.sub (tendsto_const_nhds (x:= (1:ℝ)))).const_mul B
 obtain ⟨D, hD, hsmall⟩:= ((eventually_ge_atTop (2:ℕ)).and
   (ht'.eventually (eventually_lt_nhds (show (0:ℝ) < ε/2 by linarith)))).exists
 refine ⟨D, hD, fun W hW hWD => ?_⟩
 apply eventually_all.mpr
 intro m
 let n:= Zh4 m
 let U:= Zi5 W L
 let Tail:= Real.exp (K/(D:ℝ))-1
 have hTail:0 ≤ Tail:= sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ) ≤ 9*(L:ℝ):= by
   have hh:(1:ℝ) ≤ L:= by exact_mod_cast hL
   linarith
 have hn:n ≤ Fintype.card ι+1:= by cases m <;> simp [n, Zh4]
 have hlim:= Yc5 hW c m
 have herr:∀ᶠ R:ℝ in atTop,
     |Za9 c m (fun j => boxMass W R j/U R) -
       Za9 c m (fun _ => 1)| < ε/2:= by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ), Zr5 hW hL, herr]
   with R hR hA hlimR
 have hU:0 < U R:= Yt5 hW hL hR
 have hUn:0 < U R^n:= pow_pos hU _
 have hC:0 ≤ C:= (Zw2 c).le
 let T:= sifted W R
 let v:(T → Finset ι × Finset ι) → ℝ:= fun z =>
   Zf2 R c (fun p => (z p).1)*Zf2 R c (fun p => (z p).2)
 have hv:∀ z, |v z| ≤ C^2:= by
   intro z
   dsimp only [v]
   rw [abs_mul, pow_two]
   exact mul_le_mul
     (Zv8 hR.le c hC (Zt8 c) _)
     (Zv8 hR.le c hC (Zt8 c) _) (abs_nonneg _) hC
 have h:= Zx5 hD hWD R m v (sq_nonneg C) hv
 have hd:(∑ z:T → Finset ι × Finset ι, v z *
     ∏ p:T, Zd0 (localWt p) m (z p)) = Za9 c m (boxMass W R) :=
   Yj3 hR.le c m
 rw [hd] at h
 have hlhs:|Ze7 W R (Zf2 R c) m -
     Za9 c m (boxMass W R)| ≤ C^2*Zc3 W R^n*Tail:= h
 have hpoly:Za9 c m (fun j => boxMass W R j/U R) =
     Za9 c m (boxMass W R)/U R^n:= by
   have he:boxMass W R = fun j:Fin L => U R*(boxMass W R j/U R):= by
     funext j
     rw [mul_div_left_comm, div_self hU.ne', mul_one]
   have hm:= Yz4 c m (U R) (fun j => boxMass W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have hnorm:= Yq8 hU (le_trans zero_le_one (Zi8 W R))
   (zero_le_one.trans hK) (sq_nonneg C) hTail hlhs hA
 rw [← hpoly] at hnorm
 have hnorm':_ ≤ B*Tail:= hnorm.trans
   (mulRight_le (mulLeft_le (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
 have htri:= abs_sub_le
   (Ze7 W R (Zf2 R c) m/U R^n)
   (Za9 c m (fun j => boxMass W R j/U R))
   (Za9 c m (fun _ => 1))
 exact htri.trans (by linarith only [hnorm', hlimR, hsmall])

def Za8 (X:ℝ):ℝ:= X^(1/8:ℝ)

lemma Zr6:Tendsto Za8 atTop atTop :=
 tendsto_rpow_atTop (by norm_num)

lemma Yx2 {X:ℝ} (hX:0 ≤ X) :
   Za8 X^(2:ℕ) = X^(1/4:ℝ):= by
 unfold Za8
 rw [← rpow_natCast, ← rpow_mul hX]
 norm_num

lemma Zg5 :
   ∀ᶠ X:ℝ in atTop, 2 ≤ Za8 X ∧ Za8 X ≤ X/2:= by
 have hlarge:= (tendsto_rpow_atTop (y:= 7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [Zr6.eventually_ge_atTop 2, hlarge, eventually_ge_atTop (0:ℝ)]
   with X hX hpow hX₀
 refine ⟨hX, (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   Za8 X*2 ≤ X^(1/8:ℝ)*X^(7/8:ℝ) :=
     mulLeft_le hpow (by exact zero_le_two.trans hX)
   _ = X:= by rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]; norm_num

lemma Zn4 (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop, realLog t^a ≤ c*t^b:= by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:0 ≤ realLog t:= log_nonnegR ht₁
 simpa only [Real.norm_of_nonneg (rpow_nonneg hn _),
   Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans ht₁) _)] using h

lemma Zu8 {A B:ℝ} (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ) ≤ t ∧ A*t^(1/4:ℝ) ≤ sqrtR t/realLog t^B:= by
 have h₁:= (tendsto_rpow_atTop (y:= 3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:= Zn4 B (b:= 1/4) (by norm_num) (inv_pos.mpr hA)
 filter_upwards [h₁, h₂, eventually_gt_atTop (1:ℝ)] with t ht₁ ht₂ ht
 have ht₀:0 < t:= by linarith
 have hpow:0 ≤ t^(1/4:ℝ):= rpow_nonneg ht₀.le _
 constructor
 · calc
     A*t^(1/4:ℝ) ≤ t^(3/4:ℝ)*t^(1/4:ℝ) :=
       mulRight_le ht₁ hpow
     _ = t:= by rw [← rpow_add ht₀]; norm_num
 · rw [le_div_iff₀ (rpow_pos_of_pos (log_posR ht) _), sqrt_eq_rpow]
   calc
     A*t^(1/4:ℝ)*realLog t^B ≤
         A*t^(1/4:ℝ)*(A⁻¹*t^(1/4:ℝ)) :=
       mulLeft_le ht₂ (mul_nonneg hA.le hpow)
     _ = t^(1/4:ℝ)*t^(1/4:ℝ):= by rw [mul_mul_mul_comm, mul_inv_cancel₀ hA.ne', one_mul]
     _ = t^(1/2:ℝ):= by rw [← rpow_add ht₀]; norm_num

lemma Yo6 {X t:ℝ} (hX:0 ≤ X) (ht:X/2 ≤ t) :
   Za8 X^(2:ℕ) ≤ 2*t^(1/4:ℝ):= by
 have ht':0 ≤ t:= by linarith
 rw [Yx2 hX]
 calc
   X^(1/4:ℝ) ≤ (2*t)^(1/4:ℝ) :=
     rpow_le_rpow hX (by linarith) (by norm_num)
   _ = (2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):= mul_rpow (by norm_num) ht'
   _ ≤ _:= by
     refine mulRight_le ?_ (rpow_nonneg ht' _)
     conv_rhs => rw [← rpow_one (2:ℝ)]
     exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma Xb7 {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (fun X:ℝ => η*X+(c:ℝ)) atTop atTop :=
 (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds

lemma Yn0 {W:ℕ} (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ) ≤ η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*Za8 X^(2:ℕ)⌋₊:ℝ) ≤ t ∧
     ⌊(W:ℝ)*Za8 X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/realLog t^B⌋₊:= by
 have hη':0 < η:= by linarith
 have hW':(0:ℝ) < W:= cast_posN.mpr hW
 have h:= (Xb7 hη' c).eventually
   (Zu8 (B:= B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h, eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2 ≤ t:= by
   dsimp [t]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη) hX, cast_nonneg (α:= ℝ) c]
 have hbound:(W:ℝ)*Za8 X^(2:ℕ) ≤ (2*(W:ℝ))*t^(1/4:ℝ):= by
   have hmul:= mulLeft_le (Yo6 hX ht) hW'.le
   simpa only [← mul_assoc, mul_comm (W:ℝ) 2] using hmul
 have hf:(⌊(W:ℝ)*Za8 X^(2:ℕ)⌋₊:ℝ) ≤ (W:ℝ)*Za8 X^(2:ℕ) :=
   floor_le (by positivity)
 exact ⟨hf.trans (hbound.trans hQ.1), le_floor (hf.trans (hbound.trans hQ.2))⟩

def Xj0 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ :=
 Zo6 h (Zb3 (fun p:sifted W R => (p:ℕ)) (Zf2 R c))

def Xb8 (W ν:ℕ) (X:ℝ):Finset ℕ :=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n => n ≡ ν [MOD W])

def Zc4 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ :=
 ∑ n ∈ Xb8 W ν X, Xj0 W (Za8 X) c h n^2*Zc9 h m n

lemma Ya5 {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W) {X:ℝ}
   (_:0 ≤ X) (hR:1 ≤ Za8 X) (hRX:Za8 X ≤ X/2)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:= Za8 X;
   let T:= sifted W R;
   let coeff:= Zb3 (fun p:T => (p:ℕ)) (Zf2 R c);
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   |Zc4 W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
       Ze7 W R (Zf2 R c) m| ≤
     (Zl3 c*Zc3 W R^Fintype.card ι)^2 *
       (∑ de ∈ S ×ˢ S, Zh1 h m (X/2) X (selMod W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let R:= Za8 X
 let T:= sifted W R
 let C:= Zl3 c
 let A:= Zc3 W R
 have hC:= (Zw2 c).le
 have hA:= (Zi8 W R).trans' zero_le_one
 have ha:∀ d, |Zb3 (fun p:T => (p:ℕ)) (Zf2 R c) d| ≤ C*A^Fintype.card ι:= by
   intro d
   change _ ≤ C*Zc3 W R^Fintype.card ι
   rw [← Zk6 W R]
   exact Yq7 (fun p hp => (Zg0 hp).two_le)
     (Zf2 R c) hC (fun a => Zv8 hR c hC (Zt8 c) _) d
 have he:= Yc6 hW h hcop (show 0 ≤ X/2 by linarith)
   (show X/2 ≤ X by linarith) hRX
   (fun p hp => hsep p (Zg0 hp) (Zm1 hp))
   (Zf2 R c) m (mul_nonneg hC (pow_nonneg hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he

lemma Zx7 {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |Zc4 W ν X c h none -
       (X/2/(W:ℝ)) *
       Ze7 W (Za8 X) (Zf2 (Za8 X) c) none| ≤ X:= by
 classical
 obtain ⟨A₀, hA₀, hA⟩:= Zj8 hW
 let k:= Fintype.card ι
 let C:= Zl3 c
 let K:= 2*C^2*A₀^(4*k)
 have hK:0 < K:= by
   have hC:0 < C:= Zw2 c
   dsimp [K]
   positivity
 have hlog:= Zn4 (↑(4*k:ℕ)) (b:= 1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [Zg5, eventually_ge_atTop (1:ℝ), hlog] with X hgeom hX hlogX
 let R:= Za8 X
 let A:= Zc3 W R
 let T:= sifted W R
 let coeff:= Zb3 (fun p:T => (p:ℕ)) (Zf2 R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hR0:0 ≤ R:= zero_le_one.trans hR1
 have hA':0 ≤ A:= zero_le_one.trans (Zi8 W R)
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => Zg0 hp
 have hcount:= Yw7 (T:= T) (fun p hp' => (hp p hp').two_le) hR0 S
   (fun d hd => Zt7 (fun p hp' => (hp p hp').pos)
     (Zf2 R c) R (fun _ hr => Yh8 (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2)
 rw [Zk6] at hcount
 have herror:= Ya5 hW h hcop (zero_le_one.trans hX) hR1 hgeom.2 hsep c none
 dsimp only at herror
 have hsum:(∑ de ∈ S ×ˢ S, Zh1 h none (X/2) X
     (selMod W (fun p => de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:= by
   simp only [Zh1, Option.elim_none, sum_const, nsmul_eq_mul,
     Finset.card_product, cast_mul]
   ring
 have h₁:= herror.trans (show (C*A^k)^2 *
     (∑ de ∈ S ×ˢ S, Zh1 h none (X/2) X
       (selMod W (fun p => de.1 p ∪ de.2 p))) ≤
     2*C^2*R^2*A^(4*k) by
     rw [hsum]
     calc
       _ ≤ (C*A^k)^2*(2*(R*A^k)^2) :=
         mulLeft_le (mulLeft_le
           (pow_le_pow_left₀ (cast_nonneg _) hcount 2) (by norm_num)) (sq_nonneg _)
       _ = _:= by rw [pow_mul]; ring)
 have hlogR:realLog R ≤ realLog X:= log_le_log (by linarith) (by linarith only [hgeom.2, hX])
 have hAx:A ≤ A₀*realLog X:= (hA R hgeom.1).trans (mulLeft_le hlogR hA₀.le)
 rw [rpow_natCast] at hlogX
 apply h₁.trans
 calc
   _ ≤ 2*C^2*R^2*(A₀*realLog X)^(4*k) :=
     mulLeft_le (pow_le_pow_left₀ hA' hAx _) (by positivity)
   _ = K*(R^2*realLog X^(4*k)):= by unfold K; rw [mul_pow]; ring
   _ ≤ K*(R^2*(K⁻¹*X^(1/2:ℝ))):= by exact mulLeft_le (mulLeft_le hlogX (sq_nonneg _)) hK.le
   _ = X^(3/4:ℝ):= by
     rw [show R^2 = X^(1/4:ℝ) from Yx2 (by linarith)]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):= by ring
       _ = _:= by rw [mul_inv_cancel₀ hK.ne', one_mul, ← rpow_add (by linarith)]; norm_num
   _ ≤ X:= (rpow_le_rpow_of_exponent_le hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)

lemma Yt9 {C A D t l:ℝ} (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):= by
 have he:l^(2*k) = (l^k)^2:= by rw [← pow_mul, Nat.mul_comm]
 rw [mul_pow, pow_add, he]
 field_simp
 ring

lemma Xd3 {X t l K:ℝ} (hX:0 ≤ X) (_:0 ≤ t) (htX:t ≤ 2*X)
   (hl:1 ≤ l) (hK:0 ≤ K) (hKl:4*K ≤ l):K*(t/l^2) ≤ X/2:= by
 have hl₀:0 < l:= by linarith
 have hl':l ≤ l^2:= by nlinarith [mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
 rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hl₀)]
 have h₁:= mulLeft_le htX hK
 have h₂:= mulRight_le (hKl.trans hl') (show 0 ≤ X/2 by linarith)
 nlinarith only [h₁, h₂]

lemma Zo7 {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
   (hW:0 < W) (hbv:Ze3) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (hη₀:(1/2:ℝ) ≤ η) (hη₁:η ≤ 1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:= Za8 X;
     let t:= η*X+(v:ℝ);
     (Zl3 c*Zc3 W R^Fintype.card ι)^2 *
       (∑ s ∈ (univF:Finset (Finset (sifted W R))).filter
         (fun s => (Za0 s:ℝ) ≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         Zc0 t (W*Za0 s)) ≤ X/2:= by
 classical
 let k:= Fintype.card ι
 let K:= Fintype.card (Finset ι × Finset ι)
 let j:= 2*k+2
 let d:= K^2
 let C:= Zl3 c
 have hC:0 ≤ C:= (Zw2 c).le
 obtain ⟨A₀, hA₀, hEuler⟩:= Zj8 hW
 obtain ⟨B, Cbv, hCbv, hbound⟩:= Xg1 hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0 ≤ D:= by dsimp [D]; positivity
 let N:= sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have hTail:0 ≤ Tail:= by dsimp [Tail, N]; positivity
 have hη:0 < η:= by linarith
 have ht:= Xb7 hη v
 have hlog:= tendsto_log_atTop.comp ht
 filter_upwards [Zg5, eventually_ge_atTop ((v:ℝ)+1),
   Yn0 hW B hη₀ v, ht.eventually_ge_atTop 2,
   hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4*Tail)] with X hgeom hX hcut ht₂ hlog₁ hlogTail
 dsimp only [Function.comp_apply] at ht₂ hlog₁ hlogTail
 dsimp only
 let R:= Za8 X
 let T:= sifted W R
 let A:= Zc3 W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (fun s => (Za0 s:ℝ) ≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:= fun s => W*Za0 s
 let w:Finset T → ℝ:= fun s => (K:ℝ)^s.card
 have hX₀:0 ≤ X:= by linarith [cast_nonneg (α:= ℝ) v]
 have ht₀:0 ≤ t:= by linarith only [ht₂]
 have htX:t ≤ 2*X:= by
   dsimp only [t]
   have hmul:= mulRight_le hη₁ hX₀
   linarith only [hmul, hX]
 have hRt:R ≤ t:= hgeom.2.trans (by
   dsimp [t]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hX₀, cast_nonneg (α:= ℝ) v])
 have hA:0 ≤ A:= zero_le_one.trans (Zi8 W R)
 have hAbound:A ≤ A₀*realLog t:= (hEuler R hgeom.1).trans
   (mulLeft_le (log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => Zg0 hp
 have hnot:∀ p ∈ T, ¬ p ∣ W:= fun p hp => Zm1 hp
 have hinj:Injective q:= fun s t he =>
   Yw8 hp (Nat.eq_of_mul_eq_mul_left hW he)
 have hmap:∀ s ∈ Z, q s ∈ IccF 1 Q:= by
   intro s hs
   have hp₀:0 < Za0 s:= prod_pos (fun p _ => (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW hp₀, le_floor ?_⟩
   change (↑(W*Za0 s):ℝ) ≤ _
   rw [cast_mul]
   exact mulLeft_le (mem_filter.mp hs).2 (cast_nonneg W)
 have htot:= Yt8 hW hp hnot K Z
 rw [Zk6] at htot
 have htotal:∑ s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
   htot.trans (by
     calc
       _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
         mulLeft_le (pow_le_pow_left₀ hA hAbound _) (by positivity)
       _ = _:= by dsimp [D]; rw [mul_pow]; ring)
 have hBV:∑ s ∈ Z, w s*Zc0 t (q s) ≤ N*(t/(realLog t)^j) :=
   hbound Z q w ht₂ hlog₁ hcut.1 hcut.2 hinj.injOn hmap hD htotal
 have hE:0 ≤ ∑ s ∈ Z, w s*Zc0 t (q s) :=
   sum_nonneg (fun s _ => mul_nonneg (pow_nonneg (cast_nonneg K) _) (Zg1 _ _))
 have hcoef:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
   pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
     (mulLeft_le (pow_le_pow_left₀ hA hAbound _) hC) 2
 change (C*A^k)^2*(∑ s ∈ Z, w s*Zc0 t (q s)) ≤ X/2
 calc
   _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
     mul_le_mul hcoef hBV hE (sq_nonneg _)
   _ = Tail*(t/realLog t^2):= Yt9 (by linarith) k
   _ ≤ _:= Xd3 hX₀ ht₀ htX hlog₁ hTail hlogTail

lemma Zx8 {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (hbv:Ze3)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |Zc4 W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       Ze7 W (Za8 X) (Zf2 (Za8 X) c) (some m)| ≤ X:= by
 classical
 have he₁:= Zo7 hW hbv c (η:= 1) (by norm_num) le_rfl (h m)
 have he₂:= Zo7 hW hbv c (η:= 1/2) le_rfl (by norm_num) (h m)
 filter_upwards [Zg5, eventually_ge_atTop (0:ℝ), he₁, he₂]
   with X hgeom hX he₁ he₂
 dsimp only at he₁ he₂
 let R:= Za8 X
 let T:= sifted W R
 let coeff:= Zb3 (fun p:T => (p:ℕ)) (Zf2 R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 let F:= (Zl3 c*Zc3 W R^Fintype.card ι)^2
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => Zg0 hp
 have hs:∀ d ∈ S, (Za0 (Ze4 d):ℝ) ≤ R:= fun d hd =>
   (Zt7 (fun p hp' => (hp p hp').pos)
     (Zf2 R c) R (fun _ hr => Yh8 (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2).2
 have hs₁:= Yf1 (fun p hp' => (hp p hp').pos) S W hs
   (Zc0 (X+h m)) (Zg1 _)
 have hs₂:= Yf1 (fun p hp' => (hp p hp').pos) S W hs
   (Zc0 (X/2+h m)) (Zg1 _)
 have herror:= Ya5 hW h hcop hX hR1 hgeom.2 hsep c (some m)
 dsimp only at herror
 refine herror.trans ?_
 change F*(∑ de ∈ S ×ˢ S,
   (Zc0 (X+h m) (selMod W (fun p => de.1 p ∪ de.2 p)) +
   Zc0 (X/2+h m) (selMod W (fun p => de.1 p ∪ de.2 p)))) ≤ X
 rw [sum_add_distrib, mul_add]
 rw [one_mul] at he₁
 rw [show (1/2:ℝ)*X = X/2 by ring] at he₂
 have hF:0 ≤ F:= sq_nonneg _
 have hb₁:= (mulLeft_le hs₁ hF).trans he₁
 have hb₂:= (mulLeft_le hs₂ hF).trans he₂
 linarith only [hb₁, hb₂]

def Zh2 {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ :=
 (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
   Zi5 W L (Za8 X)^Zh4 m

lemma Yq9 {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   Zh2 W L X (some m) =
   Zh2 W L X (none:Option ι)*(realLog X/(8*(L:ℝ))):= by
 have hW':(W:ℝ) ≠ 0:= cast_ne_zero.mpr hW.ne'
 have hφ:(W.totient:ℝ) ≠ 0:= cast_ne_zero.mpr (totient_pos.mpr hW).ne'
 have hL':(L:ℝ) ≠ 0:= cast_ne_zero.mpr hL.ne'
 simp only [Zh2, Zh4, Option.elim_some, Option.elim_none, Nat.add_zero, pow_succ]
 have he:Zi5 W L (Za8 X) =
     ((W.totient:ℝ)/W)*(realLog X/(8*(L:ℝ))):= by
   unfold Zi5 Za8
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp

lemma Yg9 {e X α U a b c:ℝ} {d:ℕ}
   (hα:0 ≤ α) (hU:0 < U) (hX:X ≤ e*(α*U^d))
   (hab:|a-α*b| ≤ X) (hbc:|b/U^d-c| ≤ e) :
   (c-2*e)*(α*U^d) ≤ a ∧ a ≤ (c+2*e)*(α*U^d):= by
 have hU':0 < U^d:= pow_pos hU _
 obtain ⟨hl, hu⟩:= abs_le.mp hbc
 have hlo:(c-e)*U^d ≤ b:= (le_div_iff₀ hU').mp (by linarith)
 have hhi:b ≤ (c+e)*U^d:= (div_le_iff₀ hU').mp (by linarith)
 have hlo':= mulLeft_le hlo hα
 have hhi':= mulLeft_le hhi hα
 obtain ⟨hal, hau⟩:= abs_le.mp hab
 constructor <;> nlinarith only [hlo', hhi', hal, hau, hX]

lemma Zw0 {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
   {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:Ze3)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) {ε:ℝ} (hε:0 < ε)
   (hmodel:∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
     |Ze7 W R (Zf2 R c) m/Zi5 W L R^Zh4 m -
       Za9 c m (fun _ => 1)| ≤ ε) :
   ∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     (Za9 c m (fun _ => 1)-2*ε)*Zh2 W L X m
       ≤ Zc4 W ν X c h m ∧
     Zc4 W ν X c h m
       ≤ (Za9 c m (fun _ => 1)+2*ε)*Zh2 W L X m:= by
 let U:ℝ → ℝ:= fun X => Zi5 W L (Za8 X)
 have hU:= (Zm7 hW hL).comp Zr6
 have hobs:∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     |Zc4 W ν X c h m -
       (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
         Ze7 W (Za8 X) (Zf2 (Za8 X) c) m| ≤ X:= by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact Zx7 hW hL h hcop hsep c hc
   | some m => exact Zx8 hW hL hbv h hcop hsep c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ), Zr6.eventually hmodel,
   hU.eventually_ge_atTop (1:ℝ), hU.eventually_ge_atTop (2*(W:ℝ)/ε), hobs]
   with X hX hb hU₁ hU₂ ha
 intro m
 let P:= m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 have hP:0 < P:= by
   cases m
   · exact cast_posN.mpr hW
   · exact cast_posN.mpr (totient_pos.mpr hW)
 have hPW:P ≤ (W:ℝ):= by
   cases m
   · exact le_rfl
   · exact cast_le.mpr (Nat.totient_le W)
 have hdeg:1 ≤ Zh4 m:= by
   have hk:= Fintype.card_pos_iff.mpr (inferInstance:Nonempty ι)
   unfold Zh4
   omega
 have hUpos:0 < U X:= lt_of_lt_of_le zero_lt_one hU₁
 have hpow:U X ≤ U X^Zh4 m :=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ hU₁ hdeg)
 have hεpow:2*P ≤ ε*U X^Zh4 m:= by
   have h₁:2*(W:ℝ) ≤ U X*ε:= (div_le_iff₀ hε).mp hU₂
   have h₂:= mulRight_le hpow hε.le
   have h₃:= mulLeft_le hPW (by norm_num:(0:ℝ) ≤ 2)
   linarith only [h₁, h₂, h₃]
 have hα:0 ≤ X/2/P:= div_nonneg
   (div_nonneg hX.le (show (0:ℝ) ≤ 2 by norm_num)) hP.le
 have hXs:X ≤ ε*(X/2/P*U X^Zh4 m):= by
   have hh:= mulLeft_le hεpow hα
   have he:X/2/P*(2*P) = X:= by
     calc
       _ = (X/2*2/P)*P:= by ring
       _ = X/2*2:= div_mul_cancel₀ _ hP.ne'
       _ = X:= by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact Yg9 hα hUpos hXs (ha m) (hb m)

lemma Yh0 {r I J L s ℓ b c:ℝ}
   (hr:0 ≤ r) (hI:0 < I) (_:0 < L) (hs:0 < s) (hℓ:0 < ℓ)
   (hJ:128*(r+1)*I < J/L) (hb:b ≤ 2*I*s)
   (hc:(J/2)*(s*(ℓ/(8*L))) ≤ c) :
   r*(2*ℓ)*b < c:= by
 have hfac:0 < s*ℓ:= mul_pos hs hℓ
 have hj:4*r*I < (J/L)/16:= by nlinarith only [hJ, hI, mul_nonneg hr hI.le]
 have hh:= mul_lt_mul_of_pos_right hj hfac
 have he:(J/L)/16*(s*ℓ) = (J/2)*(s*(ℓ/(8*L))):= by ring
 calc
   _ ≤ (r*(2*ℓ))*(2*I*s) :=
     mulLeft_le hb (mul_nonneg hr (by positivity))
   _ = (4*r*I)*(s*ℓ):= by ring
   _ < (J/2)*(s*(ℓ/(8*L))):= hh.trans_eq he
   _ ≤ _:= hc

lemma Xb9 {k:ℕ} {I:ℝ} (hI:0 < I) :
   ∃ ε:ℝ, 0 < ε ∧ 2*ε ≤ I ∧ (k:ℝ)*(2*ε) ≤ I/2:= by
 have hk:(0:ℝ) ≤ k:= cast_nonneg k
 let ε:= I/(4*((k:ℝ)+1))
 have hden:(0:ℝ) < 4*((k:ℝ)+1):= by linarith
 refine ⟨ε, div_pos hI hden, ?_, ?_⟩
 · change 2*(I/(4*((k:ℝ)+1))) ≤ I
   rw [← mul_div_assoc, div_le_iff₀ hden]
   nlinarith [mul_nonneg hk hI.le]
 · change (k:ℝ)*(2*(I/(4*((k:ℝ)+1)))) ≤ I/2
   rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ hden]
   ring_nf
   linarith

lemma Yu0 {r k L:ℕ} (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0)
   (hI:0 < ∑ a:Fin k → Fin L, (c a)^2)
   (hvar:128*((r:ℝ)+1)*(∑ a:Fin k → Fin L, (c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
         (∑ j:Fin L, c (update a m j))^2)
   (hbv:Ze3) (h:Fin k → ℕ) (hinj:Injective h)
   {M b:ℕ} (hM:0 < M)
   (hadm:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i) (N:ℕ) :
   ∃ x, N < x ∧ r ≤ ((univF:Finset (Fin k)).filter
     (fun i => (M*x+b+h i).Prime)).card:= by
 classical
 let:Nonempty (Fin k):= ⟨⟨0, hk⟩⟩
 let I:= ∑ a:Fin k → Fin L, (c a)^2
 let Jm:Fin k → ℝ:= fun m => ∑ a ∈
   (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
   (∑ j:Fin L, c (update a m j))^2
 let J:= ∑ m:Fin k, Jm m
 have hIJ:128*((r:ℝ)+1)*I < J/(L:ℝ):= by
   change _ < (1/(L:ℝ))*J at hvar
   rwa [one_div_mul_eq_div] at hvar
 have hL':(0:ℝ) < L:= cast_posN.mpr hL
 have hI':0 < I:= hI
 have hr:(0:ℝ) ≤ r:= cast_nonneg r
 have hI_J:I ≤ J:= by
   have h₁:= (lt_div_iff₀ hL').mp hIJ
   have hL1:(1:ℝ) ≤ L:= by exact_mod_cast hL
   have h₂:(1:ℝ) ≤ 128*((r:ℝ)+1)*L:= by
     have h₃:= one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ 128*((r:ℝ)+1) by linarith) hL1
     exact h₃
   have hh:= mulRight_le h₂ hI'.le
   nlinarith only [h₁, hh]
 obtain ⟨ε, hε, hεI, hεJ⟩:= Xb9 (k:= k) hI'
 obtain ⟨D, _, hmodel⟩:= Zu7 hL c hε
 obtain ⟨W, ν, hW, hMW, _, hν, hWD, hcop, hsep⟩ :=
   Yo2 h hinj hM hadm D
 have he:= Zw0 hW hL hbv h hcop hsep c hc hε (hmodel W hW hWD)
 let B:ℕ:= univF.sup h
 have hB:∀ i, h i ≤ B:= fun i => Finset.le_sup (f:= h) (mem_univF i)
 have hall:∀ᶠ X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (Za9 c m (fun _ => 1)-2*ε)*Zh2 W L X m
         ≤ Zc4 W ν X c h m ∧
       Zc4 W ν X c h m
         ≤ (Za9 c m (fun _ => 1)+2*ε)*Zh2 W L X m) ∧
     2 ≤ Za8 X ∧ 2 ≤ X ∧ (B:ℝ) ≤ X ∧ 2*((M*N+b:ℕ):ℝ) ≤ X:= by
   filter_upwards [he, Zg5, eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ), eventually_ge_atTop (2*((M*N+b:ℕ):ℝ))]
     with X hmom hR hX hBX hXN
   exact ⟨hmom, hR.1, hX, hBX, hXN⟩
 obtain ⟨X, hmom, hR, hX, hBX, hXN⟩:= hall.exists
 have hX₀:0 < X:= by linarith
 have hℓ:0 < realLog X:= log_posR (by linarith)
 let s:= Zh2 W L X (none:Option (Fin k))
 have hs:0 < s:= by
   unfold s Zh2
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos hX₀ (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (Yt5 hW hL (by linarith)) _)
 let v:= s*(realLog X/(8*(L:ℝ)))
 have hv:0 ≤ v:= mul_nonneg hs.le (div_nonneg hℓ.le (by positivity))
 have hs1:Zc4 W ν X c h none ≤ 2*I*s:= by
   have hh:= (hmom (none:Option (Fin k))).2
   rw [Yq5] at hh
   exact hh.trans (mulRight_le (by linarith only [hεI]) hs.le)
 have hpoint (m:Fin k):(Jm m-2*ε)*v ≤ Zc4 W ν X c h (some m):= by
   have hh:= (hmom (some m)).1
   rw [Yq6 c m ⟨0, hL⟩, Yq9 hW hL hX₀] at hh
   exact hh
 have hs2:(J/2)*v ≤ ∑ m:Fin k, Zc4 W ν X c h (some m):= by
   have hh:= sum_le_sum (fun m (_:m ∈ (univF:Finset (Fin k))) => hpoint m)
   rw [← sum_mul, sum_sub_distrib, sum_const,
     card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
   exact (mulRight_le
     (show J/2 ≤ J-(k:ℝ)*(2*ε) by linarith only [hI_J, hεJ]) hv).trans hh
 have hgap:= Yh0 hr hI' hL' hs hℓ hIJ hs1 hs2
 let S:= Xb8 W ν X
 let u:= Xj0 W (Za8 X) c h
 have hnone:Zc4 W ν X c h none = ∑ n ∈ S, u n^2:= by
   simp only [Zc4, Zc9, Option.elim_none, mul_one, S, u]
 have hsome:(∑ m:Fin k, Zc4 W ν X c h (some m)) =
     ∑ n ∈ S, u n^2*∑ i:Fin k, Yc3 (n+h i):= by
   simp only [Zc4, Zc9, Option.elim_some, S, u]
   rw [sum_comm]
   exact sum_congr rfl (fun n _ => (mul_sum ..).symm)
 rw [hnone, hsome] at hgap
 have hlog:∀ n ∈ S, ∀ i, (n+h i).Prime → realLog ((n+h i:ℕ):ℝ) ≤ 2*realLog X:= by
   intro n hn i hp
   have hnX:(n:ℝ) ≤ X:= (cast_le.mpr (memIocF.mp (mem_filter.mp hn).1).2).trans
     (floor_le hX₀.le)
   have hiX:(h i:ℝ) ≤ X:= (cast_le.mpr (hB i)).trans hBX
   have hsum:((n+h i:ℕ):ℝ) ≤ X^(2:ℕ):= by
     rw [Nat.cast_add]
     nlinarith [mul_nonneg hX₀.le (sub_nonneg.mpr hX)]
   have hh:= log_le_log (cast_posN.mpr hp.pos) hsum
   rw [log_powR] at hh
   exact hh
 obtain ⟨n, hn, hrn⟩:= Zz7 r S (fun n i => n+h i) u
   (show 0 ≤ 2*realLog X by positivity) hlog hgap
 have hmod:n ≡ b [MOD M]:= ((mem_filter.mp hn).2.of_dvd hMW).trans hν
 have hbig:M*N+b < n:= by
   have hlt:= (Nat.floor_lt (show 0 ≤ X/2 by positivity)).mp
     (memIocF.mp (mem_filter.mp hn).1).1
   exact_mod_cast (show ((M*N+b:ℕ):ℝ) < n by linarith)
 obtain ⟨x, hx, rfl⟩:= Yo3 hbig hmod
 exact ⟨x, hx, hrn⟩

end MaynardH2

lemma PrimeCluster.cluster_from_distribution:MaynardH2.Ze3 → PrimeCluster.Xa9:= by
 classical
 intro hbv r
 obtain ⟨k, L, hk, hL, c, _, hc, hI, hvar⟩ :=
   MaynardH2.Xb0 (128*((r:ℝ)+1))
 refine ⟨k, fun H M b hcard hM hAdmissible N => ?_⟩
 obtain ⟨H', hsub, hcard'⟩:= Finset.exists_subset_card_eq hcard
 let e:Fin k ≃ H':= (H'.equivFinOfCardEq hcard').symm
 let h:Fin k → ℕ:= fun i => (e i:ℕ)
 have hinj:Injective h:= Subtype.val_injective.comp e.injective
 have hmem:∀ i, h i ∈ H:= fun i => hsub (e i).2
 have hadm:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i:= by
   intro p hp
   obtain ⟨x, hx⟩:= hAdmissible p hp
   exact ⟨x, fun i => hx (h i) (hmem i)⟩
 obtain ⟨x, hx, hr⟩:= MaynardH2.Yu0 hk hL c hc hI hvar hbv h hinj hM hadm N
 let I:= (univF:Finset (Fin k)).filter (fun i => (M*x+b+h i).Prime)
 let f:Fin k ↪ ℕ:= ⟨h, hinj⟩
 have hmap:I.map f ⊆ H.filter (fun a => (M*x+b+a).Prime):= by
   intro a ha
   obtain ⟨i, hi, rfl⟩:= mem_map.mp ha
   exact mem_filter.mpr ⟨hmem i, (mem_filter.mp hi).2⟩
 refine ⟨x, hx, hr.trans ?_⟩
 simpa only [Finset.card_map] using card_le_cardF hmap

open PrimeCluster in
theorem OMA.solution : OMA.R_Erdos968_erdos_968_variants_infinite_decreasingTriples_R1.H1 :=
  Zz3 (cluster_from_distribution (primeBV OAI.LargePrimeGaps.Xa8))
