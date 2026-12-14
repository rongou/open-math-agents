import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R2
import Mathlib

-- Step TwinPrimes.twin_primes.R2.H1.R2.H1, hypothesis H1 of @pRizz's reduction
-- Credit: @mattdax

/-!
# Shifted primes with no prime factor up to X^(1/10)

The proof uses lower and upper inclusion-exclusion weights, built together
by Buchstab recursion. For a set S of odd primes ≤ exp(T), let V(S) be
the product of 1 - 1/(q-1). At index i we allow divisors with log d at
most (i/8) T + C and a relative loss E_i in the main term.

For j = min(i,56) start with index i+1 on primes up to exp(T j/(j+1)).
Insert the remaining primes one at a time. Each insertion subtracts a
weight of the opposite sign at index i-8 times the new divisibility test.
The errors telescope against the fall of V. A sufficient recursion is

  E_i ≥ ρ E_(i+1) + (ρ-1) E'_(i-8),    ρ = 1.0001 (1+1/j).

The ratio bound comes from Mertens' product theorem. For small T use exact
inclusion-exclusion and absorb the cost into C. A finite rational table
and a geometric tail certify E_38 ≤ 0.008 for the lower weight. The weights
have coefficients of absolute value at most one on squarefree odd moduli.

Take T = log X / 10. Then (38/8) T + C ≤ 0.48 log X eventually, so the
shifted-prime Bombieri–Vinogradov estimate controls the remainder. Mertens'
theorem, a finite lower estimate for the twin prime product, and a bound
on Euler's constant give T V ≥ 0.73. The resulting coefficient before
discarding errors is at least 0.992 · 0.999 · 7.3 > 7.23, leaving room
for the distribution error and the removal of p < 32.

The analytic inputs below are self-contained adaptations of existing
Apache-2.0 contributions. Source links and attribution appear with each.
-/

-- Adaptation of @LordMike's proof in mse-511808.R1.H2 to level 12/25.
-- The exponent choices and partial summation are shared with the self-contained
-- R3.H1 argument by @mattdax (PR #261505). Neither file imports the other.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-511808.R1.H2.lean (via LTS Wiki)
namespace CrossSieve
open Filter
/-- Bombieri-Vinogradov at level x^(12/25). -/
def distribution : Prop := ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
  ∑ d ∈ (Finset.range (x + 1)).filter (fun d : ℕ => Squarefree d ∧ Odd d ∧ (d : ℝ) ≤ (x : ℝ) ^ (12 / 25 : ℝ)),
      |(((Finset.range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)
        - (Nat.primeCounting x : ℝ) / (d.totient : ℝ)|
    ≤ ε * (x : ℝ) / Real.log (x : ℝ) ^ 2

end CrossSieve

-- Credit: @LordMike
-- The Bombieri-Vinogradov theorem (namespaces OAI and PrimeCluster, everything before the
-- M511 declarations) is copied from the merged proof
-- proofs/Erdos968.erdos_968.variants.infinite_decreasingTriples.lean by @Kay0k1 (merged PR 92915);
-- its own source credits are kept in the comment below.
/- The Bombieri–Vinogradov analysis uses the merged proof of
Erdos5.erdos_5.variants.hildebrand_maier.R2.H1, adapted there from
OpenAI's OAI.NumberTheory.PrimeGaps, commit 3344da59991ed94f9ba711217b29c1d760badfa6,
under Apache 2.0. The discrete sieve is from the merged proof of
Erdos6.erdos_6.variants.decreasing.R1.H2 by mucoucah. The bounded-range estimate is
from the merged reduction Erdos427.erdos_427.variants.shiu.R2.H1.R1.
The bounded-interval and zero-density lemmas are adapted from the merged
Erdos968.erdos_968.variants.infinite_decreasingTriples.R2 and its step H2. -/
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
abbrev Ja (q:ℕ):=DirichletCharacter ℂ q
namespace OAI
namespace LargePrimeGaps
open Filter
open Set MeasureTheory
open scoped Topology ContDiff
def Ww (k n:ℕ):ℕ:= (arithZeta^k) n
lemma Ja7 (k n:ℕ) :
   Ww (k+1) n=∑ d∈n.divisors,Ww k d:= by
 simp only [Ww,pow_succ,ArithmeticFunction.mul_zeta_apply]
lemma Jbu (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d:ℝ))*(harmonic Q:ℝ):= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q:ℝ)) =
     ∑ x∈s,f (e x).1/(e x).1/(e x).2:= by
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
   _=∑ x∈s.image e,f x.1/(x.1:ℝ)/(x.2:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1:ℝ)/(x.2:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=_:= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,sum_mul,mul_sum,
       harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     rw [sum_comm]
lemma XZ (k Q:ℕ) :
   (∑ q∈IccF 1 Q,(Ww k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q=0
   · subst Q; simp
   · have hQ1:1≤Q:= one_le_iff_ne_zeroN.mpr hQ
     simp only [Ww,pow_zero,ArithmeticFunction.one_apply,Nat.cast_ite,cast_one,CharP.cast_eq_zero,ite_div,one_div,zero_div,Finset.sum_ite_eq',Finset.mem_Icc,Std.le_refl,hQ1,and_self,↓reduceIte,inv_one]
 | succ k ih =>
   have h:= Jbu (fun n=>(Ww k n:ℝ))
     (fun n=>cast_nonneg _) Q
   simp only [Ja7,Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
     exact sum_nonneg fun _ _=>inv_nonneg.mpr (cast_nonneg _))
def JaX (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n∈(IocF L U).filter (fun n=>n%q=c),f n
def Zd (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 JaX f 0 Y q c
def Jr (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma Ja6 (X:ℕ) {q c:ℕ} (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt X q c-(X:ℝ)/q.totient| ≤
     (Jr X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c=>if Nat.Coprime c q then
   NNReal.mk (|Zd mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop,NNReal.coe_mk,floor_natCast,Jr] using hr
def Wr:Prop :=
 ∀ A:ℝ,0<A → ∃ b:ℝ,0<b∧∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x →
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (Jr x q:ℝ))≤M*x*(realLog x)^(-A)
lemma U1 {Q X:ℕ} (hQX:Q≤X) (hL:1≤realLog (X:ℝ)) :
   (harmonic Q:ℝ)≤2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ)≤(harmonic X:ℝ):= by
   simp only [harmonic,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith only [hh,hmono,hL]
open Asymptotics
open Topology
open scoped Convolution Pointwise
def Zf (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
open scoped Classical in
def Jh (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 Zf x χ-if χ=1 then (x:ℂ) else 0
lemma Qj (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Zf x χ=
     (q.totient:ℂ)*(Zd mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold Zf
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [Zd,JaX,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma QN (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ=
     (q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [Jh,mul_sub,sum_sub_distrib]
 rw [Qj x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp
lemma Ux (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= QN x hq hc hcop
 calc
   _=‖(q.totient:ℂ)*((Zd mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _=‖∑ χ:Ja q,χ (c:ZMod q)⁻¹*Jh x χ‖:= congrArg norm hh.symm
   _≤∑ χ:Ja q,‖χ (c:ZMod q)⁻¹*Jh x χ‖:= norm_sum_le _ _
   _≤_:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def Yl (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:Ja q,‖Jh x χ‖)/(q.totient:ℝ)
lemma Jai (x:ℝ) (q:ℕ):0≤Yl x q:= by
 unfold Yl
 positivity
lemma Uw (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤Yl x q:= by
 change (Jr x q:ℝ)≤(⟨Yl x q,Jai x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (Ux x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma UN (X:ℕ) {q:ℕ} (hq:0<q) :
   (∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
     mangoldt n)≤(Nat.log 2 X:ℝ)*realLog q:= by
 classical
 let S:= (IocF 0 X).filter (fun n=>¬Nat.Coprime n q∧mangoldt n≠0)
 have he:(∑ n∈(IocF 0 X).filter (fun n=>¬Nat.Coprime n q),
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
       _=n:= hpkn
       _≤X:= (memIocF.mp hnI).2
   apply mem_divisors.mpr
   refine ⟨?_,pow_ne_zero _ (ne_of_gt hq)⟩
   rw [←hpkn]
   exact (pow_dvd_pow_of_dvd hdp k).trans (pow_dvd_pow q hkX)
 calc
   _≤∑ n∈(q^(Nat.log 2 X)).divisors,mangoldt n :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>vonMangoldt_nonneg)
   _=realLog ((q^(Nat.log 2 X):ℕ):ℝ):= ArithmeticFunction.vonMangoldt_sum
   _=_:= by rw [cast_pow,log_powR]
lemma JaA {q:ℕ} (hq:0<q) (χ:Ja q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma Ve (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Zf x χ-Zf x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hsame (n:ℕ) (hn:Nat.Coprime n q) :
     χ.primitiveCharacter (n:ZMod χ.conductor)=χ (n:ZMod q):= by
   simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime
 have hzero (n:ℕ) (hn:¬Nat.Coprime n q):χ (n:ZMod q)=0 :=
   χ.map_nonunit (fun h=>hn ((ZMod.isUnit_iff_coprime n q).mp h))
 calc
   _=‖∑ n∈IocF 0 ⌊x⌋₊,(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= by
     congr 1
     simp only [Zf,sub_mul,sum_sub_distrib]
   _≤∑ n∈IocF 0 ⌊x⌋₊,‖(χ (n:ZMod q)-χ.primitiveCharacter (n:ZMod χ.conductor))*
       (mangoldt n:ℂ)‖:= norm_sum_le _ _
   _≤∑ n∈(IocF 0 ⌊x⌋₊).filter (fun n=>¬Nat.Coprime n q),mangoldt n:= by
     rw [sum_filter]
     apply sum_le_sum
     intro n _
     by_cases hn:Nat.Coprime n q
     · simp [hn,hsame n hn]
     · simp only [if_pos hn,hzero n hn,zero_sub,norm_mul,norm_neg,norm_real,norm_eq_absR,
         abs_of_nonneg vonMangoldt_nonneg]
       exact mul_le_of_le_one_left vonMangoldt_nonneg
         (χ.primitiveCharacter.norm_le_one _)
   _≤_:= UN _ hq
open scoped Classical in
lemma Vo (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ-Jh x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:Jh x χ-Jh x χ.primitiveCharacter=
     Zf x χ-Zf x χ.primitiveCharacter:= by
   simp only [Jh,JaA hq χ]
   ring
 rw [he]
 exact Ve x hq χ
lemma Xj (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:Ja q) :
   ‖Jh x χ‖≤‖Jh x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (Jh x χ.primitiveCharacter)
   (Jh x χ-Jh x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (Vo x hq χ) _)
lemma VM (x:ℝ) {q:ℕ} (hq:0<q) :
   Yl x q≤
     (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (Ja q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold Yl
 calc
   _≤(∑ χ:Ja q,(‖Jh x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _=>Xj x hq χ)) hphi.le
   _=_:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
open scoped Classical in
def Jx (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive,
   ‖Jh x χ‖
lemma Vp (x:ℝ) (d:ℕ):0≤Jx x d:= by
 unfold Jx
 positivity
open scoped Classical in
lemma JaG (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:Ja q,‖Jh x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,Jx x d:= by
 classical
 let i:Ja q → Sigma (Ja) :=
   fun χ=>⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (Ja) → Ja q :=
   fun p=>if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:Ja q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (Ja d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _=∑ p∈univF.image i,‖Jh x p.2‖:= by rw [sum_image (fun _ _ _ _ h=>hi h)]
   _≤∑ p∈S,‖Jh x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _=>norm_nonneg _)
   _=_:= by rw [Finset.sum_sigma]; rfl
lemma QL (x:ℝ) {q:ℕ} (hq:0<q) :
   (Jr x q:ℝ)≤(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (Uw x hq).trans
 apply (VM x hq).trans
 exact add_le_add_left (divRight_le (JaG x hq) (cast_nonneg _)) _
lemma QF (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q=∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _≤∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _=_:= by simp
lemma Jci (q:ℕ):Ww 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,Ja7]
 calc
   _=∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [Ww,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _=_:= by simp
lemma Qr (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q=>(Ww 2 q:ℝ)/(q:ℝ)) ?_)
   (XZ 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [Jci,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast QF q
lemma X5 (f:ℕ → ℝ) (hf:∀ n,0≤f n) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     (∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2:= by
 classical
 let s:= (IccF 1 Q).sigma fun q=>q.divisors
 let t:= (IccF 1 Q) ×ˢ (IccF 1 Q)
 let e:(a:ℕ)×ℕ → ℕ×ℕ:= fun x=>(x.2,x.1/x.2)
 have he_mem:∀ x∈s,e x∈t:= by
   rintro ⟨q,d⟩ hx
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq1,hqQ⟩:= memIccF.mp hq
   obtain ⟨hdq,hq0⟩:= mem_divisors.mp hd
   have hd0:0<d:= pos_of_dvd_of_pos hdq hq1
   have hdle:d≤q:= le_of_dvdN hq1 hdq
   have hdivpos:0<q/d:= Nat.div_pos hdle hd0
   exact mem_productF.mpr ⟨memIccF.mpr ⟨hd0,hdle.trans hqQ⟩,
     memIccF.mpr ⟨hdivpos,(div_le_selfN q d).trans hqQ⟩⟩
 have he_inj:Set.InjOn e s:= by
   rintro ⟨q,d⟩ hx ⟨q',d'⟩ hy he
   obtain ⟨hq,hd⟩:= mem_sigma.mp hx
   obtain ⟨hq',hd'⟩:= mem_sigma.mp hy
   have hed:d=d':= congrArg Prod.fst he
   have heq:q/d=q'/d':= congrArg Prod.snd he
   have hdq:d∣q:= (mem_divisors.mp hd).1
   have hdq':d'∣q':= (mem_divisors.mp hd').1
   have hqq:q=q':= by rw [← div_mul_cancelN hdq,← div_mul_cancelN hdq',heq,hed]
   subst d'
   subst q'
   rfl
 have hsum:(∑ q∈IccF 1 Q,(∑ d∈q.divisors,f d)/(q.totient:ℝ)) ≤
     ∑ x∈s,f (e x).1/(e x).1.totient/(e x).2.totient:= by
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
   _=∑ x∈s.image e,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ):= by rw [sum_image he_inj]
   _≤∑ x∈t,f x.1/(x.1.totient:ℝ)/(x.2.totient:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr he_mem)
       (fun x _ _=>div_nonneg (div_nonneg (hf _) (cast_nonneg _)) (cast_nonneg _))
   _=(∑ d∈IccF 1 Q,f d/(d.totient:ℝ))*(∑ k∈IccF 1 Q,(1:ℝ)/k.totient):= by
     simp only [t,Finset.sum_product,div_eq_mul_inv,one_mul,sum_mul,mul_sum]
     rw [sum_comm]
   _≤_:= mulLeft_le (Qr Q)
     (sum_nonneg (fun _ _=>div_nonneg (hf _) (cast_nonneg _)))
lemma V9 (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ))≤
     (∑ d∈IccF 1 Q,Jx x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _≤∑ q∈IccF 1 Q,((∑ d∈q.divisors,Jx x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq=>QL x (memIccF.mp hq).1)
   _=(∑ q∈IccF 1 Q,(∑ d∈q.divisors,Jx x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _≤_:= by
     apply add_le_add (X5 _ (Vp x) Q)
     calc
       _≤∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _=_:= by simp [mul_assoc]
def Jc (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n=>if n≤T then f n else 0,by simp⟩
@[simp] lemma ZI (T n:ℕ) (f:ArithmeticFunction ℝ) :
   Jc T f n=if n≤T then f n else 0:= rfl
lemma Jbo (U V:ℕ) :
   mangoldt =
     Jc U mangoldt+
     Jc V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     Jc V (moebius:ArithmeticFunction ℝ)*
       Jc U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-Jc V moebius)*
       (mangoldt-Jc U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (Jc U mangoldt-mangoldt)*hmu
def Jg (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-Jc U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma Yz (U n:ℕ) :
   Jg U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [Jg,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma Qa (U n:ℕ) :
   0≤Jg U n:= by
 rw [Yz]
 exact sum_nonneg (fun _ _=>by split_ifs <;> positivity)
lemma Qb (U n:ℕ) :
   Jg U n≤realLog n:= by
 rw [Yz,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma VC {U n:ℕ} (hn:n≤U) :
   Jg U n=0:= by
 rw [Yz]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)
open scoped ComplexConjugate
lemma Qp {ι:Type*} (s:Finset ι) (a:ι→ℝ)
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
   linarith only [h]
 have hswap:(∑ i∈s,∑ j∈s,a j^2*w i j)=(∑ i∈s,∑ j∈s,a i^2*w i j):= by
   rw [sum_comm]
   apply sum_congr rfl
   intro i hi
   apply sum_congr rfl
   intro j hj
   rw [hs j hj i hi]
 calc
   _≤_:= hh
   _=_:= by
     simp_rw [←sum_div,sum_add_distrib]
     rw [hswap]
     simp only [mul_sum]
     ring
lemma Wl {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) (c:ι→ℂ) :
   ‖∑ i∈s,c i•v i‖^2≤∑ i∈s,‖c i‖^2*(∑ j∈s,‖inner ℂ (v i) (v j)‖):= by
 calc
   _=∑ i∈s,∑ j∈s,(conj (c i)*(c j*inner ℂ (v i) (v j))).re:= by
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
   _≤∑ i∈s,∑ j∈s,‖c i‖*‖c j‖*‖inner ℂ (v i) (v j)‖:= by
     apply sum_le_sum
     intro i _
     apply sum_le_sum
     intro j _
     simpa only [norm_mul,Complex.norm_conj,mul_assoc] using
       re_le_norm (conj (c i)*(c j*inner ℂ (v i) (v j)))
   _≤_:= Qp s (fun i=>‖c i‖)
     (fun i j=>‖inner ℂ (v i) (v j)‖) (fun _ _ _ _=>norm_nonneg _)
     (fun i _ j _=>by rw [←inner_conj_symm,Complex.norm_conj])
lemma Jbz {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i=>inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i•v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _=>sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (Wl s v c).trans
   calc
     _≤∑ i∈s,‖c i‖^2*B:= sum_le_sum
       (fun i hi=>mulLeft_le (hrows i hi) (sq_nonneg _))
     _=B*A:= by rw [←sum_mul,mul_comm]
 have hxy:inner ℂ x y=(A:ℂ):= by
   simp only [y,inner_sum,inner_smul_right,A,Complex.ofReal_sum]
   apply sum_congr rfl
   intro i _
   change inner ℂ (v i) x*inner ℂ x (v i)=_
   rw [←inner_conj_symm x (v i)]
   simpa only [Complex.normSq_eq_norm_sq,c] using Complex.mul_conj (inner ℂ (v i) x)
 have hn:= norm_inner_le_norm (𝕜:=ℂ) x y
 rw [hxy,norm_real,norm_eq_absR,abs_of_nonneg hA] at hn
 have hn2:A^2≤‖x‖^2*‖y‖^2:= by nlinarith only [hA,hn,norm_nonneg x,norm_nonneg y]
 have hprod:= mulLeft_le hy (sq_nonneg ‖x‖)
 change A≤B*‖x‖^2
 by_cases hA0:A=0
 · rw [hA0]
   exact mul_nonneg hB (sq_nonneg _)
 · apply le_of_mul_le_mul_right (a:= A) ?_ (lt_of_le_of_ne hA (Ne.symm hA0))
   calc
     A*A=A^2:= by ring
     _≤_:= hn2.trans hprod
     _=(B*‖x‖^2)*A:= by ring
def JI (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma Jcr:JI 0=1:= by simp [JI]
@[simp] lemma Jcq (x:ℝ):‖JI x‖=1:= by simp [JI,Complex.norm_exp]
lemma JbY (x y:ℝ):JI (x+y)=JI x*JI y:= by
 unfold JI
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma JbO (x:ℝ):conj (JI x)=JI (-x):= by
 unfold JI
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul,Complex.conj_I,Complex.conj_ofReal]
 push_cast
 ring
lemma Jap (n:ℕ) (x:ℝ):JI ((n:ℝ)*x)=JI x^n:= by
 unfold JI
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma JaK {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖JI x-1‖:= by
 rw [JI,Complex.norm_exp_I_mul_ofReal_sub_one]
 have hs:|Real.pi*x|≤Real.pi/2:= by
   rw [abs_mul,abs_of_pos pi_pos]
   nlinarith only [hx,pi_pos]
 have h:= Real.mul_abs_le_abs_sin hs
 rw [abs_mul,abs_of_pos pi_pos] at h
 have hpi:Real.pi≠0:= ne_of_gt pi_pos
 have he:2/Real.pi*(Real.pi*|x|)=2*|x|:= by field_simp
 rw [he] at h
 have hid:2*Real.pi*x/2=Real.pi*x:= by ring
 rw [hid,norm_eq_absR,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<2)]
 linarith only [h]
lemma XS (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,JI ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= JaK hx
 have hn:0<‖JI x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (JI x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖JI x^N-1‖≤2:= by
   calc
     _≤‖JI x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _=2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,JI x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [Jap]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 linarith only [htimes]
lemma Jbc {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
   (ht:∀ i∈s,1≤t i∧t i≤D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(harmonic D:ℝ):= by
 classical
 let r:ι→ℕ:= fun i=>⌊t i⌋₊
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
   rcases le_abs.mp h with h|h <;> linarith only [hjl,hiu,h,hil,hju]
 calc
   _≤∑ i∈s,1/(r i:ℝ):= by
     apply sum_le_sum
     intro i hi
     apply one_div_le_one_div_of_le
     · exact_mod_cast (memIccF.mp (hr i hi)).1
     · exact floor_le (le_trans (by norm_num:(0:ℝ)≤1) (ht i hi).1)
   _=∑ k∈s.image r,1/(k:ℝ):= (sum_image (f:= fun k:ℕ=>(1:ℝ)/k) hinj).symm
   _≤∑ k∈IccF 1 D,1/(k:ℝ) :=
     sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hr)
       (fun _ _ _=>by positivity)
   _=_:= by simp [harmonic_eq_sum_Icc]
lemma Qw {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= Jbc s (fun i => (D:ℝ)*t i) D
   (fun i hi => ⟨by have h:= mulLeft_le (ht i hi).1 hDr.le
                    field_simp at h
                    linarith only [h],
     by nlinarith only [(ht i hi).2]⟩)
   (fun i hi j hj hij => by
     rw [←mul_sub,abs_mul,abs_of_pos hDr]
     have h:= (div_le_iff₀ hDr).mp (hsep i hi j hj hij)
     linarith only [h])
 have hm:= mulLeft_le hh hDr.le
 rw [mul_sum] at hm
 calc
   _ = ∑ i∈s,(D:ℝ)*(1/((D:ℝ)*t i)):= by
     apply sum_congr rfl
     intro i _
     field_simp
   _ ≤ _:= hm
@[simp] lemma Jcp (m:ℤ):JI m=1:= by
 unfold JI
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma Jb7 (x:ℝ) (m:ℤ):JI (x-m)=JI x:= by
 rw [sub_eq_add_neg,JbY]
 have h:JI (-(m:ℝ))=1:= by simpa using Jcp (-m)
 rw [h,mul_one]
def Yr (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma U6 (x:ℝ):|Yr x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [Yr]
 exact abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩
lemma JbV (x:ℝ):JI (Yr x)=JI x:= Jb7 _ _
lemma QJ (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,JI ((n:ℝ)*Yr x))=
     ∑ n∈rangeF N,JI ((n:ℝ)*x):= by
 simp_rw [Jap,JbV]
lemma VN {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|Yr (θ i-a)-Yr (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [Yr]
 convert h using 2
 push_cast
 ring
lemma YI {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j=>Yr (θ j-θ i)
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
   exact VN s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j=>decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply Qw _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(U6 _).trans (by norm_num)⟩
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
   have he:= Finset.sum_filter_add_sum_filter_not t (fun j=>0≤r j) (fun j=>1/|r j|)
   linarith only [hp,hm,he]
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _≤∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←QJ]
       exact XS N (U6 _) (hn j hj)
     _=(∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _≤_:= by linarith only [hrec]
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith only [hoff]
def Zo (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n=>JI (-((n:ℕ):ℝ)*θ))
lemma Qf (N:ℕ) (θ η:ℝ) :
   inner ℂ (Zo N θ) (Zo N η)=
     ∑ n∈rangeF N,JI ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 simp_rw [mul_comm (JI _)]
 simp_rw [JbO,←JbY]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ=>JI ((n:ℝ)*(θ-η))) N
lemma WZ (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (Zo N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,Zo]
 apply sum_congr rfl
 intro n _
 rw [JbO]
 congr 2
 ring
lemma Jal {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _=>by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (Zo N (θ i))
     (Zo N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [Qf]
   have hh:= YI s (fun i=>-θ i) hD
     (fun j hj k hk hjk m=>by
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
 have h:= Jbz s (fun i=>Zo N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [WZ,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma Jb4 (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h=>hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma VG {r t:ℚ} {Q:ℕ}
   (hr:0≤r ∧ r<1) (ht:0≤t ∧ t<1) (hrt:r≠t)
   (hrQ:r.den≤Q) (htQ:t.den≤Q) (m:ℤ) :
   1/((Q^2:ℕ):ℝ)≤|(r:ℝ)-(t:ℝ)-m|:= by
 have hu0:r-t-(m:ℚ)≠0:= by
   intro he
   have hm0:m=0:= by
     have hlo:(-1:ℚ)<(m:ℚ):= by linarith only [he,hr.1,ht.2]
     have hup:(m:ℚ)<1:= by linarith only [he,ht.1,hr.2]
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
 have hl:= Jb4 (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma VH (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r∧r<1∧r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= Jal s (fun r=>(r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m=>VG
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h
lemma JbN {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma Ua {q:ℕ} [NeZero q] (χ:Ja q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:Ja q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [JbN]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma QA {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k=>χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:Ja q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [Ua,mul_comm]
 exact hh
lemma Up {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= QA hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def Z0 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (Ja q):= WithLp.toLp 2 (fun χ=>χ u)
lemma JbU {q:ℕ} [NeZero q] (χ:Ja q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma Jae {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (Z0 u) (Z0 v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,Z0]
 simp_rw [JbU]
 have he:(∑ χ:Ja q,χ v*χ (u.val⁻¹))=
     ∑ χ:Ja q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma Jbj {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (Z0 u) (Z0 v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [Jae]
   simp_rw [apply_ite norm]
   simp
 have h:= Wl univF (fun u:(ZMod q)ˣ=>Z0 u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,Z0,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def JY {q N:ℕ} (a:Fin N→ℂ) (χ:Ja q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def Jt {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma Qz {q:ℕ} {χ:Ja q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma Ja1 {q:ℕ} [NeZero q] (χ:Ja q) (f:ZMod q→ℂ) :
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
lemma Y8 {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:Ja q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*JY a χ=
     ∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (Qz hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold JY
 rw [mul_sum]
 calc
   _=∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _=∑ x:ZMod q,(χ⁻¹) x*Jt a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,Jt]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _=∑ u:(ZMod q)ˣ,(χ⁻¹) u*Jt (q:=q) a (u:ZMod q):= Ja1 _ _
   _=_:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
open scoped Classical in
lemma Jaz {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖JY a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖Jt (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _=∑ χ∈(univF:Finset (Ja q)).filter (fun χ=>χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ=>‖z‖^2) (Y8 a hp)
       rwa [norm_mul,mul_pow,Up (Qz hp)] at h
     _≤∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>sq_nonneg _)
     _=∑ χ:Ja q,‖∑ u:(ZMod q)ˣ,Jt (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:Ja q=>χ⁻¹)
         inv_involutive.bijective _ _ (fun _=>rfl)
     _≤_:= Jbj _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def ZU {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma UX {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(ZU u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:ZU u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [ZU,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)),Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma Vi {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤ZU u∧ZU u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def Wu {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= ZU x.2
lemma QI (Q:ℕ) :
   Injective (Wu (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [Wu,UX] at hd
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
lemma UL {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   Jt (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(ZU u:ℝ)):= by
 unfold Jt
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI ZU
 push_cast
 congr 1
 ring
open scoped Classical in
lemma Z6 (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),
       ‖JY a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (Wu (Q:=Q))
 have hs:∀ r∈s,0≤r∧r<1∧r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(Vi u).1,(Vi u).2,by
     rw [Wu,UX]
     omega⟩
 calc
   _≤∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖Jt (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _=>Jaz a)
   _=∑ r∈s,‖∑ n:Fin N,a n*JI (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (QI Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [UL]
     rfl
   _≤_:= VH s hQpos hs N a
lemma JaN {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
open scoped Classical in
def Jl (Q:ℕ)
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (Ja (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
open scoped Classical in
lemma Y3 {Q:ℕ}
   (f:(q:Fin Q)→Ja (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤Jl Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _=>hf q χ))
open scoped Classical in
lemma JaB {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   (Jl Q (fun q χ=>f q χ*g q χ))^2≤
     Jl Q (fun q χ=>f q χ^2)*
     Jl Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,Ja (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,Ja (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→Ja (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,Ja (q.val+1),w x*a x.1 x.2)=
       Jl Q a:= by
   rw [Fintype.sum_sigma]
   unfold Jl
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split_ifs <;> simp
 have h:=JaN univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _=>hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
open scoped Classical in
lemma Wz (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (Jl Q (fun _ χ=>‖JY a χ*JY b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=JaB (Q:=Q)
   (fun _ χ=>‖JY a χ‖) (fun _ χ=>‖JY b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (Z6 Q M a) (Z6 Q N b)
   (Y3 _ (fun _ _=>sq_nonneg _))
   ((Y3 _ (fun _ _=>sq_nonneg _)).trans (Z6 Q M a)))
lemma Wm {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,JI ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=YI s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,JI ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith only [h]
lemma V2 {q:ℕ} [NeZero q] {a b:ZMod q}
   (hab:a≠b) (m:ℤ) :
   1/(q:ℝ)≤|(a.val:ℝ)/q-(b.val:ℝ)/q-m|:= by
 have hz:(a.val:ℤ)-(b.val:ℤ)-m*(q:ℤ)≠0:= by
   intro he
   have h:=congrArg (fun t:ℤ=>(t:ZMod q)) he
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
lemma XP {q N:ℕ} [NeZero q] (u:ZMod q) :
   Jt (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,JI ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold Jt
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold JI
 push_cast
 congr 1
 ring
lemma W9 {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,JI ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=Wm univF θ (by omega:0<q)
     (fun _ _ _ _ hne m=>V2 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=Y8 (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _=‖∑ u:(ZMod q)ˣ,Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,JY,one_mul] using congrArg norm hg
     _≤∑ u:(ZMod q)ˣ,‖Jt (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _≤∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,XP]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _=∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _≤∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _=>norm_nonneg _)
     _≤_:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=Up (Qz hχ)
   rw [←hs,Real.sqrt_sq (norm_nonneg _)]
 rw [hgn] at hnorm
 have hsq:(sqrtR (q:ℝ))^2=(q:ℝ):= sq_sqrt (cast_nonneg _)
 have hpos:0<sqrtR (q:ℝ):= Real.sqrt_pos.mpr (by exact_mod_cast (show 0<q by omega))
 have he:(q:ℝ)*(harmonic q:ℝ)=sqrtR q*(sqrtR q*(harmonic q:ℝ)):= by
   calc
     _=(sqrtR (q:ℝ))^2*(harmonic q:ℝ):= by rw [hsq]
     _=_:= by ring
 rw [he] at hnorm
 exact (mul_le_mul_iff_right₀ hpos).mp hnorm
lemma UK (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
   (hw0:0≤w 0) {B:ℝ} (hB:0≤B) (N:ℕ)
   (hg:∀ n≤N,‖∑ i∈rangeF n,g i‖≤B) :
   ‖∑ i∈rangeF N,(w i:ℂ)*g i‖≤2*w (N-1)*B:= by
 have hwpos (n:ℕ):0≤w n:= hw0.trans (hw (zero_leN n))
 have hd (n:ℕ):0≤w (n+1)-w n:= sub_nonneg.mpr (hw (by omega))
 have he:=Finset.sum_range_by_parts w g N
 simp only [real_smul] at he
 rw [he]
 calc
   _≤‖(w (N-1):ℂ)*(∑ i∈rangeF N,g i)‖+
       ‖∑ i∈rangeF (N-1),((w (i+1)-w i:ℝ):ℂ)*(∑ j∈rangeF (i+1),g j)‖:= norm_sub_le _ _
   _≤w (N-1)*B+(∑ i∈rangeF (N-1),(w (i+1)-w i)*B):= by
     apply add_le_add
     · rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hwpos _)]
       exact mulLeft_le (hg N le_rfl) (hwpos _)
     · refine (norm_sum_le _ _).trans (sum_le_sum ?_)
       intro i hi
       rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hd _)]
       exact mulLeft_le (hg (i+1) (by have h:=mem_rangeF.mp hi; omega)) (hd _)
   _=w (N-1)*B+(w (N-1)-w 0)*B:= by rw [←sum_mul,Finset.sum_range_sub]
   _≤_:= by nlinarith only [hw0,hB]
lemma Jq:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma Jax {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=UK (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   Jq (by simp) hB N (fun n _=>by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact W9 hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (Jq (sub_leN N 1)) (by norm_num)) hB)
lemma Jaa {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*
       (2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · exact (Jax hq hχ _).trans
         (mulRight_le
           (mulLeft_le (Jq (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]
lemma Jbx {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive) (X D:ℕ) (a:ℕ→ℂ) :
   ‖∑ d∈IccF 1 D,a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖≤
     (∑ d∈IccF 1 D,‖a d‖)*(sqrtR q*(harmonic q:ℝ)):= by
 calc
   _≤∑ d∈IccF 1 D,‖a d*χ (d:ZMod q)*
     (∑ n∈rangeF (X/d+1),χ (n:ZMod q))‖:= norm_sum_le _ _
   _≤∑ d∈IccF 1 D,‖a d‖*(sqrtR q*(harmonic q:ℝ)):= by
     apply sum_le_sum
     intro d _
     rw [norm_mul,norm_mul]
     apply mul_le_mul
     · exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
     · rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) (X/d+1)]
       exact W9 hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _=_:= by rw [sum_mul]
def Js {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma J7 {N:ℕ} (a:Fin N→ℂ):0 ≤ Js a:= sqrt_nonneg _
lemma Ws {N:ℕ} (a:Fin N→ℂ) :
   Js a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
open scoped Classical in
def Jz {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
open scoped Classical in
lemma Yq {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a) ≤ Js a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [Jz]
 split <;> simp
open scoped Classical in
lemma WO {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   Js (Jz p a)^2+Js (Jz (fun n=>¬p n) a)^2=
     Js a^2:= by
 rw [Ws,Ws,Ws,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [Jz,h]
lemma JbQ {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Js (Jz p a)*Js (Jz r b)+
     Js (Jz (fun m=>¬p m) a)*Js (Jz (fun n=>¬r n) b) ≤
     Js a*Js b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then Js (Jz p a) else Js (Jz (fun m=>¬p m) a))
   (fun z=>if z then Js (Jz r b) else Js (Jz (fun n=>¬r n) b))
 simp at h
 rw [WO,WO,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (J7 _) (J7 _))
   (mul_nonneg (J7 _) (J7 _))) (mul_nonneg (J7 a) (J7 b))).mp h
def JD (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma ZP (Q M N:ℕ):0 ≤ JD Q M N:= by
 unfold JD
 positivity
lemma Vb (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   Jl Q (fun _ χ=>‖JY a χ*JY b χ‖) ≤
     JD Q M N*Js a*Js b:= by
 have h:=Wz Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(JD Q M N*Js a*Js b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,Ws,Ws]
   unfold JD
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (Y3 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (ZP _ _ _) (J7 _))
     (J7 _))).mp h
open scoped Classical in
lemma UZ {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,f q χ≤g q χ):Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
open scoped Classical in
lemma YU {Q:ℕ}
   (f g:(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>f q χ+g q χ)=
     Jl Q f+Jl Q g:= by
 simp only [Jl,sum_add_distrib,mul_add]
def JT {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
open scoped Classical in
lemma Jbq {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (H:ℕ) :
   JT a b t χ=
     JT (Jz (fun m=>t m≤H) a) (Jz (fun n=>n.val<H) b) t χ+
     JY (Jz (fun m=>¬t m≤H) a) χ*
       JY (Jz (fun n=>n.val<H) b) χ+
     JT (Jz (fun m=>¬t m≤H) a) (Jz (fun n=>¬n.val<H) b) t χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m≤H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [Jz,hm,hn,ht] <;> (try omega) ; ring
open scoped Classical in
lemma Jba {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:Ja q) (hb:∀ n,b n≠0→n.val=L) :
   JT a b t χ=
     JY (Jz (fun m=>L<t m) a) χ*JY b χ:= by
 unfold JT JY
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,Jz]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [Jz,he,ht] ; ring
lemma XY (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:Ja (q.val+1)) :=
     Jba a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (Vb Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (Yq _ _) (ZP _ _ _))
       (J7 _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=Jz p a
   let a₁:=Jz (fun m=>¬p m) a
   let b₀:=Jz r b
   let b₁:=Jz (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,Jz,r] at hn
       split_ifs at hn with h;exacts [⟨hn,h⟩,absurd rfl hn]
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,Jz,r] at hn
       split_ifs at hn with h;exacts [absurd rfl hn,⟨hn,h⟩]
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= UZ (Q:=Q)
     (f:=fun _ χ=>‖JT a b t χ‖)
     (g:=fun _ χ=>‖JT a₀ b₀ t χ‖+
       ‖JY a₁ χ*JY b₀ χ‖+
       ‖JT a₁ b₁ t χ‖) (fun _ χ=>by
         rw [Jbq a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [YU,YU] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=Vb Q M N a₁ b₀
   have hpair:=JbQ p r a b
   have hcross:Js a₁*Js b₀ ≤ Js a*Js b :=
     mul_le_mul (Yq _ _) (Yq _ _)
       (J7 _) (J7 _)
   have hC:=ZP Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change Js a₀*Js b₀+Js a₁*Js b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*JD Q M N*
     (Js a₀*Js b₀+Js a₁*Js b₁) ≤ _ at hp
   push_cast
   linarith only [hsplit,h0,h1,hR,hp,hc]
lemma Jbp (Q M N k:ℕ) (hk:N≤2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   Jl Q (fun _ χ=>‖JT a b t χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*Js a*Js b:= by
 apply XY Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma Vk (X:ℕ) (F:ℕ→ℕ→ℂ) :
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
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨hd,by nlinarith only [hnX,hdm,hm]⟩,
     memIccF.mpr ⟨hm,(le_div_iff_mul_leN hd).mpr (by linarith only [hnX,hdm])⟩⟩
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
   exact mem_sigma.mpr ⟨memIccF.mpr ⟨by nlinarith only [hd1,hm1],
     by have h: m*d ≤ X:=(le_div_iff_mul_leN hd1).mp hmX; linarith only [h]⟩,
     mem_divisorsAntidiagonal.mpr ⟨rfl,by positivity⟩⟩
 · intro x _; rfl
def Jf {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:Ja q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma ZT {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold Jf
 calc
   _=∑ n∈IccF 1 X,∑ p∈n.divisorsAntidiagonal,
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
   _=_:= by
     rw [Vk X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma JbE {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f+g) χ=Jf X f χ+Jf X g χ:= by
 simp [Jf,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma JbD {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f-g) χ=Jf X f χ-Jf X g χ:= by
 unfold Jf
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma Xw {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X mangoldt χ=
     Jf X (Jc U mangoldt) χ+
     Jf X (Jc V moebius*ArithmeticFunction.log) χ-
     Jf X (Jc V moebius*
       Jc U mangoldt*arithZeta) χ+
     Jf X ((moebius-Jc V moebius)*
       Jg U) χ:= by
 have h:=congrArg (fun f=>Jf X f χ) (Jbo U V)
 simpa only [JbE,JbD,Jg,mul_assoc] using h
lemma W8 {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):Js a ≤ sqrtR N*A:= by
 have hh:Js a^2 ≤ (N:ℝ)*A^2:= by
   rw [Ws]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (J7 _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def Ze (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def Zi (U N:ℕ):Fin N→ℂ :=
 fun n=>(Jg U n.val:ℂ)
lemma QU (V M:ℕ) (m:Fin M) :
   ‖Ze V M m‖ ≤ 1:= by
 unfold Ze
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma QT (V M:ℕ) :
   Js (Ze V M) ≤ sqrtR M:= by
 simpa only [mul_one] using W8 (Ze V M)
   zero_le_one (QU V M)
lemma Qo (U N:ℕ) (n:Fin N) :
   ‖Zi U N n‖≤realLog N:= by
 rw [Zi,norm_real,norm_eq_absR,
   abs_of_nonneg (Qa _ _)]
 exact (Qb _ _).trans (Jq n.isLt.le)
lemma Qn (U N:ℕ) :
   Js (Zi U N) ≤ sqrtR N*realLog N:= by
 apply W8 _ _ (Qo U N)
 simpa using Jq (zero_leN N)
lemma U8 (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   Jl Q (fun _ χ=>‖JT
     (Jz p (Ze V M))
     (Jz r (Zi U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*JD Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=Jbp Q M N k hk
   (Jz p (Ze V M))
   (Jz r (Zi U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*JD Q M N :=
   mul_nonneg (by positivity) (ZP _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((Yq _ _).trans (QT _ _)) hC
 · exact (Yq _ _).trans (Qn _ _)
 · exact J7 _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma Zq {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) (hF:F 0=0) (N:ℕ) :
   (∑ n∈IccF 1 N,F n)=∑ n∈rangeF (N+1),F n:= by
 apply sum_subset
 · intro n hn
   have h:=memIccF.mp hn
   exact mem_rangeF.mpr (by omega)
 · intro n hn hn'
   have h:=mem_rangeF.mp hn
   have hh:¬(1≤n∧n≤N):=by simpa only [not_and,not_le,Finset.mem_Icc] using hn'
   have he:n=0:=by omega
   simpa [he] using hF
lemma WB {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K≤N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma Uc {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     JT (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [ZT]
 rw [Zq (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul,Nat.div_zero,Order.lt_one_iff,Finset.Icc_eq_empty_of_lt,Finset.sum_empty,mul_zero])]
 have he:JT (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT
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
 rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [←WB (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma Vh {q:ℕ} (X U V:ℕ) (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [Uc]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [Ze,hm,not_lt_of_ge hm]
 · simp [Ze,hm,lt_of_not_ge hm]
def Ym (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma Ja8 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:Ja q) :
   ‖Jf X f χ‖≤Ym X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma WK (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0≤A) (hf:∀ n∈IccF 1 D,|f n|≤A) :
   Ym X (Jc D f)≤(D:ℝ)*A:= by
 have he:Ym X (Jc D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n≤D),|f n|:= by
   simp only [Ym,ZI,sum_filter]
   apply sum_congr rfl
   intro n _
   split_ifs <;> simp
 rw [he]
 have hs:(IccF 1 X).filter (fun n=>n≤D)⊆IccF 1 D:= by
   intro n hn
   obtain ⟨hn,hnD⟩:=mem_filter.mp hn
   exact memIccF.mpr ⟨(memIccF.mp hn).1,hnD⟩
 calc
   _≤∑ _n∈(IccF 1 X).filter (fun n=>n≤D),A :=
     sum_le_sum (fun n hn=>hf n (hs hn))
   _=(((IccF 1 X).filter (fun n=>n≤D)).card:ℝ)*A:= by simp
   _≤(D:ℝ)*A:= by
     apply mulRight_le _ hA
     exact_mod_cast (by simpa only [Nat.card_Icc,add_tsub_cancel_right] using card_le_cardF hs)
lemma WL {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*ArithmeticFunction.log) χ‖ ≤
     Ym X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact Zq _ (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul]) _
 simp only [he]
 have h:=Jaa hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h
lemma WA {q:ℕ} (hq:1<q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖Jf X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     Ym X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [ZT]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact Zq _ (by simpa only [cast_zero] using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=Jbx hq hχ X X (fun d=>(f d:ℂ))
 simpa only [Ym,norm_real,norm_eq_absR] using h
lemma Q5 (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V<n):(Jc U f*Jc V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1≤U
 · by_cases h2:p.2≤V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [ZI,h2]
 · simp [ZI,h1]
lemma Qm (U V n:ℕ) :
   |(Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt) n|≤realLog n:= by
 rw [mul_apply]
 calc
   _≤∑ p∈n.divisorsAntidiagonal,
       |Jc V (moebius:ArithmeticFunction ℝ) p.1*
         Jc U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _≤∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |Jc V (moebius:ArithmeticFunction ℝ) p.1|≤1:= by
       rw [ZI]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |Jc U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [ZI]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _=_:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma Qk (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):Jc D f=f:= by
 ext n
 by_cases hn:n≤D
 · simp [ZI,hn]
 · simp [ZI,hn,hf n (lt_of_not_ge hn)]
lemma Ja2 (X U:ℕ) :
   Ym X (Jc U mangoldt)≤(U:ℝ)*realLog U:= by
 apply WK
 · simpa using Jq (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (Jq (memIccF.mp hn).2)
lemma Jbf (X V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ))≤V:= by
 have h:=WK X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma XX (X U V:ℕ) :
   Ym X (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)≤(V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=Jc V (moebius:ArithmeticFunction ℝ)*
   Jc U mangoldt
 have he:Jc (V*U) f=f :=
   Qk _ _ (fun n hn=>Q5 V U n _ _ hn)
 change Ym X f≤_
 rw [←he]
 apply WK
 · simpa only [cast_mul,CharP.cast_eq_zero,Real.log_zero] using Jq (zero_leN (V * U))
 · intro n hn
   exact (Qm U V n).trans (Jq (memIccF.mp hn).2)
lemma JaZ {q:ℕ} (hq:1 < q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖JT (Ze V (X+1))
       (Zi U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (Ja8 X (Jc U mangoldt) χ).trans
   (Ja2 X U)
 have h1:= (WL hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (Jbf X V) hL)
 have h2:= (WA hq hχ X
   (Jc V (moebius:ArithmeticFunction ℝ)*
     Jc U mangoldt)).trans
     (mulRight_le (XX X U V) hK)
 rw [Xw,Vh]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def JS {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:Ja q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma UQ {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:Ja q) :
   JS X D E a b χ=
     JT (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:JT
     (Jz (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold JT Jz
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
 unfold JS
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←WB (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma Jar {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero=>simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
open scoped Classical in
lemma Uh (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*JD Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=U8 Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:Jz (fun _:Fin (X/D+1)=>True)
     (Zi U (X/D+1))=Zi U (X/D+1):= by
   funext n
   simp [Jz]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:Ja (_q.val+1))=>‖JT
       (Jz (fun m:Fin E=>D ≤ m.val) (Ze V E))
       (Zi U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [UQ X D E hD]
   rfl
 rw [he]
 exact h
lemma XQ {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:Ja q) :
   JS X 1 (X+1) a b χ=JS X 1 E a b χ:= by
 unfold JS
 apply sum_subset
 · intro m hm
   exact mem_IcoF.mpr ⟨(mem_IcoF.mp hm).1,
     ((mem_IcoF.mp hm).2).trans_le hE⟩
 · intro m hm hm'
   have hx:X < m:= by
     have h:=mem_IcoF.mp hm
     have hh:¬(1 ≤ m ∧ m < X+1):= by simpa only [mem_IcoF] using hm'
     omega
   simp only [Nat.div_eq_of_lt hx,zero_add,Finset.range_one,Finset.sum_singleton,hb,cast_zero,zero_mul,mul_zero]
lemma Vg {q:ℕ} (X k:ℕ)
   (hk:X+1≤2^k) (f g:ArithmeticFunction ℝ) (χ:Ja q) :
   Jf X (f*g) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [ZT]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     JS X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold JS
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp only [Finset.mem_Ico,Order.lt_add_one_iff,Finset.mem_Icc]]
   apply sum_congr rfl
   intro m _
   rw [Zq (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp only [ArithmeticFunction.map_zero,Complex.ofReal_zero,cast_zero,zero_mul])]
 rw [he,XQ X (2^k) hk _ _ (by simp)]
 exact Jar _ k
lemma Xv {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈rangeF k,JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Vg X k hk]
 have hf:(fun m=>(((moebius-
       Jc V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]
open scoped Classical in
lemma Jby {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→Ja (q.val+1)→ℝ) :
   Jl Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,Jl Q (f i):= by
 induction s using Finset.cons_induction with
 | empty=>simp [Jl]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,YU,ih]
lemma WR {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma WN {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:Ja q) :
   JS X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(Jg U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(Jg U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [VC hnle]
 rw [hz,mul_zero]
lemma VV {q:ℕ} (X U V k:ℕ) (hk:X+1≤2^k)
   (χ:Ja q) :
   Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1<2^(j+1)∧U<X/2^j),
       JS X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(Jg U n:ℂ)) χ:= by
 rw [Xv X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1<2^(j+1)∧U<X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1<2^(j+1)
 · exact WN X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact WR X U V (2^j) (2^(j+1)) (by omega) χ
lemma UD (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=UZ (Q:=Q)
   (f:=fun _ χ=>‖Jf X
     ((moebius-Jc V moebius)*
       Jg U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖JS X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(Jg U n:ℂ)) χ‖) (fun _ χ=>by
         rw [VV X U V k hk]
         exact norm_sum_le _ _)
 rw [Jby] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact Uh Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma Y5 {a b:ℝ} (ha:0≤a) (hb:0≤b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith only [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma QW {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (Y5 hm hz) (Y5 hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _≤((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _=(sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _=_:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma YB {a b x:ℝ} (ha:0≤a) (hb:0≤b)
   (hx:0≤x) (hab:a*b≤4*x) :
   sqrtR a*sqrtR b≤2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma Vl {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n≤4*x) (hmt:m*t≤4*x) (hnt:n*t≤4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= YB hm hn hx hmn
 have hmt':= YB hm ht.le hx hmt
 have hnt':= YB hn ht.le hx hnt
 have hcross:(m*sqrtR n+n*sqrtR m)*sqrtR t≤8*x:= by
   calc
     _=(sqrtR m*sqrtR n)*
         (sqrtR m*sqrtR t+sqrtR n*sqrtR t):= by
       calc
         _=((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)*sqrtR t:= by rw [sq_sqrt hm,sq_sqrt hn]
         _=_:= by ring
     _≤(2*sqrtR x)*(4*sqrtR x) :=
       mul_le_mul hmn' (by linarith only [hmt',hnt']) (by positivity) (by positivity)
     _=_:= by linarith only [sq_sqrt hx]
 have hc:m*sqrtR n+n*sqrtR m≤8*x/sqrtR t :=
   (le_div_iff₀ (Real.sqrt_pos.mpr ht)).mpr hcross
 apply (QW hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma U9 (X T j:ℕ)
   (hleft:T+1<2^(j+1)) (hright:T<X/2^j) :
   (2^(j+1))*(X/2^j+1)≤4*X ∧
   (2^(j+1))*(T+1)≤4*X∧(X/2^j+1)*(T+1)≤4*X:= by
 have hD:0<2^j:= pow_pos (by omega) _
 have hprod:(T+1)*2^j≤X:= (le_div_iff_mul_leN hD).mp (by omega)
 have hX:2^j≤X:= by nlinarith only [hprod]
 have hdiv:= Nat.div_mul_le_self X (2^j)
 have hpow:2^(j+1)=2*2^j:= by rw [pow_succ]; omega
 have harea:(2^(j+1))*(X/2^j+1)≤4*X:= by rw [hpow]; linarith only [hX,hdiv]
 refine ⟨harea,?_,?_⟩
 · rw [hpow]
   linarith only [hprod]
 · exact (Nat.mul_le_mul_left (X/2^j+1) hleft.le).trans (by simpa only [Nat.mul_comm] using harea)
def J1 (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma Yf (n:ℕ):0≤(harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma YK (Q X T:ℕ):0≤J1 Q X T:= by
 have hh:=Yf (Q^2)
 unfold J1
 positivity
lemma VB (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   JD Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       J1 Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=U9 X T j hleft hright
 apply Vl (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (Yf _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma WQ (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun _ χ=>‖Jf X
     ((moebius-Jc T moebius)*
       Jg T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 apply (UD Q X T T k hk).trans
 let K:=((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ)
 have hK:0≤K:= mul_nonneg
   (mul_nonneg (by positivity) (YK _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1≤X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=VB Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ)≤realLog (X+1:ℕ) :=
     Jq (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0≤realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1≤X/2^j+1 by omega))
   calc
     _=((k:ℝ)+1)*(JD Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _≤K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (YK _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1<2^(j+1)∧T<X/2^j)).card:ℝ)≤k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
open scoped Classical in
lemma Xk {Q:ℕ}
   {f g:(q:Fin Q)→Ja (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ≤g q χ) :
   Jl Q f≤Jl Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
open scoped Classical in
lemma XM (Q:ℕ) {A:ℝ} (hA:0≤A) :
   Jl Q (fun _ _=>A)≤(Q:ℝ)^2*A:= by
 classical
 calc
   _≤∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0<d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0<(d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (Ja d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (Ja d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ)≤d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (Ja d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,A)≤_
     rw [sum_const,nsmul_eq_mul]
     calc
       _≤(d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _=(d:ℝ)*A:= by field_simp
       _≤(Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d≤Q by dsimp [d]; omega)) hA
   _=_:= by simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
def Jn (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma JP (n:ℕ):0≤realLog (n:ℝ):= by simpa using Jq (zero_leN n)
lemma ZB (Q X T:ℕ):0≤Jn Q X T:= by
 have hQ:=JP Q
 have hT:=JP T
 have hX:=JP (X+1)
 have hTT:=JP (T*T)
 unfold Jn
 positivity
lemma XN {q Q:ℕ} (hqQ:q≤Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (Jq hqQ)))
   (Yf _) (sqrt_nonneg _)
lemma UI {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:Ja q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖Jf X mangoldt χ‖ ≤
     Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖:= by
 rw [Vh]
 apply (JaZ hq hχ X T T).trans
 apply add_le_add_left
 unfold Jn
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (XN hqQ)
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)
 · exact mulLeft_le (XN hqQ)
     (mul_nonneg (cast_nonneg _) (JP _))
lemma QH (Q X T k:ℕ) (hk:X+1≤2^k) :
   Jl Q (fun q χ=>if 1<q.val+1 then
     ‖Jf X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have h:=Xk (Q:=Q)
   (f:=fun q χ=>if 1<q.val+1 then ‖Jf X mangoldt χ‖ else 0)
   (g:=fun _ χ=>Jn Q X T+
     ‖Jf X
       ((moebius-Jc T moebius)*
         Jg T) χ‖) (fun q χ hχ=>by
     by_cases hq:1<q.val+1
     · rw [if_pos hq]
       exact UI hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (ZB _ _ _) (norm_nonneg _))
 rw [YU] at h
 exact h.trans (add_le_add (XM _ (ZB _ _ _))
   (WQ Q X T k hk))
lemma Jch {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive):χ≠1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma Jaw {q:ℕ} (X:ℕ) (χ:Ja q) :
   Zf (X:ℝ) χ=Jf X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [Zf,Jf,floor_natCast,he,mul_comm]
open scoped Classical in
lemma VJ (X:ℕ) {q:ℕ} (hq:1<q) :
   Jx (X:ℝ) q=
     ∑ χ∈(univF:Finset (Ja q)).filter DirichletCharacter.IsPrimitive,
       ‖Jf X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [Jh,if_neg (Jch hq (mem_filter.mp hχ).2),
   sub_zero,Jaw]
lemma Xb {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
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
open scoped Classical in
lemma Vz (Q X T k R:ℕ) (hR:1≤R)
   (hk:X+1≤2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*Jn Q X T+
       (k:ℝ)*((k:ℝ)+1)*J1 Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R<d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,Jx (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R<q.val+1 then Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,Xb]
 rw [he,mul_sum]
 apply le_trans (b:=Jl Q (fun q χ=>if 1<q.val+1 then
   ‖Jf X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R<q.val+1
   · have hq1:1<q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←VJ X hq1]
     have hrq:(R:ℝ)≤q.val+1:=by exact_mod_cast hq.le
     calc
       _≤((q.val+1:ℕ):ℝ)*(Jx (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (Vp _ _) (cast_nonneg _))
       _=_:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact QH Q X T k hk
lemma Xa {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   Jn Q X T ≤ Jn P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (Jq hQP))
     (by have h:=JP Q; positivity) (sqrt_nonneg _)
 unfold Jn
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (JP _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (JP _)))
def JZ (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma WI (Q:ℕ):0<JZ Q:= by
 unfold JZ
 have h:=JP (Q^2)
 linarith only [h]
lemma Jcf {q Q:ℕ} (hqQ:q≤Q) :
   (harmonic (q^2):ℝ)≤JZ Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (Jq (Nat.pow_le_pow_left hqQ 2)))
def Jw (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*Jn Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)
lemma Qg (Q X T R k:ℕ) :
   0≤Jw Q X T R k:= by
 have hs:=ZB Q X T
 have hh:=(WI Q).le
 have hl:=JP (X+1)
 unfold Jw
 positivity
lemma VD (Q X T D:ℕ) (hD:1≤D) (hQ:2*D≤Q) :
   J1 (2*D) X T≤(D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (JZ Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X):= by
 let H:=JZ Q
 have hH:0≤H:= (WI Q).le
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hQr:2*(D:ℝ)≤Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)≤((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (Jcf hQ) (sq_nonneg _)
 have hs:sqrtR (((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ)) ≤
     ((2*D:ℕ):ℝ)*sqrtR H:= by
   apply (sqrt_le_sqrt hz).trans_eq
   rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (cast_nonneg _)]
 have htail:(((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X) ≤
     (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= by
   calc
     _=(2*(D:ℝ))*(4*(D:ℝ)*H*sqrtR X):= by push_cast; ring
     _≤(Q:ℝ)*(4*(D:ℝ)*H*sqrtR X) :=
       mulRight_le hQr (by positivity)
     _=_:= by ring
 unfold J1
 calc
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       ((((2*D:ℕ):ℝ)^2*H)*(2*sqrtR X)) :=
     add_le_add (add_le_add le_rfl (mulRight_le hs (by positivity)))
       (mulRight_le hz (by positivity))
   _≤4*(X:ℝ)+(((2*D:ℕ):ℝ)*sqrtR H)*(8*(X:ℝ)/sqrtR (T+1:ℕ))+
       (D:ℝ)*(4*(Q:ℝ)*H*sqrtR X):= add_le_add le_rfl htail
   _=_:= by
     change _=(D:ℝ)*(4*(X:ℝ)/(D:ℝ)+16*sqrtR H*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*H*sqrtR X)
     push_cast
     field_simp
     ring
lemma Xn (Q X T k D:ℕ) (hD:1≤D)
   (hQ:2*D≤Q) (hk:X+1≤2^k) :
   (∑ d∈IocF D (2*D),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     Jw Q X T D k:= by
 have hDr:0<(D:ℝ):= by exact_mod_cast (show 0<D by omega)
 have hdq:((2*D:ℕ):ℝ)≤Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2)≤((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith only [hdq,show (0:ℝ)≤((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*Jn (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*Jn Q X T):= by
   calc
     _≤(((2*D:ℕ):ℝ)^2)*Jn Q X T :=
       mulLeft_le (Xa hQ X T) (sq_nonneg _)
     _≤(((2*D:ℕ):ℝ)*(Q:ℝ))*Jn Q X T :=
       mulRight_le hsq (ZB _ _ _)
     _=_:= by push_cast; ring
 have hbilin:=VD Q X T D hD hQ
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 have h:=(Vz (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold Jw
 ring
lemma WH (Q X T k:ℕ) {R D:ℕ}
   (hR:1≤R) (hRD:R≤D) :
   Jw Q X T D k≤Jw Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ)≤4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0<R by omega))
     (by exact_mod_cast hRD)
 have hC:0≤(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=JP (X+1)
   positivity
 unfold Jw
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma JbP {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero=>simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r≤2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n)≤2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma Ja4 (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),Jx (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*Jw (2^(r+n)) X T (2^r) k:= by
 rw [JbP]
 calc
   _≤∑ _j∈rangeF n,Jw (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1≤2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (Xn (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact WH _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _=_:= by simp
lemma Wg (X T k r n:ℕ) (hk:X+1≤2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 have hR:2^r≤2^(r+n):= pow_le_pow_right₀ (by omega) (by omega)
 have hRpos:1≤2^r:= one_le_pow₀ (by omega)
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
 have h:=V9 (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (Ja4 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma Yy (X T k r n Q:ℕ)
   (hk:X+1≤2^k) (hQ:Q≤2^(r+n)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),Jx (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*Jw (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (Wg X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma JaH (x:ℝ) (q:ℕ) :
   (Jr x q:ℝ)≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (Jr x q:ℝ) ≤
   ((⟨(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |Zd mangoldt ⌊x⌋₊ q c-x/q.totient|≤_
   calc
     _≤|Zd mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _≤(Jr (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (Ja6 ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ)≤q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma QV (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _=>JaH x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _=|x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _≤_:= mulLeft_le (Qr Q) (abs_nonneg _)
lemma WS {x:ℝ} (hx:0≤x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(Jr (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (QV x Q).trans
 apply add_le_add le_rfl
 have h1:0≤x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)|≤1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith only [h]
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
def Jaq:Prop :=
 ∀ A B:ℝ,0<A → 0<B → ∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x → ∀ d:ℕ,0<d → (d:ℝ)≤(realLog x)^B →
     ∀ χ:Ja d,χ.IsPrimitive →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A)
open scoped Classical in
lemma Jab {x M:ℝ} (hM:0≤M) {d:ℕ} (hd:0<d)
   (h:∀ χ:Ja d,χ.IsPrimitive → ‖Jh x χ‖≤M) :
   Jx x d/(d.totient:ℝ)≤M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0<(d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (Ja d)=d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _≤∑ _χ∈(univF:Finset (Ja d)).filter
       DirichletCharacter.IsPrimitive,M:= by
     exact sum_le_sum (fun χ hχ=>h χ (mem_filter.mp hχ).2)
   _≤∑ _χ:Ja d,M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>hM)
   _=_:= by simp [hcard,mul_comm]
lemma JaS {x M:ℝ} (hM:0≤M) (R:ℕ)
   (h:∀ d:ℕ,0<d → d≤R → ∀ χ:Ja d,
     χ.IsPrimitive → ‖Jh x χ‖≤M) :
   (∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))≤(R:ℝ)*M:= by
 calc
   _≤∑ _d∈IccF 1 R,M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0,hdR⟩:= memIccF.mp hd
     exact Jab hM (by omega) (h d (by omega) hdR)
   _=_:= by simp
def J8 (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma VR:Monotone J8:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma Wn {x:ℝ} (hx:1≤x) :
   x<((2^(J8 x):ℕ):ℝ)∧((2^(J8 x):ℕ):ℝ)≤2*x:= by
 have hf:0<⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1<2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊≠0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold J8
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ)≤⌊x⌋₊).trans
       (floor_le (by linarith only [hx]))
   push_cast at hh
   linarith only [hh]
lemma Ya {X:ℕ} (hX:2≤X) :
   realLog (X+1:ℕ)≤2*realLog (X:ℝ):= by
 have hx:(2:ℝ)≤X:= by exact_mod_cast hX
 calc
   _≤realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith only [hx])
   _=_:= by rw [log_powR]; ring
lemma YA {X:ℕ} (hX:2≤X) (hL:1≤realLog (X:ℝ)) :
   X+1≤2^(J8 (X+1:ℕ)) ∧
     (J8 (X+1:ℕ):ℝ)≤6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (Wn (show (1:ℝ)≤(X+1:ℕ) by exact_mod_cast (by omega:1≤X+1))).1.le
 · rw [J8,floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2≤realLog 2:= by linarith only [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2≤4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= Ya hX
     nlinarith only [hL,hl2,h]
   norm_num only [Real.logb,Nat.cast_ofNat] at hn
   linarith only [hL,hd,hn]
lemma UE {Q X T:ℕ} (hX:2≤X)
   (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ)) :
   Jn Q X T≤32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0≤L:= by dsimp [L,x]; linarith only [hL]
 have htX:(T:ℝ)≤x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ)≤1))
 have htL:realLog (T:ℝ)≤L:= Jq (by change (T:ℝ)≤(X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ)≤L:= Jq hQX
 have hxxL:realLog (X+1:ℕ)≤2*L:= Ya hX
 have hqroot:sqrtR Q≤2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ)≤4),sqrt_eq_rpow,
     sqrt_eq_rpow,←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q)≤4*x^(1/4:ℝ)*L:= by
   calc
     _≤(2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith only [hL,hqL])
       (by have hh:=JP Q; linarith only [hh]) (by positivity)
     _=_:= by ring
 have ht2:((T*T:ℕ):ℝ)≤x^(1/8:ℝ):= by
   calc
     _=(T:ℝ)^2:= by push_cast; ring
     _≤(x^(1/16:ℝ))^2:= pow_le_pow_left₀ (cast_nonneg T) hT 2
     _=_:= by rw [←rpow_natCast,←rpow_mul hx.le]; norm_num
 have httL:realLog (T*T:ℕ)≤2*L:= by
   calc
     _=2*realLog (T:ℝ):= by rw [cast_mul,←pow_two,log_powR]; norm_num
     _≤_:= by linarith only [htL]
 have he1:x^(1/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have he2:x^(5/16:ℝ)≤x^(3/8:ℝ) :=
   rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have h1:(T:ℝ)*realLog T≤x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (JP _) (by positivity)
     _≤_:= mulLeft_le (by dsimp [L,x] at *; nlinarith only [hL]) (by positivity)
 have h2:(T:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR Q*(1+realLog Q))) ≤
     16*x^(3/8:ℝ)*L^2:= by
   calc
     _≤x^(1/16:ℝ)*(2*(2*L)*(4*x^(1/4:ℝ)*L)):= by gcongr
     _=16*x^(5/16:ℝ)*L^2:= by rw [show (5/16:ℝ)=1/16+1/4 by norm_num,rpow_add hx]; ring
     _≤_:= by gcongr
 have h3:(((T*T:ℕ):ℝ)*realLog (T*T:ℕ))*(sqrtR Q*(1+realLog Q)) ≤
     8*x^(3/8:ℝ)*L^2:= by
   calc
     _≤(x^(1/8:ℝ)*(2*L))*(4*x^(1/4:ℝ)*L):= by gcongr
     _=_:= by rw [show (3/8:ℝ)=1/8+1/4 by norm_num,rpow_add hx]; ring
 unfold Jn
 dsimp only
 change _≤32*x^(3/8:ℝ)*L^2
 linarith only [h1,h2,h3,mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma QM {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   JZ Q≤3*realLog (X:ℝ):= by
 unfold JZ
 rw [cast_pow,log_powR]
 have h:= Jq hQ
 norm_num only [Nat.cast_ofNat]
 linarith only [h,hL]
lemma XA {Q X:ℕ} (hQ:Q≤X)
   (hL:1≤realLog (X:ℝ)) :
   sqrtR (JZ Q)≤2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (QM hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith only [hL])).mpr
 nlinarith only [hL]
lemma JbK {x L a b c:ℝ} (hx:0<x) (hL:0<L)
   (h:L^a≤x^b):x^(1-b)*L^c≤x*L^(c-a):= by
 calc
   _=(x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _≤(x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _=_:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma ZX {x L a b a' b' c:ℝ}
   (hx:1≤x) (hL:1≤L) (h:L^a≤x^b) (ha:a'≤a) (hb:b≤b') :
   x^(1-b')*L^c≤x*L^(c-a') :=
 JbK (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma YO (a:ℝ) {s:ℝ} (hs:0<s) :
   ∀ᶠ x:ℝ in atTop,(realLog x)^a≤x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith only [hx]:0≤x) _),one_mul] using h
lemma Qh {Q X T R k:ℕ} {A:ℝ}
   (hA:0<A) (hX:2≤X) (hL:1≤realLog (X:ℝ)) (hQX:Q≤X)
   (hQ:(Q:ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10)≤(R:ℝ))
   (hk:(k:ℝ)≤6*realLog (X:ℝ))
   (hT:(T:ℝ)≤(X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   Jw Q X T R k ≤
     8000*(X:ℝ)*(realLog (X:ℝ))^(-A-3):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1≤x:= by dsimp [x]; exact_mod_cast (by omega:1≤X)
 have hx:0<x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1≤L:= hL
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL1
 have hneg:L^(-A-10)≤1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10≤0 by linarith only [hA])
 have hQweak:(Q:ℝ)≤4*x^(1/2:ℝ):= by
   apply hQ.trans
   exact (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
 have hsnonneg:= ZB Q X T
 have hHnonneg:= (WI Q).le
 have hshort:= UE hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2≤x*L^(-A-3):= by
   convert ZX (c:=2) hx1 hL1 hpower
     (show A+5≤A+10 by linarith only []) (show (1/32:ℝ)≤1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*Jn Q X T≤256*x*L^(-A-3):= by
   calc
     _≤2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _=256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num,rpow_add hx]; ring
     _≤_:= by linarith only [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ)≤84*L^3:= by
   calc
     _≤(6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith only [hL,hk]
       · exact Ya hX
     _=_:= by ring
 have hRpos:0<(R:ℝ):= (rpow_pos_of_pos hL0 _).trans_le hR
 have hb1:4*x/(R:ℝ)≤4*x*L^(-A-6):= by
   calc
     _≤4*x/L^(A+10):= divLeft_le (by positivity)
       (rpow_pos_of_pos hL0 _) hR
     _=4*x*L^(-A-10):= by rw [show -A-10=-(A+10) by ring,rpow_neg hL0.le,div_eq_mul_inv]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have habs2:x^(31/32:ℝ)*L≤x*L^(-A-6):= by
   convert ZX (c:=1) hx1 hL1 hpower
     (show A+7≤A+10 by linarith only []) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _≤16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact XA hQX hL
     _=32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _≤_:= by linarith only [habs2]
 have hb3:4*(Q:ℝ)*JZ Q*sqrtR X≤48*x*L^(-A-6):= by
   calc
     _≤4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact QM hQX hL
     _=48*x*L^(-A-9):= by
       rw [show -A-9=(-A-10)+1 by ring,rpow_add hL0,rpow_one]
       have hh:x^(1/2:ℝ)*x^(1/2:ℝ)=x:= by rw [←rpow_add hx]; norm_num
       calc
         _=48*(x^(1/2:ℝ)*x^(1/2:ℝ))*(L^(-A-10)*L):= by ring
         _=_:= by rw [hh]
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hbracket:= add_le_add (add_le_add hb1 hb2) hb3
 have hlarge:((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*x/(R:ℝ)+16*sqrtR (JZ Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*JZ Q*sqrtR X)≤7056*x*L^(-A-3):= by
   calc
     _≤(84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith only [hbracket]) (by positivity) (by positivity)
     _=_:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold Jw
 change _≤8000*x*L^(-A-3)
 linarith only [hshortTotal,hlarge,mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]
lemma VK {A:ℝ} (hA:0<A) {X:ℕ}
   (hX:16≤X) (hL:2≤realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10)≤(X:ℝ)^(1/32:ℝ)) :
   ∃ T k r n:ℕ,
     X+1≤2^k ∧
     2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10)≤((2^(r+n):ℕ):ℝ) ∧
     2^(r+n)≤X ∧
     ((2^(r+n):ℕ):ℝ)≤4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10) ∧
     (realLog (X:ℝ))^(A+10)≤((2^r:ℕ):ℝ) ∧
     ((2^r:ℕ):ℝ)≤2*(realLog (X:ℝ))^(A+10) ∧
     (n:ℝ)≤6*realLog (X:ℝ) ∧
     (k:ℝ)≤6*realLog (X:ℝ) ∧
     (T:ℝ)≤(X:ℝ)^(1/16:ℝ) ∧
     (X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ):= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 let B:ℝ:= A+10
 let y:ℝ:= 2*x^(1/2:ℝ)*L^(-B)
 let T:ℕ:= ⌊x^(1/16:ℝ)⌋₊
 let k:ℕ:= J8 (X+1:ℕ)
 let r:ℕ:= J8 (L^B)
 let m:ℕ:= J8 y
 have hx16:(16:ℝ)≤x:= by dsimp [x]; exact_mod_cast hX
 have hx1:1≤x:= by linarith only [hx16]
 have hx:0<x:= by linarith only [hx1]
 have hL1:1≤L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0<L:= by linarith only [hL1]
 have hB:0<B:= by dsimp [B]; linarith only [hA]
 have hLB:1≤L^B:= one_le_rpow hL1 hB.le
 have hneg:L^(-B)≤1:= by simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1 (neg_nonpos.mpr hB.le)
 have hLL:L^B*L^B≤x^(1/2:ℝ):= by
   calc
     _≤x^(1/32:ℝ)*x^(1/32:ℝ):= mul_le_mul hpower hpower (by positivity) (by positivity)
     _=x^(1/16:ℝ):= by rw [←rpow_add hx]; norm_num
     _≤_:= rpow_le_rpow_of_exponent_le hx1 (by norm_num)
 have heB:-B=-A-10:= by dsimp [B]; ring
 have hyeq:y=2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10):= by simp only [y,heB,L,x]
 have hLy:L^B≤y:= by
   have he:L^B*L^(-B)=1:= by rw [←rpow_add hL0]; simp
   calc
     _=(L^B*L^B)*L^(-B):= by rw [mul_assoc,he,mul_one]
     _≤x^(1/2:ℝ)*L^(-B):= mulRight_le hLL (by positivity)
     _≤y:= by dsimp [y]; linarith only [mul_nonneg (rpow_nonneg hx.le (1/2:ℝ)) (rpow_nonneg hL0.le (-B))]
 have hy1:1≤y:= hLB.trans hLy
 have hry:r ≤ m:= VR hLy
 have hrbounds:= Wn hLB
 have hmbounds:= Wn hy1
 have hsqrt:4*x^(1/2:ℝ)≤x:= by
   rw [←sqrt_eq_rpow]
   have hs:sqrtR x≤x/4:= by
     apply (Real.sqrt_le_left (by positivity)).mpr
     nlinarith only [hx16]
   linarith only [hs]
 have hymX:2*y≤x:= by
   calc
     _=4*x^(1/2:ℝ)*L^(-B):= by dsimp [y]; ring
     _≤4*x^(1/2:ℝ):= (mulLeft_le hneg (by positivity)).trans_eq (mul_one _)
     _≤_:= hsqrt
 have hmX:2^m≤X:= by
   have hh:((2^m:ℕ):ℝ)≤(X:ℝ):= hmbounds.2.trans hymX
   exact_mod_cast hh
 have hymk:y≤(X+1:ℕ):= by
   have hy0:0≤y:= by positivity
   have hyx:y≤x:= by linarith only [hymX,hy0]
   push_cast
   change y≤x+1
   linarith only [hyx]
 have hmk:m≤k:= VR hymk
 have hkbounds:= YA (show 2≤X by omega) (show 1≤realLog (X:ℝ) by linarith only [hL1])
 have hrnm:r+(m-r)=m:= Nat.add_sub_of_le hry
 refine ⟨T,k,r,m-r,hkbounds.1,?_,?_,?_,?_,?_,?_,hkbounds.2,?_,?_⟩
 · rw [hrnm,←hyeq]
   exact hmbounds.1.le
 · simpa only [hrnm] using hmX
 · rw [hrnm]
   calc
     _≤2*y:= hmbounds.2
     _=_:= by rw [hyeq]; ring
 · exact hrbounds.1.le
 · exact hrbounds.2
 · exact (by exact_mod_cast (sub_leN m r).trans hmk:((m-r:ℕ):ℝ)≤k).trans hkbounds.2
 · exact floor_le (rpow_nonneg hx.le _)
 · have ht:= (lt_floor_add_one (x^(1/16:ℝ))).le
   have hh:= sqrt_le_sqrt ht
   change sqrtR (x^(1/16:ℝ)) ≤ sqrtR ((T:ℝ)+1) at hh
   rw [sqrt_eq_rpow,←rpow_mul hx.le] at hh
   norm_num at hh
   simpa only [Nat.cast_add,cast_one] using hh
lemma UR {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(Jr (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   VK hA hX hL hpower
 let P:ℕ:= 2^(r+n)
 let R:ℕ:= 2^r
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL1:1 ≤ L:= by dsimp [L,x]; linarith only [hL]
 have hL0:0 < L:= lt_of_lt_of_le zero_lt_one hL1
 have hQP:Q ≤ P:= by
   change Q ≤ 2^(r+n)
   exact_mod_cast hQ.trans hcover
 have hH:(harmonic P:ℝ) ≤ 2*L:= U1 hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf P]
 have hsmallR:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply JaS (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ)) *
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
       (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity)
 have hhi:= Qh hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (Qg _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ J8 (X+1:ℕ):= by
     unfold J8
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (J8 (X+1:ℕ):ℝ)).trans
     (YA (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= Jq hPX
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
         (rpow_le_rpow_of_exponent_le hL1 (by linarith only [])) (by positivity) (by positivity)
 have hfinite:= Yy X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,Jx x d/(d.totient:ℝ))+
   (n:ℝ)*Jw P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 linarith only [hsmallTotal,hhighTotal,hcost]
lemma Uv {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:Ja d, χ.IsPrimitive →
       ‖Jh (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
     ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
 let X:ℕ:= ⌊x⌋₊
 let Q:ℕ:= ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊
 let L:ℝ:= realLog (X:ℝ)
 have hX16:(16:ℝ) ≤ X:= by
   change (16:ℝ) ≤ (⌊x⌋₊:ℝ)
   exact_mod_cast hX
 have hX1:(1:ℝ) ≤ X:= by linarith only [hX16]
 have hX0:(0:ℝ) < X:= by linarith only [hX1]
 have hfloor:(X:ℝ) ≤ x:= floor_le hx
 have hceil:x < (X:ℝ)+1:= lt_floor_add_one x
 have hL1:1 ≤ L:= by dsimp [L,X]; linarith only [hL]
 have hL0:0 < L:= by linarith only [hL1]
 have hloglo:L ≤ realLog x:= log_le_log hX0 hfloor
 have hlogx0:0 < realLog x:= hL0.trans_le hloglo
 have hloghi:realLog x ≤ 2*L :=
   calc
     _ ≤ realLog (X+1:ℕ):= log_le_log (hX0.trans_le hfloor) (by push_cast; linarith only [hceil])
     _ ≤ _:= Ya (by omega)
 have hroot:x^(1/2:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
   rw [←sqrt_eq_rpow,←sqrt_eq_rpow]
   calc
     _ ≤ sqrtR (4*(X:ℝ)):= sqrt_le_sqrt (by linarith only [hX1,hceil])
     _ = _:= by rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4)]; norm_num
 have hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*L^(-A-10):= by
   calc
     _ ≤ x^(1/2:ℝ)*(realLog x)^(-(A+10)):= floor_le (by positivity)
     _ ≤ (2*(X:ℝ)^(1/2:ℝ))*L^(-(A+10)):= mul_le_mul hroot
       (rpow_le_rpow_of_nonpos hL0 hloglo (by linarith only [hA])) (by positivity) (by positivity)
     _ = _:= by congr 1; congr 1; ring
 have hneg:L^(-A-10) ≤ 1:= by
   simpa only [rpow_zero] using rpow_le_rpow_of_exponent_le hL1
     (show -A-10 ≤ 0 by linarith only [hA])
 have hQX:Q ≤ X:= by
   have hrootsmall:2*(X:ℝ)^(1/2:ℝ) ≤ X:= by
     rw [←sqrt_eq_rpow]
     have hs:sqrtR (X:ℝ) ≤ (X:ℝ)/2:= by
       apply (Real.sqrt_le_left (by positivity)).mpr
       nlinarith only [hX16]
     linarith only [hs]
   have hh₁:2*(X:ℝ)^(1/2:ℝ)*L^(-A-10) ≤ 2*(X:ℝ)^(1/2:ℝ):= by
     simpa only [mul_one] using mulLeft_le hneg
       (by positivity:0 ≤ 2*(X:ℝ)^(1/2:ℝ))
   have hh:(Q:ℝ) ≤ X:= hQ.trans (hh₁.trans hrootsmall)
   exact_mod_cast hh
 have hnat:= UR hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= U1 hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert ZX (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith only []) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(Jr x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= WS hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith only [hH,Yf Q]
   linarith only [hnat,hh,habs,hH2]
 have hlogscale:L^(-A) ≤ (2:ℝ)^A*(realLog x)^(-A):= by
   calc
     _ ≤ (realLog x/2)^(-A):= rpow_le_rpow_of_nonpos (by linarith only [hlogx0])
       (by linarith only [hloghi]) (by linarith only [hA])
     _ = _:= by
       rw [Real.div_rpow (by linarith only [hlogx0]:0 ≤ realLog x) (by norm_num:(0:ℝ) ≤ 2),
         rpow_neg (by norm_num:(0:ℝ) ≤ 2),div_inv_eq_mul]
       ring
 apply htotal.trans
 calc
   _ ≤ (8*M+192028)*x*((2:ℝ)^A*(realLog x)^(-A)):= by gcongr
   _ = _:= by ring
lemma Wy (hs:Jaq):Wr:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith only [hA]) (by linarith only [hA])
 refine ⟨A+10,by linarith only [hA],(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ=>(⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(Jr x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (YO (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply Uv hA hM.le hx hX hL hp
   intro d hd hdL χ hχ
   convert hSW (⌊x⌋₊:ℝ) hxsw d hd hdL χ hχ using 1
   congr 1
   congr 1
   ring
 obtain ⟨z,hz⟩:= eventually_atTop.mp he
 refine ⟨max z 2,by linarith only [le_max_right z (2:ℝ)],?_⟩
 intro x hx
 exact hz x ((le_max_left z (2:ℝ)).trans hx)
open Complex
def Jd {q:ℕ} [NeZero q] (χ:Ja q):ℂ → ℂ :=
 if χ=1 then LFunctionTrivChar₁ q else χ.LFunction
def Zm {q:ℕ} [NeZero q]
   (χ:Ja q) (s:ℂ):ℂ :=
 -deriv (Jd χ) s/Jd χ s
lemma WG {q:ℕ} [NeZero q]
   (χ:Ja q):Differentiable ℂ (Jd χ):= by
 unfold Jd
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma YV {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1 ≤ s.re) :
   Jd χ s≠0:= by
 unfold Jd
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁,update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma WF {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:Jd χ s≠0) :
   AnalyticAt ℂ (Zm χ) s:= by
 have h:= (WG χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma V5 {q:ℕ} [NeZero q]
   (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   Zm χ s =
     LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s -
       (if χ=1 then 1/(s-1) else 0):= by
 have hs1:s≠1:= by intro h; simp [h] at hs
 have hL:= DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs
 change LSeries (fun n:ℕ=>χ (n:ZMod q)*(mangoldt n:ℂ)) s =
   -deriv (LSeries (fun n:ℕ=>χ (n:ZMod q))) s /
     LSeries (fun n:ℕ=>χ (n:ZMod q)) s at hL
 rw [hL,← DirichletCharacter.LFunction_eq_LSeries χ hs,
   ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs]
 by_cases hχ:χ=1
 · subst χ
   have hn:= DirichletCharacter.LFunction_ne_zero_of_one_le_re
     (1:Ja q) (.inr hs1) hs.le
   simp only [Zm,Jd,↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁,update_of_ne hs1]
   change -((s-1)*deriv (charL (1:Ja q)) s +
     charL (1:Ja q) s) /
     ((s-1)*charL (1:Ja q) s)=_
   field_simp
   ring
 · simp [Zm,Jd,hχ]
def Zw (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u,A t*(t:ℂ)^(-(s+1))
lemma YW {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   IntegrableOn (fun t=>A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith only [hs]
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul,norm_eq_absR,abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma U2 {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (_hD:0≤D)
   (_hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖Zw A u s‖≤D*u^(-s.re)/s.re:= by
 have hi:= (integrableOn_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu).const_mul D
 calc
   _≤∫ t in Ioi u,D*t^(-s.re-1):= by
     apply norm_integral_le_of_norm_le hi
     filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
     rw [norm_mul,norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
     simp only [neg_re,add_re,one_re,neg_add_rev]
     have he:-1+-s.re=-s.re-1:= by ring
     rw [he]
     exact mulRight_le (hbound t ht) (rpow_nonneg (hu.trans ht).le _)
   _=_:= by
     rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith only [hs]:-s.re-1 < -1) hu]
     ring_nf
lemma JaI {A:ℝ → ℂ} {u:ℝ} (hu:0≤u) (s:ℂ) :
   Zw A u s=mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u∩Ioi 0=Ioi u:= Set.inter_eq_left.mpr (fun t ht=>hu.trans_lt ht)
 rw [he]
 unfold Zw
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma JbB {A:ℝ → ℂ} {u D:ℝ} (hu:0<u) (hD:0≤D)
   (hA:Measurable A) (hbound:∀ t,u<t → ‖A t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (Zw A u) s:= by
 let B:= (Ioi u).indicator A
 have hm:Measurable B:= hA.indicator measurableSet_Ioi
 have hb:∀ t,‖B t‖≤D:= by
   intro t
   by_cases ht:u<t
   · simpa [B,ht] using hbound t ht
   · simpa [B,ht] using hD
 have hloc:LocallyIntegrableOn B (Ioi 0) :=
   ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
     (.of_forall (fun t=>(hb t).trans (le_abs_self D)))).locallyIntegrableOn _
 have htop:B =O[atTop] (fun t:ℝ=>t^(-(0:ℝ))):= by
   refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
   intro t
   simpa using hb t
 have hbot:B =O[𝓝[>] 0] (fun t:ℝ=>t^(-(-s.re-1))):= by
   refine isBigO_iff.mpr ⟨0,?_⟩
   filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
   simp [B,not_lt.mpr ht.le]
 have hd:= mellin_differentiableAt_of_isBigO_rpow hloc htop
   (by simpa using hs:(-s).re<0) hbot (by simp:-s.re-1<(-s).re)
 have he:Zw A u=fun z=>mellin B (-z):= funext (JaI hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma Jac {f:ℕ → ℂ} {q:ℕ} (hq:0<q)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤1) (N:ℕ):‖∑ n∈range N,f n‖≤q:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,(1:ℝ):= sum_le_sum (fun n _=>hb n)
       _=N:= by simp
       _≤q:= by exact_mod_cast hN.le
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
lemma VS {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1):∑ n∈range q,χ (n:ZMod q)=0:= by
 rw [←Fin.sum_univ_eq_sum_range]
 have he:= (ZMod.finEquiv q).toEquiv.sum_comp χ
 cases q with
 | zero=>exact (NeZero.ne 0 rfl).elim
 | succ q =>
   have hz:= he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
   change (∑ i:Fin (q+1),χ i)=0 at hz
   calc
     _=∑ i:Fin (q+1),χ (i:Fin (q+1)):= by
       apply sum_congr rfl
       intro i hi
       congr 1
       exact Fin.cast_val_eq_self i
     _=0:= hz
lemma Jah {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (N:ℕ):‖∑ n∈Icc 1 N,χ (n:ZMod q)‖≤q+1:= by
 have hr:= Jac (NeZero.pos q)
   (f:= fun n=>χ (n:ZMod q)) (by intro n; simp)
   (VS hχ) (fun n=>χ.norm_le_one _) (N+1)
 have he:∑ n∈range (N+1),χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp only [zero_add,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero]
 rw [he] at hr
 calc
   _=‖(χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _≤‖χ (0:ZMod q)+∑ n∈Icc 1 N,χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _≤q+1:= add_le_add hr (χ.norm_le_one _)
def Je (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n∈Icc 1 ⌊t⌋₊,f n)-c*t
lemma Zv (f:ℕ → ℂ) (c:ℂ) :
   Measurable (Je f c):= by
 exact ((measurable_of_countable (fun N:ℕ=>∑ n∈Icc 1 N,f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def JC (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*Zw (Je f c) 1 s
lemma YS {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ (JC f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (JbB zero_lt_one hD (Zv f c) hb hs))
lemma ZY {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,‖f n‖≤1) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:1<s.re) :
   JC f c s=LSeries f s-c/(s-1):= by
 have hO:(fun n=>∑ k∈Icc 1 n,‖f k‖) =O[atTop] (fun n=>(n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1,.of_forall (fun n=>?_)⟩
   simp only [rpow_one,one_mul,norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _=>norm_nonneg _))]
   calc
     _≤∑ _k∈Icc 1 n,(1:ℝ):= sum_le_sum (fun n _=>hf n)
     _≤|(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= YW zero_lt_one hD (Zv f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1<t) :
     (∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)) =
     Je f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [Je]
   rw [sub_mul,mul_assoc c,ht1]
   ring
 have hs0:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hv:∫ t in Ioi (1:ℝ),(t:ℂ)^(-s)=1/(s-1):= by
   rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=-(s-1):= by ring
   rw [he,neg_div_neg_eq]
 rw [setIntegral_congr_fun measurableSet_Ioi he,
   integral_add hiA (hi.const_mul c),integral_const_mul,hv]
 dsimp [JC,Zw]
 field_simp [hs0]
 ring
lemma Q6 {f:ℕ → ℂ} (hf:f 0=0) (N:ℕ) :
   ∑ k∈Icc 0 N,f k=∑ k∈Icc 1 N,f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma JbZ {f:ℕ → ℂ} (hf:f 0=0) {N:ℕ} (hN:1≤N)
   {s:ℂ} (hs:0<s.re) :
   ∑ n∈Icc 1 N,f n*(n:ℂ)^(-s) =
     (∑ n∈Icc 1 N,f n)*(N:ℂ)^(-s) +
       s*∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1)):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hs0:s≠0:= Complex.ne_zero_of_re_pos hs
 have hd (t:ℝ) (ht:t∈Set.Icc 1 (N:ℝ)) :
     HasDerivAt (fun t:ℝ=>(t:ℂ)^(-s)) ((-s)*(t:ℂ)^(-(s+1))) t:= by
   rw [show -(s+1)=-s-1 by ring]
   exact hasDerivAt_ofReal_cpow_const ((zero_lt_one.trans_le ht.1).ne') (neg_ne_zero.mpr hs0)
 have hcont:ContinuousOn (fun t:ℝ=>(-s)*(t:ℂ)^(-(s+1))) (Set.Icc 1 (N:ℝ)):= by
   intro t ht
   exact (continuousAt_const.mul (Complex.continuousAt_ofReal_cpow_const _ _
     (.inr (zero_lt_one.trans_le ht.1).ne'))).continuousWithinAt
 have hi:IntegrableOn (deriv (fun t:ℝ=>(t:ℂ)^(-s))) (Set.Icc 1 (N:ℝ)) :=
   hcont.integrableOn_Icc.congr_fun (fun t ht=>(hd t ht).deriv.symm) measurableSet_Icc
 have ha:= sum_mul_eq_sub_sub_integral_mul' f hN (fun t ht=>(hd t (by simpa only [Set.mem_Icc,cast_one] using ht)).differentiableAt) (by simpa using hi)
 have he:(insert 1 (IocF 1 N):Finset ℕ)=IccF 1 N:= by
   ext k
   simp only [mem_insertF,memIocF,memIccF]
   omega
 have hint:(∫ t in Set.Ioc (1:ℝ) (N:ℝ),
     deriv (fun t:ℝ=>(t:ℂ)^(-s)) t*∑ k∈Icc 0 ⌊t⌋₊,f k) =
     (-s)*∫ t in (1:ℝ)..N,(∑ k∈Icc 1 ⌊t⌋₊,f k)*(t:ℂ)^(-(s+1)):= by
   rw [intervalIntegral.integral_of_le hNR,←integral_const_mul]
   apply setIntegral_congr_fun measurableSet_Ioc
   intro t ht
   dsimp only
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,Q6 hf]
   ring
 simp only [cast_one,ofReal_natCast,ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,Q6 hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs=>rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma Uy {N:ℝ} (hN:1≤N) (s:ℂ) :
   (N:ℂ)^(1-s)-1=(1-s)*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 by_cases hs:s=1
 · subst s
   simp
 · have hn:(0:ℝ)∉Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
   rw [integral_cpow (.inr ⟨by simpa using hs,hn⟩)]
   simp only [ofReal_one,one_cpow]
   have he:-s+1=1-s:= by ring
   rw [he]
   field_simp
lemma X4 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0=0)
   (hD:0≤D) (hb:∀ t,1<t → ‖Je f c t‖≤D)
   {N:ℕ} (hN:1≤N) {s:ℂ} (hs:0<s.re) :
   JC f c s=(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) -
     Je f c N*(N:ℂ)^(-s) +
     s*Zw (Je f c) N s -
     c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hn0:(N:ℂ)≠0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= YW zero_lt_one hD (Zv f c) hb hs
 have htail:= intervalIntegral.integral_Ioi_sub_Ioi hi hNR
 have hp:∀ t∈Set.Icc (1:ℝ) (N:ℝ),
     (t:ℂ)*(t:ℂ)^(-(s+1))=(t:ℂ)^(-s):= by
   intro t ht
   have ht0:(t:ℂ)≠0:= by exact_mod_cast (zero_lt_one.trans_le ht.1).ne'
   nth_rw 1 [←Complex.cpow_one (t:ℂ)]
   rw [←Complex.cpow_add _ _ ht0]
   congr 1
   ring
 have hip:IntervalIntegrable (fun t:ℝ=>(t:ℂ)^(-s)) volume 1 N :=
   intervalIntegral.intervalIntegrable_cpow (.inr (by rw [Set.uIcc_of_le hNR]; simp only [Set.mem_Icc,cast_nonneg,and_true,not_le,zero_lt_one]))
 have hiA:IntervalIntegrable (fun t:ℝ=>Je f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N,(∑ n∈Icc 1 ⌊t⌋₊,f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N,Je f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [Je]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= JbZ hf hN hs
 rw [hint,←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s)=(N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= Uy hNR s
 simp only [ofReal_natCast] at hc
 dsimp [JC,Zw]
 rw [hab]
 simp only [Je,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma Jbt {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) {ε:ℝ} (hε:0<ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} (_hN:1 ≤ N) :
   ‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ ≤
     (∑' n:ℕ,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by
 have hsumm:Summable (fun n:ℕ=>(n:ℝ)^(-1-ε)) :=
   Real.summable_nat_rpow.mpr (by linarith only [hε])
 calc
   _≤∑ n∈Icc 1 N,‖f n*(n:ℂ)^(-s)‖:= norm_sum_le _ _
   _≤∑ n∈Icc 1 N,(n:ℝ)^(-1-ε)*(N:ℝ)^(2*ε):= by
     apply sum_le_sum
     intro n hn
     have hn1:(1:ℝ)≤n:= by exact_mod_cast (mem_Icc.mp hn).1
     have hnN:(n:ℝ)≤N:= by exact_mod_cast (mem_Icc.mp hn).2
     have hn0:= zero_lt_one.trans_le hn1
     rw [norm_mul]
     have hn0C:(n:ℂ)=((n:ℝ):ℂ):= by simp
     rw [hn0C,norm_cpow_eq_rpow_re_of_pos hn0,neg_re]
     calc
       _≤(n:ℝ)^(-s.re):= by simpa only [one_mul] using mulRight_le (hf n) (rpow_nonneg hn0.le (-s.re))
       _ ≤ (n:ℝ)^(-1+ε):= rpow_le_rpow_of_exponent_le hn1 (by linarith only [hs])
       _=(n:ℝ)^(-1-ε)*(n:ℝ)^(2*ε):= by rw [←rpow_add hn0]; congr 1; ring
       _≤_:= mulLeft_le (rpow_le_rpow hn0.le hnN (by positivity))
         (rpow_nonneg hn0.le _)
   _=(∑ n∈Icc 1 N,(n:ℝ)^(-1-ε))*(N:ℝ)^(2*ε):= by rw [sum_mul]
   _≤_:= mulRight_le (hsumm.sum_le_tsum _ (fun n _=>rpow_nonneg n.cast_nonneg _))
     (rpow_nonneg N.cast_nonneg _)
lemma QD {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
   {s:ℂ} (hs:1-ε ≤ s.re) :
   ‖∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖ ≤ N^ε/ε:= by
 have hn:(0:ℝ) ∉ Set.uIcc 1 N:= by rw [Set.uIcc_of_le hN]; simp only [Set.mem_Icc,not_and,not_le,isEmpty_Prop,zero_lt_one,IsEmpty.forall_iff]
 calc
   _ ≤ ∫ t in (1:ℝ)..N, t^(-1+ε):= by
     apply intervalIntegral.norm_integral_le_of_norm_le hN
       (.of_forall (fun t ht => ?_)) (intervalIntegral.intervalIntegrable_rpow (.inr hn))
     rw [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht.1),neg_re]
     exact rpow_le_rpow_of_exponent_le ht.1.le (by linarith only [hs])
   _ = (N^ε-1)/ε:= by
     rw [integral_rpow (.inl (by linarith only [hε]:-1 < -1+ε))]
     have he:-1+ε+1 = ε:= by ring
     simp [he]
   _ ≤ _:= divRight_le (by linarith only []) hε.le
lemma Qc {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0=0) (hf:∀ n,‖f n‖≤1) (hc:‖c‖≤1) (hD:0≤D)
   (hb:∀ t,1≤t → ‖Je f c t‖≤D)
   (hε:0<ε) (hε1:ε≤1/2) {N:ℕ} (hN:1≤N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖JC f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ)≤N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith only [hε1,hs]
 have hhalf:1/2 ≤ s.re:= by linarith only [hε1,hs]
 have htail:= U2 hNP hD (Zv f c)
   (fun t ht=>hb t (hNR.trans ht.le)) hs0
 have hboundary:‖Je f c N*(N:ℂ)^(-s)‖≤D*(N:ℝ)^(-s.re):= by
   rw [norm_mul,←ofReal_natCast N,norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖Je f c N*(N:ℂ)^(-s)‖ +
     ‖s*Zw (Je f c) N s‖≤2*(N:ℝ)^ε:= by
   have ht:D*(N:ℝ)^(-s.re)/s.re≤2*D*(N:ℝ)^(-s.re):= by
     apply (div_le_iff₀ hs0).mpr
     have hn:= rpow_nonneg hNP.le (-s.re)
     linarith only [mul_nonneg hD hn,mul_nonneg (mul_nonneg hD hn) (sub_nonneg.mpr hhalf)]
   have he:(N:ℝ)*(N:ℝ)^(-s.re)≤(N:ℝ)^ε:= by
     nth_rw 1 [←rpow_one (N:ℝ)]
     rw [←rpow_add hNP]
     apply rpow_le_rpow_of_exponent_le hNR
     linarith only [hs]
   calc
     _≤D*(N:ℝ)^(-s.re)+‖s‖*(2*D*(N:ℝ)^(-s.re)):= by
       nth_rw 2 [norm_mul]
       exact add_le_add hboundary (mulLeft_le (htail.trans ht) (norm_nonneg s))
     _≤2*(N:ℝ)*(N:ℝ)^(-s.re):= by
       have hcoeff:D+2*‖s‖*D≤2*(N:ℝ):= by linarith only [hD,hNs]
       linarith only [mul_nonneg (sub_nonneg.mpr hcoeff) (rpow_nonneg hNP.le (-s.re))]
     _≤_:= by linarith only [he]
 have hi:‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖≤(N:ℝ)^ε/ε:= by
   rw [norm_mul]
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa only [one_mul] using QD hε hNR hs)
 have hp:(N:ℝ)^ε≤(N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith only [hε])
 rw [X4 hf0 hD (fun t ht=>hb t ht.le) hN hs0]
 calc
   _≤‖∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)‖ +
       (‖Je f c N*(N:ℂ)^(-s)‖ +
       ‖s*Zw (Je f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= by
     calc
       _≤‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s) +
            s*Zw (Je f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= norm_sub_le _ _
       _≤(‖(∑ n∈Icc 1 N,f n*(n:ℂ)^(-s))-Je f c N*(N:ℂ)^(-s)‖ +
            ‖s*Zw (Je f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N,(t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _≤_:= by
         have htri:= norm_sub_le (∑ n∈Icc 1 N,f n*(n:ℂ)^(-s)) (Je f c N*(N:ℂ)^(-s))
         linarith only [htri]
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (Jbt hf hε hs hN) hsmall) hi
   _≤((∑' n:ℕ,(n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith only [hp,divRight_le hp hε.le]
   _=_:= by ring
lemma Zx {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖JC f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 let K₀:= (∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε
 have hK₀:0 < K₀:= by
   have ht:0 ≤ ∑' n:ℕ, (n:ℝ)^(-1-ε):= tsum_nonneg (fun n => rpow_nonneg n.cast_nonneg _)
   dsimp [K₀]
   positivity
 refine ⟨K₀*2^(2*ε), by positivity, ?_⟩
 intro f c D hf0 hf hc hD hb s hs
 let B:= (D+1)*(‖s‖+2)
 have hB:1 ≤ B:= by dsimp [B]; nlinarith only [hD,norm_nonneg s]
 let N:= ⌈B⌉₊
 have hBN:B ≤ (N:ℝ):= le_ceil B
 have hN:1 ≤ N:= by exact_mod_cast (hB.trans hBN)
 have hN2:(N:ℝ) ≤ 2*B:= by
   have:= Nat.ceil_lt_add_one (zero_lt_one.trans_le hB).le
   change (N:ℝ) < B+1 at this
   linarith only [hB,this]
 have hcut:= Qc hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; linarith only [hD,hBN,norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith only [hN2]:0 ≤ B)]; ring
def JA (f:ℕ → ℂ) (n:ℕ):ℂ:= if n=0 then 0 else f n
lemma ZW (f:ℕ → ℂ):JA f 0=0:= by simp [JA]
lemma J5 {f:ℕ → ℂ} (hf:∀ n,‖f n‖≤1) (n:ℕ) :
   ‖JA f n‖≤1:= by
 by_cases hn:n=0 <;> simp [JA,hn,hf]
lemma Wj (f:ℕ → ℂ) (N:ℕ) :
   ∑ n∈Icc 1 N,JA f n=∑ n∈Icc 1 N,f n:= by
 apply sum_congr rfl
 intro n hn
 simp [JA,show n≠0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma Yv (f:ℕ → ℂ) (s:ℂ) :
   LSeries (JA f) s=LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [JA,hn]
lemma ZZ {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (t:ℝ) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) 0 t‖≤q+1:= by
 simpa [Je,Wj] using Jah hχ ⌊t⌋₊
lemma Z8 {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun _=>1)) 1 t‖≤1:= by
 simp only [Je,Wj,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ)≤t by linarith only [ht])
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith only [this]
lemma ZO {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re) :
   JC (JA (fun n=>χ (n:ZMod q))) 0 s=χ.LFunction s:= by
 let f:= JA (fun n=>χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (JC f 0) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (YS (by positivity:(0:ℝ)≤q+1)
     (fun t _=>ZZ hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0<s.re} :=
   fun s _=>(differentiable_LFunction hχ).analyticAt s
 have he:JC f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   rw [ZY (J5 (fun n=>χ.norm_le_one _))
     (by positivity:(0:ℝ)≤q+1) (fun t _=>ZZ hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [Yv,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma UW {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 rw [ZO hχ (by linarith only [hε1,hs])] at he
 convert he using 1
 congr 3
 ring
lemma Z3 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖Je f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (JC f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Zx hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith only [hs,hz,hd]
 have hd:DiffContOnCl ℂ (JC f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (YS hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith only [hε1,this])).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖JC f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
   have hdist:= Metric.mem_sphere.mp hz
   have hzR:= hre z hdist.le
   have hnorm:‖z‖+2 ≤ 2*(‖s‖+2):= by
     have:‖z‖ ≤ dist z s+‖s‖:= by simpa [dist_eq_norm] using norm_add_le (z-s) s
     rw [hdist] at this
     linarith only [hε1,this,norm_nonneg s]
   calc
     _ ≤ K*((D+1)*(‖z‖+2))^(2*ε):= h f c D hf0 hf hc hD hb z hzR
     _ ≤ K*(2*((D+1)*(‖s‖+2)))^(2*ε):= mulLeft_le
       (rpow_le_rpow (by positivity) (by nlinarith only [hD,hnorm]) (by positivity)) hK.le
     _ = _:= by rw [mul_rpow (by positivity) (by positivity)]; ring
 have hder:= Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hε2 hd hbnd
 convert hder using 1
 ring
lemma QZ {a:ℕ → ℝ} {M r z:ℝ} (_hM:0≤M)
   (hr:0<r) (hz:0≤z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (N:ℕ) :
   |∑' n:ℕ,a (n+N)*z^(n+N)|≤M*(z/r)^N/(1-z/r):= by
 have hρ:0≤z/r:= div_nonneg hz hr.le
 have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
 have hg:= (summable_geometric_of_lt_one hρ hρ1).mul_left (M*(z/r)^N)
 have hbound (n:ℕ):‖a (n+N)*z^(n+N)‖≤(M*(z/r)^N)*(z/r)^n:= by
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg hz _)]
   calc
     _≤(M/r^(n+N))*z^(n+N):= mulRight_le (hb _) (pow_nonneg hz _)
     _=M*(z/r)^(n+N):= by rw [div_pow]; ring
     _=_:= by rw [pow_add]; ring
 have hn:= hg.of_nonneg_of_le (fun n=>norm_nonneg _) hbound
 calc
   _=‖∑' n:ℕ,a (n+N)*z^(n+N)‖:= (norm_eq_absR _).symm
   _≤∑' n:ℕ,‖a (n+N)*z^(n+N)‖:= norm_tsum_le_tsum_norm hn
   _≤∑' n:ℕ,(M*(z/r)^N)*(z/r)^n:= hn.tsum_le_tsum hbound hg
   _=_:= by rw [tsum_mul_left,tsum_geometric_of_lt_one hρ hρ1]; rfl
lemma VE {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hM:0≤M) (hr:0<r) (hz:1<z) (hzr:z<r)
   (hb:∀ n,|a n|≤M/r^n) (ha0:1-R≤a 0)
   (ha:∀ n,-R≤a n) (hN:1≤N)
   (hvalue:(∑' n:ℕ,a n*z^n)≤R/(z-1))
   (htail:M*(z/r)^N/(1-z/r)≤1/2) :
   (z-1)/2≤R*z^N:= by
 have heach:∀ n,(if n=0 then 1 else (0:ℝ))-R*z^n≤a n*z^n:= by
   intro n
   by_cases hn:n=0
   · simpa [hn] using ha0
   · simp only [hn,↓reduceIte,zero_sub]
     linarith only [mulRight_le (ha n) (pow_nonneg (zero_lt_one.trans hz).le n)]
 have hsum:= sum_le_sum (s:= range N) (fun n _=>heach n)
 have hzero:(∑ n∈range N,if n=0 then 1 else (0:ℝ))=1:= by simp [show 0<N by omega]
 rw [sum_sub_distrib,hzero,←mul_sum] at hsum
 have htail':= QZ hM hr (zero_lt_one.trans hz).le hzr hb N
 have ht:-(1/2:ℝ)≤∑' n:ℕ,a (n+N)*z^(n+N):= by
   have:= (abs_le.mp (htail'.trans htail)).1
   linarith only [this]
 have hs:Summable (fun n:ℕ=>a n*z^n):= by
   have hρ:0≤z/r:= by positivity
   have hρ1:z/r<1:= (div_lt_one hr).mpr hzr
   apply ((summable_geometric_of_lt_one hρ hρ1).mul_left M).of_norm_bounded
   intro n
   rw [norm_eq_absR,abs_mul,abs_of_nonneg (pow_nonneg (zero_lt_one.trans hz).le _)]
   calc
     _≤(M/r^n)*z^n:= mulRight_le (hb _) (pow_nonneg (zero_lt_one.trans hz).le _)
     _=M*(z/r)^n:= by rw [div_mul_eq_mul_div,div_pow]; ring
 have hdecomp:= hs.sum_add_tsum_nat_add N
 have hm:1/2≤R/(z-1)+R*(∑ n∈range N,z^n):= by linarith only [hvalue,hsum,ht,hdecomp]
 have hgeom:= geom_sum_mul z N
 have hv:= (le_div_iff₀ (sub_pos.mpr hz)).mp
   (show (1/2:ℝ)≤(R+R*(∑ n∈range N,z^n)*(z-1))/(z-1) from by
     rw [add_div,mul_div_cancel_right₀ _ (sub_pos.mpr hz).ne']
     exact hm)
 have hid:R+R*(∑ n∈range N,z^n)*(z-1)=R*z^N:= by
   rw [mul_assoc R,hgeom]
   ring
 rw [hid] at hv
 linarith only [hv]
def Jp (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma Qt {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z|<r) :
   HasSum (fun n=>Jp H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ)∈ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n=>((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [Jp]
 have he:((2-z:ℝ):ℂ)-(2:ℂ)=-(z:ℂ):= by push_cast; ring
 rw [he,show (-(z:ℂ))^n=(-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma VY {H:ℂ → ℂ} {r M:ℝ} (hr:0<r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s∈Metric.sphere 2 r,‖H s‖≤M) (n:ℕ) :
   |Jp H n|≤M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ)≠0:= by positivity
 calc
   _≤‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _=(n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp only [Complex.norm_mul,norm_pow,norm_neg,norm_one,one_pow,norm_inv,RCLike.norm_natCast,one_mul]
   _≤(n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _=_:= by field_simp
lemma Xc (R:ℝ) (n:ℕ) :
   Jp (fun s:ℂ=>(R:ℂ)/(s-1)) n=R:= by
 unfold Jp
 simp only [div_eq_mul_inv,iteratedDeriv_const_mul_field]
 have hi:iteratedDeriv n (fun s:ℂ=>(s-1)⁻¹) 2=(-1:ℂ)^n*n.factorial:= by
   rw [iteratedDeriv_eq_iterate]
   simpa only [one_mul,one_pow,show (2:ℂ)-1=1 by norm_num,one_zpow,mul_one] using
     congrFun (iter_deriv_inv_linear_sub n (1:ℂ) 1) 2
 rw [hi]
 have hf:(n.factorial:ℂ)≠0:= by exact_mod_cast Nat.factorial_ne_zero n
 have hp:(-1:ℂ)^n*(-1:ℂ)^n=1:= by rw [←mul_pow]; simp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*((R:ℂ)*((-1:ℂ)^n*n.factorial))=R:= by
   calc
     _=((-1:ℂ)^n*(-1:ℂ)^n)*(R:ℂ)*((n.factorial:ℂ)⁻¹*n.factorial):= by ring
     _=_:= by rw [hp,inv_mul_cancel₀ hf]; ring
 rw [he,ofReal_re]
lemma XB {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   Jp (fun s=>F s-G s) n=Jp F n-Jp G n:= by
 unfold Jp
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s=>F s-G s) 2=_ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma WU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) (n:ℕ) :
   0 ≤ Jp (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ)≤(n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold Jp
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma XU {a:ℕ → ℂ} (ha:∀ n,0≤a n)
   (ha1:1≤a 1) (hc:LSeries.abscissaOfAbsConv a<(2:ℝ)) :
   1≤(LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _=>LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1=a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma WT {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n,0≤a n) (ha1:1≤a 1)
   (hc:LSeries.abscissaOfAbsConv a<(2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s=>LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ Jp H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ=>(R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= XU ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith only [h]
 · intro n
   unfold Jp
   rw [he.iteratedDeriv_eq]
   change -R ≤ Jp (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [XB hL hP,Xc]
   linarith only [WU ha hc n]
lemma JaW {a:ℕ → ℝ} {R A Q z ε:ℝ}
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q)
   (hz:1<z) (hz1:z≤5/4) (hzε:60*(z-1)≤ε)
   (hb:∀ n,|a n|≤(A*Q^4)/(3/2)^n)
   (ha0:1-R≤a 0) (ha:∀ n,-R≤a n)
   (hv:(∑' n:ℕ,a n*z^n)≤R/(z-1)) :
   ((z-1)/(2*z))*Q^(-ε)≤R:= by
 have hQ0:0<Q:= by linarith only [hQ]
 have hQ1:1≤Q:= by linarith only [hQ]
 have hlogQ:0<realLog Q:= log_posR (by linarith only [hQ])
 have hz0:0<z:= by linarith only [hz]
 have hlogz:0<realLog z:= log_posR hz
 let N:ℕ:= ⌈60*realLog Q⌉₊
 have hNlo:60*realLog Q≤(N:ℝ):= le_ceil _
 have hNhi:(N:ℝ)<60*realLog Q+1:= Nat.ceil_lt_add_one (by positivity)
 have hN:1≤N:= by
   have:0<(N:ℝ):= lt_of_lt_of_le (by positivity) hNlo
   exact_mod_cast (show 1≤N from one_le_iff_ne_zeroN.mpr (by exact_mod_cast this.ne'))
 have hρ:0≤z/(3/2):= by positivity
 have hρ1:z/(3/2)≤5/6:= by linarith only [hz1]
 have hlogρ:realLog (5/6:ℝ)≤-(1/6:ℝ):= by
   have:= Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5/6)
   linarith only [this]
 have hdecay:(z/(3/2))^N≤Q^(-10:ℝ):= by
   calc
     _≤(5/6:ℝ)^N:= pow_le_pow_left₀ hρ hρ1 N
     _=Real.exp (realLog (5/6:ℝ)*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos (by norm_num:(0:ℝ)<5/6)]
     _≤Real.exp (realLog Q*(-10)):= by
       apply exp_le_exp.mpr
       have hN0:(0:ℝ)≤N:= cast_nonneg N
       linarith only [hNlo,mulRight_le hlogρ hN0]
     _=_:= (rpow_def_of_pos hQ0 _).symm
 have htail:(A*Q^4)*(z/(3/2))^N/(1-z/(3/2))≤1/2:= by
   have hden:0<1-z/(3/2):= by linarith only [hρ1]
   have hpow:Q^4*Q^(-10:ℝ)≤Q⁻¹:= by
     calc
       _=Q^(-6:ℝ):= by
         rw [←rpow_natCast,←rpow_add hQ0]
         norm_num
       _≤Q^(-1:ℝ):= rpow_le_rpow_of_exponent_le hQ1 (by norm_num)
       _=Q⁻¹:= Real.rpow_neg_one Q
   have hp:(A*Q^4)*(z/(3/2))^N≤A/Q:= by
     calc
       _≤(A*Q^4)*Q^(-10:ℝ):= mulLeft_le hdecay (by positivity)
       _≤A*Q⁻¹:= by rw [mul_assoc]; exact mulLeft_le hpow hA
       _=_:= by rw [div_eq_mul_inv]
   have hAQ:A/Q≤1/12:= (div_le_iff₀ hQ0).mpr (by linarith only [hQA])
   apply (div_le_iff₀ hden).mpr
   linarith only [hρ1,hp,hAQ]
 have hres:= VE (by positivity:(0:ℝ)≤A*Q^4)
   (by norm_num:(0:ℝ)<3/2) hz (by linarith only [hρ1]:z<3/2) hb ha0 ha hN hv htail
 have hzpow:z^N≤z*Q^ε:= by
   have hlogz':60*realLog z≤ε:= by
     have:= Real.log_le_sub_one_of_pos hz0
     linarith only [hzε,this]
   calc
     _=Real.exp (realLog z*(N:ℝ)):= by rw [←rpow_natCast,rpow_def_of_pos hz0]
     _≤Real.exp (realLog z+(realLog Q)*ε):= by
       apply exp_le_exp.mpr
       have h1:= mulLeft_le hNhi.le hlogz.le
       have h2:= mulLeft_le hlogz' hlogQ.le
       linarith only [h1,h2]
     _=_:= by rw [Real.exp_add,Real.exp_log hz0,rpow_def_of_pos hQ0]
 have hR:0≤R:= by
   by_contra! h
   have:= mul_neg_of_neg_of_pos h (pow_pos hz0 N)
   linarith only [hz,hres,this]
 have hres':(z-1)/2≤R*(z*Q^ε):= hres.trans (mulLeft_le hzpow hR)
 rw [rpow_neg hQ0.le,←div_eq_mul_inv]
 apply (div_le_iff₀ (rpow_pos_of_pos hQ0 ε)).mpr
 apply (div_le_iff₀ (by positivity:(0:ℝ)<2*z)).mpr
 linarith only [hres']
def JB:ℂ → ℂ :=
 JC (JA (fun _=>1)) 1
lemma Yn {s:ℂ} (hs:0<s.re) :
   DifferentiableAt ℂ JB s :=
 YS zero_le_one (fun _ ht=>Z8 ht.le) hs
lemma Uf {s:ℂ} (hs:1<s.re) :
   JB s=riemannZeta s-1/(s-1):= by
 rw [JB,ZY (J5 (by simp))
   zero_le_one (fun _ ht=>Z8 ht.le) hs,Yv]
 rw [show (fun _:ℕ=>(1:ℂ))=1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma Uq {s:ℂ} (hs:0<s.re) :
   LFunctionTrivChar₁ 1 s=(s-1)*JB s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0<s.re} :=
   fun z _=>(DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ=>(s-1)*JB s+1) {s:ℂ | 0<s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (Yn hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ=>(s-1)*JB s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with z hz
   have hz1:z≠1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     Uf hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ)∈{s:ℂ | 0<s.re} by norm_num) he hs
lemma VU {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   JB s=riemannZeta s-1/(s-1):= by
 have h:= Uq hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1≠0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma Y7 {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {s:ℂ} (hs:0<s.re) :
   ‖JC f c s‖≤‖c‖+‖s‖*D/s.re:= by
 have h:= U2 zero_lt_one hD (Zv f c) hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _≤‖c‖+‖s*Zw (Je f c) 1 s‖:= norm_add_le _ _
   _≤‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _=_:= by ring
lemma Yu {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa only [dist_eq_norm,norm_ofNat,sub_add_cancel] using norm_add_le (s - 2) (2 : ℂ)
 norm_num at hr hn
 constructor <;> linarith only [hd,hr,hn]
lemma Yw {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖JB s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have h:= Y7 zero_le_one (fun _ ht => Z8 ht.le) hp
 change ‖JB s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith only [hre,hnorm])
 linarith only [h,hq]
lemma Yj {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= Yu hs
 have hp:0 < s.re:= by linarith only [hre]
 have hb:= Y7 (by positivity:(0:ℝ) ≤ q+1)
   (fun t _ => ZZ hχ t) hp
 rw [ZO hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith only [hre,hnorm,cast_nonneg (α:=ℝ) q]
def J3 (P:ℂ → ℂ) (s:ℂ):ℂ :=
 JB s*P s+dslope P 1 s
lemma VF {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re}) :
   DifferentiableOn ℂ (J3 P) {s:ℂ | 0<s.re}:= by
 have hs:{s:ℂ | 0<s.re}∈𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ JB {s:ℂ | 0<s.re} :=
   fun s hs=>(Yn hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma Y6 {P:ℂ → ℂ} {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   J3 P s=riemannZeta s*P s-P 1/(s-1):= by
 rw [J3,VU hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma V3 {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) (_hB:0 ≤ B)
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (J3 P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖J3 P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (Yu hs).1
   linarith only [this]
 have hder (s:ℂ) (hs:s ∈ closedBall 2 (3/2:ℝ)):‖deriv P s‖ ≤ 4*B:= by
   have hsub:closedBall s (1/4:ℝ) ⊆ closedBall (2:ℂ) (7/4:ℝ):= by
     intro z hz
     have hdist:= dist_triangle z s (2:ℂ)
     have hz':= mem_closedBall.mp hz
     have hs':= mem_closedBall.mp hs
     apply mem_closedBall.mpr
     linarith only [hdist,hz',hs']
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
   exact (VF hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖JB s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact Yw hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open ArithmeticFunction
open scoped ComplexOrder
def JF (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ,f (p^k)=g (p^k)
lemma JF.refl (p:ℕ) (f:ArithmeticFunction ℂ):JF p f f:= fun _=>rfl
lemma JF.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:JF p f f') (hg:JF p g g'):JF p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma Q7 {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k)=1:= by
 simp [hp.ne_zero]
lemma XL {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k)=(0:ℂ)^k:= by
 cases k with
 | zero=>simp
 | succ k =>
   have hn:p^(k+1)≠1:= by
     have h:1<p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma Zy {q p:ℕ} (χ:Ja q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k)=χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma Yh {f g:ArithmeticFunction ℂ}
   (hf:∀ n,0≤f n) (hg:∀ n,0≤g n) (n:ℕ):0≤(f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _=>mul_nonneg (hf x.1) (hg x.2))
def JX {q r:ℕ}
   (χ:Ja q) (ψ:Ja r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma YQ {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   (JX χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma U5 {q r:ℕ}
   (χ:Ja q) (ψ:Ja r) :
   JX χ ψ=JX ψ χ:= by
 unfold JX
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma U4 {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=0) :
   JF p (JX χ ψ) ψ.zetaMul:= by
 have hf:JF p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [Zy χ hp,hχ,XL hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,←mul_pow,zero_mul,XL hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,JX,zetaMul] using h
lemma QQ {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=1) :
   JF p (JX χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:JF p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [Zy χ hp,hχ,one_pow,Q7 hp]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,Zy χ hp,hχ,one_pow,one_mul]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (JF.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·)=ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h
lemma Jak {q r p:ℕ}
   (χ:Ja q) (ψ:Ja r) (hp:p.Prime)
   (hχ:χ (p:ZMod q)=-1) (hψ:ψ (p:ZMod r)=-1) :
   JF p (JX χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:JF p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [Zy ψ hp,Zy χ hp,hχ,hψ]
 have hh:JF p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,Zy χ hp,Zy ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,Q7 hp]
 have h:= ((JF.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (JF.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta=χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,JX] using h
lemma JaM {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0≤JX χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0≤JX χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [U4 χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [QQ χ ψ hp h1 k]
     exact Yh (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [U5 χ ψ,U4 ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [U5 χ ψ,QQ ψ χ hp h1 k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [Jak χ ψ hp hm hm' k]
       exact Yh (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(YQ χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod,Nat.support_factorization] using
     prod_nonneg (fun p hp'=>hp p (prime_of_mem_primeFactors hp') _)
section
lemma Jcc {q:ℕ} {χ:Ja q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im=0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma XI {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n,(f n).im=0) (hc:c.im=0) (hD:0≤D)
   (hb:∀ t,1<t → ‖Je f c t‖≤D) {x:ℝ} (hx:0<x) :
   (JC f c x).im=0:= by
 have hi:= YW zero_lt_one hD (Zv f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(Zw (Je f c) 1 x).im=0:= by
   unfold Zw
   change RCLike.im (∫ t in Ioi (1:ℝ),Je f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (Je f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(Je f c t).im=0:= by simp [Je,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [JC,mul_im,hc,he]
lemma ZH {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←ZO hχ hx]
 apply XI _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _=>ZZ hχ t) hx
 intro n
 simp only [JA]
 split_ifs <;> simp [Jcc hχ2]
lemma ZJ {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h=>(χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma Wf {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ=>χ (n:ZMod q))) s=χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma WE {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma UB {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (ZJ χ hs),Wf χ hs,WE hs]
open scoped ComplexOrder in
lemma Vc {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [UB χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h=>(riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma Qd {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ=>(χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (Vc hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using ZH hχ hχ2 (x:=1) zero_lt_one
lemma WW {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ=>(χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ)∈Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(Qd hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using ZH hχ hχ2 (hβ.trans_le hx.1)
end
section
def JO {q r:ℕ} (χ:Ja q)
   (ψ:Ja r):Ja (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma JaJ {q m:ℕ} (χ:Ja q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma Jbd {q r n:ℕ} (χ:Ja q)
   (ψ:Ja r):JO χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [JO,MulChar.mul_apply,JaJ _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr=>hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma Jbv {q r:ℕ} {χ:Ja q}
   {ψ:Ja r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (JO χ ψ)^2=1:= by
 simp [JO,mul_pow,←map_pow,hχ,hψ]
lemma Vd {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   JO χ ψ≠1:= by
 intro h
 have h2:(ψ.changeLevel (dvd_mul_left r q))^2=1:= by rw [←map_pow,hψ2,map_one]
 have he:χ.changeLevel (dvd_mul_right q r)=ψ.changeLevel (dvd_mul_left r q):= by
   calc
     _=(χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q))*
         ψ.changeLevel (dvd_mul_left r q):= by rw [mul_assoc,←pow_two,h2,mul_one]
     _=_:= by rw [show χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)=1 from h,one_mul]
 have hc:= congrArg DirichletCharacter.conductor he
 rw [DirichletCharacter.conductor_changeLevel,DirichletCharacter.conductor_changeLevel,
   hχ,hψ] at hc
 exact hqr hc
lemma YL {q r:ℕ} (χ:Ja q)
   (ψ:Ja r) :
   toArithmeticFunction (JO χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp only [hn,ArithmeticFunction.map_zero]
 · rw [pmul_apply]
   simp only [toArithmeticFunction,Jbd,coe_mk,hn,↓reduceIte]
end
section
open scoped ComplexOrder in
lemma YX {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hB:0≤B) (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= J3 P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= V3 hP hB hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=J3 P s from rfl,Y6 (by linarith only [hs]) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= WT ha ha1 hac he
 have hz:1<2-β:= by linarith only [hβ1]
 have hz0:0<2-β:= by linarith only [hz]
 have hzr:2-β<(3/2:ℝ):= by linarith only [hβ]
 have hv:(∑' n:ℕ, Jp H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(Qt hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith only [hzr]
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hz,this]
   rw [show (2-(2-β):ℝ)=β by ring]
   change (J3 P β).re≤_
   rw [Y6 hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|Jp H n|≤(A*Q^4)/(3/2)^n:= by
   apply (VY (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= JaW (ε:=ε) hA hQ hQA hz (by linarith only [hβ]) (by linarith only [hβε]) hn
   (by simpa only [Jp,pow_zero,Nat.factorial_zero,cast_one,inv_one,mul_one,iteratedDeriv_zero,one_mul,tsub_le_iff_right] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma XV {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith only [hβ]
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hβ1,this]
 have hmem:(β:ℂ)∈closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith only [hβ1]:β-2<0)]
   linarith only [hβ]
 have hb:= (re_le_norm (JB β)).trans (Yw hmem)
 rw [VU hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith only [hβ1]:β-1<0)).mpr (by linarith only [hβ])
 linarith only [hb,hd]
end
lemma We {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma Jbl {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (JX χ ψ) s:= by
 rw [JX,←YL]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (We hs) (ZJ χ hs))
     (ZJ ψ hs)) (ZJ (JO χ ψ) hs)
lemma Jbm {q r:ℕ} [NeZero q] [NeZero r]
   (χ:Ja q) (ψ:Ja r) {s:ℂ} (hs:1<s.re) :
   LSeries (JX χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s):= by
 have hz:= We hs
 have hχ:= ZJ χ hs
 have hψ:= ZJ ψ hs
 have hp:= ZJ (JO χ ψ) hs
 rw [JX,←YL,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,WE hs,
   Wf χ hs,Wf ψ hs,
   Wf (JO χ ψ) hs]
 ring
lemma VI {q:ℕ} [NeZero q]
   {χ:Ja q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x∈Set.Icc β 1,χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith only [hq]
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith only []) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,ZH hχ hχ2 (by linarith only [hβ]),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (XV hβ hβ1).le
     (WW hχ hχ2 (by linarith only [hβ]) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply YX (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn (by positivity)
   (fun s hs=>Yj hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by linarith only [hpow]) (by linarith only [hβ]) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs=>χ.LSeriesSummable_zetaMul hs))
   (fun s hs=>UB χ hs) hv
   (by simpa using ZH hχ hχ2 (x:=1) zero_lt_one)
lemma Jbk {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:JO χ ψ≠1)
   {s:ℂ} (hs:s∈closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(JO χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= Yj hp hs
 simp only [cast_mul] at hp'
 calc
   _≤(16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact Yj hχ hs
     · exact Yj hψ hs
   _≤_:= by nlinarith only [mul_nonneg hq0 hr0]
lemma Ub {q r:ℕ} [NeZero q] [NeZero r]
   {χ:Ja q} {ψ:Ja r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:JO ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖:= by
 let P:= fun s=>ψ.LFunction s*χ.LFunction s*(JO ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith only []) (by norm_num)
 have hb:∀ s∈closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs=>Jbk hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using ZH hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using ZH hχ hχ2 (x:=1) zero_lt_one
 have hip:((JO ψ χ).LFunction 1).im=0:= by
   simpa using ZH hp (Jbv hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= YX (P:=P) (a:=JX ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn (by positivity) hb (by positivity) hq1 hq
   (by linarith only [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (JaM hψ2 hχ2)
   (by simp only [(YQ ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs=>Jbl ψ χ hs))
   (fun s hs=>Jbm ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma X6 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith only [hε1]
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith only [hε]
 by_cases hex:∃ r:ℕ, ∃ ψ:Ja (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith only [hβ1,hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= UW (by linarith only [hβ1,hβε]:0<ε/4)
     (by linarith only [hε1]:ε/4≤1/2)
   let D:ℝ:= 3*((r:ℝ)+3)
   let U:ℝ:= ‖ψ.LFunction 1‖*K*D^(ε/2)
   have hD:0<D:= by dsimp [D]; positivity
   have hU:0<U:= by
     exact mul_pos (mul_pos (norm_pos_iff.mpr (LFunction_apply_one_ne_zero hψ)) hK)
       (rpow_pos_of_pos hD _)
   let c:ℝ:= (1-β)/(2*(2-β))/U
   have hc:0<c:= div_pos (div_pos (by linarith only [hβ1]) (by linarith only [hβ1])) hU
   refine ⟨c,max (12*(21*16^3*(((r+1:ℕ):ℝ)+1)^2)) ((r:ℝ)+3),hc,?_⟩
   intro q _ χ hχprim hχ hχ2 hq
   have hq1:(2:ℝ)≤q+1:= by have:= (le_max_right _ _).trans hq; have:(0:ℝ)≤r:= cast_nonneg r; linarith
   have hqr:r+1≠q:= by
     have hr:= (le_max_right _ _).trans hq
     intro he
     rw [←he] at hr
     push_cast at hr
     linarith only [hr]
   have hp:JO ψ χ≠1 :=
     Vd hψprim hχprim hχ2 hqr
   have hl:= Ub hχ hχ2 hψ hψ2 hp
     (by linarith only [hβ]) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (JO ψ χ) hp 1 (by simp only [one_re,tsub_le_iff_right,le_add_iff_nonneg_right]; linarith only [hβ1,hβε])
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; linarith only [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(JO ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith only [hβ1,hβε])
         dsimp [D]
         linarith only [hbase]
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(JO ψ χ).LFunction 1‖≤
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
       _ ≤ U*(‖χ.LFunction 1‖*((q:ℝ)+1)^(ε/2)):= by simpa only [mul_comm,mul_assoc] using hlow
   exact (mul_le_mul_iff_left₀ hQp).mp ((mul_le_mul_iff_right₀ hU).mp hfinal)
 · refine ⟨(1-β₀)/(2*(2-β₀)),4032,div_pos (by linarith only [hβ₀1]) (by linarith only [hβ₀1]),?_⟩
   intro q hq χ hχprim hχ hχ2 hqbig
   apply VI hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith only [hε]) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma XR {ι:Type*} (S:Finset ι) (f:ι → ℝ)
   (hf:∀ i∈S,0<f i):∃ c:ℝ,0<c∧∀ i∈S,c≤f i:= by
 classical
 induction S using Finset.induction_on with
 | empty=>exact ⟨1,zero_lt_one,by simp⟩
 | @insert a S ha ih =>
   obtain ⟨c,hc,hcb⟩:= ih (fun i hi=>hf i (mem_insert_of_memF hi))
   refine ⟨min c (f a),lt_min hc (hf a (mem_insert_selfF _ _)),?_⟩
   intro i hi
   rcases mem_insertF.mp hi with rfl|hi
   · exact min_le_right _ _
   · exact (min_le_left _ _).trans (hcb i hi)
lemma UV (N:ℕ) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero=>exact ⟨1,zero_lt_one,fun q _ χ hq _=>(NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= XR
     ((univF:Finset (Ja (N+1))).filter (·≠1))
     (fun χ=>‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma Jcg {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= X6 hε hε1
 obtain ⟨d,hd,hdb⟩:= UV ⌈Q₀⌉₊
 refine ⟨min c d,lt_min hc hd,?_⟩
 intro q _ χ hχp hχ hχ2
 by_cases hq:Q₀≤(q:ℝ)+1
 · exact (mulRight_le (min_le_left _ _) (rpow_nonneg (by positivity) _)).trans
     (hcb q χ hχp hχ hχ2 hq)
 · have hqn:q≤⌈Q₀⌉₊:= by
     have:= le_ceil Q₀
     have:(q:ℝ)≤(⌈Q₀⌉₊:ℝ):= by linarith only [hq,this]
     exact_mod_cast this
   have hp:((q:ℝ)+1)^(-ε)≤1:= Real.rpow_le_one_of_one_le_of_nonpos (by have:= cast_nonneg (α:=ℝ) q; linarith only []) (by linarith only [hε])
   exact (mul_le_of_le_one_right (le_of_lt (lt_min hc hd)) hp).trans
     ((min_le_right _ _).trans (hdb q χ hqn hχ))
section
lemma QC {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
   (hp:∀ n,f (q+n)=f n) (hz:∑ n∈range q,f n=0)
   (hb:∀ n,‖f n‖≤D) (N:ℕ):‖∑ n∈range N,f n‖≤q*D:= by
 induction N using Nat.strong_induction_on with
 | h N ih =>
   by_cases hN:N<q
   · calc
       _≤∑ n∈range N,‖f n‖:= norm_sum_le _ _
       _≤∑ _n∈range N,D:= sum_le_sum (fun n _=>hb n)
       _=N*D:= by simp
       _≤q*D:= mulRight_le (by exact_mod_cast hN.le) hD
   · have he:q+(N-q)=N:= Nat.add_sub_of_le (not_lt.mp hN)
     rw [←he,sum_range_add,hz,zero_add]
     simp_rw [hp]
     exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)
def Yg {q:ℕ} (χ:Ja q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma W3 {q:ℕ} [NeZero q] (χ:Ja q) :
   ‖Yg χ‖≤1:= by
 rw [Yg,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _≤∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _≤∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _=>χ.norm_le_one _)
   _=q:= by simp
lemma JbC {q:ℕ} [NeZero q] {χ:Ja q} (hχ:χ≠1) :
   Yg χ=0:= by simp [Yg,VS hχ]
lemma Vy {q:ℕ} [NeZero q] (χ:Ja q)
   {t:ℝ} (ht:1≤t) :
   ‖Je (JA (fun n=>χ (n:ZMod q))) (Yg χ) t‖≤2*q+3:= by
 let c:= Yg χ
 have hc:‖c‖≤1:= W3 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith only [hc,χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,Yg]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= QC (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
   (f:=fun n=>χ (n:ZMod q)-c) (by intro n; simp) hz hb (⌊t⌋₊+1)
 have he:∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c) =
     χ (0:ZMod q)-c+ ∑ n∈Icc 1 ⌊t⌋₊,(χ (n:ZMod q)-c):= by
   rw [Nat.range_succ_eq_Icc_zero,←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN ⌊t⌋₊)]
   simp only [zero_add,sum_sub_distrib,Finset.mem_Icc,nonpos_iff_eq_zero,one_ne_zero,zero_le,and_true,not_false_eq_true,sum_insert,cast_zero,sum_const,card_insert_of_notMem,Nat.card_Icc,add_tsub_cancel_right,nsmul_eq_mul,Nat.cast_add,cast_one]
   ring
 have ht0:0≤t:= by linarith only [ht]
 have hfloor:‖(⌊t⌋₊:ℂ)-(t:ℂ)‖≤1:= by
   rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR,
     abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
   have:= lt_floor_add_one t
   linarith only [this]
 have heq:Je (JA (fun n=>χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [Je,Wj,sum_sub_distrib,sum_const,Nat.card_Icc,
     add_sub_cancelN,nsmul_eq_mul]
   ring
 rw [heq]
 calc
   _≤‖∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c)‖+‖χ 0-c‖+‖c*((⌊t⌋₊:ℂ)-(t:ℂ))‖ :=
     (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
   _≤(q:ℝ)*2+2+1:= by
     gcongr
     · simpa only [cast_zero] using hb 0
     · rw [norm_mul]; exact (mul_le_mul hc hfloor (norm_nonneg _) zero_le_one).trans_eq (by ring)
   _=_:= by ring
lemma W4 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s=JC (JA (fun n=>χ (n:ZMod q))) (Yg χ) s+
     Yg χ/(s-1):= by
 rw [ZY (J5 (fun n=>χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht=>Vy χ ht.le) hs,
   sub_add_cancel,Yv,←χ.LFunction_eq_LSeries hs]
lemma Yi {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= Z3 hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:JC (JA (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith only [hε1,hs]:0<s.re))] with z hz
   exact ZO hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (ZW _) (J5 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => ZZ hχ t) s hs
 convert hb using 1
 congr 3
 ring
def ZE {q:ℕ} (χ:Ja q):ℂ → ℂ :=
 JC (JA (fun n=>χ (n:ZMod q))) (Yg χ)
lemma W2 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖ZE χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Yi hε hε1
 let K:= 1+K₀*8^(2*ε)+K₁*4^(2*ε)
 have hp₀:0≤K₀*8^(2*ε):= by positivity
 have hp₁:0≤K₁*4^(2*ε):= by positivity
 have hK:1≤K:= by dsimp [K]; linarith only [hp₀,hp₁]
 refine ⟨K,hK,?_⟩
 intro q _ χ t
 have hq:(0:ℝ)≤q:= cast_nonneg q
 have ht:0≤|t|:= abs_nonneg t
 have hp:0≤((q:ℝ)+2)*(|t|+2):= by positivity
 have he:0≤2*ε:= by positivity
 constructor
 · intro s hs hn
   have hb:= h₀ _ (Yg χ) (2*q+3) (ZW _)
     (J5 (fun n => χ.norm_le_one _)) (W3 χ)
     (by positivity) (fun t ht => Vy χ ht) s (by linarith only [he,hs])
   change ‖ZE χ s‖≤_ at hb
   have hb':(2*q+3+1)*(‖s‖+2)≤8*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤2*q+4 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₀*((2*q+3+1)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₀*(8*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₀.le
     _ = (K₀*8^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₁]
 · intro hχ s hs hn
   have hb:= h₁ q χ hχ s (by linarith only [he,hs])
   have hb':(q+2)*(‖s‖+2)≤4*(((q:ℝ)+2)*(|t|+2)):= by
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hn)]
   calc
     _ ≤ K₁*((q+2)*(‖s‖+2))^(2*ε):= hb
     _ ≤ K₁*(4*(((q:ℝ)+2)*(|t|+2)))^(2*ε) :=
       mulLeft_le (rpow_le_rpow (by positivity) hb' he) hK₁.le
     _ = (K₁*4^(2*ε))*(((q:ℝ)+2)*(|t|+2))^(2*ε):= by rw [mul_rpow (by norm_num) hp]; ring
     _ ≤ _:= by gcongr; dsimp [K]; linarith only [hp₀]
lemma YH {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
   (hb:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv f s‖≤D)
   {z w:ℂ} (hz:1 ≤ z.re) (hw:1 ≤ w.re)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖≤D*‖z-w‖:= by
 let S:= {s:ℂ | 1 ≤ s.re} ∩ closedBall 0 (4*(|t|+2)-2)
 have hS:Convex ℝ S:= (convex_halfSpace_re_ge 1).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z _ => hf z) ?_ hS
     ⟨hw,by simp only [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
     ⟨hz,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
end
lemma Vj {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
   (h:∀ δ:ℝ,0<δ → δ≤1 → 1≤(2*D/δ)^3*(a+D*δ)^4*E) :
   1/(256*D^6*E)≤a:= by
 have hD0:0<D:= by linarith only [hD]
 have hE0:0<E:= by linarith only [hE]
 let δ:= 1/(256*D^7*E)
 have hδ:0<δ:= by dsimp [δ]; positivity
 have hδ1:δ≤1:= by
   have hp:(1:ℝ)≤D^7:= one_le_pow₀ hD
   have hp':(1:ℝ)≤D^7*E:= one_le_mul_of_one_le_of_one_le hp hE
   dsimp [δ]
   apply (div_le_one (by positivity)).mpr
   linarith only [hp']
 have he:1/(256*D^6*E)=D*δ:= by dsimp [δ]; field_simp
 rw [he]
 by_contra! han
 have hb:a+D*δ≤2*D*δ:= by linarith only [han]
 have hh:= h δ hδ hδ1
 have hu:(2*D/δ)^3*(a+D*δ)^4*E≤(2*D/δ)^3*(2*D*δ)^4*E:= by gcongr
 have hv:(2*D/δ)^3*(2*D*δ)^4*E=1/2:= by dsimp [δ]; field_simp; norm_num
 rw [hv] at hu
 linarith only [hh,hu]
lemma JR {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith only [hδ]:(0:ℝ)≤1+δ)] at h
 linarith only [hδ1,hu,h,abs_nonneg t]
lemma J0 {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖ZE χ s‖+1/‖s-1‖:= by
 rw [W4 χ hs]
 apply (norm_add_le _ _).trans
 dsimp [ZE]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (W3 χ) (norm_nonneg _)
lemma Uz {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):ZE χ s=χ.LFunction s:= by
 rw [ZE,JbC hχ,ZO hχ hs]
lemma Ut {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (_hc1:c≤1) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith only [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= YH (differentiable_LFunction hχ) hd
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
     linarith only [hdiff',htri,hsi']
   have hP8:P≤P^8:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤8 by norm_num)
   calc
     _ ≤ (c/2)/P^8:= divRight_le (min_le_left _ _) (by positivity)
     _ ≤ (c/2)/P:= divLeft_le (by positivity) hP0 hP8
     _ = c/(2*P):= by ring
     _ ≤ _:= hval
 · have hLo:1/(256*(K*P)^6*((K+K/c)*P^2))≤‖χ.LFunction (1+I*t)‖:= by
     apply Vj (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith only [hK,div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa only [ofReal_zero,mul_zero,add_zero] using JR hδ.le hδ1 (t := t) (u := 0) (by simp)
       have hreg:= hr (1:Ja q) (1+δ) (by simp; linarith only [hδ]) hn
       have hp:= J0 (1:Ja q)
         (s:=1+δ) (by simp; linarith only [hδ])
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:Ja q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       linarith only [hKP,hd]
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= YH (differentiable_LFunction hχ) hd
         (z:=1+δ+I*t) (w:=1+I*t) (by simp; linarith only [hδ]) (by simp) hnδ hn0
       have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by
         rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hl
       have ht:= norm_add_le (χ.LFunction (1+δ+I*t)-χ.LFunction (1+I*t)) (χ.LFunction (1+I*t))
       rw [sub_add_cancel] at ht
       linarith only [hl,ht]
     have hL2:‖(χ^2).LFunction (1+δ+2*I*t)‖≤(K+K/c)*P^2:= by
       by_cases hχ2:χ^2=1
       · have ht:c/(2*K*P^2)< |t|:= lt_of_not_ge (fun ht => hsmall ⟨hχ2,ht⟩)
         have ht0:0< |t|:= (by positivity:0<c/(2*K*P^2)).trans ht
         have hp:= J0 (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ])
         have hn:2*|t|≤‖(1:ℂ)+δ+2*I*t-1‖:= by
           have h:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
           simpa only [ge_iff_le,sub_im,add_im,one_im,ofReal_im,add_zero,mul_im,mul_re,re_ofNat,I_re,mul_zero,im_ofNat,I_im,mul_one,sub_self,ofReal_re,zero_add,sub_zero,abs_mul,Nat.abs_ofNat] using h
         have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖≤K*P^2/c:= by
           apply (divLeft_le zero_le_one (by positivity:0<2*|t|) hn).trans
           apply (div_le_iff₀ (by positivity:0<2*|t|)).mpr
           have ht':= (div_lt_iff₀ (by positivity:0<2*K*P^2)).mp ht
           rw [div_mul_eq_mul_div]
           apply (le_div_iff₀ hc).mpr
           linarith only [ht']
         have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         have hP2:P≤P^2:= by nlinarith only [hP]
         have h:= hp.trans (add_le_add hreg hfrac)
         apply h.trans
         calc
           K*P+K*P^2/c ≤ K*P^2+K*P^2/c:= add_le_add (mulLeft_le hP2 hK0.le) le_rfl
           _ = _:= by ring
       · have hreg:= hr (χ^2) (1+δ+2*I*t) (by rw [hrδ2]; linarith only [hδ]) hnδ2
         rw [Uz hχ2 (by rw [hrδ2]; linarith only [hδ])] at hreg
         have hP2:P≤P^2:= by nlinarith only [hP]
         exact hreg.trans (by nlinarith only [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma Q0 {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= W2 (by linarith only [hε]:0<ε/16) (by linarith only [hε1]:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= Jcg (by linarith only [hε]:0<ε/8) (by linarith only [hε1]:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
 have hc1:c≤1:= min_le_right _ _
 let d:= min (c/2) (1/(256*K^6*(K+K/c)))
 have hK0:0<K:= by linarith only [hK]
 have hd:0<d:= by dsimp [d]; positivity
 refine ⟨d,hd,?_⟩
 intro q _ χ hχp hχ t
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/8)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/16)=ε/8:= by ring
 have hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖:= by
   intro hχ2
   have hq:(q:ℝ)+1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
   calc
     c/P = c*X^(-(ε/8)):= by rw [rpow_neg hX0.le]; rfl
     _ ≤ c₀*((q:ℝ)+1)^(-(ε/8)):= by
       apply mul_le_mul (min_le_left _ _) (rpow_le_rpow_of_nonpos (by positivity) hq (by linarith only [hε]))
         (rpow_nonneg hX0.le _) hc₀.le
     _ ≤ _:= hsiegel q χ hχp hχ hχ2
 have hh:= Ut hχ hc hc1 hK hP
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
lemma VT {q:ℕ} [NeZero q] (χ:Ja q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith only [hKP]
 have hb (ψ:Ja q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= J0 ψ (s:=1+δ+I*u) (by simp; linarith only [hδ])
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa only [sub_re,add_re,one_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_sub_cancel_left] using re_le_norm ((1 : ℂ) + δ + I * u - 1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith only [hδ]) (JR hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   linarith only [hKP,hd]
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:Ja q) 0 (by simp)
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
lemma V7 {q:ℕ} [NeZero q] {χ:Ja q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hdif:= YH (differentiable_LFunction hχ) hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) hn0 hnδ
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
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa only [pow_one] using pow_le_pow_right₀ hP (show (1 : ℕ) ≤ 3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   apply le_trans ?_ (VT χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma QE {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W2 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= Q0 (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖χ.LFunction (1+I*t)‖:= by
   have hh:= hl q χ hχp hχ t
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= V7 hχ hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma Ug {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖JB s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv JB s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= Zx hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Z3 hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s (by linarith only [hε,hs])
 have hb₁:= h₁ _ 1 1 (ZW _) (J5 (by simp))
   (by simp) zero_le_one (fun t ht => Z8 ht) s hs
 change ‖JB s‖ ≤ _ at hb₀
 change ‖deriv JB s‖ ≤ _ at hb₁
 norm_num only [one_add_one_eq_two] at hb₀ hb₁
 rw [mul_rpow (by norm_num) (by positivity)] at hb₀ hb₁
 constructor
 · apply hb₀.trans
   have hc:K₀*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₁,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₀*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
 · apply hb₁.trans
   have hc:K₁*2^(2*ε) ≤ K:= by dsimp [K]; nlinarith only [hK₀,rpow_pos_of_pos (by norm_num:(0:ℝ)<2) (2*ε)]
   calc
     _ = (K₁*2^(2*ε))*(‖s‖+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Xs {s:ℂ} (hs:0<s.re) (hs1:s≠1) :
   deriv riemannZeta s=deriv JB s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z=>JB z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [VU hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (Yn hs).hasDerivAt.add hd
 simpa only [Pi.add_def,Pi.div_def,id_eq,zero_mul,one_mul,zero_sub,neg_div,sub_eq_add_neg,zero_add] using hh.deriv
lemma YN {f:ℂ → ℂ} {t D:ℝ}
   (hf:∀ s:ℂ, 1 ≤ s.re → s.im=t → DifferentiableAt ℂ f s)
   (hb:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv f s‖ ≤ D)
   {z w:ℂ} (hz:1≤z.re) (hw:1≤w.re) (hzt:z.im=t) (hwt:w.im=t)
   (hzn:‖z‖+2≤4*(|t|+2)) (hwn:‖w‖+2≤4*(|t|+2)) :
   ‖f z-f w‖ ≤ D*‖z-w‖:= by
 let S:= ({s:ℂ | 1 ≤ s.re} ∩ {s:ℂ | s.im=t}) ∩ closedBall 0 (4*(|t|+2)-2)
 have hi:Convex ℝ {s:ℂ | s.im=t}:= convex_hyperplane (.mk add_im Complex.smul_im) t
 have hS:Convex ℝ S:= ((convex_halfSpace_re_ge 1).inter hi).inter (convex_closedBall 0 _)
 apply Convex.norm_image_sub_le_of_norm_deriv_le (s:=S) (fun z hz=>hf z hz.1.1 hz.1.2) ?_ hS
   ⟨⟨hw,hwt⟩,by simp [mem_closedBall,dist_zero_right]; linarith only [hwn]⟩
   ⟨⟨hz,hzt⟩,by simp only [mem_closedBall,dist_zero_right]; linarith only [hzn]⟩
 intro s hs
 exact hb s hs.1.1 hs.1.2 (by have:= hs.2; simp only [mem_closedBall,dist_zero_right] at this; linarith only [this])
lemma W5 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖ZE ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= W2 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= Ug hε hε1
 let K:= K₀*3^(2*ε)+K₁*4^(2*ε)+1
 have hK₀':0 < K₀:= by linarith only [hK₀]
 have hK₁':0 < K₁:= by linarith only [hK₁]
 have hK:1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity, show 0 < K₁*4^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro t ht
 have hP:1 ≤ (|t|+2)^(2*ε):= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 constructor
 · intro ψ s hs hn
   have hb:= (h₀ 1 ψ t).1 s hs hn
   norm_num only [cast_one,show (1:ℝ)+2=3 by norm_num] at hb
   rw [mul_rpow (by norm_num) (by positivity)] at hb
   apply hb.trans
   have hc:K₀*3^(2*ε) ≤ K:= by dsimp [K]; linarith only [show 0 < K₁*4^(2*ε) by positivity]
   convert mulRight_le hc (by positivity:0 ≤ (|t|+2)^(2*ε)) using 1
   ring
 · intro s hs him hn
   have hs1:s≠1:= by intro h; simp [h] at him; rw [←him] at ht; norm_num at ht
   have hd:= (h₁ s (by linarith only [hε,hs])).2
   have hden:1 ≤ ‖s-1‖:= by
     have h:= abs_im_le_norm (s-1)
     simp only [Complex.sub_im,Complex.one_im,sub_zero,him] at h
     exact ht.trans h
   have hfrac:‖(1:ℂ)/(s-1)^2‖ ≤ 1:= by
     simp only [norm_div,norm_one,norm_pow]
     exact div_le_one_of_le₀ (one_le_pow₀ hden) (by positivity)
   rw [Xs (by linarith only [hs]) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith only [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith only [hK₁',hP,hnorm]
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma Ql {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:Ja 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖ZE ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith only [hK]
 have hP0:0 < P:= by linarith only [hP]
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply Vj (norm_nonneg _) hKP (by linarith only [hKP])
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ.le hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using JR hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith only [hδ]) hn
     have hp:= J0 (1:Ja 1)
       (s:=1+δ) (by simp; linarith only [hδ])
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:Ja 1) (1+δ)‖ ≤ _
     apply (hp.trans (add_le_add hreg le_rfl)).trans
     apply (le_div_iff₀ hδ).mpr
     have hd:= mul_le_of_le_one_right (by positivity:0 ≤ K*P) hδ1
     field_simp
     linarith only [hKP,hd]
   have hL1:‖riemannZeta (1+δ+I*t)‖ ≤ ‖riemannZeta (1+I*t)‖+(K*P)*δ:= by
     have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
       apply differentiableAt_riemannZeta
       intro hs
       simp [hs] at him
       rw [←him] at ht
       norm_num at ht
     have hl:= YN hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith only [hδ]) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith only [hl,hh]
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         JR hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= J0 (1:Ja 1)
       (s:=1+δ+2*I*t) (by simp; linarith only [hδ])
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith only [hδ]) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith only [ht,hb]
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith only [hKP,hp,hreg,hfrac]
   have hprod:= (1:Ja 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma XW {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c∧∀ t:ℝ,1≤|t| →
     c*(|t|+2)^(-ε)≤‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0 < ε/14) (by linarith only [hε1]:ε/14 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1≤P:= one_le_rpow (by linarith only [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= Ql ht hK hP
   (fun ψ s hs hn=>by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn=>by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0≤|t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0≤|t|+2),div_eq_mul_inv] using hh
lemma U7 {t c K P δ:ℝ} (ht:1≤|t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:Ja 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖ZE ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith only [hK]
 have hP0:0<P:= by linarith only [hP]
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa only [ofReal_zero,add_zero] using JR (t := t) (u := t) (δ := 0) le_rfl zero_le_one (by linarith only [abs_nonneg t])
   have hnδ:= JR hδ hδ1 (t:=t) (u:=t) (by linarith only [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= YN hf hd
     (z:=1+I*t) (w:=1+δ+I*t) (by simp) (by simp; linarith only [hδ]) (by simp) (by simp) hn0 hnδ
   have hnorm:‖(1:ℂ)+I*t-(1+δ+I*t)‖=δ:= by
     rw [show (1:ℂ)+I*t-(1+δ+I*t)=-(δ:ℂ) by ring,norm_neg,norm_real,norm_eq_absR,abs_of_nonneg hδ]
   rw [hnorm] at hdif
   have hdb:‖riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)‖≤c/(2*P):= by
     apply hdif.trans
     calc
       K*P*δ≤K*P*(c/(2*K*P^2)):= mulLeft_le hnear (by positivity)
       _=_:= by field_simp
   have htri:= norm_add_le (riemannZeta (1+I*t)-riemannZeta (1+δ+I*t)) (riemannZeta (1+δ+I*t))
   rw [sub_add_cancel] at htri
   have hva:c/(2*P)≤‖riemannZeta (1+δ+I*t)‖:= by
     have he:c/P=2*(c/(2*P)):= by ring
     rw [he] at hl
     linarith only [hl,hdb,htri]
   apply le_trans ?_ hva
   rw [div_div]
   apply divLeft_le hc.le (by positivity)
   have hP3:P≤P^3:= by simpa using pow_le_pow_right₀ hP (show (1:ℕ)≤3 by norm_num)
   have hK2:1≤K^2:= one_le_pow₀ hK
   nlinarith only [hP0,hK2,mulLeft_le hP3 (show (0:ℝ)≤4*K^2 by positivity)]
 · have hδ0:0<δ:= (by positivity:0<c/(2*K*P^2)).trans (lt_of_not_ge hnear)
   have hInt:= VT (1:Ja 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3=(c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _≤δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma Xr {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= W5 (by linarith only [hε]:0<ε/6) (by linarith only [hε1]:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= XW (by linarith only [hε]:0<ε/3) (by linarith only [hε1]:ε/3≤1)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨c/(4*K^2),by positivity,?_⟩
 intro σ t hσ hσ2 ht
 let X:ℝ:= (|t|+2)
 let P:ℝ:= X^(ε/3)
 have hX:1≤X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX (by positivity)
 have he:2*(ε/6)=ε/3:= by ring
 have hl':c/P≤‖riemannZeta (1+I*t)‖:= by
   have hh:= hl t ht
   change c*X^(-(ε/3))≤_ at hh
   change c/X^(ε/3)≤_
   simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hh
 have hb:= U7 ht hc hK hP (δ:=σ-1) (by linarith only [hσ]) (by linarith only [hσ2])
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma UG {s:ℂ} (hs:0<s.re) :
   deriv (Jd (1:Ja 1)) s=JB s+(s-1)*deriv JB s:= by
 have he:Jd (1:Ja 1) =ᶠ[𝓝 s] (fun z=>(z-1)*JB z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [Jd,ite_true] using Uq hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (Yn hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma Xh {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (Jd (1:Ja 1)) s‖≤K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= Ug (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 have hK0:0<K:= by linarith only [hK]
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith only [hs])
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [UG (by linarith only [hε1,hs])]
 have hn:‖s-1‖≤‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _≤‖JB s‖+‖s-1‖*‖deriv JB s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _≤K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _=_:= by ring
lemma XJ {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= Xr hε hε1
 let F:= Jd (1:Ja 1)
 let S:Set ℂ:= (fun p:ℝ×ℝ => (p.1:ℂ)+I*p.2) '' (Set.Icc 1 2 ×ˢ Set.Icc (-1) 1)
 have hS:IsCompact S:= (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
 have hmem (z:ℂ):z∈S ↔ 1 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1:= by
   constructor
   · rintro ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩
     simpa only [add_re,ofReal_re,mul_re,I_re,zero_mul,I_im,ofReal_im,mul_zero,sub_self,add_zero,add_im,mul_im,one_mul,zero_add,abs_le,Set.mem_Icc,and_assoc] using And.intro hu hv
   · rintro ⟨h₁,h₂,h₃⟩
     refine ⟨(z.re,z.im),⟨⟨h₁,h₂⟩,abs_le.mp h₃⟩,?_⟩
     simpa only [mul_comm] using Complex.re_add_im z
 have hc:ContinuousOn (fun z => (F z)⁻¹) S:= by
   intro z hz
   exact (((WG 1).continuous.continuousAt).inv₀
     (YV 1 ((hmem z).mp hz).1)).continuousWithinAt
 obtain ⟨M,hM⟩:= hS.exists_bound_of_continuousOn hc
 let D:= max M 1
 have hD:0 < D:= lt_of_lt_of_le zero_lt_one (le_max_right _ _)
 let c:= min (c₀/3) (1/(3*D))
 have hc:0 < c:= by dsimp [c]; positivity
 refine ⟨c,hc,?_⟩
 intro σ t hσ hσ2
 let z:ℂ:= (σ:ℂ)+I*t
 have hz:1 ≤ z.re:= by simpa [z] using hσ
 have hT:1 ≤ |t|+2:= by linarith only [abs_nonneg t]
 have hP:1 ≤ (|t|+2)^ε:= one_le_rpow hT hε.le
 by_cases ht:1 ≤ |t|
 · have hz1:z≠1:= by intro hh; have hi:= congrArg Complex.im hh; simp [z] at hi; simp [hi] at ht; norm_num at ht
   have he:F z=(z-1)*riemannZeta z:= by
     simp only [F,Jd,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
       LFunctionTrivChar,LFunction_modOne_eq]
   have hnorm:(|t|+2)/3 ≤ ‖z-1‖:= by
     have hi:= abs_im_le_norm (z-1)
     simp [z] at hi
     linarith only [ht,hi]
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
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (YV 1 hz)
   rw [norm_inv,inv_eq_one_div] at hb
   have hlow:1/D ≤ ‖F z‖:= by
     apply (div_le_iff₀ hD).mpr
     have hh:= (div_le_iff₀ hn).mp hb
     linarith only [hh]
   change c*(|t|+2)/(|t|+2)^ε ≤ ‖F z‖
   apply le_trans ?_ hlow
   calc
     _ ≤ c*(|t|+2):= div_le_self (by positivity) hP
     _ ≤ (1/(3*D))*3:= mul_le_mul (min_le_right _ _) (by linarith only [ht1]) (by positivity) (by positivity)
     _ = 1/D:= by ring
def JW (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma Va {z w:ℂ} {r:ℝ} (hz:1≤ z.re) (hr:r≤1/4)
   (hw:w∈closedBall z r) :
   w≠0∧w+1≠0∧(|z.im|+2)^2≤16*‖w‖*‖w+1‖:= by
 have hd:‖w-z‖≤r:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (z-w)
 rw [sub_re,norm_sub_rev] at hre
 have hwre:3/4≤w.re:= by linarith only [hz,hr,hd,hre]
 have hw0:w≠0:= by intro h; simp [h] at hwre; norm_num at hwre
 have hw1:w+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp only [add_re,one_re,zero_re] at this
   linarith only [hwre,this]
 have hna:3/4≤‖w‖:= hwre.trans (re_le_norm w)
 have hnb:3/4≤‖w+1‖:= by
   have h:= re_le_norm (w+1)
   simp only [add_re,Complex.one_re] at h
   linarith only [hwre,h]
 have ha:|z.im|≤‖w‖+r:= by
   have ht:= norm_add_le (z-w) w
   rw [sub_add_cancel,norm_sub_rev] at ht
   linarith only [hd,ht,abs_im_le_norm z]
 have hb:|z.im|≤‖w+1‖+r:= by
   have ht:= norm_add_le (z-w) (w+1)
   rw [show z-w+(w+1)=z+1 by ring,norm_sub_rev] at ht
   have hi:= abs_im_le_norm (z+1)
   simp only [add_im,Complex.one_im,add_zero] at hi
   linarith only [hd,ht,hi]
 have ha':|z.im|+2≤4*‖w‖:= by linarith only [hr,hna,ha]
 have hb':|z.im|+2≤4*‖w+1‖:= by linarith only [hr,hnb,hb]
 refine ⟨hw0,hw1,?_⟩
 have hp:= mul_le_mul ha' hb' (by positivity:0≤|z.im|+2) (by positivity:0≤4*‖w‖)
 linarith only [hp]
lemma JbT {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (JW f) (ball z r) ∧
     ∀ w∈closedBall z r,‖JW f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
 have hmem:z∈closedBall z r:= Metric.mem_closedBall_self hr.le
 have hlo (w:ℂ) (hw:w∈closedBall z r):m/2 ≤ ‖f w‖:= by
   have hd:= Convex.norm_image_sub_le_of_norm_deriv_le
     (fun w hw => (hf w hw).differentiableAt) hb (convex_closedBall z r) hw hmem
   have hdist:‖z-w‖ ≤ r:= by simpa only [mem_closedBall,dist_eq_norm,norm_sub_rev] using hw
   have hd':= hd.trans (mulLeft_le hdist hM)
   have ht:= norm_add_le (f z-f w) (f w)
   rw [sub_add_cancel] at ht
   linarith only [hl,hMr,hd',ht]
 have hne (w:ℂ) (hw:w∈closedBall z r):f w≠0:= by exact norm_pos_iff.mp ((by positivity:0 < m/2).trans_le (hlo w hw))
 refine ⟨hne,?_,?_⟩
 · apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hr.ne']
   intro w hw
   obtain ⟨hw0,hw1,_⟩:= Va hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= Va hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     linarith only [hden]
   simp only [JW,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma V8 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖≤M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (JW f) z‖≤(n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= JbT hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw=>hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma Vs {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (JW f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith only [hP]
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= V8 n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma VQ {σ t d P η:ℝ} (hσ:1≤σ) (hσ2:σ≤2)
   (hP:1≤P) (hd:0≤d) (hd1:d≤1/4) (hdη:d≤η/4)
   {w:ℂ} (hw:w∈closedBall ((σ:ℂ)+I*t) (d/P^2)) :
   1-η/4≤w.re∧‖w‖+2≤3*(|t|+2):= by
 have hr:d/P^2≤d:= div_le_self hd (one_le_pow₀ hP)
 have hdist:‖w-((σ:ℂ)+I*t)‖≤d/P^2:= by simpa only [mem_closedBall,dist_eq_norm] using hw
 have hre:= re_le_norm (((σ:ℂ)+I*t)-w)
 simp only [sub_re,add_re,ofReal_re,mul_re,
   I_re,I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,norm_sub_rev] at hre
 have hnorm:= norm_add_le (w-((σ:ℂ)+I*t)) ((σ:ℂ)+I*t)
 rw [sub_add_cancel] at hnorm
 have hnz:= Complex.norm_le_abs_re_add_abs_im ((σ:ℂ)+I*t)
 simp only [add_re,add_im,ofReal_re,ofReal_im,
   mul_re,mul_im,I_re,I_im,zero_mul,mul_zero,
   one_mul,sub_self,zero_add,add_zero,abs_of_nonneg (by linarith only [hσ]:0≤σ)] at hnz
 constructor <;> linarith only [hσ,hdη,hr,hdist,hre,hσ2,hd1,hnorm,hnz,abs_nonneg t]
lemma Us (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0<ε:= by dsimp [ε]; positivity
 have hε1:ε≤1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0<4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ)≤(n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= QE hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Yi (by linarith only [hε]:0 < ε/2) (by linarith only [hε1]:ε/2 ≤ 1/2)
 let K:= K₀*3^ε
 have hK:0<K:= by dsimp [K]; positivity
 let d:= min (min (1/4) (ε/4)) (c/(2*K))
 have hd:0<d:= by dsimp [d]; positivity
 have hd1:d≤1/4:= (min_le_left _ _).trans (min_le_left _ _)
 have hdε:d≤ε/4:= (min_le_left _ _).trans (min_le_right _ _)
 have hKd:K*d≤c/2:= by
   have h:= min_le_right (min (1/4) (ε/4)) (c/(2*K))
   change d≤c/(2*K) at h
   have hh:= mulLeft_le h hK.le
   have he:K*(c/(2*K))=c/2:= by field_simp
   rwa [he] at hh
 let D:= (n.factorial:ℝ)*(32*K/c)/d^n
 have hD:0<D:= by dsimp [D]; positivity
 refine ⟨D,hD,?_⟩
 intro q _ χ hχp hχ σ t hσ hσ2
 let X:ℝ:= ((q:ℝ)+2)*(|t|+2)
 let P:ℝ:= X^ε
 have hX:1≤X:= by dsimp [X]; nlinarith only [cast_nonneg (α:=ℝ) q,abs_nonneg t]
 have hX0:0<X:= by linarith only [hX]
 have hP:1≤P:= one_le_rpow hX hε.le
 have hlow:c*1/P≤‖χ.LFunction (σ+I*t)‖:= by
   have h:= hl q χ hχp hχ σ t hσ hσ2
   change c*X^(-ε)≤_ at h
   simpa only [mul_one,rpow_neg hX0.le,div_eq_mul_inv] using h
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),‖deriv χ.LFunction w‖≤K*1*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith only [hre])
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2)≤3*X:= by
     dsimp [X]
     linarith only [mul_nonneg (show (0:ℝ)≤q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _≤K₀*((q+2)*(‖w‖+2))^ε:= h
     _≤K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _=K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= Vs n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _=>(differentiable_LFunction hχ).analyticAt w) hbound hlow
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
 change ‖iteratedDeriv n (JW χ.LFunction) (σ+I*t)‖≤D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0≤|t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
open Real
def JE:ℝ → ℂ:= (Set.Ioc 0 1).indicator (fun t=>1-(t:ℂ))
lemma Z5 {s:ℂ} (hs:0<s.re) :
   HasMellin JE s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith only [hs]:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ=>(Set.Ioc 0 1).indicator (fun _:ℝ=>(1:ℂ)) t-
     (Set.Ioc 0 1).indicator (fun t:ℝ=>(t:ℂ)^(1:ℂ)) t)=JE:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [JE,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma Uo {x:ℝ} (hx:0<x):JE x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_self,indicator_of_mem,sub_nonneg,sup_of_le_left,ofReal_sub,ofReal_one]
 · simp only [JE,Set.mem_Ioc,hx,hx1,and_false,not_false_eq_true,indicator_of_notMem,max_eq_right (by linarith only [hx1] : 1 - x ≤ (0 : ℝ)),ofReal_zero]
lemma Ye {x:ℝ} (hx:0<x):ContinuousAt JE x:= by
 have he:JE =ᶠ[𝓝 x] (fun x:ℝ=>((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact Uo hy
 exact ((continuous_ofReal.comp ((continuous_const.sub continuous_id).max continuous_const)).continuousAt).congr he.symm
lemma Xf {s:ℂ} (hs:1≤ s.re) :
   ‖1/(s*(s+1))‖≤2/(1+s.im^2):= by
 have ha:1≤‖s‖:= hs.trans (re_le_norm s)
 have hb:1≤‖s+1‖:= by have h:= re_le_norm (s+1); simp at h; linarith only [hs,h]
 have hai:|s.im|≤‖s‖:= abs_im_le_norm s
 have hbi:|s.im|≤‖s+1‖:= by simpa using abs_im_le_norm (s+1)
 have hp:1≤‖s‖*‖s+1‖:= one_le_mul_of_one_le_of_one_le ha hb
 have hpi:s.im^2≤‖s‖*‖s+1‖:= by simpa only [←sq,sq_abs] using mul_le_mul hai hbi (abs_nonneg _) (norm_nonneg _)
 rw [norm_div,norm_one,norm_mul]
 apply (div_le_div_iff₀ (by positivity:0<‖s‖*‖s+1‖) (by positivity:0<1+s.im^2)).mpr
 linarith only [hpi,hp]
lemma ZG {σ:ℝ} (hσ:1≤σ) :
   VerticalIntegrable (fun s:ℂ=>1/(s*(s+1))) σ:= by
 have hne (t:ℝ):(σ:ℂ)+(t:ℂ)*I≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hne1 (t:ℝ):(σ:ℂ)+(t:ℂ)*I+1≠0:= by
   intro h
   have:= congrArg Complex.re h
   simp at this
   linarith only [hσ,this]
 have hm:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))):= by
   apply Continuous.div continuous_const (by fun_prop)
   intro t
   exact mul_ne_zero (hne t) (hne1 t)
 apply (integrable_inv_one_add_sq.const_mul 2).mono' hm.aestronglyMeasurable
 filter_upwards [] with t
 have hb:= Xf (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma XG {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ=>1/(s*(s+1))) x=JE x:= by
 have hσ0:(0:ℝ)<σ:= by linarith only [hσ]
 have hm (t:ℝ):mellin JE (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (Z5 (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin JE) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact ZG hσ
 rw [←mellinInv_mellin_eq σ JE hx (Z5 (by simpa using hσ0)).1 hF
   (Ye hx)]
 simp only [mellinInv,hm]
lemma Qx (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith only [hn]
 obtain ⟨c,hc,hl⟩:= XJ hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= Xh hε hε1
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
 have hX:1 ≤ X:= by dsimp [X]; linarith only [abs_nonneg t]
 have hX0:0 < X:= by linarith only [hX]
 have hP:1 ≤ P:= one_le_rpow hX hε.le
 have hlow:c*(|t|+2)/P ≤ ‖Jd (1:Ja 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (Jd (1:Ja 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= VQ hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= Vs n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (WG (1:Ja 1)).analyticAt w) hbound hlow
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
 change ‖iteratedDeriv n (JW (Jd (1:Ja 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma Jay (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),
     χ.IsPrimitive → ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (JW (Jd χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= Us n
 obtain ⟨D₁,hD₁,h₁⟩:= Qx n
 refine ⟨max D₀ D₁,lt_of_lt_of_le hD₀ (le_max_left _ _),?_⟩
 intro q _ χ hχp σ t hσ hσ2
 have hq:1≤((q:ℝ)+2)^(1/2:ℝ):= one_le_rpow (by linarith only [cast_nonneg (α:=ℝ) q]) (by norm_num)
 by_cases hχ:χ=1
 · subst χ
   have hq1:q=1:= by simpa [DirichletCharacter.IsPrimitive,DirichletCharacter.conductor_one] using hχp.symm
   subst q
   have hq':1≤((1:ℝ)+2)^(1/2:ℝ):= by simpa only [cast_one] using hq
   have hb:= h₁ σ t hσ hσ2
   apply hb.trans
   have hc:D₁ ≤ max D₀ D₁*((1:ℝ)+2)^(1/2:ℝ):= by
     calc
       D₁ ≤ max D₀ D₁:= le_max_right _ _
       _ ≤ _:= le_mul_of_one_le_right (le_trans hD₀.le (le_max_left _ _)) hq'
   simpa only [cast_one] using mulRight_le hc (by positivity:0≤(|t|+2)^(-(3/2:ℝ)))
 · have hb:= h₀ q χ hχp hχ σ t hσ hσ2
   simp only [Jd,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma Yx {q:ℕ} [NeZero q] (χ:Ja q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (JW (Jd χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith only [hs,hh]
 exact (WF χ (YV χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open scoped FourierTransform
lemma Ud {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero=>simpa using h
 | succ n ih=>rw [iteratedDeriv_succ]; exact ih.deriv
lemma Ja9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ=>f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ=>(t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma Q9 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ,AnalyticAt ℂ f (z+a*t)) (n:ℕ) :
   iteratedDeriv n (fun t:ℝ=>f (z+a*t)) =
     fun t:ℝ=>a^n*iteratedDeriv n f (z+a*t):= by
 induction n with
 | zero=>ext t; simp
 | succ n ih =>
   rw [iteratedDeriv_succ,ih]
   funext t
   have ha:HasDerivAt (fun t:ℝ=>z+a*t) a t:= by
     convert (((hasDerivAt_id (t:ℂ)).const_mul a).const_add z).comp_ofReal using 1 <;> simp
   have hd:= ((Ud (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def ZM (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma Wo:Integrable ZM:= by
 change Integrable (fun t:ℝ=>(1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ)<3/2))
lemma Wb {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t):Integrable g:= by
 exact (Wo.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma UP {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t,‖g t‖≤M*ZM t) :
   ∫ t,‖g t‖≤M*(∫ t,ZM t):= by
 rw [←integral_const_mul]
 exact integral_mono (Wb hg hb).norm
   (Wo.const_mul M) hb
lemma JbA {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
   (hi:∀ n:ℕ,Integrable (iteratedDeriv n g)) (n:ℕ) {M u:ℝ}
   (hb:(∫ t,‖iteratedDeriv n g t‖)≤M) (hu:0 < |u|) :
   ‖𝓕⁻ g u‖≤M/|u|^n:= by
 have he:= congrFun (Real.fourier_iteratedDeriv (N:=⊤) (hg.of_le le_top) (fun n _=>hi n) (n:=n) (by simp)) (-u)
 have hn:= VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume
   (innerₗ ℝ) (iteratedDeriv n g) (-u)
 change ‖𝓕 (iteratedDeriv n g) (-u)‖≤_ at hn
 have hn':= hn.trans hb
 rw [he,norm_smul,norm_pow] at hn'
 have hc:‖(2:ℂ)*Real.pi*I*(-u)‖=2*Real.pi*|u|:= by simp [norm_real,norm_eq_absR,abs_of_pos pi_pos]
 simp only [Complex.ofReal_neg] at hn'
 rw [hc] at hn'
 rw [Real.fourierInv_eq_fourier_neg]
 apply (le_div_iff₀ (pow_pos hu n)).mpr
 have hπ:(1:ℝ)≤2*Real.pi:= by linarith only [Real.pi_gt_three]
 have hpow:|u|^n≤(2*Real.pi*|u|)^n:= by
   gcongr
   exact le_mul_of_one_le_left hu.le hπ
 linarith only [hn',mulRight_le hpow (norm_nonneg (𝓕 g (-u)))]
lemma JaF (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s=>a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma Jad {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s=>LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp only [mellinInv,one_div,mul_inv_rev,neg_add_rev,hn,LSeries.term_zero,zero_div,smul_eq_mul,mul_zero,integral_zero,smul_zero,↓reduceIte]
 rw [if_neg hn]
 have hi:= XG hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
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
lemma YD {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma V1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   (∀ n:ℕ,Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))) ∧
   Summable (fun n:ℕ=>∫ t:ℝ,‖(y:ℂ)^(-((σ:ℂ)+t*I))*
       (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
 have hc (n:ℕ):Continuous (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))):= by
   have hz (t:ℝ):(σ:ℂ)+t*I≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hz1 (t:ℝ):(σ:ℂ)+t*I+1≠0:= by
     intro hh; have:= congrArg Complex.re hh; simp at this; linarith only [hσ,this]
   have hd:Continuous (fun t:ℝ=>((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)):= by fun_prop
   have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
   apply (he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))).mul
   apply Continuous.div _ hd (fun t=>mul_ne_zero (hz t) (hz1 t))
   by_cases hn:n=0
   · simpa [hn] using (continuous_const:Continuous (fun _t:ℝ=>(0:ℂ)))
   · simp only [LSeries.term_of_ne_zero hn]
     apply continuous_const.div
     · exact (show Continuous (fun t:ℝ=>(σ:ℂ)+t*I) by fun_prop).const_cpow
         (.inl (cast_ne_zero.mpr hn))
     · intro t; exact Complex.cpow_ne_zero_iff.mpr (.inl (cast_ne_zero.mpr hn))
 have hnorm (n:ℕ):Integrable (fun t:ℝ=>‖(y:ℂ)^(-((σ:ℂ)+t*I))*
     (LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖):= by
   simp_rw [YD hy]
   exact (ZG hσ).norm.const_mul _
 refine ⟨fun n=>(integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n),?_⟩
 simp_rw [YD hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma Q1 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= V1 hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact Jad hσ hy a n
def YR (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,a n*(1-(n:ℂ)/(x:ℂ))
lemma Jat {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ,if n=0 then 0 else a n*JE ((n:ℝ)*(1/x)))=YR a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),JE,
     Set.indicator_of_mem (show (n:ℝ)*(1/x)∈Set.Ioc (0:ℝ) 1 from ⟨hm0,hm1⟩)]
   push_cast
   ring
 · intro n hn
   by_cases hn0:n=0
   · simp [hn0]
   have hnx:x<(n:ℝ):= by
     have hnot:¬n≤⌊x⌋₊:= by intro h; exact hn (memIocF.mpr ⟨pos_of_ne_zeroN hn0,h⟩)
     exact lt_of_not_ge (fun h=>hnot ((le_floor_iff hx.le).mpr h))
   have hm1:¬(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact not_le.mpr ((lt_div_iff₀ hx).mpr (by simpa using hnx))
   rw [if_neg hn0,JE,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h=>hm1 h.2),mul_zero]
lemma JaV {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s=>LSeries a s/(s*(s+1))) (1/x)=YR a x:= by
 rw [Q1 hσ (one_div_pos.mpr hx) a ha,Jat hx]
def Zs (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*JE y-JE y)
lemma Wc {s:ℂ} (hs:1<s.re) :
   HasMellin Zs s (1/((s-1)*s*(s+1))):= by
 have h₀:= Z5 (s:=s) (by linarith only [hs])
 have h₁:= Z5 (s:=s+(-1)) (by simp; linarith only [hs])
 have hshift:MellinConvergent (fun t:ℝ=>(t:ℂ)^(-1:ℂ)•JE t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul JE s (-1)
 have hh:= hasMellin_sub hshift h₀.1
 rw [hm,h₁.2,h₀.2] at hh
 have hhalf:= hasMellin_const_smul hh.1 (1/2:ℂ)
 rw [hh.2] at hhalf
 have he:(1/2:ℂ)•(1/((s+-1)*(s+-1+1))-1/(s*(s+1)))=
     1/((s-1)*s*(s+1)):= by
   have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
   have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
   rw [show s+-1+1=s by ring,←sub_eq_add_neg]
   simp only [smul_eq_mul]
   field_simp [hs0,hs1,hs2]
   ring
 rw [he] at hhalf
 change HasMellin (fun t:ℝ=>(1/2:ℂ)*((t:ℂ)^(-1:ℂ)*JE t-JE t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma V6 {y:ℝ} (hy:0<y) :
   ContinuousAt Zs y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (Ye hy)
 apply ContinuousAt.mul _ (Ye hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ=>(t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma YE {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ=>1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
     · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
   · intro h; have:= congrArg Complex.re h; simp at this; linarith only [hσ,this]
 have hc:Continuous (fun t:ℝ=>1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((ZG hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1≤‖(σ:ℂ)+t*I-1‖:= by simpa only [tsub_le_iff_right,sub_re,add_re,ofReal_re,mul_re,I_re,mul_zero,ofReal_im,I_im,mul_one,sub_self,add_zero,one_re] using re_le_norm ((σ : ℂ) + t * I - 1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith only [hσ]) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖≤1/(σ-1):= one_div_le_one_div_of_le (by linarith only [hσ]) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma JaC {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ=>1/((s-1)*s*(s+1))) y=Zs y:= by
 have hm (t:ℝ):mellin Zs (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (Wc (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin Zs) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact YE hσ
 rw [←mellinInv_mellin_eq σ Zs hy
   (Wc (by simpa using hσ)).1 hf (V6 hy)]
 simp only [mellinInv,hm]
lemma JaD {x:ℝ} (hx:1≤x) :
   Zs (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith only [hx]
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [Zs,Uo hy,max_eq_left (by linarith only [hy1]:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma Vr {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) :
   Integrable (fun t:ℝ=>(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)):= by
 have he:Continuous (fun t:ℝ=>-((σ:ℂ)+t*I)):= by fun_prop
 have hc:= he.const_cpow (.inl (ofReal_ne_zero.mpr hy.ne'))
 apply (hf.norm.const_mul (y^(-σ))).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
 filter_upwards [] with t
 change ‖(y:ℂ)^(-((σ:ℂ)+t*I))*f ((σ:ℂ)+t*I)‖≤y^(-σ)*‖f ((σ:ℂ)+t*I)‖
 simp only [norm_mul,norm_cpow_eq_rpow_re_of_pos hy,neg_re,
   add_re,ofReal_re,mul_re,ofReal_im,I_re,I_im,
   mul_zero,zero_mul,sub_self,add_zero,le_refl]
lemma Wt {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s=>f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (Vr hy hf) (Vr hy hg),mul_add]
def Zb {q:ℕ} [NeZero q] (χ:Ja q)
   (σ t:ℝ):ℂ:= JW (Jd χ) (σ+2*π*t*I)
lemma Y9 {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (Zb χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 convert Ja9 h using 1
 ext t
 dsimp [Zb]
 congr 1
 ring
lemma Vt {q:ℕ} [NeZero q] (χ:Ja q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (Zb χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (JW (Jd χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (JW (Jd χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply Yx
   simpa using hσ
 have he:Zb χ σ=(fun t:ℝ => JW (Jd χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [Zb]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (Q9 h n) t
lemma WP (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ t:ℝ,1≤σ → σ≤2 →
       ‖iteratedDeriv n (Zb χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*ZM t:= by
 obtain ⟨D,hD,hb⟩:= Jay n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [Vt χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ))≤ZM t:= by
   dsimp [ZM]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith only [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _≤(2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*ZM t):= by gcongr
   _=_:= by ring
lemma YM {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (Zb χ σ)):= by
 obtain ⟨D,hD,hb⟩:= WP n
 exact Wb
   ((Y9 χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma QG (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (JW (Jd χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= WP n
 let J:ℝ:= ∫ t,ZM t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hi:= YM χ hp hσ hσ2
 have hg:= Y9 χ hσ
 have hb':(∫ t,‖iteratedDeriv n (Zb χ σ) t‖)≤D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   UP (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= JbA hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (Zb χ σ) (realLog x)‖≤_
 rw [one_div,Real.inv_rpow hx0.le,←rpow_neg hx0.le,neg_neg]
 have hJ:J≤|J|+1:= by linarith only [le_abs_self J]
 have hfac:0≤ D*((q:ℝ)+2)^(1/2:ℝ):= by positivity
 calc
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*J/|realLog x|^n):= mulLeft_le hf (by positivity)
   _≤x^σ*(D*((q:ℝ)+2)^(1/2:ℝ)*(|J|+1)/(realLog x)^n):= by
     rw [abs_of_pos hlog]
     gcongr
   _=_:= by ring
def J4 {q:ℕ} (χ:Ja q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def Zk {q:ℕ} (χ:Ja q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma QO {q:ℕ} (χ:Ja q):‖Zk χ‖≤1:= by
 unfold Zk
 split_ifs <;> norm_num
lemma Jbw {q:ℕ} (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (J4 χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma Jav {q:ℕ} [NeZero q] (χ:Ja q) (n:ℕ) :
   ‖J4 χ n‖≤realLog n:= by
 rw [J4,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma Jau {q:ℕ} [NeZero q] (χ:Ja q) {s:ℂ} (hs:1<s.re) :
   LSeries (J4 χ) s/(s*(s+1))=
     JW (Jd χ) s+Zk χ*(1/((s-1)*s*(s+1))):= by
 have he:= V5 χ hs
 change Zm χ s=LSeries (J4 χ) s-_ at he
 have hlog:JW (Jd χ) s=Zm χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith only [hs,this]
 rw [hlog,he,Zk]
 split_ifs <;> field_simp <;> ring
lemma Uu {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (JW (Jd χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (YM χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ=>Zb χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ=>JW (Jd χ) (σ+t*I)):= by
   ext t
   dsimp [Zb]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma X8 {q:ℕ} [NeZero q] (χ:Ja q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (JW (Jd χ)) (1/x)=
     YR (J4 χ) x-Zk χ*Zs (1/x):= by
 have he:YR (J4 χ) x=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*Zs (1/x):= by
   rw [←JaV hσ.le hx _ (Jbw χ (by simpa using hσ))]
   calc
     _=mellinInv σ (fun s=>JW (Jd χ) s+
         Zk χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [Jau χ (by simpa using hσ)]
     _=mellinInv σ (JW (Jd χ)) (1/x)+
         mellinInv σ (fun s=>Zk χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       Wt (one_div_pos.mpr hx)
         (Uu χ hp hσ.le hσ2) ((YE hσ).const_mul _)
     _=_:= by rw [JaF,JaC hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma Xi (n:ℕ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ σ x:ℝ,1<σ → σ≤2 → 1<x →
       ‖YR (J4 χ) x-Zk χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= QG n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= X8 χ hp hσ hσ2 (by linarith only [hx]:0<x)
 rw [JaD hx.le] at he
 have he':YR (J4 χ) x-Zk χ*(x:ℂ)/2=
     mellinInv σ (JW (Jd χ)) (1/x)+Zk χ*((-1+1/(2*x):ℝ):ℂ):= by
   push_cast at he ⊢
   linear_combination -he
 rw [he']
 apply (norm_add_le _ _).trans
 apply add_le_add (hb q χ hp σ x hσ.le hσ2 hx)
 rw [norm_mul,norm_real,norm_eq_absR]
 have ht:|-1+1/(2*x)|≤1:= by
   rw [abs_le]
   have hx0:0<x:= by linarith only [hx]
   have ht0:0≤1/(2*x):= by positivity
   have ht1:1/(2*x)≤1:= (div_le_one (by positivity)).mpr (by linarith only [hx])
   constructor <;> linarith only [ht0,ht1]
 exact (mul_le_mul (QO χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
def ZF (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n
lemma Xu {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   ZF a (x+h)-ZF a x=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n:= by
 classical
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have he:IocF 0 ⌊x+h⌋₊=IocF 0 ⌊x⌋₊∪IocF ⌊x⌋₊ ⌊x+h⌋₊:= by
   ext n
   simp only [memIocF,mem_unionF]
   omega
 have hd:Disjoint (IocF 0 ⌊x⌋₊) (IocF ⌊x⌋₊ ⌊x+h⌋₊):= by
   rw [disjoint_leftF]
   intro n h₁ h₂
   simp only [memIocF] at h₁ h₂
   omega
 unfold ZF
 rw [he,sum_union hd]
 have hs:(∑ n∈IocF 0 ⌊x⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n)=
     (h:ℂ)*(∑ n∈IocF 0 ⌊x⌋₊,a n)+
     ∑ n∈IocF 0 ⌊x⌋₊,((x-(n:ℝ):ℝ):ℂ)*a n:= by
   rw [mul_sum,←sum_add_distrib]
   apply sum_congr rfl
   intro n _
   push_cast
   ring
 rw [hs]
 ring
lemma Xt {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
   (a:ℕ → ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n‖≤(h+1)*(h*L):= by
 have hfloor:⌊x⌋₊≤⌊x+h⌋₊:= floor_mono (by linarith only [hh])
 have hn (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     0≤x+h-(n:ℝ)∧x+h-(n:ℝ)≤h:= by
   obtain ⟨h₁,h₂⟩:= memIocF.mp hn
   have hlo:x<(n:ℝ):= by
     have hn':(⌊x⌋₊:ℝ)+1≤n:= by exact_mod_cast h₁
     linarith only [hn',lt_floor_add_one x]
   have hup:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hx,hh])).mp h₂
   constructor <;> linarith only [hup,hlo]
 have hc:((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)≤h+1:= by
   rw [Nat.card_Ioc,cast_subN hfloor]
   have hlo:= lt_floor_add_one x
   have hup:= floor_le (by linarith only [hh,hx]:0≤x+h)
   linarith only [hlo,hup]
 calc
   _≤∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖((x+h-(n:ℝ):ℝ):ℂ)*a n‖:= norm_sum_le _ _
   _≤∑ _n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,h*L:= by
     apply sum_le_sum
     intro n hn'
     rw [norm_mul,norm_real,norm_eq_absR,abs_of_nonneg (hn n hn').1]
     exact mul_le_mul (hn n hn').2 (ha n hn') (norm_nonneg _) hh
   _=((IocF ⌊x⌋₊ ⌊x+h⌋₊).card:ℝ)*(h*L):= by simp only [sum_const,Nat.card_Ioc,nsmul_eq_mul]
   _≤_:= mulRight_le hc (mul_nonneg hh hL)
lemma Ja0 {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖ZF a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖ZF a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊,((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= ZF a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= Xu (x:=x) hh.le a
   change ZF a (x+h)-ZF a x=_+T at hd
   dsimp [E]
   push_cast
   linear_combination -hd
 have hn:h*‖(∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ)‖ ≤
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
   calc
     _=‖(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊,a n)-δ*(x:ℂ))‖:= by rw [norm_mul,norm_real,norm_eq_absR,abs_of_pos hh]
     _=‖(E (x+h)-E x)-T+δ*(h:ℂ)^2/2‖:= congrArg norm he
     _≤‖E (x+h)-E x‖+‖T‖+‖δ*(h:ℂ)^2/2‖ :=
       (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
     _≤(‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by
       have hT:‖T‖≤(h+1)*(h*L):= Xt hx hh.le hL a ha
       have hδ:‖δ*(h:ℂ)^2/2‖=‖δ‖*h^2/2:= by simp [norm_pow,norm_real,norm_eq_absR,abs_of_pos hh]
       rw [hδ]
       exact add_le_add (add_le_add (norm_sub_le _ _) hT) le_rfl
 have hd:h*((‖E (x+h)‖+‖E x‖)/h+(h+1)*L+‖δ‖*h/2)=
     (‖E (x+h)‖+‖E x‖)+((h+1)*(h*L))+‖δ‖*h^2/2:= by field_simp
 dsimp [E] at hn hd
 apply (mul_le_mul_iff_left₀ hh).mp
 rw [mul_comm _ h,mul_comm _ h,hd]
 exact hn
lemma UC (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   ZF a x=(x:ℂ)*YR a x:= by
 unfold ZF YR
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma X3 {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith only [hx]
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma XK (a:ℝ) :
   ∃ D:ℝ,0<D∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,1<x → 1≤realLog x →
       ‖ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= Xi ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith only [hx]
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith only [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith only [this]
 have he:ZF (J4 χ) x-Zk χ*(x:ℂ)^2/2=
     (x:ℂ)*(YR (J4 χ) x-Zk χ*(x:ℂ)/2):= by
   rw [UC _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _≤x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _=D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [X3 hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _≤_:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
     gcongr
open scoped Classical in
lemma Qy (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ,0<M∧∀ (q:ℕ) [NeZero q] (χ:Ja q),χ.IsPrimitive →
     ∀ x:ℝ,2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= XK (B+2*A+2)
 refine ⟨15*D+8,by positivity,?_⟩
 intro q _ χ hp x hx hL hpower hq
 let L:= realLog x
 let K:= A+2
 let a:= B+2*A+2
 let Q:= ((q:ℝ)+2)^(1/2:ℝ)
 let h:= x/L^K
 have hx0:0<x:= by linarith only [hx]
 have hx1:1<x:= by linarith only [hx]
 have hL0:0<L:= lt_of_lt_of_le zero_lt_one hL
 have hK:0<K:= by dsimp [K]; linarith only [hA]
 have ha:0<a:= by dsimp [a]; linarith only [hA,hB]
 have hpK:0<L^K:= rpow_pos_of_pos hL0 _
 have hh0:0<h:= div_pos hx0 hpK
 have hK1:1≤L^K:= one_le_rpow hL hK.le
 have hhx:h≤x:= (div_le_self hx0.le hK1)
 have hKh:L^K≤x:= by
   apply (rpow_le_rpow_of_exponent_le hL (show K≤2*A+2 by dsimp [K]; linarith only [hA])).trans
   exact hpower
 have hh1:1≤h:= (le_div_iff₀ hpK).mpr (by simpa using hKh)
 have hyx:x≤x+h:= by linarith only [hh1]
 have hy:1<x+h:= by linarith only [hhx,hh1]
 have hy2:x+h≤2*x:= by linarith only [hhx]
 have hLy:L≤realLog (x+h):= log_le_log hx0 hyx
 have hLy1:1≤realLog (x+h):= hL.trans hLy
 have hLy2:realLog (x+h)≤2*L:= by
   calc
     _≤realLog (x^2):= log_le_log (by linarith only [hy]) (by nlinarith only [hx,hy2])
     _=_:= by rw [log_powR]; rfl
 have hQ0:0≤Q:= by dsimp [Q]; positivity
 have hQ:Q≤3*L^B:= by
   have hq2:1≤(q:ℝ)+2:= by have:= cast_nonneg (α:=ℝ) q; linarith only []
   have hqpow:Q≤(q:ℝ)+2:= by
     simpa only [rpow_one] using
       rpow_le_rpow_of_exponent_le hq2 (show (1/2:ℝ)≤1 by norm_num)
   have hLB:1≤L^B:= one_le_rpow hL hB.le
   linarith only [hq,hqpow,hLB]
 let E (y:ℝ):= ‖ZF (J4 χ) y-Zk χ*(y:ℂ)^2/2‖
 have hEx:E x≤D*Q*x^2*L^(-a)+x:= hb q χ hp x hx1 hL
 have hEy:E (x+h)≤4*D*Q*x^2*L^(-a)+2*x:= by
   calc
     _≤D*Q*(x+h)^2*(realLog (x+h))^(-a)+(x+h):= hb q χ hp (x+h) hy hLy1
     _≤D*Q*(2*x)^2*L^(-a)+2*x:= by
       apply add_le_add _ hy2
       apply mul_le_mul _ (rpow_le_rpow_of_nonpos hL0 hLy (neg_nonpos.mpr ha.le)) (by positivity) (by positivity)
       gcongr
     _=_:= by ring
 have hcoeff (n:ℕ) (hn:n∈IocF ⌊x⌋₊ ⌊x+h⌋₊) :
     ‖J4 χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith only [hy]:0≤x+h)).mp (memIocF.mp hn).2
   exact (Jav χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:Jh x χ=
     (∑ n∈IocF 0 ⌊x⌋₊,J4 χ n)-Zk χ*(x:ℂ):= by
   classical
   simp only [Jh,Zf,J4,Zk]
   split_ifs <;> simp
 rw [heq]
 have hu:= Ja0 hx0.le hh0 (show 0≤2*L by positivity)
   (J4 χ) (Zk χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2 at hu
 have hδ:‖Zk χ‖*h/2≤h:= by
   have:= mulRight_le (QO χ) hh0.le
   linarith only [hyx,this]
 have htail:(h+1)*(2*L)≤4*h*L:= by nlinarith only [hh1,hLy1,hLy2]
 have herr:(E (x+h)+E x)/h≤15*D*x*L^(-A)+3*x*L^(-A):= by
   calc
     _≤(5*D*Q*x^2*L^(-a)+3*x)/h:= by
       apply divRight_le _ hh0.le
       linarith only [hEx,hEy]
     _≤(5*D*(3*L^B)*x^2*L^(-a)+3*x)/h:= by gcongr
     _=(15*D*L^B*x^2*L^(-a)+3*x)/h:= by ring
     _=15*D*x*L^(-A)+3*L^K:= by
       dsimp [h]
       rw [div_eq_mul_inv,inv_div]
       have hr:L^B*L^(-a)*L^K=L^(-A):= by
         rw [←rpow_add hL0,←rpow_add hL0]
         congr 1
         dsimp [a,K]
         ring
       field_simp
       linear_combination 15*D*x*hr
     _≤_:= by
       have ht:L^K≤x*L^(-A):= by
         calc
           _=L^(2*A+2)*L^(-A):= by rw [←rpow_add hL0]; congr 1; dsimp [K]; ring
           _≤_:= mulRight_le hpower (by positivity)
       linarith only [ht]
 have hsmall:h≤x*L^(-A):= by
   dsimp [h]
   rw [div_eq_mul_inv,←rpow_neg hL0.le]
   exact mulLeft_le
     (rpow_le_rpow_of_exponent_le hL (show -K≤-A by dsimp [K]; linarith only [])) hx0.le
 have htail':4*h*L≤4*x*L^(-A):= by
   calc
     _=4*x*L^(1-K):= by
       dsimp [h]
       rw [div_eq_mul_inv,Real.rpow_sub hL0,rpow_one]
       ring
     _≤_:= mulLeft_le
       (rpow_le_rpow_of_exponent_le hL (show 1-K≤-A by dsimp [K]; linarith only [])) (by positivity)
 calc
   _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖Zk χ‖*h/2:= hu
   _≤(15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _=_:= by ring
lemma Jb2:Jaq:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= Qy A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop,2≤x∧1≤realLog x∧(realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     YO (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith only [this],?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma bombieriVinogradov:Wr :=
 Wy Jb2
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster
lemma Jcn {x:ℝ} (hx:2≤x) {q c:ℕ} (hc:c<q)
   (hcop:c.Coprime q) :
   |(∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c),realLog p) -
       x/q.totient|≤(Jr x q:ℝ)+2*√x*realLog x:= by
 classical
 let s:= (Ioc 0 ⌊x⌋₊).filter (fun n=>n%q=c)
 let P:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=c)
 have hP:s.filter Nat.Prime=P:= by
   ext n
   simp only [s,P,mem_filter,mem_Ioc,mem_range]
   constructor
   · rintro ⟨⟨⟨_,hb⟩,hm⟩,hp⟩
     exact ⟨by omega,hp,hm⟩
   · rintro ⟨hb,hp,hm⟩
     exact ⟨⟨⟨hp.pos,by omega⟩,hm⟩,hp⟩
 have hsum:∑ n∈s.filter Nat.Prime,mangoldt n =
     ∑ p∈P,realLog p:= by
   apply sum_congr hP
   intro p hp
   exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2.1
 let D:= ∑ n∈s.filter (fun n=>¬ n.Prime),mangoldt n
 have hD:D≤2*√x*realLog x:= by
   refine le_trans ?_ (Chebyshev.psi_sub_theta_le (x:= x) (by linarith only [hx]))
   rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
   exact sum_le_sum_of_subset_of_nonneg
     (fun n hn=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hn).1).1,(mem_filter.mp hn).2⟩)
     (fun n _ _=>vonMangoldt_nonneg)
 have hD0:0≤D:= sum_nonneg fun n _=>vonMangoldt_nonneg
 have hsplit:(∑ p∈P,realLog p)+D =
     Zd mangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|Zd mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (Jr x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r=>if Nat.Coprime r q then
     NNReal.mk |Zd mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop,NNReal.coe_mk,Jr] using NNReal.coe_le_coe.mpr h
 change |(∑ p∈P,realLog p)-x/q.totient|≤_
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1,hsup.2,hsplit,hD,hD0]
end PrimeCluster
namespace PrimeCluster
lemma Jb9 {X A B:ℝ} (hX:3≤X) (hA:0<A) (hB:0≤B) :
   ∃ C:ℝ,0≤C∧∀ x:ℝ,2≤x → x≤X → ∀ a:ℕ→ℕ,
     (∑ q∈Icc 1 ⌊sqrt x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/(totient q:ℝ)|)≤C*x/(log x)^A:= by
 let K:= ⌊sqrt X/(log 2)^B⌋₊
 let T:= ((⌊X⌋₊:ℝ)+1)*X+X
 have Xp:0<X:= by linarith only [hX]
 have l2:0<log 2:= log_pos (by norm_num)
 have lX:0<log X:= log_pos (by linarith only [hX])
 have T0:0≤T:= by dsimp [T]; positivity
 refine ⟨K*T*(log X)^A,by positivity,?_⟩
 intro x hx hxX a
 have xp:0<x:= by linarith only [hx]
 have lx:0<log x:= log_pos (by linarith only [hx])
 have lp:= rpow_pos_of_pos lx A
 let Q:= ⌊sqrt x/(log x)^B⌋₊
 have qK:Q≤K:= floor_mono (div_le_div₀ (sqrt_nonneg _)
   (sqrt_le_sqrt hxX) (rpow_pos_of_pos l2 B)
   (rpow_le_rpow l2.le (log_le_log (by norm_num) hx) hB))
 have count (q:ℕ):((range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)).card≤⌊X⌋₊+1 :=
   (card_filter_le _ _).trans (by simpa only [card_range,add_le_add_iff_right] using add_le_add_rightN (floor_mono hxX) 1)
 have each (q:ℕ) (hq:q∈Icc 1 Q) :
     |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
       log p-x/(totient q:ℝ)|≤T:= by
   let S:= (range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q)
   have su:(∑ p∈S,log p)≤((⌊X⌋₊:ℝ)+1)*X:= by
     calc _≤∑ p∈S,X:= by
            apply sum_le_sum; intro p hp
            have pp:= (mem_filter.mp hp).2.1
            have pn:= mem_range.mp (mem_filter.mp hp).1
            have le:(p:ℝ)≤x:= (show (p:ℝ)≤⌊x⌋₊ by exact_mod_cast (show p≤⌊x⌋₊ by omega)).trans (floor_le xp.le)
            exact (log_le_self (by exact_mod_cast pp.pos.le)).trans (le.trans hxX)
          _≤_:= by
            rw [sum_const,nsmul_eq_mul]
            exact mulRight_le (by exact_mod_cast count q) Xp.le
   have sl:0≤∑ p∈S,log p:= sum_nonneg (fun p hp =>
     log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le))
   have tq:1≤(totient q:ℝ):= by exact_mod_cast totient_pos.mpr (mem_Icc.mp hq).1
   have dv:= div_le_self xp.le tq
   change |(∑ p∈S,log p)-x/(totient q:ℝ)|≤T
   dsimp only [T]
   rw [abs_le]
   constructor <;> linarith only [hxX,sl,dv,xp,su,div_nonneg xp.le (by positivity:(0:ℝ)≤totient q),
     mul_nonneg (by positivity:0≤(⌊X⌋₊:ℝ)+1) Xp.le]
 have est:(∑ q∈Icc 1 Q,|∑ p∈(range (⌊x⌋₊+1)).filter
     (fun p=>p.Prime∧p%q=a q%q),log p-x/(totient q:ℝ)|)≤K*T:= by
   calc _≤∑ _q∈Icc 1 Q,T:= sum_le_sum each
        _≤_:= by simp only [sum_const,nsmul_eq_mul,Nat.card_Icc,add_sub_cancelN]; gcongr
 apply (le_div_iff₀ lp).mpr
 calc _≤K*T*(log X)^A:= mul_le_mul est (rpow_le_rpow lx.le (log_le_log xp hxX) hA.le) lp.le (by positivity)
      _≤_:= le_mul_of_one_le_right (by positivity) (by linarith only [hx])
end PrimeCluster
namespace PrimeCluster
lemma primeBV (hbv:Wr) :
   ∀ A:ℝ,0<A → ∃ B C:ℝ,∀ x:ℝ,2≤x → ∀ a:ℕ → ℕ,
     (∀ q,(a q).Coprime q) →
     (∑ q∈Icc 1 ⌊√x/(log x)^B⌋₊,
       |∑ p∈(range (⌊x⌋₊+1)).filter (fun p=>p.Prime∧p%q=a q%q),
         log p-x/q.totient|)≤C*x/(log x)^A:= by
 intro A hA
 obtain ⟨b,hb,M,hM,X,_,h⟩:= hbv A hA
 let B:= max b (A+1)
 let T:= max (max X (exp 1)) 3
 have hT:3≤T:= le_max_right _ _
 obtain ⟨D,hD,small⟩:= Jb9 hT hA (le_trans hb.le (le_max_left _ (A+1)))
 refine ⟨B,max D (M+2),?_⟩
 intro x hx a ha
 have hx0:0<x:= by linarith only [hx]
 have hl:0<log x:= log_pos (by linarith only [hx])
 by_cases hxT:x≤T
 · exact (small x hx hxT a).trans (by gcongr; exact le_max_left _ _)
 have hXT:X≤T:= (le_max_left _ _).trans (le_max_left _ _)
 have heT:exp 1≤T:= (le_max_right _ _).trans (le_max_left _ _)
 have hl1:1≤log x:= (le_log_iff_exp_le hx0).mpr (heT.trans (le_of_not_ge hxT))
 let Q:= ⌊√x/log x^B⌋₊
 have hQB:(Q:ℝ)≤√x/log x^B:= floor_le (by positivity)
 have hB:log x^b≤log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_left _ _)
 have hBA:log x^(A+1)≤log x^B:= rpow_le_rpow_of_exponent_le hl1 (le_max_right _ _)
 have hQ:Q≤⌊x^(1/2:ℝ)*log x^(-b)⌋₊:= by
   rw [← sqrt_eq_rpow,rpow_neg hl.le,← div_eq_mul_inv]
   exact floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB)
 have herr:= h x (hXT.trans (le_of_not_ge hxT))
 conv_rhs at herr=>rw [rpow_neg hl.le,← div_eq_mul_inv]
 have hmain:(∑ q∈Icc 1 Q,(Jr x q:ℝ))≤M*x/log x^A:= by
   refine le_trans ?_ herr
   exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ) (fun _ _ _=>NNReal.coe_nonneg _)
 have hQ':(Q:ℝ)*(log x^A*log x)≤√x:= by
   have hq:= (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
   rw [rpow_add hl,rpow_one] at hBA
   exact (mulLeft_le hBA (cast_nonneg _)).trans hq
 have hprimepow:(Q:ℝ)*(2*√x*log x)≤2*x/log x^A:= by
   apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
   linarith only [mulRight_le hQ' (sqrt_nonneg x),sq_sqrt hx0.le]
 calc
   _≤∑ q∈Icc 1 Q,((Jr x q:ℝ)+2*√x*log x):= by
     apply sum_le_sum
     intro q hq
     exact Jcn hx (mod_ltN _ (mem_Icc.mp hq).1) (by simpa using ha q)
   _=(∑ q∈Icc 1 Q,(Jr x q:ℝ))+Q*(2*√x*log x):= by simp [sum_add_distrib]
   _≤M*x/log x^A+2*x/log x^A:= add_le_add hmain hprimepow
   _≤_:= by rw [← add_div,← add_mul]; gcongr; exact le_max_right _ _
end PrimeCluster
namespace M511
-- Counting and Chebyshev sums over the primes p ≤ n with d ∣ p + 2.
noncomputable def cnt (d n : ℕ) : ℝ := (((Finset.range (n + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)
noncomputable def th (d n : ℕ) : ℝ := ∑ p ∈ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2), Real.log p

lemma pc (x : ℕ) : (Nat.primeCounting x : ℝ) = cnt 1 x := by
  simp [cnt, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

lemma inc (d n : ℕ) (hn : 1 ≤ n) :
    cnt d (n + 1) - cnt d n = (th d (n + 1) - th d n) / Real.log ((n + 1 : ℕ) : ℝ) := by
  have hl : Real.log ((n : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
  have hm : n + 1 ∉ (Finset.range (n + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2) := by simp
  unfold cnt th
  rw [Finset.range_add_one (n := n + 1), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem hm, Finset.sum_insert hm]
    push_cast
    rw [add_sub_cancel_left, add_sub_cancel_right, div_self hl]
  · simp

lemma cnt_le (d n : ℕ) (_ : 0 < d) : cnt d n ≤ ((n : ℝ) + 2) * (d : ℝ)⁻¹ := by
  have h : ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card ≤ (n + 2) / d := by
    rw [← Nat.card_multiples (n + 2) d, ← Finset.card_image_of_injective _ (add_left_injective 1)]
    refine Finset.card_le_card fun y hy => ?_
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2.2⟩
  have h2 : (((n + 2) / d : ℕ) : ℝ) ≤ ((n + 2 : ℕ) : ℝ) / (d : ℝ) := Nat.cast_div_le
  push_cast at h2
  unfold cnt
  rw [← div_eq_mul_inv]
  exact le_trans (by exact_mod_cast h) h2

lemma th_le (d n : ℕ) : th d n ≤ Real.log n * cnt d n := by
  unfold th cnt
  rw [← nsmul_eq_mul', ← Finset.sum_const]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [Finset.mem_filter, Finset.mem_range] at hp
  exact Real.log_le_log (by exact_mod_cast hp.2.1.pos) (by exact_mod_cast (by omega : p ≤ n))

lemma harm (S : Finset ℕ) (x : ℕ) (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ x) :
    ∑ d ∈ S, ((d : ℝ))⁻¹ ≤ 1 + Real.log x := by
  refine le_trans ?_ (harmonic_le_one_add_log x)
  rw [harmonic_eq_sum_Icc]
  push_cast
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => Finset.mem_Icc.2 (hS d hd))
    (fun _ _ _ => by positivity)

-- Abel's inequality, summed over a finite family.
lemma abel (S : Finset ℕ) (W C : ℕ → ℕ → ℝ) (f : ℕ → ℝ) (T : ℕ) (U : ℝ)
    (hf : ∀ n, T ≤ n → 0 ≤ f (n + 1) ∧ f (n + 1) ≤ f n)
    (hW : ∀ d, W d T = 0) (hC : ∀ d, C d T = 0)
    (hs : ∀ d n, T ≤ n → W d (n + 1) - W d n = f (n + 1) * (C d (n + 1) - C d n))
    (x : ℕ) (hx : T ≤ x) (hU : ∀ n, T ≤ n → n ≤ x → ∑ d ∈ S, |C d n| ≤ U) :
    ∑ d ∈ S, |W d x| ≤ U * f T := by
  have key : ∀ n, T ≤ n → n ≤ x → ∑ d ∈ S, |W d n - f n * C d n| ≤ U * (f T - f n) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => intro _; simp [hW, hC]
    | succ n hn ih =>
      intro hnx
      have h1 := ih (by omega)
      have h2 := hU n hn (by omega)
      have h3 := hf n hn
      calc ∑ d ∈ S, |W d (n + 1) - f (n + 1) * C d (n + 1)|
          ≤ ∑ d ∈ S, (|W d n - f n * C d n| + (f n - f (n + 1)) * |C d n|) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have e : W d (n + 1) - f (n + 1) * C d (n + 1) =
                (W d n - f n * C d n) + (f n - f (n + 1)) * C d n := by
              linear_combination hs d n hn
            rw [e]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h3.2)]
        _ = ∑ d ∈ S, |W d n - f n * C d n| + (f n - f (n + 1)) * ∑ d ∈ S, |C d n| := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ U * (f T - f (n + 1)) := by
            linarith only [h1, mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h3.2)]
  have h1 := key x hx le_rfl
  have h2 := hU x hx le_rfl
  have h3 : 0 ≤ f x := by
    rcases Nat.eq_or_lt_of_le hx with rfl | h
    · exact (hf _ le_rfl).1.trans (hf _ le_rfl).2
    · obtain ⟨m, rfl⟩ : ∃ m, x = m + 1 := ⟨x - 1, by omega⟩
      exact (hf m (by omega)).1
  calc ∑ d ∈ S, |W d x| ≤ ∑ d ∈ S, (|W d x - f x * C d x| + f x * |C d x|) := by
        refine Finset.sum_le_sum fun d _ => ?_
        have := abs_add_le (W d x - f x * C d x) (f x * C d x)
        rwa [sub_add_cancel, abs_mul, abs_of_nonneg h3] at this
    _ = ∑ d ∈ S, |W d x - f x * C d x| + f x * ∑ d ∈ S, |C d x| := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ U * f T := by linarith only [h1, mul_le_mul_of_nonneg_left h2 h3]

-- The sum of 1 / φ(d) from the level-of-distribution bound at x and the trivial count.
lemma phi_le (x : ℕ) (S : Finset ℕ) (V : ℝ) (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ x)
    (hR : ∑ d ∈ S, |th d x - x / (d.totient : ℝ)| ≤ V) :
    (x : ℝ) * ∑ d ∈ S, ((d.totient : ℝ))⁻¹ ≤ Real.log x * (((x : ℝ) + 2) * (1 + Real.log x)) + V := by
  have hh := harm S x hS
  have hL := Real.log_natCast_nonneg x
  calc (x : ℝ) * ∑ d ∈ S, ((d.totient : ℝ))⁻¹
      ≤ ∑ d ∈ S, (Real.log x * (((x : ℝ) + 2) * (d : ℝ)⁻¹) + |th d x - x / (d.totient : ℝ)|) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have a := (th_le d x).trans (mul_le_mul_of_nonneg_left (cnt_le d x (hS d hd).1) hL)
        have b := neg_abs_le (th d x - x / (d.totient : ℝ))
        rw [← div_eq_mul_inv]
        linarith only [a, b]
    _ = Real.log x * (((x : ℝ) + 2) * ∑ d ∈ S, ((d : ℝ))⁻¹) + ∑ d ∈ S, |th d x - x / (d.totient : ℝ)| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hh (by positivity : (0 : ℝ) ≤ (x : ℝ) + 2)) hL
        linarith only [this, hR]

-- Partial summation from the Chebyshev sums to the counts, with the primes up to T counted trivially.
lemma core (x T : ℕ) (S : Finset ℕ) (V : ℝ) (hT : 2 ≤ T) (hTx : T ≤ x) (h1 : 1 ∈ S)
    (hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ x)
    (hR : ∀ n, T ≤ n → n ≤ x → ∑ d ∈ S, |th d n - n / (d.totient : ℝ)| ≤ V) :
    ∑ d ∈ S, |cnt d x - cnt 1 x / (d.totient : ℝ)| ≤
      2 * (1 + ∑ d ∈ S, ((d.totient : ℝ))⁻¹) * V * (Real.log T)⁻¹ +
        ((T : ℝ) + 2) * (1 + Real.log x + ∑ d ∈ S, ((d.totient : ℝ))⁻¹) := by
  set Φ := ∑ d ∈ S, ((d.totient : ℝ))⁻¹ with hΦ
  have hφ : ∀ d ∈ S, (0 : ℝ) < ((d.totient : ℝ))⁻¹ := fun d hd =>
    inv_pos.2 (by exact_mod_cast Nat.totient_pos.2 (hS d hd).1)
  have hE : ∀ n, T ≤ n → n ≤ x → ∑ d ∈ S, |th d n - th 1 n / (d.totient : ℝ)| ≤ (1 + Φ) * V := by
    intro n hn hnx
    have h := hR n hn hnx
    have h0 : |th 1 n - n| ≤ V := by
      have := Finset.single_le_sum (f := fun d => |th d n - n / (d.totient : ℝ)|)
        (fun _ _ => abs_nonneg _) h1
      simp only [Nat.totient_one, Nat.cast_one, div_one] at this
      exact this.trans h
    calc ∑ d ∈ S, |th d n - th 1 n / (d.totient : ℝ)|
        ≤ ∑ d ∈ S, (|th d n - n / (d.totient : ℝ)| + V * ((d.totient : ℝ))⁻¹) := by
          refine Finset.sum_le_sum fun d hd => ?_
          have e : th d n - th 1 n / (d.totient : ℝ) =
              (th d n - n / (d.totient : ℝ)) + (-(th 1 n - n)) * ((d.totient : ℝ))⁻¹ := by ring
          rw [e]
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_neg, abs_of_pos (hφ d hd)]
          linarith only [mul_le_mul_of_nonneg_right h0 (hφ d hd).le]
      _ = ∑ d ∈ S, |th d n - n / (d.totient : ℝ)| + V * Φ := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ _ := by linarith only [h]
  have hf : ∀ n : ℕ, T ≤ n →
      0 ≤ (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ ∧ (Real.log ((n + 1 : ℕ) : ℝ))⁻¹ ≤ (Real.log (n : ℝ))⁻¹ := by
    intro n hn
    have a : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have b : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast n.le_succ)
    exact ⟨inv_nonneg.2 (a.le.trans b), inv_anti₀ a b⟩
  have hab := abel S
    (fun d n => (cnt d n - cnt 1 n / (d.totient : ℝ)) - (cnt d T - cnt 1 T / (d.totient : ℝ)))
    (fun d n => (th d n - th 1 n / (d.totient : ℝ)) - (th d T - th 1 T / (d.totient : ℝ)))
    (fun n => (Real.log (n : ℝ))⁻¹) T (2 * ((1 + Φ) * V)) hf (fun d => sub_self _) (fun d => sub_self _)
    (fun d n hn => by
      have a := inc d n (by omega)
      have b := inc 1 n (by omega)
      linear_combination a - b / (d.totient : ℝ)) x hTx
    (fun n hn hnx => by
      calc _ ≤ ∑ d ∈ S, (|th d n - th 1 n / (d.totient : ℝ)| + |th d T - th 1 T / (d.totient : ℝ)|) :=
            Finset.sum_le_sum fun d _ => abs_sub _ _
        _ = _ := Finset.sum_add_distrib
        _ ≤ _ := by linarith only [hE n hn hnx, hE T le_rfl hTx])
  have hh := mul_le_mul_of_nonneg_left (harm S x hS) (by positivity : (0 : ℝ) ≤ (T : ℝ) + 2)
  calc ∑ d ∈ S, |cnt d x - cnt 1 x / (d.totient : ℝ)|
      ≤ ∑ d ∈ S, (|(cnt d x - cnt 1 x / (d.totient : ℝ)) - (cnt d T - cnt 1 T / (d.totient : ℝ))| +
          (((T : ℝ) + 2) * (d : ℝ)⁻¹ + ((T : ℝ) + 2) * ((d.totient : ℝ))⁻¹)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have c1 := cnt_le d T (hS d hd).1
        have c2 : cnt 1 T / (d.totient : ℝ) ≤ ((T : ℝ) + 2) * ((d.totient : ℝ))⁻¹ := by
          have := mul_le_mul_of_nonneg_right (cnt_le 1 T one_pos) (hφ d hd).le
          rwa [Nat.cast_one, inv_one, mul_one, ← div_eq_mul_inv] at this
        have c3 : (0 : ℝ) ≤ cnt d T := Nat.cast_nonneg _
        have c4 : (0 : ℝ) ≤ cnt 1 T := Nat.cast_nonneg _
        have c5 : 0 ≤ cnt 1 T / (d.totient : ℝ) := div_nonneg c4 (Nat.cast_nonneg _)
        have c6 := abs_sub (cnt d T) (cnt 1 T / (d.totient : ℝ))
        have c7 := abs_add_le ((cnt d x - cnt 1 x / (d.totient : ℝ)) - (cnt d T - cnt 1 T / (d.totient : ℝ)))
          (cnt d T - cnt 1 T / (d.totient : ℝ))
        rw [sub_add_cancel] at c7
        rw [abs_of_nonneg c3, abs_of_nonneg c5] at c6
        linarith only [c1, c2, c6, c7]
    _ = ∑ d ∈ S, |(cnt d x - cnt 1 x / (d.totient : ℝ)) - (cnt d T - cnt 1 T / (d.totient : ℝ))| +
          (((T : ℝ) + 2) * ∑ d ∈ S, ((d : ℝ))⁻¹ + ((T : ℝ) + 2) * Φ) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ _ := by linarith only [hab, hh]

lemma res {d : ℕ} (hd : Odd d) (p : ℕ) :
    p % d = (if Odd d then d - 2 else 1) % d ↔ d ∣ p + 2 := by
  rw [if_pos hd]
  rcases Nat.lt_or_ge d 2 with h | h
  · have : d = 1 := by have := hd.pos; omega
    subst this
    simp [Nat.mod_one]
  · constructor
    · intro e
      have h2 : Nat.ModEq d (p + 2) (d - 2 + 2) := Nat.ModEq.add_right 2 e
      rw [Nat.sub_add_cancel h] at h2
      exact (Nat.modEq_zero_iff_dvd).1 (h2.trans (by simp [Nat.ModEq]))
    · intro e
      refine Nat.ModEq.add_right_cancel' 2 ?_
      rw [Nat.sub_add_cancel h]
      exact ((Nat.modEq_zero_iff_dvd).2 e).trans (by simp [Nat.ModEq])

-- Bombieri-Vinogradov for the classes -2 mod d, d odd, in the notation above.
lemma bv (hbv : OAI.LargePrimeGaps.Wr) : ∃ B C : ℝ, ∀ (n : ℕ) (S : Finset ℕ), 2 ≤ n →
    (∀ d ∈ S, Odd d ∧ (d : ℝ) * Real.log n ^ B ≤ Real.sqrt n) →
    ∑ d ∈ S, |th d n - n / (d.totient : ℝ)| ≤ C * n / Real.log n ^ (5 : ℝ) := by
  obtain ⟨B, C, h⟩ := PrimeCluster.primeBV hbv 5 (by norm_num)
  refine ⟨B, C, fun n S hn hS => ?_⟩
  have h0 := h n (by exact_mod_cast hn) (fun q => if Odd q then q - 2 else 1) (fun q => ?_)
  · simp only [Nat.floor_natCast] at h0
    have hpos : 0 < Real.log (n : ℝ) ^ B :=
      Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast hn)) B
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun d hd => ?_))
      ((Finset.sum_le_sum_of_subset_of_nonneg (s := S) (fun d hd => ?_)
        (fun _ _ _ => abs_nonneg _)).trans h0)
    · unfold th
      rw [Finset.filter_congr fun p _ => and_congr_right fun _ => (res (hS d hd).1 p).symm]
    · obtain ⟨ho, hle⟩ := hS d hd
      exact Finset.mem_Icc.2 ⟨ho.pos, Nat.le_floor ((le_div_iff₀ hpos).2 hle)⟩
  · split_ifs with ho
    · rcases Nat.lt_or_ge q 2 with h2 | h2
      · have : q = 1 := by have := ho.pos; omega
        subst this
        exact Nat.coprime_one_right _
      · exact (Nat.coprime_self_sub_left h2).2 (Nat.coprime_two_left.2 ho)
    · exact Nat.coprime_one_left q

lemma ev (r c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ x : ℕ in Filter.atTop, Real.log (x : ℝ) ^ r ≤ c * (x : ℝ) ^ s := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop r hs).def hc).natCast_atTop] with x hx
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg x) r),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) s)] at hx

theorem fin (hbv : OAI.LargePrimeGaps.Wr) : CrossSieve.distribution := by
  intro ε hε
  obtain ⟨B, C, hBV⟩ := bv hbv
  have hlog := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (768 * max C 1 / ε + max C 1 + 2)
  filter_upwards [ev (max B 0) 1 (1 / 100) one_pos (by norm_num),
    ev 4 (ε / 56) (1 / 50) (by positivity) (by norm_num), hlog] with x h1 h2 h3
  simp only [Function.comp] at h3
  rw [pc x]
  set L := Real.log (x : ℝ) with hLdef
  set C' := max C 1 with hC'
  have hC1 : 1 ≤ C' := le_max_right _ _
  have hq : 0 ≤ 768 * C' / ε := by positivity
  have hL2 : 2 ≤ L := by linarith only [h3, hq, hC1]
  have hεL : 768 * C' ≤ ε * L := by
    have := (div_le_iff₀ hε).1 (by linarith only [h3, hC1] : 768 * C' / ε ≤ L)
    linarith only [this]
  have hx1 : (1 : ℝ) < x := by
    by_contra h
    have := Real.log_nonpos (Nat.cast_nonneg x) (not_lt.1 h)
    linarith only [this, hL2]
  have hx0 : (0 : ℝ) < x := by linarith only [hx1]
  set y := (x : ℝ) ^ (49 / 50 : ℝ) with hy
  set T := ⌈y⌉₊ with hTdef
  have hy1 : 1 ≤ y := Real.one_le_rpow hx1.le (by norm_num)
  have hTy : y ≤ T := Nat.le_ceil _
  have hTy' : (T : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith only [hy1])
  have hTx : T ≤ x := Nat.ceil_le.2 (by
    simpa using Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num : (49 / 50 : ℝ) ≤ 1))
  have hT0 : (0 : ℝ) < T := by linarith only [hy1, hTy]
  have hlT : 49 / 50 * L ≤ Real.log T := by
    rw [hLdef, ← Real.log_rpow hx0]
    exact Real.log_le_log (by linarith only [hy1]) hTy
  have hT2 : 2 ≤ T := by
    by_contra h
    have := Real.log_nonpos (Nat.cast_nonneg T) (by exact_mod_cast (by omega : T ≤ 1))
    linarith only [this, hlT, hL2]
  have hx2 : (2 : ℝ) ≤ x := by exact_mod_cast hT2.trans hTx
  set S := (Finset.range (x + 1)).filter (fun d : ℕ => Squarefree d ∧ Odd d ∧ (d : ℝ) ≤ (x : ℝ) ^ (12 / 25 : ℝ)) with hSdef
  have hS : ∀ d ∈ S, 1 ≤ d ∧ d ≤ x := fun d hd => by
    rw [hSdef, Finset.mem_filter, Finset.mem_range] at hd
    exact ⟨hd.2.2.1.pos, by omega⟩
  have h1S : 1 ∈ S := Finset.mem_filter.2
    ⟨Finset.mem_range.2 (by omega), squarefree_one, odd_one, by simpa only [Nat.cast_one] using Real.one_le_rpow hx1.le (by norm_num : (0 : ℝ) ≤ 12 / 25)⟩
  have hp5 : (L / 2) ^ (5 : ℝ) = L ^ 5 / 32 := by
    rw [show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  set V := C' * x / (L / 2) ^ (5 : ℝ) with hVdef
  have hR : ∀ n, T ≤ n → n ≤ x → ∑ d ∈ S, |th d n - n / (d.totient : ℝ)| ≤ V := by
    intro n hn hnx
    have hnT : (T : ℝ) ≤ n := by exact_mod_cast hn
    have hnx' : (n : ℝ) ≤ x := by exact_mod_cast hnx
    have hln : 49 / 50 * L ≤ Real.log n := hlT.trans (Real.log_le_log hT0 hnT)
    have hln' : Real.log n ≤ L := Real.log_le_log (by linarith only [hT0, hnT]) hnx'
    refine (hBV n S (by omega) (fun d hd => ⟨(Finset.mem_filter.1 hd).2.2.1, ?_⟩)).trans ?_
    · have hd3 : (d : ℝ) ≤ (x : ℝ) ^ (12 / 25 : ℝ) := (Finset.mem_filter.1 hd).2.2.2
      have hB : Real.log n ^ B ≤ (x : ℝ) ^ (1 / 100 : ℝ) := by
        calc Real.log n ^ B ≤ Real.log n ^ (max B 0) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hln, hL2]) (le_max_left _ _)
          _ ≤ L ^ (max B 0) := Real.rpow_le_rpow (by linarith only [hln, hL2]) hln' (le_max_right _ _)
          _ ≤ _ := by linarith only [h1]
      calc (d : ℝ) * Real.log n ^ B ≤ (x : ℝ) ^ (12 / 25 : ℝ) * (x : ℝ) ^ (1 / 100 : ℝ) :=
            mul_le_mul hd3 hB (Real.rpow_nonneg (by linarith only [hln, hL2]) _)
              (Real.rpow_nonneg hx0.le _)
        _ = y ^ (1 / 2 : ℝ) := by
            rw [hy, ← Real.rpow_add hx0, ← Real.rpow_mul hx0.le]
            norm_num
        _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by linarith only [hy1]) (hTy.trans hnT) (by norm_num)
        _ = Real.sqrt n := (Real.sqrt_eq_rpow n).symm
    · exact div_le_div₀ (mul_nonneg (by linarith only [hC1]) hx0.le)
        ((mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg n)).trans
          (mul_le_mul_of_nonneg_left hnx' (by linarith only [hC1])))
        (Real.rpow_pos_of_pos (by linarith only [hL2]) _)
        (Real.rpow_le_rpow (by linarith only [hL2]) (by linarith only [hln, hL2]) (by norm_num))
  have hcore := core x T S V hT2 hTx h1S hS hR
  have hphi := phi_le x S V hS (hR x hTx le_rfl)
  set Φ := ∑ d ∈ S, ((d.totient : ℝ))⁻¹ with hΦ
  have hΦ0 : 0 ≤ Φ := Finset.sum_nonneg fun d _ => by positivity
  have hL5 : (32 : ℝ) ≤ L ^ 5 := by
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) hL2 5
  have hV : V * L ^ 5 = 32 * C' * x := by
    rw [hVdef, hp5]
    field_simp
  have hV0 : 0 ≤ V := div_nonneg (mul_nonneg (by linarith only [hC1]) hx0.le)
    (Real.rpow_nonneg (by linarith only [hL2]) _)
  have hVx : V ≤ C' * x := by
    linarith only [hV, mul_le_mul_of_nonneg_left hL5 hV0]
  have hLL : L ≤ L ^ 2 := by nlinarith only [hL2]
  have hΦ5 : Φ ≤ 5 * L ^ 2 := by
    have a1 : L * (((x : ℝ) + 2) * (1 + L)) ≤ L * ((2 * x) * (2 * L)) := by
      gcongr <;> linarith only [hx2, hL2]
    have a2 : C' * x ≤ L ^ 2 * x :=
      mul_le_mul_of_nonneg_right (by linarith only [h3, hq, hLL]) hx0.le
    have : (x : ℝ) * Φ ≤ x * (5 * L ^ 2) := by linarith only [hphi, a1, a2, hVx, mul_nonneg hx0.le (sq_nonneg L)]
    exact le_of_mul_le_mul_left this hx0
  have hiT : (Real.log T)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hlT, hL2])
  have t1 : 2 * (1 + Φ) * V * (Real.log T)⁻¹ ≤ 12 * L ^ 2 * V := by
    have a := mul_le_mul_of_nonneg_left hiT (by positivity : 0 ≤ 2 * (1 + Φ) * V)
    have b := mul_le_mul_of_nonneg_right hΦ5 hV0
    have c := mul_le_mul_of_nonneg_right (by linarith only [hLL, hL2] : (1 : ℝ) ≤ L ^ 2) hV0
    linarith only [a, b, c]
  have t2 : ((T : ℝ) + 2) * (1 + L + Φ) ≤ 4 * y * (7 * L ^ 2) :=
    mul_le_mul (by linarith only [hTy', hy1]) (by linarith only [hΦ5, hLL, hL2])
      (by positivity) (by linarith only [hy1])
  have b1 : 12 * V * L ^ 4 ≤ ε / 2 * x := by
    refine le_of_mul_le_mul_right ?_ (by linarith only [hL2] : 0 < L)
    linarith only [hV, mul_nonneg hx0.le (sub_nonneg.2 hεL)]
  have b2 : 28 * y * L ^ 4 ≤ ε / 2 * x := by
    have hyz : y * (x : ℝ) ^ (1 / 50 : ℝ) = x := by
      rw [hy, ← Real.rpow_add hx0]
      norm_num
    have h4 : L ^ 4 ≤ ε / 56 * (x : ℝ) ^ (1 / 50 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
      exact h2
    calc 28 * y * L ^ 4 ≤ 28 * y * (ε / 56 * (x : ℝ) ^ (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left h4 (by linarith only [hy1])
      _ = ε / 2 * (y * (x : ℝ) ^ (1 / 50 : ℝ)) := by ring
      _ = _ := by rw [hyz]
  have key : ∑ d ∈ S, |cnt d x - cnt 1 x / (d.totient : ℝ)| ≤ ε * x / L ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (hcore.trans (add_le_add t1 t2)) (sq_nonneg L)
    linarith only [this, b1, b2]
  exact key
end M511
theorem CrossSieve.distribution_proof : CrossSieve.distribution := M511.fin OAI.LargePrimeGaps.bombieriVinogradov
end

-- Adapted from the prime number theorem of @hoodbroskillson, distributed by @julianibarz,
-- as used by @RGerhardt-Pressmind, under Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-59653.R1.H1.lean (via LTS Wiki)
section kitPNT
/-
 Prime Number Theorem kit (namespace `OMAPNT`), self-contained, pinned Mathlib

Route: Newman's analytic theorem (Zagier's version) in Mellin form, with the contour replaced by
rectangles, so only Mathlib's Cauchy-Goursat for rectangles is needed.

* `RI_pole`: rectangle Cauchy formula `∮ H(z)/z dz = 2πi H(0)` for `[-a,c]×[-b,b]`, `0<a≤c`.
* `newman` / `newman_real`: if `a` is bounded measurable on `[1,∞)` and `∫_1^∞ a(x)x^{-z-1}dx`
  extends holomorphically to an open set containing `Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges.
* `taub`: monotone `S` with convergent `∫_1^X (S(x)/x - c)/x dx` has `S(x)/x → c`.
* `tendsto_psiAP`: PNT in arithmetic progressions, `ψ(x;q,b)/x → 1/φ(q)` for `b` a unit
  (input: Mathlib's `LFunctionResidueClassAux` and non-vanishing of Dirichlet L-functions).
* `tendsto_psi_div`, `tendsto_theta_div`: the PNT.
-/

open Complex MeasureTheory Filter Topology Set Asymptotics
open scoped Interval

namespace OMAPNT

/-  Rectangle integrals -/

/-- Boundary integral of `f` over the rectangle `[x0,x1] × [y0,y1]` (counterclockwise). -/
noncomputable def RI (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : ℂ :=
  (∫ x : ℝ in x0..x1, f (x + y0 * I)) - (∫ x : ℝ in x0..x1, f (x + y1 * I)) +
    I * (∫ y : ℝ in y0..y1, f (x1 + y * I)) - I * (∫ y : ℝ in y0..y1, f (x0 + y * I))

theorem RI_eq_zero {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (H : DifferentiableOn ℂ f ([[x0, x1]] ×ℂ [[y0, y1]])) : RI f x0 x1 y0 y1 = 0 := by
  have := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f (x0 + y0 * I)
    (x1 + y1 * I) (by simpa using H)
  simpa [RI, smul_eq_mul] using this

theorem integral_b_div_sq_add_sq {a b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ in (-a)..a, b / (x ^ 2 + b ^ 2) = 2 * Real.arctan (a / b) := by
  have hd : ∀ x ∈ [[-a, a]], HasDerivAt (fun x => Real.arctan (x / b)) (b / (x ^ 2 + b ^ 2)) x := by
    intro x _
    have h1 := (Real.hasDerivAt_arctan (x / b)).comp x ((hasDerivAt_id x).div_const b)
    have hb' : b ≠ 0 := hb.ne'
    have h2 : (1 / (1 + (x / b) ^ 2) * (1 / b)) = b / (x ^ 2 + b ^ 2) := by
      field_simp; ring
    rw [h2] at h1; exact h1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · simp [neg_div, Real.arctan_neg]; ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x _; positivity

theorem inv_sub_inv_horiz (x b : ℝ) (hb : 0 < b) :
    ((x : ℂ) + (-b : ℝ) * I)⁻¹ - ((x : ℂ) + b * I)⁻¹ = 2 * I * ((b / (x ^ 2 + b ^ 2) : ℝ) : ℂ) := by
  have h1 : ((x : ℂ) + (-b : ℝ) * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h2 : ((x : ℂ) + b * I) ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have h3 : ((x : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < x ^ 2 + b ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((x : ℂ) + (-b : ℝ) * I) * ((x : ℂ) + b * I) = (x : ℂ) ^ 2 + (b : ℂ) ^ 2 := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [inv_sub_inv h1 h2, hp, div_eq_iff h3]
  push_cast
  field_simp
  ring

theorem inv_sub_inv_vert (y a : ℝ) (ha : 0 < a) :
    I * ((a : ℂ) + y * I)⁻¹ - I * (((-a : ℝ) : ℂ) + y * I)⁻¹ =
      2 * I * ((a / (y ^ 2 + a ^ 2) : ℝ) : ℂ) := by
  have h1 : ((a : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h2 : (((-a : ℝ) : ℂ) + y * I) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have h3 : ((y : ℂ) ^ 2 + (a : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < y ^ 2 + a ^ 2 := by positivity
    exact_mod_cast this.ne'
  have hp : ((a : ℂ) + y * I) * (((-a : ℝ) : ℂ) + y * I) = -((y : ℂ) ^ 2 + (a : ℂ) ^ 2) := by
    push_cast; ring_nf; rw [I_sq]; ring
  rw [← mul_sub, inv_sub_inv h1 h2, hp]
  push_cast
  field_simp
  ring

theorem ii_inv_horiz {c : ℝ} (hc : c ≠ 0) (x0 x1 : ℝ) :
    IntervalIntegrable (fun x : ℝ => ((x : ℂ) + c * I)⁻¹) volume x0 x1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.im h; simp at this; exact hc this)

theorem ii_inv_vert {c : ℝ} (hc : c ≠ 0) (y0 y1 : ℝ) :
    IntervalIntegrable (fun y : ℝ => ((c : ℂ) + y * I)⁻¹) volume y0 y1 := by
  apply Continuous.intervalIntegrable
  exact Continuous.inv₀ (by fun_prop) (fun x h => by
    have := congrArg Complex.re h; simp at this; exact hc this)

theorem RI_inv_sym {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    RI (fun z => z⁻¹) (-a) a (-b) b = 2 * Real.pi * I := by
  unfold RI
  have e1 : (∫ x : ℝ in (-a)..a, ((x : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in (-a)..a, ((x : ℂ) + (b : ℂ) * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (a / b)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (ii_inv_horiz (by linarith) _ _)
      (ii_inv_horiz hb.ne' _ _)]
    simp_rw [inv_sub_inv_horiz _ _ hb]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq hb]
  have e2 : I * (∫ y : ℝ in (-b)..b, ((a : ℂ) + y * I)⁻¹) -
      I * (∫ y : ℝ in (-b)..b, (((-a : ℝ) : ℂ) + y * I)⁻¹)
      = 2 * I * (((2 * Real.arctan (b / a)) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub ((ii_inv_vert ha.ne' _ _).const_mul _)
        ((ii_inv_vert (by linarith) _ _).const_mul _)]
    simp_rw [inv_sub_inv_vert _ _ ha]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_b_div_sq_add_sq ha]
  have hsplit : ∀ p q r t : ℂ, p - q + r - t = (p - q) + (r - t) := fun _ _ _ _ => by ring
  rw [hsplit, e1, e2]
  have hab : b / a = (a / b)⁻¹ := by rw [inv_div]
  rw [hab, Real.arctan_inv_of_pos (div_pos ha hb)]
  push_cast
  ring

/-- Integrability of `f` on the four sides of a rectangle. -/
def RIable (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 x1 ∧
  IntervalIntegrable (fun y : ℝ => f (x1 + y * I)) volume y0 y1 ∧
  IntervalIntegrable (fun y : ℝ => f (x0 + y * I)) volume y0 y1

theorem RIable_of_contOn {f : ℂ → ℂ} {x0 x1 y0 y1 : ℝ}
    (hf : ContinuousOn f ([[x0, x1]] ×ℂ [[y0, y1]] \ {0}))
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) : RIable f x0 x1 y0 y1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> apply ContinuousOn.intervalIntegrable <;>
    refine hf.comp (Continuous.continuousOn (by fun_prop)) ?_ <;> intro t ht <;>
    simp only [Set.mem_sdiff, mem_reProdIm, mem_singleton_iff] <;>
    refine ⟨⟨by simp [ht], by simp [ht]⟩, fun h => ?_⟩ <;>
    first
    | (have := congrArg Complex.im h; simp at this; tauto)
    | (have := congrArg Complex.re h; simp at this; tauto)

theorem RI_add {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (hf : RIable f x0 x1 y0 y1)
    (hg : RIable g x0 x1 y0 y1) :
    RI (fun z => f z + g z) x0 x1 y0 y1 = RI f x0 x1 y0 y1 + RI g x0 x1 y0 y1 := by
  unfold RI
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  ring

theorem RI_const_mul (k : ℂ) (f : ℂ → ℂ) (x0 x1 y0 y1 : ℝ) :
    RI (fun z => k * f z) x0 x1 y0 y1 = k * RI f x0 x1 y0 y1 := by
  unfold RI
  simp only [intervalIntegral.integral_const_mul]
  ring

theorem RI_congr {f g : ℂ → ℂ} {x0 x1 y0 y1 : ℝ} (h : ∀ z, z ≠ 0 → f z = g z)
    (hx0 : x0 ≠ 0) (hx1 : x1 ≠ 0) (hy0 : y0 ≠ 0) (hy1 : y1 ≠ 0) :
    RI f x0 x1 y0 y1 = RI g x0 x1 y0 y1 := by
  unfold RI
  have e1 : ∀ c : ℝ, c ≠ 0 → ∀ x : ℝ, f (x + c * I) = g (x + c * I) := fun c hc x =>
    h _ (fun h' => by have := congrArg Complex.im h'; simp at this; exact hc this)
  have e2 : ∀ c : ℝ, c ≠ 0 → ∀ y : ℝ, f (c + y * I) = g (c + y * I) := fun c hc y =>
    h _ (fun h' => by have := congrArg Complex.re h'; simp at this; exact hc this)
  simp only [e1 _ hy0, e1 _ hy1, e2 _ hx0, e2 _ hx1]

theorem RI_split {f : ℂ → ℂ} {x0 m x1 y0 y1 : ℝ}
    (h1 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume x0 m)
    (h2 : IntervalIntegrable (fun x : ℝ => f (x + y0 * I)) volume m x1)
    (h3 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume x0 m)
    (h4 : IntervalIntegrable (fun x : ℝ => f (x + y1 * I)) volume m x1) :
    RI f x0 x1 y0 y1 = RI f x0 m y0 y1 + RI f m x1 y0 y1 := by
  unfold RI
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    ← intervalIntegral.integral_add_adjacent_intervals h3 h4]
  ring

theorem RI_inv {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c) :
    RI (fun z => z⁻¹) (-a) c (-b) b = 2 * Real.pi * I := by
  rw [RI_split (m := a) (ii_inv_horiz (by simp; linarith) _ _) (ii_inv_horiz (by simp; linarith) _ _)
    (ii_inv_horiz hb.ne' _ _) (ii_inv_horiz hb.ne' _ _), RI_inv_sym ha hb, RI_eq_zero, add_zero]
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  apply differentiableAt_inv
  intro h
  rw [mem_reProdIm, h] at hz
  simp [uIcc_of_le hac] at hz
  linarith [hz.1]

theorem RI_pole {H : ℂ → ℂ} {V : Set ℂ} {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hac : a ≤ c)
    (hV : IsOpen V) (hR : [[-a, c]] ×ℂ [[-b, b]] ⊆ V) (hH : DifferentiableOn ℂ H V) :
    RI (fun z => H z / z) (-a) c (-b) b = 2 * Real.pi * I * H 0 := by
  have h0 : (0 : ℂ) ∈ V := hR (by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩),
      mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)⟩)
  have hg : DifferentiableOn ℂ (dslope H 0) V :=
    (differentiableOn_dslope (hV.mem_nhds h0)).mpr hH
  have hx0 : (-a) ≠ 0 := by linarith
  have hx1 : c ≠ 0 := by linarith
  have hy0 : (-b) ≠ 0 := by linarith
  have hy1 : b ≠ 0 := by linarith
  have hcongr : RI (fun z => H z / z) (-a) c (-b) b =
      RI (fun z => dslope H 0 z + H 0 * z⁻¹) (-a) c (-b) b := by
    apply RI_congr _ hx0 hx1 hy0 hy1
    intro z hz
    rw [dslope_of_ne _ hz, slope_def_field]
    field_simp
    ring
  have hgc : ContinuousOn (dslope H 0) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) :=
    hg.continuousOn.mono (sdiff_subset.trans hR)
  have hic : ContinuousOn (fun z : ℂ => H 0 * z⁻¹) ([[-a, c]] ×ℂ [[-b, b]] \ {0}) := by
    apply ContinuousOn.mul continuousOn_const
    exact continuousOn_inv₀.mono (fun z hz => hz.2)
  rw [hcongr, RI_add (RIable_of_contOn hgc hx0 hx1 hy0 hy1) (RIable_of_contOn hic hx0 hx1 hy0 hy1),
    RI_const_mul, RI_inv ha hb hac, RI_eq_zero (hg.mono hR)]
  ring

/-  Newman's analytic theorem, Mellin form -/

/-- Truncated Mellin transform `∫_1^X a(x) x^{-z-1} dx`. -/
noncomputable def GX (a : ℝ → ℝ) (X : ℝ) (z : ℂ) : ℂ :=
  ∫ x in (1 : ℝ)..X, (a x : ℂ) * (x : ℂ) ^ (-z - 1)

/-- Mellin transform `∫_1^∞ a(x) x^{-z-1} dx`. -/
noncomputable def Gint (a : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ x in Ioi (1 : ℝ), (a x : ℂ) * (x : ℂ) ^ (-z - 1)

section analytic

variable {a : ℝ → ℝ} {B : ℝ}

theorem norm_integrand_le (hbd : ∀ x, 1 ≤ x → |a x| ≤ B) (z : ℂ) {x : ℝ} (hx : 1 ≤ x) :
    ‖(a x : ℂ) * (x : ℂ) ^ (-z - 1)‖ ≤ B * x ^ (-z.re - 1) := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith)]
  simp only [sub_re, neg_re, one_re]
  exact mul_le_mul_of_nonneg_right (hbd x hx) (Real.rpow_nonneg (by linarith) _)

theorem aesm_integrand (hmeas : Measurable a) (z : ℂ) (μ : Measure ℝ) :
    AEStronglyMeasurable (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) μ := by
  apply Measurable.aestronglyMeasurable
  exact (Complex.measurable_ofReal.comp hmeas).mul (Complex.measurable_ofReal.pow_const _)

theorem integrableOn_integrand (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 1 ≤ c) :
    IntegrableOn (fun x : ℝ => (a x : ℂ) * (x : ℂ) ^ (-z - 1)) (Ioi c) := by
  refine Integrable.mono'
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1) (by linarith)).const_mul B)
    (aesm_integrand hmeas z _) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
  exact norm_integrand_le hbd z (le_trans hc (le_of_lt hx))

theorem tail_eq (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    Gint a z - GX a X z = ∫ x in Ioi X, (a x : ℂ) * (x : ℂ) ^ (-z - 1) := by
  unfold Gint GX
  rw [intervalIntegral.integral_of_le hX, ← Ioc_union_Ioi_eq_Ioi hX,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      ((integrableOn_integrand hmeas hbd hz le_rfl).mono_set Ioc_subset_Ioi_self)
      (integrableOn_integrand hmeas hbd hz hX)]
  ring

theorem tail_bound (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ ≤ B * (X ^ (-z.re) / z.re) := by
  rw [tail_eq hmeas hbd hz hX]
  have hint := (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re - 1 < -1)
    (by linarith : (0 : ℝ) < X)).const_mul B
  calc _ ≤ ∫ x in Ioi X, B * x ^ (-z.re - 1) := by
        refine norm_integral_le_of_norm_le hint ?_
        refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_)
        exact norm_integrand_le hbd z (le_trans hX (le_of_lt hx))
    _ = B * (X ^ (-z.re) / z.re) := by
        rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by linarith)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, neg_div, div_neg, neg_neg]

theorem head_bound (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ ≤ B * (X ^ (-z.re) / (-z.re)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have h0 : (0 : ℝ) ∉ [[1, X]] := by
    rw [uIcc_of_le hX]; intro h; linarith [h.1]
  unfold GX
  calc _ ≤ ∫ x in (1 : ℝ)..X, B * x ^ (-z.re - 1) := by
        refine intervalIntegral.norm_integral_le_of_norm_le hX
          (Eventually.of_forall fun x hx => norm_integrand_le hbd z (le_of_lt hx.1)) ?_
        exact (intervalIntegral.intervalIntegrable_rpow (Or.inr h0)).const_mul B
    _ = B * ((X ^ (-z.re) - 1) / (-z.re)) := by
        rw [intervalIntegral.integral_const_mul,
          integral_rpow (Or.inr ⟨by intro h; linarith, h0⟩)]
        congr 1
        rw [show -z.re - 1 + 1 = -z.re by ring, Real.one_rpow]
    _ ≤ B * (X ^ (-z.re) / (-z.re)) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith

theorem rpow_neg_mul_exp {X σ : ℝ} (hX : 0 < X) :
    X ^ (-σ) * Real.exp (σ * Real.log X) = 1 := by
  rw [Real.rpow_def_of_pos hX, ← Real.exp_add]
  simp only [mul_neg, Real.exp_eq_one_iff]
  ring

theorem tail_bound_exp (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : 0 < z.re) {X : ℝ} (hX : 1 ≤ X) :
    ‖Gint a z - GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / z.re := by
  have h := mul_le_mul_of_nonneg_right (tail_bound hmeas hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / z.re * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / z.re := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem head_bound_exp (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {z : ℂ} (hz : z.re < 0) {X : ℝ} (hX : 1 ≤ X) :
    ‖GX a X z‖ * Real.exp (z.re * Real.log X) ≤ B / (-z.re) := by
  have h := mul_le_mul_of_nonneg_right (head_bound hbd hz hX)
    (Real.exp_pos (z.re * Real.log X)).le
  calc _ ≤ _ := h
    _ = B / (-z.re) * (X ^ (-z.re) * Real.exp (z.re * Real.log X)) := by ring
    _ = B / (-z.re) := by rw [rpow_neg_mul_exp (by linarith), mul_one]

theorem GX_differentiable (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {X : ℝ} (hX : 1 ≤ X) : Differentiable ℂ (GX a X) := by
  set f : ℝ → ℂ := (Ioc 1 X).indicator (fun t => (a t : ℂ)) with hf
  have hfe : ∀ z, GX a X z = mellin f (-z) := by
    intro z
    unfold GX mellin
    rw [intervalIntegral.integral_of_le hX]
    have : ∀ t : ℝ, (t : ℂ) ^ (-z - 1) • f t =
        (Ioc 1 X).indicator (fun t => (a t : ℂ) * (t : ℂ) ^ (-z - 1)) t := by
      intro t; by_cases ht : t ∈ Ioc 1 X <;> simp [f, ht, mul_comm]
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Ioc]
    have hsub : Ioi (0 : ℝ) ∩ Ioc 1 X = Ioc 1 X := inter_eq_right.mpr
      (fun t (ht : t ∈ Ioc 1 X) => show t ∈ Ioi (0 : ℝ) from by simp only [mem_Ioi]; linarith [ht.1])
    rw [hsub]
  have hfeq : GX a X = fun z => mellin f (-z) := funext hfe
  rw [hfeq]
  intro z
  have hm : DifferentiableAt ℂ (mellin f) (-z) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := -z.re + 1) (b := -z.re - 1) ?_ ?_ ?_ ?_ ?_
    · refine LocallyIntegrable.locallyIntegrableOn (Integrable.locallyIntegrable ?_) _
      rw [hf, integrable_indicator_iff measurableSet_Ioc]
      refine Measure.integrableOn_of_bounded (M := B) (by simp [Real.volume_Ioc])
        (Complex.measurable_ofReal.comp hmeas).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun x hx => ?_)
      simpa using hbd x (le_of_lt hx.1)
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_gt_atTop X] with t ht
      simp [f, ht.not_ge]
    · simp
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
      have : t ∉ Ioc 1 X := fun h => by linarith [h.1, ht.2]
      simp [f, this]
    · simp

  exact hm.comp z differentiableAt_id.neg

end analytic

/-  Kernel estimates -/

/-- Newman's kernel numerator `X^z (1 + z^2/R^2)` with `L = log X`. -/
noncomputable def KN (L R : ℝ) (z : ℂ) : ℂ := Complex.exp (z * L) * (1 + z ^ 2 / (R : ℂ) ^ 2)

theorem KN_zero (L R : ℝ) : KN L R 0 = 1 := by simp [KN]

theorem KN_differentiable (L R : ℝ) : Differentiable ℂ (KN L R) := by
  unfold KN; fun_prop

theorem norm_PK (P z : ℂ) (L R : ℝ) :
    ‖P * KN L R z / z‖ = ‖P‖ * Real.exp (z.re * L) * ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ / ‖z‖ := by
  unfold KN
  rw [norm_div, norm_mul, norm_mul, Complex.norm_exp]
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  ring

theorem pt_gen {P z : ℂ} {L R c d e : ℝ} (hP : ‖P‖ * Real.exp (z.re * L) ≤ c)
    (hq : ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ d) (hz : e ≤ ‖z‖) (he : 0 < e) (hd : 0 ≤ d) :
    ‖P * KN L R z / z‖ ≤ c * d / e := by
  rw [norm_PK]
  have h1 : 0 ≤ ‖P‖ * Real.exp (z.re * L) := by positivity
  have hc : 0 ≤ c := le_trans h1 hP
  apply div_le_div₀ (mul_nonneg hc hd) (mul_le_mul hP hq (norm_nonneg _) hc) he hz

theorem q_top {z : ℂ} {R : ℝ} (hR : 0 < R) (hy : |z.im| = R) (hx : |z.re| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 3 * |z.re| / R := by
  set x := z.re
  set y := z.im
  have hz : z = x + y * I := (re_add_im z).symm
  have hy2 : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by
    have : y ^ 2 = R ^ 2 := by rw [← sq_abs y, hy]
    exact_mod_cast this
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have e : 1 + z ^ 2 / (R : ℂ) ^ 2 = ((x : ℂ) ^ 2 + 2 * x * y * I) / (R : ℂ) ^ 2 := by
    rw [eq_div_iff hR2, add_mul, div_mul_cancel₀ _ hR2, hz]
    linear_combination (-1 : ℂ) * hy2 + (y : ℂ) ^ 2 * I_sq
  rw [e, norm_div]
  have hn : ‖(x : ℂ) ^ 2 + 2 * x * y * I‖ ≤ |x| ^ 2 + 2 * |x| * |y| := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    simp [Complex.norm_real]
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
    div_le_div_iff₀ (by positivity) hR]
  have hx0 := abs_nonneg x
  rw [hy] at hn
  nlinarith [mul_le_mul_of_nonneg_left hx hx0]

theorem q_box {z : ℂ} {R : ℝ} (hR : 0 < R) (hx : |z.re| ≤ R) (hy : |z.im| ≤ R) :
    ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ 5 := by
  have hzn : ‖z‖ ≤ 2 * R := by
    calc ‖z‖ = ‖(z.re : ℂ) + z.im * I‖ := by rw [re_add_im]
      _ ≤ ‖(z.re : ℂ)‖ + ‖(z.im : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re| + |z.im| := by simp [Complex.norm_real]
      _ ≤ 2 * R := by linarith
  calc ‖1 + z ^ 2 / (R : ℂ) ^ 2‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
        rw [norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          norm_one]
    _ ≤ 1 + (2 * R) ^ 2 / R ^ 2 := by
        gcongr
    _ = 5 := by field_simp; ring

theorem abs_mul_exp_le {x L : ℝ} (hx : x ≤ 0) (hL : 0 < L) :
    |x| * Real.exp (x * L) ≤ 1 / L := by
  rw [abs_of_nonpos hx, le_div_iff₀ hL]
  have h1 := Real.add_one_le_exp (-(x * L))
  have h2 : Real.exp (-(x * L)) * Real.exp (x * L) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (x * L)
  nlinarith

/-  Newman's contour estimate -/

theorem ii_h {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ x ∈ [[p, q]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => F (x + c * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem ii_v {F : ℂ → ℂ} {S : Set ℂ} (hF : ContinuousOn F S) {c p q : ℝ}
    (h : ∀ y ∈ [[p, q]], (c : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => F (c + y * I)) volume p q :=
  (hF.comp (Continuous.continuousOn (by fun_prop)) h).intervalIntegrable

theorem memh {x c x0 x1 y0 y1 : ℝ} (hx : x ∈ [[x0, x1]]) (hc : c ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (x : ℂ) + c * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hx, hc], fun h => ?_⟩
  have := congrArg Complex.im (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem memv {c y x0 x1 y0 y1 : ℝ} (hc : c ∈ [[x0, x1]]) (hy : y ∈ [[y0, y1]]) (hc0 : c ≠ 0) :
    (c : ℂ) + y * I ∈ [[x0, x1]] ×ℂ [[y0, y1]] \ {0} := by
  refine ⟨by simp [mem_reProdIm, hy, hc], fun h => ?_⟩
  have := congrArg Complex.re (mem_singleton_iff.mp h); simp at this; exact hc0 this

theorem uIcc_sub {x a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hca : c ≤ a) (hbd : b ≤ d)
    (hx : x ∈ [[a, b]]) : x ∈ [[c, d]] := by
  rw [uIcc_of_le hab] at hx; rw [uIcc_of_le hcd]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem nb {F : ℝ → ℂ} {C a b : ℝ} (hab : a ≤ b) (h : ∀ x ∈ Ioc a b, ‖F x‖ ≤ C) :
    ‖∫ x in a..b, F x‖ ≤ C * (b - a) := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (f := F) (C := C)
    (fun x hx => h x (by rwa [uIoc_of_le hab] at hx))
  rwa [abs_of_nonneg (by linarith)] at this

theorem norm9 (a1 a2 a3 f1 f2 f3 h1 h2 h3 : ℂ) :
    ‖(a1 - a2 + I * a3) + (f1 - f2 - I * f3) - (h1 - h2 - I * h3)‖ ≤
      ‖a1‖ + ‖a2‖ + ‖a3‖ + ‖f1‖ + ‖f2‖ + ‖f3‖ + ‖h1‖ + ‖h2‖ + ‖h3‖ := by
  have hI : ∀ w : ℂ, ‖I * w‖ = ‖w‖ := fun w => by rw [norm_mul, Complex.norm_I, one_mul]
  have e1 := norm_sub_le ((a1 - a2 + I * a3) + (f1 - f2 - I * f3)) (h1 - h2 - I * h3)
  have e2 := norm_add_le (a1 - a2 + I * a3) (f1 - f2 - I * f3)
  have e3 := norm_add_le (a1 - a2) (I * a3)
  have e4 := norm_sub_le a1 a2
  have e5 := norm_sub_le (f1 - f2) (I * f3)
  have e6 := norm_sub_le f1 f2
  have e7 := norm_sub_le (h1 - h2) (I * h3)
  have e8 := norm_sub_le h1 h2
  rw [hI] at e3 e5 e7
  linarith

section core

variable {a : ℝ → ℝ} {B : ℝ}

theorem newman_core (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z)
    {R : ℝ} (hR : 0 < R) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ X : ℝ, 1 < X →
      2 * Real.pi * ‖G 0 - GX a X 0‖ ≤
        32 * B / R + C / Real.log X + C * Real.exp (-(δ * Real.log X)) := by
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hK0 : IsCompact ([[0, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  have hK0U : [[0, R]] ×ℂ [[-R, R]] ⊆ U := fun z hz => hHP z (by
    rw [mem_reProdIm, uIcc_of_le hR.le] at hz; exact hz.1.1)
  obtain ⟨δ0, hδ0, hthick⟩ := hK0.exists_cthickening_subset_open hU hK0U
  set δ := min δ0 R with hδdef
  have hδ : 0 < δ := lt_min hδ0 hR
  have hδR : δ ≤ R := min_le_right _ _
  have hδδ0 : δ ≤ δ0 := min_le_left _ _
  have hDU : [[-δ, R]] ×ℂ [[-R, R]] ⊆ U := by
    intro z hz
    rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)] at hz
    by_cases h0 : 0 ≤ z.re
    · exact hK0U (by
        rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        exact ⟨⟨h0, hz.1.2⟩, hz.2⟩)
    · apply hthick
      refine Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0 _ ?_ ?_
      · rw [mem_reProdIm, uIcc_of_le hR.le, uIcc_of_le (by linarith)]
        simp only [mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          mul_im, add_zero]
        exact ⟨⟨le_rfl, hR.le⟩, hz.2⟩
      · rw [Complex.dist_eq]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith [hz.1.1]
  have hDc : IsCompact ([[-δ, R]] ×ℂ [[-R, R]]) := isCompact_uIcc.reProdIm isCompact_uIcc
  obtain ⟨M0, hM0⟩ := hDc.exists_bound_of_continuousOn (hG.continuousOn.mono hDU)
  set M := max M0 0
  have hM : 0 ≤ M := le_max_right _ _
  have hGM : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]], ‖G z‖ ≤ M :=
    fun z hz => (hM0 z hz).trans (le_max_left _ _)
  refine ⟨6 * M * δ / R ^ 2 + 10 * M * R / δ, δ, hδ, fun X hX => ?_⟩
  set L := Real.log X with hLdef
  have hL : 0 < L := Real.log_pos hX
  have hX1 : 1 ≤ X := hX.le
  set f : ℂ → ℂ := fun z => G z * KN L R z / z with hfdef
  set g : ℂ → ℂ := fun z => GX a X z * KN L R z / z with hgdef
  have hP1 : RI f (-δ) R (-R) R = 2 * Real.pi * I * G 0 := by
    have := RI_pole (H := fun z => G z * KN L R z) hδ hR hδR hU hDU
      (hG.mul (KN_differentiable L R).differentiableOn)
    rw [KN_zero, mul_one] at this
    exact this
  have hP2 : RI g (-R) R (-R) R = 2 * Real.pi * I * GX a X 0 := by
    have := RI_pole (H := fun z => GX a X z * KN L R z) hR hR le_rfl isOpen_univ (subset_univ _)
      ((GX_differentiable hmeas hbd hX1).mul (KN_differentiable L R)).differentiableOn
    rw [KN_zero, mul_one] at this
    exact this
  have hfc : ContinuousOn f ([[-δ, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((hG.continuousOn.mono (sdiff_subset.trans hDU)).mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hgc : ContinuousOn g ([[-R, R]] ×ℂ [[-R, R]] \ {0}) := by
    apply ContinuousOn.div ((GX_differentiable hmeas hbd hX1).continuous.continuousOn.mul
      (KN_differentiable L R).continuous.continuousOn) continuousOn_id
    intro z hz; exact hz.2
  have hR0 : R ≠ 0 := hR.ne'
  have hmR0 : (-R) ≠ 0 := by linarith
  have hmRm : (-R) ∈ [[-R, R]] := left_mem_uIcc
  have hRm : R ∈ [[-R, R]] := right_mem_uIcc
  have hRmD : R ∈ [[-δ, R]] := right_mem_uIcc
  have hRδ : -R ≤ -δ := by linarith
  -- integrability
  have fb1 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have fb2 : IntervalIntegrable (fun x : ℝ => f (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have ft1 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume (-δ) 0 :=
    ii_h hfc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have ft2 : IntervalIntegrable (fun x : ℝ => f (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hfc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have gb1 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hmRm hmR0)
  have gb2 : IntervalIntegrable (fun x : ℝ => g (x + ((-R : ℝ) : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hmRm hmR0)
  have gt1 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume (-R) 0 :=
    ii_h hgc (fun x hx => memh (uIcc_sub (by linarith) (by linarith) le_rfl hR.le hx) hRm hR0)
  have gt2 : IntervalIntegrable (fun x : ℝ => g (x + (R : ℂ) * I)) volume 0 R :=
    ii_h hgc (fun x hx => memh (uIcc_sub hR.le (by linarith) (by linarith) le_rfl hx) hRm hR0)
  have fr : IntervalIntegrable (fun y : ℝ => f ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hfc (fun y hy => memv hRmD hy hR0)
  have gr : IntervalIntegrable (fun y : ℝ => g ((R : ℂ) + y * I)) volume (-R) R :=
    ii_v hgc (fun y hy => memv hRm hy hR0)
  -- decomposition
  unfold RI at hP1 hP2
  rw [← intervalIntegral.integral_add_adjacent_intervals fb1 fb2,
    ← intervalIntegral.integral_add_adjacent_intervals ft1 ft2] at hP1
  rw [← intervalIntegral.integral_add_adjacent_intervals gb1 gb2,
    ← intervalIntegral.integral_add_adjacent_intervals gt1 gt2] at hP2
  have hA1 := intervalIntegral.integral_sub fb2 gb2
  have hA2 := intervalIntegral.integral_sub ft2 gt2
  have hA3 := intervalIntegral.integral_sub fr gr
  have key : 2 * Real.pi * I * (G 0 - GX a X 0) =
      ((∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))) -
        (∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))) +
        I * (∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I)))) +
      ((∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-δ)..0, f (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I))) -
      ((∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)) - (∫ x in (-R)..0, g (x + (R : ℂ) * I)) -
        I * (∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I))) := by
    rw [mul_sub, ← hP1, ← hP2, hA1, hA2, hA3]
    ring
  -- pointwise bounds
  have hRpos2 : 0 < R ^ 2 := by positivity
  have pA : ∀ z : ℂ, 0 < z.re → z.re ≤ R → |z.im| = R → ‖f z - g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1]; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1 hX1) (q_top hR h3 (by rw [abs_of_pos h1]; exact h2))
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    calc _ ≤ _ := this
      _ = 3 * B / R ^ 2 := by rw [abs_of_pos h1]; have := h1.ne'; field_simp
  have pAv : ∀ z : ℂ, z.re = R → |z.im| ≤ R → ‖f z - g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : 0 < z.re := h1 ▸ hR
    have e : f z - g z = (Gint a z - GX a X z) * KN L R z / z := by
      simp only [hfdef, hgdef, hGeq z h1']; ring
    rw [e]
    have := pt_gen (L := L) (R := R) (P := Gint a z - GX a X z) (z := z)
      (tail_bound_exp hmeas hbd h1' hX1) (q_box hR (by rw [h1, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_of_pos hR] at this; exact this) hR (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1]; field_simp
  have pH : ∀ z : ℂ, -R ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖g z‖ ≤ 3 * B / R ^ 2 := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨h1, by linarith⟩
    have hzn : R ≤ ‖z‖ := by rw [← h3]; exact abs_im_le_norm z
    rcases lt_or_eq_of_le h2 with h2 | h2
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
        (head_bound_exp hbd h2 hX1) (q_top hR h3 hzR) hzn hR (by positivity)
      calc _ ≤ _ := this
        _ = 3 * B / R ^ 2 := by
          rw [abs_of_neg h2]; have : z.re ≠ 0 := by linarith
          field_simp
    · have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z) le_rfl (q_top hR h3 hzR) hzn hR
        (by positivity)
      rw [h2] at this
      simp only [abs_zero, mul_zero, zero_div] at this
      exact this.trans (by positivity)
  have pHv : ∀ z : ℂ, z.re = -R → |z.im| ≤ R → ‖g z‖ ≤ 5 * B / R ^ 2 := by
    intro z h1 h3
    have h1' : z.re < 0 := by linarith
    have := pt_gen (L := L) (R := R) (P := GX a X z) (z := z)
      (head_bound_exp hbd h1' hX1) (q_box hR (by rw [h1, abs_neg, abs_of_pos hR]) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hR] at this; exact this) hR
      (by norm_num)
    calc _ ≤ _ := this
      _ = 5 * B / R ^ 2 := by rw [h1, neg_neg]; field_simp
  have pF : ∀ z : ℂ, -δ ≤ z.re → z.re ≤ 0 → |z.im| = R → ‖f z‖ ≤ 3 * M / (R ^ 2 * L) := by
    intro z h1 h2 h3
    have hzR : |z.re| ≤ R := abs_le.mpr ⟨by linarith, by linarith⟩
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨h1, by linarith⟩, abs_le.mp h3.le⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (z.re * L) :=
      mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP (q_top hR h3 hzR)
      (by rw [← h3]; exact abs_im_le_norm z) hR (by positivity)
    have hk := abs_mul_exp_le h2 hL
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 3 * M / R ^ 2 * (|z.re| * Real.exp (z.re * L)) := by field_simp
      _ ≤ 3 * M / R ^ 2 * (1 / L) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = 3 * M / (R ^ 2 * L) := by field_simp
  have pFv : ∀ z : ℂ, z.re = -δ → |z.im| ≤ R → ‖f z‖ ≤ 5 * M * Real.exp (-(δ * L)) / δ := by
    intro z h1 h3
    have hzD : z ∈ [[-δ, R]] ×ℂ [[-R, R]] := by
      rw [mem_reProdIm, uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
      exact ⟨⟨by linarith, by linarith⟩, abs_le.mp h3⟩
    have hP : ‖G z‖ * Real.exp (z.re * L) ≤ M * Real.exp (-(δ * L)) := by
      rw [h1, neg_mul]
      exact mul_le_mul_of_nonneg_right (hGM z hzD) (Real.exp_pos _).le
    have := pt_gen (L := L) (R := R) (P := G z) (z := z) hP
      (q_box hR (by rw [h1, abs_neg, abs_of_pos hδ]; exact hδR) h3)
      (by have := abs_re_le_norm z; rw [h1, abs_neg, abs_of_pos hδ] at this; exact this) hδ
      (by norm_num)
    calc ‖f z‖ = ‖G z * KN L R z / z‖ := rfl
      _ ≤ _ := this
      _ = 5 * M * Real.exp (-(δ * L)) / δ := by ring
  -- integral bounds
  have habsR : |(-R)| = R := by rw [abs_neg, abs_of_pos hR]
  have n1 : ‖∫ x in (0 : ℝ)..R, (f (x + ((-R : ℝ) : ℂ) * I) - g (x + ((-R : ℝ) : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2) (by simpa using habsR))
  have n2 : ‖∫ x in (0 : ℝ)..R, (f (x + (R : ℂ) * I) - g (x + (R : ℂ) * I))‖ ≤
      3 * B / R ^ 2 * (R - 0) :=
    nb hR.le (fun x hx => pA _ (by simpa using hx.1) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n3 : ‖∫ y in (-R)..R, (f ((R : ℂ) + y * I) - g ((R : ℂ) + y * I))‖ ≤
      5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pAv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n4 : ‖∫ x in (-δ)..0, f (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n5 : ‖∫ x in (-δ)..0, f (x + (R : ℂ) * I)‖ ≤ 3 * M / (R ^ 2 * L) * (0 - -δ) :=
    nb (by linarith) (fun x hx => pF _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n6 : ‖∫ y in (-R)..R, f (((-δ : ℝ) : ℂ) + y * I)‖ ≤
      5 * M * Real.exp (-(δ * L)) / δ * (R - -R) :=
    nb (by linarith) (fun y hy => pFv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have n7 : ‖∫ x in (-R)..0, g (x + ((-R : ℝ) : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simpa using habsR))
  have n8 : ‖∫ x in (-R)..0, g (x + (R : ℂ) * I)‖ ≤ 3 * B / R ^ 2 * (0 - -R) :=
    nb (by linarith) (fun x hx => pH _ (by simpa using hx.1.le) (by simpa using hx.2)
      (by simp [abs_of_pos hR]))
  have n9 : ‖∫ y in (-R)..R, g (((-R : ℝ) : ℂ) + y * I)‖ ≤ 5 * B / R ^ 2 * (R - -R) :=
    nb (by linarith) (fun y hy => pHv _ (by simp) (by simpa using abs_le.mpr ⟨hy.1.le, hy.2⟩))
  have hnorm : ‖2 * Real.pi * I * (G 0 - GX a X 0)‖ = 2 * Real.pi * ‖G 0 - GX a X 0‖ := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    simp
  rw [← hnorm, key]
  refine (norm9 _ _ _ _ _ _ _ _ _).trans ?_
  set e := Real.exp (-(δ * L)) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have c1 : 3 * B / R ^ 2 * (R - 0) = 3 * B / R := by field_simp; ring
  have c3 : 5 * B / R ^ 2 * (R - -R) = 10 * B / R := by field_simp; ring
  have c7 : 3 * B / R ^ 2 * (0 - -R) = 3 * B / R := by field_simp; ring
  have c4 : 3 * M / (R ^ 2 * L) * (0 - -δ) = 3 * M * δ / R ^ 2 / L := by field_simp; ring
  have c6 : 5 * M * e / δ * (R - -R) = 10 * M * R / δ * e := by field_simp; ring
  have hCL : (6 * M * δ / R ^ 2 + 10 * M * R / δ) / L =
      6 * M * δ / R ^ 2 / L + 10 * M * R / δ / L := add_div _ _ _
  have hCe : (6 * M * δ / R ^ 2 + 10 * M * R / δ) * e =
      6 * M * δ / R ^ 2 * e + 10 * M * R / δ * e := add_mul _ _ _
  have p1 : 0 ≤ 10 * M * R / δ / L := by positivity
  have p2 : 0 ≤ 6 * M * δ / R ^ 2 * e := by positivity
  have c32 : 32 * B / R = 3 * B / R + 3 * B / R + 10 * B / R + 3 * B / R + 3 * B / R +
      10 * B / R := by ring
  have c44 : 6 * M * δ / R ^ 2 / L = 3 * M * δ / R ^ 2 / L + 3 * M * δ / R ^ 2 / L := by ring
  linarith

end core

section newmanthm

variable {a : ℝ → ℝ} {B : ℝ}

/-- **Newman's analytic theorem** (Mellin form): if `a` is bounded and measurable on `[1,∞)` and
its Mellin transform `∫_1^∞ a(x) x^{-z-1} dx` extends holomorphically to an open set containing
`Re z ≥ 0`, then `∫_1^X a(x)/x dx` converges to the value at `0`. -/
theorem newman (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => GX a X 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hbd 1 le_rfl)
  have hpe : 0 < Real.pi * ε := mul_pos Real.pi_pos hε
  set R := 32 * (B + 1) / (Real.pi * ε) with hRdef
  have hR : 0 < R := by positivity
  obtain ⟨C, δ, hδ, hb⟩ := newman_core hmeas hbd hU hHP hG hGeq hR
  have hT : Tendsto (fun X => C / Real.log X + C * Real.exp (-(δ * Real.log X))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X => C / Real.log X) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have h2 : Tendsto (fun X => Real.exp (-(δ * Real.log X))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (Real.tendsto_log_atTop.const_mul_atTop hδ)
    simpa using h1.add (h2.const_mul C)
  have hev := (hT.eventually (gt_mem_nhds hpe)).and (eventually_gt_atTop (1 : ℝ))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨N, fun X hX => ?_⟩
  obtain ⟨hE, hX1⟩ := hN X hX
  have h32 : 32 * B / R < Real.pi * ε := by
    rw [hRdef, div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have := hb X hX1
  rw [dist_eq_norm, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-- Real form of Newman's theorem. -/
theorem newman_real (hmeas : Measurable a) (hbd : ∀ x, 1 ≤ x → |a x| ≤ B)
    {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hHP : ∀ z : ℂ, 0 ≤ z.re → z ∈ U)
    (hG : DifferentiableOn ℂ G U) (hGeq : ∀ z : ℂ, 0 < z.re → G z = Gint a z) :
    Tendsto (fun X => ∫ x in (1 : ℝ)..X, a x / x) atTop (𝓝 (G 0).re) := by
  have h := (Complex.continuous_re.tendsto _).comp (newman hmeas hbd hU hHP hG hGeq)
  refine h.congr (fun X => ?_)
  simp only [Function.comp, GX]
  have : ∀ x : ℝ, (a x : ℂ) * (x : ℂ) ^ (-(0 : ℂ) - 1) = ((a x / x : ℝ) : ℂ) := by
    intro x
    rw [neg_zero, zero_sub, cpow_neg_one]
    push_cast
    ring
  simp_rw [this, intervalIntegral.integral_ofReal, ofReal_re]

end newmanthm

/-  Tauberian step: convergence of `∫ (S(x)/x - c)/x` forces `S(x)/x → c` -/

section tauberian

theorem taub {S : ℝ → ℝ} {c l : ℝ} (hc : 0 < c) (hmono : Monotone S)
    (hI : Tendsto (fun X => ∫ x in (1 : ℝ)..X, (S x / x - c) / x) atTop (𝓝 l)) :
    Tendsto (fun x => S x / x) atTop (𝓝 c) := by
  set F : ℝ → ℝ := fun x => (S x / x - c) / x with hF
  set I : ℝ → ℝ := fun X => ∫ x in (1 : ℝ)..X, F x with hIdef
  have hii : ∀ p q : ℝ, 0 < p → 0 < q → IntervalIntegrable F volume p q := by
    intro p q hp hq
    have h0 : ∀ x ∈ [[p, q]], x ≠ 0 := by
      intro x hx
      rcases le_total p q with h | h
      · rw [uIcc_of_le h] at hx; linarith [hx.1]
      · rw [uIcc_of_ge h] at hx; linarith [hx.1]
    have h1 : IntervalIntegrable (fun x => S x * (x⁻¹ * x⁻¹)) volume p q :=
      (hmono.intervalIntegrable).mul_continuousOn
        ((continuousOn_inv₀.mono (fun x hx => h0 x hx)).mul
          (continuousOn_inv₀.mono (fun x hx => h0 x hx)))
    have h2 : IntervalIntegrable (fun x : ℝ => c * x⁻¹) volume p q :=
      (ContinuousOn.intervalIntegrable
        (continuousOn_const.mul (continuousOn_inv₀.mono (fun x hx => h0 x hx))))
    refine (h1.sub h2).congr ?_
    intro x _
    simp only [hF]
    ring
  have hdiff : ∀ p q : ℝ, 1 ≤ p → 1 ≤ q → I q - I p = ∫ x in p..q, F x := by
    intro p q hp hq
    exact intervalIntegral.integral_interval_sub_left (hii 1 q one_pos (by linarith))
      (hii 1 p one_pos (by linarith))
  have hC : ∀ μ : ℝ, 0 < μ → Tendsto (fun x => I (μ * x) - I x) atTop (𝓝 0) := by
    intro μ hμ
    have := (hI.comp (tendsto_id.const_mul_atTop hμ)).sub hI
    simpa using this
  -- upper bound
  have up : ∀ ε > 0, ∀ᶠ x in atTop, S x / x ≤ c + ε := by
    intro ε hε
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := (c + ε) / μ - c with hd
    have hdpos : 0 < d := by
      rw [hd, sub_pos, lt_div_iff₀ hμ0, hμ]
      field_simp
      nlinarith
    set κ := d * (μ - 1) / μ with hκ
    have hκpos : 0 < κ := by positivity
    obtain ⟨x, hxS, hxC, hx1⟩ :=
      (h.and_eventually (((hC μ hμ0).eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop 1))).exists
    have hx0 : 0 < x := by linarith
    have hxS' : (c + ε) * x < S x := by
      rw [not_le, lt_div_iff₀ hx0] at hxS; exact hxS
    have hxle : x ≤ μ * x := by nlinarith
    have hge : κ ≤ ∫ t in x..μ * x, F t := by
      have hm := intervalIntegral.integral_mono_on hxle
        (intervalIntegrable_const (c := d / (μ * x))) (hii x (μ * x) hx0 (by positivity)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans (le_of_eq ?_) hm
        rw [hκ]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : (c + ε) * x < S t := lt_of_lt_of_le hxS' (hmono ht.1)
        have h2 : d ≤ S t / t - c := by
          rw [hd, sub_le_sub_iff_right, div_le_div_iff₀ hμ0 ht0]
          have : (c + ε) * t ≤ (c + ε) * (μ * x) := by
            apply mul_le_mul_of_nonneg_left ht.2; linarith
          nlinarith
        have h3 : d / (μ * x) ≤ d / t := div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        have h4 : d / t ≤ (S t / t - c) / t := div_le_div_of_nonneg_right h2 ht0.le
        simp only [hF]
        linarith
    have := hdiff x (μ * x) hx1 (by nlinarith)
    simp only [hIdef] at hxC this
    linarith
  -- lower bound
  have lo : ∀ ε > 0, ε < c → ∀ᶠ x in atTop, c - ε ≤ S x / x := by
    intro ε hε hεc
    by_contra h
    rw [not_eventually] at h
    set μ := 1 + ε / (2 * c) with hμ
    have hμ1 : 1 < μ := by have : 0 < ε / (2 * c) := by positivity
                           linarith
    have hμ0 : 0 < μ := by linarith
    set d := c - (c - ε) * μ with hd
    have hdpos : 0 < d := by
      rw [hd, hμ]
      have : (c - ε) * (1 + ε / (2 * c)) = c - ε / 2 - ε ^ 2 / (2 * c) := by field_simp; ring
      rw [this]
      have : 0 < ε ^ 2 / (2 * c) := by positivity
      linarith
    set κ := d * (1 - μ⁻¹) with hκ
    have hκpos : 0 < κ := by
      have : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
      have : 0 < 1 - μ⁻¹ := by linarith
      positivity
    have hC' : Tendsto (fun y => I (μ⁻¹ * y) - I y) atTop (𝓝 0) := hC μ⁻¹ (inv_pos.mpr hμ0)
    obtain ⟨y, hyS, hyC, hy1⟩ :=
      (h.and_eventually ((hC'.eventually (eventually_lt_nhds hκpos)).and
        (eventually_ge_atTop μ))).exists
    have hy0 : 0 < y := by linarith
    set x := μ⁻¹ * y with hxdef
    have hx0 : 0 < x := by positivity
    have hx1 : 1 ≤ x := by
      rw [hxdef, ← div_eq_inv_mul, le_div_iff₀ hμ0]; linarith
    have hyx : y = μ * x := by rw [hxdef]; field_simp
    have hyS' : S y < (c - ε) * y := by
      rw [not_le, div_lt_iff₀ hy0] at hyS; exact hyS
    have hxle : x ≤ y := by rw [hyx]; nlinarith
    have hle : ∫ t in x..y, F t ≤ -κ := by
      have hm := intervalIntegral.integral_mono_on hxle (hii x y hx0 hy0)
        (intervalIntegrable_const (c := -d / y)) ?_
      · rw [intervalIntegral.integral_const, smul_eq_mul] at hm
        refine le_trans hm (le_of_eq ?_)
        rw [hκ, hyx]; field_simp
      · intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hSt : S t < (c - ε) * y := lt_of_le_of_lt (hmono ht.2) hyS'
        have hyt : y ≤ μ * t := by rw [hyx]; nlinarith [ht.1]
        have h2 : S t / t - c ≤ -d := by
          rw [hd, div_sub' ht0.ne', div_le_iff₀ ht0]
          have : (c - ε) * y ≤ (c - ε) * (μ * t) :=
            mul_le_mul_of_nonneg_left hyt (by linarith)
          nlinarith
        have h3 : (S t / t - c) / t ≤ -d / t := div_le_div_of_nonneg_right h2 ht0.le
        have h4 : -d / t ≤ -d / y := by
          rw [neg_div, neg_div, neg_le_neg_iff]
          exact div_le_div_of_nonneg_left hdpos.le ht0 ht.2
        simp only [hF]
        linarith
    have := hdiff x y hx1 (by linarith)
    simp only [hIdef] at hyC this
    linarith
  rw [tendsto_order]
  constructor
  · intro a' ha'
    set ε := min ((c - a') / 2) (c / 2) with hε
    have hε0 : 0 < ε := lt_min (by linarith) (by linarith)
    have hεc : ε < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hεa : ε < c - a' := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    filter_upwards [lo ε hε0 hεc] with x hx
    linarith
  · intro a' ha'
    filter_upwards [up ((a' - c) / 2) (by linarith)] with x hx
    linarith

end tauberian

/-  Primes in arithmetic progressions and the Prime Number Theorem -/

section application

open ArithmeticFunction ArithmeticFunction.vonMangoldt DirichletCharacter

variable {q : ℕ}

/-- Chebyshev's `ψ` restricted to the residue class `b` mod `q`. -/
noncomputable def psiAP (b : ZMod q) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, residueClass b k

theorem psiAP_nonneg (b : ZMod q) (x : ℝ) : 0 ≤ psiAP b x :=
  Finset.sum_nonneg fun k _ => residueClass_nonneg b k

theorem psiAP_mono (b : ZMod q) : Monotone (psiAP b) := by
  intro x y hxy
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor hxy))
  intro k _ _; exact residueClass_nonneg b k

theorem Icc_one_eq_Ioc_zero (n : ℕ) : Finset.Icc 1 n = Finset.Ioc 0 n := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega

theorem psiAP_le (b : ZMod q) {x : ℝ} (hx : 0 ≤ x) : psiAP b x ≤ (Real.log 4 + 4) * x := by
  refine le_trans ?_ (Chebyshev.psi_le_const_mul_self hx)
  rw [Chebyshev.psi, psiAP, Icc_one_eq_Ioc_zero]
  exact Finset.sum_le_sum fun k _ => residueClass_le b k

theorem psiAP_measurable (b : ZMod q) : Measurable (psiAP b) :=
  (measurable_from_nat (f := fun n => ∑ k ∈ Finset.Icc 1 n, residueClass b k)).comp
    Nat.measurable_floor

theorem psiAP_div_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x| ≤ Real.log 4 + 4 := by
  have hx0 : 0 < x := by linarith
  rw [abs_of_nonneg (div_nonneg (psiAP_nonneg b x) hx0.le), div_le_iff₀ hx0]
  exact psiAP_le b hx0.le

theorem A_bound (b : ZMod q) {x : ℝ} (hx : 1 ≤ x) :
    |psiAP b x / x - (q.totient : ℝ)⁻¹| ≤ Real.log 4 + 4 + (q.totient : ℝ)⁻¹ := by
  have h1 := psiAP_div_bound b hx
  have h2 : 0 ≤ (q.totient : ℝ)⁻¹ := by positivity
  calc _ ≤ |psiAP b x / x| + |(q.totient : ℝ)⁻¹| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg h2]; linarith

theorem A_measurable (b : ZMod q) :
    Measurable (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) :=
  ((psiAP_measurable b).div measurable_id).sub measurable_const

variable [NeZero q]

/-- The open set on which the auxiliary function is holomorphic (shifted by one). -/
def Uq (q : ℕ) [NeZero q] : Set ℂ :=
  {z | z + 1 ≠ 0} ∩ {z | LFunctionTrivChar₁ q (z + 1) ≠ 0} ∩
    ⋂ χ ∈ {χ : DirichletCharacter ℂ q | χ ≠ 1}, {z | LFunction χ (z + 1) ≠ 0}

theorem Uq_open : IsOpen (Uq q) := by
  refine ((isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun ((differentiable_LFunctionTrivChar₁ q).continuous.comp (by fun_prop))
      continuous_const)).inter ?_
  refine Set.Finite.isOpen_biInter (Set.toFinite _) fun χ hχ => ?_
  exact isOpen_ne_fun ((differentiable_LFunction hχ).continuous.comp (by fun_prop))
    continuous_const

theorem LFunctionTrivChar₁_ne_zero {s : ℂ} (hs : 1 ≤ s.re) : LFunctionTrivChar₁ q s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · exact LFunctionTrivChar₁_apply_one_ne_zero q
  · simp only [LFunctionTrivChar₁, Function.update_of_ne h1]
    exact mul_ne_zero (sub_ne_zero.mpr h1) (LFunction_ne_zero_of_one_le_re 1 (.inr h1) hs)

theorem mem_Uq {z : ℂ} (hz : 0 ≤ z.re) : z ∈ Uq q := by
  have hs : 1 ≤ (z + 1).re := by simp; linarith
  refine ⟨⟨?_, LFunctionTrivChar₁_ne_zero hs⟩, ?_⟩
  · intro h; have := congrArg Complex.re h; simp at this; linarith
  · simp only [mem_iInter₂, mem_ofPred_eq]
    intro χ hχ
    exact LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs

/-- The shifted auxiliary function `(Aux(z+1) - 1/φ(q)) / (z+1)`. -/
noncomputable def Gq (b : ZMod q) (z : ℂ) : ℂ :=
  (LFunctionResidueClassAux b (z + 1) - (q.totient : ℂ)⁻¹) / (z + 1)

theorem aux_differentiableAt (b : ZMod q) {s : ℂ} (h1 : LFunctionTrivChar₁ q s ≠ 0)
    (h2 : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → LFunction χ s ≠ 0) :
    DifferentiableAt ℂ (LFunctionResidueClassAux b) s := by
  unfold LFunctionResidueClassAux
  apply DifferentiableAt.const_mul
  apply DifferentiableAt.sub
  · apply DifferentiableAt.div _ (differentiable_LFunctionTrivChar₁ q s) h1
    exact (((differentiable_LFunctionTrivChar₁ q).analyticAt s).deriv.differentiableAt).neg
  · apply DifferentiableAt.fun_sum
    intro χ hχ
    have hχ1 : χ ≠ 1 := by simpa using hχ
    apply DifferentiableAt.div _ (differentiable_LFunction hχ1 s) (h2 χ hχ1)
    exact (((differentiable_LFunction hχ1).analyticAt s).deriv.differentiableAt).const_mul _

theorem Gq_differentiableOn (b : ZMod q) : DifferentiableOn ℂ (Gq b) (Uq q) := by
  intro z hz
  obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
  simp only [mem_iInter₂, mem_ofPred_eq] at hz1 hz2 hz3
  apply DifferentiableAt.differentiableWithinAt
  unfold Gq
  have hD : DifferentiableAt ℂ
      (fun w => LFunctionResidueClassAux b (w + 1) - (q.totient : ℂ)⁻¹) z :=
    ((aux_differentiableAt b hz2 hz3).comp z (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + 1) z)).sub_const _
  exact hD.div (by fun_prop) hz1

theorem Gq_eq (b : ZMod q) (hb : IsUnit b) {z : ℂ} (hz : 0 < z.re) :
    Gq b z = Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z := by
  set s := z + 1 with hsdef
  have hs : 1 < s.re := by simp [hsdef]; linarith
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have hs0 : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hre : (-z - 1).re < -1 := by simp; linarith
  have I1 : IntegrableOn (fun t : ℝ => ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    integrableOn_integrand ((psiAP_measurable b).div measurable_id)
      (fun x hx => psiAP_div_bound b hx) hz le_rfl
  have I2 : IntegrableOn (fun t : ℝ => ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt hre one_pos).const_mul _
  have h1 : Gint (fun x => psiAP b x / x - (q.totient : ℝ)⁻¹) z =
      (∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)) -
        ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) := by
    unfold Gint
    rw [← integral_sub I1 I2]
    congr 1; ext t; push_cast; ring
  have h2 : ∫ t in Ioi (1 : ℝ), ((q.totient : ℝ)⁻¹ : ℂ) * (t : ℂ) ^ (-z - 1) =
      ((q.totient : ℝ)⁻¹ : ℂ) / z := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt hre one_pos]
    simp only [ofReal_one, one_cpow, sub_add_cancel]
    field_simp
  have h3 : ∫ t in Ioi (1 : ℝ), ((psiAP b t / t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, ((residueClass b k : ℝ) : ℂ)) *
        (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by simp at ht; linarith)
    have e : -(s + 1) = (-z - 1) - 1 := by rw [hsdef]; ring
    simp only [e, cpow_sub _ _ ht0, cpow_one, psiAP]
    push_cast
    field_simp
  have hS : LSeriesSummable (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re
      ((abscissaOfAbsConv_residueClass_le_one b).trans_lt (by exact_mod_cast hs))
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound (Real.log 4 + 4) (Eventually.of_forall fun n => ?_)
    have e : (∑ k ∈ Finset.Icc 1 n, (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) k) = ((psiAP b n : ℝ) : ℂ) := by
      simp [psiAP, Nat.floor_natCast]
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (psiAP_nonneg b _),
      Real.rpow_one, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact psiAP_le b (Nat.cast_nonneg _)
  have h4 := LSeries_eq_mul_integral (fun n : ℕ => ((residueClass b n : ℝ) : ℂ)) zero_le_one hs hS hO
  have h5 := eqOn_LFunctionResidueClassAux hb (show s ∈ {s : ℂ | 1 < s.re} from hs)
  simp only at h5
  have hsz : s - 1 = z := by rw [hsdef]; ring
  rw [hsz] at h5
  rw [h1, h2, h3]
  unfold Gq
  rw [← hsdef, h5, h4]
  push_cast
  field_simp
  ring

/-- **Prime number theorem in arithmetic progressions**: `ψ(x; q, b) / x → 1/φ(q)`. -/
theorem tendsto_psiAP (b : ZMod q) (hb : IsUnit b) :
    Tendsto (fun x => psiAP b x / x) atTop (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : 0 < (q.totient : ℝ)⁻¹ := by
    have : 0 < q.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
    positivity
  exact taub hc (psiAP_mono b)
    (newman_real (A_measurable b) (fun x hx => A_bound b hx) Uq_open (fun z hz => mem_Uq hz)
      (Gq_differentiableOn b) (fun z hz => Gq_eq b hb hz))

end application

/-  The Prime Number Theorem -/

section pnt

theorem psiAP_one (x : ℝ) : psiAP (1 : ZMod 1) x = Chebyshev.psi x := by
  rw [psiAP, Chebyshev.psi, Icc_one_eq_Ioc_zero]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact Set.indicator_of_mem (s := {n : ℕ | (n : ZMod 1) = 1}) (Subsingleton.elim _ _) _

/-- `ψ(x) / x → 1`. -/
theorem tendsto_psi_div : Tendsto (fun x => Chebyshev.psi x / x) atTop (𝓝 1) := by
  have := tendsto_psiAP (q := 1) (1 : ZMod 1) isUnit_one
  simpa [psiAP_one] using this

/-- `θ(x) / x → 1`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-59653.R1.H1.lean#L1128-L1146 (via LTS Wiki)
theorem tendsto_theta_div : Tendsto (fun x => Chebyshev.theta x / x) atTop (𝓝 1) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have h0 : Tendsto (fun x => (Chebyshev.psi x - Chebyshev.theta x) / x) atTop (𝓝 0) := by
    have hlim : Tendsto (fun x : ℝ => C / Real.sqrt x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact div_nonneg (sub_nonneg.mpr (Chebyshev.theta_le_psi x)) hx.le
    · filter_upwards [eventually_gt_atTop 0] with x hx
      have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc (Chebyshev.psi x - Chebyshev.theta x) / x ≤ C * Real.sqrt x / x :=
            div_le_div_of_nonneg_right (hC x) hx.le
        _ = C / Real.sqrt x := by
            rw [div_eq_div_iff hx.ne' hs.ne', mul_assoc, hsq]
  have := tendsto_psi_div.sub h0
  simp only [sub_zero] at this
  refine this.congr fun x => ?_
  ring

end pnt
end OMAPNT
end kitPNT

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos50.erdos_50_singular.lean (via LTS Wiki)

/-
Adapted for the pinned Lean and Mathlib versions from the Apache-2.0 project
https://github.com/ChironTheCentaur/rh-lab-erdos50/tree/5f908e5325b283e6449a224a197a42a35c9458fb
Copyright 2026 Sky (ChironTheCentaur). Mathematical result due to Paul Erdős.
The bundled Zeta23 development is Copyright 2026 Anthropic, PBC, Apache-2.0.
Its Euler–Maclaurin and Mertens modules derive from PrimeNumberTheoremAnd
and Mathlib under Apache-2.0 with original notices below.
License: https://www.apache.org/licenses/LICENSE-2.0
-/
-- Zeta23.FromPNTPlus.EulerMaclaurin
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 6a380f0c4658c04a420a9eb00b1ed62a1e3fde01 (tag v4.32.2), file
PrimeNumberTheoremAnd/EulerMaclaurin.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Local modifications: none (verbatim copy).
New in the v4.32.2 port set: upstream split this file's content (the first-order
Euler–Maclaurin section: B1 ... sum_eq_integral_add_integral_deriv) out of
PrimeNumberTheoremAnd/Mertens.lean, where our original v4.29.0 port carried it
inside Zeta23/FromPNTPlus/Mertens.lean; that file now imports this one instead.
Added when the project moved to Lean v4.32.2 / Mathlib 905b95818eb32af7874a58b427f50c1711a5e96c.
Modified 2026 by Anthropic PBC.
-/


/- We prove the 1st order Euler-Maclaurin formula by specialising Abel summation and manipulating integrals. -/


open Finset Interval MeasureTheory

variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}








end

-- Zeta23.FromPNTPlus.Mertens
section
/-
Ported from https://github.com/AlexKontorovich/PrimeNumberTheoremAnd
at commit 10e1218932db7e2432aa5881d750acb819e91f19, file
PrimeNumberTheoremAnd/Mertens.lean.
Copyright the PrimeNumberTheoremAnd contributors; Apache License 2.0
(http://www.apache.org/licenses/LICENSE-2.0).
Original authors per that project's blueprint (Euler–Maclaurin and Mertens
sections drawn from Leo Goldmakher, "A quick proof of Mertens' theorem",
https://web.williams.edu/Mathematics/lg5/mertens.pdf).

Declarations ported (source lines 1–371):
  Mertens.sum_Ioc_one_eq_sum_Ioc_zero, Mertens.sum_log_eq, Mertens.sum_log_le,
  Mertens.integral_log_le, Mertens.sum_log_ge, Mertens.sum_log_eq_log_factorial,
  Mertens.sum_log_eq_sum_mangoldt, Mertens.E₁Λ, Mertens.sum_mangoldt_div_eq,
  Mertens.E₁Λ.ge, Mertens.E₁Λ.le, Mertens.sum_mangoldt_div_eq_log,
  Mertens.E₁Λ.bounded'.

Local modifications:
  * the source's `section EulerMaclaurin` (B1 ... sum_eq_integral_add_integral_deriv)
    now lives in Zeta23/FromPNTPlus/EulerMaclaurin.lean (re-ported from upstream
    v4.32.2, where that section was split out of Mertens.lean into its own file),
    imported here;
  * dropped `import Architect` and all `@[blueprint ...]` attributes and
    `blueprint_comment` blocks (blueprint tooling we do not vendor); statement
    text retained as plain docstrings on the main theorems;
  * dropped three root-level helpers unused by the ported region (each is
    referenced only past our truncation point): Filter.EventuallyEq.iff_eventually,
    Real.inv_log_eq_o_one, Real.one_eq_o_log_log — nothing is injected into the
    Real or Filter namespaces by this file;
  * dropped a stray `#check ArithmeticFunction.vonMangoldt_sum`;
  * truncated after E₁Λ.bounded' (everything later — the unfinished E₁Λ.bounded,
    the prime-form/second/third theorems — is not ported; no placeholder enters);
  * added the closing `end Mertens`.
Modified 2026 by Anthropic PBC.
-/




namespace Mertens


open Real Finset Filter Asymptotics
open ArithmeticFunction hiding log



/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≤ x log x`. -/
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)


lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]

/-- For any `x ≥ 1`, `∑ n ≤ x, log n ≥ x log x - 2x`. -/
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]



/-- For any `x`, `∑ n ≤ x, log n = ∑ d ≤ x, Λ(d) ⌊x/d⌋`. -/
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]

/-- The remainder term in Mertens' first theorem (von Mangoldt form): `E₁Λ x = ∑ d ≤ x, Λ(d)/d - log x`. -/
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x


/-- For any `x ≥ 1`, `E₁Λ x ≥ -2`. -/
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by positivity)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring


/-- For any `x ≥ 1`, `E₁Λ x ≤ log 4 + 4`. -/
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring

/-- Mertens' first theorem (von Mangoldt form): for `x ≥ 1`, `|∑ d ≤ x, Λ(d)/d - log x| ≤ log 4 + 4`. -/
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]


end Mertens
end

-- Zeta23.Defs
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Defs.lean — fixed data of the paper.

Reference text: the paper "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line". Bracketed labels [eq:foo] below are the paper's own labels.

Design (ζ-free abstract layer): nothing in this file mentions
riemannZeta. The zeros enter only through the abstract structure ZeroConfig
("every locally finite multiset of points in the strip 0<β<1 that is invariant under ρ ↦ 1−ρ̄",
paper end of §4). Only Zeta23/Statement.lean instantiates ZeroConfig from Mathlib's ζ.
-/

open scoped BigOperators ArithmeticFunction
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## 0. Fourier convention dictionary  [Notation], [subsec:weil]

Paper: "Fourier transforms are f̂(τ) := ∫_ℝ f(u) e^{iτu} du, so that ∫ f ḡ = (1/2π) ∫ f̂ conj(ĝ)
and (f∗g)^ = f̂ ĝ."  and  "For f ∈ C_c²(ℝ) put h_f(z) := f̂(z) = ∫ f(u) e^{izu} du, an entire
function".  Mathlib's Real.fourierIntegral 𝓕 is ∫ f(v) e^{−2πi v ξ} dv, so for real τ:
    paperFT f τ = 𝓕 f (−τ / (2π)).
All paper-side statements use paperFT; conversion to 𝓕 happens only inside proofs. -/


/- ## 1. Scalars depending on T only  [Notation], [eq:RvM], [eq:Fdef] -/









/- ## 2. The densities μ, Π_X, P_X, ν_X  [eq:mudef]–[eq:nudef]

Paper, verbatim: "Define, for τ ∈ ℝ and X = e^L > 1, s := 1/2 + iτ,
  μ(τ)   := (1/2π) Re Γ'/Γ(1/4 + iτ/2) − (log π)/(2π),                      [eq:mudef]
  Π_X(τ) := 1/(2π(1/4+τ²)) + (1/π) Re (X^s − 1)/s,                           [eq:Pidef]
  P_X(τ) := −(1/π) Σ_{n≤X} Λ(n)/√n · cos(τ log n),                           [eq:Pdef]
  ν_X    := μ + Π_X + P_X."                                                   [eq:nudef]
-/





/- ## 3. Abstract zero configurations  [Results], [subsec:weil], §4 closing paragraph -/




namespace ZeroConfig

variable (Z : ZeroConfig)












end ZeroConfig

/- ## 4. The test family  [subsec:family] -/




namespace Params

variable (P : Params) (T : ℝ)





















/- ### The prime-side matrix (second expression in [eq:Gdef]) -/







end Params

/- ### The zero-side matrices  [eq:Gdef] first expression, [eq:AE], §4 Block structure -/

namespace ZeroConfig









end ZeroConfig

end Zeta23
end
end

-- Zeta23.Hypotheses
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Hypotheses.lean — the hypothesis ("axiom") boundary.

Canonical text: the paper.

PRINCIPLE: the fields of PaperInputs are PUBLISHED, CLASSICAL inputs,
stated in the paper's own form with the paper's equation labels. Everything the paper itself derives
(lem:poisson, prop:block, prop:tail, [eq:PiPfacts], [eq:Bdef], prop:trace, thm:traces, §6, taper facts
[eq:phinorms]–[eq:psiints], …) is a proof obligation and must NOT be added here. There are NO Lean
axiom declarations anywhere in this project: hypotheses are fields of the Prop-valued structure
PaperInputs, which every headline theorem takes as an explicit argument, so #print axioms stays at
{propext, Classical.choice, Quot.sound} and the trust boundary is exactly this file.

Every field below: docstring = paper label + verbatim paper statement + literature source + any
deviation in shape (∃-constant form unless the constant is load-bearing).
-/

open scoped BigOperators ArithmeticFunction ComplexConjugate ContDiff
open Complex MeasureTheory Set

noncomputable section

namespace Zeta23

/- ## H-EF — Weil's explicit formula in the paper's spectral form  [prop:EF], [eq:EF], [eq:Wdef] -/


/- ## H-RvM — Riemann–von Mangoldt + local zero count  [eq:RvM], [prop:tail] first line -/


/- ## H-cheb — Chebyshev–Mertens  [lem:cheb], [eq:cheb1], [eq:cheb2] -/


/- ## H-MV — Montgomery–Vaughan weighted Hilbert inequality  [lem:MV] -/


/- ## H-Γ — Stirling-type facts for μ  [eq:mufacts], [eq:muints] -/


/- ## The bundle -/


end Zeta23
end
end

-- Zeta23.Chebyshev
section
/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
/-
Zeta23/Chebyshev.lean — discharge of the Chebyshev-type hypothesis H-cheb.

Paper: "More than two thirds of the zeros of the Riemann zeta function lie on
the critical line", Lemma [lem:cheb], displays [eq:cheb1]–[eq:cheb2]:

  "For x ≥ 2,
     Σ_{n≤x} Λ(n) ≪ x,   Σ_{n≤x} Λ(n)/√n ≤ 3√x  (x ≥ x₀),
     Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x,   Σ_{n≤x} Λ(n)² ≪ x log x,    [eq:cheb1]
     Σ_{n≤x} Λ(n)²/n = (log x)²/2 + O(log x),
     Σ_{n≤x} Λ(n)²/n (log x − log n) = (log x)³/6 + O((log x)²).       [eq:cheb2]"

H-cheb is classical [MV07 §2.2].  All sums here run over n ∈ Finset.Ioc 0 ⌊x⌋₊,
matching Mathlib's `Chebyshev.psi`.  The ≪-bounds are stated with explicit
existential constants; the paper's "≤ 3√x eventually" is provided in the robust
∃-constant form (the constant is not load-bearing downstream — [eq:Bdef] only
needs *some* B = l + C√X).

The two [eq:cheb2] asymptotics need Mertens' first theorem
Σ_{n≤x} Λ(n)/n = log x + O(1), which is not in Mathlib; it is supplied by
`mertensFirst` below, via Zeta23/FromPNTPlus/Mertens.lean.

Everything else comes from Mathlib (NumberTheory.Chebyshev ψ-bounds +
elementary induction/splitting arguments).
-/

namespace Zeta23
namespace Cheb

open Finset Real Chebyshev
open ArithmeticFunction hiding log
open scoped Nat.Prime

/- ## [eq:cheb1], first bound: Σ_{n≤x} Λ(n) ≪ x -/


/- ## [eq:cheb1], second bound: Σ_{n≤x} Λ(n)/√n ≪ √x -/


section Cheb1b

open MeasureTheory intervalIntegral





end Cheb1b





/- ## [eq:cheb1], third bound: Σ_{n≤x} Λ(n)/(√n log n) ≪ √x/log x -/



/- ## [eq:cheb1], fourth bound: Σ_{n≤x} Λ(n)² ≪ x log x -/



/- ## [eq:cheb2]: the two Mertens-type asymptotics

Mertens' first theorem Σ_{n≤x} Λ(n)/n = log x + O(1) is supplied by
`Mertens.sum_mangoldt_div_eq_log` (see
Zeta23/FromPNTPlus/Mertens.lean), so both [eq:cheb2] bounds are unconditional. -/

section Cheb2

open MeasureTheory

/-- Mertens' first theorem (von Mangoldt form): |Σ_{n≤x} Λ(n)/n − log x| ≤ log 4 + 4
for x ≥ 1.  Paper [lem:cheb] cites it as "Mertens' formula"; classical [MV07 §2.2]. -/
theorem mertensFirst {x : ℝ} (hx : 1 ≤ x) :
    |(∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / n) - Real.log x| ≤ Real.log 4 + 4 :=
  Mertens.sum_mangoldt_div_eq_log hx
















/- ### The proper-prime-power defect

[lem:cheb] proof: "Σ_{n≤x} Λ(n)²/n = Σ_{n≤x} Λ(n) log n/n + O(1) (the two differ
only at proper prime powers)".  The defect Σ_{n≤x} Λ(n)(log n − Λ(n))/n is
supported on prime powers pᵏ with k ≥ 2, where its value is (k−1)log²p/pᵏ;
summing over all p, k bounds it by an absolute constant. -/















end Cheb2

end Cheb
end Zeta23
end

-- LeanClassics.MertensSecond
section
/-
Mertens' first and second theorems over primes:
  ∑_{p ≤ x} log p / p = log x + O(1),
  ∑_{p ≤ x} 1/p = log log x + B + O(1/log x) for a constant B.

Proof. zeta23 has the first theorem in von Mangoldt form, |∑_{n ≤ x} Λ(n)/n − log x| ≤ log 4 + 4
(`Zeta23.Cheb.mertensFirst`). Abel summation of e(n) = Λ(n) − 1_prime(n) log n against 1/t, whose partial sums
are ψ − θ = O(√t) (Mathlib's `Chebyshev.psi_sub_theta_le_mul_sqrt`), shows the prime powers p^k with
k ≥ 2 contribute O(1). Abel summation of c(p) = log p/p against 1/log t then gives
  ∑_{p ≤ x} 1/p = S(x)/log x + ∫₂ˣ S(t)/(t log²t) dt,  S(t) = ∑_{p ≤ t} log p/p = log t + R(t), |R| ≤ K,
and ∫₂ˣ dt/(t log t) = log log x − log log 2, while ∫ R(t)/(t log²t) converges on (2, ∞) with tail
≤ K/log x since ∫ₓ^∞ dt/(t log²t) = 1/log x.
-/

open Real Finset Filter Asymptotics MeasureTheory Set
open ArithmeticFunction hiding log

noncomputable section

namespace LeanClassics.MertensSecond

/-- `c(n) = log n / n` on primes, `0` otherwise. -/
def c (n : ℕ) : ℝ := if n.Prime then Real.log n / n else 0

/-- `e(n) = Λ(n) − 1_prime(n) log n`. -/
def e (n : ℕ) : ℝ := ArithmeticFunction.vonMangoldt n - if n.Prime then Real.log n else 0

/-- `S(t) = ∑_{p ≤ t} log p / p`. -/
def S (t : ℝ) : ℝ := ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

lemma e_sum (t : ℝ) : ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, e k = Chebyshev.psi t - Chebyshev.theta t := by
  rw [Chebyshev.psi_eq_sum_Icc, Chebyshev.theta_eq_sum_Icc, Finset.sum_filter, ← Finset.sum_sub_distrib]
  rfl


/-- `0 ≤ ψ − θ ≤ C √t` with `C ≥ 0`. -/
lemma psi_sub_theta_bound : ∃ C, 0 ≤ C ∧ ∀ t, 0 ≤ t →
    0 ≤ Chebyshev.psi t - Chebyshev.theta t ∧ Chebyshev.psi t - Chebyshev.theta t ≤ C * √t := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  refine ⟨max C 0, le_max_right _ _, fun t ht => ⟨by linarith [Chebyshev.theta_le_psi t], ?_⟩⟩
  exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))

/-- Prime powers `p^k`, `k ≥ 2`, contribute `O(1)` to `∑ Λ(n)/n`. -/
lemma lambda_sub_S_bound : ∃ D, ∀ x : ℝ, 2 ≤ x →
    |(∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x| ≤ D := by
  obtain ⟨C, hC0, hC⟩ := psi_sub_theta_bound
  refine ⟨3 * C, fun x hx => ?_⟩
  have hx0 : 0 < x := by linarith
  have habel := sum_mul_eq_sub_integral_mul₁ e (f := fun t : ℝ => t⁻¹)
    (by simp [e]) (by simp [e]) x
    (fun t ht => differentiableAt_inv (by linarith [ht.1]))
    (by
      refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := by linarith [ht.1]
      refine ContinuousAt.continuousWithinAt ?_
      have : deriv (fun t : ℝ => t⁻¹) = fun t => -(t ^ 2)⁻¹ := funext fun _ => deriv_inv
      rw [this]
      exact (((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt).inv₀
        (pow_ne_zero 2 ht0)).neg)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ((k : ℝ)⁻¹) * e k
      = (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k) - S x := by
    rw [S, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [e, c]
    split_ifs <;> ring
  rw [hlhs] at habel
  simp only [e_sum] at habel
  rw [habel]
  -- the boundary term
  have hb := hC x hx0.le
  have h1 : |x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x)| ≤ C := by
    rw [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hx0.le) hb.1), inv_mul_le_iff₀ hx0]
    have hs : √x ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [hb.2, mul_le_mul_of_nonneg_left hs hC0]
  -- the integral term
  have hint : IntegrableOn (fun t : ℝ => C * t ^ (-(3 : ℝ) / 2)) (Set.Ioc 2 x) := by
    have := (intervalIntegral.intervalIntegrable_rpow (μ := volume) (r := -(3 : ℝ) / 2) (a := 2) (b := x)
      (Or.inr (by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]))).const_mul C
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp this
  have h2 : ‖∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t
      * (Chebyshev.psi t - Chebyshev.theta t)‖ ≤ ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) := by
    refine norm_integral_le_of_norm_le hint ?_
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := by linarith [ht.1]
    have hbt := hC t ht0.le
    rw [deriv_inv, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg hbt.1]
    calc (t ^ 2)⁻¹ * (Chebyshev.psi t - Chebyshev.theta t) ≤ (t ^ 2)⁻¹ * (C * √t) :=
          mul_le_mul_of_nonneg_left hbt.2 (by positivity)
      _ = C * t ^ (-(3 : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, show -(3 : ℝ) / 2 = 1 / 2 - 2 by norm_num,
            Real.rpow_sub ht0, Real.rpow_two]
          field_simp
  have h3 : ∫ t in Set.Ioc 2 x, C * t ^ (-(3 : ℝ) / 2) ≤ 2 * C := by
    rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by norm_num, by rw [Set.uIcc_of_le hx]; intro h; linarith [h.1]⟩)]
    have hx' : 0 ≤ x ^ (-(3 : ℝ) / 2 + 1) := Real.rpow_nonneg hx0.le _
    have h2' : (2 : ℝ) ^ (-(3 : ℝ) / 2 + 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
    have e : (x ^ (-(3 : ℝ) / 2 + 1) - 2 ^ (-(3 : ℝ) / 2 + 1)) / (-(3 : ℝ) / 2 + 1)
        = 2 * (2 ^ (-(3 : ℝ) / 2 + 1) - x ^ (-(3 : ℝ) / 2 + 1)) := by ring
    rw [e]
    nlinarith
  rw [Real.norm_eq_abs] at h2
  have := abs_sub (x⁻¹ * (Chebyshev.psi x - Chebyshev.theta x))
    (∫ t in Set.Ioc 2 x, deriv (fun t : ℝ => t⁻¹) t * (Chebyshev.psi t - Chebyshev.theta t))
  linarith

/-- **Mertens' first theorem over primes**: `∑_{p ≤ x} log p / p = log x + O(1)`. -/
theorem S_sub_log_bound : ∃ K, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K := by
  obtain ⟨D, hD⟩ := lambda_sub_S_bound
  refine ⟨Real.log 4 + 4 + |D|, by positivity, fun x hx => ?_⟩
  have h1 := Zeta23.Cheb.mertensFirst (x := x) (by linarith)
  have hIcc : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt k / k
      = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le _)]; simp
  have h2 := hD x hx
  rw [hIcc] at h2
  have := abs_sub_le (S x) (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n / n)
    (Real.log x)
  rw [abs_sub_comm] at h2
  linarith [le_abs_self D]


/- ### Mertens' second theorem -/

lemma S_measurable : Measurable S := by
  have : S = (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k) ∘ (fun t : ℝ => ⌊t⌋₊) := rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma hasDerivAt_neg_inv_log {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -(Real.log t)⁻¹) (t⁻¹ / Real.log t ^ 2) t := by
  have hl := (Real.log_pos ht).ne'
  have := ((Real.hasDerivAt_log (by linarith)).inv hl).neg
  exact this.congr_deriv (by ring)

lemma tendsto_neg_inv_log : Tendsto (fun t => -(Real.log t)⁻¹) atTop (nhds 0) := by
  simpa using (tendsto_log_atTop.inv_tendsto_atTop).neg

lemma integrableOn_tail {x : ℝ} (hx : 1 < x) :
    IntegrableOn (fun t => t⁻¹ / Real.log t ^ 2) (Ioi x) :=
  integrableOn_Ioi_deriv_of_nonneg ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log

lemma integral_tail {x : ℝ} (hx : 1 < x) :
    ∫ t in Ioi x, t⁻¹ / Real.log t ^ 2 = (Real.log x)⁻¹ := by
  rw [integral_Ioi_of_hasDerivAt_of_nonneg
    ((hasDerivAt_neg_inv_log hx).continuousAt.continuousWithinAt)
    (fun t ht => hasDerivAt_neg_inv_log (hx.trans ht))
    (fun t ht => by have : 0 < t := (by linarith [show x < t from ht]); positivity)
    tendsto_neg_inv_log]
  ring

/-- `h(t) = R(t)/(t log²t)` with `R = S − log`. -/
def h (t : ℝ) : ℝ := t⁻¹ * (S t - Real.log t) / Real.log t ^ 2

lemma h_measurable : Measurable h :=
  (measurable_inv.mul (S_measurable.sub Real.measurable_log)).div (Real.measurable_log.pow_const 2)

lemma integrableOn_h {K : ℝ} (hK : ∀ x : ℝ, 2 ≤ x → |S x - Real.log x| ≤ K) {x : ℝ} (hx : 2 ≤ x) :
    IntegrableOn h (Ioi x) := by
  refine Integrable.mono' ((integrableOn_tail (by linarith)).const_mul K)
    h_measurable.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := by linarith [show x < t from ht]
  have hl : 0 < Real.log t := Real.log_pos (by linarith)
  rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
    abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc', mul_comm K]
  rw [mul_div_assoc, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (hK t ht2) (by positivity)) (inv_nonneg.mpr (by linarith))

/-- Mertens' second theorem with an explicit error: `|∑_{p ≤ x} 1/p − log log x − B| ≤ K/log x`
for `x ≥ 2`. -/
theorem sum_inv_prime_explicit : ∃ B K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 2 ≤ x →
    |(∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x) - B|
      ≤ K / Real.log x := by
  obtain ⟨K, hK0, hK⟩ := S_sub_log_bound
  set I := ∫ t in Ioi 2, h t with hI
  refine ⟨1 - Real.log (Real.log 2) + I, 2 * K, by positivity, fun x hx => ?_⟩
  have hx1 : 1 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos hx1
  -- Abel summation against 1/log t
  have habel := sum_mul_eq_sub_integral_mul₁ c (f := fun t : ℝ => (Real.log t)⁻¹)
    (by simp [c]) (by simp [c]) x
    (fun z hz => by
      have hz1 : 1 < z := by linarith [hz.1]
      exact ((Real.hasDerivAt_log (by linarith)).inv (Real.log_pos hz1).ne').differentiableAt)
    (by
      refine ContinuousOn.integrableOn_Icc fun z ⟨hz, _⟩ ↦ ContinuousWithinAt.congr ?_
        (fun _ _ ↦ deriv_inv_log_apply) deriv_inv_log_apply
      have : z ≠ 0 := by linarith
      have : Real.log z ^ 2 ≠ 0 := by
        refine pow_ne_zero 2 <| Real.log_ne_zero_of_pos_of_ne_one ?_ ?_ <;> linarith
      exact ContinuousAt.continuousWithinAt <| by fun_prop)
  have hlhs : ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (Real.log k)⁻¹ * c k
      = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [c]
    split_ifs with hk
    · have : Real.log k ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by exact_mod_cast hk.pos)
        (by exact_mod_cast hk.ne_one)
      field_simp
    · simp
  rw [hlhs] at habel
  simp only [deriv_inv_log_apply,
    show ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = S t from fun _ => rfl] at habel
  rw [habel]
  -- split the integral
  have hsplitfun : ∀ t ∈ Ioc (2 : ℝ) x, -t⁻¹ / Real.log t ^ 2 * S t = -(t⁻¹ / Real.log t + h t) := by
    intro t ht
    have hl : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    simp only [h]; field_simp; ring
  have hA : IntegrableOn (fun t : ℝ => t⁻¹ / Real.log t) (Ioc 2 x) := by
    refine (ContinuousOn.integrableOn_Icc fun t ht => ?_).mono_set Ioc_subset_Icc_self
    have : t ≠ 0 := by linarith [ht.1]
    have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hH2 := integrableOn_h hK (le_refl 2)
  have hHx := integrableOn_h hK hx
  have hJ : ∫ t in Ioc 2 x, -t⁻¹ / Real.log t ^ 2 * S t
      = -((∫ t in Ioc 2 x, t⁻¹ / Real.log t) + ∫ t in Ioc 2 x, h t) := by
    rw [setIntegral_congr_fun measurableSet_Ioc hsplitfun, integral_neg,
      integral_add hA (hH2.mono_set Ioc_subset_Ioi_self)]
  have hLL : ∫ t in Ioc 2 x, t⁻¹ / Real.log t = Real.log (Real.log x) - Real.log (Real.log 2) := by
    rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => Real.log (Real.log t))
      (fun t ht => ?_) ?_
    · have ht1 : 1 < t := by
        rw [Set.uIcc_of_le hx] at ht; linarith [ht.1]
      have hl := (Real.log_pos ht1).ne'
      exact ((Real.hasDerivAt_log (by linarith)).log hl).congr_deriv (by field_simp)
    · refine ContinuousOn.intervalIntegrable fun t ht => ?_
      rw [Set.uIcc_of_le hx] at ht
      have : t ≠ 0 := by linarith [ht.1]
      have : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop)
  have hU : ∫ t in Ioi 2, h t = (∫ t in Ioc 2 x, h t) + ∫ t in Ioi x, h t := by
    rw [← Ioc_union_Ioi_eq_Ioi hx, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hH2.mono_set Ioc_subset_Ioi_self) hHx]
  have hT : |∫ t in Ioi x, h t| ≤ K * (Real.log x)⁻¹ := by
    have hb : ‖∫ t in Ioi x, h t‖ ≤ ∫ t in Ioi x, K * (t⁻¹ / Real.log t ^ 2) := by
      refine norm_integral_le_of_norm_le ((integrableOn_tail hx1).const_mul K) ?_
      refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
      have ht2 : 2 ≤ t := by linarith [show x < t from ht]
      have hl : 0 < Real.log t := Real.log_pos (by linarith)
      rw [h, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (inv_pos.mpr (by linarith)),
        abs_of_pos (by positivity : 0 < Real.log t ^ 2), mul_div_assoc]
      calc t⁻¹ * (|S t - Real.log t| / Real.log t ^ 2) ≤ t⁻¹ * (K / Real.log t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hK t ht2) (by positivity))
              (inv_nonneg.mpr (by linarith))
        _ = K * (t⁻¹ / Real.log t ^ 2) := by ring
    rw [integral_const_mul, integral_tail hx1, Real.norm_eq_abs] at hb
    exact hb
  have hR : |(Real.log x)⁻¹ * (S x - Real.log x)| ≤ K * (Real.log x)⁻¹ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hlx), mul_comm]
    exact mul_le_mul_of_nonneg_right (hK x hx) (inv_nonneg.mpr hlx.le)
  have hSx : (Real.log x)⁻¹ * S x = 1 + (Real.log x)⁻¹ * (S x - Real.log x) := by
    field_simp; ring
  rw [hJ, hLL, hSx, div_eq_mul_inv]
  have key : 1 + (Real.log x)⁻¹ * (S x - Real.log x)
      - -((Real.log (Real.log x) - Real.log (Real.log 2)) + ∫ t in Ioc 2 x, h t)
      - Real.log (Real.log x) - (1 - Real.log (Real.log 2) + I)
      = (Real.log x)⁻¹ * (S x - Real.log x) - ∫ t in Ioi x, h t := by
    rw [hI, hU]; ring
  rw [key]
  have := abs_sub ((Real.log x)⁻¹ * (S x - Real.log x)) (∫ t in Ioi x, h t)
  linarith


end LeanClassics.MertensSecond
end
end

-- LeanClassics.MertensThird
section
/-
Mertens' third theorem: ∏_{p ≤ x} (1 − 1/p)⁻¹ ~ e^γ log x, and Mertens' constant
∑_{p ≤ x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p).

Proof. Mertens' second theorem (`MertensSecond.sum_inv_prime_explicit`) gives P(x) = ∑_{p ≤ x} 1/p =
log log x + B + r(x), |r(x)| ≤ K/log x. For σ = 1 + ε > 1, Abel summation gives
∑_p p^{−σ} = ε ∫₂^∞ t^{−σ} P(t) dt. Substituting t = e^u and u = v/ε,
  ε ∫₂^∞ t^{−σ}(P(t) − B) dt = ∫_{ε log 2}^∞ e^{−v}(log v − log ε + r(e^{v/ε})) dv
    = −γ − log ε + o(1),
using ∫₀^∞ e^{−v} log v dv = Γ′(1) = −γ (Mathlib's `eulerMascheroniConstant_eq_neg_deriv` and
`hasDerivAt_GammaIntegral`) and dominated convergence for the r-term. So ∑_p p^{−σ} = B − γ − log ε + o(1).
The Euler product gives log ζ(σ) = ∑_p p^{−σ} + ∑_p δ(p^{−σ}), δ(y) = −log(1 − y) − y, and
log ζ(σ) + log ε → 0 because (s − 1)ζ(s) → 1. With ∑_p δ(p^{−σ}) → E = ∑_p δ(1/p), B + E = γ.
Then ∑_{p ≤ x} −log(1 − 1/p) = P(x) + ∑_{p ≤ x} δ(1/p) → log log x + γ, and exponentiate.
-/

open Real Finset Filter Asymptotics MeasureTheory Set Topology

noncomputable section

namespace LeanClassics.MertensThird

/- ### `∫₀^∞ e^{−v} log v dv = −γ` -/

lemma integral_exp_neg_mul_log :
    ∫ v in Ioi (0 : ℝ), Real.exp (-v) * Real.log v = -Real.eulerMascheroniConstant := by
  have hD := Complex.hasDerivAt_GammaIntegral (s := 1) (by norm_num)
  have hev : Complex.GammaIntegral =ᶠ[𝓝 (1 : ℂ)] Complex.Gamma := by
    have : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num)
    filter_upwards [this] with s hs
    exact (Complex.Gamma_eq_integral hs).symm
  have hG := (hD.congr_of_eventuallyEq hev.symm)
  have hR : HasDerivAt Real.Gamma
      ((∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t))).re) 1 := by
    exact hG.real_of_complex
  have hint : (∫ t : ℝ in Ioi 0, (t : ℂ) ^ ((1 : ℂ) - 1) * (Real.log t * Real.exp (-t)))
      = ((∫ t : ℝ in Ioi 0, Real.exp (-t) * Real.log t : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    simp only [sub_self, Complex.cpow_zero, one_mul]
    push_cast; ring
  rw [hint, Complex.ofReal_re] at hR
  rw [Real.eulerMascheroniConstant_eq_neg_deriv, hR.deriv, neg_neg]

/-- `f(v) = e^{−v} log v`. -/
def fγ (v : ℝ) : ℝ := Real.exp (-v) * Real.log v

lemma abs_log_le {v : ℝ} (hv : 0 < v) : |Real.log v| ≤ 2 * v ^ (-(1 : ℝ) / 2) + v := by
  have hw : 0 ≤ v ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg hv.le _
  rcases le_or_gt 1 v with h1 | h1
  · rw [abs_of_nonneg (Real.log_nonneg h1)]
    linarith [Real.log_le_sub_one_of_pos hv]
  · rw [abs_of_neg (Real.log_neg hv h1)]
    have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hv (-(1 : ℝ) / 2))
    rw [Real.log_rpow hv] at h
    linarith

lemma integrableOn_fγ : IntegrableOn fγ (Ioi 0) := by
  have h1 := (Real.GammaIntegral_convergent (s := 1 / 2) (by norm_num)).const_mul 2
  have h2 := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine Integrable.mono' (h1.add h2)
    (((Real.measurable_exp.comp measurable_neg).mul Real.measurable_log).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  have hv0 : 0 < v := hv
  have e1 : v ^ ((1 : ℝ) / 2 - 1) = v ^ (-(1 : ℝ) / 2) := by norm_num
  have e2 : v ^ ((2 : ℝ) - 1) = v := by norm_num
  simp only [Pi.add_apply, e1, e2]
  rw [fγ, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul_of_nonneg_left (abs_log_le hv0) (Real.exp_pos (-v)).le
  linarith

lemma tendsto_integral_Ioi_fγ :
    Tendsto (fun c => ∫ v in Ioi c, fγ v) (𝓝[>] 0) (𝓝 (-Real.eulerMascheroniConstant)) := by
  rw [← integral_exp_neg_mul_log]
  have hI : Integrable fγ (volume.restrict (Ioi 0)) := integrableOn_fγ
  have key : (fun c => ∫ v in Ioi 0, (Ioi c).indicator fγ v) =ᶠ[𝓝[>] (0 : ℝ)]
      fun c => ∫ v in Ioi c, fγ v := by
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [setIntegral_indicator measurableSet_Ioi,
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (le_of_lt (show (0 : ℝ) < c from hc)))]
  refine Tendsto.congr' key ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun v => ‖fγ v‖)
    (Eventually.of_forall fun c => (hI.indicator measurableSet_Ioi).aestronglyMeasurable)
    (Eventually.of_forall fun c => Eventually.of_forall fun v => norm_indicator_le_norm_self _ _)
    hI.norm ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < v from hv)] with c hc
  exact (Set.indicator_of_mem (show v ∈ Set.Ioi c from hc.2) fγ).symm

/- ### The Abelian limit -/

/-- `P(t) = ∑_{p ≤ t} 1/p`. -/
def P (t : ℝ) : ℝ := ∑ p ∈ Finset.Icc 0 ⌊t⌋₊ with p.Prime, (1 / p : ℝ)

lemma P_measurable : Measurable P := by
  have : P = (fun n : ℕ => ∑ p ∈ Finset.Icc 0 n with p.Prime, (1 / p : ℝ)) ∘ (fun t : ℝ => ⌊t⌋₊) :=
    rfl
  rw [this]
  exact measurable_from_nat.comp Nat.measurable_floor

lemma P_nonneg (t : ℝ) : 0 ≤ P t := Finset.sum_nonneg fun _ _ => by positivity

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

/-- `r(u) = P(e^u) − B − log u`. -/
def r (B : ℝ) (u : ℝ) : ℝ := P (Real.exp u) - B - Real.log u

lemma r_measurable (B : ℝ) : Measurable (r B) :=
  ((P_measurable.comp Real.measurable_exp).sub measurable_const).sub Real.measurable_log

include hBK in
lemma abs_r_le {u : ℝ} (hu : Real.log 2 ≤ u) : |r B u| ≤ K / u := by
  have h2 : 2 ≤ Real.exp u := by
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ Real.exp u := Real.exp_le_exp.mpr hu
  have := hBK (Real.exp u) h2
  rw [Real.log_exp] at this
  rw [r, show P (Real.exp u) - B - Real.log u = P (Real.exp u) - Real.log u - B by ring]
  exact this

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

include hK0 hBK in
/-- The substituted form: for `ε > 0`,
`ε ∫₂^∞ t^{−(1+ε)}(P(t) − B) dt + log ε = ∫_{c}^∞ e^{−v} log v dv + log ε (1 − e^{−c}) + R_ε`
with `c = ε log 2` and `R_ε = ∫_{c}^∞ e^{−v} r(v/ε) dv`. -/
lemma eps_identity {ε : ℝ} (hε : 0 < ε) :
    ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε
      = (∫ v in Ioi (ε * Real.log 2), fγ v)
        + Real.log ε * (1 - Real.exp (-(ε * Real.log 2)))
        + ∫ v in Ioi (ε * Real.log 2), Real.exp (-v) * r B (v / ε) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  set Q : ℝ → ℝ := fun u => P (Real.exp u) - B with hQ
  -- t = e^u
  have h1 : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u := by
    rw [← integral_comp_log_Ioi (fun u => Real.exp (-(ε * u)) * Q u) (by norm_num : (0 : ℝ) < 2)]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := lt_trans (by norm_num) ht
    simp only [hQ, smul_eq_mul, Real.exp_log ht0]
    rw [show -(1 + ε) = -1 + -ε by ring, Real.rpow_add ht0, Real.rpow_neg_one,
      Real.rpow_def_of_pos ht0]
    ring_nf
  -- u = v/ε
  have h2 : ∫ u in Ioi a, Real.exp (-(ε * u)) * Q u
      = ε⁻¹ * ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε) := by
    rw [← smul_eq_mul, ← integral_comp_mul_left_Ioi (fun v => Real.exp (-v) * Q (v / ε)) a hε]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    simp only [mul_div_cancel_left₀ _ hε.ne']
  -- split
  have hint1 : IntegrableOn fγ (Ioi (ε * a)) :=
    integrableOn_fγ.mono_set (Set.Ioi_subset_Ioi (by positivity))
  have hint2 : IntegrableOn (fun v => Real.log ε * Real.exp (-v)) (Ioi (ε * a)) :=
    (integrableOn_exp_neg_Ioi _).const_mul _
  have hint3 : IntegrableOn (fun v => Real.exp (-v) * r B (v / ε)) (Ioi (ε * a)) := by
    refine Integrable.mono' ((integrableOn_exp_neg_Ioi (ε * a)).const_mul (K / a))
      ((Real.measurable_exp.comp measurable_neg).mul
        ((r_measurable B).comp (measurable_id.div_const ε))).aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
    have hv' : a < v / ε := by rw [lt_div_iff₀ hε]; linarith [show ε * a < v from hv]
    have hr := abs_r_le hBK hv'.le
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_comm]
    refine mul_le_mul_of_nonneg_right (hr.trans ?_) (Real.exp_pos _).le
    exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
  have h3 : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
      = (∫ v in Ioi (ε * a), fγ v) - (∫ v in Ioi (ε * a), Real.log ε * Real.exp (-v))
        + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
    have e : ∫ v in Ioi (ε * a), Real.exp (-v) * Q (v / ε)
        = ∫ v in Ioi (ε * a), ((fγ v - Real.log ε * Real.exp (-v))
          + Real.exp (-v) * r B (v / ε)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun v hv => ?_
      have hv0 : 0 < v := lt_trans (by positivity) hv
      simp only [hQ, r, fγ, Real.log_div hv0.ne' hε.ne']
      ring
    rw [e, integral_add (f := fun v => fγ v - Real.log ε * Real.exp (-v)) (hint1.sub hint2) hint3,
      integral_sub hint1 hint2]
  rw [h1, h2, h3, integral_const_mul, integral_exp_neg_Ioi, ← mul_assoc, mul_inv_cancel₀ hε.ne',
    one_mul]
  ring

include hK0 hBK in
theorem tendsto_eps_integral :
    Tendsto (fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant)) := by
  set a := Real.log 2 with ha
  have ha0 : 0 < a := log_two_pos'
  have hid : (fun ε => (∫ v in Ioi (ε * a), fγ v) + Real.log ε * (1 - Real.exp (-(ε * a)))
      + ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε)) =ᶠ[𝓝[>] (0 : ℝ)]
      fun ε => ε * (∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)) + Real.log ε := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact (eps_identity hK0 hBK hε).symm
  refine Tendsto.congr' hid ?_
  rw [show -Real.eulerMascheroniConstant = -Real.eulerMascheroniConstant + 0 + 0 by ring]
  have hc : Tendsto (fun ε : ℝ => ε * a) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun ε : ℝ => ε * a) (𝓝 0) (𝓝 (0 * a)) := tendsto_id.mul_const a
      rw [zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hε ha0
  refine ((tendsto_integral_Ioi_fγ.comp hc).add ?_).add ?_
  · -- log ε (1 − e^{−εa}) → 0
    have hml : Tendsto (fun ε : ℝ => a * |ε * Real.log ε|) (𝓝[>] 0) (𝓝 0) := by
      have h0 : Tendsto (fun ε : ℝ => ε * Real.log ε) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
        Real.continuous_mul_log.tendsto 0
      rw [zero_mul] at h0
      simpa using (h0.abs.const_mul a).mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ hml
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε0 : 0 < ε := hε
    have hx : 0 ≤ ε * a := by positivity
    have e1 : 1 - Real.exp (-(ε * a)) ≤ ε * a := by linarith [Real.add_one_le_exp (-(ε * a))]
    have e2 : 0 ≤ 1 - Real.exp (-(ε * a)) := by
      have : Real.exp (-(ε * a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg e2, abs_mul, abs_of_pos hε0]
    calc |Real.log ε| * (1 - Real.exp (-(ε * a))) ≤ |Real.log ε| * (ε * a) :=
          mul_le_mul_of_nonneg_left e1 (abs_nonneg _)
      _ = a * (ε * |Real.log ε|) := by ring
  · -- dominated convergence for the remainder
    have hI : Integrable (fun v => K / a * Real.exp (-v)) (volume.restrict (Ioi 0)) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have key : (fun ε => ∫ v in Ioi 0, (Ioi (ε * a)).indicator
        (fun v => Real.exp (-v) * r B (v / ε)) v) =ᶠ[𝓝[>] (0 : ℝ)]
        fun ε => ∫ v in Ioi (ε * a), Real.exp (-v) * r B (v / ε) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      rw [setIntegral_indicator measurableSet_Ioi,
        Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity))]
    refine Tendsto.congr' key ?_
    have hD := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (μ := volume.restrict (Ioi (0 : ℝ))) (f := fun _ : ℝ => (0 : ℝ))
      (F := fun ε v => (Ioi (ε * a)).indicator (fun v => Real.exp (-v) * r B (v / ε)) v)
      (fun v => K / a * Real.exp (-v))
      (Eventually.of_forall fun ε => (Measurable.indicator
        ((Real.measurable_exp.comp measurable_neg).mul
          ((r_measurable B).comp (measurable_id.div_const ε))) measurableSet_Ioi).aestronglyMeasurable)
      ?_ hI ?_
    · rwa [integral_zero] at hD
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      refine Eventually.of_forall fun v => ?_
      by_cases hv : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hv, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
          mul_comm]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hv]
        refine mul_le_mul_of_nonneg_right ((abs_r_le hBK hv'.le).trans ?_) (Real.exp_pos _).le
        exact div_le_div_of_nonneg_left hK0 ha0 hv'.le
      · rw [Set.indicator_of_notMem hv, norm_zero]; positivity
    · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun v hv => ?_)
      have hv0 : 0 < v := hv
      have hlim : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝[>] 0) (𝓝 0) := by
        have : Tendsto (fun ε : ℝ => K * Real.exp (-v) / v * ε) (𝓝 0)
            (𝓝 (K * Real.exp (-v) / v * 0)) := tendsto_id.const_mul _
        rw [mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε0 : 0 < ε := hε
      by_cases hvm : v ∈ Ioi (ε * a)
      · rw [Set.indicator_of_mem hvm, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hv' : a < v / ε := by rw [lt_div_iff₀ hε0]; linarith [show ε * a < v from hvm]
        have hr := abs_r_le hBK hv'.le
        calc Real.exp (-v) * |r B (v / ε)| ≤ Real.exp (-v) * (K / (v / ε)) :=
              mul_le_mul_of_nonneg_left hr (Real.exp_pos _).le
          _ = K * Real.exp (-v) / v * ε := by field_simp
      · rw [Set.indicator_of_notMem hvm, norm_zero]; positivity

end

/- ### Abel summation to infinity -/

/-- `a_σ(n) = n^{−σ}` on primes. -/
def aσ (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then (n : ℝ) ^ (-σ) else 0

lemma summable_aσ {σ : ℝ} (hσ : 1 < σ) : Summable (aσ σ) := by
  refine (Real.summable_nat_rpow.mpr (by linarith : -σ < -1)).of_nonneg_of_le
    (fun n => by unfold aσ; split_ifs <;> positivity) (fun n => ?_)
  unfold aσ; split_ifs <;> [exact le_rfl; positivity]

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
lemma P_le_log {t : ℝ} (ht : 2 ≤ t) : P t ≤ Real.log t + (|B| + K / Real.log 2) := by
  have hlt : 0 < Real.log t := Real.log_pos (by linarith)
  have h1 := (abs_le.mp (hBK t ht)).2
  have h2 := Real.log_le_sub_one_of_pos hlt
  have h3 : K / Real.log t ≤ K / Real.log 2 :=
    div_le_div_of_nonneg_left hK0 log_two_pos' (Real.log_le_log (by norm_num) ht)
  linarith [le_abs_self B]

include hK0 hBK in
lemma integrableOn_rpow_mul_P {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => t ^ (-(1 + ε)) * P t) (Ioi 2) := by
  set C0 := |B| + K / Real.log 2
  have hC0 : 0 ≤ C0 := by have := log_two_pos'; positivity
  have hi1 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε / 2) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul (2 / ε)
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul C0
  refine Integrable.mono' (hi1.add hi2)
    (((measurable_id.pow_const _).mul P_measurable).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
  have ht2 : 2 ≤ t := le_of_lt ht
  have ht0 : 0 < t := by linarith
  have hP := P_le_log hK0 hBK ht2
  have hlog := Real.log_le_rpow_div ht0.le (by positivity : 0 < ε / 2)
  have hw : 0 < t ^ (-(1 + ε)) := Real.rpow_pos_of_pos ht0 _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hw, abs_of_nonneg (P_nonneg t)]
  have e : t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2)) = 2 / ε * t ^ (-(1 + ε / 2)) := by
    rw [mul_div_assoc', ← Real.rpow_add ht0]
    field_simp
    ring_nf
  calc t ^ (-(1 + ε)) * P t ≤ t ^ (-(1 + ε)) * (t ^ (ε / 2) / (ε / 2) + C0) :=
        mul_le_mul_of_nonneg_left (by linarith) hw.le
    _ = 2 / ε * t ^ (-(1 + ε / 2)) + C0 * t ^ (-(1 + ε)) := by rw [mul_add, e]; ring

include hK0 hBK in
/-- `∑_p p^{−(1+ε)} = ε ∫₂^∞ t^{−(1+ε)} P(t) dt`. -/
lemma tsum_aσ_eq {ε : ℝ} (hε : 0 < ε) :
    ∑' n, aσ (1 + ε) n = ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t := by
  set c₁ : ℕ → ℝ := fun n => if n.Prime then 1 / n else 0 with hc₁
  have hPsum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c₁ k = P t := fun t => by
    rw [P, Finset.sum_filter]
  have hderiv : deriv (fun t : ℝ => t ^ (-ε)) = fun t => -ε * t ^ (-ε - 1) := Real.deriv_rpow_const' _
  have habel : ∀ N : ℕ, 2 ≤ N → ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k
      = (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t := by
    intro N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have h := sum_mul_eq_sub_integral_mul₁ c₁ (f := fun t : ℝ => t ^ (-ε))
      (by simp [hc₁]) (by simp [hc₁, Nat.not_prime_one]) (N : ℝ)
      (fun t ht => Real.differentiableAt_rpow_const_of_ne _ (by linarith [ht.1]))
      (by
        rw [hderiv]
        refine ContinuousOn.integrableOn_Icc fun t ht => ?_
        exact (continuousAt_const.mul (Real.continuousAt_rpow_const _ _
          (Or.inl (by linarith [ht.1])))).continuousWithinAt)
    simp only [hPsum, hderiv] at h
    rw [Nat.floor_natCast] at h
    have hl : ∑ k ∈ Finset.Icc 0 N, (k : ℝ) ^ (-ε) * c₁ k = ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hc₁, aσ]
      split_ifs with hk
      · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk.pos
        rw [show -(1 + ε) = -ε + -1 by ring, Real.rpow_add hk0, Real.rpow_neg_one, one_div]
      · simp
    rw [hl] at h
    rw [h, intervalIntegral.integral_of_le hN', ← integral_const_mul, sub_eq_add_neg, ← integral_neg]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := by linarith [ht.1]
    rw [show -ε - 1 = -(1 + ε) by ring]
    ring
  -- limits along N → ∞
  have hsum := (summable_aσ (by linarith : 1 < 1 + ε)).hasSum.tendsto_sum_nat
  have hL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc 0 N, aσ (1 + ε) k) atTop
      (𝓝 (∑' n, aσ (1 + ε) n)) := by
    have := hsum.comp (tendsto_add_atTop_nat 1)
    refine this.congr fun N => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hint := integrableOn_rpow_mul_P hK0 hBK hε
  have hI := intervalIntegral_tendsto_integral_Ioi 2 hint tendsto_natCast_atTop_atTop
  have hB0 : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N) atTop (𝓝 0) := by
    set C0 := |B| + K / Real.log 2
    have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ ε) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
    have h2 := tendsto_rpow_neg_atTop hε
    have h3 : Tendsto (fun x : ℝ => Real.log x / x ^ ε + C0 * x ^ (-ε)) atTop (𝓝 0) := by
      simpa using h1.add (h2.const_mul C0)
    refine squeeze_zero' (Eventually.of_forall fun N => mul_nonneg (by positivity) (P_nonneg _))
      ?_ (h3.comp tendsto_natCast_atTop_atTop)
    filter_upwards [eventually_ge_atTop 2] with N hN
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (0 : ℝ) < N := by linarith
    have hP := P_le_log hK0 hBK hN'
    simp only [Function.comp]
    rw [Real.rpow_neg hN0.le, div_eq_mul_inv, mul_comm (Real.log N)]
    have : 0 ≤ ((N : ℝ) ^ ε)⁻¹ := by positivity
    nlinarith
  have hR : Tendsto (fun N : ℕ => (N : ℝ) ^ (-ε) * P N + ε * ∫ t in (2 : ℝ)..N, t ^ (-(1 + ε)) * P t)
      atTop (𝓝 (0 + ε * ∫ t in Ioi 2, t ^ (-(1 + ε)) * P t)) := hB0.add (hI.const_mul ε)
  rw [zero_add] at hR
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [eventually_ge_atTop 2] with N hN
  exact (habel N hN).symm

end


/-- `−log(1 − p^{−σ})` on primes. -/
def lt (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) else 0

/-- `δ(p^{−σ}) = −log(1 − p^{−σ}) − p^{−σ}` on primes. -/
def dd (σ : ℝ) (n : ℕ) : ℝ := if n.Prime then -Real.log (1 - (n : ℝ) ^ (-σ)) - (n : ℝ) ^ (-σ) else 0

lemma rpow_neg_le_inv {n : ℕ} (hn : 2 ≤ n) {σ : ℝ} (hσ : 1 ≤ σ) :
    0 ≤ (n : ℝ) ^ (-σ) ∧ (n : ℝ) ^ (-σ) ≤ 1 / n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  refine ⟨by positivity, ?_⟩
  calc (n : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by linarith)
    _ = 1 / n := by rw [Real.rpow_neg_one, one_div]

lemma abs_delta_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    |-Real.log (1 - y) - y| ≤ 2 * y ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := y) (by rw [abs_of_nonneg h0]; linarith) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one] at h
  rw [abs_of_nonneg h0] at h
  rw [show -Real.log (1 - y) - y = -(y + Real.log (1 - y)) by ring, abs_neg]
  refine h.trans ?_
  rw [show y ^ (1 + 1) = y ^ 2 by ring, div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg (sq_nonneg y) (by linarith : 0 ≤ 1 - 2 * y)]

lemma abs_dd_le {σ : ℝ} (hσ : 1 ≤ σ) (n : ℕ) : ‖dd σ n‖ ≤ 2 / (n : ℝ) ^ 2 := by
  unfold dd
  split_ifs with hp
  · obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Real.norm_eq_abs]
    refine (abs_delta_le h0 (h1.trans h12)).trans ?_
    have : ((n : ℝ) ^ (-σ)) ^ 2 ≤ (1 / n) ^ 2 := pow_le_pow_left₀ h0 h1 2
    rw [div_pow, one_pow] at this
    calc 2 * ((n : ℝ) ^ (-σ)) ^ 2 ≤ 2 * (1 / (n : ℝ) ^ 2) := by linarith
      _ = 2 / (n : ℝ) ^ 2 := by ring
  · simp only [norm_zero]; positivity

lemma summable_bound : Summable (fun n : ℕ => 2 / (n : ℝ) ^ 2) := by
  have := (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 2
  simpa [div_eq_mul_inv] using this

lemma summable_dd {σ : ℝ} (hσ : 1 ≤ σ) : Summable (dd σ) :=
  Summable.of_norm_bounded summable_bound (abs_dd_le hσ)

lemma lt_eq (σ : ℝ) : lt σ = fun n => aσ σ n + dd σ n := by
  funext n; unfold lt aσ dd; split_ifs <;> ring

/-- `ζ(σ) = exp(∑_p −log(1 − p^{−σ}))` for real `σ > 1`. -/
lemma zeta_eq_exp {σ : ℝ} (hσ : 1 < σ) :
    riemannZeta σ = ((Real.exp (∑' n, lt σ n) : ℝ) : ℂ) := by
  rw [← riemannZeta_eulerProduct_exp_log (s := σ) (by simpa using hσ), Complex.ofReal_exp,
    Complex.ofReal_tsum]
  congr 1
  have := tsum_subtype {p : ℕ | p.Prime} (fun n : ℕ => -Complex.log (1 - (n : ℂ) ^ (-(σ : ℂ))))
  refine this.trans (tsum_congr fun n => ?_)
  by_cases hp : n.Prime
  · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hp.two_le
    obtain ⟨h0, h1⟩ := rpow_neg_le_inv hp.two_le hσ.le
    have h12 : 1 / (n : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
    rw [Set.indicator_of_mem (show n ∈ {p : ℕ | p.Prime} from hp), lt, if_pos hp,
      Complex.ofReal_neg, Complex.ofReal_log (by linarith), Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_neg, Complex.ofReal_natCast]
  · rw [Set.indicator_of_notMem (show n ∉ {p : ℕ | p.Prime} from hp), lt, if_neg hp,
      Complex.ofReal_zero]

lemma tendsto_one_add : Tendsto (fun ε : ℝ => 1 + ε) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (fun ε : ℝ => 1 + ε) (𝓝 0) (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_id
  rw [add_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `log ζ(1 + ε) + log ε → 0`. -/
lemma tendsto_L_add_log :
    Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  have hg : Tendsto (fun ε : ℝ => ((1 + ε : ℝ) : ℂ)) (𝓝[>] 0) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 1).comp tendsto_one_add
      rw [Complex.ofReal_one] at this
      exact this
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro h
      have := congrArg Complex.re h
      simp at this
      linarith
  have h1 := (Complex.continuous_re.tendsto _).comp (riemannZeta_residue_one.comp hg)
  simp only [Complex.one_re] at h1
  have h2 := h1.log one_ne_zero
  rw [Real.log_one] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  simp only [Function.comp]
  rw [zeta_eq_exp (by linarith), show (((1 + ε : ℝ) : ℂ) - 1) = ((ε : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_mul, Complex.ofReal_re, Real.log_mul hε.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- `∑_p δ(p^{−(1+ε)}) → ∑_p δ(1/p)`. -/
lemma tendsto_tsum_dd :
    Tendsto (fun ε => ∑' n, dd (1 + ε) n) (𝓝[>] 0) (𝓝 (∑' n, dd 1 n)) := by
  refine tendsto_tsum_of_dominated_convergence summable_bound (fun k => ?_) ?_
  · unfold dd
    split_ifs with hp
    · have hk : (k : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      obtain ⟨_, h1⟩ := rpow_neg_le_inv hp.two_le le_rfl
      have hn2 : (2 : ℝ) ≤ k := by exact_mod_cast hp.two_le
      have h12 : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn2
      have hc : ContinuousAt (fun σ : ℝ => (k : ℝ) ^ (-σ)) 1 :=
        continuousAt_const.rpow continuousAt_neg (Or.inl hk)
      have hc2 : ContinuousAt (fun σ : ℝ => -Real.log (1 - (k : ℝ) ^ (-σ)) - (k : ℝ) ^ (-σ)) 1 :=
        ((continuousAt_const.sub hc).log (by
          intro h; change (1 : ℝ) - (k : ℝ) ^ (-(1 : ℝ)) = 0 at h; linarith)).neg.sub hc
      exact hc2.tendsto.comp tendsto_one_add
    · exact tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact abs_dd_le (by linarith)


/- ### The constant -/

section
variable {B K : ℝ} (hK0 : 0 ≤ K)
  (hBK : ∀ x : ℝ, 2 ≤ x → |P x - Real.log (Real.log x) - B| ≤ K / Real.log x)

include hK0 hBK in
/-- `∑_p p^{−(1+ε)} + log ε → B − γ`. -/
lemma tendsto_tsum_aσ_add_log :
    Tendsto (fun ε => (∑' n, aσ (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B)) := by
  have h2 : Tendsto (fun ε : ℝ => B * (2 : ℝ) ^ (-ε)) (𝓝[>] 0) (𝓝 B) := by
    have hc : Continuous (fun ε : ℝ => (2 : ℝ) ^ (-ε)) :=
      continuous_const.rpow continuous_neg (fun _ => Or.inl two_ne_zero)
    have := ((hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul B
    simpa using this
  refine ((tendsto_eps_integral hK0 hBK).add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [tsum_aσ_eq hK0 hBK hε]
  have hi1 := integrableOn_rpow_mul_P hK0 hBK hε
  have hi2 := (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + ε) < -1)
    (by norm_num : (0 : ℝ) < 2)).const_mul B
  have hsplit : ∫ t in Ioi 2, t ^ (-(1 + ε)) * (P t - B)
      = (∫ t in Ioi 2, t ^ (-(1 + ε)) * P t) - ∫ t in Ioi 2, B * t ^ (-(1 + ε)) := by
    rw [← integral_sub hi1 hi2]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    ring
  rw [hsplit, integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) (by norm_num),
    show -(1 + ε) + 1 = -ε by ring]
  field_simp
  ring

include hK0 hBK in
/-- Mertens' constant: `B = γ − ∑_p δ(1/p)`. -/
lemma B_eq : B = Real.eulerMascheroniConstant - ∑' n, dd 1 n := by
  have h := (tendsto_tsum_aσ_add_log hK0 hBK).add tendsto_tsum_dd
  have h' : Tendsto (fun ε => (∑' n, lt (1 + ε) n) + Real.log ε) (𝓝[>] 0)
      (𝓝 (-Real.eulerMascheroniConstant + B + ∑' n, dd 1 n)) := by
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [lt_eq, (summable_aσ (by linarith)).tsum_add (summable_dd (by linarith))]
    ring
  have := tendsto_nhds_unique h' tendsto_L_add_log
  linarith

end

lemma dd_one (n : ℕ) : dd 1 n = if n.Prime then -Real.log (1 - 1 / n) - 1 / n else 0 := by
  unfold dd; rw [Real.rpow_neg_one, one_div]

/-- **Mertens' constant**: `∑_{p ≤ x} 1/p − log log x → γ + ∑_p (log(1 − 1/p) + 1/p)`. -/
theorem tendsto_sum_inv_prime_sub_log_log :
    Tendsto (fun x : ℝ => (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) - Real.log (Real.log x))
      atTop (𝓝 (Real.eulerMascheroniConstant
        + ∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD, ← sub_eq_add_neg, ← hB]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hK : Tendsto (fun x : ℝ => K / Real.log x) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp Real.tendsto_log_atTop).const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
  filter_upwards [eventually_ge_atTop 2] with x hx
  exact hBK x hx

/-- **Mertens' third theorem**: `∏_{p ≤ x} (1 − 1/p)⁻¹ / log x → e^γ`. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/Erdos50.erdos_50_singular.lean#L1393-L1432 (via LTS Wiki)
theorem tendsto_prod_div_log :
    Tendsto (fun x : ℝ => (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹) / Real.log x)
      atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
  obtain ⟨B, K, hK0, hBK⟩ := MertensSecond.sum_inv_prime_explicit
  have hB := B_eq (B := B) hK0 hBK
  have hM := tendsto_sum_inv_prime_sub_log_log
  have hD : (∑' n : ℕ, if n.Prime then Real.log (1 - 1 / n) + 1 / n else 0) = -∑' n, dd 1 n := by
    rw [← tsum_neg]
    refine tsum_congr fun n => ?_
    rw [dd_one]; split_ifs <;> ring
  rw [hD] at hM
  have hpart : Tendsto (fun x : ℝ => ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n) atTop (𝓝 (∑' n, dd 1 n)) := by
    have h0 := (summable_dd le_rfl).hasSum.tendsto_sum_nat
    have h1 := h0.comp ((tendsto_add_atTop_nat 1).comp (tendsto_nat_floor_atTop (α := ℝ)))
    refine h1.congr fun x => ?_
    simp [Function.comp, Nat.range_succ_eq_Icc_zero]
  have hsum := hM.add hpart
  rw [show Real.eulerMascheroniConstant + -∑' n, dd 1 n + ∑' n, dd 1 n
    = Real.eulerMascheroniConstant by ring] at hsum
  refine ((Real.continuous_exp.tendsto _).comp hsum).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with x hx
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hfac : ∀ p ∈ Finset.filter (fun p => p.Prime) (Finset.Icc 0 ⌊x⌋₊), 0 < (1 - 1 / (p : ℝ))⁻¹ := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    have : 0 < 1 - 1 / (p : ℝ) := by linarith
    positivity
  have hprod := Finset.prod_pos hfac
  have hlog : Real.log (∏ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 - 1 / (p : ℝ))⁻¹)
      = (∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (1 / p : ℝ)) + ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n := by
    have hdd : ∑ n ∈ Finset.Icc 0 ⌊x⌋₊, dd 1 n
        = ∑ p ∈ Finset.Icc 0 ⌊x⌋₊ with p.Prime, (-Real.log (1 - 1 / (p : ℝ)) - 1 / p) := by
      simp only [dd_one]; rw [Finset.sum_filter]
    rw [Real.log_prod fun p hp => (hfac p hp).ne', hdd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Real.log_inv]; ring
  simp only [Function.comp]
  rw [show ∀ a b c : ℝ, a - b + c = (a + c) - b from fun a b c => by ring, ← hlog, Real.exp_sub,
    Real.exp_log hprod, Real.exp_log hlx]

end LeanClassics.MertensThird
end
end

-- Gamma estimate from the proof by @senamakel, with local names changed.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mo-338593.R1.H2.lean (via LTS Wiki)
section
open Real Filter Topology
namespace EulerEstimate
lemma log_lower {a : ℝ} (ha : 0 < a) :
    2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 ≤ log (1 + a⁻¹) := by
  have h := hasSum_log_one_add_inv ha
  have hle := sum_le_hasSum (Finset.range 2) (fun k _ => by positivity) h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hle
  norm_num at hle
  simpa [one_div, inv_pow] using hle
lemma difference_bound {a : ℝ} (ha : 0 < a) :
    1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2)
      ≤ log (1 + a⁻¹) := by
  refine le_trans ?_ (log_lower ha)
  rw [← sub_nonneg]
  have e : 2 * (1 / (2 * a + 1)) + 2 / 3 * (1 / (2 * a + 1)) ^ 3 -
      (1 / (2 * a) + 1 / (2 * (a + 1)) + 1 / (8 * (a + 1) ^ 2) - 1 / (8 * a ^ 2))
      = (4 * a ^ 2 + 2 * a + 1) * (4 * a ^ 2 + 6 * a + 3) /
        (24 * a ^ 2 * (a + 1) ^ 2 * (2 * a + 1) ^ 3) := by
    field_simp
    ring
  rw [e]
  positivity
noncomputable def upperSequence (m : ℕ) : ℝ :=
  (harmonic (m + 1) : ℝ) - log ((m + 1 : ℕ) : ℝ) - (1 / 2) / ((m + 1 : ℕ) : ℝ)
    + (1 / 8) / ((m + 1 : ℕ) : ℝ) ^ 2
lemma upper_antitone : Antitone upperSequence := by
  refine antitone_nat_of_succ_le (fun m => ?_)
  have ha : (0 : ℝ) < (m + 1 : ℕ) := by positivity
  have key := difference_bound ha
  have hlog : log (((m + 1 + 1 : ℕ) : ℝ)) =
      log ((m + 1 : ℕ) : ℝ) + log (1 + ((m + 1 : ℕ) : ℝ)⁻¹) := by
    rw [← log_mul ha.ne' (by positivity)]
    congr 1
    field_simp
    push_cast
    ring
  simp only [upperSequence]
  rw [hlog, harmonic_succ (m + 1)]
  push_cast at key ⊢
  have : (1 : ℝ) / (2 * (m + 1)) + 1 / (2 * (m + 1 + 1)) + 1 / (8 * (m + 1 + 1) ^ 2)
      - 1 / (8 * (m + 1) ^ 2) =
      ((m : ℝ) + 1 + 1)⁻¹ + 1 / 2 / (m + 1) - 1 / 2 / (m + 1 + 1)
        + 1 / 8 / (m + 1 + 1) ^ 2 - 1 / 8 / (m + 1) ^ 2 := by
    field_simp; ring
  linarith
lemma upper_limit : Tendsto upperSequence atTop (𝓝 eulerMascheroniConstant) := by
  have h1 : Tendsto (fun n : ℕ => (harmonic n : ℝ) - log n - (1 / 2) / n + (1 / 8) / (n : ℝ) ^ 2)
      atTop (𝓝 (eulerMascheroniConstant - 0 + 0)) := by
    refine (tendsto_harmonic_sub_log.sub (tendsto_const_div_atTop_nhds_zero_nat _)).add ?_
    have := (tendsto_const_div_atTop_nhds_zero_nat (1 / 8 : ℝ)).comp
      (tendsto_pow_atTop (α := ℕ) (n := 2) (by norm_num))
    refine this.congr (fun n => ?_)
    simp
  rw [sub_zero, add_zero] at h1
  exact (tendsto_add_atTop_iff_nat 1).mpr h1
lemma gamma_upper (m : ℕ) : eulerMascheroniConstant ≤ upperSequence m :=
  upper_antitone.le_of_tendsto upper_limit m
lemma gamma_bound : eulerMascheroniConstant < 0.5774 := by
  refine lt_of_le_of_lt (gamma_upper 15) ?_
  have hH : (harmonic 16 : ℝ) = 2436559 / 720720 := by
    norm_num [harmonic, Finset.sum_range_succ]
  have hl : log ((16 : ℕ) : ℝ) = 4 * log 2 := by
    rw [show ((16 : ℕ) : ℝ) = 2 ^ 4 by norm_num, log_pow]; norm_num
  simp only [upperSequence]
  norm_num only [Nat.reduceAdd] at hH hl ⊢
  rw [hH, hl]
  linarith [log_two_gt_d9]

lemma exp_gamma : exp eulerMascheroniConstant < 1783/1000 := by
  refine (exp_lt_exp.mpr gamma_bound).trans_le ?_
  have h := exp_bound' (x := 0.5774) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

end EulerEstimate
end

namespace CrossSieve

/-- Integer numerators for the short range. True denotes the lower weight. -/
def numerator (lo : Bool) (i : ℕ) : ℕ :=
  (if lo then [
    1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000,
    1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000, 1000000000,
    1000000000, 1018939729, 829198254, 677323125, 554545073, 454500607, 372469260, 304883593,
    249004124, 202697730, 164283027, 132420273, 106031578, 84242149, 66336424, 51724896,
    39918735, 30510174, 23157201, 17592444, 13372086, 10167744, 7734231, 5887109,
    4486793, 3427129, 2627085, 2024638, 1572237, 1233403, 980165, 791114,
    649915, 544165, 464509, 403961, 357372, 321026, 292230, 269029] else [
    0, 0, 0, 0, 0, 0, 0, 0,
    2814818997, 2390611158, 2051244917, 1773581657, 1542195632, 1346407481, 1178589087, 1033146499,
    905884254, 793594056, 693780563, 604473770, 524097671, 451376453, 385266269, 324904810,
    269573485, 218668678, 170949365, 133810559, 104763290, 81964867, 64030831, 49907945,
    38786342, 30037514, 23169773, 17795770, 13608499, 10363343, 7864514, 5954696,
    4507083, 3419192, 2608038, 2006330, 1558988, 1225726, 976927, 790730,
    650954, 545598, 465754, 404806, 357847, 321240, 292297, 269036]).getD i 0

def errQ (lo : Bool) (i : ℕ) : ℚ :=
  if i < 56 then (numerator lo i : ℚ) / 1000000000
  else (1/4000) * (7/8 : ℚ)^(i - 56)

def rhoQ (i : ℕ) : ℚ :=
  (10001/10000) * (((min i 56 : ℕ) : ℚ) + 1) / (min i 56 : ℕ)

noncomputable def loss (lo : Bool) (i : ℕ) : ℝ := errQ lo i
noncomputable def rho (i : ℕ) : ℝ := rhoQ i

lemma loss_nonneg (lo : Bool) (i : ℕ) : 0 ≤ loss lo i := by
  unfold loss errQ
  split <;> positivity

lemma rho_formula (i : ℕ) : rho i =
    (10001/10000) * (((min i 56 : ℕ) : ℝ) + 1) / (min i 56 : ℕ) := by
  unfold rho rhoQ
  push_cast
  rfl

lemma tail_eq (lo : Bool) {i : ℕ} (hi : 56 ≤ i) :
    loss lo (i+1) = loss lo i * (7/8) := by
  unfold loss errQ
  rw [if_neg (show ¬ i+1 < 56 by omega), if_neg (show ¬ i < 56 by omega),
    show i + 1 - 56 = (i - 56) + 1 by omega, pow_succ]
  push_cast
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem short_check : ∀ i : Fin 65, ∀ lo : Bool, 8 ≤ i.val →
    (lo = true → 16 < i.val) →
    rhoQ i.val * errQ lo (i.val + 1) +
      (rhoQ i.val - 1) * errQ (!lo) (i.val-8) ≤ errQ lo i.val := by
  decide +kernel

lemma step_bound (lo : Bool) (i : ℕ) (hi : 8 ≤ i) (hl : lo = true → 16 < i) :
    rho i * loss lo (i+1) + (rho i - 1) * loss (!lo) (i-8) ≤ loss lo i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hsmall : i < 65
    · have h := short_check ⟨i, hsmall⟩ lo hi hl
      unfold rho loss
      exact_mod_cast h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
    have hj : 64 ≤ j := by omega
    have h := ih j (by omega) (by omega) (by omega)
    have he : rho (j+1) = rho j := by
      simp only [rho_formula, min_eq_right (show 56 ≤ j+1 by omega),
        min_eq_right (show 56 ≤ j by omega)]
    rw [he, tail_eq lo (i:=j+1) (by omega), show j+1-8 = j-8+1 by omega,
      tail_eq (!lo) (i:=j-8) (by omega), tail_eq lo (i:=j) (by omega)]
    rw [tail_eq lo (i:=j) (by omega)] at h
    linarith only [h]

lemma initial_loss {i : ℕ} (hi : i ≤ 16) : loss true i = 1 := by
  unfold loss
  have h : ∀ j : Fin 17, errQ true j.val = 1 := by decide +kernel
  exact_mod_cast (show errQ true i = 1 from h ⟨i, by omega⟩)

lemma final_loss : loss true 38 ≤ 8/1000 := by
  unfold loss
  have h : ((errQ true 38 : ℚ) : ℝ) ≤ ((8/1000 : ℚ) : ℝ) := by
    exact_mod_cast (show errQ true 38 ≤ 8/1000 by decide +kernel)
  push_cast at h
  exact h

end CrossSieve

open Finset Real
namespace CrossSieve
noncomputable section

-- Signed evaluations and the prime model use the conventions of the Brun sieve in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-511808.R1.H1.lean (via LTS Wiki)
def signedProd (g : ℕ → ℝ) (t : Finset ℕ) : ℝ :=
  (-1) ^ t.card * ∏ p ∈ t, g p

def evaluate (s : Finset ℕ) (u : Finset ℕ → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, u t * signedProd g t

def density (s : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
  ∏ p ∈ s, (1 - g p)

def frequency (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)

lemma frequency_mem {p : ℕ} (hp : 2 < p) : frequency p ∈ Set.Icc (0 : ℝ) 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have hh : 0 < (p : ℝ) - 1 := by linarith
  exact ⟨div_nonneg zero_le_one hh.le, (div_le_iff₀ hh).mpr (by linarith)⟩

def V (s : Finset ℕ) := density s frequency

lemma V_nonneg {s : Finset ℕ} (h : ∀ p ∈ s, 2 < p) : 0 ≤ V s :=
  prod_nonneg fun p hp => sub_nonneg.mpr (frequency_mem (h p hp)).2

def gap (lo : Bool) (x y : ℝ) := if lo then y-x else x-y

lemma gap_insert (lo : Bool) (x y u z : ℝ) :
    gap lo (x-z*u) ((1-z)*y) =
      gap lo x y + z * gap (!lo) u y := by
  cases lo <;> simp [gap] <;> ring

/-- Pointwise lower (lo=true) or upper (lo=false) bound, with additive
error E at the probabilistic model and logarithmic support B. -/
structure Weight (lo : Bool) (s : Finset ℕ) (B E : ℝ) where
  coeff : Finset ℕ → ℝ
  binary : ∀ t ⊆ s, coeff t = 0 ∨ coeff t = 1
  level : ∀ t ⊆ s, coeff t ≠ 0 → ∑ p ∈ t, log (p : ℝ) ≤ B
  bound : ∀ g : ℕ → ℝ, (∀ p ∈ s, g p ∈ Set.Icc (0 : ℝ) 1) →
    0 ≤ gap lo (evaluate s coeff g) (density s g)
  err : gap lo (evaluate s coeff frequency) (V s) ≤ E

def Weight.weaken {lo : Bool} {s : Finset ℕ} {B E B' E' : ℝ}
    (w : Weight lo s B E) (hB : B ≤ B') (he : E ≤ E') : Weight lo s B' E' where
  coeff := w.coeff
  binary := w.binary
  level t ht hn := (w.level t ht hn).trans hB
  bound := w.bound
  err := w.err.trans he

def exactWeight (lo : Bool) (s : Finset ℕ) (B : ℝ)
    (hb : ∑ p ∈ s, log (p : ℝ) ≤ B) : Weight lo s B 0 where
  coeff := fun _ => 1
  binary := by simp
  level t ht _ := (sum_le_sum_of_subset_of_nonneg ht
    fun p _ _ => log_natCast_nonneg p).trans hb
  bound g _ := by
    have h := Finset.prod_sub (fun _ => (1 : ℝ)) g s
    simp [gap, density, evaluate, signedProd, h]
  err := by
    have h := Finset.prod_sub (fun _ => (1 : ℝ)) frequency s
    simp [gap, V, density, evaluate, signedProd, h]

def zeroLower (s : Finset ℕ) (B : ℝ) : Weight true s B (V s) where
  coeff := fun _ => 0
  binary := by simp
  level := by simp
  bound g hg := by
    simp only [gap, if_true, evaluate, zero_mul, sum_const_zero, sub_zero]
    exact prod_nonneg fun p hp => sub_nonneg.mpr (hg p hp).2
  err := by simp [gap, evaluate]

def joinAt (a : ℕ) (u v : Finset ℕ → ℝ) (t : Finset ℕ) :=
  if a ∈ t then v (t.erase a) else u t

lemma evaluate_joinAt {s : Finset ℕ} {a : ℕ} (ha : a ∉ s) (u v : Finset ℕ → ℝ)
    (g : ℕ → ℝ) :
    evaluate (insert a s) (joinAt a u v) g = evaluate s u g - g a * evaluate s v g := by
  unfold evaluate
  rw [sum_powerset_insert ha, mul_sum, sub_eq_add_neg, ← sum_neg_distrib]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    simp only [joinAt, if_neg hat]
  · apply sum_congr rfl
    intro t ht
    have hat : a ∉ t := fun h => ha (mem_powerset.mp ht h)
    simp only [joinAt, mem_insert_self, if_true, erase_insert hat, signedProd,
      card_insert_of_notMem hat, prod_insert hat, pow_succ]
    ring

def appendPrime {lo : Bool} {s : Finset ℕ} {a : ℕ} {B B' E E' : ℝ}
    (ha : a ∉ s) (ha2 : 2 < a) (hb : log a + B' ≤ B)
    (u : Weight lo s B E) (v : Weight (!lo) s B' E') :
    Weight lo (insert a s) B (E + frequency a * E') where
  coeff := joinAt a u.coeff v.coeff
  binary t ht := by
    unfold joinAt
    split
    · exact v.binary _ (subset_insert_iff.mp ht)
    · exact u.binary _ ((subset_insert_iff_of_notMem (by assumption)).mp ht)
  level t ht hn := by
    by_cases hat : a ∈ t
    · rw [joinAt, if_pos hat] at hn
      have hv := v.level _ (subset_insert_iff.mp ht) hn
      rw [← add_sum_erase t _ hat]
      exact (add_le_add le_rfl hv).trans hb
    · rw [joinAt, if_neg hat] at hn
      exact u.level _ ((subset_insert_iff_of_notMem hat).mp ht) hn
  bound g hg := by
    have hs : ∀ p ∈ s, g p ∈ Set.Icc (0:ℝ) 1 :=
      fun p hp => hg p (mem_insert_of_mem hp)
    have hd : density (insert a s) g = (1-g a) * density s g := prod_insert ha
    rw [evaluate_joinAt ha, hd, gap_insert]
    exact add_nonneg (u.bound g hs)
      (mul_nonneg (hg a (mem_insert_self ..)).1 (v.bound g hs))
  err := by
    have hd : V (insert a s) = (1-frequency a) * V s := prod_insert ha
    rw [evaluate_joinAt ha, hd, gap_insert]
    exact add_le_add u.err (mul_le_mul_of_nonneg_left v.err (frequency_mem ha2).1)

end
end CrossSieve

open Filter Finset Real Topology
namespace CrossSieve
noncomputable section

def localTerm (p : ℕ) : ℝ := 1 - 1 / ((p:ℝ)-1)^2
def product (n : ℕ) := ∏ p ∈ (Ioc 2 n).filter Nat.Prime, localTerm p

lemma localTerm_pos {p : ℕ} (hp : 2 < p) : 0 < localTerm p := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h1 : 1 < ((p:ℝ)-1)^2 := by nlinarith
  exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < ((p:ℝ)-1)^2)).mpr (by linarith))

lemma product_nonneg (n : ℕ) : 0 ≤ product n :=
  prod_nonneg fun _ hp => (localTerm_pos (mem_Ioc.mp (mem_filter.mp hp).1).1).le

lemma product_anti : Antitone product := by
  intro n m h
  apply prod_le_prod_of_subset_of_le_one
  · exact filter_subset_filter _ (Ioc_subset_Ioc_right h)
  · intro p hp
    exact (localTerm_pos (mem_Ioc.mp (mem_filter.mp hp).1).1).le
  · intro p _ _
    exact sub_le_self _ (by positivity)

lemma product_base : 654/1000 * ((100:ℕ) : ℝ) / (((100:ℕ) : ℝ) - 1) ≤ product 100 := by
  have h : (Ioc 2 100).filter Nat.Prime =
      {3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} := by
    decide +kernel
  rw [product, h]
  norm_num [localTerm]

/-- The estimate telescopes even if all integers above 100 are included. -/
lemma product_telescope (n : ℕ) (hn : 100 ≤ n) :
    654/1000 * (n : ℝ) / ((n : ℝ)-1) ≤ product n := by
  induction n, hn using Nat.le_induction with
  | base => exact product_base
  | succ n hn ih =>
    have hn0 : (100:ℝ) ≤ n := by exact_mod_cast hn
    have haux : (Ioc 2 (n+1)).filter Nat.Prime =
        if (n+1).Prime then insert (n+1) ((Ioc 2 n).filter Nat.Prime)
        else (Ioc 2 n).filter Nat.Prime := by
      have hI : Ioc 2 (n+1) = insert (n+1) (Ioc 2 n) := by
        ext p
        simp only [mem_insert, mem_Ioc]
        omega
      rw [hI, filter_insert]
    have hstep : product n * localTerm (n+1) ≤ product (n+1) := by
      unfold product
      rw [haux]
      split
      · rw [prod_insert (by simp), mul_comm]
      · exact mul_le_of_le_one_right (product_nonneg n) (sub_le_self _ (by positivity))
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right ih
      (localTerm_pos (by omega : 2 < n+1)).le).trans hstep)
    have h1 : 0 < (n:ℝ)-1 := by linarith
    have h2 : 0 < (n:ℝ) := by linarith
    apply le_of_eq
    unfold localTerm
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

lemma product_lower (n : ℕ) (hn : 100 ≤ n) : 654/1000 ≤ product n := by
  have hn0 : (100:ℝ) ≤ n := by exact_mod_cast hn
  refine le_trans ?_ (product_telescope n hn)
  rw [le_div_iff₀ (by linarith : 0 < (n:ℝ)-1)]
  linarith

/-- Primes in (2, exp T]. -/
def logPrimes (T : ℝ) : Finset ℕ := (Ioc 2 ⌊exp T⌋₊).filter Nat.Prime

lemma logPrimes_mono : Monotone logPrimes := fun _ _ h =>
  filter_subset_filter _ (Ioc_subset_Ioc_right (Nat.floor_mono (exp_le_exp.mpr h)))

lemma mem_logPrimes {p : ℕ} {T : ℝ} :
    p ∈ logPrimes T ↔ p.Prime ∧ 2 < p ∧ log (p : ℝ) ≤ T := by
  simp only [logPrimes, mem_filter, mem_Ioc]
  constructor
  · intro ⟨⟨hp, hpl⟩, hpr⟩
    exact ⟨hpr, hp, (log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mpr
      ((Nat.le_floor_iff (exp_pos _).le).mp hpl)⟩
  · intro ⟨hpr, hp, hpl⟩
    exact ⟨⟨hp, (Nat.le_floor_iff (exp_pos _).le).mpr
      ((log_le_iff_le_exp (by positivity : 0 < (p : ℝ))).mp hpl)⟩, hpr⟩

def invM (x : ℝ) :=
  ∏ p ∈ (Icc 0 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹

lemma prod_identity {T : ℝ} (h : 2 ≤ exp T) :
    V (logPrimes T) * invM (exp T) = 2 * product ⌊exp T⌋₊ := by
  have hh : 2 ≤ ⌊exp T⌋₊ := (Nat.le_floor_iff (exp_pos _).le).mpr (by simpa using h)
  have he : (Icc 0 ⌊exp T⌋₊).filter Nat.Prime = insert 2 (logPrimes T) := by
    ext p
    simp only [logPrimes, mem_insert, mem_filter, mem_Ioc, mem_Icc]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩
      have := hp.two_le
      rcases eq_or_lt_of_le this with h'|h'
      · exact Or.inl h'.symm
      exact Or.inr ⟨⟨h', hle⟩, hp⟩
    · rintro (rfl|⟨⟨_, hle⟩, hp⟩)
      · exact ⟨⟨by decide, hh⟩, Nat.prime_two⟩
      exact ⟨⟨Nat.zero_le _, hle⟩, hp⟩
  rw [invM, he, prod_insert (by simp [logPrimes]), mul_left_comm]
  have h2 : ((1:ℝ) - 1 / ((2 : ℕ):ℝ))⁻¹ = 2 := by norm_num
  rw [h2, V, density, ← prod_mul_distrib]
  apply congrArg (fun x : ℝ => 2*x)
  apply prod_congr rfl
  intro p hp
  have h2p : (2:ℝ) < p := by exact_mod_cast (mem_logPrimes.mp hp).2.1
  have h0 : 0 < (p:ℝ) := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have hi : 0 < 1-1/(p:ℝ) := sub_pos.mpr ((div_lt_iff₀ h0).mpr (by linarith))
  unfold localTerm frequency
  field_simp
  ring

lemma scaled_limit :
    ∃ c : ℝ, 73/100 < c ∧ Tendsto (fun T : ℝ => T * V (logPrimes T)) atTop (𝓝 c) := by
  have hb : BddBelow (Set.range product) := ⟨0, by rintro _ ⟨n, rfl⟩; exact product_nonneg n⟩
  have hlim := tendsto_atTop_ciInf product_anti hb
  have hlow : 654/1000 ≤ ⨅ n, product n :=
    ge_of_tendsto hlim (by filter_upwards [eventually_ge_atTop 100] with n hn using product_lower n hn)
  have hM : Tendsto (fun T : ℝ => invM (exp T) / T) atTop (𝓝 (exp eulerMascheroniConstant)) := by
    simpa only [Function.comp_def, log_exp, invM] using
      LeanClassics.MertensThird.tendsto_prod_div_log.comp tendsto_exp_atTop
  have hlim' := hlim.comp ((tendsto_nat_floor_atTop (α := ℝ)).comp tendsto_exp_atTop)
  refine ⟨2 * (⨅ n, product n) / exp eulerMascheroniConstant, ?_, ?_⟩
  · rw [lt_div_iff₀ (exp_pos _)]
    linarith only [hlow, EulerEstimate.exp_gamma]
  · refine ((hlim'.const_mul 2).div hM (exp_pos _).ne').congr' ?_
    filter_upwards [tendsto_exp_atTop.eventually_ge_atTop 2] with T hT
    simp only [Pi.div_apply, Function.comp_apply, ← prod_identity hT]
    have hpos : 0 < invM (exp T) := by
      apply prod_pos
      intro p hp
      have hp' : (1:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.one_lt
      exact inv_pos.mpr (sub_pos.mpr (one_div_lt_one_div_of_lt (by norm_num) hp' |>.trans_eq
        (one_div_one : (1:ℝ)/1 = 1)))
    rw [div_div_eq_mul_div, mul_right_comm, mul_div_cancel_right₀ _ hpos.ne', mul_comm]

lemma product_scale :
    ∃ A : ℝ, 100 ≤ A ∧ ∀ T : ℝ, A ≤ T → 73/100 ≤ T * V (logPrimes T) ∧
      ∀ U : ℝ, A ≤ U → U * V (logPrimes U) ≤ 10001/10000 * (T * V (logPrimes T)) := by
  obtain ⟨c, hc, h⟩ := scaled_limit
  have h0 : ∀ᶠ T : ℝ in atTop, 73/100 < T * V (logPrimes T) ∧
      99999/100000*c < T * V (logPrimes T) ∧ T * V (logPrimes T) < 100001/100000*c :=
    (h.eventually (lt_mem_nhds hc)).and ((h.eventually (lt_mem_nhds (by linarith :
      99999/100000*c < c))).and (h.eventually (gt_mem_nhds (by linarith : c < 100001/100000*c))))
  obtain ⟨A,hA⟩ := eventually_atTop.mp h0
  refine ⟨max 100 A, le_max_left .., fun T hT => ?_⟩
  have ht := hA T ((le_max_right ..).trans hT)
  refine ⟨ht.1.le, fun U hU => ?_⟩
  have hu := hA U ((le_max_right ..).trans hU)
  linarith only [hu.2.2, ht.2.1, hc]

end
end CrossSieve

open Finset Real
namespace CrossSieve
noncomputable section

/-- Sweep a band of primes by one-step Buchstab substitutions. The error
from the opposite weights telescopes against the decrease of the density. -/
lemma sweep {s base : Finset ℕ} (hbase : base ⊆ s) (hs : ∀ p ∈ s, 2 < p)
    {B B' : ℝ} (hlev : ∀ p ∈ s, log (p:ℝ) + B' ≤ B)
    {E e : ℝ} {lo : Bool}
    (start : Nonempty (Weight lo base B E))
    (child : ∀ t ⊆ s, t.card < s.card → Nonempty (Weight (!lo) t B' (e * V t))) :
    Nonempty (Weight lo s B (E + e * (V base - V s))) := by
  suffices h : ∀ t ⊆ s, base ⊆ t →
      Nonempty (Weight lo t B (E + e * (V base - V t))) from h s Subset.rfl hbase
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro hts hbt
    by_cases h : t ⊆ base
    · rw [Subset.antisymm h hbt, sub_self, mul_zero, add_zero]
      exact start
    obtain ⟨a, hat, ha⟩ := not_subset.mp h
    have he := erase_ssubset hat
    have hes := (erase_subset a t).trans hts
    have hbe : base ⊆ t.erase a := by
      intro p hp
      exact mem_erase.mpr ⟨by rintro rfl; exact ha hp, hbt hp⟩
    obtain ⟨u⟩ := ih (t.erase a) he hes hbe
    obtain ⟨v⟩ := child (t.erase a) hes
      (lt_of_lt_of_le (card_lt_card he) (card_le_card hts))
    have z := appendPrime (notMem_erase a t) (hs a (hts hat)) (hlev a (hts hat)) u v
    have hv : V t = (1 - frequency a) * V (t.erase a) := by
      exact (mul_prod_erase t (fun p => 1 - frequency p) hat).symm
    rw [insert_erase hat] at z
    exact ⟨z.weaken le_rfl (by rw [hv]; exact le_of_eq (by ring))⟩

def widthIndex (i : ℕ) : ℝ := min i 56
def shorten (i : ℕ) (T : ℝ) := widthIndex i * T / (widthIndex i + 1)
def capacity (C T : ℝ) (i : ℕ) := (i:ℝ) / 8 * T + C

lemma index_bounds {i : ℕ} (hi : 8 ≤ i) :
    8 ≤ widthIndex i ∧ widthIndex i ≤ 56 ∧ widthIndex i ≤ i := by
  unfold widthIndex
  exact_mod_cast (show 8 ≤ min i 56 ∧ min i 56 ≤ 56 ∧ min i 56 ≤ i by omega)

lemma shorten_bounds {i : ℕ} (hi : 8 ≤ i) {T : ℝ} (hT : 100 ≤ T) :
    T/2 ≤ shorten i T ∧ shorten i T ≤ T - 1 := by
  obtain ⟨h1,h2,_⟩ := index_bounds hi
  have h : 0 < widthIndex i + 1 := by linarith
  unfold shorten
  rw [le_div_iff₀ h, div_le_iff₀ h]
  constructor <;> nlinarith

lemma start_level {i : ℕ} (hi : 8 ≤ i) {T C : ℝ} (hT : 0 ≤ T) :
    capacity C (shorten i T) (i+1) ≤ capacity C T i := by
  obtain ⟨h1,_,h3⟩ := index_bounds hi
  unfold capacity shorten
  push_cast
  have h : 0 < widthIndex i + 1 := by linarith
  rw [add_le_add_iff_right, ← mul_div_assoc, div_le_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_right h3 hT]

lemma child_level {i : ℕ} (hi : 8 ≤ i) {T C : ℝ} {p : ℕ} (hp : log (p:ℝ) ≤ T) :
    log (p:ℝ) + capacity C T (i-8) ≤ capacity C T i := by
  unfold capacity
  push_cast [Nat.cast_sub hi]
  linarith

lemma promote {i : ℕ} {lo : Bool} (hi : 8 ≤ i) (hl : lo = true → 16 < i)
    {s base : Finset ℕ} (hb : base ⊆ s) (hs : ∀ p ∈ s, 2 < p)
    {C T : ℝ} (hT : 0 ≤ T) (hlog : ∀ p ∈ s, log (p:ℝ) ≤ T)
    (hr : V base ≤ rho i * V s)
    (start : Nonempty (Weight lo base (capacity C (shorten i T) (i+1))
      (loss lo (i+1) * V base)))
    (child : ∀ t ⊆ s, t.card < s.card → Nonempty
      (Weight (!lo) t (capacity C T (i-8)) (loss (!lo) (i-8) * V t))) :
    Nonempty (Weight lo s (capacity C T i) (loss lo i * V s)) := by
  obtain ⟨w⟩ := start
  obtain ⟨u⟩ := sweep hb hs (fun p hp => child_level (C := C) hi (hlog p hp))
    ⟨w.weaken (start_level hi hT) le_rfl⟩ child
  refine ⟨u.weaken le_rfl ?_⟩
  have h1 := mul_le_mul_of_nonneg_left hr (add_nonneg (loss_nonneg lo (i+1))
    (loss_nonneg (!lo) (i-8)))
  have h2 := mul_le_mul_of_nonneg_right (step_bound lo i hi hl) (V_nonneg hs)
  linarith only [h1,h2]

end
end CrossSieve

open Finset Real
namespace CrossSieve
noncomputable section

/-- Passing to a subset of primes can only reduce the density ratio. -/
lemma restrict_ratio {u v s : Finset ℕ} (hu : u ⊆ v) (hs : s ⊆ v)
    (hv : ∀ p ∈ v, 2 < p) {r : ℝ} (h : V u ≤ r * V v) :
    V (s ∩ u) ≤ r * V s := by
  have hsu : s ∪ u ⊆ v := union_subset hs hu
  have hv0 : 0 < V v := by
    apply prod_pos
    intro p hp
    have hp' : (2:ℝ) < p := by exact_mod_cast hv p hp
    unfold frequency
    exact sub_pos.mpr ((div_lt_iff₀ (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))
  have hle : V v ≤ V (s ∪ u) :=
    prod_le_prod_of_subset_of_le_one hsu
      (fun p hp => sub_nonneg.mpr (frequency_mem (hv p hp)).2)
      (fun p hp _ => sub_le_self _ (frequency_mem (hv p hp)).1)
  apply le_of_mul_le_mul_left _ hv0
  calc
    _ ≤ V (s ∪ u) * V (s ∩ u) := mul_le_mul_of_nonneg_right hle
      (V_nonneg fun p hp => hv p (hs (mem_inter.mp hp).1))
    _ = V s * V u := prod_union_inter
    _ ≤ V s * (r * V v) := mul_le_mul_of_nonneg_left h (V_nonneg fun p hp => hv p (hs hp))
    _ = _ := by ring

lemma main_ratio {i : ℕ} (hi : 8 ≤ i) {T : ℝ} (hT : 100 ≤ T)
    (h : shorten i T * V (logPrimes (shorten i T)) ≤ 10001/10000 * (T * V (logPrimes T))) :
    V (logPrimes (shorten i T)) ≤ rho i * V (logPrimes T) := by
  have hj : 0 < widthIndex i := lt_of_lt_of_le (by norm_num) (index_bounds hi).1
  have hx : 0 < shorten i T := by linarith [(shorten_bounds hi hT).1]
  apply le_of_mul_le_mul_left _ hx
  refine h.trans (le_of_eq ?_)
  rw [rho_formula, Nat.cast_min, Nat.cast_ofNat]
  change 10001/10000 * (T * V (logPrimes T)) =
    (widthIndex i * T / (widthIndex i + 1)) *
      (10001/10000 * (widthIndex i + 1) / widthIndex i * V (logPrimes T))
  field_simp

/-- Simultaneous induction on the rounded logarithmic threshold and the
number of primes. The initial subband decreases the first argument and
every Buchstab child decreases the second. -/
theorem sharp_weights :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 0 ≤ T →
      Nonempty (Weight true (logPrimes T) (38/8*T + C) (8/1000 * V (logPrimes T))) := by
  obtain ⟨A,hA,hscale⟩ := product_scale
  let C := ∑ p ∈ logPrimes (2*A), log (p:ℝ)
  have gen : ∀ n : ℕ, ∀ T : ℝ, 0 ≤ T → T ≤ n → ∀ s ⊆ logPrimes T, ∀ lo i,
      (lo = false → 8 ≤ i) →
      Nonempty (Weight lo s (capacity C T i) (loss lo i * V s)) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T ht htn s
      induction s using Finset.strongInductionOn with
      | _ s inner =>
        intro hs lo i hi
        have hp : ∀ p ∈ s, 2 < p := fun p h => (mem_logPrimes.mp (hs h)).2.1
        have hpos := V_nonneg hp
        by_cases hsmall : T ≤ 2*A
        · have hsum : ∑ p ∈ s, log (p:ℝ) ≤ C :=
            sum_le_sum_of_subset_of_nonneg (hs.trans (logPrimes_mono hsmall))
              (fun p _ _ => log_natCast_nonneg p)
          have hcap : C ≤ capacity C T i := le_add_of_nonneg_left (by positivity)
          exact ⟨(exactWeight lo s _ (hsum.trans hcap)).weaken le_rfl
            (mul_nonneg (loss_nonneg lo i) hpos)⟩
        by_cases hzero : lo = true ∧ i ≤ 16
        · obtain ⟨rfl, hi'⟩ := hzero
          rw [initial_loss hi', one_mul]
          exact ⟨zeroLower s _⟩
        have hi' : 8 ≤ i := by
          cases lo with
          | false => exact hi rfl
          | true => have h : ¬ i ≤ 16 := fun h => hzero ⟨rfl, h⟩
                    omega
        have hl : lo = true → 16 < i := fun h => by
          by_contra! h'
          exact hzero ⟨h,h'⟩
        have hT : 100 ≤ T := by linarith
        have hu := shorten_bounds hi' hT
        let U := shorten i T
        have huA : A ≤ U := by unfold U; linarith [hu.1]
        have huT : U ≤ T := by unfold U; linarith [hu.2]
        have hn : 0 < n := by exact_mod_cast (by linarith : (0:ℝ) < n)
        have hun : U ≤ ((n-1:ℕ):ℝ) := by
          rw [Nat.cast_sub hn, Nat.cast_one]
          unfold U; linarith [hu.2]
        have hbase := ih (n-1) (by omega) U (by linarith) hun (s ∩ logPrimes U)
          inter_subset_right lo (i+1) (by omega)
        have hr := main_ratio hi' hT ((hscale T (by linarith)).2 U huA)
        refine promote hi' hl inter_subset_left hp ht
          (fun p h => (mem_logPrimes.mp (hs h)).2.2)
          (restrict_ratio (logPrimes_mono huT) hs (fun p h => (mem_logPrimes.mp h).2.1) hr)
          hbase ?_
        intro t hts hcard
        have hlt : t ⊂ s := ⟨hts, fun h => (not_le.mpr hcard) (card_le_card h)⟩
        refine inner t hlt (hts.trans hs) (!lo) (i-8) ?_
        intro h
        have hlo : lo = true := by cases lo <;> simp_all only [Bool.not_true, Bool.not_false, Bool.false_eq_true]
        have := hl hlo
        omega
  refine ⟨C, sum_nonneg fun p _ => log_natCast_nonneg p, fun T ht => ?_⟩
  obtain ⟨w⟩ := gen ⌈T⌉₊ T ht (Nat.le_ceil T) (logPrimes T) Subset.rfl true 38 (by decide)
  have hV := V_nonneg (s := logPrimes T) (fun p h => (mem_logPrimes.mp h).2.1)
  exact ⟨w.weaken (by norm_num [capacity]) (mul_le_mul_of_nonneg_right final_loss hV)⟩

end
end CrossSieve

open Filter Finset Real
namespace CrossSieve
noncomputable section

-- Transfer to prime counts adapted from the Brun sieve in
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-511808.R1.H1.lean (via LTS Wiki)
def modulus (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

lemma modulus_factors {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (modulus t).primeFactors = t :=
  Nat.primeFactors_prod ht

lemma modulus_squarefree {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    Squarefree (modulus t) := by
  refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
    (fun p hp => (ht p hp).squarefree)
  change IsRelPrime p q
  rw [← Nat.coprime_iff_isRelPrime]
  exact (Nat.coprime_primes (ht p hp) (ht q hq)).mpr hpq

lemma modulus_odd {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime ∧ 2 < p) :
    Odd (modulus t) := by
  have hn := (modulus_squarefree (fun p hp => (ht p hp).1)).ne_zero
  have he := modulus_factors (fun p hp => (ht p hp).1)
  apply Nat.not_even_iff_odd.mp
  rw [even_iff_two_dvd]
  intro hd
  have hh : 2 ∈ (modulus t).primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn⟩
  rw [he] at hh
  exact (lt_irrefl 2) (ht 2 hh).2

lemma modulus_dvd_iff {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    modulus t ∣ m ↔ ∀ p ∈ t, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q => q) hp).trans h
  · intro h
    have hh : t ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hh).trans (Nat.prod_primeFactors_dvd m)

lemma modulus_totient {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    ∏ p ∈ t, frequency p = 1 / ((modulus t).totient : ℝ) := by
  have hs := modulus_squarefree ht
  have hφ : (modulus t).totient = ∏ p ∈ t, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul, modulus_factors ht]
  rw [hφ, Nat.cast_prod]
  calc
    _ = ∏ p ∈ t, 1 / (((p - 1 : ℕ) : ℝ)) := by
      exact prod_congr rfl fun p hp => by
        simp [frequency, Nat.cast_sub (ht p hp).one_lt.le]
    _ = _ := by rw [prod_div_distrib]; simp

lemma modulus_log {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    log (modulus t : ℝ) = ∑ p ∈ t, log (p : ℝ) := by
  unfold modulus
  rw [Nat.cast_prod, log_prod]
  exact fun p hp => by exact_mod_cast (ht p hp).ne_zero

def divisibleCount (x d : ℕ) : ℝ :=
  (((range (x + 1)).filter (fun p => p.Prime ∧ d ∣ p + 2)).card : ℝ)

def remainder (x d : ℕ) : ℝ :=
  divisibleCount x d - (x.primeCounting : ℝ) / (d.totient : ℝ)

def eligible (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter (fun d : ℕ => Squarefree d ∧ Odd d ∧ (d : ℝ) ≤ (x : ℝ) ^ (12 / 25 : ℝ))

def selected (s : Finset ℕ) (x : ℕ) : Finset ℕ :=
  x.primesLE.filter (fun p => ∀ q ∈ s, ¬q ∣ p + 2)

def divIndicator (p q : ℕ) : ℝ := if q ∣ p + 2 then 1 else 0

lemma divIndicator_mem (p q : ℕ) : divIndicator p q ∈ Set.Icc (0 : ℝ) 1 := by
  unfold divIndicator
  split_ifs <;> norm_num

lemma indicator_prod {t : Finset ℕ} (ht : ∀ q ∈ t, q.Prime) (p : ℕ) :
    ∏ q ∈ t, divIndicator p q = if modulus t ∣ p + 2 then 1 else 0 := by
  have hnon : p + 2 ≠ 0 := by omega
  simp only [modulus_dvd_iff ht hnon]
  split_ifs with h
  · exact prod_eq_one fun q hq => if_pos (h q hq)
  · push Not at h
    obtain ⟨q, hq, hn⟩ := h
    exact prod_eq_zero hq (if_neg hn)

lemma density_indicator (s : Finset ℕ) (p : ℕ) :
    density s (divIndicator p) = if ∀ q ∈ s, ¬q ∣ p + 2 then 1 else 0 := by
  unfold density
  split_ifs with h
  · exact prod_eq_one fun q hq => by simp [divIndicator, h q hq]
  · push Not at h
    obtain ⟨q, hq, hd⟩ := h
    exact prod_eq_zero hq (by simp [divIndicator, hd])

lemma sum_evaluate_divIndicator {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime)
    (x : ℕ) (c : Finset ℕ → ℝ) :
    ∑ p ∈ x.primesLE, evaluate s c (divIndicator p) =
      ∑ t ∈ s.powerset, (c t * (-1) ^ t.card) * divisibleCount x (modulus t) := by
  unfold evaluate
  rw [sum_comm]
  apply sum_congr rfl
  intro t ht
  simp only [signedProd, ← mul_assoc, ← mul_sum]
  congr 1
  simp_rw [indicator_prod (fun q hq => hs q (mem_powerset.mp ht hq))]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, divisibleCount,
    Nat.primesLE_eq_filter_range, filter_filter]

lemma error_le {s : Finset ℕ} {B E : ℝ} (w : Weight true s B E)
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) {x : ℕ} (hx : 0 < x)
    (hlevel : B ≤ (12/25) * log (x : ℝ)) :
    -(∑ d ∈ eligible x, |remainder x d|) ≤
      ∑ t ∈ s.powerset, (w.coeff t * (-1) ^ t.card) * remainder x (modulus t) := by
  classical
  let support := s.powerset.filter (fun t => w.coeff t ≠ 0)
  have he : (∑ t ∈ s.powerset, (w.coeff t * (-1) ^ t.card) * remainder x (modulus t)) =
      ∑ t ∈ support, (w.coeff t * (-1) ^ t.card) * remainder x (modulus t) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro t ht
    split_ifs with h <;> simp_all
  have hinj : Set.InjOn modulus (support : Set (Finset ℕ)) := by
    intro a ha b hb hab
    have ha' := mem_powerset.mp (mem_filter.mp (mem_coe.mp ha)).1
    have hb' := mem_powerset.mp (mem_filter.mp (mem_coe.mp hb)).1
    rw [← modulus_factors (fun p hp => (hs p (ha' hp)).1),
      ← modulus_factors (fun p hp => (hs p (hb' hp)).1), hab]
  have hsub : support.image modulus ⊆ eligible x := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hd
    have hts := mem_powerset.mp (mem_filter.mp ht).1
    have hp : ∀ p ∈ t, p.Prime ∧ 2 < p := fun p hp => hs p (hts hp)
    have hsq := modulus_squarefree (fun p hp' => (hp p hp').1)
    have hmod : 0 < modulus t := Nat.pos_of_ne_zero hsq.ne_zero
    have hlog := w.level t hts (mem_filter.mp ht).2
    have hx1 : (1:ℝ) ≤ x := by exact_mod_cast hx
    have hx0 : (0:ℝ) < x := by exact_mod_cast hx
    have hpow : (modulus t : ℝ) ≤ (x : ℝ) ^ (12 / 25 : ℝ) := by
      rw [← log_le_log_iff (by exact_mod_cast hmod) (rpow_pos_of_pos hx0 _), log_rpow hx0,
        modulus_log (fun p hp' => (hp p hp').1)]
      exact hlog.trans hlevel
    have hle : modulus t ≤ x := by
      exact_mod_cast hpow.trans (rpow_le_self_of_one_le hx1 (by norm_num))
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hle), hsq, modulus_odd hp, hpow⟩
  have hsum : ∑ t ∈ support, |remainder x (modulus t)| ≤ ∑ d ∈ eligible x, |remainder x d| := by
    rw [← sum_image (f := fun d => |remainder x d|) hinj]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => abs_nonneg _)
  rw [he]
  refine (neg_le_neg hsum).trans ?_
  rw [← sum_neg_distrib]
  apply sum_le_sum
  intro t ht
  have hcoeff : |w.coeff t * (-1) ^ t.card| ≤ 1 := by
    rcases w.binary t (mem_powerset.mp (mem_filter.mp ht).1) with hq|hq <;>
      simp [hq, abs_pow]
  have habs : |(w.coeff t * (-1) ^ t.card) * remainder x (modulus t)| ≤
      |remainder x (modulus t)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hcoeff
  exact (neg_le_neg habs).trans (neg_abs_le _)

lemma sift_bound {s : Finset ℕ} {B : ℝ} (w : Weight true s B (8/1000 * V s))
    (hs : ∀ p ∈ s, p.Prime ∧ 2 < p) {x : ℕ} (hx : 0 < x)
    (hlevel : B ≤ (12/25) * log (x : ℝ)) :
    (992 / 1000 : ℝ) * (x.primeCounting : ℝ) * V s -
      ∑ d ∈ eligible x, |remainder x d| ≤ ((selected s x).card : ℝ) := by
  have hmodel : 992/1000 * V s ≤ evaluate s w.coeff frequency := by
    have h := w.err
    simp only [gap, if_true] at h
    linarith
  have herr := error_le w hs hx hlevel
  have hpoint : (∑ p ∈ x.primesLE, evaluate s (w.coeff) (divIndicator p)) ≤
      ((selected s x).card : ℝ) := by
    calc
      _ ≤ ∑ p ∈ x.primesLE, density s (divIndicator p) := by
        apply sum_le_sum
        intro p hp
        simpa only [gap, if_true, sub_nonneg] using
          w.bound (divIndicator p) (fun q _ => divIndicator_mem p q)
      _ = _ := by
        simp_rw [density_indicator]
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        rfl
  have he : (∑ p ∈ x.primesLE, evaluate s (w.coeff) (divIndicator p)) =
      (x.primeCounting : ℝ) * evaluate s (w.coeff) frequency +
        ∑ t ∈ s.powerset, (w.coeff t * (-1) ^ t.card) * remainder x (modulus t) := by
    rw [sum_evaluate_divIndicator (fun p hp => (hs p hp).1), evaluate, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    rw [signedProd, modulus_totient (fun p hp => (hs p (mem_powerset.mp ht hp)).1), remainder]
    ring
  rw [he] at hpoint
  have hm := mul_le_mul_of_nonneg_left hmodel (Nat.cast_nonneg x.primeCounting)
  linarith


end
end CrossSieve

open Filter Finset Real
namespace CrossSieve
noncomputable section

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/mse-511808.lean (via LTS Wiki)
lemma tendsto_div_log_sq :
    Tendsto (fun x : ℕ => (x : ℝ) / Real.log (x : ℝ) ^ 2) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhds 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ 2 / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    have := Real.log_pos hx
    positivity
  have h1 : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_iff.mpr ⟨h0, hpos⟩
  have h2 : Tendsto (fun x : ℝ => x / Real.log x ^ 2) atTop atTop := by
    have := h1.inv_tendsto_nhdsGT_zero
    refine this.congr (fun x => ?_)
    simp [inv_div]
  exact h2.comp tendsto_natCast_atTop_atTop


lemma count_lower :
    ∀ᶠ x : ℕ in atTop, 999/1000 * (x:ℝ) ≤ x.primeCounting * log x := by
  have hθ := OMAPNT.tendsto_theta_div.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0, hθ.eventually (lt_mem_nhds
    (by norm_num : (999:ℝ)/1000 < 1))] with x hx h
  have hh : 999/1000 * (x:ℝ) ≤ Chebyshev.theta x :=
    (le_div_iff₀ (by positivity : 0 < (x:ℝ))).mp h.le
  rw [Chebyshev.theta_eq_sum_primesLE_log] at hh
  calc
    _ ≤ ∑ p ∈ x.primesLE, log (p:ℝ) := hh
    _ ≤ ∑ _ ∈ x.primesLE, log (x:ℝ) := by
      apply sum_le_sum
      intro p hp
      have := (Nat.mem_primesLE.mp hp).2.pos
      exact log_le_log (by positivity) (by exact_mod_cast (Nat.mem_primesLE.mp hp).1)
    _ = _ := by rw [sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting]

def starts (x : ℕ) : Finset ℕ :=
  (Icc 32 x).filter fun p => p.Prime ∧ ∀ q ∈ (p+2).primeFactorsList, x < q^10

lemma keep_large {x : ℕ} (hx : 0 < x) :
    ((selected (logPrimes (log x/10)) x).card : ℝ) ≤ ((starts x).card:ℝ) + 32 := by
  have h : selected (logPrimes (log x/10)) x ⊆ starts x ∪ range 32 := by
    intro p hp
    obtain ⟨hm, hs⟩ := mem_filter.mp hp
    obtain ⟨hpX, hpP⟩ := Nat.mem_primesLE.mp hm
    rcases lt_or_ge p 32 with hsmall|hlarge
    · exact mem_union.mpr (Or.inr (mem_range.mpr hsmall))
    refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_Icc.mpr ⟨hlarge,hpX⟩, hpP, ?_⟩))
    intro q hq
    have hqp := Nat.prime_of_mem_primeFactorsList hq
    have hd := Nat.dvd_of_mem_primeFactorsList hq
    have hq2 : 2 < q := by
      rcases eq_or_lt_of_le hqp.two_le with h2|h2
      · subst q
        have hodd := hpP.eq_two_or_odd.resolve_left (by omega)
        omega
      exact h2
    by_contra! hle
    apply hs q (mem_logPrimes.mpr ⟨hqp,hq2,?_⟩) hd
    have hlog := log_le_log (by positivity : 0 < (q:ℝ)^10)
      (show (q:ℝ)^10 ≤ x by exact_mod_cast hle)
    rw [log_pow] at hlog
    norm_num at hlog
    linarith
  have hb := (card_le_card h).trans (card_union_le ..)
  rw [card_range] at hb
  exact_mod_cast hb

lemma measured_main {x : ℕ} (hx : 1 < x) {v : ℝ}
    (hp : 999/1000 * (x:ℝ) ≤ x.primeCounting * log x)
    (hv : 73/100 ≤ log x/10 * v) :
    723/100 * ((x:ℝ) / log x ^ 2) ≤ 992/1000 * x.primeCounting * v := by
  have hl : 0 < log x := log_pos (by exact_mod_cast hx)
  have h := mul_le_mul hp hv (by norm_num) (by positivity)
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [h, Nat.cast_nonneg (α := ℝ) x]

theorem count_rough
    (hdist : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop,
      ∑ d ∈ eligible x, |remainder x d| ≤ ε * (x:ℝ) / log x ^ 2) :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R2.H1 := by
  obtain ⟨C, hC, hweights⟩ := sharp_weights
  obtain ⟨A, hA, hprod⟩ := product_scale
  have hlog : Tendsto (fun x : ℕ => log (x:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1, hlog.eventually_ge_atTop (10*A),
    hlog.eventually_ge_atTop (200*C), count_lower, tendsto_div_log_sq.eventually_ge_atTop 1600,
    hdist (1/100) (by norm_num)] with x hx ha hc hp hbig herr
  let T := log (x:ℝ)/10
  have hT : A ≤ T := by unfold T; linarith
  have hv := (hprod T hT).1
  obtain ⟨w⟩ := hweights T (by linarith)
  have hs : ∀ q ∈ logPrimes T, q.Prime ∧ 2 < q := by
    intro q hq
    exact ⟨(mem_logPrimes.mp hq).1, (mem_logPrimes.mp hq).2.1⟩
  have hx0 : 0 < x := by omega
  have hlev : 38/8*T + C ≤ (12/25) * log x := by unfold T; linarith
  have h1 := sift_bound w hs hx0 hlev
  have h2 := measured_main hx hp hv
  have h3 : ((selected (logPrimes T) x).card : ℝ) ≤ ((starts x).card:ℝ) + 32 :=
    keep_large hx0
  change (36/5:ℝ) * ((x:ℝ) / log x ^2) ≤ ((starts x).card:ℝ)
  rw [mul_div_assoc] at herr
  linarith only [hbig, herr, h1, h2, h3]

end
end CrossSieve

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R2.H1 := by
  exact CrossSieve.count_rough CrossSieve.distribution_proof
