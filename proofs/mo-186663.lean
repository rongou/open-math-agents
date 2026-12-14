import OMAStatements.S_mo_186663
import Mathlib

/-!
The Bombieri–Vinogradov estimate and the discrete Maynard sieve are adapted from
`Erdos968.erdos_968.variants.infinite_decreasingTriples`, including the estimates of
`Erdos5.erdos_5.variants.hildebrand_maier.R2.H1` from OpenAI's
`OAI.NumberTheory.PrimeGaps` (3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0),
and the sieve of `Erdos6.erdos_6.variants.decreasing.R1.H2`.
The reflected powers of two and congruence construction are from
Banks, Freiberg and Turnage-Butterbaugh, *Consecutive primes in tuples*, Corollary 1,
as formalized in `Erdos6.erdos_6.variants.decreasing.R1`.
-/

namespace OMAPrimeGapSeries

open OMA.S_mo_186663 (primeGap)

/-! ## Binary tails and a rational denominator -/

private noncomputable def q3c (b : ℕ → ℕ) (n i : ℕ) : ℝ :=
  (b (n + i) : ℝ) / 2 ^ (i + 1)

private noncomputable def q3n (b : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' i : ℕ, q3c b n i

private theorem qbg : HasSum (fun i : ℕ => (1 : ℝ) / 2 ^ (i + 1)) 1 := by
  convert hasSum_geometric_two' (1 : ℝ) using 1
  ext i
  rw [pow_succ, div_div, mul_comm]

private theorem qc1 (b : ℕ → ℕ) (n i : ℕ) : 0 ≤ q3c b n i := by
  unfold q3c
  positivity

private theorem qg4 (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) (n i : ℕ) :
    q3c b n i ≤ (1 : ℝ) / 2 ^ (i + 1) := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast hb (n + i)) (by positivity)

private theorem q40 (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) (n : ℕ) :
    Summable (q3c b n) :=
  Summable.of_nonneg_of_le (qc1 b n) (qg4 b hb n) qbg.summable

private theorem qfp (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) (n : ℕ) :
    q3n b n ≤ 1 :=
  qbg.tsum_eq ▸
    Summable.tsum_le_tsum (qg4 b hb n) (q40 b hb n) qbg.summable

private theorem qbx (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1) (n k : ℕ) :
    (∑ i ∈ Finset.range k, q3c b n i) + q3n b (n + k) / 2 ^ k = q3n b n := by
  have hshift (i : ℕ) : q3c b n (i + k) = q3c b (n + k) i / 2 ^ k := by
    unfold q3c
    rw [show n + (i + k) = n + k + i by omega, show i + k + 1 = i + 1 + k by omega,
      pow_add, div_div]
  simpa only [hshift, tsum_div_const, q3n] using
    (q40 b hb n).sum_add_tsum_nat_add k

/-- A positive binary tail beginning with sufficiently many zeros lies strictly between
zero and the reciprocal of any proposed rational denominator. -/
private theorem qcr (b : ℕ → ℕ) (hb : ∀ i, b i ≤ 1)
    (hzero : ∀ k, ∃ n, ∀ i < k, b (n + i) = 0)
    (hpos : ∀ n, ∃ i, 0 < b (n + i)) : Irrational (q3n b 0) := by
  by_contra h
  obtain ⟨q, hq⟩ := exists_rat_of_not_irrational h
  have hden : 0 < (q.den : ℝ) := by exact_mod_cast q.den_pos
  have hinteger (n : ℕ) : ∃ z : ℤ, (z : ℝ) = (q.den : ℝ) * q3n b n := by
    induction n with
    | zero =>
      refine ⟨q.num, ?_⟩
      rw [hq, Rat.cast_def]
      field_simp [hden.ne']
    | succ n ih =>
      obtain ⟨z, hz⟩ := ih
      have hstep := qbx b hb n 1
      simp [q3c] at hstep
      have hmul := congrArg (fun t : ℝ => (q.den : ℝ) * t) hstep
      refine ⟨2 * z - (q.den : ℤ) * (b n : ℤ), ?_⟩
      push_cast
      nlinarith only [hz, hmul]
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (q.den : ℝ) (by norm_num : (1 : ℝ) < 2)
  obtain ⟨n, hn⟩ := hzero k
  obtain ⟨i, hi⟩ := hpos n
  have htail_pos : 0 < q3n b n :=
    (q40 b hb n).tsum_pos (qc1 b n) i
      (div_pos (by exact_mod_cast hi) (by positivity))
  have hprefix : (∑ i ∈ Finset.range k, q3c b n i) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    simp [q3c, hn j (Finset.mem_range.mp hj)]
  have htail := qbx b hb n k
  rw [hprefix, zero_add] at htail
  have hupper : (q.den : ℝ) * q3n b n < 1 := by
    rw [← htail, ← mul_div_assoc, div_lt_one (by positivity)]
    exact (mul_le_of_le_one_right hden.le (qfp b hb _)).trans_lt hk
  obtain ⟨z, hz⟩ := hinteger n
  have hzl : (0 : ℝ) < (z : ℝ) := hz ▸ mul_pos hden htail_pos
  have hzu : (z : ℝ) < 1 := hz ▸ hupper
  have hzl' : (0 : ℤ) < z := by exact_mod_cast hzl
  have hzu' : z < (1 : ℤ) := by exact_mod_cast hzu
  omega

/-! ## Distribution of primes in residue classes and Maynard’s sieve -/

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

abbrev q00 (q : ℕ) := DirichletCharacter ℂ q



namespace OAI.LargePrimeGaps

section

open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def qbf (k n:ℕ):ℕ:= (arithZeta^k) n
lemma qg5 (k n:ℕ) :
   qbf (k+1) n = ∑ d ∈ n.divisors, qbf k d:= by
 simp only [qbf, pow_succ, ArithmeticFunction.mul_zeta_apply]
lemma qgj (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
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
lemma qe4 (k Q:ℕ) :
   (∑ q ∈ IccF 1 Q, (qbf k q:ℝ)/(q:ℝ)) ≤
     (harmonic Q:ℝ)^k:= by
 induction k with
 | zero =>
   by_cases hQ:Q = 0
   · subst Q; simp
   · have hQ1:1 ≤ Q:= one_le_iff_ne_zeroN.mpr hQ
     simp [qbf, ArithmeticFunction.one_apply, ite_div, hQ1]
 | succ k ih =>
   have h:= qgj (fun n => (qbf k n:ℝ))
     (fun n => cast_nonneg _) Q
   simp only [qg5, Nat.cast_sum] at ⊢
   apply h.trans
   rw [pow_succ]
   exact mulRight_le ih (by
     simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
     exact sum_nonneg fun _ _ => inv_nonneg.mpr (cast_nonneg _))
def qg6 (f:ℕ → ℝ) (L U q c:ℕ):ℝ :=
 ∑ n ∈ (IocF L U).filter (fun n => n % q = c), f n
def q1v (f:ℕ → ℝ) (Y q c:ℕ):ℝ :=
 qg6 f 0 Y q c

end

section

open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
def q0l (x:ℝ) (q:ℕ):NNReal :=
 (rangeF q).sup fun c => if Nat.Coprime c q then
   NNReal.mk (|q1v mangoldt ⌊x⌋₊ q c-x/q.totient|)
     (abs_nonneg _) else 0
lemma qf3 (X:ℕ) {q c:ℕ} (hc:c < q) (hcop:Nat.Coprime c q) :
   |q1v mangoldt X q c-(X:ℝ)/q.totient| ≤
     (q0l X q:ℝ):= by
 have h:= Finset.le_sup (f:= fun c => if Nat.Coprime c q then
   NNReal.mk (|q1v mangoldt ⌊(X:ℝ)⌋₊ q c -
     (X:ℝ)/q.totient|) (abs_nonneg _) else 0) (mem_rangeF.mpr hc)
 have hr:= NNReal.coe_le_coe.mpr h
 simpa only [if_pos hcop, NNReal.coe_mk, floor_natCast, q0l] using hr
def q5i:Prop :=
 ∀ A:ℝ, 0 < A → ∃ b:ℝ, 0 < b ∧ ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x →
     (∑ q ∈ IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-b)⌋₊,
       (q0l x q:ℝ)) ≤ M*x*(realLog x)^(-A)
lemma qan {Q X:ℕ} (hQX:Q ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   (harmonic Q:ℝ) ≤ 2*realLog (X:ℝ):= by
 have hmono:(harmonic Q:ℝ) ≤ (harmonic X:ℝ):= by
   simp only [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
   exact sum_le_sum_of_subset_of_nonneg (Finset.range_mono hQX) (by intros; positivity)
 have hh:= harmonic_le_one_add_log X
 linarith

end

section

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
def q1n (x:ℝ) {q:ℕ} (χ:q00 q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, χ (n:ZMod q)*(mangoldt n:ℂ)
def q04 (x:ℝ) {q:ℕ} (χ:q00 q):ℂ :=
 q1n x χ-if χ=1 then (x:ℂ) else 0
lemma q9v (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:q00 q, χ (c:ZMod q)⁻¹*q1n x χ=
     (q.totient:ℂ)*(q1v mangoldt ⌊x⌋₊ q c:ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have he (n:ℕ):(c:ZMod q)=(n:ZMod q) ↔ n%q=c:= by
   rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt hc]
   exact eq_comm
 unfold q1n
 simp_rw [mul_sum,←mul_assoc]
 rw [sum_comm]
 simp_rw [←sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu,he]
 simp only [q1v,qg6,Complex.ofReal_sum,sum_filter,mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> simp
lemma qag (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   ∑ χ:q00 q, χ (c:ZMod q)⁻¹*q04 x χ=
     (q.totient:ℂ)*((q1v mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ):= by
 classical
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hu:IsUnit (c:ZMod q):= (ZMod.isUnit_iff_coprime c q).mpr hcop
 have huinv:IsUnit (c:ZMod q)⁻¹:= by
   obtain ⟨u,hu⟩:= hu
   rw [←hu,ZMod.inv_coe_unit]
   exact (u⁻¹).isUnit
 have ht:(q.totient:ℂ)≠0:= by exact_mod_cast ne_of_gt (totient_pos.mpr hq)
 simp only [q04,mul_sub,sum_sub_distrib]
 rw [q9v x hq hc hcop]
 simp only [mul_ite,mul_zero,Finset.sum_ite_eq',mem_univF,↓reduceIte,MulChar.one_apply huinv,one_mul]
 push_cast
 field_simp
lemma q8k (x:ℝ) {q c:ℕ} (hq:0<q)
   (hc:c<q) (hcop:Nat.Coprime c q) :
   |q1v mangoldt ⌊x⌋₊ q c-x/q.totient|≤
     (∑ χ:q00 q, ‖q04 x χ‖)/(q.totient:ℝ):= by
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 apply (le_div_iff₀ hphi).mpr
 have hh:= qag x hq hc hcop
 calc
   _ = ‖(q.totient:ℂ)*((q1v mangoldt ⌊x⌋₊ q c-x/q.totient:ℝ):ℂ)‖:= by
     rw [norm_mul,Complex.norm_natCast,norm_real,norm_eq_absR,mul_comm]
   _ = ‖∑ χ:q00 q, χ (c:ZMod q)⁻¹*q04 x χ‖:= congrArg norm hh.symm
   _ ≤ ∑ χ:q00 q, ‖χ (c:ZMod q)⁻¹*q04 x χ‖:= norm_sum_le _ _
   _ ≤ _:= by
     apply sum_le_sum
     intro χ _
     rw [norm_mul]
     exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
def q4h (x:ℝ) (q:ℕ):ℝ :=
 (∑ χ:q00 q, ‖q04 x χ‖)/(q.totient:ℝ)
lemma qdl (x:ℝ) (q:ℕ):0≤q4h x q:= by
 unfold q4h
 positivity
lemma q8l (x:ℝ) {q:ℕ} (hq:0<q) :
   (q0l x q:ℝ)≤q4h x q:= by
 change (q0l x q:ℝ)≤(⟨q4h x q,qdl x q⟩:NNReal)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · exact NNReal.coe_le_coe.mp (q8k x hq (mem_rangeF.mp hc) hcop)
 · exact bot_le
lemma q9c (X:ℕ) {q:ℕ} (hq:0<q) :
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
lemma qep {q:ℕ} (hq:0<q) (χ:q00 q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one
lemma q6g (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:q00 q) :
   ‖q1n x χ-q1n x χ.primitiveCharacter‖≤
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
     simp only [q1n,sub_mul,sum_sub_distrib]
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
   _ ≤ _:= q9c _ hq
lemma q6v (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:q00 q) :
   ‖q04 x χ-q04 x χ.primitiveCharacter‖≤
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have he:q04 x χ-q04 x χ.primitiveCharacter=
     q1n x χ-q1n x χ.primitiveCharacter:= by
   simp only [q04,qep hq χ]
   ring
 rw [he]
 exact q6g x hq χ
lemma qc9 (x:ℝ) {q:ℕ} (hq:0<q)
   (χ:q00 q) :
   ‖q04 x χ‖≤‖q04 x χ.primitiveCharacter‖+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have hn:= norm_add_le (q04 x χ.primitiveCharacter)
   (q04 x χ-q04 x χ.primitiveCharacter)
 rw [add_sub_cancel] at hn
 exact hn.trans (add_le_add_right (q6v x hq χ) _)
lemma q74 (x:ℝ) {q:ℕ} (hq:0<q) :
   q4h x q≤
     (∑ χ:q00 q,‖q04 x χ.primitiveCharacter‖)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 have hphi:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr hq
 have hcard:Fintype.card (q00 q)=q.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
 unfold q4h
 calc
   _ ≤ (∑ χ:q00 q,(‖q04 x χ.primitiveCharacter‖+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q))/(q.totient:ℝ) :=
     divRight_le (sum_le_sum (fun χ _ => qc9 x hq χ)) hphi.le
   _ = _:= by
     rw [sum_add_distrib,sum_const,card_univ,hcard,nsmul_eq_mul,add_div]
     congr 1
     exact mul_div_cancel_left₀ _ hphi.ne'
def q0k (x:ℝ) (d:ℕ):ℝ :=
 ∑ χ∈(univF:Finset (q00 d)).filter DirichletCharacter.IsPrimitive,
   ‖q04 x χ‖
lemma q7p (x:ℝ) (d:ℕ):0≤q0k x d:= by
 unfold q0k
 positivity
lemma qej (x:ℝ) {q:ℕ} (hq:0<q) :
   (∑ χ:q00 q,‖q04 x χ.primitiveCharacter‖)≤
     ∑ d∈q.divisors,q0k x d:= by
 classical
 let i:q00 q → Sigma (q00) :=
   fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
 let lift:Sigma (q00) → q00 q :=
   fun p => if h:p.1∣q then DirichletCharacter.changeLevel h p.2 else 1
 have hleft (χ:q00 q):lift (i χ)=χ:= by
   dsimp [lift,i]
   rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
 have hi:Injective i:= by
   intro χ ψ h
   simpa only [hleft] using congrArg lift h
 let S:= q.divisors.sigma (fun d =>
   (univF:Finset (q00 d)).filter DirichletCharacter.IsPrimitive)
 have hsub:univF.image i⊆S:= by
   intro p hp
   obtain ⟨χ,_,rfl⟩:= mem_imageF.mp hp
   exact mem_sigma.mpr ⟨mem_divisors.mpr ⟨χ.conductor_dvd_level,ne_of_gt hq⟩,
     mem_filter.mpr ⟨mem_univF _,χ.primitiveCharacter_isPrimitive⟩⟩
 calc
   _ = ∑ p∈univF.image i,‖q04 x p.2‖:= by rw [sum_image (fun _ _ _ _ h => hi h)]
   _ ≤ ∑ p∈S,‖q04 x p.2‖ :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
   _ = _:= by rw [Finset.sum_sigma]; rfl
lemma qai (x:ℝ) {q:ℕ} (hq:0<q) :
   (q0l x q:ℝ)≤(∑ d∈q.divisors,q0k x d)/(q.totient:ℝ)+
     (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= by
 apply (q8l x hq).trans
 apply (q74 x hq).trans
 exact add_le_add_left (divRight_le (qej x hq) (cast_nonneg _)) _
lemma qap (q:ℕ):q≤q.divisors.card*q.totient:= by
 calc
   q = ∑ d∈q.divisors,d.totient:= (Nat.sum_totient q).symm
   _ ≤ ∑ _d∈q.divisors,q.totient:= by
     apply sum_le_sum
     intro d hd
     exact le_of_dvdN (totient_pos.mpr (pos_of_ne_zeroN (mem_divisors.mp hd).2))
       (Nat.totient_dvd_of_dvd (mem_divisors.mp hd).1)
   _ = _:= by simp
lemma qhu (q:ℕ):qbf 2 q=q.divisors.card:= by
 rw [show 2=1+1 from rfl,qg5]
 calc
   _ = ∑ _d∈q.divisors,1:= by
     apply sum_congr rfl
     intro d hd
     simp [qbf,ArithmeticFunction.zeta_apply_ne
       (pos_of_dvd_of_pos (mem_divisors.mp hd).1 (pos_of_ne_zeroN (mem_divisors.mp hd).2)).ne']
   _ = _:= by simp
lemma qc2 (Q:ℕ) :
   (∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ))≤(harmonic Q:ℝ)^2:= by
 apply le_trans (sum_le_sum (g:=fun q => (qbf 2 q:ℝ)/(q:ℝ)) ?_)
   (qe4 2 Q)
 intro q hq
 have hq0:(0:ℝ)<q:= by exact_mod_cast (memIccF.mp hq).1
 have hp:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (memIccF.mp hq).1
 rw [qhu,div_le_div_iff₀ hp hq0,one_mul]
 exact_mod_cast qap q
lemma qdy (f:ℕ → ℝ) (hf:∀ n, 0 ≤ f n) (Q:ℕ) :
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
   _ ≤ _:= mulLeft_le (qc2 Q)
     (sum_nonneg (fun _ _ => div_nonneg (hf _) (cast_nonneg _)))
lemma q7y (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(q0l x q:ℝ))≤
     (∑ d∈IccF 1 Q,q0k x d/(d.totient:ℝ))*(harmonic Q:ℝ)^2+
     (Q:ℝ)*(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
 calc
   _ ≤ ∑ q∈IccF 1 Q,((∑ d∈q.divisors,q0k x d)/(q.totient:ℝ)+
       (Nat.log 2 ⌊x⌋₊:ℝ)*realLog q) :=
     sum_le_sum (fun q hq => qai x (memIccF.mp hq).1)
   _ = (∑ q∈IccF 1 Q,(∑ d∈q.divisors,q0k x d)/(q.totient:ℝ))+
       ∑ q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog q:= sum_add_distrib
   _ ≤ _:= by
     apply add_le_add (qdy _ (q7p x) Q)
     calc
       _ ≤ ∑ _q∈IccF 1 Q,(Nat.log 2 ⌊x⌋₊:ℝ)*realLog Q:= by
         apply sum_le_sum
         intro q hq
         exact mulLeft_le (log_le_log
           (by exact_mod_cast (memIccF.mp hq).1) (by exact_mod_cast (memIccF.mp hq).2))
           (cast_nonneg _)
       _ = _:= by simp [mul_assoc]
def q03 (T:ℕ) (f:ArithmeticFunction ℝ):ArithmeticFunction ℝ :=
 ⟨fun n => if n≤T then f n else 0,by simp⟩
@[simp] lemma q2d (T n:ℕ) (f:ArithmeticFunction ℝ) :
   q03 T f n=if n≤T then f n else 0:= rfl
lemma qgo (U V:ℕ) :
   mangoldt =
     q03 U mangoldt+
     q03 V (moebius:ArithmeticFunction ℝ)*ArithmeticFunction.log-
     q03 V (moebius:ArithmeticFunction ℝ)*
       q03 U mangoldt*(arithZeta:ArithmeticFunction ℝ)+
     ((moebius:ArithmeticFunction ℝ)-q03 V moebius)*
       (mangoldt-q03 U mangoldt)*
       (arithZeta:ArithmeticFunction ℝ):= by
 rw [←ArithmeticFunction.vonMangoldt_mul_zeta]
 have hmu:(moebius:ArithmeticFunction ℝ)*arithZeta=1 :=
   ArithmeticFunction.coe_moebius_mul_coe_zeta
 linear_combination
   (q03 U mangoldt-mangoldt)*hmu
def q02 (U:ℕ):ArithmeticFunction ℝ :=
 (mangoldt-q03 U mangoldt)*
   (arithZeta:ArithmeticFunction ℝ)
lemma q4g (U n:ℕ) :
   q02 U n=
     ∑ d∈n.divisors,if U<d then mangoldt d else 0:= by
 rw [q02,ArithmeticFunction.coe_mul_zeta_apply]
 apply sum_congr rfl
 intro d _
 change mangoldt d-(if d≤U then mangoldt d else 0)=_
 by_cases hd:d≤U
 · simp [hd,not_lt_of_ge hd]
 · simp [hd,lt_of_not_ge hd]
lemma qa7 (U n:ℕ) :
   0≤q02 U n:= by
 rw [q4g]
 exact sum_nonneg (fun _ _ => by split_ifs <;> positivity)
lemma qa6 (U n:ℕ) :
   q02 U n≤realLog n:= by
 rw [q4g,←ArithmeticFunction.vonMangoldt_sum]
 apply sum_le_sum
 intro d _
 split_ifs
 · rfl
 · exact vonMangoldt_nonneg
lemma q7j {U n:ℕ} (hn:n≤U) :
   q02 U n=0:= by
 rw [q4g]
 apply sum_eq_zero
 intro d hd
 have hdle:= le_of_dvdN (pos_of_ne_zeroN (mem_divisors.mp hd).2)
   (mem_divisors.mp hd).1
 exact if_neg (by omega)

end

section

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
lemma qb7 {ι:Type*} (s:Finset ι) (a:ι→ℝ)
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
lemma q5d {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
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
   _ ≤ _:= qb7 s (fun i => ‖c i‖)
     (fun i j => ‖inner ℂ (v i) (v j)‖) (fun _ _ _ _ => norm_nonneg _)
     (fun i _ j _ => by rw [←inner_conj_symm,Complex.norm_conj])
lemma qge {ι E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
   (s:Finset ι) (v:ι→E) {B:ℝ} (hB:0≤B)
   (hrows:∀ i∈s,(∑ j∈s,‖inner ℂ (v i) (v j)‖)≤B) (x:E) :
   (∑ i∈s,‖inner ℂ (v i) x‖^2)≤B*‖x‖^2:= by
 let c:ι→ℂ:= fun i => inner ℂ (v i) x
 let y:E:= ∑ i∈s,c i • v i
 let A:ℝ:= ∑ i∈s,‖c i‖^2
 have hA:0≤A:= sum_nonneg (fun _ _ => sq_nonneg _)
 have hy:‖y‖^2≤B*A:= by
   apply (q5d s v c).trans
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
def q2p (x:ℝ):ℂ:= Complex.exp (Complex.I*(2*Real.pi*x:ℝ))
@[simp] lemma bvExp_zero:q2p 0=1:= by simp [q2p]
@[simp] lemma norm_bvExp (x:ℝ):‖q2p x‖=1:= by simp [q2p,Complex.norm_exp]
lemma qhm (x y:ℝ):q2p (x+y)=q2p x*q2p y:= by
 unfold q2p
 rw [←Complex.exp_add]
 congr 1
 push_cast
 ring
lemma qh7 (x:ℝ):conj (q2p x)=q2p (-x):= by
 unfold q2p
 rw [←Complex.exp_conj]
 congr 1
 simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
 push_cast
 ring
lemma qf2 (n:ℕ) (x:ℝ):q2p ((n:ℝ)*x)=q2p x^n:= by
 unfold q2p
 rw [←Complex.exp_nat_mul]
 congr 1
 push_cast
 ring
lemma qef {x:ℝ} (hx:|x|≤1/2) :
   4*|x|≤‖q2p x-1‖:= by
 rw [q2p,Complex.norm_exp_I_mul_ofReal_sub_one]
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
lemma qco (N:ℕ) {x:ℝ} (hx:|x|≤1/2) (hx0:x≠0) :
   ‖∑ n∈rangeF N,q2p ((n:ℝ)*x)‖≤1/(2*|x|):= by
 have ha:0 < |x|:= abs_pos.mpr hx0
 have hden:= qef hx
 have hn:0<‖q2p x-1‖:= lt_of_lt_of_le (by positivity:0<4*|x|) hden
 have he:= geom_sum_mul (q2p x) N
 have hnorm:= congrArg norm he
 rw [norm_mul] at hnorm
 have hu:‖q2p x^N-1‖≤2:= by
   calc
     _ ≤ ‖q2p x^N‖+‖(1:ℂ)‖:= norm_sub_le _ _
     _ = 2:= by simp [norm_pow]; norm_num
 have htimes:‖∑ n∈rangeF N,q2p x^n‖*(4*|x|)≤2:= by exact (mulLeft_le hden (norm_nonneg _)).trans (hnorm.trans_le hu)
 simp_rw [qf2]
 apply (le_div_iff₀ (by positivity:(0:ℝ)<2*|x|)).mpr
 nlinarith
lemma qg0 {ι:Type*} (s:Finset ι) (t:ι→ℝ) (D:ℕ)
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
lemma qaz {ι:Type*} (s:Finset ι) (t:ι→ℝ)
   {D:ℕ} (hD:0<D) (ht:∀ i∈s,1/(D:ℝ)≤t i ∧ t i≤1)
   (hsep:∀ i∈s,∀ j∈s,i≠j→1/(D:ℝ)≤|t i-t j|) :
   (∑ i∈s,1/t i)≤(D:ℝ)*(harmonic D:ℝ):= by
 have hDr:0<(D:ℝ):= by exact_mod_cast hD
 have hh:= qg0 s (fun i => (D:ℝ)*t i) D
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
@[simp] lemma qi1 (m:ℤ):q2p m=1:= by
 unfold q2p
 have he:Complex.I*((2*Real.pi*(m:ℝ):ℝ):ℂ)=(m:ℂ)*(2*Real.pi*Complex.I):= by
   push_cast
   ring
 rw [he,Complex.exp_int_mul,Complex.exp_two_pi_mul_I,one_zpow]
lemma qhc (x:ℝ) (m:ℤ):q2p (x-m)=q2p x:= by
 rw [sub_eq_add_neg,qhm]
 have h:q2p (-(m:ℝ))=1:= by simpa using qi1 (-m)
 rw [h,mul_one]
def q5a (x:ℝ):ℝ:= x-(⌊x+1/2⌋:ℤ)
lemma qac (x:ℝ):|q5a x|≤1/2:= by
 have hl:= Int.floor_le (x+1/2)
 have hu:= Int.lt_floor_add_one (x+1/2)
 dsimp [q5a]
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma qgz (x:ℝ):q2p (q5a x)=q2p x:= qhc _ _
lemma qak (N:ℕ) (x:ℝ) :
   (∑ n∈rangeF N,q2p ((n:ℝ)*q5a x))=
     ∑ n∈rangeF N,q2p ((n:ℝ)*x):= by
 simp_rw [qf2,qgz]
lemma q73 {ι:Type*} (s:Finset ι) (θ:ι→ℝ) {D:ℕ}
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (a:ℝ) {i j:ι} (hi:i∈s) (hj:j∈s) (hij:i≠j) :
   1/(D:ℝ)≤|q5a (θ i-a)-q5a (θ j-a)|:= by
 have h:= hsep i hi j hj hij (⌊θ i-a+1/2⌋-⌊θ j-a+1/2⌋)
 dsimp [q5a]
 convert h using 2
 push_cast
 ring
lemma q3x {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s,‖∑ n∈rangeF N,q2p ((n:ℝ)*(θ j-θ i))‖)≤
     (N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
 classical
 let t:= s.erase i
 let r:= fun j => q5a (θ j-θ i)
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
   exact q73 s θ hsep (θ i)
     (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
 have hhalf:∀ b:Bool,
     (∑ j∈t.filter (fun j => decide (0≤r j)=b),1/|r j|)≤(D:ℝ)*(harmonic D:ℝ):= by
   intro b
   apply qaz _ _ hD
   · intro j hj
     exact ⟨hr j ((mem_filter.mp hj).1),(qac _).trans (by norm_num)⟩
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
 have hoff:(∑ j∈t,‖∑ n∈rangeF N,q2p ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
   calc
     _ ≤ ∑ j∈t,1/(2*|r j|):= by
       apply sum_le_sum
       intro j hj
       rw [←qak]
       exact qco N (qac _) (hn j hj)
     _ = (∑ j∈t,1/|r j|)/2:= by
       rw [sum_div]
       apply sum_congr rfl
       intro j _
       ring
     _ ≤ _:= by linarith
 rw [←Finset.sum_erase_add _ _ hi]
 have hd:‖∑ n∈rangeF N,q2p ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd]
 linarith
def q1m (N:ℕ) (θ:ℝ):EuclideanSpace ℂ (Fin N) :=
 WithLp.toLp 2 (fun n => q2p (-((n:ℕ):ℝ)*θ))
lemma qa0 (N:ℕ) (θ η:ℝ) :
   inner ℂ (q1m N θ) (q1m N η)=
     ∑ n∈rangeF N,q2p ((n:ℝ)*(θ-η)):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,q1m]
 simp_rw [mul_comm (q2p _)]
 simp_rw [qh7,←qhm]
 have he:∀ n:Fin N,-(-((n:ℕ):ℝ)*θ)+(-((n:ℕ):ℝ)*η)=((n:ℕ):ℝ)*(θ-η):= by
   intro n
   ring
 simp_rw [he]
 exact Fin.sum_univ_eq_sum_range (fun n:ℕ => q2p ((n:ℝ)*(θ-η))) N
lemma q60 (N:ℕ) (θ:ℝ) (a:Fin N→ℂ) :
   inner ℂ (q1m N θ) (WithLp.toLp 2 a)=
     ∑ n:Fin N,a n*q2p (((n:ℕ):ℝ)*θ):= by
 simp only [PiLp.inner_apply,RCLike.inner_apply,q1m]
 apply sum_congr rfl
 intro n _
 rw [qh7]
 congr 2
 ring
lemma qdi {ι:Type*} (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) (a:Fin N→ℂ) :
   (∑ i∈s,‖∑ n:Fin N,a n*q2p (((n:ℕ):ℝ)*θ i)‖^2)≤
     ((N:ℝ)+(D:ℝ)*(harmonic D:ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have hH:0≤(harmonic D:ℝ):= by
   rw [harmonic_eq_sum_Icc,Rat.cast_sum]
   exact sum_nonneg (fun _ _ => by simp only [Rat.cast_inv,Rat.cast_natCast]; positivity)
 have hB:0≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by positivity
 have hr:∀ i∈s,(∑ j∈s,‖inner ℂ (q1m N (θ i))
     (q1m N (θ j))‖)≤(N:ℝ)+(D:ℝ)*(harmonic D:ℝ):= by
   intro i hi
   simp_rw [qa0]
   have hh:= q3x s (fun i => -θ i) hD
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
 have h:= qge s (fun i => q1m N (θ i)) hB hr (WithLp.toLp 2 a)
 simpa only [q60,EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp] using h
lemma qhg (r:ℚ) (hr:r≠0):1/(r.den:ℝ)≤|(r:ℝ)|:= by
 have hn:r.num≠0:= fun h => hr (Rat.zero_of_num_zero h)
 have ha:(1:ℝ)≤|(r.num:ℝ)|:= by exact_mod_cast Int.one_le_abs hn
 rw [Rat.cast_def,abs_div,abs_of_pos (by exact_mod_cast r.den_pos:(0:ℝ)<r.den)]
 exact divRight_le ha (cast_nonneg _)
lemma q7e {r t:ℚ} {Q:ℕ}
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
 have hl:= qhg (r-t-(m:ℚ)) hu0
 push_cast at hl
 exact (one_div_le_one_div_of_le
   (by exact_mod_cast (r-t-(m:ℚ)).den_pos:(0:ℝ)<(r-t-(m:ℚ)).den)
   (by exact_mod_cast hd)).trans hl
lemma q7d (s:Finset ℚ) {Q:ℕ} (hQ:0<Q)
   (hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q) (N:ℕ) (a:Fin N→ℂ) :
   (∑ r∈s,‖∑ n:Fin N,a n*q2p (((n:ℕ):ℝ)*(r:ℝ))‖^2)≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 have h:= qdi s (fun r => (r:ℝ)) (pow_pos hQ 2)
   (fun r hr t ht hrt m => q7e
     ⟨(hs r hr).1,(hs r hr).2.1⟩ ⟨(hs t ht).1,(hs t ht).2.1⟩ hrt
     (hs r hr).2.2 (hs t ht).2.2 m) N a
 simpa only [cast_pow] using h

end

section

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
lemma qgq {q:ℕ} [NeZero q] (a:ZMod q) :
   conj (ZMod.stdAddChar a)=ZMod.stdAddChar (-a):= by
 rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
 exact Circle.coe_inv_eq_conj (ZMod.toCircle a) |>.symm
lemma q7x {q:ℕ} [NeZero q] (χ:q00 q) :
   conj (gaussSum χ ZMod.stdAddChar)=ZMod.dft (χ⁻¹:q00 q) 1:= by
 simp only [gaussSum,map_sum,map_mul,ZMod.dft_apply,smul_eq_mul,mul_one]
 apply sum_congr rfl
 intro a _
 rw [qgq]
 have h:conj (χ a)=(χ⁻¹) a:= MulChar.star_apply' χ a
 rw [h,mul_comm]
lemma qaw {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ.IsPrimitive) :
   gaussSum χ ZMod.stdAddChar*conj (gaussSum χ ZMod.stdAddChar)=(q:ℂ):= by
 have hf:ZMod.dft χ=(fun k => χ⁻¹ (-k)*gaussSum χ ZMod.stdAddChar):= by
   funext k
   exact hχ.fourierTransform_eq_inv_mul_gaussSum k
 have hh:= congrFun (ZMod.dft_dft χ) (-1)
 rw [hf,ZMod.dft_mul_const,ZMod.dft_comp_neg] at hh
 change ZMod.dft (χ⁻¹:q00 q) (-(-1))*gaussSum χ ZMod.stdAddChar=_ at hh
 simp only [neg_neg,map_one,smul_eq_mul,mul_one] at hh
 rw [q7x,mul_comm]
 exact hh
lemma q9r {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ.IsPrimitive):‖gaussSum χ ZMod.stdAddChar‖^2=(q:ℝ):= by
 have h:= qaw hχ
 rw [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
 exact_mod_cast h
def q35 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   EuclideanSpace ℂ (q00 q):= WithLp.toLp 2 (fun χ => χ u)
lemma qh0 {q:ℕ} [NeZero q] (χ:q00 q) (u:(ZMod q)ˣ) :
   conj (χ u)=χ (u.val⁻¹):= by
 change star (χ (u:ZMod q))=_
 rw [MulChar.star_apply',MulChar.inv_apply,Ring.inverse_unit,ZMod.inv_coe_unit]
lemma qdp {q:ℕ} [NeZero q] (u v:(ZMod q)ˣ) :
   inner ℂ (q35 u) (q35 v)=if u=v then (q.totient:ℂ) else 0:= by
 classical
 simp only [PiLp.inner_apply,RCLike.inner_apply,q35]
 simp_rw [qh0]
 have he:(∑ χ:q00 q,χ v*χ (u.val⁻¹))=
     ∑ χ:q00 q,χ (u.val⁻¹)*χ v:= by
   apply sum_congr rfl
   intro χ _
   rw [mul_comm]
 rw [he,DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit]
 simp only [Units.val_inj]
lemma qfs {q:ℕ} [NeZero q] (f:(ZMod q)ˣ→ℂ) :
   (∑ χ:q00 q,‖∑ u:(ZMod q)ˣ, f u*χ u‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖f u‖^2):= by
 classical
 have hv:∀ u:(ZMod q)ˣ,(∑ v:(ZMod q)ˣ,
     ‖inner ℂ (q35 u) (q35 v)‖)=(q.totient:ℝ):= by
   intro u
   simp only [qdp]
   simp_rw [apply_ite norm]
   simp
 have h:= q5d univF (fun u:(ZMod q)ˣ => q35 u) f
 simp_rw [hv] at h
 rw [←sum_mul,mul_comm] at h
 rw [EuclideanSpace.norm_sq_eq] at h
 simpa only [WithLp.ofLp_sum,WithLp.ofLp_smul,q35,Finset.sum_apply,Pi.smul_apply,
   smul_eq_mul] using h
def q1k {q N:ℕ} (a:Fin N→ℂ) (χ:q00 q):ℂ :=
 ∑ n:Fin N,a n*χ ((n:ℕ):ZMod q)
def q0h {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:ZMod q):ℂ :=
 ∑ n:Fin N,a n*ZMod.stdAddChar (((n:ℕ):ZMod q)*u)
lemma qcw {q:ℕ} {χ:q00 q} (hχ:χ.IsPrimitive) :
   (χ⁻¹).IsPrimitive:= by
 change (χ⁻¹).conductor=q
 rw [DirichletCharacter.conductor_inv]
 exact hχ
lemma qfa {q:ℕ} [NeZero q] (χ:q00 q) (f:ZMod q→ℂ) :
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
lemma q4v {q N:ℕ} [NeZero q]
   (a:Fin N→ℂ) {χ:q00 q} (hχ:χ.IsPrimitive) :
   gaussSum (χ⁻¹) ZMod.stdAddChar*q1k a χ=
     ∑ u:(ZMod q)ˣ,q0h (q:=q) a (u:ZMod q)*(χ⁻¹) u:= by
 have hg (n:Fin N):= gaussSum_mulShift_of_isPrimitive ZMod.stdAddChar
   (qcw hχ) (((n:ℕ):ZMod q))
 simp only [inv_inv] at hg
 unfold q1k
 rw [mul_sum]
 calc
   _ = ∑ n:Fin N,a n*gaussSum (χ⁻¹) (ZMod.stdAddChar.mulShift (((n:ℕ):ZMod q))):= by
     apply sum_congr rfl
     intro n _
     rw [hg]
     ring
   _ = ∑ x:ZMod q,(χ⁻¹) x*q0h a x:= by
     simp only [gaussSum,AddChar.mulShift_apply,mul_sum,q0h]
     rw [sum_comm]
     apply sum_congr rfl
     intro x _
     apply sum_congr rfl
     intro n _
     ring
   _ = ∑ u:(ZMod q)ˣ,(χ⁻¹) u*q0h (q:=q) a (u:ZMod q):= qfa _ _
   _ = _:= by
     apply sum_congr rfl
     intro u _
     rw [mul_comm]
lemma qeq {q N:ℕ} [NeZero q] (a:Fin N→ℂ) :
   (q:ℝ)/(q.totient:ℝ)*
       (∑ χ∈(univF:Finset (q00 q)).filter (fun χ => χ.IsPrimitive),
         ‖q1k a χ‖^2)≤
     ∑ u:(ZMod q)ˣ,‖q0h (q:=q) a (u:ZMod q)‖^2:= by
 classical
 have hφ:(0:ℝ)<q.totient:= by exact_mod_cast totient_pos.mpr (NeZero.pos q)
 have hs:(q:ℝ)*
       (∑ χ∈(univF:Finset (q00 q)).filter (fun χ => χ.IsPrimitive),
         ‖q1k a χ‖^2)≤
     (q.totient:ℝ)*(∑ u:(ZMod q)ˣ,‖q0h (q:=q) a (u:ZMod q)‖^2):= by
   rw [mul_sum]
   calc
     _ = ∑ χ∈(univF:Finset (q00 q)).filter (fun χ => χ.IsPrimitive),
         ‖∑ u:(ZMod q)ˣ,q0h (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2:= by
       apply sum_congr rfl
       intro χ hχ
       have hp:= (mem_filter.mp hχ).2
       have h:= congrArg (fun z:ℂ => ‖z‖^2) (q4v a hp)
       rwa [norm_mul,mul_pow,q9r (qcw hp)] at h
     _ ≤ ∑ χ:q00 q,‖∑ u:(ZMod q)ˣ,q0h (q:=q) a (u:ZMod q)*(χ⁻¹) u‖^2 :=
       sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
     _ = ∑ χ:q00 q,‖∑ u:(ZMod q)ˣ,q0h (q:=q) a (u:ZMod q)*χ u‖^2:= by
       exact Fintype.sum_bijective (fun χ:q00 q => χ⁻¹)
         inv_involutive.bijective _ _ (fun _ => rfl)
     _ ≤ _:= qfs _
 rw [div_mul_eq_mul_div]
 exact (div_le_iff₀ hφ).mpr (by simpa only [mul_comm] using hs)
def q34 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):ℚ:= (u.val.val:ℚ)/q
lemma qb8 {q:ℕ} [NeZero q] (u:(ZMod q)ˣ):(q34 u).den=q:= by
 have hc:Nat.Coprime u.val.val q:= (ZMod.isUnit_iff_coprime _ _).mp
   (by simpa only [ZMod.natCast_zmod_val] using u.isUnit)
 have he:q34 u=Rat.divInt (u.val.val:ℤ) (q:ℤ):= by
   rw [Rat.divInt_eq_div]
   simp only [q34,Int.cast_natCast]
 rw [he,Rat.den_divInt]
 simp only [if_neg (Int.natCast_ne_zero.mpr (NeZero.ne q)), Int.natAbs_natCast,
   Int.gcd_natCast_natCast,hc.symm.gcd_eq_one,Nat.div_one]
lemma q7r {q:ℕ} [NeZero q] (u:(ZMod q)ˣ) :
   0≤q34 u ∧ q34 u<1:= by
 have hq:(0:ℚ)<q:= by exact_mod_cast NeZero.pos q
 exact ⟨div_nonneg (cast_nonneg _) hq.le,(div_lt_one hq).mpr (by exact_mod_cast ZMod.val_lt u.val)⟩
def q6k {Q:ℕ} (x:Σ q:Fin Q,(ZMod (q.val+1))ˣ):ℚ:= q34 x.2
lemma qal (Q:ℕ) :
   Injective (q6k (Q:=Q)):= by
 rintro ⟨q,u⟩ ⟨r,v⟩ he
 have hd:= congrArg Rat.den he
 simp only [q6k,qb8] at hd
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
lemma q9e {q N:ℕ} [NeZero q] (a:Fin N→ℂ) (u:(ZMod q)ˣ) :
   q0h (q:=q) a (u:ZMod q)=
     ∑ n:Fin N,a n*q2p (((n:ℕ):ℝ)*(q34 u:ℝ)):= by
 unfold q0h
 apply sum_congr rfl
 intro n _
 congr 1
 have he:(((n:ℕ)*u.val.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*(u:ZMod q):= by simp
 rw [←he]
 have hh:= ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold q2p q34
 push_cast
 congr 1
 ring
lemma q2y (Q N:ℕ) (a:Fin N→ℂ) :
   (∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
     (∑ χ∈(univF:Finset (q00 (q.val+1))).filter (fun χ => χ.IsPrimitive),
       ‖q1k a χ‖^2))≤
     ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖a n‖^2):= by
 classical
 by_cases hQ:Q=0
 · subst Q
   simp only [Finset.univ_eq_empty,Finset.sum_empty,cast_zero,zero_pow (by decide:2≠0),
     zero_mul,add_zero]
   positivity
 have hQpos:0<Q:= pos_of_ne_zeroN hQ
 let s:Finset ℚ:= univF.image (q6k (Q:=Q))
 have hs:∀ r∈s,0≤r ∧ r<1 ∧ r.den≤Q:= by
   intro r hr
   obtain ⟨⟨q,u⟩,_,rfl⟩:= mem_imageF.mp hr
   exact ⟨(q7r u).1,(q7r u).2,by
     rw [q6k,qb8]
     omega⟩
 calc
   _ ≤ ∑ q:Fin Q,∑ u:(ZMod (q.val+1))ˣ,‖q0h (q:=q.val+1) a (u:ZMod (q.val+1))‖^2 :=
     sum_le_sum (fun _ _ => qeq a)
   _ = ∑ r∈s,‖∑ n:Fin N,a n*q2p (((n:ℕ):ℝ)*(r:ℝ))‖^2:= by
     dsimp only [s]
     rw [sum_image (qal Q).injOn,Fintype.sum_sigma]
     apply sum_congr rfl
     intro q _
     apply sum_congr rfl
     intro u _
     rw [q9e]
     rfl
   _ ≤ _:= q7d s hQpos hs N a
lemma qfn {ι:Type*} (s:Finset ι) (w f g:ι→ℝ)
   (hw:∀ i∈s,0≤w i) :
   (∑ i∈s,w i*(f i*g i))^2≤(∑ i∈s,w i*f i^2)*(∑ i∈s,w i*g i^2):= by
 apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i hi
   exact mul_nonneg (hw i hi) (sq_nonneg _)
 · intro i _
   exact le_of_eq (by ring)
def q0c (Q:ℕ)
   (f:(q:Fin Q)→q00 (q.val+1)→ℝ):ℝ :=
 ∑ q:Fin Q,((q.val+1:ℕ):ℝ)/((q.val+1).totient:ℝ)*
   ∑ χ∈(univF:Finset (q00 (q.val+1))).filter (fun χ=>χ.IsPrimitive),f q χ
lemma q56 {Q:ℕ}
   (f:(q:Fin Q)→q00 (q.val+1)→ℝ)
   (hf:∀ q χ,0≤f q χ):0≤q0c Q f:= by
 apply sum_nonneg
 intro q _
 exact mul_nonneg (by positivity) (sum_nonneg (fun χ _ => hf q χ))
lemma qeo {Q:ℕ}
   (f g:(q:Fin Q)→q00 (q.val+1)→ℝ) :
   (q0c Q (fun q χ=>f q χ*g q χ))^2≤
     q0c Q (fun q χ=>f q χ^2)*
     q0c Q (fun q χ=>g q χ^2):= by
 classical
 let w:(Σ q:Fin Q,q00 (q.val+1))→ℝ:= fun x =>
   if x.2.IsPrimitive then ((x.1.val+1:ℕ):ℝ)/((x.1.val+1).totient:ℝ) else 0
 have hw (x:Σ q:Fin Q,q00 (q.val+1)):0≤w x:= by
   dsimp [w]
   split <;> positivity
 have hsum (a:(q:Fin Q)→q00 (q.val+1)→ℝ) :
     (∑ x:Σ q:Fin Q,q00 (q.val+1),w x*a x.1 x.2)=
       q0c Q a:= by
   rw [Fintype.sum_sigma]
   unfold q0c
   apply sum_congr rfl
   intro q _
   rw [mul_sum,sum_filter]
   apply sum_congr rfl
   intro χ _
   dsimp [w]
   split <;> simp_all
 have h:=qfn univF w (fun x=>f x.1 x.2) (fun x=>g x.1 x.2)
   (fun x _ => hw x)
 rw [←hsum (fun q χ=>f q χ*g q χ),←hsum (fun q χ=>f q χ^2),
   ←hsum (fun q χ=>g q χ^2)]
 exact h
lemma q52 (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   (q0c Q (fun _ χ=>‖q1k a χ*q1k b χ‖))^2≤
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
 have h:=qeo (Q:=Q)
   (fun _ χ=>‖q1k a χ‖) (fun _ χ=>‖q1k b χ‖)
 simp only [norm_mul]
 exact h.trans (mul_le_mul (q2y Q M a) (q2y Q N b)
   (q56 _ (fun _ _ => sq_nonneg _))
   ((q56 _ (fun _ _ => sq_nonneg _)).trans (q2y Q M a)))
lemma q4p {ι:Type*} [DecidableEq ι] (s:Finset ι) (θ:ι→ℝ)
   {D:ℕ} (hD:0<D)
   (hsep:∀ i∈s,∀ j∈s,i≠j→∀ m:ℤ,1/(D:ℝ)≤|θ i-θ j-m|)
   (N:ℕ) {i:ι} (hi:i∈s) :
   (∑ j∈s.erase i,‖∑ n∈rangeF N,q2p ((n:ℝ)*(θ j-θ i))‖)≤
     (D:ℝ)*(harmonic D:ℝ):= by
 have h:=q3x s θ hD hsep N hi
 rw [←Finset.sum_erase_add _ _ hi] at h
 have hd:‖∑ n∈rangeF N,q2p ((n:ℝ)*(θ i-θ i))‖=(N:ℝ):= by simp
 rw [hd] at h
 linarith
lemma q86 {q:ℕ} [NeZero q] {a b:ZMod q}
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
lemma qct {q N:ℕ} [NeZero q] (u:ZMod q) :
   q0h (q:=q) (fun _:Fin N=>1) u=
     ∑ n∈rangeF N,q2p ((n:ℝ)*((u.val:ℝ)/q)):= by
 unfold q0h
 rw [←Fin.sum_univ_eq_sum_range]
 apply sum_congr rfl
 intro n _
 rw [one_mul]
 have he:(((n:ℕ)*u.val:ℕ):ZMod q)=((n:ℕ):ZMod q)*u:= by simp
 rw [←he]
 have hh:=ZMod.stdAddChar_coe (N:=q) (((n:ℕ)*u.val:ℕ):ℤ)
 simp only [Int.cast_natCast] at hh
 rw [hh]
 unfold q2p
 push_cast
 congr 1
 ring
lemma q6u {q:ℕ} (hq:1<q) {χ:q00 q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤ sqrtR q*(harmonic q:ℝ):= by
 classical
 let:NeZero q:= ⟨by omega⟩
 let:Fact (1<q):= ⟨hq⟩
 let θ:ZMod q→ℝ:= fun x=>(x.val:ℝ)/q
 let f:ZMod q→ℝ:= fun u=>‖∑ n∈rangeF N,q2p ((n:ℝ)*θ u)‖
 have hr:(∑ u∈(univF:Finset (ZMod q)).erase 0,f u)≤(q:ℝ)*(harmonic q:ℝ):= by
   have h:=q4p univF θ (by omega:0<q)
     (fun _ _ _ _ hne m => q86 hne m) N (mem_univF (0:ZMod q))
   simpa only [θ,ZMod.val_zero,cast_zero,zero_div,sub_zero,f] using h
 have hu:univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q))⊆(univF:Finset (ZMod q)).erase 0:= by
   intro x hx
   obtain ⟨u,_,rfl⟩:=mem_imageF.mp hx
   exact mem_eraseF.mpr ⟨Units.ne_zero u,mem_univF _⟩
 have hg:=q4v (fun _:Fin N=>1) hχ
 have hnorm:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖*
     ‖∑ n:Fin N,χ ((n:ℕ):ZMod q)‖≤(q:ℝ)*(harmonic q:ℝ):= by
   calc
     _ = ‖∑ u:(ZMod q)ˣ,q0h (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= by
       simpa only [norm_mul,q1k,one_mul] using congrArg norm hg
     _ ≤ ∑ u:(ZMod q)ˣ,‖q0h (q:=q) (fun _:Fin N=>1) (u:ZMod q)*(χ⁻¹) u‖:= norm_sum_le _ _
     _ ≤ ∑ u:(ZMod q)ˣ,f (u:ZMod q):= by
       apply sum_le_sum
       intro u _
       rw [norm_mul,qct]
       exact mul_le_of_le_one_right (norm_nonneg _) ((χ⁻¹).norm_le_one _)
     _ = ∑ x∈univF.image (fun u:(ZMod q)ˣ=>(u:ZMod q)),f x:= by rw [sum_image Units.val_injective.injOn]
     _ ≤ ∑ x∈(univF:Finset (ZMod q)).erase 0,f x :=
       sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => norm_nonneg _)
     _ ≤ _:= hr
 have hgn:‖gaussSum (χ⁻¹) ZMod.stdAddChar‖=sqrtR q:= by
   have hs:=q9r (qcw hχ)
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

end

section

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
lemma q9f (g:ℕ→ℂ) (w:ℕ→ℝ) (hw:Monotone w)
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
lemma q0f:Monotone (fun n:ℕ=>realLog n):= by
 intro n m hnm
 by_cases hn:n=0
 · subst n
   simp only [cast_zero,Real.log_zero]
   by_cases hm:m=0
   · simp [hm]
   · exact log_nonnegR (by exact_mod_cast one_le_iff_ne_zeroN.mpr hm)
 · exact log_le_log (by exact_mod_cast pos_of_ne_zeroN hn) (by exact_mod_cast hnm)
lemma qes {q:ℕ} (hq:1<q) {χ:q00 q}
   (hχ:χ.IsPrimitive) (N:ℕ) :
   ‖∑ n∈rangeF N,(realLog n:ℂ)*χ (n:ZMod q)‖≤
     2*realLog N*(sqrtR q*(harmonic q:ℝ)):= by
 have hH:0≤(harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hB:0≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have h:=q9f (fun n=>χ (n:ZMod q)) (fun n:ℕ=>realLog n)
   q0f (by simp) hB N (fun n _ => by
     rw [←Fin.sum_univ_eq_sum_range (fun i:ℕ=>χ (i:ZMod q)) n]
     exact q6u hq hχ n)
 exact h.trans (mulRight_le
   (mulLeft_le (q0f (sub_leN N 1)) (by norm_num)) hB)
lemma qdt {q:ℕ} (hq:1<q) {χ:q00 q}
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
     · exact (qes hq hχ _).trans
         (mulRight_le
           (mulLeft_le (q0f (add_le_add_rightN (div_le_selfN X d) 1)) (by norm_num))
           (mul_nonneg (sqrt_nonneg _) (by exact_mod_cast (harmonic_pos (by omega:q≠0)).le)))
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
lemma qgg {q:ℕ} (hq:1<q) {χ:q00 q}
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
       exact q6u hq hχ (X/d+1)
     · exact norm_nonneg _
     · exact norm_nonneg _
   _ = _:= by rw [sum_mul]
def q15 {N:ℕ} (a:Fin N→ℂ):ℝ :=
 sqrtR (∑ n:Fin N,‖a n‖^2)
lemma q1h {N:ℕ} (a:Fin N→ℂ):0 ≤ q15 a:= sqrt_nonneg _
lemma q8e {N:ℕ} (a:Fin N→ℂ) :
   q15 a^2=∑ n:Fin N,‖a n‖^2:= sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
def q1b {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ):Fin N→ℂ :=
 fun n=>if p n then a n else 0
lemma q4c {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   q15 (q1b p a) ≤ q15 a:= by
 apply sqrt_le_sqrt
 apply sum_le_sum
 intro n _
 dsimp [q1b]
 split <;> simp
lemma q68 {N:ℕ} (p:Fin N→Prop) (a:Fin N→ℂ) :
   q15 (q1b p a)^2+q15 (q1b (fun n=>¬p n) a)^2=
     q15 a^2:= by
 rw [q8e,q8e,q8e,←sum_add_distrib]
 apply sum_congr rfl
 intro n _
 by_cases h:p n <;> simp [q1b,h]
lemma qh5 {M N:ℕ} (p:Fin M→Prop) (r:Fin N→Prop)
   (a:Fin M→ℂ) (b:Fin N→ℂ) :
   q15 (q1b p a)*q15 (q1b r b)+
     q15 (q1b (fun m=>¬p m) a)*q15 (q1b (fun n=>¬r n) b) ≤
     q15 a*q15 b:= by
 have h:=Finset.sum_mul_sq_le_sq_mul_sq (univF:Finset Bool)
   (fun z=>if z then q15 (q1b p a) else q15 (q1b (fun m=>¬p m) a))
   (fun z=>if z then q15 (q1b r b) else q15 (q1b (fun n=>¬r n) b))
 simp at h
 rw [q68,q68,←mul_pow] at h
 exact (sq_le_sq₀ (add_nonneg (mul_nonneg (q1h _) (q1h _))
   (mul_nonneg (q1h _) (q1h _))) (mul_nonneg (q1h a) (q1h b))).mp h
def q0i (Q M N:ℕ):ℝ :=
 sqrtR ((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*
   sqrtR ((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))
lemma q2i (Q M N:ℕ):0 ≤ q0i Q M N:= by
 unfold q0i
 positivity
lemma q6l (Q M N:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ) :
   q0c Q (fun _ χ=>‖q1k a χ*q1k b χ‖) ≤
     q0i Q M N*q15 a*q15 b:= by
 have h:=q52 Q M N a b
 have hH:0 ≤ (harmonic (Q^2):ℝ):= by
   by_cases hh:Q=0
   · simp [hh]
   · exact_mod_cast (harmonic_pos (pow_ne_zero 2 hh)).le
 have hM:0 ≤ (M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have hN:0 ≤ (N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ):= by positivity
 have he:(q0i Q M N*q15 a*q15 b)^2=
     (((M:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ m:Fin M,‖a m‖^2))*
     (((N:ℝ)+(Q:ℝ)^2*(harmonic (Q^2):ℝ))*(∑ n:Fin N,‖b n‖^2)):= by
   rw [mul_pow,mul_pow,q8e,q8e]
   unfold q0i
   rw [mul_pow,sq_sqrt hM,sq_sqrt hN]
   ring
 rw [←he] at h
 exact (sq_le_sq₀ (q56 _ (fun _ _=>norm_nonneg _))
   (mul_nonneg (mul_nonneg (q2i _ _ _) (q1h _))
     (q1h _))).mp h
lemma qav {Q:ℕ}
   {f g:(q:Fin Q)→q00 (q.val+1)→ℝ}
   (h:∀ q χ,f q χ ≤ g q χ):q0c Q f ≤ q0c Q g:= by
 apply sum_le_sum
 intro q _
 exact mulLeft_le (sum_le_sum (fun χ _=>h q χ)) (by positivity)
lemma q50 {Q:ℕ}
   (f g:(q:Fin Q)→q00 (q.val+1)→ℝ) :
   q0c Q (fun q χ=>f q χ+g q χ)=
     q0c Q f+q0c Q g:= by
 simp only [q0c,sum_add_distrib,mul_add]
def q1i {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:q00 q):ℂ :=
 ∑ m:Fin M,∑ n:Fin N,if n.val<t m then a m*b n*χ (m.val:ZMod q)*χ (n.val:ZMod q) else 0
lemma qgm {q M N:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:q00 q) (H:ℕ) :
   q1i a b t χ=
     q1i (q1b (fun m=>t m ≤ H) a) (q1b (fun n=>n.val<H) b) t χ+
     q1k (q1b (fun m=>¬t m ≤ H) a) χ*
       q1k (q1b (fun n=>n.val<H) b) χ+
     q1i (q1b (fun m=>¬t m ≤ H) a) (q1b (fun n=>¬n.val<H) b) t χ:= by
 unfold q1i q1k
 rw [sum_mul]
 simp only [mul_sum,←sum_add_distrib]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hm:t m ≤ H <;> by_cases hn:n.val<H <;> by_cases ht:n.val<t m <;>
   simp [q1b,hm,hn,ht] <;> (try omega) ; ring
lemma qg2 {q M N L:ℕ} (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (χ:q00 q) (hb:∀ n,b n≠0→n.val=L) :
   q1i a b t χ=
     q1k (q1b (fun m=>L<t m) a) χ*q1k b χ:= by
 unfold q1i q1k
 rw [sum_mul]
 simp only [mul_sum]
 apply sum_congr rfl
 intro m _
 apply sum_congr rfl
 intro n _
 by_cases hn:b n=0
 · simp [hn,q1b]
 · have he:=hb n hn
   by_cases ht:L<t m <;> simp [q1b,he,ht] ; ring
lemma qe5 (Q M N k L:ℕ) (a:Fin M→ℂ) (b:Fin N→ℂ)
   (t:Fin M→ℕ) (hb:∀ n,b n≠0→L ≤ n.val ∧ n.val<L+2^k) :
   q0c Q (fun _ χ=>‖q1i a b t χ‖) ≤
     ((k:ℝ)+1)*q0i Q M N*q15 a*q15 b:= by
 induction k generalizing L a b with
 | zero =>
   have he (q:Fin Q) (χ:q00 (q.val+1)) :=
     qg2 a b t χ (fun n hn=>by have h:=hb n hn; simpa using (by omega:n.val=L))
   simp only [he,cast_zero,zero_add,one_mul]
   exact (q6l Q M N _ _).trans
     (mulRight_le
       (mulLeft_le (q4c _ _) (q2i _ _ _))
       (q1h _))
 | succ k ih =>
   let H:=L+2^k
   let p:Fin M→Prop:= fun m=>t m ≤ H
   let r:Fin N→Prop:= fun n=>n.val<H
   let a₀:=q1b p a
   let a₁:=q1b (fun m=>¬p m) a
   let b₀:=q1b r b
   let b₁:=q1b (fun n=>¬r n) b
   have hb₀:∀ n,b₀ n≠0→L ≤ n.val ∧ n.val<L+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ n.val<H:= by
       dsimp [b₀,q1b,r] at hn
       split at hn <;> simp_all
     exact ⟨(hb n hn'.1).1,hn'.2⟩
   have hb₁:∀ n,b₁ n≠0→H ≤ n.val ∧ n.val<H+2^k:= by
     intro n hn
     have hn':b n≠0 ∧ ¬n.val<H:= by
       dsimp [b₁,q1b,r] at hn
       split at hn <;> simp_all
     have h:=hb n hn'.1
     simp only [pow_succ] at h
     dsimp [H]
     omega
   have hsplit:= qav (Q:=Q)
     (f:=fun _ χ=>‖q1i a b t χ‖)
     (g:=fun _ χ=>‖q1i a₀ b₀ t χ‖+
       ‖q1k a₁ χ*q1k b₀ χ‖+
       ‖q1i a₁ b₁ t χ‖) (fun _ χ=>by
         rw [qgm a b t χ H]
         exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
   rw [q50,q50] at hsplit
   have h0:=ih L a₀ b₀ hb₀
   have h1:=ih H a₁ b₁ hb₁
   have hR:=q6l Q M N a₁ b₀
   have hpair:=qh5 p r a b
   have hcross:q15 a₁*q15 b₀ ≤ q15 a*q15 b :=
     mul_le_mul (q4c _ _) (q4c _ _)
       (q1h _) (q1h _)
   have hC:=q2i Q M N
   have hk:0 ≤ (k:ℝ)+1:= by positivity
   have hp:=mulLeft_le hpair (mul_nonneg hk hC)
   have hc:=mulLeft_le hcross hC
   change q15 a₀*q15 b₀+q15 a₁*q15 b₁ ≤ _ at hpair
   change ((k:ℝ)+1)*q0i Q M N*
     (q15 a₀*q15 b₀+q15 a₁*q15 b₁) ≤ _ at hp
   push_cast
   nlinarith only [hsplit,h0,h1,hR,hp,hc]
lemma qgn (Q M N k:ℕ) (hk:N ≤ 2^k)
   (a:Fin M→ℂ) (b:Fin N→ℂ) (t:Fin M→ℕ) :
   q0c Q (fun _ χ=>‖q1i a b t χ‖) ≤
     ((k:ℝ)+1)*q0i Q M N*q15 a*q15 b:= by
 apply qe5 Q M N k 0 a b t
 intro n _
 exact ⟨zero_leN _,by simpa only [zero_add] using n.isLt.trans_le hk⟩
lemma q6z (X:ℕ) (F:ℕ→ℕ→ℂ) :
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
def q06 {q:ℕ} (X:ℕ) (f:ArithmeticFunction ℝ)
   (χ:q00 q):ℂ :=
 ∑ n∈IccF 1 X,(f n:ℂ)*χ (n:ZMod q)
lemma q2l {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:q00 q) :
   q06 X (f*g) χ=
     ∑ d∈IccF 1 X,(f d:ℂ)*χ (d:ZMod q)*
       (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q)):= by
 unfold q06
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
     rw [q6z X (fun d m=>(f d:ℂ)*χ (d:ZMod q)*((g m:ℂ)*χ (m:ZMod q)))]
     simp only [mul_sum,mul_assoc]
@[simp] lemma qg9 {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:q00 q) :
   q06 X (f+g) χ=q06 X f χ+q06 X g χ:= by
 simp [q06,ArithmeticFunction.add_apply,add_mul,sum_add_distrib]
@[simp] lemma qga {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:q00 q) :
   q06 X (f-g) χ=q06 X f χ-q06 X g χ:= by
 unfold q06
 rw [←sum_sub_distrib]
 apply sum_congr rfl
 intro n _
 change ((f n-g n:ℝ):ℂ)*χ (n:ZMod q)=_
 push_cast
 ring
lemma qdb {q:ℕ} (X U V:ℕ) (χ:q00 q) :
   q06 X mangoldt χ=
     q06 X (q03 U mangoldt) χ+
     q06 X (q03 V moebius*ArithmeticFunction.log) χ-
     q06 X (q03 V moebius*
       q03 U mangoldt*arithZeta) χ+
     q06 X ((moebius-q03 V moebius)*
       q02 U) χ:= by
 have h:=congrArg (fun f=>q06 X f χ) (qgo U V)
 simpa only [qg9,qga,q02,mul_assoc] using h

end

section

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
lemma q6w {N:ℕ} (a:Fin N→ℂ) {A:ℝ}
   (hA:0 ≤ A) (ha:∀ n,‖a n‖ ≤ A):q15 a ≤ sqrtR N*A:= by
 have hh:q15 a^2 ≤ (N:ℝ)*A^2:= by
   rw [q8e]
   calc
     _ ≤ ∑ _n:Fin N,A^2:= sum_le_sum (fun n _=>pow_le_pow_left₀ (norm_nonneg _) (ha n) 2)
     _ = _:= by simp
 have hs:(sqrtR (N:ℝ))^2=(N:ℝ):= sq_sqrt (cast_nonneg _)
 apply (sq_le_sq₀ (q1h _) (mul_nonneg (sqrt_nonneg _) hA)).mp
 simpa only [mul_pow,hs] using hh
def q1r (V M:ℕ):Fin M→ℂ :=
 fun m=>if V < m.val then (moebius m.val:ℂ) else 0
def q1s (U N:ℕ):Fin N→ℂ :=
 fun n=>(q02 U n.val:ℂ)
lemma qbt (V M:ℕ) (m:Fin M) :
   ‖q1r V M m‖ ≤ 1:= by
 unfold q1r
 split_ifs
 · rw [Complex.norm_intCast]
   exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m.val))
 · simp
lemma qbu (V M:ℕ) :
   q15 (q1r V M) ≤ sqrtR M:= by
 simpa only [mul_one] using q6w (q1r V M)
   zero_le_one (qbt V M)
lemma qb9 (U N:ℕ) (n:Fin N) :
   ‖q1s U N n‖ ≤ realLog N:= by
 rw [q1s,norm_real,norm_eq_absR,
   abs_of_nonneg (qa7 _ _)]
 exact (qa6 _ _).trans (q0f n.isLt.le)
lemma qba (U N:ℕ) :
   q15 (q1s U N) ≤ sqrtR N*realLog N:= by
 apply q6w _ _ (qb9 U N)
 simpa using q0f (zero_leN N)
lemma qa9 (Q X U V M N k:ℕ) (hk:N ≤ 2^k)
   (p:Fin M→Prop) (r:Fin N→Prop) :
   q0c Q (fun _ χ=>‖q1i
     (q1b p (q1r V M))
     (q1b r (q1s U N)) (fun m=>X/m.val+1) χ‖) ≤
     ((k:ℝ)+1)*q0i Q M N*sqrtR M*(sqrtR N*realLog N):= by
 have h:=qgn Q M N k hk
   (q1b p (q1r V M))
   (q1b r (q1s U N)) (fun m=>X/m.val+1)
 apply h.trans
 have hC:0 ≤ ((k:ℝ)+1)*q0i Q M N :=
   mul_nonneg (by positivity) (q2i _ _ _)
 apply mul_le_mul
 · exact mulLeft_le
     ((q4c _ _).trans (qbu _ _)) hC
 · exact (q4c _ _).trans (qba _ _)
 · exact q1h _
 · exact mul_nonneg hC (sqrt_nonneg _)
lemma q1j {E:Type*} [AddCommMonoid E]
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
lemma q5t {E:Type*} [AddCommMonoid E]
   (F:ℕ→E) {N K:ℕ} (hK:K ≤ N) :
   (∑ n∈rangeF (N+1),if n<K+1 then F n else 0)=
     ∑ n∈rangeF (K+1),F n:= by
 rw [←sum_filter]
 congr 1
 ext n
 simp only [mem_filter,mem_rangeF]
 omega
lemma q7v {q:ℕ} (X:ℕ)
   (f g:ArithmeticFunction ℝ) (χ:q00 q) :
   q06 X (f*g) χ=
     q1i (fun m:Fin (X+1)=>(f m.val:ℂ))
       (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ:= by
 rw [q2l]
 rw [q1j (fun d=>(f d:ℂ)*χ (d:ZMod q)*
   (∑ m∈IccF 1 (X/d),(g m:ℂ)*χ (m:ZMod q))) (by simp)]
 have he:q1i (fun m:Fin (X+1)=>(f m.val:ℂ))
     (fun n:Fin (X+1)=>(g n.val:ℂ)) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF (X+1),∑ n∈rangeF (X+1),
       if n<X/m+1 then (f m:ℂ)*(g n:ℂ)*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold q1i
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
 rw [q1j (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [←q5t (fun n=>(g n:ℂ)*χ (n:ZMod q)) (div_le_selfN X m)]
 rw [mul_sum]
 apply sum_congr rfl
 intro n _
 split_ifs <;> ring
lemma q7s {q:ℕ} (X U V:ℕ) (χ:q00 q) :
   q06 X
     ((moebius-q03 V moebius)*
       q02 U) χ=
     q1i (q1r V (X+1))
       (q1s U (X+1)) (fun m=>X/m.val+1) χ:= by
 rw [q7v]
 congr 1
 funext m
 change (((moebius m.val:ℝ)-
   (if m.val ≤ V then (moebius m.val:ℝ) else 0):ℝ):ℂ)=_
 by_cases hm:m.val ≤ V
 · simp [q1r,hm,not_lt_of_ge hm]
 · simp [q1r,hm,lt_of_not_ge hm]
def q72 (X:ℕ) (f:ArithmeticFunction ℝ):ℝ :=
 ∑ n∈IccF 1 X,|f n|
lemma qf0 {q:ℕ} (X:ℕ)
   (f:ArithmeticFunction ℝ) (χ:q00 q) :
   ‖q06 X f χ‖ ≤ q72 X f:= by
 apply (norm_sum_le _ _).trans
 apply sum_le_sum
 intro n _
 rw [norm_mul,norm_real,norm_eq_absR]
 exact mul_le_of_le_one_right (abs_nonneg _) (χ.norm_le_one _)
lemma q6b (X D:ℕ) (f:ArithmeticFunction ℝ) {A:ℝ}
   (hA:0 ≤ A) (hf:∀ n∈IccF 1 D,|f n| ≤ A) :
   q72 X (q03 D f) ≤ (D:ℝ)*A:= by
 have he:q72 X (q03 D f)=
     ∑ n∈(IccF 1 X).filter (fun n=>n ≤ D),|f n|:= by
   simp only [q72,q2d,sum_filter]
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
lemma q5f {q:ℕ} (hq:1 < q)
   {χ:q00 q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖q06 X (f*ArithmeticFunction.log) χ‖ ≤
     q72 X f*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ))):= by
 rw [q2l]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     (ArithmeticFunction.log n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),(realLog n:ℂ)*χ (n:ZMod q):= by
   exact q1j _ (by simp) _
 simp only [he]
 have h:=qdt hq hχ X X (fun d=>(f d:ℂ))
 simpa only [q72,norm_real,norm_eq_absR] using h
lemma q51 {q:ℕ} (hq:1 < q)
   {χ:q00 q} (hχ:χ.IsPrimitive) (X:ℕ) (f:ArithmeticFunction ℝ) :
   ‖q06 X (f*(arithZeta:ArithmeticFunction ℝ)) χ‖ ≤
     q72 X f*(sqrtR q*(harmonic q:ℝ)):= by
 rw [q2l]
 have he (d:ℕ):(∑ n∈IccF 1 (X/d),
     ((arithZeta:ArithmeticFunction ℝ) n:ℂ)*χ (n:ZMod q))=
     ∑ n∈rangeF (X/d+1),χ (n:ZMod q):= by
   trans ∑ n∈IccF 1 (X/d),χ (n:ZMod q)
   · apply sum_congr rfl
     intro n hn
     have hn0:n≠0:=by have h:=(memIccF.mp hn).1; omega
     simp [ArithmeticFunction.natCoe_apply,ArithmeticFunction.zeta_apply_ne hn0]
   · exact q1j _ (by simpa using χ.map_zero' (by omega)) _
 simp only [he]
 have h:=qgg hq hχ X X (fun d=>(f d:ℂ))
 simpa only [q72,norm_real,norm_eq_absR] using h
lemma qbe (U V n:ℕ) (f g:ArithmeticFunction ℝ)
   (hn:U*V < n):(q03 U f*q03 V g) n=0:= by
 rw [mul_apply]
 apply sum_eq_zero
 intro p hp
 have he:p.1*p.2=n:=(mem_divisorsAntidiagonal.mp hp).1
 by_cases h1:p.1 ≤ U
 · by_cases h2:p.2 ≤ V
   · have h:=Nat.mul_le_mul h1 h2
     omega
   · simp [q2d,h2]
 · simp [q2d,h1]
lemma qbb (U V n:ℕ) :
   |(q03 V (moebius:ArithmeticFunction ℝ)*
     q03 U mangoldt) n| ≤ realLog n:= by
 rw [mul_apply]
 calc
   _ ≤ ∑ p∈n.divisorsAntidiagonal,
       |q03 V (moebius:ArithmeticFunction ℝ) p.1*
         q03 U mangoldt p.2|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ p∈n.divisorsAntidiagonal,mangoldt p.2:= by
     apply sum_le_sum
     intro p _
     rw [abs_mul]
     have hm: |q03 V (moebius:ArithmeticFunction ℝ) p.1| ≤ 1:= by
       rw [q2d]
       split_ifs
       · rw [ArithmeticFunction.intCoe_apply]
         exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=p.1))
       · simp
     have hl: |q03 U mangoldt p.2| ≤
         mangoldt p.2:= by
       rw [q2d]
       split_ifs
       · exact (abs_of_nonneg vonMangoldt_nonneg).le
       · simp
     exact (mul_le_mul hm hl (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
   _ = _:= by
     rw [Nat.sum_divisorsAntidiagonal' (fun _ d=>mangoldt d),
       ArithmeticFunction.vonMangoldt_sum]
lemma q9u (D:ℕ) (f:ArithmeticFunction ℝ)
   (hf:∀ n,D<n→f n=0):q03 D f=f:= by
 ext n
 by_cases hn:n ≤ D
 · simp [q2d,hn]
 · simp [q2d,hn,hf n (lt_of_not_ge hn)]
lemma qf9 (X U:ℕ) :
   q72 X (q03 U mangoldt) ≤ (U:ℝ)*realLog U:= by
 apply q6b
 · simpa using q0f (zero_leN U)
 · intro n hn
   rw [abs_of_nonneg vonMangoldt_nonneg]
   exact ArithmeticFunction.vonMangoldt_le_log.trans (q0f (memIccF.mp hn).2)
lemma qfx (X V:ℕ) :
   q72 X (q03 V (moebius:ArithmeticFunction ℝ)) ≤ V:= by
 have h:=q6b X V (moebius:ArithmeticFunction ℝ)
   zero_le_one (fun n _=>by
     rw [ArithmeticFunction.intCoe_apply]
     exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=n)))
 simpa only [mul_one] using h
lemma qe6 (X U V:ℕ) :
   q72 X (q03 V (moebius:ArithmeticFunction ℝ)*
     q03 U mangoldt) ≤ (V*U:ℕ)*realLog (V*U:ℕ):= by
 let f:=q03 V (moebius:ArithmeticFunction ℝ)*
   q03 U mangoldt
 have he:q03 (V*U) f=f :=
   q9u _ _ (fun n hn=>qbe V U n _ _ hn)
 change q72 X f ≤ _
 rw [←he]
 apply q6b
 · simpa using q0f (zero_leN (V*U))
 · intro n hn
   exact (qbb U V n).trans (q0f (memIccF.mp hn).2)
lemma qfc {q:ℕ} (hq:1 < q)
   {χ:q00 q} (hχ:χ.IsPrimitive) (X U V:ℕ) :
   ‖q06 X mangoldt χ‖ ≤
     (U:ℝ)*realLog U+
     (V:ℝ)*(2*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)))+
     ((V*U:ℕ)*realLog (V*U:ℕ))*(sqrtR q*(harmonic q:ℝ))+
     ‖q1i (q1r V (X+1))
       (q1s U (X+1)) (fun m=>X/m.val+1) χ‖:= by
 have hH:0 ≤ (harmonic q:ℝ):= by exact_mod_cast (harmonic_pos (by omega:q≠0)).le
 have hK:0 ≤ sqrtR q*(harmonic q:ℝ):= mul_nonneg (sqrt_nonneg _) hH
 have hL:0 ≤ (2:ℝ)*realLog (X+1:ℕ)*(sqrtR q*(harmonic q:ℝ)) :=
   mul_nonneg (mul_nonneg (by norm_num) (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))) hK
 have h0:= (qf0 X (q03 U mangoldt) χ).trans
   (qf9 X U)
 have h1:= (q5f hq hχ X
   (q03 V (moebius:ArithmeticFunction ℝ))).trans
     (mulRight_le (qfx X V) hL)
 have h2:= (q51 hq hχ X
   (q03 V (moebius:ArithmeticFunction ℝ)*
     q03 U mangoldt)).trans
     (mulRight_le (qe6 X U V) hK)
 rw [qdb,q7s]
 apply le_trans (norm_add_le _ _)
 apply add_le_add _ le_rfl
 apply le_trans (norm_sub_le _ _)
 apply add_le_add _ h2
 exact (norm_add_le _ _).trans (add_le_add h0 h1)
def q0z {q:ℕ} (X D E:ℕ)
   (a b:ℕ→ℂ) (χ:q00 q):ℂ :=
 ∑ m∈IcoF D E,a m*χ (m:ZMod q)*
   (∑ n∈rangeF (X/m+1),b n*χ (n:ZMod q))
lemma q99 {q:ℕ} (X D E:ℕ) (hD:0 < D)
   (a b:ℕ→ℂ) (χ:q00 q) :
   q0z X D E a b χ=
     q1i (q1b (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
       (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ:= by
 classical
 have hf:(rangeF E).filter (fun m=>D ≤ m)=IcoF D E:= by
   ext m
   simp only [mem_filter,mem_rangeF,mem_IcoF]
   omega
 have he:q1i
     (q1b (fun m:Fin E=>D ≤ m.val) (fun m=>a m.val))
     (fun n:Fin (X/D+1)=>b n.val) (fun m=>X/m.val+1) χ=
     ∑ m∈rangeF E,∑ n∈rangeF (X/D+1),
       if n < X/m+1 then (if D ≤ m then a m else 0)*b n*χ (m:ZMod q)*χ (n:ZMod q) else 0:= by
   unfold q1i q1b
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
 unfold q0z
 rw [←hf,sum_filter]
 apply sum_congr rfl
 intro m _
 by_cases hm:D ≤ m
 · simp only [hm,ite_true]
   rw [←q5t (fun n=>b n*χ (n:ZMod q)) (Nat.div_le_div_left hm hD)]
   rw [mul_sum]
   apply sum_congr rfl
   intro n _
   split_ifs <;> ring
 · simp [hm]
lemma qey {A:Type*} [AddCommMonoid A] (F:ℕ→A) (k:ℕ) :
   (∑ m∈IcoF 1 (2^k),F m)=
     ∑ j∈rangeF k,∑ m∈IcoF (2^j) (2^(j+1)),F m:= by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [sum_range_succ,←ih,Finset.sum_Ico_consecutive]
   · exact one_le_pow₀ (by omega)
   · exact pow_le_pow_right₀ (by omega) (le_succN k)
lemma q91 (Q X U V D E k:ℕ) (hD:0 < D)
   (hk:X/D+1 ≤ 2^k) :
   q0c Q (fun _ χ=>‖q0z X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(q02 U n:ℂ)) χ‖) ≤
     ((k:ℝ)+1)*q0i Q E (X/D+1)*sqrtR E*
       (sqrtR ((X/D+1:ℕ):ℝ)*realLog ((X/D+1:ℕ):ℝ)):= by
 have h:=qa9 Q X U V E (X/D+1) k hk
   (fun m=>D ≤ m.val) (fun _=>True)
 have hr:q1b (fun _:Fin (X/D+1)=>True)
     (q1s U (X/D+1))=q1s U (X/D+1):= by
   funext n
   simp [q1b]
 rw [hr] at h
 have he:(fun (_q:Fin Q) (χ:q00 (_q.val+1))=>‖q0z X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(q02 U n:ℂ)) χ‖)=
     (fun (_q:Fin Q) (χ:q00 (_q.val+1))=>‖q1i
       (q1b (fun m:Fin E=>D ≤ m.val) (q1r V E))
       (q1s U (X/D+1)) (fun m=>X/m.val+1) χ‖):= by
   funext q χ
   rw [q99 X D E hD]
   rfl
 rw [he]
 exact h
lemma qcq {q:ℕ} (X E:ℕ) (hE:X+1 ≤ E)
   (a b:ℕ→ℂ) (hb:b 0=0) (χ:q00 q) :
   q0z X 1 (X+1) a b χ=q0z X 1 E a b χ:= by
 unfold q0z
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
lemma q6a {q:ℕ} (X k:ℕ)
   (hk:X+1 ≤ 2^k) (f g:ArithmeticFunction ℝ) (χ:q00 q) :
   q06 X (f*g) χ=
     ∑ j∈rangeF k,q0z X (2^j) (2^(j+1))
       (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
 rw [q2l]
 have he:(∑ m∈IccF 1 X,(f m:ℂ)*χ (m:ZMod q)*
     ∑ n∈IccF 1 (X/m),(g n:ℂ)*χ (n:ZMod q))=
     q0z X 1 (X+1) (fun m=>(f m:ℂ)) (fun n=>(g n:ℂ)) χ:= by
   unfold q0z
   rw [show IcoF 1 (X+1)=IccF 1 X by ext m; simp]
   apply sum_congr rfl
   intro m _
   rw [q1j (fun n=>(g n:ℂ)*χ (n:ZMod q)) (by simp)]
 rw [he,qcq X (2^k) hk _ _ (by simp)]
 exact qey _ k
lemma qdc {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:q00 q) :
   q06 X
     ((moebius-q03 V moebius)*
       q02 U) χ=
     ∑ j∈rangeF k,q0z X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(q02 U n:ℂ)) χ:= by
 rw [q6a X k hk]
 have hf:(fun m=>(((moebius-
       q03 V moebius):ArithmeticFunction ℝ) m:ℂ))=
     (fun m=>if V < m then (moebius m:ℂ) else 0):= by
   funext m
   change (((moebius m:ℝ)-
     (if m ≤ V then (moebius m:ℝ) else 0):ℝ):ℂ)=_
   by_cases hm:m ≤ V
   · simp [hm,not_lt_of_ge hm]
   · simp [hm,lt_of_not_ge hm]
 rw [hf]

end

section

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
lemma qgf {ι:Type*} (Q:ℕ) (s:Finset ι)
   (f:ι→(q:Fin Q)→q00 (q.val+1)→ℝ) :
   q0c Q (fun q χ=>∑ i∈s,f i q χ)=
     ∑ i∈s,q0c Q (f i):= by
 induction s using Finset.cons_induction with
 | empty => simp [q0c]
 | cons a s ha ih =>
   simp only [Finset.sum_cons,q50,ih]
lemma q65 {q:ℕ} (X U V D E:ℕ)
   (hE:E ≤ V+1) (χ:q00 q) :
   q0z X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(q02 U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have h:=mem_IcoF.mp hm
 have hn:¬V < m:=by omega
 simp [hn]
lemma q5w {q:ℕ} (X U V D E:ℕ)
   (hD:0 < D) (hU:X/D ≤ U) (χ:q00 q) :
   q0z X D E
     (fun m=>if V < m then (moebius m:ℂ) else 0)
     (fun n=>(q02 U n:ℂ)) χ=0:= by
 apply sum_eq_zero
 intro m hm
 have hmD: D ≤ m:=(mem_IcoF.mp hm).1
 have hnU:X/m ≤ U:=(Nat.div_le_div_left hmD hD).trans hU
 have hz:(∑ n∈rangeF (X/m+1),(q02 U n:ℂ)*χ (n:ZMod q))=0:= by
   apply sum_eq_zero
   intro n hn
   have hnle:n ≤ U:=by have h:=mem_rangeF.mp hn; omega
   simp [q7j hnle]
 rw [hz,mul_zero]
lemma q8d {q:ℕ} (X U V k:ℕ) (hk:X+1 ≤ 2^k)
   (χ:q00 q) :
   q06 X
     ((moebius-q03 V moebius)*
       q02 U) χ=
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       q0z X (2^j) (2^(j+1))
         (fun m=>if V < m then (moebius m:ℂ) else 0)
         (fun n=>(q02 U n:ℂ)) χ:= by
 rw [qdc X U V k hk]
 symm
 apply sum_subset (filter_subset _ _)
 intro j hj hj'
 have hneg:¬(V+1 < 2^(j+1) ∧ U < X/2^j):= by simpa only [mem_filter,hj,true_and] using hj'
 by_cases hl:V+1 < 2^(j+1)
 · exact q5w X U V (2^j) (2^(j+1))
     (pow_pos (by omega) _) (by omega) χ
 · exact q65 X U V (2^j) (2^(j+1)) (by omega) χ
lemma q9k (Q X U V k:ℕ) (hk:X+1 ≤ 2^k) :
   q0c Q (fun _ χ=>‖q06 X
     ((moebius-q03 V moebius)*
       q02 U) χ‖) ≤
     ∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
       ((k:ℝ)+1)*q0i Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*
           (sqrtR ((X/2^j+1:ℕ):ℝ)*realLog ((X/2^j+1:ℕ):ℝ)):= by
 have h:=qav (Q:=Q)
   (f:=fun _ χ=>‖q06 X
     ((moebius-q03 V moebius)*
       q02 U) χ‖)
   (g:=fun _ χ=>∑ j∈(rangeF k).filter (fun j=>V+1 < 2^(j+1) ∧ U < X/2^j),
     ‖q0z X (2^j) (2^(j+1))
       (fun m=>if V < m then (moebius m:ℂ) else 0)
       (fun n=>(q02 U n:ℂ)) χ‖) (fun _ χ=>by
         rw [q8d X U V k hk]
         exact norm_sum_le _ _)
 rw [qgf] at h
 apply h.trans
 apply sum_le_sum
 intro j _
 exact q91 Q X U V (2^j) (2^(j+1)) k
   (pow_pos (by omega) _) ((add_le_add_rightN (div_le_selfN _ _) 1).trans hk)
lemma q4y {a b:ℝ} (ha:0 ≤ a) (hb:0 ≤ b) :
   sqrtR (a+b) ≤ sqrtR a+sqrtR b:= by
 apply (sq_le_sq₀ (sqrt_nonneg _) (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).mp
 rw [sq_sqrt (add_nonneg ha hb)]
 nlinarith [sq_sqrt ha,sq_sqrt hb,sqrt_nonneg a,sqrt_nonneg b]
lemma qbr {m n z:ℝ} (hm:0 ≤ m) (hn:0 ≤ n) (hz:0 ≤ z) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     m*n+sqrtR z*(m*sqrtR n+n*sqrtR m)+z*sqrtR m*sqrtR n:= by
 have h:=mul_le_mul (q4y hm hz) (q4y hn hz)
   (sqrt_nonneg _) (by positivity:0 ≤ sqrtR m+sqrtR z)
 calc
   _ ≤ ((sqrtR m+sqrtR z)*(sqrtR n+sqrtR z))*sqrtR m*sqrtR n :=
     mulRight_le (mulRight_le h (sqrt_nonneg _)) (sqrt_nonneg _)
   _ = (sqrtR m)^2*(sqrtR n)^2+
       sqrtR z*((sqrtR m)^2*sqrtR n+(sqrtR n)^2*sqrtR m)+
       (sqrtR z)^2*sqrtR m*sqrtR n:= by ring
   _ = _:= by rw [sq_sqrt hm,sq_sqrt hn,sq_sqrt hz]
lemma q4e {a b x:ℝ} (ha:0 ≤ a) (hb:0 ≤ b)
   (hx:0 ≤ x) (hab:a*b ≤ 4*x) :
   sqrtR a*sqrtR b ≤ 2*sqrtR x:= by
 apply (sq_le_sq₀ (by positivity) (by positivity)).mp
 rw [mul_pow,mul_pow,sq_sqrt ha,sq_sqrt hb,sq_sqrt hx]
 norm_num
 exact hab
lemma q6y {m n x t z:ℝ}
   (hm:0 ≤ m) (hn:0 ≤ n) (hx:0 ≤ x) (ht:0 < t) (hz:0 ≤ z)
   (hmn:m*n ≤ 4*x) (hmt:m*t ≤ 4*x) (hnt:n*t ≤ 4*x) :
   (sqrtR (m+z)*sqrtR (n+z))*sqrtR m*sqrtR n ≤
     4*x+sqrtR z*(8*x/sqrtR t)+z*(2*sqrtR x):= by
 have hmn':= q4e hm hn hx hmn
 have hmt':= q4e hm ht.le hx hmt
 have hnt':= q4e hn ht.le hx hnt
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
 apply (qbr hm hn hz).trans
 simpa only [mul_assoc] using
   (add_le_add (add_le_add hmn (mulLeft_le hc (sqrt_nonneg _)))
     (mulLeft_le hmn' hz))
lemma qa8 (X T j:ℕ)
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
def q13 (Q X T:ℕ):ℝ :=
 let z:ℝ:=(Q:ℝ)^2*(harmonic (Q^2):ℝ)
 4*(X:ℝ)+sqrtR z*(8*(X:ℝ)/sqrtR (T+1:ℕ))+z*(2*sqrtR X)
lemma q3k (n:ℕ):0 ≤ (harmonic n:ℝ):= by
 by_cases hn:n=0
 · simp [hn]
 · exact_mod_cast (harmonic_pos hn).le
lemma q4f (Q X T:ℕ):0 ≤ q13 Q X T:= by
 have hh:=q3k (Q^2)
 unfold q13
 positivity
lemma q7k (Q X T j:ℕ)
   (hleft:T+1 < 2^(j+1)) (hright:T < X/2^j) :
   q0i Q (2^(j+1)) (X/2^j+1)*
     sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ) ≤
       q13 Q X T:= by
 obtain ⟨hmn,hmt,hnt⟩:=qa8 X T j hleft hright
 apply q6y (cast_nonneg _) (cast_nonneg _)
   (cast_nonneg _) (by positivity) (mul_nonneg (sq_nonneg _) (q3k _))
 · exact_mod_cast hmn
 · exact_mod_cast hmt
 · exact_mod_cast hnt
lemma q66 (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   q0c Q (fun _ χ=>‖q06 X
     ((moebius-q03 T moebius)*
       q02 T) χ‖) ≤
     (k:ℝ)*((k:ℝ)+1)*q13 Q X T*realLog (X+1:ℕ):= by
 apply (q9k Q X T T k hk).trans
 let K:=((k:ℝ)+1)*q13 Q X T*realLog (X+1:ℕ)
 have hK:0 ≤ K:= mul_nonneg
   (mul_nonneg (by positivity) (q4f _ _ _))
     (log_nonnegR (by exact_mod_cast (show 1 ≤ X+1 by omega)))
 apply le_trans (b:=∑ _j∈(rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j),K)
 · apply sum_le_sum
   intro j hj
   obtain ⟨hl,hr⟩:= (mem_filter.mp hj).2
   have hb:=q7k Q X T j hl hr
   have hlog:realLog ((X/2^j+1:ℕ):ℝ) ≤ realLog (X+1:ℕ) :=
     q0f (add_le_add_rightN (div_le_selfN _ _) 1)
   have hlog0:0 ≤ realLog ((X/2^j+1:ℕ):ℝ) :=
     log_nonnegR (by exact_mod_cast (show 1 ≤ X/2^j+1 by omega))
   calc
     _ = ((k:ℝ)+1)*(q0i Q (2^(j+1)) (X/2^j+1)*
         sqrtR ((2^(j+1):ℕ):ℝ)*sqrtR ((X/2^j+1:ℕ):ℝ))*
           realLog ((X/2^j+1:ℕ):ℝ):= by ring
     _ ≤ K:= mul_le_mul (mulLeft_le hb (by positivity)) hlog hlog0
       (mul_nonneg (by positivity) (q4f _ _ _))
 · rw [sum_const,nsmul_eq_mul]
   have hc:(((rangeF k).filter (fun j=>T+1 < 2^(j+1) ∧ T < X/2^j)).card:ℝ) ≤ k:= by
     exact_mod_cast (Finset.card_filter_le (rangeF k) _).trans_eq (card_range k)
   exact (mulRight_le hc hK).trans_eq (by dsimp [K]; ring)
lemma qc8 {Q:ℕ}
   {f g:(q:Fin Q)→q00 (q.val+1)→ℝ}
   (h:∀ q χ,χ.IsPrimitive→f q χ ≤ g q χ) :
   q0c Q f ≤ q0c Q g:= by
 apply sum_le_sum
 intro q _
 apply mulLeft_le _ (by positivity)
 apply sum_le_sum
 intro χ hχ
 exact h q χ (mem_filter.mp hχ).2
lemma qcv (Q:ℕ) {A:ℝ} (hA:0 ≤ A) :
   q0c Q (fun _ _=>A) ≤ (Q:ℝ)^2*A:= by
 classical
 calc
   _ ≤ ∑ _q:Fin Q,(Q:ℝ)*A:= by
     apply sum_le_sum
     intro q _
     let d:=q.val+1
     have hd:0 < d:=by dsimp [d]; omega
     let:NeZero d:=⟨by omega⟩
     have hphi:0 < (d.totient:ℝ):=by exact_mod_cast totient_pos.mpr hd
     have hcard:Fintype.card (q00 d)=d.totient:= by
       simpa only [Nat.card_eq_fintype_card] using
         DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
     have hnum:(((univF:Finset (q00 d)).filter
         DirichletCharacter.IsPrimitive).card:ℝ) ≤ d.totient:= by
       exact_mod_cast (Finset.card_filter_le (univF:Finset (q00 d)) _).trans_eq
         (by rw [card_univ,hcard])
     change (d:ℝ)/d.totient*(∑ _χ∈(univF:Finset (q00 d)).filter
       DirichletCharacter.IsPrimitive,A) ≤ _
     rw [sum_const,nsmul_eq_mul]
     calc
       _ ≤ (d:ℝ)/d.totient*((d.totient:ℝ)*A) :=
         mulLeft_le (mulRight_le hnum hA) (by positivity)
       _ = (d:ℝ)*A:= by field_simp
       _ ≤ (Q:ℝ)*A:= mulRight_le (by exact_mod_cast (show d ≤ Q by dsimp [d]; omega)) hA
   _ = _:= by simp; ring
def q0b (Q X T:ℕ):ℝ :=
 let K:=sqrtR Q*(1+realLog Q)
 (T:ℝ)*realLog T+(T:ℝ)*(2*realLog (X+1:ℕ)*K)+
   ((T*T:ℕ)*realLog (T*T:ℕ))*K
lemma q10 (n:ℕ):0 ≤ realLog (n:ℝ):= by simpa using q0f (zero_leN n)
lemma q29 (Q X T:ℕ):0 ≤ q0b Q X T:= by
 have hQ:=q10 Q
 have hT:=q10 T
 have hX:=q10 (X+1)
 have hTT:=q10 (T*T)
 unfold q0b
 positivity
lemma qe9 {q Q:ℕ} (hqQ:q ≤ Q) :
   sqrtR q*(harmonic q:ℝ) ≤ sqrtR Q*(1+realLog Q):= by
 apply mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hqQ))
   ((harmonic_le_one_add_log q).trans (add_le_add le_rfl (q0f hqQ)))
   (q3k _) (sqrt_nonneg _)
lemma q9g {q Q:ℕ} (hq:1 < q) (hqQ:q ≤ Q)
   {χ:q00 q} (hχ:χ.IsPrimitive) (X T:ℕ) :
   ‖q06 X mangoldt χ‖ ≤
     q0b Q X T+
     ‖q06 X
       ((moebius-q03 T moebius)*
         q02 T) χ‖:= by
 rw [q7s]
 apply (qfc hq hχ X T T).trans
 apply add_le_add_left
 unfold q0b
 apply add_le_add
 · apply add_le_add_right
   exact mulLeft_le (mulLeft_le (qe9 hqQ)
     (mul_nonneg (by norm_num) (q10 _))) (cast_nonneg _)
 · exact mulLeft_le (qe9 hqQ)
     (mul_nonneg (cast_nonneg _) (q10 _))
lemma qam (Q X T k:ℕ) (hk:X+1 ≤ 2^k) :
   q0c Q (fun q χ=>if 1 < q.val+1 then
     ‖q06 X mangoldt χ‖ else 0) ≤
     (Q:ℝ)^2*q0b Q X T+
       (k:ℝ)*((k:ℝ)+1)*q13 Q X T*realLog (X+1:ℕ):= by
 have h:=qc8 (Q:=Q)
   (f:=fun q χ=>if 1 < q.val+1 then ‖q06 X mangoldt χ‖ else 0)
   (g:=fun _ χ=>q0b Q X T+
     ‖q06 X
       ((moebius-q03 T moebius)*
         q02 T) χ‖) (fun q χ hχ=>by
     by_cases hq:1 < q.val+1
     · rw [if_pos hq]
       exact q9g hq (by omega) hχ X T
     · rw [if_neg hq]
       exact add_nonneg (q29 _ _ _) (norm_nonneg _))
 rw [q50] at h
 exact h.trans (add_le_add (qcv _ (q29 _ _ _))
   (q66 Q X T k hk))
lemma qhv {q:ℕ} (hq:1 < q) {χ:q00 q}
   (hχ:χ.IsPrimitive):χ ≠ 1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega
lemma qet {q:ℕ} (X:ℕ) (χ:q00 q) :
   q1n (X:ℝ) χ=q06 X mangoldt χ:= by
 have he:IocF 0 X=IccF 1 X:= by ext n; simp; omega
 simp only [q1n,q06,floor_natCast,he,mul_comm]
lemma q7b (X:ℕ) {q:ℕ} (hq:1 < q) :
   q0k (X:ℝ) q=
     ∑ χ∈(univF:Finset (q00 q)).filter DirichletCharacter.IsPrimitive,
       ‖q06 X mangoldt χ‖:= by
 apply sum_congr rfl
 intro χ hχ
 rw [q04,if_neg (qhv hq (mem_filter.mp hχ).2),
   sub_zero,qet]
lemma qch {A:Type*} [AddCommMonoid A] (F:ℕ→A) (Q:ℕ) :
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
lemma q6m (Q X T k R:ℕ) (hR:1 ≤ R)
   (hk:X+1 ≤ 2^k) :
   (R:ℝ)*(∑ d∈IocF R Q,q0k (X:ℝ) d/(d.totient:ℝ)) ≤
     (Q:ℝ)^2*q0b Q X T+
       (k:ℝ)*((k:ℝ)+1)*q13 Q X T*realLog (X+1:ℕ):= by
 have hf:(IccF 1 Q).filter (fun d=>R < d)=IocF R Q:= by
   ext d
   simp only [mem_filter,memIccF,memIocF]
   omega
 have he:(∑ d∈IocF R Q,q0k (X:ℝ) d/(d.totient:ℝ))=
     ∑ q:Fin Q,if R < q.val+1 then q0k (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ) else 0:= by
   rw [←hf,sum_filter,qch]
 rw [he,mul_sum]
 apply le_trans (b:=q0c Q (fun q χ=>if 1 < q.val+1 then
   ‖q06 X mangoldt χ‖ else 0))
 · apply sum_le_sum
   intro q _
   by_cases hq:R < q.val+1
   · have hq1:1 < q.val+1:=by omega
     simp only [if_pos hq,if_pos hq1]
     rw [←q7b X hq1]
     have hrq:(R:ℝ) ≤ q.val+1:=by exact_mod_cast hq.le
     calc
       _ ≤ ((q.val+1:ℕ):ℝ)*(q0k (X:ℝ) (q.val+1)/((q.val+1).totient:ℝ)) :=
         mulRight_le (by exact_mod_cast hq.le)
           (div_nonneg (q7p _ _) (cast_nonneg _))
       _ = _:= by ring
   · simp only [if_neg hq,mul_zero]
     apply mul_nonneg (by positivity)
     apply sum_nonneg
     intro χ _
     split_ifs <;> positivity
 · exact qam Q X T k hk
lemma qci {Q P:ℕ} (hQP:Q ≤ P) (X T:ℕ) :
   q0b Q X T ≤ q0b P X T:= by
 have hK:sqrtR Q*(1+realLog Q) ≤ sqrtR P*(1+realLog P) :=
   mul_le_mul (sqrt_le_sqrt (by exact_mod_cast hQP))
     (add_le_add le_rfl (q0f hQP))
     (by have h:=q10 Q; positivity) (sqrt_nonneg _)
 unfold q0b
 exact add_le_add (add_le_add le_rfl
   (mulLeft_le (mulLeft_le hK
     (mul_nonneg (by norm_num) (q10 _))) (cast_nonneg _)))
   (mulLeft_le hK (mul_nonneg (cast_nonneg _) (q10 _)))
def q1a (Q:ℕ):ℝ:= 1+realLog (Q^2:ℕ)
lemma q6d (Q:ℕ):0 < q1a Q:= by
 unfold q1a
 have h:=q10 (Q^2)
 linarith
lemma qhn {q Q:ℕ} (hqQ:q ≤ Q) :
   (harmonic (q^2):ℝ) ≤ q1a Q:= by
 exact (harmonic_le_one_add_log _).trans
   (add_le_add le_rfl (q0f (Nat.pow_le_pow_left hqQ 2)))
def q0g (Q X T R k:ℕ):ℝ :=
 2*(Q:ℝ)*q0b Q X T+
   ((k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ))*
     (4*(X:ℝ)/(R:ℝ)+16*sqrtR (q1a Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*q1a Q*sqrtR X)
lemma q9z (Q X T R k:ℕ) :
   0 ≤ q0g Q X T R k:= by
 have hs:=q29 Q X T
 have hh:=(q6d Q).le
 have hl:=q10 (X+1)
 unfold q0g
 positivity
lemma q7i (Q X T D:ℕ) (hD:1 ≤ D) (hQ:2*D ≤ Q) :
   q13 (2*D) X T ≤ (D:ℝ)*
     (4*(X:ℝ)/(D:ℝ)+16*sqrtR (q1a Q)*(X:ℝ)/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*q1a Q*sqrtR X):= by
 let H:=q1a Q
 have hH:0 ≤ H:= (q6d Q).le
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hQr:2*(D:ℝ) ≤ Q:= by exact_mod_cast hQ
 have hz:((2*D:ℕ):ℝ)^2*(harmonic ((2*D)^2):ℝ) ≤ ((2*D:ℕ):ℝ)^2*H :=
   mulLeft_le (qhn hQ) (sq_nonneg _)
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
 unfold q13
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

end

section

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
lemma qc5 (Q X T k D:ℕ) (hD:1 ≤ D)
   (hQ:2*D ≤ Q) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF D (2*D),q0k (X:ℝ) d/(d.totient:ℝ)) ≤
     q0g Q X T D k:= by
 have hDr:0 < (D:ℝ):= by exact_mod_cast (show 0 < D by omega)
 have hdq:((2*D:ℕ):ℝ) ≤ Q:= by exact_mod_cast hQ
 have hsq:(((2*D:ℕ):ℝ)^2) ≤ ((2*D:ℕ):ℝ)*(Q:ℝ):= by nlinarith [show (0:ℝ) ≤ ((2*D:ℕ):ℝ) from cast_nonneg _]
 have hshort:(((2*D:ℕ):ℝ)^2)*q0b (2*D) X T ≤
     (D:ℝ)*(2*(Q:ℝ)*q0b Q X T):= by
   calc
     _ ≤ (((2*D:ℕ):ℝ)^2)*q0b Q X T :=
       mulLeft_le (qci hQ X T) (sq_nonneg _)
     _ ≤ (((2*D:ℕ):ℝ)*(Q:ℝ))*q0b Q X T :=
       mulRight_le hsq (q29 _ _ _)
     _ = _:= by push_cast; ring
 have hbilin:=q7i Q X T D hD hQ
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=q10 (X+1)
   positivity
 have h:=(q6m (2*D) X T k D hD hk).trans
   (add_le_add hshort (by
     convert mulLeft_le hbilin hC using 1
     ring))
 apply (mul_le_mul_iff_right₀ hDr).mp
 convert h using 1
 unfold q0g
 ring
lemma q5g (Q X T k:ℕ) {R D:ℕ}
   (hR:1 ≤ R) (hRD:R ≤ D) :
   q0g Q X T D k ≤ q0g Q X T R k:= by
 have hdiv:4*(X:ℝ)/(D:ℝ) ≤ 4*(X:ℝ)/(R:ℝ) :=
   divLeft_le (by positivity) (by exact_mod_cast (show 0 < R by omega))
     (by exact_mod_cast hRD)
 have hC:0 ≤ (k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ):= by
   have h:=q10 (X+1)
   positivity
 unfold q0g
 exact add_le_add le_rfl (mulLeft_le
   (add_le_add (add_le_add hdiv le_rfl) le_rfl) hC)
lemma qh6 {A:Type*} [AddCommMonoid A] (F:ℕ→A) (r n:ℕ) :
   (∑ d∈IocF (2^r) (2^(r+n)),F d)=
     ∑ j∈rangeF n,∑ d∈IocF (2^(r+j)) (2^(r+j+1)),F d:= by
 induction n with
 | zero => simp
 | succ n ih =>
   rw [sum_range_succ,←ih]
   exact (Finset.sum_Ioc_consecutive F (show 2^r ≤ 2^(r+n) from
     pow_le_pow_right₀ (by omega) (by omega))
     (show 2^(r+n) ≤ 2^(r+n+1) from pow_le_pow_right₀ (by omega) (by omega))).symm
lemma qf7 (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ d∈IocF (2^r) (2^(r+n)),q0k (X:ℝ) d/(d.totient:ℝ)) ≤
     (n:ℝ)*q0g (2^(r+n)) X T (2^r) k:= by
 rw [qh6]
 calc
   _ ≤ ∑ _j∈rangeF n,q0g (2^(r+n)) X T (2^r) k:= by
     apply sum_le_sum
     intro j hj
     have hjn:=mem_rangeF.mp hj
     have hD:1 ≤ 2^(r+j):= one_le_pow₀ (by omega)
     have hpow:2^(r+j+1)=2*2^(r+j):= by rw [pow_succ]; omega
     rw [hpow]
     apply (qc5 (2^(r+n)) X T k (2^(r+j)) hD ?_ hk).trans
     · exact q5g _ _ _ _ (one_le_pow₀ (by omega))
         (pow_le_pow_right₀ (by omega) (by omega))
     · rw [←hpow]
       exact pow_le_pow_right₀ (by omega) (by omega)
   _ = _:= by simp
lemma q4l (X T k r n:ℕ) (hk:X+1 ≤ 2^k) :
   (∑ q∈IccF 1 (2^(r+n)),(q0l (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),q0k (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*q0g (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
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
 have h:=q7y (X:ℝ) (2^(r+n))
 simp only [floor_natCast] at h
 apply h.trans
 rw [he,sum_union hd]
 exact add_le_add (mulRight_le
   (add_le_add le_rfl (qf7 X T k r n hk)) (sq_nonneg _)) le_rfl
lemma q3h (X T k r n Q:ℕ)
   (hk:X+1 ≤ 2^k) (hQ:Q ≤ 2^(r+n)) :
   (∑ q∈IccF 1 Q,(q0l (X:ℝ) q:ℝ)) ≤
     ((∑ d∈IccF 1 (2^r),q0k (X:ℝ) d/(d.totient:ℝ))+
       (n:ℝ)*q0g (2^(r+n)) X T (2^r) k)*(harmonic (2^(r+n)):ℝ)^2+
     ((2^(r+n):ℕ):ℝ)*(Nat.log 2 X:ℝ)*realLog (2^(r+n):ℕ):= by
 apply le_trans ?_ (q4l X T k r n hk)
 apply sum_le_sum_of_subset_of_nonneg
 · intro q hq
   have h:=memIccF.mp hq
   exact memIccF.mpr ⟨h.1,h.2.trans hQ⟩
 · intro q _ _
   exact NNReal.coe_nonneg _
lemma qei (x:ℝ) (q:ℕ) :
   (q0l x q:ℝ) ≤ (q0l (⌊x⌋₊:ℝ) q:ℝ)+
     |x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
 have hb:0 ≤ (q0l (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by positivity
 change (q0l x q:ℝ) ≤
   ((⟨(q0l (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ),hb⟩:NNReal):ℝ)
 apply NNReal.coe_le_coe.mpr
 apply Finset.sup_le
 intro c hc
 split_ifs with hcop
 · apply NNReal.coe_le_coe.mp
   change |q1v mangoldt ⌊x⌋₊ q c-x/q.totient| ≤ _
   calc
     _ ≤ |q1v mangoldt ⌊x⌋₊ q c-(⌊x⌋₊:ℝ)/q.totient|+
         |(⌊x⌋₊:ℝ)/q.totient-x/q.totient|:= abs_sub_le _ _ _
     _ ≤ (q0l (⌊x⌋₊:ℝ) q:ℝ)+|x-(⌊x⌋₊:ℝ)|/(q.totient:ℝ):= by
       apply add_le_add (qf3 ⌊x⌋₊ (mem_rangeF.mp hc) hcop)
       rw [←sub_div,abs_div,abs_of_nonneg (show (0:ℝ) ≤ q.totient from cast_nonneg _),abs_sub_comm]
 · exact bot_le
lemma qbs (x:ℝ) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(q0l x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(q0l (⌊x⌋₊:ℝ) q:ℝ))+
       |x-(⌊x⌋₊:ℝ)| *(harmonic Q:ℝ)^2:= by
 apply (sum_le_sum (fun q _ => qei x q)).trans
 rw [sum_add_distrib]
 apply add_le_add le_rfl
 calc
   _ = |x-(⌊x⌋₊:ℝ)| *(∑ q∈IccF 1 Q,(1:ℝ)/(q.totient:ℝ)):= by
     rw [mul_sum]
     apply sum_congr rfl
     intro q _
     ring
   _ ≤ _:= mulLeft_le (qc2 Q) (abs_nonneg _)
lemma q64 {x:ℝ} (hx:0 ≤ x) (Q:ℕ) :
   (∑ q∈IccF 1 Q,(q0l x q:ℝ)) ≤
     (∑ q∈IccF 1 Q,(q0l (⌊x⌋₊:ℝ) q:ℝ))+(harmonic Q:ℝ)^2:= by
 apply (qbs x Q).trans
 apply add_le_add le_rfl
 have h1:0 ≤ x-(⌊x⌋₊:ℝ):= sub_nonneg.mpr (floor_le hx)
 have h2:|x-(⌊x⌋₊:ℝ)| ≤ 1:= by
   rw [abs_of_nonneg h1]
   have h:=lt_floor_add_one x
   linarith
 simpa only [one_mul] using mulRight_le h2 (sq_nonneg (harmonic Q:ℝ))
open Filter Topology
def qez:Prop :=
 ∀ A B:ℝ, 0 < A → 0 < B → ∃ M:ℝ, 0 < M ∧ ∃ x₀:ℝ, 1 < x₀ ∧
   ∀ x:ℝ, x₀ ≤ x → ∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog x)^B →
     ∀ χ:q00 d, χ.IsPrimitive →
       ‖q04 x χ‖ ≤ M*x*(realLog x)^(-A)
lemma qds {x M:ℝ} (hM:0 ≤ M) {d:ℕ} (hd:0 < d)
   (h:∀ χ:q00 d, χ.IsPrimitive → ‖q04 x χ‖ ≤ M) :
   q0k x d/(d.totient:ℝ) ≤ M:= by
 classical
 let:NeZero d:= ⟨by omega⟩
 have hphi:0 < (d.totient:ℝ):= by exact_mod_cast totient_pos.mpr hd
 have hcard:Fintype.card (q00 d) = d.totient:= by
   simpa only [Nat.card_eq_fintype_card] using
     DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
 apply (div_le_iff₀ hphi).mpr
 calc
   _ ≤ ∑ _χ ∈ (univF:Finset (q00 d)).filter
       DirichletCharacter.IsPrimitive, M:= by
     exact sum_le_sum (fun χ hχ => h χ (mem_filter.mp hχ).2)
   _ ≤ ∑ _χ:q00 d, M :=
     sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hM)
   _ = _:= by simp [hcard, mul_comm]
lemma qfi {x M:ℝ} (hM:0 ≤ M) (R:ℕ)
   (h:∀ d:ℕ, 0 < d → d ≤ R → ∀ χ:q00 d,
     χ.IsPrimitive → ‖q04 x χ‖ ≤ M) :
   (∑ d ∈ IccF 1 R, q0k x d/(d.totient:ℝ)) ≤ (R:ℝ)*M:= by
 calc
   _ ≤ ∑ _d ∈ IccF 1 R, M:= by
     apply sum_le_sum
     intro d hd
     obtain ⟨hd0, hdR⟩:= memIccF.mp hd
     exact qds hM (by omega) (h d (by omega) hdR)
   _ = _:= by simp
def q1f (x:ℝ):ℕ:= Nat.log 2 ⌊x⌋₊+1
lemma q8j:Monotone q1f:= by
 intro x y hxy
 exact add_le_add_rightN (Nat.log_mono_right (floor_mono hxy)) 1
lemma q5o {x:ℝ} (hx:1 ≤ x) :
   x < ((2^(q1f x):ℕ):ℝ) ∧ ((2^(q1f x):ℕ):ℝ) ≤ 2*x:= by
 have hf:0 < ⌊x⌋₊:= Nat.floor_pos.mpr hx
 have hlo:= Nat.lt_pow_succ_log_self (by norm_num:1 < 2) ⌊x⌋₊
 have hup:= Nat.pow_log_le_self 2 (by omega:⌊x⌋₊ ≠ 0)
 constructor
 · apply (lt_floor_add_one x).trans_le
   exact_mod_cast hlo
 · unfold q1f
   rw [pow_succ]
   push_cast
   have hh:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ x :=
     (by exact_mod_cast hup:((2^(Nat.log 2 ⌊x⌋₊):ℕ):ℝ) ≤ ⌊x⌋₊).trans
       (floor_le (by linarith))
   push_cast at hh
   nlinarith
lemma q38 {X:ℕ} (hX:2 ≤ X) :
   realLog (X+1:ℕ) ≤ 2*realLog (X:ℝ):= by
 have hx:(2:ℝ) ≤ X:= by exact_mod_cast hX
 calc
   _ ≤ realLog ((X:ℝ)^2):= log_le_log (by positivity) (by push_cast; nlinarith)
   _ = _:= by rw [log_powR]; ring
lemma q42 {X:ℕ} (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) :
   X+1 ≤ 2^(q1f (X+1:ℕ)) ∧
     (q1f (X+1:ℕ):ℝ) ≤ 6*realLog (X:ℝ):= by
 constructor
 · exact_mod_cast (q5o (show (1:ℝ) ≤ (X+1:ℕ) by exact_mod_cast (by omega:1 ≤ X+1))).1.le
 · rw [q1f, floor_natCast]
   push_cast
   have hn:= Real.natLog_le_logb (X+1) 2
   have hl2:(1:ℝ)/2 ≤ realLog 2:= by linarith [Real.log_two_gt_d9]
   have hd:realLog (X+1:ℕ)/realLog 2 ≤ 4*realLog (X:ℝ):= by
     apply (div_le_iff₀ (log_posR (by norm_num:(1:ℝ)<2))).mpr
     have h:= q38 hX
     nlinarith
   norm_num only [Real.logb, Nat.cast_ofNat] at hn
   linarith
lemma q9j {Q X T:ℕ} (hX:2 ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ)) :
   q0b Q X T ≤ 32*(X:ℝ)^(3/8:ℝ)*(realLog (X:ℝ))^2:= by
 let x:ℝ:= X
 let L:ℝ:= realLog x
 have hx1:1 ≤ x:= by dsimp [x]; exact_mod_cast (by omega:1 ≤ X)
 have hx:0 < x:= lt_of_lt_of_le zero_lt_one hx1
 have hL0:0 ≤ L:= by dsimp [L,x]; linarith
 have htX:(T:ℝ) ≤ x:= hT.trans (by
   simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx1
     (by norm_num:(1/16:ℝ) ≤ 1))
 have htL:realLog (T:ℝ) ≤ L:= q0f (by change (T:ℝ) ≤ (X:ℝ) at htX; exact_mod_cast htX)
 have hqL:realLog (Q:ℝ) ≤ L:= q0f hQX
 have hxxL:realLog (X+1:ℕ) ≤ 2*L:= q38 hX
 have hqroot:sqrtR Q ≤ 2*x^(1/4:ℝ):= by
   apply (sqrt_le_sqrt hQ).trans_eq
   rw [Real.sqrt_mul (by norm_num:(0:ℝ) ≤ 4), sqrt_eq_rpow,
     sqrt_eq_rpow, ←rpow_mul hx.le]
   norm_num
 have hK:sqrtR Q*(1+realLog Q) ≤ 4*x^(1/4:ℝ)*L:= by
   calc
     _ ≤ (2*x^(1/4:ℝ))*(2*L):= mul_le_mul hqroot (by dsimp [L,x] at *; linarith)
       (by have hh:=q10 Q; linarith) (by positivity)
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
     _ ≤ x^(3/8:ℝ)*L:= mul_le_mul (hT.trans he1) htL (q10 _) (by positivity)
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
 unfold q0b
 dsimp only
 change _ ≤ 32*x^(3/8:ℝ)*L^2
 nlinarith [mul_nonneg (rpow_nonneg hx.le (3/8:ℝ)) (sq_nonneg L)]
lemma qc0 {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   q1a Q ≤ 3*realLog (X:ℝ):= by
 unfold q1a
 rw [cast_pow,log_powR]
 have h:= q0f hQ
 norm_num only [Nat.cast_ofNat]
 linarith
lemma qd6 {Q X:ℕ} (hQ:Q ≤ X)
   (hL:1 ≤ realLog (X:ℝ)) :
   sqrtR (q1a Q) ≤ 2*realLog (X:ℝ):= by
 apply (sqrt_le_sqrt (qc0 hQ hL)).trans
 apply (Real.sqrt_le_left (by linarith)).mpr
 nlinarith
lemma qgt {x L a b c:ℝ} (hx:0 < x) (hL:0 < L)
   (h:L^a ≤ x^b):x^(1-b)*L^c ≤ x*L^(c-a):= by
 calc
   _ = (x^(1-b)*L^(c-a))*L^a:= by rw [mul_assoc,←rpow_add hL,sub_add_cancel]
   _ ≤ (x^(1-b)*L^(c-a))*x^b :=
     mulLeft_le h (by positivity)
   _ = _:= by rw [mul_right_comm,←rpow_add hx,sub_add_cancel,rpow_one]
lemma q2s {x L a b a' b' c:ℝ}
   (hx:1 ≤ x) (hL:1 ≤ L) (h:L^a ≤ x^b) (ha:a' ≤ a) (hb:b ≤ b') :
   x^(1-b')*L^c ≤ x*L^(c-a') :=
 qgt (lt_of_lt_of_le zero_lt_one hx) (lt_of_lt_of_le zero_lt_one hL)
   ((rpow_le_rpow_of_exponent_le hL ha).trans
     (h.trans (rpow_le_rpow_of_exponent_le hx hb)))
lemma q46 (a:ℝ) {s:ℝ} (hs:0 < s) :
   ∀ᶠ x:ℝ in atTop, (realLog x)^a ≤ x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR, abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith:0≤x) _),one_mul] using h
lemma q9y {Q X T R k:ℕ} {A:ℝ}
   (hA:0 < A) (hX:2 ≤ X) (hL:1 ≤ realLog (X:ℝ)) (hQX:Q ≤ X)
   (hQ:(Q:ℝ) ≤ 4*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hR:(realLog (X:ℝ))^(A+10) ≤ (R:ℝ))
   (hk:(k:ℝ) ≤ 6*realLog (X:ℝ))
   (hT:(T:ℝ) ≤ (X:ℝ)^(1/16:ℝ))
   (hTroot:(X:ℝ)^(1/32:ℝ) ≤ sqrtR (T+1:ℕ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ)) :
   q0g Q X T R k ≤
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
 have hsnonneg:= q29 Q X T
 have hHnonneg:= (q6d Q).le
 have hshort:= q9j hX hL hQX hQweak hT
 have hshortAbs:x^(7/8:ℝ)*L^2 ≤ x*L^(-A-3):= by
   convert q2s (c:=2) hx1 hL1 hpower
     (show A+5 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1/8 by norm_num) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hshortTotal:2*(Q:ℝ)*q0b Q X T ≤ 256*x*L^(-A-3):= by
   calc
     _ ≤ 2*(4*x^(1/2:ℝ))*(32*x^(3/8:ℝ)*L^2):= by gcongr
     _ = 256*(x^(7/8:ℝ)*L^2):= by rw [show (7/8:ℝ)=1/2+3/8 by norm_num, rpow_add hx]; ring
     _ ≤ _:= by nlinarith [hshortAbs]
 have hcoef:(k:ℝ)*((k:ℝ)+1)*realLog (X+1:ℕ) ≤ 84*L^3:= by
   calc
     _ ≤ (6*L)*(7*L)*(2*L):= by
       gcongr
       · dsimp [L,x] at *; linarith
       · exact q38 hX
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
   convert q2s (c:=1) hx1 hL1 hpower
     (show A+7 ≤ A+10 by linarith) (le_refl (1/32:ℝ)) using 1 <;> norm_num
   all_goals ring_nf
   all_goals simp
 have hb2:16*sqrtR (q1a Q)*x/sqrtR (T+1:ℕ) ≤
     32*x*L^(-A-6):= by
   calc
     _ ≤ 16*(2*L)*x/x^(1/32:ℝ):= by
       apply div_le_div₀ (by positivity) ?_ (rpow_pos_of_pos hx _) hTroot
       gcongr
       exact qd6 hQX hL
     _ = 32*(x^(31/32:ℝ)*L):= by
       rw [show (31/32:ℝ)=1-1/32 by norm_num,Real.rpow_sub hx,rpow_one]
       ring
     _ ≤ _:= by nlinarith [habs2]
 have hb3:4*(Q:ℝ)*q1a Q*sqrtR X ≤ 48*x*L^(-A-6):= by
   calc
     _ ≤ 4*(4*x^(1/2:ℝ)*L^(-A-10))*(3*L)*x^(1/2:ℝ):= by
       rw [sqrt_eq_rpow]
       gcongr
       exact qc0 hQX hL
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
     (4*x/(R:ℝ)+16*sqrtR (q1a Q)*x/sqrtR (T+1:ℕ)+
       4*(Q:ℝ)*q1a Q*sqrtR X) ≤ 7056*x*L^(-A-3):= by
   calc
     _ ≤ (84*L^3)*(84*x*L^(-A-6)):= by
       apply mul_le_mul hcoef (by linarith [hbracket]) (by positivity) (by positivity)
     _ = _:= by
       rw [show -A-3=(-A-6)+3 by ring,rpow_add hL0]
       norm_num
       ring
 unfold q0g
 change _ ≤ 8000*x*L^(-A-3)
 nlinarith [mul_pos hx (rpow_pos_of_pos hL0 (-A-3))]

end

section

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
lemma q78 {A:ℝ} (hA:0 < A) {X:ℕ}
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
 let k:ℕ:= q1f (X+1:ℕ)
 let r:ℕ:= q1f (L^B)
 let m:ℕ:= q1f y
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
 have hry:r ≤ m:= q8j hLy
 have hrbounds:= q5o hLB
 have hmbounds:= q5o hy1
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
 have hmk:m ≤ k:= q8j hymk
 have hkbounds:= q42 (show 2 ≤ X by omega) (show 1 ≤ realLog (X:ℝ) by linarith)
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
lemma q98 {A M:ℝ} (hA:0 < A) (hM:0 ≤ M)
   {X Q:ℕ} (hX:16 ≤ X) (hL:2 ≤ realLog (X:ℝ))
   (hpower:(realLog (X:ℝ))^(A+10) ≤ (X:ℝ)^(1/32:ℝ))
   (hQ:(Q:ℝ) ≤ 2*(X:ℝ)^(1/2:ℝ)*(realLog (X:ℝ))^(-A-10))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (X:ℝ))^(A+11) →
     ∀ χ:q00 d, χ.IsPrimitive →
       ‖q04 (X:ℝ) χ‖ ≤ M*(X:ℝ)*(realLog (X:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 Q,(q0l (X:ℝ) q:ℝ)) ≤
     (8*M+192024)*(X:ℝ)*(realLog (X:ℝ))^(-A):= by
 obtain ⟨T,k,r,n,hk,hcover,hPX,hP,hRlo,hRhi,hn,hkL,hT,hTroot⟩ :=
   q78 hA hX hL hpower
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
 have hH:(harmonic P:ℝ) ≤ 2*L:= qan hPX hL1
 have hH2:(harmonic P:ℝ)^2 ≤ 4*L^2:= by nlinarith [q3k P]
 have hsmallR:(∑ d∈IccF 1 R,q0k x d/(d.totient:ℝ)) ≤
     (R:ℝ)*(M*x*L^(-2*A-14)):= by
   apply qfi (by positivity)
   intro d hd hdR χ hχ
   apply hsmall d hd ?_ χ hχ
   calc
     (d:ℝ) ≤ R:= by exact_mod_cast hdR
     _ ≤ 2*L^(A+10):= hRhi
     _ ≤ L*L^(A+10):= mulRight_le hL (by positivity)
     _ = L^(A+11):= by rw [show A+11=1+(A+10) by ring,rpow_add hL0 1 (A+10),rpow_one]
 have hsmallTotal:(∑ d∈IccF 1 R,q0k x d/(d.totient:ℝ)) *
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
 have hhi:= q9y hA (show 2 ≤ X by omega) hL1 hPX
   hP hRlo hkL hT hTroot hpower
 have hhighTotal:((n:ℝ)*q0g P X T R k)*(harmonic P:ℝ)^2 ≤
     192000*x*L^(-A):= by
   calc
     _ ≤ ((6*L)*(8000*x*L^(-A-3)))*(4*L^2):= by
       apply mul_le_mul (mul_le_mul hn hhi (q9z _ _ _ _ _) (by positivity))
         hH2 (sq_nonneg _) (by positivity)
     _ = _:= by
       conv_rhs => rw [show -A=(-A-3)+1+2 by ring,rpow_add hL0,rpow_add hL0,
         rpow_one,Real.rpow_two]
       ring
 have hlog2:(Nat.log 2 X:ℝ) ≤ 6*L:= by
   have hmono:Nat.log 2 X ≤ q1f (X+1:ℕ):= by
     unfold q1f
     rw [floor_natCast]
     exact (Nat.log_mono_right (le_succN X)).trans (le_succN _)
   exact (by exact_mod_cast hmono:(Nat.log 2 X:ℝ) ≤ (q1f (X+1:ℕ):ℝ)).trans
     (q42 (show 2 ≤ X by omega) hL1).2
 have hlogP:realLog (P:ℝ) ≤ L:= q0f hPX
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
 have hfinite:= q3h X T k r n Q hk hQP
 apply hfinite.trans
 change ((∑ d∈IccF 1 R,q0k x d/(d.totient:ℝ))+
   (n:ℝ)*q0g P X T R k)*(harmonic P:ℝ)^2+
     (P:ℝ)*(Nat.log 2 X:ℝ)*realLog P ≤ (8*M+192024)*x*L^(-A)
 rw [add_mul]
 nlinarith [hsmallTotal,hhighTotal,hcost]
lemma q8m {A M x:ℝ} (hA:0 < A) (hM:0 ≤ M)
   (hx:0 ≤ x) (hX:16 ≤ ⌊x⌋₊) (hL:2 ≤ realLog (⌊x⌋₊:ℝ))
   (hpower:(realLog (⌊x⌋₊:ℝ))^(A+10) ≤ (⌊x⌋₊:ℝ)^(1/32:ℝ))
   (hsmall:∀ d:ℕ, 0 < d → (d:ℝ) ≤ (realLog (⌊x⌋₊:ℝ))^(A+11) →
     ∀ χ:q00 d, χ.IsPrimitive →
       ‖q04 (⌊x⌋₊:ℝ) χ‖ ≤ M*(⌊x⌋₊:ℝ)*(realLog (⌊x⌋₊:ℝ))^(-2*A-14)) :
   (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(q0l x q:ℝ)) ≤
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
     _ ≤ _:= q38 (by omega)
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
 have hnat:= q98 hA hM hX hL hpower hQ hsmall
 have hH:(harmonic Q:ℝ) ≤ 2*L:= qan hQX hL1
 have habs:L^2 ≤ (X:ℝ)*L^(-A):= by
   convert q2s (c:=2) hX1 hL1 hpower
     (show A+2 ≤ A+10 by linarith) (show (1/32:ℝ) ≤ 1 by norm_num) using 1 <;> norm_num
 have htotal:(∑ q∈IccF 1 Q,(q0l x q:ℝ)) ≤
     (8*M+192028)*(X:ℝ)*L^(-A):= by
   have hh:= q64 hx Q
   have hH2:(harmonic Q:ℝ)^2 ≤ 4*L^2:= by nlinarith [q3k Q]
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
lemma q53 (hs:qez):q5i:= by
 intro A hA
 obtain ⟨M,hM,x₀,hx₀,hSW⟩:= hs (2*A+14) (A+11) (by linarith) (by linarith)
 refine ⟨A+10,by linarith,(8*M+192028)*(2:ℝ)^A,by positivity,?_⟩
 have hf:Tendsto (fun x:ℝ => (⌊x⌋₊:ℝ)) atTop atTop :=
   tendsto_natCast_atTop_atTop.comp tendsto_nat_floor_atTop
 have he:∀ᶠ x:ℝ in atTop,
     (∑ q∈IccF 1 ⌊x^(1/2:ℝ)*(realLog x)^(-(A+10))⌋₊,(q0l x q:ℝ)) ≤
       ((8*M+192028)*(2:ℝ)^A)*x*(realLog x)^(-A):= by
   filter_upwards [eventually_ge_atTop (0:ℝ),
     tendsto_nat_floor_atTop.eventually (eventually_ge_atTop (16:ℕ)),
     (tendsto_log_atTop.comp hf).eventually_ge_atTop 2,
     hf.eventually_ge_atTop x₀,
     hf.eventually (q46 (A+10) (by norm_num:(0:ℝ)<1/32))]
     with x hx hX hL hxsw hp
   apply q8m hA hM.le hx hX hL hp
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
def q05 {q:ℕ} [NeZero q] (χ:q00 q):ℂ → ℂ :=
 if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction
def q1g {q:ℕ} [NeZero q]
   (χ:q00 q) (s:ℂ):ℂ :=
 -deriv (q05 χ) s/q05 χ s
lemma q6f {q:ℕ} [NeZero q]
   (χ:q00 q):Differentiable ℂ (q05 χ):= by
 unfold q05
 split_ifs with hχ
 · exact DirichletCharacter.differentiable_LFunctionTrivChar₁ q
 · exact differentiable_LFunction hχ
lemma q4m {q:ℕ} [NeZero q]
   (χ:q00 q) {s:ℂ} (hs:1 ≤ s.re) :
   q05 χ s ≠ 0:= by
 unfold q05
 split_ifs with hχ
 · rcases eq_or_ne s 1 with rfl | hs1
   · exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero q
   · rw [LFunctionTrivChar₁, update_of_ne hs1]
     refine mul_ne_zero (sub_ne_zero.mpr hs1) ?_
     exact DirichletCharacter.LFunction_ne_zero_of_one_le_re 1 (.inr hs1) hs
 · exact DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hs
lemma q5h {q:ℕ} [NeZero q]
   (χ:q00 q) {s:ℂ} (hs:q05 χ s ≠ 0) :
   AnalyticAt ℂ (q1g χ) s:= by
 have h:= (q6f χ).analyticAt s
 exact h.deriv.neg.div h hs
lemma q83 {q:ℕ} [NeZero q]
   (χ:q00 q) {s:ℂ} (hs:1 < s.re) :
   q1g χ s =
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
     (1:q00 q) (.inr hs1) hs.le
   simp only [q1g, q05, ↓reduceIte]
   rw [DirichletCharacter.deriv_LFunctionTrivChar₁_apply_of_ne_one q hs1,
     LFunctionTrivChar₁, update_of_ne hs1]
   change -((s-1)*deriv (charL (1:q00 q)) s +
     charL (1:q00 q) s) /
     ((s-1)*charL (1:q00 q) s) = _
   field_simp
   ring
 · simp [q1g, q05, hχ]

end

section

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
def q2o (A:ℝ → ℂ) (u:ℝ) (s:ℂ):ℂ :=
 ∫ t in Ioi u, A t*(t:ℂ)^(-(s+1))
lemma q4k {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   IntegrableOn (fun t => A t*(t:ℂ)^(-(s+1))) (Ioi u):= by
 have hp:(-(s+1)).re < -1:= by simp only [neg_re,add_re,one_re]; linarith
 have hi:= (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
 have hm:= (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
 refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 rw [norm_mul, norm_eq_absR, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
 exact mulRight_le (hbound t ht) (norm_nonneg _)
lemma qah {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u)
   (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖q2o A u s‖ ≤ D*u^(-s.re)/s.re:= by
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
lemma qeh {A:ℝ → ℂ} {u:ℝ} (hu:0 ≤ u) (s:ℂ) :
   q2o A u s = mellin ((Ioi u).indicator A) (-s):= by
 rw [mellin]
 simp_rw [←Set.indicator_smul]
 rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
 have he:Ioi u ∩ Ioi 0 = Ioi u:= Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
 rw [he]
 unfold q2o
 apply setIntegral_congr_fun measurableSet_Ioi
 intro t ht
 simp only [smul_eq_mul]
 rw [mul_comm]
 congr 2
 ring
lemma qgc {A:ℝ → ℂ} {u D:ℝ} (hu:0 < u) (hD:0 ≤ D)
   (hA:Measurable A) (hbound:∀ t, u < t → ‖A t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (q2o A u) s:= by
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
 have he:q2o A u = fun z => mellin B (-z):= funext (qeh hu.le)
 rw [he]
 exact hd.comp s differentiableAt_id.neg
open Finset
lemma qdr {f:ℕ → ℂ} {q:ℕ} (hq:0 < q)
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
lemma q8h {q:ℕ} [NeZero q] {χ:q00 q}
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
lemma qdm {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ ≠ 1) (N:ℕ):‖∑ n ∈ Icc 1 N, χ (n:ZMod q)‖ ≤ q+1:= by
 have hr:= qdr (NeZero.pos q)
   (f:= fun n => χ (n:ZMod q)) (by intro n; simp)
   (q8h hχ) (fun n => χ.norm_le_one _) (N+1)
 have he:∑ n ∈ range (N+1), χ (n:ZMod q) =
     χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q):= by
   rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
   simp
 rw [he] at hr
 calc
   _ = ‖(χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q))-χ 0‖:= by congr 1; ring
   _ ≤ ‖χ (0:ZMod q)+∑ n ∈ Icc 1 N, χ (n:ZMod q)‖+‖χ 0‖:= norm_sub_le _ _
   _ ≤ q+1:= add_le_add hr (χ.norm_le_one _)
def q07 (f:ℕ → ℂ) (c:ℂ) (t:ℝ):ℂ :=
 (∑ n ∈ Icc 1 ⌊t⌋₊, f n)-c*t
lemma q20 (f:ℕ → ℂ) (c:ℂ) :
   Measurable (q07 f c):= by
 exact ((measurable_of_countable (fun N:ℕ => ∑ n ∈ Icc 1 N, f n)).comp
   Nat.measurable_floor).sub (measurable_const.mul continuous_ofReal.measurable)
def q0m (f:ℕ → ℂ) (c:ℂ) (s:ℂ):ℂ :=
 c+s*q2o (q07 f c) 1 s
lemma q4n {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖q07 f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ (q0m f c) s:= by
 exact (differentiableAt_const c).add (differentiableAt_id.mul
   (qgc zero_lt_one hD (q20 f c) hb hs))
lemma q2r {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, ‖f n‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 < t → ‖q07 f c t‖ ≤ D) {s:ℂ} (hs:1 < s.re) :
   q0m f c s = LSeries f s-c/(s-1):= by
 have hO:(fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)):= by
   refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
   simp only [rpow_one, one_mul, norm_eq_absR]
   rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
   calc
     _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ):= sum_le_sum (fun n _ => hf n)
     _ ≤ |(n:ℝ)|:= by simp
 rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
 have hiA:= q4k zero_lt_one hD (q20 f c) hb
   (zero_lt_one.trans hs)
 have hi:= integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs:(-s).re < -1) zero_lt_one
 have he (t:ℝ) (ht:1 < t) :
     (∑ k ∈ Icc 1 ⌊t⌋₊, f k)*(t:ℂ)^(-(s+1)) =
     q07 f c t*(t:ℂ)^(-(s+1))+c*(t:ℂ)^(-s):= by
   have ht0:(t:ℂ) ≠ 0:= by exact_mod_cast (zero_lt_one.trans ht).ne'
   have ht1:(t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s):= by
     nth_rw 1 [←Complex.cpow_one (t:ℂ)]
     rw [←Complex.cpow_add _ _ ht0]
     congr 1
     ring
   dsimp [q07]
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
 dsimp [q0m,q2o]
 field_simp [hs0]
 ring
lemma qd7 {f:ℕ → ℂ} (hf:f 0 = 0) (N:ℕ) :
   ∑ k ∈ Icc 0 N, f k = ∑ k ∈ Icc 1 N, f k:= by
 rw [←Finset.insert_Icc_add_one_left_eq_Icc (zero_leN N)]
 simp [hf]
lemma qhl {f:ℕ → ℂ} (hf:f 0 = 0) {N:ℕ} (hN:1 ≤ N)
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
   rw [(hd t ⟨ht.1.le,ht.2⟩).deriv,qd7 hf]
   ring
 simp only [cast_one, ofReal_natCast, ofReal_one] at ha
 rw [hint] at ha
 simp only [one_cpow,one_mul,qd7 hf,Finset.Icc_self,sum_singleton] at ha
 conv_lhs => rw [←he,sum_insert (by simp)]
 simp only [cast_one,one_cpow,mul_one]
 simp_rw [mul_comm (f _) ((_:ℂ)^(-s))]
 rw [ha]
 ring
lemma q8i {N:ℝ} (hN:1 ≤ N) (s:ℂ) :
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
lemma qdz {f:ℕ → ℂ} {c:ℂ} {D:ℝ} (hf:f 0 = 0)
   (hD:0 ≤ D) (hb:∀ t, 1 < t → ‖q07 f c t‖ ≤ D)
   {N:ℕ} (hN:1 ≤ N) {s:ℂ} (hs:0 < s.re) :
   q0m f c s = (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) -
     q07 f c N*(N:ℂ)^(-s) +
     s*q2o (q07 f c) N s -
     c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hn0:(N:ℂ) ≠ 0:= by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hN).ne'
 have hi:= q4k zero_lt_one hD (q20 f c) hb hs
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
 have hiA:IntervalIntegrable (fun t:ℝ => q07 f c t*(t:ℂ)^(-(s+1))) volume 1 N :=
   (intervalIntegrable_iff_integrableOn_Ioc_of_le hNR).mpr (hi.mono_set Set.Ioc_subset_Ioi_self)
 have hint:(∫ t in (1:ℝ)..N, (∑ n ∈ Icc 1 ⌊t⌋₊, f n)*(t:ℂ)^(-(s+1))) =
     (∫ t in (1:ℝ)..N, q07 f c t*(t:ℂ)^(-(s+1))) +
       c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s):= by
   rw [←intervalIntegral.integral_const_mul, ←intervalIntegral.integral_add hiA (hip.const_mul c)]
   apply intervalIntegral.integral_congr
   intro t ht
   rw [Set.uIcc_of_le hNR] at ht
   dsimp [q07]
   rw [sub_mul,mul_assoc c,hp t ht]
   ring
 have hab:= qhl hf hN hs
 rw [hint, ←htail] at hab
 have hpow:(N:ℂ)*(N:ℂ)^(-s) = (N:ℂ)^(1-s):= by
   nth_rw 1 [←Complex.cpow_one (N:ℂ)]
   rw [←Complex.cpow_add _ _ hn0]
   congr 1
 have hc:= q8i hNR s
 simp only [ofReal_natCast] at hc
 dsimp [q0m,q2o]
 rw [hab]
 simp only [q07,floor_natCast,ofReal_natCast]
 rw [sub_mul,mul_assoc c,hpow,sub_eq_iff_eq_add.mp hc]
 ring
lemma qgk {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) {ε:ℝ} (hε:0 < ε)
   {s:ℂ} (hs:1-ε ≤ s.re) {N:ℕ} :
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
lemma qar {ε N:ℝ} (hε:0 < ε) (hN:1 ≤ N)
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
lemma qa4 {f:ℕ → ℂ} {c:ℂ} {D ε:ℝ}
   (hf0:f 0 = 0) (hf:∀ n, ‖f n‖ ≤ 1) (hc:‖c‖ ≤ 1) (hD:0 ≤ D)
   (hb:∀ t, 1 ≤ t → ‖q07 f c t‖ ≤ D)
   (hε:0 < ε) (hε1:ε ≤ 1/2) {N:ℕ} (hN:1 ≤ N) {s:ℂ}
   (hs:1-ε ≤ s.re) (hNs:D*(1+‖s‖) ≤ N) :
   ‖q0m f c s‖ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε))+2+1/ε)*(N:ℝ)^(2*ε):= by
 have hNR:(1:ℝ) ≤ N:= by exact_mod_cast hN
 have hNP:= zero_lt_one.trans_le hNR
 have hs0:0 < s.re:= by linarith
 have hhalf:1/2 ≤ s.re:= by linarith
 have htail:= qah hNP
   (fun t ht => hb t (hNR.trans ht.le)) hs0
 have hboundary:‖q07 f c N*(N:ℂ)^(-s)‖ ≤ D*(N:ℝ)^(-s.re):= by
   rw [norm_mul, ←ofReal_natCast N, norm_cpow_eq_rpow_re_of_pos hNP,neg_re]
   exact mulRight_le (hb _ hNR) (rpow_nonneg hNP.le _)
 have hsmall:‖q07 f c N*(N:ℂ)^(-s)‖ +
     ‖s*q2o (q07 f c) N s‖ ≤ 2*(N:ℝ)^ε:= by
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
   exact (mulRight_le hc (norm_nonneg _)).trans (by simpa using qar hε hNR hs)
 have hp:(N:ℝ)^ε ≤ (N:ℝ)^(2*ε):= rpow_le_rpow_of_exponent_le hNR (by linarith)
 rw [qdz hf0 hD (fun t ht => hb t ht.le) hN hs0]
 calc
   _ ≤ ‖∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)‖ +
       (‖q07 f c N*(N:ℂ)^(-s)‖ +
       ‖s*q2o (q07 f c) N s‖) +
       ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= by
     calc
       _ ≤ ‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-q07 f c N*(N:ℂ)^(-s) +
            s*q2o (q07 f c) N s‖ +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= norm_sub_le _ _
       _ ≤ (‖(∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s))-q07 f c N*(N:ℂ)^(-s)‖ +
            ‖s*q2o (q07 f c) N s‖) +
            ‖c*∫ t in (1:ℝ)..N, (t:ℂ)^(-s)‖:= add_le_add (norm_add_le _ _) le_rfl
       _ ≤ _:= by
         have htri:= norm_sub_le (∑ n ∈ Icc 1 N, f n*(n:ℂ)^(-s)) (q07 f c N*(N:ℂ)^(-s))
         linarith
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^ε+(N:ℝ)^ε/ε:= add_le_add (add_le_add (qgk (N:=N) hf hε hs) hsmall) hi
   _ ≤ ((∑' n:ℕ, (n:ℝ)^(-1-ε)))*(N:ℝ)^(2*ε) +
     2*(N:ℝ)^(2*ε)+(N:ℝ)^(2*ε)/ε:= by linarith [divRight_le hp hε.le]
   _ = _:= by ring
lemma q1z {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖q07 f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖q0m f c s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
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
 have hcut:= qa4 hf0 hf hc hD hb hε hε1 hN hs
   (show D*(1+‖s‖) ≤ (N:ℝ) from (by dsimp [B] at hBN; nlinarith [norm_nonneg s]))
 calc
   _ ≤ K₀*(N:ℝ)^(2*ε):= hcut
   _ ≤ K₀*(2*B)^(2*ε):= mulLeft_le
     (rpow_le_rpow N.cast_nonneg hN2 (by positivity)) hK₀.le
   _ = _:= by rw [mul_rpow (by norm_num) (by linarith:0 ≤ B)]; ring
def q0j (f:ℕ → ℂ) (n:ℕ):ℂ:= if n = 0 then 0 else f n
lemma q2v (f:ℕ → ℂ):q0j f 0 = 0:= by simp [q0j]
lemma q11 {f:ℕ → ℂ} (hf:∀ n, ‖f n‖ ≤ 1) (n:ℕ) :
   ‖q0j f n‖ ≤ 1:= by
 by_cases hn:n=0 <;> simp [q0j,hn,hf]
lemma q5s (f:ℕ → ℂ) (N:ℕ) :
   ∑ n ∈ Icc 1 N, q0j f n = ∑ n ∈ Icc 1 N, f n:= by
 apply sum_congr rfl
 intro n hn
 simp [q0j,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]
lemma q3r (f:ℕ → ℂ) (s:ℂ) :
   LSeries (q0j f) s = LSeries f s:= by
 apply LSeries_congr
 intro n hn
 simp [q0j,hn]
lemma q2z {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ ≠ 1) (t:ℝ) :
   ‖q07 (q0j (fun n => χ (n:ZMod q))) 0 t‖ ≤ q+1:= by
 simpa [q07,q5s] using qdm hχ ⌊t⌋₊
lemma q3d {t:ℝ} (ht:1 ≤ t) :
   ‖q07 (q0j (fun _ => 1)) 1 t‖ ≤ 1:= by
 simp only [q07,q5s,sum_const,nsmul_eq_mul,
   mul_one,Nat.card_Icc,add_sub_cancelN,one_mul]
 rw [←ofReal_natCast,←ofReal_sub,norm_real,norm_eq_absR]
 have ht0:= (show (0:ℝ) ≤ t by linarith)
 rw [abs_of_nonpos (sub_nonpos.mpr (floor_le ht0))]
 have:= lt_floor_add_one t
 linarith
lemma q2k {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:0 < s.re) :
   q0m (q0j (fun n => χ (n:ZMod q))) 0 s = χ.LFunction s:= by
 let f:= q0j (fun n => χ (n:ZMod q))
 have hfrac:AnalyticOnNhd ℂ (q0m f 0) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro s hs
   exact (q4n (by positivity:(0:ℝ) ≤ q+1)
     (fun t _ => q2z hχ t) hs).differentiableWithinAt
 have hL:AnalyticOnNhd ℂ χ.LFunction {s:ℂ | 0 < s.re} :=
   fun s _ => (differentiable_LFunction hχ).analyticAt s
 have he:q0m f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   rw [q2r (q11 (fun n => χ.norm_le_one _))
     (by positivity:(0:ℝ) ≤ q+1) (fun t _ => q2z hχ t) hz]
   simp only [zero_div,sub_zero]
   rw [q3r,DirichletCharacter.LFunction_eq_LSeries χ hz]
 exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs
lemma q93 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q), χ ≠ 1 →
     ∀ s:ℂ, 1-ε ≤ s.re →
     ‖χ.LFunction s‖ ≤ K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= q1z hε hε1
 refine ⟨K,hK,fun q _ χ hχ s hs => ?_⟩
 have he:= h _ 0 (q+1) (q2v _) (q11 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => q2z hχ t) s hs
 rw [q2k hχ (by linarith)] at he
 convert he using 1
 congr 3
 ring
lemma q2t {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 0 < K ∧ ∀ (f:ℕ → ℂ) (c:ℂ) (D:ℝ),
     f 0 = 0 → (∀ n, ‖f n‖ ≤ 1) → ‖c‖ ≤ 1 → 0 ≤ D →
     (∀ t, 1 ≤ t → ‖q07 f c t‖ ≤ D) →
     ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖deriv (q0m f c) s‖ ≤ K*((D+1)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= q1z hε hε1
 refine ⟨K*2^(2*ε)/(ε/2),by positivity,?_⟩
 intro f c D hf0 hf hc hD hb s hs
 have hε2:0 < ε/2:= by positivity
 have hre (z:ℂ) (hz:dist z s ≤ ε/2):1-ε ≤ z.re:= by
   have hd:= re_le_norm (s-z)
   rw [sub_re,←dist_eq_norm,dist_comm] at hd
   linarith
 have hd:DiffContOnCl ℂ (q0m f c) (ball s (ε/2)):= by
   apply DifferentiableOn.diffContOnCl
   rw [closure_ball _ hε2.ne']
   intro z hz
   exact (q4n hD (fun t ht => hb t ht.le) (by
     have:= hre z (mem_closedBall.mp hz)
     linarith)).differentiableWithinAt
 have hbnd (z:ℂ) (hz:z ∈ Metric.sphere s (ε/2)) :
     ‖q0m f c z‖ ≤ K*2^(2*ε)*((D+1)*(‖s‖+2))^(2*ε):= by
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

end

section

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
lemma qbn {a:ℕ → ℝ} {M r z:ℝ}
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
lemma q7g {a:ℕ → ℝ} {R M r z:ℝ} {N:ℕ}
   (hr:0 < r) (hz:1 < z) (hzr:z < r)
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
 have htail':= qbn hr (zero_lt_one.trans hz).le hzr hb N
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
def q0e (H:ℂ → ℂ) (n:ℕ):ℝ :=
 (((-1:ℂ)^n)*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2).re
lemma qb3 {H:ℂ → ℂ} {r z:ℝ}
   (hf:DifferentiableOn ℂ H (ball 2 r)) (hz:|z| < r) :
   HasSum (fun n => q0e H n*z^n) (H ((2-z:ℝ):ℂ)).re:= by
 have hmem:((2-z:ℝ):ℂ) ∈ ball (2:ℂ) r:= by
   rw [Metric.mem_ball,dist_eq_norm]
   have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
   simpa [he,norm_real,norm_eq_absR] using hz
 have hs:= (Complex.hasSum_taylorSeries_on_ball hf hmem).map Complex.reCLM Complex.continuous_re
 change HasSum (fun n => ((n.factorial:ℂ)⁻¹ *
   ((((2-z:ℝ):ℂ)-2)^n*iteratedDeriv n H 2)).re) (H ((2-z:ℝ):ℂ)).re at hs
 convert hs using 1
 funext n
 dsimp [q0e]
 have he:((2-z:ℝ):ℂ)-(2:ℂ) = -(z:ℂ):= by push_cast; ring
 rw [he, show (-(z:ℂ))^n = (-1:ℂ)^n*(z:ℂ)^n by rw [←mul_pow]; congr 1; ring]
 have hmul:(n.factorial:ℂ)⁻¹*((-1:ℂ)^n*(z:ℂ)^n*iteratedDeriv n H 2) =
     ((-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2)*(z:ℂ)^n:= by ring
 rw [hmul]
 simp only [←Complex.ofReal_pow,mul_re,ofReal_re,ofReal_im,
   mul_zero,sub_zero]
lemma q8b {H:ℂ → ℂ} {r M:ℝ} (hr:0 < r)
   (hf:DiffContOnCl ℂ H (ball 2 r))
   (hb:∀ s ∈ Metric.sphere 2 r, ‖H s‖ ≤ M) (n:ℕ) :
   |q0e H n| ≤ M/r^n:= by
 have hder:= Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hf hb
 have hfact:(n.factorial:ℝ) ≠ 0:= by positivity
 calc
   _ ≤ ‖(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n H 2‖:= Complex.abs_re_le_norm _
   _ = (n.factorial:ℝ)⁻¹*‖iteratedDeriv n H 2‖:= by simp [norm_pow]
   _ ≤ (n.factorial:ℝ)⁻¹*((n.factorial:ℝ)*M/r^n):= by gcongr
   _ = _:= by field_simp
lemma qcg (R:ℝ) (n:ℕ) :
   q0e (fun s:ℂ => (R:ℂ)/(s-1)) n = R:= by
 unfold q0e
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
lemma qd5 {F G:ℂ → ℂ} (hF:AnalyticAt ℂ F 2)
   (hG:AnalyticAt ℂ G 2) (n:ℕ) :
   q0e (fun s => F s-G s) n = q0e F n-q0e G n:= by
 unfold q0e
 have hd:= iteratedDeriv_sub (n:=n) hF.contDiffAt hG.contDiffAt
 change iteratedDeriv n (fun s => F s-G s) 2 = _ at hd
 rw [hd,mul_sub,sub_re]
open scoped ComplexOrder in
lemma q62 {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) (n:ℕ) :
   0 ≤ q0e (LSeries a) n:= by
 have h:= LSeries.iteratedDeriv_alternating ha hc n
 have hf:(0:ℝ) ≤ (n.factorial:ℝ)⁻¹:= by positivity
 have hr:= (Complex.nonneg_iff.mp h).1
 unfold q0e
 have he:(-1:ℂ)^n*(n.factorial:ℂ)⁻¹*iteratedDeriv n (LSeries a) 2 =
     (n.factorial:ℂ)⁻¹*((-1:ℂ)^n*iteratedDeriv n (LSeries a) 2):= by ring
 rw [he]
 simpa using mul_nonneg hf hr
open scoped ComplexOrder in
lemma qcl {a:ℕ → ℂ} (ha:∀ n, 0 ≤ a n)
   (ha1:1 ≤ a 1) (hc:LSeries.abscissaOfAbsConv a < (2:ℝ)) :
   1 ≤ (LSeries a 2).re:= by
 have hs:LSeriesSummable a 2:= LSeriesSummable_of_abscissaOfAbsConv_lt_re (by simpa using hc)
 have hl:= hs.le_tsum 1 (fun n _ => LSeries.term_nonneg (ha n) 2)
 have hterm:LSeries.term a 2 1 = a 1:= by simp
 rw [hterm] at hl
 exact (Complex.le_def.mp (ha1.trans hl)).1
open scoped ComplexOrder in
lemma q63 {H:ℂ → ℂ} {a:ℕ → ℂ} {R:ℝ}
   (ha:∀ n, 0 ≤ a n) (ha1:1 ≤ a 1)
   (hc:LSeries.abscissaOfAbsConv a < (2:ℝ))
   (he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-(R:ℂ)/(s-1)) :
   1-R ≤ (H 2).re ∧ ∀ n, -R ≤ q0e H n:= by
 have hL:AnalyticAt ℂ (LSeries a) 2:= LSeries_analyticOnNhd a 2 (by simpa using hc)
 have hP:AnalyticAt ℂ (fun s:ℂ => (R:ℂ)/(s-1)) 2 :=
   analyticAt_const.div (analyticAt_id.sub analyticAt_const) (by norm_num)
 constructor
 · rw [he.self_of_nhds]
   have h:= qcl ha ha1 hc
   simp only [show (2:ℂ)-1=1 by norm_num,div_one,sub_re,ofReal_re]
   linarith
 · intro n
   unfold q0e
   rw [he.iteratedDeriv_eq]
   change -R ≤ q0e (fun s => LSeries a s-(R:ℂ)/(s-1)) n
   rw [qd5 hL hP,qcg]
   linarith [q62 ha hc n]
lemma qfd {a:ℕ → ℝ} {R A Q z ε:ℝ}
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
 have hres:= q7g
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
def q0q:ℂ → ℂ :=
 q0m (q0j (fun _ => 1)) 1
lemma q43 {s:ℂ} (hs:0 < s.re) :
   DifferentiableAt ℂ q0q s :=
 q4n zero_le_one (fun _ ht => q3d ht.le) hs
lemma q92 {s:ℂ} (hs:1 < s.re) :
   q0q s = riemannZeta s-1/(s-1):= by
 rw [q0q,q2r (q11 (by simp))
   zero_le_one (fun _ ht => q3d ht.le) hs,q3r]
 rw [show (fun _:ℕ => (1:ℂ)) = 1 from rfl,LSeries_one_eq_riemannZeta hs]
lemma q9q {s:ℂ} (hs:0 < s.re) :
   LFunctionTrivChar₁ 1 s = (s-1)*q0q s+1:= by
 have hF:AnalyticOnNhd ℂ (LFunctionTrivChar₁ 1) {s:ℂ | 0 < s.re} :=
   fun z _ => (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).analyticAt z
 have hG:AnalyticOnNhd ℂ (fun s:ℂ => (s-1)*q0q s+1) {s:ℂ | 0 < s.re}:= by
   apply DifferentiableOn.analyticOnNhd ?_ (continuous_re.isOpen_preimage _ isOpen_Ioi)
   intro z hz
   exact (((differentiableAt_id.sub_const 1).mul (q43 hz)).add_const 1).differentiableWithinAt
 have he:LFunctionTrivChar₁ 1 =ᶠ[𝓝 (2:ℂ)]
     fun s:ℂ => (s-1)*q0q s+1:= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ) < (2:ℂ).re))] with z hz
   have hz1:z ≠ 1:= by intro h; simp [h] at hz
   rw [LFunctionTrivChar₁,update_of_ne hz1,
     LFunctionTrivChar,LFunction_modOne_eq,
     q92 hz]
   field_simp
   ring
 exact hF.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt 0).isPreconnected
   (show (2:ℂ) ∈ {s:ℂ | 0 < s.re} by norm_num) he hs
lemma qaa {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   q0q s = riemannZeta s-1/(s-1):= by
 have h:= q9q hs
 rw [LFunctionTrivChar₁,update_of_ne hs1,
   LFunctionTrivChar,LFunction_modOne_eq] at h
 have hn:s-1 ≠ 0:= sub_ne_zero.mpr hs1
 apply (mul_left_cancel₀ hn)
 rw [mul_sub,mul_div_cancel₀ _ hn]
 linear_combination -h
lemma q4w {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hb:∀ t, 1 < t → ‖q07 f c t‖ ≤ D) {s:ℂ} (hs:0 < s.re) :
   ‖q0m f c s‖ ≤ ‖c‖+‖s‖*D/s.re:= by
 have h:= qah zero_lt_one hb hs
 simp only [Real.one_rpow,mul_one] at h
 calc
   _ ≤ ‖c‖+‖s*q2o (q07 f c) 1 s‖:= norm_add_le _ _
   _ ≤ ‖c‖+‖s‖*(D/s.re):= by rw [norm_mul]; gcongr
   _ = _:= by ring
lemma q3s {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   (1/4:ℝ) ≤ s.re ∧ ‖s‖ ≤ 4:= by
 have hd:= mem_closedBall.mp hs
 have hr:= re_le_norm ((2:ℂ)-s)
 rw [sub_re,←dist_eq_norm,dist_comm] at hr
 have hn:‖s‖ ≤ dist s 2+‖(2:ℂ)‖:= by simpa [dist_eq_norm] using norm_add_le (s-2) (2:ℂ)
 norm_num at hr hn
 constructor <;> linarith
lemma q3m {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖q0q s‖ ≤ 17:= by
 obtain ⟨hre,hnorm⟩:= q3s hs
 have hp:0 < s.re:= by linarith
 have h:= q4w (fun _ ht => q3d ht.le) hp
 change ‖q0q s‖ ≤ _ at h
 norm_num at h
 have hq:‖s‖/s.re ≤ 16:= (div_le_iff₀ hp).mpr (by linarith)
 linarith
lemma q3g {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ ≠ 1) {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s‖ ≤ 16*((q:ℝ)+1):= by
 obtain ⟨hre,hnorm⟩:= q3s hs
 have hp:0 < s.re:= by linarith
 have hb:= q4w (fun t _ => q2z hχ t) hp
 rw [q2k hχ hp] at hb
 simp only [norm_zero,zero_add] at hb
 apply hb.trans
 apply (div_le_iff₀ hp).mpr
 nlinarith [cast_nonneg (α:=ℝ) q]
def q12 (P:ℂ → ℂ) (s:ℂ):ℂ :=
 q0q s*P s+dslope P 1 s
lemma q7f {P:ℂ → ℂ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re}) :
   DifferentiableOn ℂ (q12 P) {s:ℂ | 0 < s.re}:= by
 have hs:{s:ℂ | 0 < s.re} ∈ 𝓝 (1:ℂ) :=
   (continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds (by norm_num)
 have hd:= (Complex.differentiableOn_dslope hs).mpr hP
 have hz:DifferentiableOn ℂ q0q {s:ℂ | 0 < s.re} :=
   fun s hs => (q43 hs).differentiableWithinAt
 exact (hz.mul hP).add hd
lemma q4x {P:ℂ → ℂ} {s:ℂ} (hs:0 < s.re) (hs1:s ≠ 1) :
   q12 P s = riemannZeta s*P s-P 1/(s-1):= by
 rw [q12,qaa hs hs1,dslope_of_ne P hs1,slope_def_field]
 ring
lemma q85 {P:ℂ → ℂ} {B:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0 < s.re})
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖ ≤ B) :
   DiffContOnCl ℂ (q12 P) (ball 2 (3/2:ℝ)) ∧
     ∀ s ∈ closedBall (2:ℂ) (3/2:ℝ), ‖q12 P s‖ ≤ 21*B:= by
 have hsRe (s:ℂ) (hs:s ∈ closedBall 2 (7/4:ℝ)):0 < s.re:= by
   have:= (q3s hs).1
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
   exact (q7f hP).mono
     (fun z hz => hsRe z (closedBall_subset_closedBall (by norm_num) hz))
 · intro s hs
   have hs':= closedBall_subset_closedBall (by norm_num:(3/2:ℝ) ≤ 7/4) hs
   calc
     _ ≤ ‖q0q s*P s‖+‖dslope P 1 s‖:= norm_add_le _ _
     _ ≤ 17*B+4*B:= by rw [norm_mul]; gcongr; exact q3m hs'; exact hb s hs'; exact hdslope s hs
     _ = _:= by ring
open Complex Finset ArithmeticFunction
open scoped ComplexOrder
def q0r (p:ℕ) (f g:ArithmeticFunction ℂ):Prop :=
 ∀ k:ℕ, f (p^k) = g (p^k)
lemma q0r.refl (p:ℕ) (f:ArithmeticFunction ℂ):q0r p f f:= fun _ => rfl
lemma q0r.mul {p:ℕ} (hp:p.Prime) {f f' g g':ArithmeticFunction ℂ}
   (hf:q0r p f f') (hg:q0r p g g'):q0r p (f*g) (f'*g'):= by
 intro k
 simp only [mul_apply]
 apply sum_congr rfl
 intro x hx
 obtain ⟨i,hi,hxi⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.fst_mem_divisors_of_mem_antidiagonal hx)).1
 obtain ⟨j,hj,hxj⟩:= (Nat.dvd_prime_pow hp).mp (mem_divisors.mp
   (Nat.snd_mem_divisors_of_mem_antidiagonal hx)).1
 rw [hxi,hxj,hf,hg]
lemma qcx {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (arithZeta:ArithmeticFunction ℂ) (p^k) = 1:= by
 simp [hp.ne_zero]
lemma qea {p:ℕ} (hp:p.Prime) (k:ℕ) :
   (1:ArithmeticFunction ℂ) (p^k) = (0:ℂ)^k:= by
 cases k with
 | zero => simp
 | succ k =>
   have hn:p^(k+1) ≠ 1:= by
     have h:1 < p^(k+1):= one_lt_pow₀ hp.one_lt (by omega)
     omega
   simp [hp.ne_one]
lemma q2b {q p:ℕ} (χ:q00 q) (hp:p.Prime) (k:ℕ) :
   toArithmeticFunction (χ ·) (p^k) = χ (p:ZMod q)^k:= by
 simp [toArithmeticFunction,hp.ne_zero]
lemma q39 {f g:ArithmeticFunction ℂ}
   (hf:∀ n, 0 ≤ f n) (hg:∀ n, 0 ≤ g n) (n:ℕ):0 ≤ (f*g) n:= by
 rw [mul_apply]
 exact sum_nonneg (fun x _ => mul_nonneg (hf x.1) (hg x.2))
def q17 {q r:ℕ}
   (χ:q00 q) (ψ:q00 r):ArithmeticFunction ℂ :=
 arithZeta*toArithmeticFunction (χ ·)*toArithmeticFunction (ψ ·) *
   (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))
lemma q44 {q r:ℕ}
   (χ:q00 q) (ψ:q00 r) :
   (q17 χ ψ).IsMultiplicative:= by
 exact ((isMultiplicative_zeta.natCast.mul (isMultiplicative_toArithmeticFunction χ)).mul
   (isMultiplicative_toArithmeticFunction ψ)).mul
   ((isMultiplicative_toArithmeticFunction χ).pmul (isMultiplicative_toArithmeticFunction ψ))
lemma qad {q r:ℕ}
   (χ:q00 q) (ψ:q00 r) :
   q17 χ ψ = q17 ψ χ:= by
 unfold q17
 rw [ArithmeticFunction.pmul_comm]
 ring
lemma qae {q r p:ℕ}
   (χ:q00 q) (ψ:q00 r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 0) :
   q0r p (q17 χ ψ) ψ.zetaMul:= by
 have hf:q0r p (toArithmeticFunction (χ ·)) 1:= by
   intro k
   rw [q2b χ hp, hχ,qea hp]
 have hh:q0r p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·))) 1:= by
   intro k
   rw [pmul_apply,q2b χ hp,q2b ψ hp,
     hχ,←mul_pow,zero_mul,qea hp]
 have h:= ((q0r.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (q0r.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 simpa only [mul_one,q17,zetaMul] using h
lemma qby {q r p:ℕ}
   (χ:q00 q) (ψ:q00 r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = 1) :
   q0r p (q17 χ ψ) (ψ.zetaMul*ψ.zetaMul):= by
 have hf:q0r p (toArithmeticFunction (χ ·)) arithZeta:= by
   intro k
   rw [q2b χ hp,hχ,one_pow,qcx hp]
 have hh:q0r p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     (toArithmeticFunction (ψ ·)):= by
   intro k
   rw [pmul_apply,q2b χ hp,hχ,one_pow,one_mul]
 have h:= ((q0r.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp hf).mul hp
   (q0r.refl p (toArithmeticFunction (ψ ·))) |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*arithZeta*
     toArithmeticFunction (ψ ·)*toArithmeticFunction (ψ ·) = ψ.zetaMul*ψ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,q17] using h
lemma qdj {q r p:ℕ}
   (χ:q00 q) (ψ:q00 r) (hp:p.Prime)
   (hχ:χ (p:ZMod q) = -1) (hψ:ψ (p:ZMod r) = -1) :
   q0r p (q17 χ ψ) (χ.zetaMul*χ.zetaMul):= by
 have hg:q0r p (toArithmeticFunction (ψ ·)) (toArithmeticFunction (χ ·)):= by
   intro k
   rw [q2b ψ hp,q2b χ hp,hχ,hψ]
 have hh:q0r p ((toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)))
     arithZeta:= by
   intro k
   rw [pmul_apply,q2b χ hp,q2b ψ hp,
     hχ,hψ,←mul_pow,neg_mul_neg,one_mul,one_pow,qcx hp]
 have h:= ((q0r.refl p (arithZeta:ArithmeticFunction ℂ)).mul hp
   (q0r.refl p (toArithmeticFunction (χ ·)))).mul hp hg |>.mul hp hh
 have he:(arithZeta:ArithmeticFunction ℂ)*toArithmeticFunction (χ ·)*
     toArithmeticFunction (χ ·)*arithZeta = χ.zetaMul*χ.zetaMul:= by
   unfold zetaMul
   ring
 simpa only [he,q17] using h
lemma qed {q r:ℕ} {χ:q00 q}
   {ψ:q00 r} (hχ:χ^2=1) (hψ:ψ^2=1) (n:ℕ) :
   0 ≤ q17 χ ψ n:= by
 have hp (p:ℕ) (hp:p.Prime) (k:ℕ):0 ≤ q17 χ ψ (p^k):= by
   rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ (p:ZMod q) with h0|h1|hm
   · rw [qae χ ψ hp h0 k]
     exact zetaMul_nonneg hψ _
   · rw [qby χ ψ hp h1 k]
     exact q39 (zetaMul_nonneg hψ)
       (zetaMul_nonneg hψ) _
   · rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hψ (p:ZMod r) with h0|h1|hm'
     · rw [qad χ ψ,qae ψ χ hp h0 k]
       exact zetaMul_nonneg hχ _
     · rw [qad χ ψ,qby ψ χ hp h1 k]
       exact q39 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
     · rw [qdj χ ψ hp hm hm' k]
       exact q39 (zetaMul_nonneg hχ)
         (zetaMul_nonneg hχ) _
 rcases eq_or_ne n 0 with rfl|hn
 · simp
 · simpa only [(q44 χ ψ).multiplicative_factorization _ hn,
     Finsupp.prod, Nat.support_factorization] using
     prod_nonneg (fun p hp' => hp p (prime_of_mem_primeFactors hp') _)

end

section

section
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma qhq {q:ℕ} {χ:q00 q} (hχ:χ^2=1)
   (a:ZMod q):(χ a).im = 0:= by
 rcases MulChar.isQuadratic_iff_sq_eq_one.mpr hχ a with h|h|h <;> simp [h]
lemma qd0 {f:ℕ → ℂ} {c:ℂ} {D:ℝ}
   (hf:∀ n, (f n).im=0) (hc:c.im=0) (hD:0 ≤ D)
   (hb:∀ t, 1<t → ‖q07 f c t‖ ≤ D) {x:ℝ} (hx:0<x) :
   (q0m f c x).im=0:= by
 have hi:= q4k zero_lt_one hD (q20 f c) hb
   (show 0<(x:ℂ).re from hx)
 have he:(q2o (q07 f c) 1 x).im=0:= by
   unfold q2o
   change RCLike.im (∫ t in Ioi (1:ℝ), q07 f c t*(t:ℂ)^(-((x:ℂ)+1)))=0
   rw [←integral_im hi]
   apply integral_eq_zero_of_ae
   filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
   have hp:((t:ℂ)^(-((x:ℂ)+1))).im=0:= by
     rw [show -((x:ℂ)+1)= (-(x+1):ℝ) by push_cast; rfl,
       ←Complex.ofReal_cpow (by exact (zero_lt_one.trans ht).le:0≤t)]
     rfl
   change (q07 f c t*(t:ℂ)^(-((x:ℂ)+1))).im=0
   rw [mul_im,hp,mul_zero,zero_add]
   have hz:(q07 f c t).im=0:= by simp [q07,mul_im,hc,hf]
   rw [hz,zero_mul]
 simp [q0m,mul_im,hc,he]
lemma q2e {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ≠1) (hχ2:χ^2=1) {x:ℝ} (hx:0<x):(χ.LFunction x).im=0:= by
 rw [←q2k hχ hx]
 apply qd0 _ (by simp) (by positivity:(0:ℝ)≤q+1)
   (fun t _ => q2z hχ t) hx
 intro n
 simp only [q0j]
 split_ifs <;> simp [qhq hχ2]
lemma q2c {q:ℕ} [NeZero q] (χ:q00 q)
   {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s:= by
 apply (LSeriesSummable_congr _ (fun h => (χ.apply_eq_toArithmeticFunction_apply h).symm)).mpr
 exact ZMod.LSeriesSummable_of_one_lt_re χ hs
lemma q5j {q:ℕ} [NeZero q] (χ:q00 q)
   {s:ℂ} (hs:1<s.re) :
   LSeries (toArithmeticFunction (fun n:ℕ => χ (n:ZMod q))) s = χ.LFunction s:= by
 rw [χ.LFunction_eq_LSeries hs]
 exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm
lemma q5k {s:ℂ} (hs:1<s.re) :
   LSeries (arithZeta:ArithmeticFunction ℂ) s=riemannZeta s:= by
 rw [←LSeries_one_eq_riemannZeta hs]
 apply LSeries_congr
 intro n hn
 simp [hn]
lemma q9m {q:ℕ} [NeZero q] (χ:q00 q)
   {s:ℂ} (hs:1<s.re):LSeries χ.zetaMul s=riemannZeta s*χ.LFunction s:= by
 have hz:LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
   apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
   intro n hn
   simp [hn]
 rw [zetaMul,LSeries_mul' hz
   (q2c χ hs),q5j χ hs,q5k hs]
open scoped ComplexOrder in
lemma q6i {q:ℕ} [NeZero q]
   {χ:q00 q} (hχ2:χ^2=1) {x:ℝ} (hx:1<x) :
   0<(χ.LFunction x).re:= by
 have hp:= LSeries.positive (zetaMul_nonneg hχ2)
   (χ.isMultiplicative_zetaMul.map_one ▸ zero_lt_one)
   (lt_of_le_of_lt (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => χ.LSeriesSummable_zetaMul hs)) (show (1:EReal)<x by exact_mod_cast hx))
 rw [q9m χ hx] at hp
 have hr:= (Complex.pos_iff.mp hp).1
 rw [mul_re,riemannZeta_im_eq_zero_of_one_lt hx,zero_mul,sub_zero] at hr
 exact (mul_pos_iff.mp hr).resolve_right (fun h => (riemannZeta_re_pos_of_one_lt hx).not_ge h.1.le) |>.2
lemma qa2 {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ≠1) (hχ2:χ^2=1):0<(χ.LFunction 1).re:= by
 have hc:Continuous (fun x:ℝ => (χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 have hn:0≤(χ.LFunction 1).re:= by
   apply ge_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds :
     Tendsto (fun x:ℝ => (χ.LFunction x).re) (𝓝[>] 1) (𝓝 ((χ.LFunction 1).re)))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact (q6i hχ2 hx).le
 refine lt_of_le_of_ne hn ?_
 intro he
 apply LFunction_apply_one_ne_zero hχ
 apply Complex.ext
 · simpa using he.symm
 · simpa using q2e hχ hχ2 (x:=1) zero_lt_one
lemma q61 {q:ℕ} [NeZero q]
   {χ:q00 q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β:ℝ} (hβ:0<β) (hβ1:β≤1)
   (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0):0<(χ.LFunction β).re:= by
 by_contra! hn
 have hc:Continuous (fun x:ℝ => (χ.LFunction x).re) :=
   Complex.continuous_re.comp ((differentiable_LFunction hχ).continuous.comp
     continuous_ofReal)
 obtain ⟨x,hx,hxe⟩:= intermediate_value_Icc hβ1 hc.continuousOn
   (show (0:ℝ) ∈ Set.Icc ((χ.LFunction β).re) ((χ.LFunction 1).re) from
     ⟨hn,(qa2 hχ hχ2).le⟩)
 apply hz x hx
 apply Complex.ext
 · simpa using hxe
 · simpa using q2e hχ hχ2 (hβ.trans_le hx.1)
end
section
open Complex Finset ArithmeticFunction
def q14 {q r:ℕ} (χ:q00 q)
   (ψ:q00 r):q00 (q*r) :=
 χ.changeLevel (dvd_mul_right q r)*ψ.changeLevel (dvd_mul_left r q)
lemma qeg {q m:ℕ} (χ:q00 q) (hqm:q∣m)
   {n:ℕ} (hn:n.Coprime m) :
   χ.changeLevel hqm (n:ZMod m)=χ (n:ZMod q):= by
 have h:= χ.changeLevel_eq_cast_of_dvd hqm (ZMod.unitOfCoprime n hn)
 simp only [ZMod.coe_unitOfCoprime] at h
 rw [ZMod.cast_natCast hqm] at h
 exact h
lemma qfz {q r n:ℕ} (χ:q00 q)
   (ψ:q00 r):q14 χ ψ (n:ZMod (q*r))=
     χ (n:ZMod q)*ψ (n:ZMod r):= by
 by_cases hn:n.Coprime (q*r)
 · simp only [q14,MulChar.mul_apply,qeg _ _ hn]
 · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
   by_cases hq:n.Coprime q
   · have hr:¬n.Coprime r:= fun hr => hn (hq.mul_right hr)
     rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
   · rw [χ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]),zero_mul]
lemma qgi {q r:ℕ} {χ:q00 q}
   {ψ:q00 r} (hχ:χ^2=1) (hψ:ψ^2=1) :
   (q14 χ ψ)^2=1:= by
 simp [q14,mul_pow,←map_pow,hχ,hψ]
lemma q6h {q r:ℕ} [NeZero q] [NeZero r]
   {χ:q00 q} {ψ:q00 r}
   (hχ:χ.IsPrimitive) (hψ:ψ.IsPrimitive) (hψ2:ψ^2=1) (hqr:q≠r) :
   q14 χ ψ≠1:= by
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
lemma q4b {q r:ℕ} (χ:q00 q)
   (ψ:q00 r) :
   toArithmeticFunction (q14 χ ψ ·)=
     (toArithmeticFunction (χ ·)).pmul (toArithmeticFunction (ψ ·)):= by
 ext n
 by_cases hn:n=0
 · simp [hn]
 · rw [pmul_apply]
   simp [toArithmeticFunction,hn,qfz]
end
section
open Complex Filter Topology Set MeasureTheory Finset
open scoped ComplexOrder in
lemma q4j {P:ℂ → ℂ} {a:ℕ → ℂ} {A B Q β ε:ℝ}
   (hP:DifferentiableOn ℂ P {s:ℂ | 0<s.re})
   (hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ), ‖P s‖≤B)
   (hA:0≤A) (hQ:2≤Q) (hQA:12*A≤Q) (hBQ:21*B≤A*Q^4)
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (ha:∀ n, 0≤a n) (ha1:1≤a 1) (haC:LSeries.abscissaOfAbsConv a≤1)
   (haP:∀ s:ℂ, 1<s.re → LSeries a s=riemannZeta s*P s)
   (hvalue:(riemannZeta β*P β).re≤0) (hreal:(P 1).im=0) :
   ((1-β)/(2*(2-β)))*Q^(-ε)≤(P 1).re:= by
 let H:= q12 P
 have hR:P 1=((P 1).re:ℂ):= by apply Complex.ext <;> simp [hreal]
 obtain ⟨hf,hbound⟩:= q85 hP hb
 have he:H =ᶠ[𝓝 (2:ℂ)] fun s => LSeries a s-((P 1).re:ℂ)/(s-1):= by
   filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually
     (lt_mem_nhds (by norm_num:(1:ℝ)<(2:ℂ).re))] with s hs
   have hs1:s≠1:= by intro h; simp [h] at hs
   rw [show H s=q12 P s from rfl,q4x (by linarith) hs1,
     ←haP s hs,hR]
   simp only [ofReal_re]
 have hac:LSeries.abscissaOfAbsConv a<(2:ℝ):= haC.trans_lt (by exact_mod_cast (show (1:ℝ)<2 by norm_num))
 obtain ⟨ha0,han⟩:= q63 ha ha1 hac he
 have hz:1<2-β:= by linarith
 have hz0:0<2-β:= by linarith
 have hzr:2-β<(3/2:ℝ):= by linarith
 have hv:(∑' n:ℕ, q0e H n*(2-β)^n)≤(P 1).re/((2-β)-1):= by
   rw [(qb3 hf.differentiableOn (by rwa [abs_of_pos hz0])).tsum_eq]
   have hβ0:0<β:= by linarith
   have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
   rw [show (2-(2-β):ℝ)=β by ring]
   change (q12 P β).re≤_
   rw [q4x hβ0 hβne,sub_re,hR,
     ←ofReal_one,←ofReal_sub,←Complex.ofReal_div,ofReal_re]
   have hid:(P 1).re/(β-1) = -(P 1).re/((2-β)-1):= by rw [show β-1 = -((2-β)-1) by ring,div_neg,neg_div]
   simp only [ofReal_one,ofReal_re]
   rw [hid,neg_div,sub_neg_eq_add]
   exact add_le_of_nonpos_left hvalue
 have hn (n:ℕ):|q0e H n|≤(A*Q^4)/(3/2)^n:= by
   apply (q8b (by norm_num:(0:ℝ)<3/2) hf
     (fun s hs => (hbound s (Metric.sphere_subset_closedBall hs)).trans hBQ) n)
 have hr:= qfd (ε:=ε) hA hQ hQA hz (by linarith) (by linarith) hn
   (by simpa [q0e] using ha0) han hv
 convert hr using 1
 congr 2
 ring
lemma qe8 {β:ℝ} (hβ:99/100≤β) (hβ1:β<1) :
   (riemannZeta β).re<0:= by
 have hβ0:0<β:= by linarith
 have hβne:(β:ℂ)≠1:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hmem:(β:ℂ) ∈ closedBall 2 (7/4:ℝ):= by
   rw [mem_closedBall,dist_eq_norm,←Complex.ofReal_ofNat,←ofReal_sub,
     norm_real,norm_eq_absR,abs_of_neg (by linarith:β-2<0)]
   linarith
 have hb:= (re_le_norm (q0q β)).trans (q3m hmem)
 rw [qaa hβ0 hβne,sub_re,←ofReal_one,
   ←ofReal_sub,←Complex.ofReal_div,ofReal_re] at hb
 have hd:1/(β-1)≤-100:= (div_le_iff_of_neg (by linarith:β-1<0)).mpr (by linarith)
 linarith
end
open Complex Filter Topology Set MeasureTheory Finset ArithmeticFunction
lemma q4o {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (arithZeta:ArithmeticFunction ℂ) s:= by
 apply LSeriesSummable_of_bounded_of_one_lt_re (m:=1) _ hs
 intro n hn
 simp [hn]
lemma qfq {q r:ℕ} [NeZero q] [NeZero r]
   (χ:q00 q) (ψ:q00 r) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (q17 χ ψ) s:= by
 rw [q17,←q4b]
 exact LSeriesSummable_mul
   (LSeriesSummable_mul
     (LSeriesSummable_mul (q4o hs) (q2c χ hs))
     (q2c ψ hs)) (q2c (q14 χ ψ) hs)
lemma qfo {q r:ℕ} [NeZero q] [NeZero r]
   (χ:q00 q) (ψ:q00 r) {s:ℂ} (hs:1<s.re) :
   LSeries (q17 χ ψ) s=
     riemannZeta s*(χ.LFunction s*ψ.LFunction s*(q14 χ ψ).LFunction s):= by
 have hz:= q4o hs
 have hχ:= q2c χ hs
 have hψ:= q2c ψ hs
 have hp:= q2c (q14 χ ψ) hs
 rw [q17,←q4b,
   LSeries_mul' (LSeriesSummable_mul (LSeriesSummable_mul hz hχ) hψ) hp,
   LSeries_mul' (LSeriesSummable_mul hz hχ) hψ,
   LSeries_mul' hz hχ,q5k hs,
   q5j χ hs,q5j ψ hs,
   q5j (q14 χ ψ) hs]
 ring
lemma q7c {q:ℕ} [NeZero q]
   {χ:q00 q} (hχ:χ≠1) (hχ2:χ^2=1)
   {β ε:ℝ} (hβ:99/100≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(4032:ℝ)≤q+1) (hz:∀ x ∈ Set.Icc β 1, χ.LFunction x≠0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 have hQ:(2:ℝ)≤q+1:= by linarith
 have hpow:(q:ℝ)+1≤((q:ℝ)+1)^4:= le_self_pow₀ (by linarith) (by norm_num)
 have hv:(riemannZeta β*χ.LFunction β).re≤0:= by
   rw [mul_re,q2e hχ hχ2 (by linarith),mul_zero,sub_zero]
   exact mul_nonpos_of_nonpos_of_nonneg (qe8 hβ hβ1).le
     (q61 hχ hχ2 (by linarith) hβ1.le hz).le
 apply le_trans _ (re_le_norm _)
 apply q4j (a:=χ.zetaMul) (A:=336) (B:=16*((q:ℝ)+1))
   (differentiable_LFunction hχ).differentiableOn
   (fun s hs => q3g hχ hs) (by norm_num) hQ
   (by norm_num; exact hq) (by nlinarith) (by linarith) hβ1 hβε
   (zetaMul_nonneg hχ2)
   (by simp only [χ.isMultiplicative_zetaMul.map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (fun s hs => χ.LSeriesSummable_zetaMul hs))
   (fun s hs => q9m χ hs) hv
   (by simpa using q2e hχ hχ2 (x:=1) zero_lt_one)
lemma qfr {q r:ℕ} [NeZero q] [NeZero r]
   {χ:q00 q} {ψ:q00 r}
   (hχ:χ≠1) (hψ:ψ≠1) (hp:q14 χ ψ≠1)
   {s:ℂ} (hs:s ∈ closedBall 2 (7/4:ℝ)) :
   ‖χ.LFunction s*ψ.LFunction s*(q14 χ ψ).LFunction s‖≤
     16^3*((q:ℝ)+1)^2*((r:ℝ)+1)^2:= by
 have hq0:(0:ℝ)≤q:= cast_nonneg q
 have hr0:(0:ℝ)≤r:= cast_nonneg r
 have hp':= q3g hp hs
 simp only [cast_mul] at hp'
 calc
   _ ≤ (16*((q:ℝ)+1))*(16*((r:ℝ)+1))*(16*((q:ℝ)*r+1)):= by
     simp only [norm_mul]
     gcongr
     · exact q3g hχ hs
     · exact q3g hψ hs
   _ ≤ _:= by nlinarith [mul_nonneg hq0 hr0]
lemma q7w {q r:ℕ} [NeZero q] [NeZero r]
   {χ:q00 q} {ψ:q00 r}
   (hχ:χ≠1) (hχ2:χ^2=1) (hψ:ψ≠1) (hψ2:ψ^2=1)
   (hp:q14 ψ χ≠1) {β ε:ℝ}
   (hβ:3/4≤β) (hβ1:β<1) (hβε:60*(1-β)≤ε)
   (hq:(12*(21*16^3*((r:ℝ)+1)^2))≤q+1) (hq1:(2:ℝ)≤q+1)
   (hz:ψ.LFunction β=0) :
   ((1-β)/(2*(2-β)))*((q:ℝ)+1)^(-ε)≤
     ‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(q14 ψ χ).LFunction 1‖:= by
 let P:= fun s => ψ.LFunction s*χ.LFunction s*(q14 ψ χ).LFunction s
 have hd:Differentiable ℂ P :=
   ((differentiable_LFunction hψ).mul
     (differentiable_LFunction hχ)).mul
     (differentiable_LFunction hp)
 have hpow:((q:ℝ)+1)^2≤((q:ℝ)+1)^4 :=
   pow_le_pow_right₀ (by linarith) (by norm_num)
 have hb:∀ s ∈ closedBall (2:ℂ) (7/4:ℝ),
     ‖P s‖≤16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2:= fun s hs => qfr hψ hχ hp hs
 have hiψ:(ψ.LFunction 1).im=0:= by simpa using q2e hψ hψ2 (x:=1) zero_lt_one
 have hiχ:(χ.LFunction 1).im=0:= by simpa using q2e hχ hχ2 (x:=1) zero_lt_one
 have hip:((q14 ψ χ).LFunction 1).im=0:= by
   simpa using q2e hp (qgi hψ2 hχ2) (x:=1) zero_lt_one
 have hreal:(P 1).im=0:= by simp [P,mul_im,hiψ,hiχ,hip]
 have hR:= q4j (P:=P) (a:=q17 ψ χ)
   (A:=21*16^3*((r:ℝ)+1)^2) (B:=16^3*((r:ℝ)+1)^2*((q:ℝ)+1)^2)
   hd.differentiableOn hb (by positivity) hq1 hq
   (by nlinarith [mulLeft_le hpow (by positivity:(0:ℝ)≤21*16^3*((r:ℝ)+1)^2)])
   hβ hβ1 hβε (qed hψ2 hχ2)
   (by simp only [(q44 ψ χ).map_one,le_refl])
   (LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
     (fun s hs => qfq ψ χ hs))
   (fun s hs => qfo ψ χ hs) (by simp [P,hz]) hreal
 have:= hR.trans (re_le_norm (P 1))
 simpa only [P,norm_mul] using this
lemma qdx {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c Q₀:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → Q₀≤(q:ℝ)+1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 classical
 let β₀:ℝ:= 1-ε/240
 have hβ₀:99/100≤β₀:= by dsimp [β₀]; linarith
 have hβ₀1:β₀<1:= by dsimp [β₀]; linarith
 by_cases hex:∃ r:ℕ, ∃ ψ:q00 (r+1),
     ψ.IsPrimitive ∧ ψ≠1 ∧ ψ^2=1 ∧ ∃ β ∈ Set.Icc β₀ 1, ψ.LFunction β=0
 · obtain ⟨r,ψ,hψprim,hψ,hψ2,β,hβI,hzero⟩:= hex
   have hβ1:β<1:= lt_of_le_of_ne hβI.2 (by
     intro he
     apply LFunction_apply_one_ne_zero hψ
     simpa [he] using hzero)
   have hβ:99/100≤β:= hβ₀.trans hβI.1
   have hβε:60*(1-β)≤ε/2:= by dsimp [β₀] at hβI; linarith [hβI.1]
   obtain ⟨K,hK,hgrowth⟩:= q93 (by linarith:0<ε/4)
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
   have hp:q14 ψ χ≠1 :=
     q6h hψprim hχprim hχ2 hqr
   have hl:= q7w hχ hχ2 hψ hψ2 hp
     (by linarith) hβ1 hβε ((le_max_left _ _).trans hq) hq1 hzero
   have hb:= hgrowth ((r+1)*q) (q14 ψ χ) hp 1 (by simp; linarith)
   have hQ0:0<(q:ℝ)+1:= by positivity
   have he:2*(ε/4)=ε/2:= by ring
   rw [he] at hb
   have hbase:(((r+1)*q:ℕ):ℝ)+2≤((r:ℝ)+3)*((q:ℝ)+1):= by push_cast; nlinarith [cast_nonneg (α:=ℝ) q,cast_nonneg (α:=ℝ) r]
   have hb':‖(q14 ψ χ).LFunction 1‖≤K*D^(ε/2)*((q:ℝ)+1)^(ε/2):= by
     apply hb.trans
     simp only [norm_one]
     calc
       K*(((((r+1)*q:ℕ):ℝ)+2)*(1+2))^(ε/2) ≤ K*(D*((q:ℝ)+1))^(ε/2):= by
         apply mulLeft_le _ hK.le
         apply rpow_le_rpow (by positivity) _ (by linarith)
         dsimp [D]
         nlinarith
       _ = _:= by rw [mul_rpow hD.le hQ0.le]; ring
   have hupper:‖ψ.LFunction 1‖*‖χ.LFunction 1‖*‖(q14 ψ χ).LFunction 1‖≤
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
   apply q7c hχ hχ2 hβ₀ hβ₀1
     (by dsimp [β₀]; linarith) hqbig
   intro x hx hz
   apply hex
   cases q with
   | zero => exact (NeZero.ne 0 rfl).elim
   | succ q => exact ⟨q,χ,hχprim,hχ,hχ2,x,hx,hz⟩
lemma qcp {ι:Type*} (S:Finset ι) (f:ι → ℝ)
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
lemma q94 (N:ℕ) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     q≤N → χ≠1 → c≤‖χ.LFunction 1‖:= by
 classical
 induction N with
 | zero => exact ⟨1,zero_lt_one,fun q _ χ hq _ => (NeZero.ne q (Nat.eq_zero_of_le_zero hq)).elim⟩
 | succ N ih =>
   obtain ⟨c,hc,hcb⟩:= ih
   obtain ⟨d,hd,hdb⟩:= qcp
     ((univF:Finset (q00 (N+1))).filter (·≠1))
     (fun χ => ‖χ.LFunction 1‖) (fun χ hχ =>
       norm_pos_iff.mpr (LFunction_apply_one_ne_zero (mem_filter.mp hχ).2))
   refine ⟨min c d,lt_min hc hd,?_⟩
   intro q _ χ hq hχ
   rcases Nat.le_succ_iff_eq_or_le.mp hq with rfl|hq
   · exact (min_le_right _ _).trans (hdb χ (by simp [hχ]))
   · exact (min_le_left _ _).trans (hcb q χ hq hχ)
lemma qhw {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ, 0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     χ.IsPrimitive → χ≠1 → χ^2=1 → c*((q:ℝ)+1)^(-ε)≤‖χ.LFunction 1‖:= by
 obtain ⟨c,Q₀,hc,hcb⟩:= qdx hε hε1
 obtain ⟨d,hd,hdb⟩:= q94 ⌈Q₀⌉₊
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

end

section

section
open Complex Filter Topology Set MeasureTheory Finset
lemma qas {f:ℕ → ℂ} {q:ℕ} {D:ℝ} (hq:0<q) (hD:0≤D)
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
def q5m {q:ℕ} (χ:q00 q):ℂ :=
 (∑ n∈range q,χ (n:ZMod q))/(q:ℂ)
lemma q75 {q:ℕ} [NeZero q] (χ:q00 q) :
   ‖q5m χ‖≤1:= by
 rw [q5m,norm_div,Complex.norm_natCast]
 apply (div_le_one (by exact_mod_cast NeZero.pos q:(0:ℝ)<q)).mpr
 calc
   _ ≤ ∑ n∈range q,‖χ (n:ZMod q)‖:= norm_sum_le _ _
   _ ≤ ∑ _n∈range q,(1:ℝ):= sum_le_sum (fun n _ => χ.norm_le_one _)
   _ = q:= by simp
lemma qgb {q:ℕ} [NeZero q] {χ:q00 q} (hχ:χ≠1) :
   q5m χ=0:= by simp [q5m,q8h hχ]
lemma q7m {q:ℕ} [NeZero q] (χ:q00 q)
   {t:ℝ} (ht:1≤t) :
   ‖q07 (q0j (fun n => χ (n:ZMod q))) (q5m χ) t‖≤2*q+3:= by
 let c:= q5m χ
 have hc:‖c‖≤1:= q75 χ
 have hb (n:ℕ):‖χ (n:ZMod q)-c‖≤2:= (norm_sub_le _ _).trans (by linarith [χ.norm_le_one (n:ZMod q)])
 have hz:∑ n∈range q,(χ (n:ZMod q)-c)=0:= by
   rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
   dsimp [c,q5m]
   have hq:(q:ℂ)≠0:= by exact_mod_cast NeZero.ne q
   field_simp
   ring
 have hr:= qas (NeZero.pos q) (by norm_num:(0:ℝ)≤2)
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
 have heq:q07 (q0j (fun n => χ (n:ZMod q))) c t =
     (∑ n∈range (⌊t⌋₊+1),(χ (n:ZMod q)-c))-(χ 0-c)+c*((⌊t⌋₊:ℂ)-(t:ℂ)):= by
   rw [he]
   simp only [q07,q5s,sum_sub_distrib,sum_const,Nat.card_Icc,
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
lemma q5x {q:ℕ} [NeZero q] (χ:q00 q)
   {s:ℂ} (hs:1<s.re) :
   χ.LFunction s = q0m (q0j (fun n => χ (n:ZMod q))) (q5m χ) s+
     q5m χ/(s-1):= by
 rw [q2r (q11 (fun n => χ.norm_le_one _))
   (by positivity:(0:ℝ)≤2*q+3) (fun t ht => q7m χ ht.le) hs,
   sub_add_cancel,q3r,←χ.LFunction_eq_LSeries hs]
lemma q37 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,0<K ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),χ≠1 →
     ∀ s:ℂ,1-ε/2 ≤ s.re → ‖deriv χ.LFunction s‖≤K*((q+2)*(‖s‖+2))^(2*ε):= by
 obtain ⟨K,hK,h⟩:= q2t hε hε1
 refine ⟨K,hK,?_⟩
 intro q _ χ hχ s hs
 have he:q0m (q0j (fun n => χ (n:ZMod q))) 0 =ᶠ[𝓝 s] χ.LFunction:= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds (by linarith:0<s.re))] with z hz
   exact q2k hχ hz
 rw [←he.deriv_eq]
 have hb:= h _ 0 (q+1) (q2v _) (q11 (fun n => χ.norm_le_one _))
   (by simp) (by positivity) (fun t _ => q2z hχ t) s hs
 convert hb using 1
 congr 3
 ring
def q2n {q:ℕ} (χ:q00 q):ℂ → ℂ :=
 q0m (q0j (fun n => χ (n:ZMod q))) (q5m χ)
lemma q76 {ε:ℝ} (hε:0<ε) (hε1:ε≤1/2) :
   ∃ K:ℝ,1≤K ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q) (t:ℝ),
     (∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖q2n χ s‖≤K*((q+2)*(|t|+2))^(2*ε)) ∧
     (χ≠1 → ∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
       ‖deriv χ.LFunction s‖≤K*((q+2)*(|t|+2))^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= q1z hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= q37 hε hε1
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
   have hb:= h₀ _ (q5m χ) (2*q+3) (q2v _)
     (q11 (fun n => χ.norm_le_one _)) (q75 χ)
     (by positivity) (fun t ht => q7m χ ht) s (by linarith)
   change ‖q2n χ s‖≤_ at hb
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
lemma q48 {f:ℂ → ℂ} {t D:ℝ} (hf:Differentiable ℂ f)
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
lemma q7q {a D E:ℝ} (ha:0≤a) (hD:1≤D) (hE:1≤E)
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
lemma q0x {δ t u:ℝ} (hδ:0≤δ) (hδ1:δ≤1) (hu:|u|≤2*|t|) :
   ‖(1:ℂ)+δ+I*u‖+2≤4*(|t|+2):= by
 have h:= Complex.norm_le_abs_re_add_abs_im ((1:ℂ)+δ+I*u)
 simp only [add_re,Complex.one_re,ofReal_re,mul_re,I_re,
   I_im,ofReal_im,mul_zero,zero_mul,sub_self,add_zero,add_im,
   Complex.one_im,mul_im,one_mul,zero_add] at h
 rw [abs_of_nonneg (by linarith:(0:ℝ)≤1+δ)] at h
 linarith [abs_nonneg t]
lemma q0w {q:ℕ} [NeZero q] (χ:q00 q)
   {s:ℂ} (hs:1<s.re) :
   ‖χ.LFunction s‖≤‖q2n χ s‖+1/‖s-1‖:= by
 rw [q5x χ hs]
 apply (norm_add_le _ _).trans
 dsimp [q2n]
 apply add_le_add le_rfl
 rw [norm_div]
 exact divRight_le (q75 χ) (norm_nonneg _)
lemma q8f {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ≠1) {s:ℂ} (hs:0<s.re):q2n χ s=χ.LFunction s:= by
 rw [q2n,qgb hχ,q2k hχ hs]
lemma q8p {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ≠1) {t c K P:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hr:∀ ψ:q00 q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖q2n ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hsi:χ^2=1 → c/P≤‖χ.LFunction 1‖) :
   min (c/2) (1/(256*K^6*(K+K/c)))/P^8≤‖χ.LFunction (1+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 have hhc:0<K+K/c:= by positivity
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
   simpa using q0x (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
 have hn1:‖(1:ℂ)‖+2≤4*(|t|+2):= by norm_num; linarith [abs_nonneg t]
 by_cases hsmall:χ^2=1 ∧ |t|≤c/(2*K*P^2)
 · have hdiff:= q48 (differentiable_LFunction hχ) hd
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
     apply q7q (norm_nonneg _) hKP
       (one_le_mul_of_one_le_of_one_le (by linarith [div_pos hK0 hc]) (one_le_pow₀ hP))
     intro δ hδ hδ1
     have hrδ:((1:ℂ)+δ+I*t).re=1+δ:= by simp
     have hrδ2:((1:ℂ)+δ+2*I*t).re=1+δ:= by simp
     have hnδ:= q0x hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
     have hnδ2:‖(1:ℂ)+δ+2*I*t‖+2≤4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         q0x hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hL0:‖LFunctionTrivChar q (1+δ)‖≤2*(K*P)/δ:= by
       have hn:‖(1:ℂ)+δ‖+2≤4*(|t|+2):= by simpa using q0x hδ.le hδ1 (t:=t) (u:=0) (by simp)
       have hreg:= hr (1:q00 q) (1+δ) (by simp; linarith) hn
       have hp:= q0w (1:q00 q)
         (s:=1+δ) (by simp; linarith)
       have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
       rw [hden] at hp
       change ‖charL (1:q00 q) (1+δ)‖≤_
       apply (hp.trans (add_le_add hreg le_rfl)).trans
       apply (le_div_iff₀ hδ).mpr
       have hd:(K*P)*δ≤K*P:= mul_le_of_le_one_right (by positivity) hδ1
       field_simp
       nlinarith
     have hLχ:‖χ.LFunction (1+δ+I*t)‖≤‖χ.LFunction (1+I*t)‖+(K*P)*δ:= by
       have hl:= q48 (differentiable_LFunction hχ) hd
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
         have hp:= q0w (χ^2) (s:=1+δ+2*I*t) (by rw [hrδ2]; linarith)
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
         rw [q8f hχ2 (by rw [hrδ2]; linarith)] at hreg
         have hP2:P≤P^2:= by nlinarith
         exact hreg.trans (by nlinarith [mulLeft_le hP2 hK0.le,div_pos hK0 hc])
     have hprod:= χ.norm_LFunction_product_ge_one hδ t
     simp only [norm_mul,norm_pow] at hprod
     exact hprod.trans (by gcongr)
   calc
     _ ≤ (1/(256*K^6*(K+K/c)))/P^8:= divRight_le (min_le_right _ _) (by positivity)
     _ = 1/(256*(K*P)^6*((K+K/c)*P^2)):= by field_simp
     _ ≤ _:= hLo
lemma qbl {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     χ.IsPrimitive → χ≠1 → ∀ t:ℝ,
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (1+I*t)‖:= by
 obtain ⟨K,hK,hgrowth⟩:= q76 (by linarith:0<ε/16) (by linarith:ε/16≤1/2)
 obtain ⟨c₀,hc₀,hsiegel⟩:= qhw (by linarith:0<ε/8) (by linarith:ε/8≤1)
 let c:= min c₀ 1
 have hc:0<c:= lt_min hc₀ zero_lt_one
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
 have hh:= q8p hχ hc hK hP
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
lemma q8g {q:ℕ} [NeZero q] (χ:q00 q)
   {t K P δ:ℝ} (hK:1≤K) (hP:1≤P) (hδ:0<δ) (hδ1:δ≤1)
   (hr:∀ ψ:q00 q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖q2n ψ s‖≤K*P) :
   δ/(2*K*P)≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hKP:1≤K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hKP0:0<K*P:= by linarith
 have hb (ψ:q00 q) (u:ℝ) (hu:|u|≤2*|t|) :
     ‖ψ.LFunction (1+δ+I*u)‖≤2*K*P/δ:= by
   have hp:= q0w ψ (s:=1+δ+I*u) (by simp; linarith)
   have hn:δ≤‖(1:ℂ)+δ+I*u-1‖:= by simpa using re_le_norm ((1:ℂ)+δ+I*u-1)
   have hreg:= hr ψ (1+δ+I*u) (by simp; linarith) (q0x hδ.le hδ1 hu)
   have hfrac:= divLeft_le zero_le_one hδ hn
   apply (hp.trans (add_le_add hreg hfrac)).trans
   apply (le_div_iff₀ hδ).mpr
   have hd:= mul_le_of_le_one_right hKP0.le hδ1
   have he:(K*P+1/δ)*δ=K*P*δ+1:= by field_simp
   rw [he]
   nlinarith
 have h0:‖LFunctionTrivChar q (1+δ)‖≤2*K*P/δ:= by simpa using hb (1:q00 q) 0 (by simp)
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
lemma q80 {q:ℕ} [NeZero q] {χ:q00 q}
   (hχ:χ≠1) {t c K P δ:ℝ} (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:q00 q,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖q2n ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) → ‖deriv χ.LFunction s‖≤K*P)
   (hl:c/P≤‖χ.LFunction (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖χ.LFunction (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using q0x (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= q0x hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hdif:= q48 (differentiable_LFunction hχ) hd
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
   apply le_trans ?_ (q8g χ hK hP hδ0 hδ1 hr)
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma qaq {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1≤σ → σ≤2 →
       c*(((q:ℝ)+2)*(|t|+2))^(-ε)≤‖χ.LFunction (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= q76 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= qbl (by linarith:0<ε/3) (by linarith:ε/3≤1)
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
 have hb:= q80 hχ hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg q ψ t).1 s hs hn)
   (fun s hs hn => by simpa only [he] using (hg q χ t).2 hχ s hs hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb

end

section

open Complex Filter Topology
lemma q9t {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ s:ℂ, 1-ε/2 ≤ s.re →
     ‖q0q s‖ ≤ K*(‖s‖+2)^(2*ε) ∧
     ‖deriv q0q s‖ ≤ K*(‖s‖+2)^(2*ε):= by
 obtain ⟨K₀,hK₀,h₀⟩:= q1z hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= q2t hε hε1
 let K:= 1+(K₀+K₁)*2^(2*ε)
 have hK:1 ≤ K:= by dsimp [K]; linarith [show 0 < (K₀+K₁)*2^(2*ε) by positivity]
 refine ⟨K,hK,?_⟩
 intro s hs
 have hb₀:= h₀ _ 1 1 (q2v _) (q11 (by simp))
   (by simp) zero_le_one (fun t ht => q3d ht) s (by linarith)
 have hb₁:= h₁ _ 1 1 (q2v _) (q11 (by simp))
   (by simp) zero_le_one (fun t ht => q3d ht) s hs
 change ‖q0q s‖ ≤ _ at hb₀
 change ‖deriv q0q s‖ ≤ _ at hb₁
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
lemma qdf {s:ℂ} (hs:0 < s.re) (hs1:s≠1) :
   deriv riemannZeta s = deriv q0q s-1/(s-1)^2:= by
 have he:riemannZeta =ᶠ[𝓝 s] fun z => q0q z+1/(z-1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs),
     eventually_ne_nhds hs1] with z hz hz1
   rw [qaa hz hz1,sub_add_cancel]
 rw [he.deriv_eq]
 have hd:= (hasDerivAt_const s (1:ℂ)).div ((hasDerivAt_id s).sub_const 1) (sub_ne_zero.mpr hs1)
 have hh:= (q43 hs).hasDerivAt.add hd
 simpa only [Pi.add_def, Pi.div_def, id_eq, zero_mul, one_mul, zero_sub, neg_div, sub_eq_add_neg, zero_add] using hh.deriv
lemma q47 {f:ℂ → ℂ} {t D:ℝ}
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
lemma q71 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1/2) :
   ∃ K:ℝ, 1 ≤ K ∧ ∀ t:ℝ, 1 ≤ |t| →
     (∀ ψ:q00 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖q2n ψ s‖ ≤ K*(|t|+2)^(2*ε)) ∧
     (∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) →
       ‖deriv riemannZeta s‖ ≤ K*(|t|+2)^(2*ε)):= by
 obtain ⟨K₀,hK₀,h₀⟩:= q76 hε hε1
 obtain ⟨K₁,hK₁,h₁⟩:= q9t hε hε1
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
   rw [qdf (by linarith) hs1]
   apply (norm_sub_le _ _).trans
   have hnorm:= rpow_le_rpow (by positivity:0 ≤ ‖s‖+2) hn (by positivity:0 ≤ 2*ε)
   rw [mul_rpow (by norm_num) (by positivity)] at hnorm
   have hc:K₁*4^(2*ε)+1 ≤ K:= by dsimp [K]; linarith [show 0 < K₀*3^(2*ε) by positivity]
   calc
     _ ≤ K₁*(‖s‖+2)^(2*ε)+1:= add_le_add hd hfrac
     _ ≤ (K₁*4^(2*ε))*(|t|+2)^(2*ε)+(|t|+2)^(2*ε):= by nlinarith
     _ = (K₁*4^(2*ε)+1)*(|t|+2)^(2*ε):= by ring
     _ ≤ _:= mulRight_le hc (by positivity)
lemma qbc {t K P:ℝ} (ht:1 ≤ |t|) (hK:1 ≤ K) (hP:1 ≤ P)
   (hr:∀ ψ:q00 1, ∀ s:ℂ, 1 ≤ s.re → ‖s‖+2 ≤ 4*(|t|+2) →
     ‖q2n ψ s‖ ≤ K*P)
   (hd:∀ s:ℂ, 1 ≤ s.re → s.im=t → ‖s‖+2 ≤ 4*(|t|+2) → ‖deriv riemannZeta s‖ ≤ K*P) :
   (1/(512*K^7))/P^7 ≤ ‖riemannZeta (1+I*t)‖:= by
 have hK0:0 < K:= by linarith
 have hP0:0 < P:= by linarith
 have hKP:1 ≤ K*P:= one_le_mul_of_one_le_of_one_le hK hP
 have hh:1/(256*(K*P)^6*(2*K*P)) ≤ ‖riemannZeta (1+I*t)‖:= by
   apply q7q (norm_nonneg _) hKP (by linarith)
   intro δ hδ hδ1
   have hn0:‖(1:ℂ)+I*t‖+2 ≤ 4*(|t|+2):= by
     simpa using q0x (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= q0x hδ.le hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hL0:‖LFunctionTrivChar 1 (1+δ)‖ ≤ 2*(K*P)/δ:= by
     have hn:‖(1:ℂ)+δ‖+2 ≤ 4*(|t|+2):= by simpa using q0x hδ.le hδ1 (t:=t) (u:=0) (by simp)
     have hreg:= hr 1 (1+δ) (by simp; linarith) hn
     have hp:= q0w (1:q00 1)
       (s:=1+δ) (by simp; linarith)
     have hden:‖(1:ℂ)+δ-1‖=δ:= by simp [norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hp
     change ‖charL (1:q00 1) (1+δ)‖ ≤ _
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
     have hl:= q47 hf hd (z:=1+δ+I*t) (w:=1+I*t)
       (by simp; linarith) (by simp) (by simp) (by simp) hnδ hn0
     have hden:‖(1:ℂ)+δ+I*t-(1+I*t)‖=δ:= by rw [show (1:ℂ)+δ+I*t-(1+I*t)=(δ:ℂ) by ring,norm_real,norm_eq_absR,abs_of_pos hδ]
     rw [hden] at hl
     have hh:= norm_add_le (riemannZeta (1+δ+I*t)-riemannZeta (1+I*t)) (riemannZeta (1+I*t))
     rw [sub_add_cancel] at hh
     linarith
   have hL2:‖riemannZeta (1+δ+2*I*t)‖ ≤ 2*K*P:= by
     have hn:‖(1:ℂ)+δ+2*I*t‖+2 ≤ 4*(|t|+2):= by
       simpa only [show I*((2*t:ℝ):ℂ)=2*I*t by push_cast; ring] using
         q0x hδ.le hδ1 (t:=t) (u:=2*t) (by rw [abs_mul]; norm_num)
     have hp:= q0w (1:q00 1)
       (s:=1+δ+2*I*t) (by simp; linarith)
     rw [LFunction_modOne_eq] at hp
     have hreg:= hr 1 (1+δ+2*I*t) (by simp; linarith) hn
     have hden:1 ≤ ‖(1:ℂ)+δ+2*I*t-1‖:= by
       have hb:= abs_im_le_norm ((1:ℂ)+δ+2*I*t-1)
       simp [abs_mul] at hb
       linarith
     have hfrac:1/‖(1:ℂ)+δ+2*I*t-1‖ ≤ 1:= div_le_one_of_le₀ hden (norm_nonneg _)
     linarith
   have hprod:= (1:q00 1).norm_LFunction_product_ge_one hδ t
   simp only [one_pow,LFunction_modOne_eq,norm_mul,norm_pow] at hprod
   have hL0':‖riemannZeta (1+δ)‖ ≤ 2*(K*P)/δ:= by simpa only [LFunctionTrivChar,LFunction_modOne_eq] using hL0
   exact hprod.trans (by gcongr)
 convert hh using 1
 field_simp
 ring
lemma qe7 {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ t:ℝ, 1 ≤ |t| →
     c*(|t|+2)^(-ε) ≤ ‖riemannZeta (1+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= q71 (by linarith:0 < ε/14) (by linarith:ε/14 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨1/(512*K^7),by positivity,?_⟩
 intro t ht
 let P:ℝ:= (|t|+2)^(ε/7)
 have hP:1 ≤ P:= one_le_rpow (by linarith [abs_nonneg t]) (by positivity)
 have he:2*(ε/14)=ε/7:= by ring
 have hh:= qbc ht hK hP
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn)
 have hP7:P^7=(|t|+2)^ε:= by
   dsimp [P]
   rw [←rpow_mul_natCast (by positivity:0 ≤ |t|+2)]
   congr 1
   norm_num
 rw [hP7] at hh
 simpa only [rpow_neg (by positivity:0 ≤ |t|+2),div_eq_mul_inv] using hh
lemma qab {t c K P δ:ℝ} (ht:1 ≤ |t|) (hc:0<c) (hK:1≤K) (hP:1≤P)
   (hδ:0≤δ) (hδ1:δ≤1)
   (hr:∀ ψ:q00 1,∀ s:ℂ,1 ≤ s.re → ‖s‖+2≤4*(|t|+2) →
     ‖q2n ψ s‖≤K*P)
   (hd:∀ s:ℂ,1 ≤ s.re → s.im=t → ‖s‖+2≤4*(|t|+2) → ‖deriv riemannZeta s‖≤K*P)
   (hl:c/P≤‖riemannZeta (1+I*t)‖) :
   (c/(4*K^2))/P^3≤‖riemannZeta (1+δ+I*t)‖:= by
 have hK0:0<K:= by linarith
 have hP0:0<P:= by linarith
 by_cases hnear:δ≤c/(2*K*P^2)
 · have hn0:‖(1:ℂ)+I*t‖+2≤4*(|t|+2):= by
     simpa using q0x (t:=t) (u:=t) (δ:=0) le_rfl zero_le_one (by linarith [abs_nonneg t])
   have hnδ:= q0x hδ hδ1 (t:=t) (u:=t) (by linarith [abs_nonneg t])
   have hf (s:ℂ) (_hs:1 ≤ s.re) (him:s.im=t):DifferentiableAt ℂ riemannZeta s:= by
     apply differentiableAt_riemannZeta
     intro hs
     simp [hs] at him
     rw [←him] at ht
     norm_num at ht
   have hdif:= q47 hf hd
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
   have hInt:= q8g (1:q00 1) hK hP hδ0 hδ1 hr
   rw [LFunction_modOne_eq] at hInt
   apply le_trans ?_ hInt
   calc
     (c/(4*K^2))/P^3 = (c/(2*K*P^2))/(2*K*P):= by field_simp; norm_num
     _ ≤ δ/(2*K*P):= divRight_le (le_of_not_ge hnear) (by positivity)
lemma qdg {ε:ℝ} (hε:0<ε) (hε1:ε≤1) :
   ∃ c:ℝ,0<c ∧ ∀ σ t:ℝ, 1≤σ → σ≤2 → 1 ≤ |t| →
       c*(|t|+2)^(-ε)≤‖riemannZeta (σ+I*t)‖:= by
 obtain ⟨K,hK,hg⟩:= q71 (by linarith:0<ε/6) (by linarith:ε/6≤1/2)
 obtain ⟨c,hc,hl⟩:= qe7 (by linarith:0<ε/3) (by linarith:ε/3≤1)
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
 have hb:= qab ht hc hK hP (δ:=σ-1) (by linarith) (by linarith)
   (fun ψ s hs hn => by simpa only [he] using (hg t ht).1 ψ s hs hn)
   (fun s hs him hn => by simpa only [he] using (hg t ht).2 s hs him hn) hl'
 have hP3:P^3=X^ε:= by dsimp [P]; rw [←rpow_mul_natCast hX0.le]; congr 1; norm_num
 rw [hP3] at hb
 have hs:(1:ℂ)+((σ-1:ℝ):ℂ)+I*t=(σ:ℂ)+I*t:= by push_cast; ring
 rw [hs] at hb
 change (c/(4*K^2))*X^(-ε)≤_
 simpa only [rpow_neg hX0.le,div_eq_mul_inv] using hb
lemma q9i {s:ℂ} (hs:0 < s.re) :
   deriv (q05 (1:q00 1)) s = q0q s+(s-1)*deriv q0q s:= by
 have he:q05 (1:q00 1) =ᶠ[𝓝 s] (fun z => (z-1)*q0q z+1):= by
   filter_upwards [(continuous_re.tendsto s).eventually (lt_mem_nhds hs)] with z hz
   simpa only [q05,ite_true] using q9q hz
 have hh:= (((hasDerivAt_id s).sub_const 1).mul (q43 hs).hasDerivAt).add_const 1
 rw [he.deriv_eq]
 simpa only [id_eq,one_mul,Pi.mul_apply] using hh.deriv
lemma qcb {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ K:ℝ, 0 < K ∧ ∀ s:ℂ, 1-ε/4 ≤ s.re →
     ‖deriv (q05 (1:q00 1)) s‖ ≤ K*(‖s‖+2)*(‖s‖+2)^ε:= by
 obtain ⟨K,hK,hb⟩:= q9t (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
 have hK0:0 < K:= by linarith
 refine ⟨K,hK0,?_⟩
 intro s hs
 obtain ⟨hl,hd⟩:= hb s (by linarith)
 rw [show 2*(ε/2)=ε by ring] at hl hd
 rw [q9i (by linarith)]
 have hn:‖s-1‖ ≤ ‖s‖+1:= by simpa using norm_sub_le s 1
 calc
   _ ≤ ‖q0q s‖+‖s-1‖*‖deriv q0q s‖:= by
     apply (norm_add_le _ _).trans_eq
     rw [norm_mul]
   _ ≤ K*(‖s‖+2)^ε+(‖s‖+1)*(K*(‖s‖+2)^ε):= by gcongr
   _ = _:= by ring
lemma qcz {ε:ℝ} (hε:0 < ε) (hε1:ε ≤ 1) :
   ∃ c:ℝ, 0 < c ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
     c*(|t|+2)/((|t|+2)^ε) ≤ ‖q05 (1:q00 1) (σ+I*t)‖:= by
 obtain ⟨c₀,hc₀,hl⟩:= qdg hε hε1
 let F:= q05 (1:q00 1)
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
   exact (((q6f 1).continuous.continuousAt).inv₀
     (q4m 1 ((hmem z).mp hz).1)).continuousWithinAt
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
     simp only [F,q05,ite_true,LFunctionTrivChar₁,update_of_ne hz1,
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
   have hn:0 < ‖F z‖:= norm_pos_iff.mpr (q4m 1 hz)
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

end

section

open Complex Filter Topology
def q1x (f:ℂ → ℂ) (s:ℂ):ℂ:= (-deriv f s/f s)/(s*(s+1))
lemma q6t {z w:ℂ} {r:ℝ} (hz:1 ≤  z.re) (hr:r ≤ 1/4)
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
lemma qh2 {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   (∀ w∈closedBall z r,f w≠0) ∧
     DiffContOnCl ℂ (q1x f) (ball z r) ∧
     ∀ w∈closedBall z r,‖q1x f w‖ ≤ (32*M/m)/(|z.im|+2)^2:= by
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
   obtain ⟨hw0,hw1,_⟩:= q6t hz hr1 hw
   exact (((hf w hw).deriv.neg.div (hf w hw) (hne w hw)).div
     (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero hw0 hw1)).differentiableWithinAt
 · intro w hw
   obtain ⟨hw0,hw1,hden⟩:= q6t hz hr1 hw
   have hnorm:0 < ‖w‖*‖w+1‖:= mul_pos (norm_pos_iff.mpr hw0) (norm_pos_iff.mpr hw1)
   have hb₀:‖deriv f w‖/‖f w‖ ≤ 2*M/m:= by
     apply (div_le_div₀ hM (hb w hw) (by positivity:0 < m/2) (hlo w hw)).trans_eq
     ring
   have hb₁:1/(‖w‖*‖w+1‖) ≤ 16/(|z.im|+2)^2:= by
     apply (div_le_div_iff₀ hnorm (by positivity)).mpr
     nlinarith
   simp only [q1x,norm_div,norm_neg,norm_mul]
   calc
     _ = (‖deriv f w‖/‖f w‖)*(1/(‖w‖*‖w+1‖)):= by ring
     _  ≤  (2*M/m)*(16/(|z.im|+2)^2):= mul_le_mul hb₀ hb₁ (by positivity) (by positivity)
     _ = _:= by ring
lemma q7z {f:ℂ → ℂ} {z:ℂ} {r m M:ℝ}
   (n:ℕ) (hr:0 < r) (hr1:r ≤ 1/4) (hm:0 < m) (hM:0 ≤ M) (hz:1 ≤  z.re)
   (hf:∀ w∈closedBall z r,AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z r,‖deriv f w‖ ≤ M)
   (hl:m ≤ ‖f z‖) (hMr:M*r ≤ m/2) :
   ‖iteratedDeriv n (q1x f) z‖ ≤ (n.factorial:ℝ)*((32*M/m)/(|z.im|+2)^2)/r^n:= by
 have hh:= qh2 hr hr1 hm hM hz hf hb hl hMr
 exact Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hh.2.1
   (fun w hw => hh.2.2 w (Metric.sphere_subset_closedBall hw))
lemma q7n {f:ℂ → ℂ} {z:ℂ} {P W c K d:ℝ} (n:ℕ)
   (hP:1 ≤ P) (hW:0 < W) (hc:0 < c) (hK:0 < K) (hd:0 < d)
   (hd1:d ≤ 1/4) (hKd:K*d ≤ c/2) (hz:1 ≤ z.re)
   (hf:∀ w∈closedBall z (d/P^2), AnalyticAt ℂ f w)
   (hb:∀ w∈closedBall z (d/P^2), ‖deriv f w‖ ≤ K*W*P)
   (hl:c*W/P ≤ ‖f z‖) :
   ‖iteratedDeriv n (q1x f) z‖ ≤
     ((n.factorial:ℝ)*(32*K/c)/d^n)*P^(2*n+2)/(|z.im|+2)^2:= by
 have hP0:0 < P:= by linarith
 have hr1:d/P^2 ≤ 1/4:= by
   apply (div_le_self hd.le (one_le_pow₀ hP)).trans hd1
 have hMr:(K*W*P)*(d/P^2) ≤ (c*W/P)/2:= by
   calc
     _ = (K*d)*W/P:= by field_simp
     _ ≤ (c/2)*W/P:= divRight_le (mulRight_le hKd hW.le) hP0.le
     _ = _:= by ring
 have hh:= q7z n (by positivity:0 < d/P^2) hr1
   (by positivity:0 < c*W/P) (by positivity:0 ≤ K*W*P) hz hf hb hl hMr
 apply hh.trans_eq
 rw [div_pow,pow_add,pow_mul]
 field_simp
lemma q8o {σ t d P η:ℝ} (hσ:1 ≤ σ) (hσ2:σ ≤ 2)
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
lemma q8q (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     χ.IsPrimitive → χ≠1 → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (q1x χ.LFunction) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= qaq hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= q37 (by linarith:0 < ε/2) (by linarith:ε/2 ≤ 1/2)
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
   obtain ⟨hre,hnorm⟩:= q8o hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb q χ hχ w (by linarith)
   rw [show 2*(ε/2)=ε by ring] at h
   have hn:((q:ℝ)+2)*(‖w‖+2) ≤ 3*X:= by
     dsimp [X]
     nlinarith [mul_nonneg (show (0:ℝ) ≤ q+2 by positivity) (sub_nonneg.mpr hnorm)]
   calc
     _ ≤ K₀*((q+2)*(‖w‖+2))^ε:= h
     _ ≤ K₀*(3*X)^ε:= mulLeft_le (rpow_le_rpow (by positivity) hn hε.le) hK₀.le
     _ = K*1*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P]; ring
 have hh:= q7n n hP zero_lt_one hc hK hd hd1 hKd (by simpa using hσ)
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
 change ‖iteratedDeriv n (q1x χ.LFunction) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [mul_rpow (by positivity) (by positivity),rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]

end

section

open Complex Real Set MeasureTheory Filter Topology
def q0s:ℝ → ℂ:= (Ioc 0 1).indicator (fun t => 1-(t:ℂ))
lemma q31 {s:ℂ} (hs:0<s.re) :
   HasMellin q0s s (1/(s*(s+1))):= by
 have h₀:= hasMellin_one_Ioc hs
 have h₁:= hasMellin_cpow_Ioc 1 (by simp; linarith:0<s.re+(1:ℂ).re)
 have hh:= hasMellin_sub h₀.1 h₁.1
 rw [h₀.2,h₁.2] at hh
 have he:(fun t:ℝ => (Ioc 0 1).indicator (fun _:ℝ => (1:ℂ)) t-
     (Ioc 0 1).indicator (fun t:ℝ => (t:ℂ)^(1:ℂ)) t)=q0s:= by
   ext t
   by_cases ht:t∈Ioc (0:ℝ) 1 <;> simp [q0s,ht]
 rw [he] at hh
 have hs0:s≠0:= by intro h; simp [h] at hs
 have hs1:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have heval:1/s-1/(s+1)=1/(s*(s+1)):= by field_simp; ring
 rwa [heval] at hh
lemma q9s {x:ℝ} (hx:0<x):q0s x=(max (1-x) 0:ℝ):= by
 by_cases hx1:x≤1
 · simp [q0s,Set.mem_Ioc,hx,hx1]
 · simp [q0s,Set.mem_Ioc,hx,hx1,max_eq_right (by linarith:1-x≤(0:ℝ))]
lemma q3e {x:ℝ} (hx:0<x):ContinuousAt q0s x:= by
 have he:q0s =ᶠ[𝓝 x] (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)):= by
   filter_upwards [Ioi_mem_nhds hx] with y hy
   exact q9s hy
 exact (show ContinuousAt (fun x:ℝ => ((max (1-x) 0:ℝ):ℂ)) x by fun_prop).congr he.symm
lemma qcd {s:ℂ} (hs:1≤ s.re) :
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
lemma q25 {σ:ℝ} (hσ:1≤σ) :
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
 have hb:= qcd (s:=(σ:ℂ)+t*I) (by simpa using hσ)
 simpa only [add_im,ofReal_im,mul_im,I_re,mul_zero,
   ofReal_re,I_im,mul_one,add_zero,zero_add,div_eq_mul_inv] using hb
lemma qd2 {σ x:ℝ} (hσ:1≤σ) (hx:0<x) :
   mellinInv σ (fun s:ℂ => 1/(s*(s+1))) x=q0s x:= by
 have hσ0:(0:ℝ)<σ:= by linarith
 have hm (t:ℝ):mellin q0s (σ+t*I)=1/((σ+t*I)*(σ+t*I+1)) :=
   (q31 (by simpa using hσ0)).2
 have hF:VerticalIntegrable (mellin q0s) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact q25 hσ
 rw [←mellinInv_mellin_eq σ q0s hx (q31 (by simpa using hσ0)).1 hF
   (q3e hx)]
 simp only [mellinInv,hm]
open Complex Filter Topology
lemma qay (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (q1x (q05 (1:q00 1))) (σ+I*t)‖ ≤
         D*(|t|+2)^(-(3/2:ℝ)):= by
 let ε:ℝ:= 1/(4*(n+1:ℕ))
 have hε:0 < ε:= by dsimp [ε]; positivity
 have hε1:ε ≤ 1:= by
   dsimp [ε]
   apply (div_le_one (by positivity:0 < 4*((n+1:ℕ):ℝ))).mpr
   have hn:(1:ℝ) ≤ (n+1:ℕ):= by exact_mod_cast (Nat.succ_pos n)
   linarith
 obtain ⟨c,hc,hl⟩:= qcz hε hε1
 obtain ⟨K₀,hK₀,hb⟩:= qcb hε hε1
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
 have hlow:c*(|t|+2)/P ≤ ‖q05 (1:q00 1) (σ+I*t)‖:= hl σ t hσ hσ2
 have hbound:∀ w∈closedBall ((σ:ℂ)+I*t) (d/P^2),
     ‖deriv (q05 (1:q00 1)) w‖ ≤ K*(|t|+2)*P:= by
   intro w hw
   obtain ⟨hre,hnorm⟩:= q8o hσ hσ2 hP hd.le hd1 hdε hw
   have h:= hb w hre
   calc
     _ ≤ K₀*(‖w‖+2)*(‖w‖+2)^ε:= h
     _ ≤ K₀*(3*X)*(3*X)^ε:= by gcongr
     _ = K*(|t|+2)*P:= by rw [mul_rpow (by norm_num) hX0.le]; dsimp [K,P,X]; ring
 have hh:= q7n n hP (by positivity:0 < |t|+2) hc hK hd hd1 hKd (by simpa using hσ)
   (fun w _ => (q6f (1:q00 1)).analyticAt w) hbound hlow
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
 change ‖iteratedDeriv n (q1x (q05 (1:q00 1))) (σ+I*t)‖ ≤ D*P^(2*n+2)/(|t|+2)^2 at hh
 rw [hpow] at hh
 apply hh.trans_eq
 dsimp [X]
 rw [rpow_neg (by positivity:0 ≤ |t|+2)]
 have ht:(|t|+2)^(1/2:ℝ)*(|t|+2)^(3/2:ℝ)=(|t|+2)^2:= by
   rw [←rpow_add (by positivity),show (1/2:ℝ)+3/2=2 by norm_num]
   norm_num
 field_simp
 rw [←ht]
lemma qer (n:ℕ) :
   ∃ D:ℝ, 0 < D ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q),
     χ.IsPrimitive → ∀ σ t:ℝ, 1 ≤ σ → σ ≤ 2 →
       ‖iteratedDeriv n (q1x (q05 χ)) (σ+I*t)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*(|t|+2)^(-(3/2:ℝ)):= by
 obtain ⟨D₀,hD₀,h₀⟩:= q8q n
 obtain ⟨D₁,hD₁,h₁⟩:= qay n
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
   simp only [q05,hχ,ite_false]
   apply hb.trans
   exact mulRight_le (mulRight_le (le_max_left _ _) (by positivity)) (by positivity)
lemma q3l {q:ℕ} [NeZero q] (χ:q00 q)
   {s:ℂ} (hs:1 ≤ s.re):AnalyticAt ℂ (q1x (q05 χ)) s:= by
 have h₀:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have h₁:s+1≠0:= by
   intro h
   have hh:= congrArg Complex.re h
   simp at hh
   linarith
 exact (q5h χ (q4m χ hs)).div
   (analyticAt_id.mul (analyticAt_id.add analyticAt_const)) (mul_ne_zero h₀ h₁)
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
lemma q7u {f:ℂ → ℂ} {z:ℂ} (h:AnalyticAt ℂ f z) (n:ℕ) :
   AnalyticAt ℂ (iteratedDeriv n f) z:= by
 induction n with
 | zero => simpa using h
 | succ n ih => rw [iteratedDeriv_succ]; exact ih.deriv
lemma qg3 {f:ℂ → ℂ} {z a:ℂ}
   (hf:∀ t:ℝ, AnalyticAt ℂ f (z+a*t)) :
   ContDiff ℝ ⊤ (fun t:ℝ => f (z+a*t)):= by
 rw [contDiff_iff_contDiffAt]
 intro t
 have hr:ContDiffAt ℝ ⊤ (fun t:ℝ => (t:ℂ)) t:= Complex.ofRealCLM.contDiff.contDiffAt
 exact ((hf t).contDiffAt.restrict_scalars ℝ).comp t
   (contDiffAt_const.add (contDiffAt_const.mul hr))
lemma qcj {f:ℂ → ℂ} {z a:ℂ}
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
   have hd:= ((q7u (hf t) n).differentiableAt.hasDerivAt.comp t ha).const_mul (a^n)
   rw [iteratedDeriv_succ]
   simpa only [Function.comp_def,pow_succ,mul_assoc,mul_comm,mul_left_comm] using hd.deriv
def q2q (t:ℝ):ℝ:= (1+|t|)^(-(3/2:ℝ))
lemma q5c:Integrable q2q:= by
 change Integrable (fun t:ℝ => (1+|t|)^(-(3/2:ℝ)))
 simpa only [norm_eq_absR] using
   (integrable_one_add_norm (E:=ℝ) (by norm_num:(Module.finrank ℝ ℝ:ℝ) < 3/2))
lemma q4r {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*q2q t):Integrable g:= by
 exact (q5c.const_mul M).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall hb)
lemma q9a {g:ℝ → ℂ} {M:ℝ} (hg:Continuous g)
   (hb:∀ t, ‖g t‖ ≤ M*q2q t) :
   ∫ t, ‖g t‖ ≤ M*(∫ t, q2q t):= by
 rw [←integral_const_mul]
 exact integral_mono (q4r hg hb).norm
   (q5c.const_mul M) hb
lemma qgd {g:ℝ → ℂ} (hg:ContDiff ℝ ⊤ g)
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
lemma qek (σ:ℝ) (f:ℂ → ℂ) (a:ℂ) (x:ℝ) :
   mellinInv σ (fun s => a*f s) x=a*mellinInv σ f x:= by
 simp [mellinInv,smul_eq_mul,real_smul,mul_left_comm,integral_const_mul,mul_assoc]
lemma qdq {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (n:ℕ) :
   mellinInv σ (fun s => LSeries.term a s n/(s*(s+1))) y=
     if n=0 then 0 else a n*q0s ((n:ℝ)*y):= by
 by_cases hn:n=0
 · simp [hn,mellinInv]
 rw [if_neg hn]
 have hi:= qd2 hσ (mul_pos (cast_posN.mpr (pos_of_ne_zeroN hn)) hy)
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
lemma q3z {σ y:ℝ} (hy:0<y) (a:ℕ → ℂ) (n:ℕ) (t:ℝ) :
   ‖(y:ℂ)^(-((σ:ℂ)+t*I))*(LSeries.term a ((σ:ℂ)+t*I) n/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)))‖=
     (y^(-σ)*‖LSeries.term a (σ:ℂ) n‖)*‖1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))‖:= by
 simp only [norm_mul,norm_div,norm_one,norm_cpow_eq_rpow_re_of_pos hy,
   neg_re,add_re,ofReal_re,mul_re,ofReal_im,
   I_re,I_im,mul_zero,zero_mul,sub_self,add_zero,LSeries.norm_term_eq]
 ring
lemma q88 {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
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
   simp_rw [q3z hy]
   exact (q25 hσ).norm.const_mul _
 refine ⟨fun n => (integrable_norm_iff (hc n).aestronglyMeasurable).mp (hnorm n), ?_⟩
 simp_rw [q3z hy,integral_const_mul]
 exact (ha.norm.mul_left (y^(-σ))).mul_right _
lemma qbk {σ y:ℝ} (hσ:1≤σ) (hy:0<y)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) y=
     ∑' n:ℕ, if n=0 then 0 else a n*q0s ((n:ℝ)*y):= by
 obtain ⟨hi,hs⟩:= q88 hσ hy a ha
 have he:= integral_tsum_of_summable_integral_norm hi hs
 simp only [mellinInv,smul_eq_mul,real_smul]
 simp only [LSeries,←tsum_div_const,←tsum_mul_left]
 rw [←he,←tsum_mul_left]
 apply tsum_congr
 intro n
 exact qdq hσ hy a n
def q87 (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, a n*(1-(n:ℂ)/(x:ℂ))
lemma qew {x:ℝ} (hx:0<x) (a:ℕ → ℂ) :
   (∑' n:ℕ, if n=0 then 0 else a n*q0s ((n:ℝ)*(1/x)))=q87 a x:= by
 classical
 rw [tsum_eq_sum (s:=IocF 0 ⌊x⌋₊)]
 · apply sum_congr rfl
   intro n hn
   obtain ⟨hn0,hnx⟩:= memIocF.mp hn
   have hn0':(0:ℝ)<n:= by exact_mod_cast hn0
   have hnx':(n:ℝ)≤x:= (le_floor_iff hx.le).mp hnx
   have hm0:0<(n:ℝ)*(1/x):= mul_pos hn0' (one_div_pos.mpr hx)
   have hm1:(n:ℝ)*(1/x)≤1:= by rw [mul_one_div]; exact (div_le_one hx).mpr hnx'
   rw [if_neg (by omega:n≠0),q0s,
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
   rw [if_neg hn0,q0s,
     Set.indicator_of_notMem (show (n:ℝ)*(1/x)∉Ioc (0:ℝ) 1 from fun h => hm1 h.2),mul_zero]
lemma qfe {σ x:ℝ} (hσ:1≤σ) (hx:0<x)
   (a:ℕ → ℂ) (ha:LSeriesSummable a (σ:ℂ)) :
   mellinInv σ (fun s => LSeries a s/(s*(s+1))) (1/x)=q87 a x:= by
 rw [qbk hσ (one_div_pos.mpr hx) a ha,qew hx]
open Complex Real Set MeasureTheory Filter Topology
def q21 (y:ℝ):ℂ :=
 (1/2:ℂ)*((y:ℂ)^(-1:ℂ)*q0s y-q0s y)
lemma q4q {s:ℂ} (hs:1<s.re) :
   HasMellin q21 s (1/((s-1)*s*(s+1))):= by
 have h₀:= q31 (s:=s) (by linarith)
 have h₁:= q31 (s:=s+(-1)) (by simp; linarith)
 have hshift:MellinConvergent (fun t:ℝ => (t:ℂ)^(-1:ℂ) • q0s t) s :=
   MellinConvergent.cpow_smul.mpr h₁.1
 have hm:= mellin_cpow_smul q0s s (-1)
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
 change HasMellin (fun t:ℝ => (1/2:ℂ)*((t:ℂ)^(-1:ℂ)*q0s t-q0s t)) s _
 simpa only [smul_eq_mul] using hhalf
lemma q81 {y:ℝ} (hy:0<y) :
   ContinuousAt q21 y:= by
 apply continuousAt_const.mul
 apply ContinuousAt.sub _ (q3e hy)
 apply ContinuousAt.mul _ (q3e hy)
 simp only [Complex.cpow_neg_one]
 have hr:ContinuousAt (fun t:ℝ => (t:ℂ)) y:= continuous_ofReal.continuousAt
 exact hr.inv₀ (ofReal_ne_zero.mpr hy.ne')
lemma q3y {σ:ℝ} (hσ:1<σ) :
   VerticalIntegrable (fun s:ℂ => 1/((s-1)*s*(s+1))) σ:= by
 have hn (t:ℝ):((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1)≠0:= by
   apply mul_ne_zero
   · apply mul_ne_zero
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
     · intro h; have:= congrArg Complex.re h; simp at this; linarith
   · intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hc:Continuous (fun t:ℝ => 1/(((σ:ℂ)+t*I-1)*((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))) :=
   continuous_const.div (by fun_prop) hn
 apply ((q25 hσ.le).norm.const_mul (1/(σ-1))).mono'
   hc.aestronglyMeasurable
 filter_upwards [] with t
 rw [norm_div,norm_one,norm_mul,norm_mul]
 have hl:σ-1 ≤ ‖(σ:ℂ)+t*I-1‖:= by simpa using re_le_norm ((σ:ℂ)+t*I-1)
 have hn0:0<‖(σ:ℂ)+t*I-1‖:= lt_of_lt_of_le (by linarith) hl
 have hh:1/‖(σ:ℂ)+t*I-1‖ ≤ 1/(σ-1):= one_div_le_one_div_of_le (by linarith) hl
 simpa only [norm_div,norm_one,norm_mul,div_eq_mul_inv,mul_inv_rev,norm_inv,mul_assoc,mul_comm,mul_left_comm,one_mul,mul_one]
   using mulRight_le hh (norm_nonneg (1/(((σ:ℂ)+t*I)*((σ:ℂ)+t*I+1))))
lemma qen {σ y:ℝ} (hσ:1<σ) (hy:0<y) :
   mellinInv σ (fun s:ℂ => 1/((s-1)*s*(s+1))) y=q21 y:= by
 have hm (t:ℝ):mellin q21 (σ+t*I)=1/((σ+t*I-1)*(σ+t*I)*(σ+t*I+1)) :=
   (q4q (by simpa using hσ)).2
 have hf:VerticalIntegrable (mellin q21) σ:= by
   unfold VerticalIntegrable
   simp_rw [hm]
   exact q3y hσ
 rw [←mellinInv_mellin_eq σ q21 hy
   (q4q (by simpa using hσ)).1 hf (q81 hy)]
 simp only [mellinInv,hm]
lemma qem {x:ℝ} (hx:1≤x) :
   q21 (1/x)=((x/2-1+1/(2*x):ℝ):ℂ):= by
 have hx0:0<x:= by linarith
 have hy:0<1/x:= one_div_pos.mpr hx0
 have hy1:1/x≤1:= (div_le_one hx0).mpr hx
 rw [q21,q9s hy,max_eq_left (by linarith:0≤1-1/x)]
 simp only [Complex.cpow_neg_one,Complex.ofReal_div,ofReal_one,inv_div,div_one,
   ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat]
 have hn:(x:ℂ)≠0:= ofReal_ne_zero.mpr hx0.ne'
 field_simp
 ring
lemma q7o {σ y:ℝ} (hy:0<y) {f:ℂ → ℂ}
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
lemma q55 {σ y:ℝ} (hy:0<y) {f g:ℂ → ℂ}
   (hf:VerticalIntegrable f σ) (hg:VerticalIntegrable g σ) :
   mellinInv σ (fun s => f s+g s) y=mellinInv σ f y+mellinInv σ g y:= by
 simp only [mellinInv,smul_eq_mul,real_smul,mul_add]
 rw [integral_add (q7o hy hf) (q7o hy hg),mul_add]
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform

end

section

open Complex Real Set MeasureTheory Filter Topology
open Complex Filter Topology
open Complex Filter Topology MeasureTheory
open scoped FourierTransform
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open Complex Real Set MeasureTheory Filter Topology
open scoped FourierTransform
def q1c {q:ℕ} [NeZero q] (χ:q00 q)
   (σ t:ℝ):ℂ:= q1x (q05 χ) (σ+2*π*t*I)
lemma q4t {q:ℕ} [NeZero q] (χ:q00 q)
   {σ:ℝ} (hσ:1≤σ):ContDiff ℝ ⊤ (q1c χ σ):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (q1x (q05 χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply q3l
   simpa using hσ
 convert qg3 h using 1
 ext t
 dsimp [q1c]
 congr 1
 ring
lemma q6s {q:ℕ} [NeZero q] (χ:q00 q)
   {σ:ℝ} (hσ:1≤σ) (n:ℕ) (t:ℝ) :
   iteratedDeriv n (q1c χ σ) t=
     ((2:ℂ)*π*I)^n*iteratedDeriv n (q1x (q05 χ)) (σ+2*π*t*I):= by
 have h:∀ t:ℝ, AnalyticAt ℂ (q1x (q05 χ)) ((σ:ℂ)+(2*π*I)*(t:ℂ)):= by
   intro t
   apply q3l
   simpa using hσ
 have he:q1c χ σ=(fun t:ℝ => q1x (q05 χ) ((σ:ℂ)+(2*π*I)*(t:ℂ))):= by
   ext t
   dsimp [q1c]
   congr 1
   ring
 simpa only [he,mul_assoc,mul_comm,mul_left_comm] using congrFun (qcj h n) t
lemma q67 (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q), χ.IsPrimitive →
     ∀ σ t:ℝ, 1≤σ → σ≤2 →
       ‖iteratedDeriv n (q1c χ σ) t‖ ≤
         (D*((q:ℝ)+2)^(1/2:ℝ))*q2q t:= by
 obtain ⟨D,hD,hb⟩:= qer n
 refine ⟨(2*π)^n*D,by positivity,?_⟩
 intro q _ χ hp σ t hσ hσ2
 have he:(σ:ℂ)+2*π*t*I=(σ:ℂ)+I*((2*π*t:ℝ):ℂ):= by push_cast; ring
 rw [q6s χ hσ,norm_mul,norm_pow,he]
 have hc:‖(2:ℂ)*π*I‖=2*π:= by simp [abs_of_pos pi_pos]
 rw [hc]
 have ht:(|2*π*t|+2)^(-(3/2:ℝ)) ≤ q2q t:= by
   dsimp [q2q]
   apply rpow_le_rpow_of_nonpos (by positivity)
   · rw [abs_mul,abs_mul,abs_of_pos pi_pos]
     norm_num
     nlinarith [abs_nonneg t,pi_gt_three]
   · norm_num
 calc
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*(|2*π*t|+2)^(-(3/2:ℝ))) :=
     mulLeft_le (hb q χ hp σ (2*π*t) hσ hσ2) (by positivity)
   _ ≤ (2*π)^n*(D*((q:ℝ)+2)^(1/2:ℝ)*q2q t):= by gcongr
   _ = _:= by ring
lemma q4a {q:ℕ} [NeZero q] (χ:q00 q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) (n:ℕ) :
   Integrable (iteratedDeriv n (q1c χ σ)):= by
 obtain ⟨D,hD,hb⟩:= q67 n
 exact q4r
   ((q4t χ hσ).continuous_iteratedDeriv n (by simp))
   (hb q χ hp σ · hσ hσ2)
lemma qao (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1≤σ → σ≤2 → 1<x →
       ‖mellinInv σ (q1x (q05 χ)) (1/x)‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n:= by
 obtain ⟨D,hD,hb⟩:= q67 n
 let J:ℝ:= ∫ t, q2q t
 refine ⟨D*(|J|+1),by dsimp [J]; positivity,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have hx0:0<x:= by linarith
 have hlog:0<realLog x:= log_posR hx
 have hi:= q4a χ hp hσ hσ2
 have hg:= q4t χ hσ
 have hb':(∫ t, ‖iteratedDeriv n (q1c χ σ) t‖) ≤ D*((q:ℝ)+2)^(1/2:ℝ)*J :=
   q9a (hg.continuous_iteratedDeriv n (by simp)) (hb q χ hp σ · hσ hσ2)
 have hf:= qgd hg hi n hb' (u:=realLog x) (by rwa [abs_of_pos hlog])
 rw [mellinInv_eq_fourierInv σ _ (one_div_pos.mpr hx0),norm_smul,
   norm_cpow_eq_rpow_re_of_pos (one_div_pos.mpr hx0)]
 have he:-(realLog (1/x))=realLog x:= by simp
 rw [he]
 change (1/x)^(-σ)*‖𝓕⁻ (q1c χ σ) (realLog x)‖ ≤ _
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
def q1o {q:ℕ} (χ:q00 q) (n:ℕ):ℂ :=
 χ (n:ZMod q)*(mangoldt n:ℂ)
def q2g {q:ℕ} (χ:q00 q):ℂ:= by
 classical
 exact if χ=1 then 1 else 0
lemma qbz {q:ℕ} (χ:q00 q):‖q2g χ‖≤1:= by
 unfold q2g
 split_ifs <;> norm_num
lemma qgh {q:ℕ} (χ:q00 q) {s:ℂ} (hs:1<s.re) :
   LSeriesSummable (q1o χ) s:= DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs
lemma qeu {q:ℕ} [NeZero q] (χ:q00 q) (n:ℕ) :
   ‖q1o χ n‖≤realLog n:= by
 rw [q1o,norm_mul,norm_real,norm_eq_absR,
   abs_of_nonneg vonMangoldt_nonneg]
 exact (mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one _)).trans
   ArithmeticFunction.vonMangoldt_le_log
lemma qev {q:ℕ} [NeZero q] (χ:q00 q) {s:ℂ} (hs:1<s.re) :
   LSeries (q1o χ) s/(s*(s+1))=
     q1x (q05 χ) s+q2g χ*(1/((s-1)*s*(s+1))):= by
 have he:= q83 χ hs
 change q1g χ s=LSeries (q1o χ) s-_ at he
 have hlog:q1x (q05 χ) s=q1g χ s/(s*(s+1)):= rfl
 have hs0:s≠0:= by intro h; simp [h] at hs; norm_num at hs
 have hs1:s-1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 have hs2:s+1≠0:= by intro h; have:= congrArg Complex.re h; simp at this; linarith
 rw [hlog,he,q2g]
 split_ifs <;> field_simp <;> ring
lemma q8n {q:ℕ} [NeZero q] (χ:q00 q)
   (hp:χ.IsPrimitive) {σ:ℝ} (hσ:1≤σ) (hσ2:σ≤2) :
   VerticalIntegrable (q1x (q05 χ)) σ:= by
 have hπ:(2*π:ℝ)≠0:= by positivity
 have hi:= (q4a χ hp hσ hσ2 0).comp_mul_left' (inv_ne_zero hπ)
 simp only [iteratedDeriv_zero] at hi
 have he:(fun t:ℝ => q1c χ σ ((2*π)⁻¹*t))=
     (fun t:ℝ => q1x (q05 χ) (σ+t*I)):= by
   ext t
   dsimp [q1c]
   congr 1
   push_cast
   field_simp
 rwa [he] at hi
lemma qdv {q:ℕ} [NeZero q] (χ:q00 q)
   (hp:χ.IsPrimitive) {σ x:ℝ} (hσ:1<σ) (hσ2:σ≤2) (hx:0<x) :
   mellinInv σ (q1x (q05 χ)) (1/x)=
     q87 (q1o χ) x-q2g χ*q21 (1/x):= by
 have he:q87 (q1o χ) x=
     mellinInv σ (q1x (q05 χ)) (1/x)+q2g χ*q21 (1/x):= by
   rw [←qfe hσ.le hx _ (qgh χ (by simpa using hσ))]
   calc
     _ = mellinInv σ (fun s => q1x (q05 χ) s+
         q2g χ*(1/((s-1)*s*(s+1)))) (1/x):= by
       unfold mellinInv
       congr 1
       apply integral_congr_ae
       filter_upwards [] with t
       rw [qev χ (by simpa using hσ)]
     _ = mellinInv σ (q1x (q05 χ)) (1/x)+
         mellinInv σ (fun s => q2g χ*(1/((s-1)*s*(s+1)))) (1/x) :=
       q55 (one_div_pos.mpr hx)
         (q8n χ hp hσ.le hσ2) ((q3y hσ).const_mul _)
     _ = _:= by rw [qek,qen hσ (one_div_pos.mpr hx)]
 linear_combination -he
lemma qca (n:ℕ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q), χ.IsPrimitive →
     ∀ σ x:ℝ, 1<σ → σ≤2 → 1<x →
       ‖q87 (q1o χ) x-q2g χ*(x:ℂ)/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^σ/(realLog x)^n+1:= by
 obtain ⟨D,hD,hb⟩:= qao n
 refine ⟨D,hD,?_⟩
 intro q _ χ hp σ x hσ hσ2 hx
 have he:= qdv χ hp hσ hσ2 (by linarith:0<x)
 rw [qem hx.le] at he
 have he':q87 (q1o χ) x-q2g χ*(x:ℂ)/2=
     mellinInv σ (q1x (q05 χ)) (1/x)+q2g χ*((-1+1/(2*x):ℝ):ℂ):= by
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
 exact (mul_le_mul (qbz χ) ht (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
open Complex Real Set MeasureTheory Filter Topology
def q2u (a:ℕ → ℂ) (x:ℝ):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊, ((x-(n:ℝ):ℝ):ℂ)*a n
lemma qdd {x h:ℝ} (hh:0≤h) (a:ℕ → ℂ) :
   q2u a (x+h)-q2u a x=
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
 unfold q2u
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
lemma qde {x h L:ℝ} (hx:0≤x) (hh:0≤h) (hL:0≤L)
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
lemma qfb {x h L:ℝ} (hx:0≤x) (hh:0<h) (hL:0≤L)
   (a:ℕ → ℂ) (δ:ℂ) (ha:∀ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ‖a n‖≤L) :
   ‖(∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ)‖ ≤
     (‖q2u a (x+h)-δ*((x+h:ℝ):ℂ)^2/2‖+
       ‖q2u a x-δ*(x:ℂ)^2/2‖)/h+(h+1)*L+‖δ‖*h/2:= by
 let T:= ∑ n∈IocF ⌊x⌋₊ ⌊x+h⌋₊, ((x+h-(n:ℝ):ℝ):ℂ)*a n
 let E (y:ℝ):= q2u a y-δ*(y:ℂ)^2/2
 have he:(h:ℂ)*((∑ n∈IocF 0 ⌊x⌋₊, a n)-δ*(x:ℂ))=
     (E (x+h)-E x)-T+δ*(h:ℂ)^2/2:= by
   have hd:= qdd (x:=x) hh.le a
   change q2u a (x+h)-q2u a x = _+T at hd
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
       have hT:‖T‖≤(h+1)*(h*L):= qde hx hh.le hL a ha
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
lemma q9l (a:ℕ → ℂ) {x:ℝ} (hx:0<x) :
   q2u a x=(x:ℂ)*q87 a x:= by
 unfold q2u q87
 rw [mul_sum]
 apply sum_congr rfl
 intro n hn
 have hx0:(x:ℂ)≠0:= by exact_mod_cast hx.ne'
 push_cast
 field_simp
lemma qe0 {x:ℝ} (hx:1<x) :
   x^(1+1/realLog x)=Real.exp 1*x:= by
 have hx0:0<x:= by linarith
 have hlog:realLog x≠0:= (log_posR hx).ne'
 rw [rpow_add hx0,rpow_one,rpow_def_of_pos hx0]
 rw [mul_one_div_cancel hlog]
 ring
lemma qcy (a:ℝ) :
   ∃ D:ℝ, 0<D ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q), χ.IsPrimitive →
     ∀ x:ℝ, 1<x → 1≤realLog x →
       ‖q2u (q1o χ) x-q2g χ*(x:ℂ)^2/2‖ ≤
         D*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-a)+x:= by
 obtain ⟨D,hD,hb⟩:= qca ⌈a⌉₊
 refine ⟨D*Real.exp 1,by positivity,?_⟩
 intro q _ χ hp x hx hL
 have hx0:0<x:= by linarith
 have hlog:0<realLog x:= log_posR hx
 have hσ:1<1+1/realLog x:= by linarith [one_div_pos.mpr hlog]
 have hσ2:1+1/realLog x≤2:= by
   have:1/realLog x≤1:= (div_le_one hlog).mpr hL
   linarith
 have he:q2u (q1o χ) x-q2g χ*(x:ℂ)^2/2=
     (x:ℂ)*(q87 (q1o χ) x-q2g χ*(x:ℂ)/2):= by
   rw [q9l _ hx0]
   ring
 rw [he,norm_mul,norm_real,norm_eq_absR,abs_of_pos hx0]
 calc
   _ ≤ x*(D*((q:ℝ)+2)^(1/2:ℝ)*x^(1+1/realLog x)/(realLog x)^⌈a⌉₊+1) :=
     mulLeft_le (hb q χ hp _ x hσ hσ2 hx) hx0.le
   _ = D*Real.exp 1*((q:ℝ)+2)^(1/2:ℝ)*x^2*(realLog x)^(-(⌈a⌉₊:ℝ))+x:= by
     rw [qe0 hx,rpow_neg hlog.le,rpow_natCast]
     ring
   _ ≤ _:= by
     have hn:a≤(⌈a⌉₊:ℝ):= le_ceil a
     gcongr

end

section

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
lemma qax (A B:ℝ) (hA:0<A) (hB:0<B) :
   ∃ M:ℝ, 0<M ∧ ∀ (q:ℕ) [NeZero q] (χ:q00 q), χ.IsPrimitive →
     ∀ x:ℝ, 2≤x → 1≤realLog x → (realLog x)^(2*A+2)≤x →
       (q:ℝ)≤(realLog x)^B →
       ‖q04 x χ‖≤M*x*(realLog x)^(-A):= by
 obtain ⟨D,hD,hb⟩:= qcy (B+2*A+2)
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
 let E (y:ℝ):= ‖q2u (q1o χ) y-q2g χ*(y:ℂ)^2/2‖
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
     ‖q1o χ n‖≤2*L:= by
   have hn0:0<(n:ℝ):= by exact_mod_cast (show 0<n by have:= (memIocF.mp hn).1; omega)
   have hnx:(n:ℝ)≤x+h:= (le_floor_iff (by linarith:0≤x+h)).mp (memIocF.mp hn).2
   exact (qeu χ n).trans ((log_le_log hn0 hnx).trans hLy2)
 have heq:q04 x χ=
     (∑ n∈IocF 0 ⌊x⌋₊, q1o χ n)-q2g χ*(x:ℂ):= by
   classical
   simp only [q04,q1n,q1o,q2g]
   split_ifs <;> simp
 rw [heq]
 have hu:= qfb hx0.le hh0 (show 0≤2*L by positivity)
   (q1o χ) (q2g χ) hcoeff
 change _≤(E (x+h)+E x)/h+(h+1)*(2*L)+‖q2g χ‖*h/2 at hu
 have hδ:‖q2g χ‖*h/2≤h:= by
   have:= mulRight_le (qbz χ) hh0.le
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
   _ ≤ (E (x+h)+E x)/h+(h+1)*(2*L)+‖q2g χ‖*h/2:= hu
   _ ≤ (15*D*x*L^(-A)+3*x*L^(-A))+4*x*L^(-A)+x*L^(-A) :=
     add_le_add (add_le_add herr (htail.trans htail')) (hδ.trans hsmall)
   _ = _:= by ring
lemma qhi:qez:= by
 intro A B hA hB
 obtain ⟨M,hM,hb⟩:= qax A B hA hB
 have hevent:∀ᶠ x:ℝ in atTop, 2≤x ∧ 1≤realLog x ∧ (realLog x)^(2*A+2)≤x:= by
   filter_upwards [eventually_ge_atTop (2:ℝ),eventually_ge_atTop (Real.exp 1),
     q46 (2*A+2) (by norm_num:(0:ℝ)<1)] with x hx hex hp
   refine ⟨hx,?_,by simpa only [rpow_one] using hp⟩
   rw [←Real.log_exp (1:ℝ)]
   exact log_le_log (Real.exp_pos _) hex
 obtain ⟨x₀,hx₀⟩:= eventually_atTop.mp hevent
 refine ⟨M,hM,max x₀ 2,by have:= le_max_right x₀ (2:ℝ); linarith,?_⟩
 intro x hx d hd hdlog χ hχ
 let:NeZero d:= ⟨ne_of_gt hd⟩
 obtain ⟨hx2,hlog,hpower⟩:= hx₀ x ((le_max_left _ _).trans hx)
 exact hb d χ hχ x hx2 hlog hpower hdlog
lemma qf1:q5i :=
 q53 qhi

end

end OAI.LargePrimeGaps

open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
namespace PrimeCluster

lemma qhx {x:ℝ} (hx:2 ≤ x) {q c:ℕ} (hc:c < q)
   (hcop:c.Coprime q) :
   |(∑ p ∈ (range (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p % q = c), realLog p) -
       x/q.totient| ≤ (q0l x q:ℝ)+2*√x*realLog x:= by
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
     q1v mangoldt ⌊x⌋₊ q c:= by
   rw [← hsum]
   exact sum_filter_add_sum_filter_not s Nat.Prime _
 have hsup:|q1v mangoldt ⌊x⌋₊ q c-x/q.totient| ≤
     (q0l x q:ℝ):= by
   have h:= Finset.le_sup (f:= fun r => if Nat.Coprime r q then
     NNReal.mk |q1v mangoldt ⌊x⌋₊ q r-x/q.totient|
       (abs_nonneg _) else 0) (mem_range.mpr hc)
   simpa only [if_pos hcop, NNReal.coe_mk, q0l] using NNReal.coe_le_coe.mpr h
 change |(∑ p ∈ P, realLog p)-x/q.totient| ≤ _
 rw [abs_le] at hsup ⊢
 constructor <;> linarith only [hsup.1, hsup.2, hsplit, hD, hD0]


def qh9:Prop :=
 ∀ r:ℕ, ∃ k:ℕ, ∀ (H:Finset ℕ) (M b:ℕ), k ≤ H.card → 0 < M →
   (∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M*x+b+a) →
   ∀ N:ℕ, ∃ x, N < x ∧ r ≤ (H.filter fun a => (M*x+b+a).Prime).card

end PrimeCluster

namespace MaynardH2

open scoped BigOperators

lemma qgr (n:ℕ) :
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

lemma qg1 (B:ℕ) (hB:1 ≤ B) :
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

lemma q7a {k L:ℕ} (hL:1 ≤ L) (m:Fin k)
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

lemma qbj (M_target:ℝ) (B k L:ℕ)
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
 have hS0_bounds:= qg1 B hB1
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
           = ∏ _i ∈ Sm, ∑ b:Fin L, (g b)^2:= q7a hL1 m (fun _ b => (g b)^2)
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
             rw [q7a hL1 m w]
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
             rw [q7a hL1 m w]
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

lemma qf5 (M_target:ℝ) :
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
   have h1:= qgr n
   have h2:16*max M_target 0+32 ≤ (n:ℝ):= by
     calc 16*max M_target 0+32
         ≤ (ceil (16*max M_target 0+32):ℝ):= le_ceil _
       _ ≤ (n:ℝ):= by exact_mod_cast le_max_right 2 _
   linarith
 let k:ℕ:= 4*B
 let L:ℕ:= ceil (2*(k:ℝ) *
   ((∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)) /
    (∑ j ∈ rangeF B, (1:ℝ)/((j+1:ℕ):ℝ)^2)))+B
 obtain ⟨hk1, hL1, c, hc⟩:= qbj M_target B k L hB4 rfl hS1_gt rfl
 exact ⟨k, L, hk1, hL1, c, hc⟩

open scoped BigOperators ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction

def qa3:ArithmeticFunction ℝ :=
 ⟨fun n => (n:ℝ)⁻¹, by simp⟩

lemma qhr (a b:ℕ) :
   qa3 (a*b) = qa3 a*qa3 b:= by
 change ((↑(a*b):ℝ))⁻¹ = (a:ℝ)⁻¹*(b:ℝ)⁻¹
 rw [cast_mul, mul_inv]

lemma qhz:qa3.IsMultiplicative :=
 ⟨by simp [qa3], fun {_ _} _ => qhr _ _⟩

lemma qcc (f g:ArithmeticFunction ℝ) :
   (f*g).pmul qa3 = f.pmul qa3*g.pmul qa3:= by
 ext n
 simp only [pmul_apply, mul_apply, sum_mul]
 refine sum_congr rfl (fun x hx => ?_)
 rw [← (mem_divisorsAntidiagonal.mp hx).1, qhr]
 ring

def q19 (W:ℕ):ArithmeticFunction ℝ:= by
 classical
 exact ⟨fun n => if Squarefree n ∧ n.Coprime W then ((n.totient:ℝ))⁻¹ else 0, by simp⟩

lemma qa5 (W:ℕ):(q19 W).IsMultiplicative:= by
 classical
 refine ⟨by simp [q19], ?_⟩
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

def q3t (W:ℕ):ArithmeticFunction ℝ :=
 ((μ:ArithmeticFunction ℝ).pmul qa3)*q19 W

lemma q9p (W:ℕ):(q3t W).IsMultiplicative :=
 (isMultiplicative_moebius.intCast.pmul qhz).mul (qa5 W)

lemma qel (W:ℕ) :
   q3t W*qa3 = q19 W:= by
 have hzeta:(ζ:ArithmeticFunction ℝ).pmul qa3 = qa3:= zeta_pmul _
 have hone:(1:ArithmeticFunction ℝ).pmul qa3 = 1:= by
   ext n
   rw [pmul_apply]
   by_cases hn:n = 1 <;> simp [hn, one_apply, qa3]
 have hinv:(μ:ArithmeticFunction ℝ).pmul qa3*qa3 = 1:= by
   calc
     _ = (μ:ArithmeticFunction ℝ).pmul qa3*(ζ:ArithmeticFunction ℝ).pmul qa3:= by rw [hzeta]
     _ = 1:= by rw [← qcc, coe_moebius_mul_coe_zeta, hone]
 rw [q3t, mul_right_comm, hinv, one_mul]

lemma q96 (f g:ArithmeticFunction ℝ) {p:ℕ}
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

lemma q3u (W:ℕ) {p:ℕ} (hp:p.Prime) (k:ℕ) :
   q3t W (p^(k+1)) =
     q19 W (p^(k+1))-qa3 p*q19 W (p^k):= by
 unfold q3t
 rw [q96 _ _ hp k]
 · rw [pmul_apply, intCoe_apply, moebius_apply_prime hp, Int.cast_neg, Int.cast_one]
   ring
 · rw [pmul_apply]
   simp [qa3]
 · intro j hj
   rw [pmul_apply, intCoe_apply, moebius_apply_prime_pow hp (by omega), if_neg (by omega),
     Int.cast_zero, zero_mul]

lemma qhj (W:ℕ):q19 W 1 = 1 :=
 (qa5 W).1

lemma q8x (W:ℕ) {p:ℕ} (hp:p.Prime) :
   q19 W p = if p ∣ W then 0 else ((p:ℝ)-1)⁻¹:= by
 classical
 unfold q19
 change (if Squarefree p ∧ p.Coprime W then (↑p.totient:ℝ)⁻¹ else 0) = _
 rw [Nat.totient_prime hp, cast_subN hp.one_le, cast_one]
 by_cases h:p ∣ W
 · simp only [if_pos h, if_neg (fun hc:Squarefree p ∧ p.Coprime W =>
     (hp.coprime_iff_not_dvd.mp hc.2) h)]
 · rw [if_neg h, if_pos ⟨hp.squarefree, hp.coprime_iff_not_dvd.mpr h⟩]

lemma q57 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:2 ≤ k) :
   q19 W (p^k) = 0:= by
 have hsf:¬ Squarefree (p^k):= by
   rw [Nat.squarefree_pow_iff hp.ne_one (by omega)]
   exact fun h => by omega
 simp [q19, hsf]

lemma qbm (W:ℕ) {p:ℕ} (hp:p.Prime) :
   q3t W p =
     if p ∣ W then-(p:ℝ)⁻¹ else ((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 have h:= q3u W hp 0
 simp only [pow_zero, zero_add, pow_one] at h
 rw [h, qhj, mul_one, q8x W hp]
 change (if p ∣ W then 0 else ((p:ℝ)-1)⁻¹)-(p:ℝ)⁻¹ = _
 by_cases hd:p ∣ W
 · simp [hd]
 · rw [if_neg hd, if_neg hd]
   have hp':(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
   have ha:(p:ℝ) ≠ 0:= by linarith
   have hb:(p:ℝ)-1 ≠ 0:= by linarith
   field_simp
   ring

lemma q79 (W:ℕ) {p:ℕ} (hp:p.Prime) :
   q3t W (p^2) =
     if p ∣ W then 0 else-((p:ℝ)*((p:ℝ)-1))⁻¹:= by
 rw [show (2:ℕ) = 1+1 by rfl, q3u W hp,
   q57 W hp (by decide), pow_one, q8x W hp]
 change 0-(p:ℝ)⁻¹*(if p ∣ W then 0 else ((p:ℝ)-1)⁻¹) = _
 by_cases hd:p ∣ W <;> simp [hd, mul_comm]

lemma q4i (W:ℕ) {p k:ℕ}
   (hp:p.Prime) (hk:3 ≤ k):q3t W (p^k) = 0:= by
 obtain ⟨j, rfl⟩:= Nat.exists_eq_succ_of_ne_zero (by omega:k ≠ 0)
 rw [q3u W hp, q57 W hp (by omega),
   q57 W hp (by omega), mul_zero, sub_zero]

lemma q3f {f:ℕ → ℝ} {p:ℕ}
   (hf:∀ k, 3 ≤ k → f (p^k) = 0) :
   Summable (fun k:ℕ => f (p^k)) ∧
   (∑' k:ℕ, f (p^k)) = f 1+f p+f (p^2):= by
 have hzero:∀ k ∉ rangeF 3, f (p^k) = 0 :=
   fun k hk => hf k (by simpa using hk)
 refine ⟨summable_of_ne_finset_zero hzero, ?_⟩
 rw [tsum_eq_sum hzero]
 simp [sum_range_succ]

lemma q9o (W:ℕ) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, q3t W (p^k)) =
     if p ∣ W then 1-(p:ℝ)⁻¹ else 1:= by
 rw [(q3f (fun _ hk => q4i W hp hk)).2,
   (q9p W).1, qbm W hp, q79 W hp]
 by_cases hd:p ∣ W <;> simp [hd, sub_eq_add_neg]

lemma qb6 {f:ℕ → ℝ} (hf₀:f 0 = 0) (hf₁:f 1 = 1)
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

def q2j (W n:ℕ):ℝ :=
 |q3t W n| *(n:ℝ)^(1/4:ℝ)

lemma qgv (W n:ℕ):0 ≤ q2j W n :=
 mul_nonneg (abs_nonneg _) (rpow_nonneg (cast_nonneg n) _)

lemma qg8 (W:ℕ):q2j W 1 = 1:= by simp [q2j, (q9p W).1]

lemma qht (W:ℕ) {a b:ℕ} (h:a.Coprime b) :
   q2j W (a*b) = q2j W a*q2j W b:= by
 rw [q2j, q2j, q2j,
   (q9p W).2 h, abs_mul, cast_mul,
   mul_rpow (cast_nonneg a) (cast_nonneg b)]
 ring

lemma q70 (W:ℕ) {p k:ℕ} (hp:p.Prime) (hk:3 ≤ k) :
   q2j W (p^k) = 0:= by
 simp [q2j, q4i W hp hk]

lemma qck {W:ℕ} (hW:0 < W) {p:ℕ} (hp:p.Prime) :
   (∑' k:ℕ, q2j W (p^k)) ≤
     1+max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
 rw [(q3f (fun _ hk => q70 W hp hk)).2,
   qg8]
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
 · simp only [q2j, qbm W hp, q79 W hp,
     if_pos hd, abs_neg, abs_of_pos (inv_pos.mpr hp0), abs_zero, zero_mul, add_zero]
   have hpW:(p:ℝ) ≤ W:= by exact_mod_cast le_of_dvdN hW hd
   have he:(p:ℝ)⁻¹*(p:ℝ)^(1/2:ℝ) = (p:ℝ)*(p:ℝ)^(-3/2:ℝ):= by
     conv_lhs => rw [← Real.rpow_neg_one, ← rpow_add hp0]
     rw [show (-1:ℝ)+1/2 = 1+-3/2 by norm_num, rpow_add hp0, rpow_one]
   have h:= (mulLeft_le hpow (inv_nonneg.mpr hp0.le)).trans
     (he.trans_le (mulRight_le (hpW.trans (le_max_right (4:ℝ) _)) hnn))
   linarith
 · rw [show q2j W p =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/4:ℝ) by
     rw [q2j, qbm W hp, if_neg hd,
       abs_of_pos (inv_pos.mpr (mul_pos hp0 ha))]]
   rw [show q2j W (p^2) =
       ((p:ℝ)*((p:ℝ)-1))⁻¹*(p:ℝ)^(1/2:ℝ) by
     rw [q2j, q79 W hp, if_neg hd, abs_neg,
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

lemma qhk {W:ℕ} (hW:0 < W) :
   Summable (q2j W):= by
 apply qb6 (by simp [q2j]) (qg8 W)
   (qgv W) (fun h => qht W h)
   (b:= fun p:ℕ => max 4 (W:ℝ)*(p:ℝ)^(-3/2:ℝ))
 · exact fun n => mul_nonneg (le_trans (by norm_num) (le_max_left _ _))
     (rpow_nonneg (cast_nonneg n) _)
 · exact (Real.summable_nat_rpow.mpr (by norm_num)).mul_left _
 · exact fun _ hp => (q3f
     (fun _ hk => q70 W hp hk)).1
 · exact fun _ hp => qck hW hp

lemma q8r {W:ℕ} (hW:0 < W) :
   Summable (fun n:ℕ => |q3t W n| *(1+realLog n)):= by
 refine ((qhk hW).mul_left 5).of_nonneg_of_le
   (fun n => mul_nonneg (abs_nonneg _) (by linarith [log_natCast_nonneg n])) ?_
 intro n
 by_cases hn:n = 0
 · subst n
   simp [q2j]
 have hn1:(1:ℝ) ≤ n:= by exact_mod_cast one_le_iff_ne_zeroN.mpr hn
 have hr:= rpow_le_rpow_of_exponent_le hn1 (show (0:ℝ) ≤ 1/4 by norm_num)
 rw [rpow_zero] at hr
 have hl:= Real.log_natCast_le_rpow_div n (show (0:ℝ) < 1/4 by norm_num)
 unfold q2j
 rw [mul_left_comm]
 exact mulLeft_le (by linarith) (abs_nonneg _)

lemma qat {W:ℕ} (hW:0 < W) :
   Summable (fun n:ℕ => ‖q3t W n‖):= by
 refine (q8r hW).of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
 rw [norm_eq_absR]
 conv_lhs => rw [← mul_one |q3t W n|]
 exact mulLeft_le (by linarith [log_natCast_nonneg n]) (abs_nonneg _)

lemma qau {W:ℕ} (hW:0 < W) :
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

lemma qhp {W:ℕ} (hW:0 < W) :
   (∑' n:ℕ, q3t W n) = (W.totient:ℝ)/W:= by
 have ht:= (q9p W).eulerProduct (qat hW)
 have he:(fun N:ℕ => ∏ p ∈ N.primesBelow, ∑' k:ℕ, q3t W (p^k))
     =ᶠ[atTop] (fun _ => (W.totient:ℝ)/W):= by
   filter_upwards [eventually_gt_atTop W] with N hN
   rw [← qau hW]
   have hsub:W.primeFactors ⊆ N.primesBelow:= by
     intro p hp
     obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
     exact Nat.mem_primesBelow.mpr ⟨(le_of_dvdN hW hd).trans_lt hN, hpp⟩
   calc
     ∏ p ∈ N.primesBelow, ∑' k:ℕ, q3t W (p^k) =
         ∏ p ∈ W.primeFactors, ∑' k:ℕ, q3t W (p^k):= by
       symm
       refine Finset.prod_subset hsub (fun p hp hpW => ?_)
       have hpp:= Nat.prime_of_mem_primesBelow hp
       rw [q9o W hpp,
         if_neg (fun hd => hpW (mem_primeFactors.mpr ⟨hpp, hd, hW.ne'⟩))]
     _ = _:= prod_congr rfl (fun p hp => by
       obtain ⟨hpp, hd, _⟩:= mem_primeFactors.mp hp
       rw [q9o W hpp, if_pos hd])
 exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' he.symm)

lemma qhy (N:ℕ) :
   ∑ n ∈ IocF 0 N, qa3 n = (harmonic N:ℝ):= by
 rw [harmonic_eq_sum_Icc]
 simp only [Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
 rfl

lemma qf6 {x:ℝ} (hx:1 ≤ x) {n:ℕ} (hn:0 < n) :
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

lemma qb5 {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ x:ℝ, 1 ≤ x →
     |(∑ d ∈ IocF 0 ⌊x⌋₊, q19 W d) -
       (W.totient:ℝ)/W*realLog x| ≤ C:= by
 let g:= q3t W
 have hg:= q8r hW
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
 have he:(∑ d ∈ IocF 0 ⌊x⌋₊, q19 W d) = ∑' n, F n:= by
   rw [tsum_eq_sum hz, ← qel W, sum_Ioc_mul_eq_sum_sum]
   refine sum_congr rfl (fun n _ => ?_)
   change _ = g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)
   rw [qhy, Nat.floor_div_natCast]
 have hsum:= (qat hW).of_norm.mul_right (realLog x)
 rw [he, ← qhp hW, ← tsum_mul_right]
 rw [← (summable_of_ne_finset_zero hz).tsum_sub hsum]
 have hpoint:∀ n:ℕ,
     ‖F n-g n*realLog x‖ ≤ |g n| *(1+realLog n):= by
   intro n
   rw [norm_eq_absR]
   change |g n*(harmonic ⌊x/(n:ℝ)⌋₊:ℝ)-g n*realLog x| ≤ _
   rw [← mul_sub, abs_mul]
   by_cases hn:n = 0
   · simp [g, hn]
   exact mulLeft_le (qf6 hx (pos_of_ne_zeroN hn)) (abs_nonneg _)
 have hn:= hg.of_nonneg_of_le (fun n => norm_nonneg _) hpoint
 rw [← norm_eq_absR]
 exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum hpoint hg)

lemma qdk {N d:ℕ} (hd:0 < d) (hdN:d ≤ N) :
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

lemma q8z (N:ℕ) (hN:0 < N) :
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
       (qdk hprime.pos (memIocF.mp hpd).2) (vonMangoldt_nonneg (n:= p))
     simpa only [mul_left_comm (vonMangoldt p) 2] using h
   _ = 2*∑ n ∈ IocF 0 N, realLog n:= by rw [← mul_sum, he]
   _ ≤ (N:ℝ)*(2*realLog N):= by
     have h:= sum_le_sum (s:= IocF 0 N) (g:= fun _ => realLog N)
       (fun n hn => log_le_log (cast_posN.mpr (memIocF.mp hn).1)
         (cast_le.mpr (memIocF.mp hn).2))
     simp only [sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
     linarith

lemma qfy {ι:Type*} [DecidableEq ι] (S:Finset ι)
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

lemma q6x {W:ℕ} {s:Finset ℕ}
   (hprime:∀ p ∈ s, p.Prime) (hW:∀ p ∈ s, ¬ p ∣ W) :
   q19 W (∏ p ∈ s, p) = ∏ p ∈ s, ((p:ℝ)-1)⁻¹:= by
 rw [(qa5 W).map_prod_of_prime s hprime]
 exact prod_congr rfl (fun p hp => by rw [q8x W (hprime p hp), if_neg (hW p hp)])

lemma qda {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hc:∀ p ∈ T, ¬ p ∣ W) {x:ℝ} :
   ∑ s ∈ T.powerset.filter (fun s:Finset ℕ => (∏ p ∈ s, (p:ℝ)) ≤ x),
       ∏ p ∈ s, ((p:ℝ)-1)⁻¹ ≤
     ∑ d ∈ IocF 0 ⌊x⌋₊, q19 W d:= by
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
   _ = ∑ s ∈ S, q19 W (g s):= by
     refine sum_congr rfl (fun s hs => ?_)
     exact (q6x (hprime s hs) (fun p hp =>
       hc p (mem_powerset.mp (mem_filter.mp hs).1 hp))).symm
   _ = ∑ a ∈ S.image g, q19 W a:= (sum_image hg).symm
   _ ≤ _:= sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by
     change 0 ≤ if Squarefree n ∧ n.Coprime W then (n.totient:ℝ)⁻¹ else 0
     split <;> positivity)

lemma q5r {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, ∀ R:ℝ, 2 ≤ R →
     ∏ p ∈ ((IocF 0 ⌊R⌋₊).filter fun p => p.Prime ∧ ¬ p ∣ W),
         (1+((p:ℝ)-1)⁻¹) ≤
       8*((W.totient:ℝ)/W)*realLog R+C:= by
 classical
 obtain ⟨C, hC⟩:= qb5 hW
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
       qfy T w (fun p => realLog p) hw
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
     ((q8z ⌊R⌋₊ hN1).trans (mulLeft_le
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
 have hsmall:= qda (W:= W) (x:= R^4) hp hc
 change (∑ s ∈ T.powerset.filter (fun s => value s ≤ R^4), weight s) ≤ _ at hsmall
 have hmain:= (abs_le.mp (hC (R^(4:ℕ)) hpow)).2
 rw [log_powR] at hmain
 change A ≤ _
 linarith only [hbad, hsplit, hsmall, hmain]

lemma qdh {ι:Type*} (s:Finset ι) (f g:ι → ℝ) :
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

lemma qdw {ι:Type*} (s:Finset ι) (b δ:ι → ℝ)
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

lemma q7t {ι:Type*} [Fintype ι] [DecidableEq ι]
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
   fun a => qdh univF (fun i => f i (a i)) (fun i => g i (a i))
 have htail:∑ a:∀ i, α i, u a ≤ (∏ i, b i)*(Real.exp (∑ i, δ i)-1):= by
   simp only [u, sum_sub_distrib]
   rw [← prod_sumT (fun i (a:α i) => |g i a|+|f i a-g i a|),
     ← prod_sumT (fun i (a:α i) => |g i a|)]
   simp only [sum_add_distrib, ← hb, ← hδ]
   exact qdw _ _ _ (fun i _ => hb₁ i)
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

lemma qf8 (D n:ℕ) (hD:0 < D) :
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

def q0t {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι):Finset ι :=
 m.elim a (fun i => a.erase i)

lemma q7h {ι:Type*} [DecidableEq ι] (m:Option ι) (a:Finset ι) :
   q0t m a ⊆ a:= by
 cases m with
 | none => exact Finset.Subset.rfl
 | some i => exact Finset.erase_subset _ _

def q1p {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if ab.1.card ≤ 1 ∧ ab.2.card ≤ 1 then
   let a:= q0t m ab.1
   let b:= q0t m ab.2
   let q:= m.elim p (fun _ => p-1)
   ((p-1)⁻¹)^(ab.1.card+ab.2.card) *
     (1+(p^2*(a ∩ b).card-p*(a.card+b.card:ℕ))/q)
 else 0

def q0v {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (ab:Finset ι × Finset ι):ℝ :=
 if q0t m ab.1 = q0t m ab.2 then
   w^(ab.1.card+ab.2.card-(q0t m ab.1).card)
 else 0

lemma q8u {ι:Type*} [DecidableEq ι]
   {p:ℝ} (hp:3 ≤ p) (m:Option ι) (ab:Finset ι × Finset ι) :
   |q1p p m ab-q0v ((p-1)⁻¹) m ab| ≤
     2*(((p-1)⁻¹)^(2:ℕ)):= by
 obtain ⟨a, b⟩:= ab
 let w:= (p-1)⁻¹
 let a':= q0t m a
 let b':= q0t m b
 let q:= m.elim p (fun _ => p-1)
 have hq:0 < q:= by cases m <;> dsimp [q] <;> linarith
 have hw₀:0 < w:= inv_pos.mpr (by linarith)
 have hw₁:w ≤ 1:= inv_le_one_of_one_le₀ (by linarith)
 have ha:a'.card ≤ a.card:= card_le_cardF (q7h _ _)
 have hb:b'.card ≤ b.card:= card_le_cardF (q7h _ _)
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

lemma qe2 {ι:Type*} [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) (ab:Finset ι × Finset ι):0 ≤ q0v w m ab:= by
 unfold q0v
 split
 · exact pow_nonneg hw _
 · exact le_rfl

lemma q58 {ι:Type*} [Fintype ι] [DecidableEq ι] (w:ℝ) :
   (∑ a:Finset ι, w^a.card) = (1+w)^Fintype.card ι:= by
 calc
   _ = ∑ a ∈ (univF:Finset ι).powerset, ∏ _i ∈ a, w:= by simp only [Finset.powerset_univ, prod_const]
   _ = ∏ _i:ι, (1+w):= (prod_one_add _).symm
   _ = _:= by rw [prod_const, card_univ]

lemma qhd {ι:Type*} [DecidableEq ι] (i:ι) (a b:Finset ι) :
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

lemma qex {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a:Finset ι) :
   (∑ b:Finset ι, q0v w m (a, b)) =
     w^a.card*m.elim 1 (fun _ => 1+w):= by
 classical
 cases m with
 | none =>
   simp only [Option.elim_none, mul_one]
   rw [sum_eq_single a]
   · simp [q0v, q0t]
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
     exact hb (by simpa [a₀, a₁] using (qhd i a b).mp he)

lemma qfg {ι:Type*} [Fintype ι] [DecidableEq ι] {w:ℝ} (hw:0 ≤ w)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |q0v w m ab|) =
     (1+w)^(Fintype.card ι+m.elim 0 (fun _ => 1)):= by
 simp only [abs_of_nonneg (qe2 hw _ _), sum_prod_type,
   qex, ← sum_mul, q58]
 cases m <;> simp [pow_succ]

lemma q89 {ι:Type*} [Fintype ι] [DecidableEq ι] {p:ℝ} (hp:3 ≤ p)
   (m:Option ι) :
   (∑ ab:Finset ι × Finset ι, |q1p p m ab-q0v ((p-1)⁻¹) m ab|) ≤
     2*((Fintype.card (Finset ι × Finset ι):ℕ):ℝ)*((p-1)⁻¹)^(2:ℕ):= by
 calc
   _ ≤ ∑ _ab:Finset ι × Finset ι, 2*((p-1)⁻¹)^(2:ℕ) :=
     sum_le_sum (fun ab _ => q8u hp m ab)
   _ = _:= by rw [sum_const, card_univ, nsmul_eq_mul]; ring

lemma qd8 (D N:ℕ) (hD:0 < D) :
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
 exact qf8 D (N-D) hD

def q1t (W:ℕ) (R:ℝ):Finset ℕ :=
 (IocF 0 ⌊R⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ W)

lemma q1q {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ q1t W R) :
   p.Prime:= (mem_filter.mp hp).2.1

lemma q3p {W:ℕ} {R:ℝ} {p:ℕ} (hp:p ∈ q1t W R) :
   ¬ p ∣ W:= (mem_filter.mp hp).2.2

def q24 (p:ℕ):ℝ:= ((p:ℝ)-1)⁻¹

lemma q3o {p:ℕ} (hp:p.Prime):0 ≤ q24 p:= by
 have hp₂:(2:ℝ) ≤ p:= by exact_mod_cast hp.two_le
 exact inv_nonneg.mpr (by linarith)

lemma qbq {D W:ℕ} (hD:0 < D)
   (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) :
   ∑ p ∈ q1t W R, (q24 p)^2 ≤ 4/(D:ℝ):= by
 have hsub:q1t W R ⊆ IocF D ⌊R⌋₊:= by
   intro p hp
   have hbound:D < p:= lt_of_not_ge (fun h => q3p hp (hW p h (q1q hp)))
   exact memIocF.mpr ⟨hbound, (memIocF.mp (mem_of_mem_filter p hp)).2⟩
 have hpoint:∀ p ∈ q1t W R, (q24 p)^2 ≤ 4*((p:ℝ)⁻¹)^2:= by
   intro p hp
   have hp₂:(2:ℝ) ≤ p:= by exact_mod_cast (q1q hp).two_le
   have hp₀:(0:ℝ) < p:= by linarith
   have hle:q24 p ≤ 2*(p:ℝ)⁻¹:= by
     unfold q24
     rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by linarith) hp₀, one_mul]
     linarith
   have hs:= pow_le_pow_left₀ (q3o (q1q hp)) hle 2
   exact hs.trans_eq (by ring)
 calc
   _ ≤ ∑ p ∈ q1t W R, 4*((p:ℝ)⁻¹)^2:= sum_le_sum hpoint
   _ ≤ ∑ p ∈ IocF D ⌊R⌋₊, 4*((p:ℝ)⁻¹)^2 :=
     sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
   _ ≤ _:= by
     rw [← mul_sum, div_eq_mul_inv]
     exact mulLeft_le (qd8 D ⌊R⌋₊ hD) (by norm_num)

lemma q6r {ι:Type*} [Fintype ι] [DecidableEq ι]
   {D W:ℕ} (hD:2 ≤ D) (hW:∀ p ≤ D, p.Prime → p ∣ W) (R:ℝ) (m:Option ι)
   (v:(q1t W R → Finset ι × Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hv:∀ a, |v a| ≤ C) :
   |(∑ a:q1t W R → Finset ι × Finset ι, v a*∏ p:q1t W R, q1p p m (a p)) -
     ∑ a:q1t W R → Finset ι × Finset ι,
       v a*∏ p:q1t W R, q0v (q24 p) m (a p)| ≤
   C*(∏ p ∈ q1t W R, (1+q24 p))^(Fintype.card ι+m.elim 0 (fun _ => 1)) *
     (Real.exp (8*(Fintype.card (Finset ι × Finset ι):ℝ)/D)-1):= by
 classical
 let T:= q1t W R
 let K:ℝ:= Fintype.card (Finset ι × Finset ι)
 let n:= Fintype.card ι+m.elim 0 (fun _ => 1)
 let b:T → ℝ:= fun p => (1+q24 p)^n
 let δ:T → ℝ:= fun p => ∑ ab:Finset ι × Finset ι,
   |q1p (p:ℕ) m ab-q0v (q24 p) m ab|
 have hb:∀ p:T, 1 ≤ b p:= fun p => one_le_pow₀
   (by linarith [q3o (q1q p.2)])
 have h:= q7t (ι:= T) (α:= fun _ => Finset ι × Finset ι)
   (fun p => q1p (p:ℕ) m) (fun p => q0v (q24 p) m)
   v C hC hv b δ (fun p => (qfg
     (q3o (q1q p.2)) m).symm) (fun _ => rfl) hb
 have hδ:∑ p:T, δ p ≤ 8*K/(D:ℝ):= by
   calc
     _ ≤ ∑ p:T, (2*K)*(q24 p)^2:= by
       refine sum_le_sum (fun p _ => ?_)
       have hprime:= q1q p.2
       have hdvd:= q3p p.2
       have hgt:D < (p:ℕ):= lt_of_not_ge (fun he => hdvd (hW p he hprime))
       have hp3:3 ≤ (p:ℕ):= by omega
       exact q89 (by exact_mod_cast hp3) m
     _ = 2*K*∑ p ∈ T, (q24 p)^2:= by
       rw [← mul_sum]
       exact congrArg (fun x:ℝ => 2*K*x)
         (Finset.sum_subtype T (fun _ => Iff.rfl) (fun p => (q24 p)^2)).symm
     _ ≤ 2*K*(4/(D:ℝ)):= mulLeft_le
       (qbq (by omega) hW R) (mul_nonneg (by norm_num) (cast_nonneg _))
     _ = _:= by ring
 have he:(∏ p:T, b p) = (∏ p ∈ T, (1+q24 p))^n:= by
   rw [← prod_pow]
   exact (Finset.prod_subtype T (fun _ => Iff.rfl) (fun p => (1+q24 p)^n)).symm
 rw [he] at h
 exact h.trans (mulLeft_le
   (sub_le_sub_right (exp_le_exp.mpr hδ) 1)
   (mul_nonneg hC (pow_nonneg (prod_nonneg (fun p hp =>
     by linarith [q3o (q1q hp)])) _)))

lemma qbi {ι:Type*} [Fintype ι] [DecidableEq ι]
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

def q82 (n:ℕ):ℝ:= if n.Prime then realLog n else 0

lemma qdu {ι:Type*} [Fintype ι] (n:ι → ℕ) {L:ℝ}
   (hL:∀ i, (n i).Prime → realLog (n i) ≤ L) :
   ∑ i:ι, q82 (n i) ≤
     (((univF:Finset ι).filter fun i => (n i).Prime).card:ℝ)*L:= by
 unfold q82
 rw [← sum_filter]
 calc
   _ ≤ ∑ _i ∈ (univF:Finset ι).filter (fun i => (n i).Prime), L :=
     sum_le_sum (fun i hi => hL i (mem_filter.mp hi).2)
   _ = _:= by rw [sum_const, nsmul_eq_mul]

lemma q77 {ι:Type*} [Fintype ι] (r:ℕ) (S:Finset ℕ)
   (f:ℕ → ι → ℕ) (u:ℕ → ℝ) {L:ℝ} (hL:0 ≤ L)
   (hlog:∀ n ∈ S, ∀ i, (f n i).Prime → realLog (f n i) ≤ L)
   (h:(r:ℝ)*L*(∑ n ∈ S, u n^2) <
     ∑ n ∈ S, u n^2*∑ i:ι, q82 (f n i)) :
   ∃ n ∈ S, r ≤ ((univF:Finset ι).filter fun i => (f n i).Prime).card:= by
 by_contra! hn
 apply (not_le_of_gt h)
 rw [mul_sum]
 refine sum_le_sum (fun n hnS => ?_)
 have hcard:(((univF:Finset ι).filter fun i => (f n i).Prime).card:ℝ) ≤ r :=
   cast_le.mpr (hn n hnS).le
 rw [mul_comm ((r:ℝ)*L)]
 exact mulLeft_le ((qdu (f n) (hlog n hnS)).trans
   (mulRight_le hcard hL)) (sq_nonneg _)

lemma qbh {M b n N:ℕ} (h:M*N+b < n)
   (hmod:n ≡ b [MOD M]) :
   ∃ x, N < x ∧ n = M*x+b:= by
 have hbn:b ≤ n:= by omega
 obtain ⟨x, hx⟩:= (Nat.modEq_iff_dvd' hbn).mp hmod.symm
 have hnx:n = M*x+b:= by omega
 refine ⟨x, ?_, hnx⟩
 by_contra! hle
 exact (not_le_of_gt h) (hnx ▸ add_le_add_rightN (Nat.mul_le_mul_left _ hle) _)

def q2a {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^(((j.val+1:ℕ):ℝ)/L)

def q30 {L:ℕ} (R:ℝ) (j:Fin L):ℝ :=
 R^((j.val:ℝ)/L)

def q32 {L:ℕ} (R:ℝ) (j:Fin L):Finset ℕ :=
 IocF (if j.val = 0 then 0 else ⌊q30 R j⌋₊) ⌊q2a R j⌋₊

lemma qaf {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   q30 R j ≤ q2a R j:= by
 unfold q30 q2a
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast le_succN j.val) (cast_nonneg L))

lemma qhb {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   q2a R j ≤ R:= by
 unfold q2a
 conv_rhs => rw [← rpow_one R]
 exact rpow_le_rpow_of_exponent_le hR ((div_le_one₀ (cast_posN.mpr
   (Nat.zero_lt_of_lt j.isLt))).mpr (by exact_mod_cast Nat.succ_le_of_lt j.isLt))

lemma qhf {L:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   q32 R j ⊆ IocF 0 ⌊R⌋₊:= by
 intro n hn
 obtain ⟨hlo, hhi⟩:= memIocF.mp hn
 exact memIocF.mpr ⟨(zero_leN _).trans_lt hlo,
   hhi.trans (floor_mono (qhb hR j))⟩

lemma qgs {L:ℕ} {R:ℝ} (hR:1 ≤ R) {i j:Fin L} (hij:i ≠ j) :
   Disjoint (q32 R i) (q32 R j):= by
 suffices H:∀ a b:Fin L, a < b → Disjoint (q32 R a) (q32 R b) by
   obtain h | h:= lt_or_gt_of_ne hij
   · exact H _ _ h
   · exact (H _ _ h).symm
 intro a b h
 have hab:a.val < b.val:= h
 have hb:b.val ≠ 0:= by omega
 unfold q32
 rw [if_neg hb]
 apply Finset.Ioc_disjoint_Ioc_of_le
 apply floor_mono
 exact rpow_le_rpow_of_exponent_le hR (divRight_le
   (by exact_mod_cast Nat.succ_le_of_lt hab) (cast_nonneg L))

lemma qfw {ι:Type*} [Fintype ι] {L:ℕ} (hL:0 < L)
   {R:ℝ} (hR:1 ≤ R) {a:ι → Fin L} {n:ι → ℕ}
   (ha:∑ i, ((a i).val+1) ≤ L) (hn:∀ i, n i ∈ q32 R (a i)) :
   (∏ i, (n i:ℝ)) ≤ R:= by
 have hR₀:0 < R:= by linarith
 have hexp:(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)) ≤ 1:= by
   rw [← sum_div, div_le_one₀ (cast_posN.mpr hL), ← Nat.cast_sum]
   exact_mod_cast ha
 calc
   _ ≤ ∏ i, q2a R (a i):= by
     refine prod_le_prod (fun i _ => cast_nonneg _) (fun i _ => ?_)
     exact (cast_le.mpr (memIocF.mp (hn i)).2).trans
       (floor_le (rpow_nonneg hR₀.le _))
   _ = R^(∑ i, (((a i).val+1:ℕ):ℝ)/(L:ℝ)):= (Real.rpow_sum_of_pos hR₀ _ _).symm
   _ ≤ R:= (rpow_le_rpow_of_exponent_le hR hexp).trans_eq (rpow_one _)

lemma qfv {W:ℕ} (hW:0 < W) :
   ∃ C:ℝ, 0 ≤ C ∧ ∀ {L:ℕ} (R:ℝ), 1 ≤ R → ∀ j:Fin L,
     |(∑ d ∈ q32 R j, q19 W d) -
       (W.totient:ℝ)/(W:ℝ)*realLog R/(L:ℝ)| ≤ C:= by
 obtain ⟨C, hC⟩:= qb5 hW
 have hC₀:0 ≤ C:= (abs_nonneg _).trans (hC 1 le_rfl)
 refine ⟨2*C, by linarith, fun {L} R hR j => ?_⟩
 have hR₀:0 < R:= by linarith
 have hL:(0:ℝ) < L:= cast_posN.mpr (Nat.zero_lt_of_lt j.isLt)
 have hlo:1 ≤ q30 R j :=
   one_le_rpow hR (div_nonneg (cast_nonneg _) hL.le)
 have hhi:1 ≤ q2a R j:= hlo.trans (qaf hR j)
 let f:ℝ → ℝ:= fun x => ∑ d ∈ IocF 0 ⌊x⌋₊, q19 W d
 let ρ:ℝ:= (W.totient:ℝ)/W
 have hh:|f (q2a R j)-ρ*realLog (q2a R j)| ≤ C:= hC _ hhi
 have hl:|f (q30 R j)-ρ*realLog (q30 R j)| ≤ C:= hC _ hlo
 have hlog:realLog (q2a R j)-realLog (q30 R j) = realLog R/(L:ℝ):= by
   unfold q2a q30
   rw [log_rpow hR₀, log_rpow hR₀, Nat.cast_add, cast_one]
   field_simp
   ring
 by_cases hj:j.val = 0
 · have he:realLog (q2a R j) = realLog R/(L:ℝ):= by
     unfold q2a
     rw [log_rpow hR₀, hj]
     push_cast
     ring
   rw [q32, if_pos hj]
   change |f (q2a R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← he]
   exact hh.trans (by linarith)
 · rw [q32, if_neg hj]
   have he:∑ d ∈ IocF ⌊q30 R j⌋₊ ⌊q2a R j⌋₊, q19 W d =
       f (q2a R j)-f (q30 R j):= by
     unfold f
     rw [← Finset.Ioc_union_Ioc_eq_Ioc (zero_leN _)
       (floor_mono (qaf hR j)), sum_union
         (Finset.Ioc_disjoint_Ioc_of_le le_rfl), add_sub_cancel_left]
   rw [he]
   change |f (q2a R j)-f (q30 R j)-ρ*realLog R/(L:ℝ)| ≤ _
   rw [mul_div_assoc, ← hlog, mul_sub]
   have he':f (q2a R j)-f (q30 R j) -
       (ρ*realLog (q2a R j)-ρ*realLog (q30 R j)) =
       (f (q2a R j)-ρ*realLog (q2a R j)) -
       (f (q30 R j)-ρ*realLog (q30 R j)):= by ring
   rw [he']
   have htri:= abs_sub_le (f (q2a R j)-ρ*realLog (q2a R j)) 0
     (f (q30 R j)-ρ*realLog (q30 R j))
   simp only [sub_zero, zero_sub, abs_neg] at htri
   exact htri.trans (by linarith only [hh, hl])

def q01 {T:Finset ℕ} (s:Finset T):ℕ :=
 ∏ p ∈ s, (p:ℕ)

def q3j {T:Finset ℕ} (s:Finset T):ℝ :=
 ∏ p ∈ s, q24 p

lemma qd9 (W:ℕ) (R:ℝ) (A:Finset ℕ)
   (hA:A ⊆ IocF 0 ⌊R⌋₊) :
   (∑ s ∈ (univF:Finset (Finset (q1t W R))).filter
     (fun s => q01 s ∈ A), q3j s) =
       ∑ n ∈ A, q19 W n:= by
 classical
 let T:= q1t W R
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 let S:= (univF:Finset (Finset T)).filter (fun s => q01 s ∈ A)
 have hprime:∀ s:Finset T, ∀ p ∈ s.map e, p.Prime:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact q1q p.2
 have hndvd:∀ s:Finset T, ∀ p ∈ s.map e, ¬ p ∣ W:= by
   intro s p hp
   obtain ⟨p, _, rfl⟩:= mem_map.mp hp
   exact q3p p.2
 have hval (s:Finset T):(∏ p ∈ s.map e, p) = q01 s:= by rw [prod_map]; rfl
 have hinj:Injective (q01 (T:= T)):= by
   intro s t hst
   apply Finset.map_injective e
   rw [← primeFactors_prod (hprime s), ← primeFactors_prod (hprime t), hval, hval, hst]
 have hweight (s:Finset T):q19 W (q01 s) = q3j s:= by
   rw [← hval s, q6x (hprime s) (hndvd s), prod_map]
   rfl
 change (∑ s ∈ S, q3j s) = _
 calc
   _ = ∑ s ∈ S, q19 W (q01 s) :=
     sum_congr rfl (fun s _ => (hweight s).symm)
   _ = ∑ n ∈ S.image q01, q19 W n:= (sum_image hinj.injOn).symm
   _ = _:= by
     refine sum_subset (fun n hn => ?_) (fun n hn hnS => ?_)
     · obtain ⟨s, hs, rfl⟩:= mem_imageF.mp hn
       exact (mem_filter.mp hs).2
     · by_contra hne
       have hgood:Squarefree n ∧ n.Coprime W:= by
         by_contra h
         exact hne (by simp [q19, h])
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
       have hsn:q01 s = n:= by rw [← hval s, hs, Nat.prod_primeFactors_of_squarefree hgood.1]
       exact hnS (mem_imageF.mpr ⟨s, mem_filter.mpr
         ⟨mem_univF _, hsn.symm ▸ hn⟩, hsn⟩)

def q41 {β ι:Type*} [Fintype β] [Fintype ι]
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

def q1w {ι:Type*} [DecidableEq ι]
   (w:ℝ) (m:Option ι) (i:ι) (a b:Finset ι):ℝ :=
 if some i = m then
   (if i ∈ a then w else 1)*(if i ∈ b then w else 1)
 else if (i ∈ a ↔ i ∈ b) then (if i ∈ a then w else 1) else 0

lemma qbp {ι:Type*} [DecidableEq ι]
   (m:Option ι) (a:Finset ι) (i:ι) :
   i ∈ q0t m a ↔ some i ≠ m ∧ i ∈ a:= by
 cases m <;> simp [q0t]

lemma qce {ι:Type*} [Fintype ι] [DecidableEq ι]
   (w:ℝ) (m:Option ι) (a b:Finset ι) :
   q0v w m (a, b) = ∏ i:ι, q1w w m i a b:= by
 classical
 have he:q0t m a = q0t m b ↔
     ∀ i, some i ≠ m → (i ∈ a ↔ i ∈ b):= by
   rw [Finset.ext_iff]
   simp only [qbp]
   constructor
   · intro h i hi
     simpa [hi] using h i
   · intro h i
     by_cases hi:some i = m
     · simp [hi]
     · simp [hi, h i hi]
 by_cases h:q0t m a = q0t m b
 · unfold q0v
   rw [if_pos h]
   have hpoint:∀ i:ι, q1w w m i a b =
       (if i ∈ a then w else 1)*(if some i = m ∧ i ∈ b then w else 1):= by
     intro i
     by_cases hi:some i = m
     · simp [q1w, hi]
     · simp [q1w, hi, (he.mp h) i hi]
   simp only [hpoint, prod_mul_distrib]
   rw [← prod_filter, ← prod_filter]
   simp only [Finset.filter_mem_eq_inter, Finset.univ_inter, prod_const]
   have hcard:(univF.filter (fun i:ι => some i = m ∧ i ∈ b)).card =
       b.card-(q0t m b).card:= by
     have heq:univF.filter (fun i:ι => some i = m ∧ i ∈ b) =
         b.filter (fun i => some i = m):= by ext i; simp [and_comm]
     rw [heq]
     have herase:b.filter (fun i => some i ≠ m) = q0t m b:= by
       ext i
       simp [qbp, and_comm]
     have hsplit:= Finset.card_filter_add_card_filter_not
       (s:= b) (p:= fun i => some i = m)
     rw [herase] at hsplit
     omega
   rw [hcard, ← pow_add, ← h]
   have hle:(q0t m a).card ≤ b.card:= h ▸ card_le_cardF (q7h m b)
   congr 1
   omega
 · unfold q0v
   rw [if_neg h]
   obtain ⟨i, hn⟩:= not_forall.mp (he.not.mp h)
   have hi:some i ≠ m:= fun hi => hn (fun hh => (hh hi).elim)
   have hab:¬ (i ∈ a ↔ i ∈ b):= fun hh => hn (fun _ => hh)
   symm
   exact prod_eq_zero (mem_univF i) (by simp [q1w, hi, hab])

def q16 {β ι:Type*} [DecidableEq β] [DecidableEq ι]
   (w:β → ℝ) (m:Option ι) (i:ι) (st:Finset β × Finset β):ℝ :=
 if some i = m then (∏ p ∈ st.1, w p)*(∏ p ∈ st.2, w p)
 else if st.1 = st.2 then ∏ p ∈ st.1, w p else 0

lemma q84 {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (a:β → Finset ι × Finset ι) :
   (∏ p:β, q0v (w p) m (a p)) =
     ∏ i:ι, q16 w m i (q41 a i):= by
 classical
 have hc:(∏ p:β, q0v (w p) m (a p)) =
     ∏ p:β, ∏ i:ι, q1w (w p) m i (a p).1 (a p).2:= by
   exact prod_congr rfl (fun p _ => qce _ _ _ _)
 rw [hc, Finset.prod_comm]
 refine prod_congr rfl (fun i _ => ?_)
 let s:Finset β:= univF.filter (fun p => i ∈ (a p).1)
 let t:Finset β:= univF.filter (fun p => i ∈ (a p).2)
 change (∏ p:β, q1w (w p) m i (a p).1 (a p).2) =
   q16 w m i (s, t)
 by_cases hi:some i = m
 · simp only [q1w, q16, if_pos hi, prod_mul_distrib]
   rw [← prod_filter, ← prod_filter]
 · simp only [q1w, q16, if_neg hi]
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

lemma q90 {β ι:Type*} [Fintype β] [Fintype ι]
   [DecidableEq β] [DecidableEq ι] (w:β → ℝ) (m:Option ι)
   (v:(ι → Finset β × Finset β) → ℝ) :
   (∑ a:β → Finset ι × Finset ι, v (q41 a)*∏ p:β, q0v (w p) m (a p)) =
     ∑ b:ι → Finset β × Finset β, v b*∏ i:ι, q16 w m i (b i):= by
 apply sum_equivT q41
 intro a
 rw [q84]

def q0y (N q a:ℕ):Finset ℕ :=
 (rangeF (N+1)).filter (fun n => n ≡ a [MOD q])

lemma qb0 {N q a:ℕ} (hq:0 < q) :
   N/q ≤ (q0y N q a).card ∧ (q0y N q a).card ≤ N/q+1:= by
 constructor
 · rw [← card_range (N/q)]
   refine Finset.card_le_card_of_injOn (fun j => q*j+a % q) (fun j hj => ?_) ?_
   · change q*j+a % q ∈ q0y N q a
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

lemma q5q {x:ℝ} (hx:0 ≤ x) {q a:ℕ} (hq:0 < q) :
   |((q0y ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)| ≤ 1:= by
 obtain ⟨hl, hu⟩:= qb0 (N:= ⌊x⌋₊) (a:= a) hq
 have hnn:0 ≤ x/(q:ℝ):= div_nonneg hx (cast_nonneg q)
 have hf:(⌊x⌋₊/q:ℕ) = ⌊x/(q:ℝ)⌋₊:= (Nat.floor_div_natCast _ _).symm
 rw [hf] at hl hu
 have hrl:(↑⌊x/(q:ℝ)⌋₊:ℝ) ≤ (q0y ⌊x⌋₊ q a).card:= by exact_mod_cast hl
 have hru:((q0y ⌊x⌋₊ q a).card:ℝ) ≤ ↑⌊x/(q:ℝ)⌋₊+1:= by exact_mod_cast hu
 rw [abs_le]
 constructor
 · linarith [lt_floor_add_one (x/(q:ℝ))]
 · linarith [floor_le hnn]

lemma qd1 {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) {q a:ℕ} (hq:0 < q) :
   |(((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).card:ℝ) -
     (y-x)/(q:ℝ)| ≤ 2:= by
 have he:q0y ⌊x⌋₊ q a ∪
     ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])) = q0y ⌊y⌋₊ q a:= by
   ext n
   simp only [q0y, mem_unionF, mem_filter, mem_rangeF, memIocF]
   have hh:= floor_mono hxy
   constructor
   · rintro (⟨h, hr⟩ | ⟨⟨_, h⟩, hr⟩)
     · exact ⟨by omega, hr⟩
     · exact ⟨by omega, hr⟩
   · rintro ⟨hn, hr⟩
     by_cases hn':n ≤ ⌊x⌋₊
     · exact Or.inl ⟨by omega, hr⟩
     · exact Or.inr ⟨⟨by omega, by omega⟩, hr⟩
 have hdis:Disjoint (q0y ⌊x⌋₊ q a)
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
   (((q0y ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) -
     (((q0y ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ)):= by
   rw [sub_div]
   linarith only [hcast]
 rw [hdiff]
 have htri:= abs_sub_le (((q0y ⌊y⌋₊ q a).card:ℝ)-y/(q:ℝ)) 0
   (((q0y ⌊x⌋₊ q a).card:ℝ)-x/(q:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (by
   have h:= add_le_add (q5q (hx.trans hxy) (a:= a) hq)
     (q5q hx (a:= a) hq)
   norm_num at h ⊢
   exact h)

def q5u (x:ℝ) (q a:ℕ):ℝ :=
 ∑ p ∈ (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]), realLog p

def qbd (x:ℝ) (q a:ℕ):ℝ :=
 |q5u x q a-x/(q.totient:ℝ)|

def q5n (q:ℕ):Finset ℕ :=
 (rangeF (q+2)).filter (fun a => a.Coprime q)

lemma q5b (q:ℕ):(q5n q).Nonempty :=
 ⟨1, mem_filter.mpr ⟨mem_rangeF.mpr (by omega), Nat.coprime_one_left _⟩⟩

def q0p (x:ℝ) (q:ℕ):ℝ :=
 ((q5n q).image (qbd x q)).max'
   ((q5b q).image _)

lemma q3i (x:ℝ) (q:ℕ) :
   ∃ a:ℕ, a.Coprime q ∧ q0p x q = qbd x q a:= by
 have h:= Finset.max'_mem ((q5n q).image (qbd x q))
   ((q5b q).image _)
 obtain ⟨a, ha, he⟩:= mem_imageF.mp h
 exact ⟨a, (mem_filter.mp ha).2, he.symm⟩

lemma q27 (x:ℝ) (q:ℕ):0 ≤ q0p x q:= by
 obtain ⟨a, -, ha⟩:= q3i x q
 exact ha ▸ abs_nonneg _

lemma qgp (x : ℝ) (q a : ℕ) : qbd x q (a % q) = qbd x q a := by
  unfold qbd q5u
  have hsets : ((rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a % q [MOD q])) =
      (rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) := by
    ext p
    simp only [mem_filter]
    change (_ ∧ _ ∧ p % q = (a % q) % q) ↔ (_ ∧ _ ∧ p % q = a % q)
    rw [Nat.mod_mod]
  rw [hsets]

lemma qbw {x:ℝ} {q a:ℕ} (hq:0 < q) (ha:a.Coprime q) :
   qbd x q a ≤ q0p x q:= by
 have hamem : a % q ∈ q5n q :=
   mem_filter.mpr ⟨mem_rangeF.mpr ((mod_ltN _ hq).trans (by omega)), by simpa using ha⟩
 rw [← qgp]
 exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hamem)

lemma qha {x:ℝ} (hx:2 ≤ x) {q a:ℕ} (hq:0 < q)
   (hqx:(q:ℝ) ≤ x) :
   qbd x q a ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 have hq':(0:ℝ) < q:= cast_posN.mpr hq
 have hφ:(0:ℝ) < q.totient:= cast_posN.mpr (totient_pos.mpr hq)
 have hlog:0 ≤ realLog x:= log_nonnegR (by linarith)
 have hpos:0 ≤ q5u x q a:= sum_nonneg (fun p _ => log_natCast_nonneg p)
 have hsize:= (abs_le.mp (q5q (by linarith:0 ≤ x) (a:= a) hq)).2
 have hsz:((q0y ⌊x⌋₊ q a).card:ℝ) ≤ 2*(x/(q.totient:ℝ)):= by
   have h₁:1 ≤ x/(q:ℝ):= (le_div_iff₀ hq').mpr (by simpa using hqx)
   have h₂:x/(q:ℝ) ≤ x/(q.totient:ℝ) :=
     divLeft_le (by linarith) hφ (cast_le.mpr (Nat.totient_le q))
   linarith
 have ht:q5u x q a ≤ (2*(x/(q.totient:ℝ)))*realLog x:= by
   have hsub:(rangeF (⌊x⌋₊+1)).filter (fun p => p.Prime ∧ p ≡ a [MOD q]) ⊆
       q0y ⌊x⌋₊ q a:= fun p hp =>
     mem_filter.mpr ⟨(mem_filter.mp hp).1, (mem_filter.mp hp).2.2⟩
   apply (sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => log_natCast_nonneg p)).trans
   have hterm:∀ p ∈ q0y ⌊x⌋₊ q a, realLog p ≤ realLog x:= by
     intro p hp
     by_cases hp₀:p = 0
     · simpa [hp₀] using hlog
     · have hp':= mem_rangeF.mp (mem_filter.mp hp).1
       exact log_le_log (cast_posN.mpr (pos_of_ne_zeroN hp₀))
         ((cast_le.mpr (Nat.le_of_lt_succ hp')).trans (floor_le (by linarith)))
   calc
     _ ≤ ∑ _p ∈ q0y ⌊x⌋₊ q a, realLog x:= sum_le_sum hterm
     _ = ((q0y ⌊x⌋₊ q a).card:ℝ)*realLog x:= by simp [nsmul_eq_mul]
     _ ≤ _:= mulRight_le hsz hlog
 unfold qbd
 rw [abs_le]
 constructor <;> nlinarith only [hpos, ht, div_nonneg (show 0 ≤ x by linarith) hφ.le,
   mul_nonneg (div_nonneg (show 0 ≤ x by linarith) hφ.le) hlog]

lemma qfm {x:ℝ} (hx:2 ≤ x) {q:ℕ} (hq:0 < q)
   (hqx:(q:ℝ) ≤ x) :
   q0p x q ≤ (2*realLog x+1)*(x/(q.totient:ℝ)):= by
 obtain ⟨a, -, ha⟩:= q3i x q
 rw [ha]
 exact qha hx hq hqx

/-- The averaged error for prime logarithmic weights at sufficiently large endpoints. -/
def q1l : Prop :=
  ∀ A : ℝ, 0 < A → ∃ B C T : ℝ, 2 ≤ T ∧ ∀ x ≥ T, ∀ Q : ℕ,
    Q ≤ ⌊sqrtR x / realLog x ^ B⌋₊ →
    ∑ q ∈ IccF 1 Q, q0p x q ≤ C * x / realLog x ^ A

lemma qi3 (hbv : q5i) : q1l := by
  intro A hA
  obtain ⟨b, _, C, _, X, _, h⟩ := hbv A hA
  let B := max b (A + 1)
  let T := max (max X (exp 1)) 2
  refine ⟨B, C + 2, T, le_max_right _ _, ?_⟩
  intro x hx Q hcut
  have hx2 : 2 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hl : 0 < log x := log_pos (by linarith)
  have hl1 : 1 ≤ log x := (le_log_iff_exp_le hx0).mpr
    ((le_max_right X (exp 1)).trans ((le_max_left _ _).trans hx))
  have hQB : (Q : ℝ) ≤ √x / log x ^ B := (cast_le.mpr hcut).trans (floor_le (by positivity))
  have hB := rpow_le_rpow_of_exponent_le hl1 (le_max_left b (A + 1))
  have hBA := rpow_le_rpow_of_exponent_le hl1 (le_max_right b (A + 1))
  have hQ : Q ≤ ⌊x ^ (1 / 2 : ℝ) * log x ^ (-b)⌋₊ := by
    rw [← sqrt_eq_rpow, rpow_neg hl.le, ← div_eq_mul_inv]
    exact hcut.trans (floor_mono (divLeft_le (sqrt_nonneg _) (rpow_pos_of_pos hl _) hB))
  have herr := h x ((le_max_left X (exp 1)).trans ((le_max_left _ _).trans hx))
  conv_rhs at herr => rw [rpow_neg hl.le, ← div_eq_mul_inv]
  have hmain : (∑ q ∈ IccF 1 Q, (q0l x q : ℝ)) ≤ C * x / log x ^ A :=
    (sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hQ)
      (fun _ _ _ => NNReal.coe_nonneg _)).trans herr
  have hweight : (Q : ℝ) * (log x ^ A * log x) ≤ √x := by
    have hbnd := (le_div_iff₀ (rpow_pos_of_pos hl B)).mp hQB
    rw [rpow_add hl, rpow_one] at hBA
    exact (mulLeft_le hBA (cast_nonneg _)).trans hbnd
  have hprimepow : (Q : ℝ) * (2 * √x * log x) ≤ 2 * x / log x ^ A := by
    apply (le_div_iff₀ (rpow_pos_of_pos hl A)).mpr
    nlinarith only [mulRight_le hweight (sqrt_nonneg x), sq_sqrt hx0.le]
  calc
    _ ≤ ∑ q ∈ IccF 1 Q, ((q0l x q : ℝ) + 2 * √x * log x) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨a, hcop, ha⟩ := q3i x q
      rw [ha, ← qgp]
      exact PrimeCluster.qhx hx2 (mod_ltN _ (memIccF.mp hq).1) (by simpa using hcop)
    _ = (∑ q ∈ IccF 1 Q, (q0l x q : ℝ)) + Q * (2 * √x * log x) := by
      simp [sum_add_distrib]
    _ ≤ C * x / log x ^ A + 2 * x / log x ^ A := add_le_add hmain hprimepow
    _ = _ := by ring

def q3q {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ):ℝ :=
 ∑ a:ι → Fin L, c a*∏ i:ι, (if n i ∈ q32 R (a i) then 1 else 0)

lemma q5e {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (R:ℝ) (c:(ι → Fin L) → ℝ) (n:ι → ℕ) :
   q3q R c n = ∑ a ∈ univF.filter (fun a => ∀ i, n i ∈ q32 R (a i)), c a:= by
 classical
 unfold q3q
 rw [sum_filter]
 refine sum_congr rfl (fun a _ => ?_)
 by_cases ha:∀ i, n i ∈ q32 R (a i)
 · simp [ha]
 · obtain ⟨i, hi⟩:= not_forall.mp ha
   have he:(∏ j:ι, (if n j ∈ q32 R (a j) then (1:ℝ) else 0)) = 0 :=
     prod_eq_zero (mem_univF i) (if_neg hi)
   rw [he, mul_zero]
   exact (if_neg ha).symm

lemma q69 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hc:∀ a, |c a| ≤ C) (n:ι → ℕ) :
   |q3q R c n| ≤ C:= by
 classical
 rw [q5e]
 let S:Finset (ι → Fin L):= univF.filter (fun a => ∀ i, n i ∈ q32 R (a i))
 have hsub:S.card ≤ 1:= by
   apply card_le_one.mpr
   intro a ha b hb
   funext i
   by_contra hn
   exact disjoint_leftF.mp (qgs hR hn) ((mem_filter.mp ha).2 i)
     ((mem_filter.mp hb).2 i)
 change |∑ a ∈ S, c a| ≤ C
 calc
   _ ≤ ∑ a ∈ S, |c a|:= abs_sum_le_sum_abs _ _
   _ ≤ ∑ _a ∈ S, C:= sum_le_sum (fun a _ => hc a)
   _ ≤ C:= by
     rw [sum_const, nsmul_eq_mul]
     exact (mulRight_le (by exact_mod_cast hsub) hC).trans_eq (one_mul _)

lemma qfl {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (hL:0 < L) {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (n:ι → ℕ)
   (hn:R < ∏ i, (n i:ℝ)):q3q R c n = 0:= by
 classical
 rw [q5e]
 refine sum_eq_zero (fun a ha => ?_)
 apply hc
 by_contra! h
 exact (not_le_of_gt hn) (qfw hL hR h (mem_filter.mp ha).2)

lemma q4s {ι:Type*} [Fintype ι] [DecidableEq ι]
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

def q3a {L:ℕ} (W:ℕ) (R:ℝ) (j:Fin L):ℝ :=
 ∑ n ∈ q32 R j, q19 W n

lemma q8w {L W:ℕ} {R:ℝ} (hR:1 ≤ R) (j:Fin L) :
   (∑ s:Finset (q1t W R),
     (if q01 s ∈ q32 R j then 1 else 0)*q3j s) =
     q3a W R j:= by
 simp only [ite_mul, one_mul, zero_mul]
 rw [← sum_filter]
 exact qd9 W R (q32 R j) (qhf hR j)

lemma q97 {ι:Type*} [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (m:Option ι) (i:ι) (a b:Fin L) :
   (∑ s:Finset (q1t W R) × Finset (q1t W R),
     (if q01 s.1 ∈ q32 R a then 1 else 0) *
       (if q01 s.2 ∈ q32 R b then 1 else 0) *
       q16 (fun p:q1t W R => q24 p) m i s) =
     if some i = m then q3a W R a*q3a W R b
     else if a = b then q3a W R a else 0:= by
 classical
 let T:= q1t W R
 let f:Finset T → ℝ:= fun s => if q01 s ∈ q32 R a then 1 else 0
 let g:Finset T → ℝ:= fun s => if q01 s ∈ q32 R b then 1 else 0
 change (∑ s:Finset T × Finset T, f s.1*g s.2 *
   q16 (fun p:T => q24 p) m i s) = _
 rw [sum_prod_type]
 by_cases hi:some i = m
 · simp only [q16, if_pos hi]
   have hp:∀ s t:Finset T,
       f s*g t*(q3j s*q3j t) =
       (f s*q3j s)*(g t*q3j t):= fun _ _ => by ring
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(q3j s*q3j t)) = _
   simp_rw [hp]
   rw [← Finset.sum_mul_sum, q8w hR a, q8w hR b]
 · simp only [q16, if_neg hi]
   have hs:∀ s:Finset T,
        (∑ t:Finset T, f s*g t*(if s = t then q3j s else 0)) =
          f s*g s*q3j s:= by
     intro s
     rw [sum_eq_single s]
     · rw [if_pos rfl]
     · intro t _ ht
       rw [if_neg ht.symm, mul_zero]
     · simp
   change (∑ s:Finset T, ∑ t:Finset T,
     f s*g t*(if s = t then q3j s else 0)) = _
   simp_rw [hs]
   by_cases hab:a = b
   · subst b
     rw [if_pos rfl, ← q8w hR a]
     refine sum_congr rfl (fun s _ => ?_)
     change (if q01 s ∈ q32 R a then (1:ℝ) else 0) *
         (if q01 s ∈ q32 R a then (1:ℝ) else 0)*q3j s =
       (if q01 s ∈ q32 R a then (1:ℝ) else 0)*q3j s
     split <;> simp
   · rw [if_neg hab]
     refine sum_eq_zero (fun s _ => ?_)
     by_cases ha:q01 s ∈ q32 R a
     · have hb:q01 s ∉ q32 R b:= fun hb =>
         disjoint_leftF.mp (qgs hR hab) ha hb
       simp [f, g, ha, hb]
     · simp [f, g, ha]

def q0a {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (x:Fin L → ℝ):ℝ :=
 ∑ a:ι → Fin L, ∑ b:ι → Fin L, c a*c b *
   ∏ i:ι, (if some i = m then x (a i)*x (b i) else if a i = b i then x (a i) else 0)

lemma q9x {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} {R:ℝ} (hR:1 ≤ R) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   (∑ z:q1t W R → Finset ι × Finset ι,
     (let z':= q41 z
      q3q R c (fun i => q01 (z' i).1) *
      q3q R c (fun i => q01 (z' i).2)) *
        ∏ p:q1t W R, q0v (q24 p) m (z p)) =
     q0a c m (q3a W R):= by
 rw [q90 (v:= fun z =>
   q3q R c (fun i => q01 (z i).1) *
   q3q R c (fun i => q01 (z i).2))]
 unfold q3q q0a
 let T:= q1t W R
 rw [q4s c c
   (fun _ j (s:Finset T × Finset T) => if q01 s.1 ∈ q32 R j then 1 else 0)
   (fun _ j (s:Finset T × Finset T) => if q01 s.2 ∈ q32 R j then 1 else 0)
   (fun i => q16 (fun p:T => q24 p) m i)]
 refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
 congr 1
 exact prod_congr rfl (fun i _ => q97 hR m i (a i) (b i))

lemma qh3 {ι:Type*} [DecidableEq ι] (S:Finset ι) (q:ι → ℕ)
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

lemma qdo {W ν:ℕ} (hW:0 < W) (S:Finset ℕ)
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
 rw [← hprod, qh3 L q hcop]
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

lemma q8v {W ν:ℕ} (S:Finset ℕ)
   (hp:∀ p ∈ S, p.Prime) (a:ℕ → ℕ)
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

lemma qgl {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   (q a c:ℕ) :
   (∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), q82 (n+c)) =
     q5u (y+c) q (a+c)-q5u (x+c) q (a+c):= by
 classical
 let P:ℕ → Prop:= fun p => p.Prime ∧ p ≡ a+c [MOD q]
 let I:= (IocF (⌊x⌋₊+c) (⌊y⌋₊+c)).filter P
 let S:= ((IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q])).filter
   (fun n => (n+c).Prime)
 have he:(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), q82 (n+c)) =
     ∑ n ∈ S, realLog ((n+c:ℕ):ℝ):= by simp only [S, sum_filter, q82]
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
 rw [hbij, q5u, q5u, Nat.floor_add_natCast hx,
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

lemma q9h {x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y)
   {q a c:ℕ} (hq:0 < q) (ha:(a+c).Coprime q) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ a [MOD q]), q82 (n+c)) -
     (y-x)/(q.totient:ℝ)| ≤
     q0p (y+c) q+q0p (x+c) q:= by
 rw [qgl hx hxy]
 have he:q5u (y+c) q (a+c)-q5u (x+c) q (a+c) -
     (y-x)/(q.totient:ℝ) =
   (q5u (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) -
   (q5u (x+c) q (a+c)-(x+c)/(q.totient:ℝ)):= by
   rw [sub_div, add_div, add_div]
   ring
 rw [he]
 have htri:= abs_sub_le
   (q5u (y+c) q (a+c)-(y+c)/(q.totient:ℝ)) 0
   (q5u (x+c) q (a+c)-(x+c)/(q.totient:ℝ))
 simp only [sub_zero, zero_sub, abs_neg] at htri
 exact htri.trans (add_le_add (qbw hq ha) (qbw hq ha))

lemma q6c {ι:Type*} [DecidableEq ι] {s:Finset ι} (h:s.card ≤ 1) :
   s = ∅ ∨ ∃ i, s = {i}:= by
 rcases s.eq_empty_or_nonempty with he | ⟨i, hi⟩
 · exact Or.inl he
 · exact Or.inr ⟨i, Finset.Subset.antisymm (fun j hj => mem_singletonF.mpr
     (card_le_one.mp h j hj i hi)) (Finset.singleton_subset_iff.mpr hi)⟩

def q08 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (r d:Finset ι):ℝ :=
 if r.card ≤ 1 ∧ d ⊆ r then ((p-1)⁻¹)^r.card*(-p)^d.card else 0

def q1y {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι):ℝ :=
 if d ∪ e = ∅ then 1
 else if (d ∪ e).card = 1 ∧ q0t m (d ∪ e) = d ∪ e
   then (m.elim p (fun _ => p-1))⁻¹ else 0

lemma q49 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, q08 p ∅ d*f d) = f ∅:= by
 rw [sum_eq_single ∅]
 · simp [q08]
 · intro d _ hd
   have hn:¬d ⊆ ∅:= fun h => hd (Finset.subset_empty.mp h)
   simp [q08, hn]
 · simp

lemma q2h {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (i:ι) (f:Finset ι → ℝ) :
   (∑ d:Finset ι, q08 p {i} d*f d) = (p-1)⁻¹*(f ∅-p*f {i}):= by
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
   simp [q08]
   ring
 · intro d _ hd
   have hn:¬ d ⊆ {i}:= fun h => hd (mem_filter.mpr ⟨mem_univF _, h⟩)
   simp [q08, hn]

lemma q2w {ι:Type*} [DecidableEq ι] (m:Option ι) (i:ι) :
   q0t m {i} = if some i = m then ∅ else {i}:= by
 by_cases h:some i = m
 · subst m
   simp [q0t]
 · cases m with
   | none => simp [q0t]
   | some j =>
     rw [if_neg h]
     ext a
     have hij:i ≠ j:= fun he => h (congrArg some he)
     simp [q0t, mem_eraseF, mem_singletonF, and_iff_right_of_imp
       (fun ha:a = i => ha ▸ hij)]

lemma q4u {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι) :
   q1y p m (∅:Finset ι) ∅ = 1:= by simp [q1y]

lemma q28 {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {d e:Finset ι} {i:ι} (h:d ∪ e = {i}) :
   q1y p m d e = if some i = m then 0 else (m.elim p (fun _ => p-1))⁻¹:= by
 unfold q1y
 rw [h, q2w]
 by_cases hi:some i = m <;> simp [hi]

lemma qho {ι:Type*} [DecidableEq ι] (p:ℝ) (m:Option ι)
   {i j:ι} (hij:i ≠ j) :
   q1y p m {i} {j} = 0:= by
 have htwo:({i} ∪ {j}:Finset ι).card = 2:= by
   rw [Finset.singleton_union, Finset.card_insert_of_notMem (by simpa using hij)]
   simp
 have he:({i} ∪ {j}:Finset ι) ≠ ∅:= fun h => by simp [h] at htwo
 unfold q1y
 rw [if_neg he, if_neg (fun h => by have:= h.1; omega)]

lemma qa1 {ι:Type*} [Fintype ι] [DecidableEq ι]
   (p:ℝ) (m:Option ι) (a b:Finset ι) :
   (∑ d:Finset ι, ∑ e:Finset ι, q08 p a d*q08 p b e *
     q1y p m d e) = q1p p m (a, b):= by
 classical
 by_cases ha:a.card ≤ 1
 · by_cases hb:b.card ≤ 1
   · let q:= m.elim p (fun _ => p-1)
     let M:= q1y p m
     let C:= q08 (ι:= ι) p
     have hsum:(∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) =
         ∑ d:Finset ι, C a d*(∑ e:Finset ι, C b e*M d e):= by
       refine sum_congr rfl (fun d _ => ?_)
       simp only [mul_sum, mul_assoc]
     change (∑ d:Finset ι, ∑ e:Finset ι, C a d*C b e*M d e) = _
     rw [hsum]
     rcases q6c ha with (rfl | ⟨i, rfl⟩) <;>
       rcases q6c hb with (rfl | ⟨j, rfl⟩)
     · cases m <;> simp [C, M, q49, q4u, q1p, q0t]
     · dsimp only [C, M]
       rw [q49, q2h, q4u,
         q28 p m (by simp:(∅:Finset ι) ∪ {j} = {j})]
       by_cases h:some j = m <;>
         simp [q1p, q2w, h, show q0t m (∅:Finset ι) = ∅ by cases m <;> simp [q0t],
           div_eq_mul_inv]; ring_nf; simp
     · dsimp only [C, M]
       rw [q2h]
       simp_rw [q49]
       rw [q4u, q28 p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases h:some i = m <;>
         simp [q1p, q2w, h, show q0t m (∅:Finset ι) = ∅ by cases m <;> simp [q0t],
           div_eq_mul_inv]; ring_nf; simp
     · dsimp only [C, M]
       rw [q2h]
       simp_rw [q2h]
       rw [q4u,
         q28 p m (by simp:(∅:Finset ι) ∪ {j} = {j}),
         q28 p m (by simp:({i}:Finset ι) ∪ ∅ = {i})]
       by_cases hij:i = j
       · subst j
         rw [q28 p m (by simp:({i}:Finset ι) ∪ {i} = {i})]
         by_cases hi:some i = m <;>
           simp [q1p, q2w, hi, div_eq_mul_inv, pow_succ]
         all_goals ring
       · rw [qho p m hij]
         by_cases hi:some i = m <;> by_cases hj:some j = m
         · exact (hij (Option.some.inj (hi.trans hj.symm))).elim
         all_goals (simp [q1p, q2w, hi, hj, Ne.symm hij,
           div_eq_mul_inv, pow_succ]; ring)
   · simp [q08, q1p, hb]
 · simp [q08, q1p, ha]

def q0d {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ)
   (d:β → Finset ι):ℝ :=
 ∑ r:β → Finset ι, y r*∏ j:β, q08 (p j) (r j) (d j)

def qeb (β ι:Type*) :
   ((β → Finset ι) × (β → Finset ι)) ≃ (β → Finset ι × Finset ι) where
 toFun d j:= (d.1 j, d.2 j)
 invFun z:= (fun j => (z j).1, fun j => (z j).2)
 left_inv _ := Prod.ext rfl rfl
 right_inv _ := funext (fun _ => Prod.eta _)

lemma q6q {β ι:Type*} [Fintype β] [DecidableEq β]
   [Fintype ι] [DecidableEq ι] (p:β → ℝ) (y:(β → Finset ι) → ℝ) (m:Option ι) :
   (∑ d:β → Finset ι, ∑ e:β → Finset ι,
     q0d p y d*q0d p y e *
       ∏ j:β, q1y (p j) m (d j) (e j)) =
     ∑ a:β → Finset ι × Finset ι, y (fun j => (a j).1)*y (fun j => (a j).2) *
       ∏ j:β, q1p (p j) m (a j):= by
 classical
 rw [← Fintype.sum_prod_type' (fun (d e:β → Finset ι) =>
   q0d p y d*q0d p y e *
     ∏ j:β, q1y (p j) m (d j) (e j))]
 calc
   (∑ d:(β → Finset ι) × (β → Finset ι), q0d p y d.1 *
     q0d p y d.2*∏ j:β, q1y (p j) m (d.1 j) (d.2 j)) =
       ∑ z:β → Finset ι × Finset ι,
         q0d p y (fun j => (z j).1)*q0d p y (fun j => (z j).2) *
           ∏ j:β, q1y (p j) m (z j).1 (z j).2:= by
     exact sum_equivT (qeb β ι) _ _ (fun _ => rfl)
   _ = ∑ r:β → Finset ι, ∑ s:β → Finset ι, y r*y s *
       ∏ j:β, q1p (p j) m (r j, s j):= by
     unfold q0d
     rw [q4s y y
       (fun j r (z:Finset ι × Finset ι) => q08 (p j) r z.1)
       (fun j s (z:Finset ι × Finset ι) => q08 (p j) s z.2)
       (fun j z => q1y (p j) m z.1 z.2)]
     refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
     congr 1
     refine prod_congr rfl (fun j _ => ?_)
     rw [sum_prod_type]
     exact qa1 (p j) m (r j) (s j)
   _ = _:= by
     rw [← Fintype.sum_prod_type' (fun (r s:β → Finset ι) =>
       y r*y s*∏ j:β, q1p (p j) m (r j, s j))]
     exact sum_equivT (qeb β ι) _ _ (fun _ => rfl)

def q5v {β ι:Type*} [Fintype β] [DecidableEq ι]
   (a:β → Finset ι) (i:ι):Finset β :=
 univF.filter (fun p => i ∈ a p)

def q18 {T:Finset ℕ} {ι:Type*} [DecidableEq ι]
   (a:T → Finset ι):Finset T :=
 univF.filter (fun p => a p ≠ ∅)

lemma qgu {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {s t:Finset T} (hst:s ⊆ t) :
   q01 s ≤ q01 t :=
 Finset.prod_le_prod_of_subset_of_one_le' hst (fun p _ _ => hT p p.2)

lemma qe1 {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p) (a:T → Finset ι) :
   q01 (q18 a) ≤
     ∏ i:ι, q01 (q5v a i):= by
 classical
 unfold q01 q18 q5v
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

def q1e {T:Finset ℕ} {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (R:ℝ) (c:(ι → Fin L) → ℝ) (a:T → Finset ι):ℝ :=
 q3q R c (fun i => q01 (q5v a i))

lemma q9n {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) {L:ℕ} (hL:0 < L) {R:ℝ} (hR:1 ≤ R)
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0)
   {r:T → Finset ι} (hr:q1e R c r ≠ 0) :
   (q01 (q18 r):ℝ) ≤ R:= by
 by_contra! h
 apply hr
 unfold q1e
 apply qfl hL hR c hc
 apply h.trans_le
 rw [← cast_prod]
 exact_mod_cast qe1 hT r

lemma q5p {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (y:(T → Finset ι) → ℝ) (R:ℝ)
   (hy:∀ r, y r ≠ 0 → (q01 (q18 r):ℝ) ≤ R)
   {d:T → Finset ι} (hd:q0d (fun p:T => (p:ℕ)) y d ≠ 0) :
   (∀ p, (d p).card ≤ 1) ∧ (q01 (q18 d):ℝ) ≤ R:= by
 classical
 obtain ⟨r, hr⟩:∃ r:T → Finset ι, y r*∏ p:T,
     q08 (p:ℕ) (r p) (d p) ≠ 0:= by
   by_contra! hh
   exact hd (sum_eq_zero (fun r _ => hh r))
 have hr₁:∀ p:T, (r p).card ≤ 1 ∧ d p ⊆ r p:= by
   intro p
   by_contra h
   have hzero:q08 (p:ℕ) (r p) (d p) = 0:= if_neg h
   exact hr (by rw [prod_eq_zero (mem_univF p) hzero, mul_zero])
 have hr₂:y r ≠ 0:= fun h => hr (by rw [h, zero_mul])
 have hsub:q18 d ⊆ q18 r:= by
   intro p hp
   have hd':= (mem_filter.mp hp).2
   apply mem_filter.mpr
   refine ⟨mem_univF _, fun he => ?_⟩
   exact hd' (Finset.subset_empty.mp (he ▸ (hr₁ p).2))
 exact ⟨fun p => (card_le_cardF (hr₁ p).2).trans (hr₁ p).1,
   (cast_le.mpr (qgu hT hsub)).trans (hy r hr₂)⟩

def q2f (W L:ℕ) (R:ℝ):ℝ :=
 ((W.totient:ℝ)/(W:ℝ))*realLog R/(L:ℝ)

lemma qcm {W L:ℕ} (hW:0 < W) (hL:0 < L) {R:ℝ} (hR:1 < R) :
   0 < q2f W L R :=
 div_pos (mul_pos (div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW))
   (log_posR hR)) (cast_posN.mpr hL)

lemma q3v {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   Tendsto (q2f W L) atTop atTop:= by
 have hρ:(0:ℝ) < W.totient/(W:ℝ) :=
   div_pos (cast_posN.mpr (totient_pos.mpr hW)) (cast_posN.mpr hW)
 have ht:= tendsto_log_atTop.const_mul_atTop hρ
 exact ht.atTop_div_const (cast_posN.mpr hL)

lemma q4z {W L:ℕ} (hW:0 < W) (j:Fin L) :
   Tendsto (fun R:ℝ => q3a W R j/q2f W L R) atTop (𝓝 1):= by
 obtain ⟨C, _, hC⟩:= qfv hW
 have hL:0 < L:= Nat.zero_lt_of_lt j.isLt
 have habs:∀ᶠ R:ℝ in atTop, |q3a W R j-q2f W L R| ≤ C:= by
   filter_upwards [eventually_ge_atTop (1:ℝ)] with R hR
   exact hC R hR j
 have ht:Tendsto (fun R:ℝ =>
     (q3a W R j-q2f W L R)/q2f W L R) atTop (𝓝 0) :=
   tendsto_bdd_div_atTop_nhds_zero
     (habs.mono (fun t h => (abs_le.mp h).1))
     (habs.mono (fun t h => (abs_le.mp h).2))
     (q3v hW hL)
 have ht':= ht.add (tendsto_const_nhds (x:= (1:ℝ)) (f:= (atTop:Filter ℝ)))
 have he:(fun R:ℝ => (q3a W R j-q2f W L R)/q2f W L R+1)
     =ᶠ[atTop] (fun R:ℝ => q3a W R j/q2f W L R):= by
   filter_upwards [eventually_gt_atTop (1:ℝ)] with R hR
   rw [sub_div, div_self (qcm hW hL hR).ne', sub_add_cancel]
 simpa only [zero_add] using ht'.congr' he

def q26 {ι:Type*} [Fintype ι] (m:Option ι):ℕ :=
 Fintype.card ι+m.elim 0 (fun _ => 1)

lemma qee {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:Option ι) (u:ℝ) (x:Fin L → ℝ) :
   q0a c m (fun j => u*x j) =
     u^q26 m*q0a c m x:= by
 classical
 have hprod:(∏ i:ι, u*(if some i = m then u else 1)) = u^q26 m:= by
   rw [prod_mul_distrib, prod_const, card_univ]
   cases m with
   | none => simp [q26]
   | some j =>
     rw [show (∏ i:ι, if some i = some j then u else 1) = u by
       rw [Finset.prod_eq_single j]
       · simp
       · intro i _ h
         simp [h]
       · simp]
     simp [q26, pow_succ]
 unfold q0a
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

lemma q8c {ι:Type*} [Fintype ι] [DecidableEq ι]
   {W L:ℕ} (hW:0 < W) (c:(ι → Fin L) → ℝ) (m:Option ι) :
   Tendsto (fun R:ℝ => q0a c m (fun j => q3a W R j/q2f W L R))
     atTop (𝓝 (q0a c m (fun _ => 1))):= by
 unfold q0a
 apply tendsto_finsetSum _ (fun a _ => ?_)
 apply tendsto_finsetSum _ (fun b _ => ?_)
 apply Tendsto.const_mul
 apply tendsto_finsetProd _ (fun i _ => ?_)
 have h₁:= q4z hW (a i)
 have h₂:= q4z hW (b i)
 by_cases hi:some i = m
 · simpa only [hi, if_true] using h₁.mul h₂
 · by_cases hab:a i = b i
   · simpa only [hi, if_false, hab, if_true] using h₁
   · simpa only [hi, if_false, hab] using
       (tendsto_const_nhds (x:= (0:ℝ)) (f:= (atTop:Filter ℝ)))

lemma qc3 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) :
   q0a c (none:Option ι) (fun _ => 1) = ∑ a:ι → Fin L, (c a)^2:= by
 classical
 unfold q0a
 simp only [Option.some_ne_none, if_false]
 refine sum_congr rfl (fun a _ => ?_)
 rw [sum_eq_single a]
 · simp [pow_two]
 · intro b _ hb
   have hne:¬ ∀ i, a i = b i:= fun h => hb (funext h).symm
   obtain ⟨i, hi⟩:= not_forall.mp hne
   rw [prod_eq_zero (mem_univF i) (if_neg hi), mul_zero]
 · simp

lemma qb4 {ι σ:Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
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

lemma qc4 {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (c:(ι → Fin L) → ℝ) (m:ι) (j₀:Fin L) :
   q0a c (some m) (fun _ => 1) =
     ∑ a ∈ (univF:Finset (ι → Fin L)).filter (fun a => a m = j₀),
       (∑ j:Fin L, c (update a m j))^2:= by
 classical
 unfold q0a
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
   exact qb4 a m c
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

lemma q9b {ι:Type*} [Fintype ι] [DecidableEq ι]
   {p:ℝ} (hp:2 ≤ p) (d:Finset ι) :
   (∑ r:Finset ι, |q08 p r d|) ≤ (1+(p-1)⁻¹)^Fintype.card ι:= by
 classical
 let w:= (p-1)⁻¹
 have hw:0 ≤ w:= inv_nonneg.mpr (by linarith)
 by_cases hd:d.card ≤ 1
 · rcases q6c hd with (rfl | ⟨i, rfl⟩)
   · rw [← q58 w]
     refine sum_le_sum (fun r _ => ?_)
     unfold q08
     split
     · rw [Finset.card_empty, pow_zero, mul_one, abs_of_nonneg (pow_nonneg hw _)]
     · rw [abs_zero]
       exact pow_nonneg hw _
   · rw [sum_eq_single ({i}:Finset ι)]
     · have he:w*p = 1+w:= by
         unfold w
         field_simp [show p-1 ≠ 0 by linarith]
         ring
       simp only [q08, Finset.card_singleton, le_refl, and_self,
         if_true, pow_one, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (p-1)⁻¹ from hw), abs_of_nonneg (show 0 ≤ p by linarith)]
       change w*p ≤ (1+w)^Fintype.card ι
       rw [he]
       apply le_self_pow₀ (by linarith)
       exact Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨i⟩)
     · intro r _ hr
       have h:¬ (r.card ≤ 1 ∧ ({i}:Finset ι) ⊆ r):= by
         rintro ⟨hc, hsub⟩
         exact hr (Finset.eq_of_subset_of_card_le hsub (by simpa using hc)).symm
       rw [q08, if_neg h, abs_zero]
     · simp
 · have hz:∀ r:Finset ι, q08 p r d = 0:= by
     intro r
     unfold q08
     rw [if_neg (fun h => hd ((card_le_cardF h.2).trans h.1))]
   simp only [hz, abs_zero, Finset.sum_const_zero]
   exact pow_nonneg (by linarith) _

lemma qc6 {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) (y:(T → Finset ι) → ℝ) {C:ℝ} (hC:0 ≤ C)
   (hy:∀ r, |y r| ≤ C) (d:T → Finset ι) :
   |q0d (fun p:T => (p:ℕ)) y d| ≤
     C*(∏ p:T, (1+q24 p))^Fintype.card ι:= by
 classical
 unfold q0d
 calc
     _ ≤ ∑ r:T → Finset ι, |y r*∏ p:T, q08 (p:ℕ) (r p) (d p)| :=
       abs_sum_le_sum_abs _ _
     _ ≤ ∑ r:T → Finset ι, C*∏ p:T, |q08 (p:ℕ) (r p) (d p)|:= by
       refine sum_le_sum (fun r _ => ?_)
       rw [abs_mul, Finset.abs_prod]
       exact mulRight_le (hy r) (prod_nonneg (fun _ _ => abs_nonneg _))
     _ = C*∏ p:T, (∑ a:Finset ι, |q08 (p:ℕ) a (d p)|):= by
       rw [← mul_sum, ← prod_sumT (fun (p:T) (r:Finset ι) =>
         |q08 (p:ℕ) r (d p)|)]
     _ ≤ _:= by
       rw [← prod_pow]
       apply mulLeft_le _ hC
       refine prod_le_prod (fun p _ => sum_nonneg (fun _ _ => abs_nonneg _)) (fun p _ => ?_)
       exact q9b (by exact_mod_cast hT p p.2) (d p)

lemma qb2 {T:Finset ℕ} (hT:∀ p ∈ T, 0 < p)
   (s t:Finset T) :
   q01 (s ∪ t) ≤ q01 s*q01 t:= by
 classical
 have he:= Finset.prod_union_inter (s₁:= s) (s₂:= t) (f:= fun p:T => (p:ℕ))
 change q01 (s ∪ t)*q01 (s ∩ t) =
   q01 s*q01 t at he
 rw [← he]
 exact Nat.le_mul_of_pos_right _ (prod_pos (fun p _ => hT p p.2))

lemma qdn {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 2 ≤ p) {R:ℝ} (hR:0 ≤ R) (S:Finset (T → Finset ι))
   (hS:∀ d ∈ S, (∀ p, (d p).card ≤ 1) ∧ (q01 (q18 d):ℝ) ≤ R) :
   (S.card:ℝ) ≤ R*(∏ p:T, (1+q24 p))^Fintype.card ι:= by
 classical
 let g:T → Finset ι → ℝ:= fun p d => (q24 p)^d.card
 have hlocal:∀ p:T, 0 ≤ q24 p:= by
   intro p
   have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
   exact inv_nonneg.mpr (by linarith)
 calc
   _ = ∑ _d ∈ S, (1:ℝ):= by simp
   _ ≤ ∑ d ∈ S, R*∏ p:T, g p (d p):= by
     refine sum_le_sum (fun d hd => ?_)
     obtain ⟨hvalid, hR'⟩:= hS d hd
     have hpos:(0:ℝ) < q01 (q18 d):= by exact cast_posN.mpr (prod_pos (fun p _ => by have:= hT p p.2; omega))
     have hprod:((q01 (q18 d):ℕ):ℝ)⁻¹ ≤ ∏ p:T, g p (d p):= by
       rw [q01, cast_prod, ← prod_inv_distrib, q18, prod_filter]
       refine prod_le_prod (fun p _ => by split <;> positivity) (fun p _ => ?_)
       by_cases hp:d p = ∅
       · simp [hp, g]
       · have hc:(d p).card = 1:= le_antisymm (hvalid p)
           (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hp))
         simp only [if_pos hp, g, hc, pow_one]
         have h:(2:ℝ) ≤ (p:ℕ):= by exact_mod_cast hT p p.2
         exact inv_anti₀ (by linarith) (by linarith)
     calc
       1 = (q01 (q18 d):ℝ) *
           (q01 (q18 d):ℝ)⁻¹:= (mul_inv_cancel₀ hpos.ne').symm
       _ ≤ R*(∏ p:T, g p (d p)):= mul_le_mul hR' hprod (inv_nonneg.mpr hpos.le) hR
   _ ≤ ∑ d:T → Finset ι, R*∏ p:T, g p (d p) :=
     sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun d _ _ =>
       mul_nonneg hR (prod_nonneg (fun p _ => pow_nonneg (hlocal p) _)))
   _ = _:= by
     rw [← mul_sum, ← prod_sumT g, ← prod_pow]
     simp only [g, q58]

def q33 {ι:Type*} {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d:T → Finset ι):ℝ:= by
 classical
 exact if ∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i then 1 else 0

lemma qhh {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (n:ℕ) (d e:T → Finset ι) :
   q33 h n d*q33 h n e =
     q33 h n (fun p => d p ∪ e p):= by
 classical
 have he:(∀ p:T, ∀ i ∈ d p ∪ e p, (p:ℕ) ∣ n+h i) ↔
     (∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i) ∧ (∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i):= by
   constructor
   · exact fun hh => ⟨fun p i hi => hh p i (Finset.mem_union_left _ hi),
       fun p i hi => hh p i (Finset.mem_union_right _ hi)⟩
   · rintro ⟨hd, he⟩ p i hi
     exact (mem_unionF.mp hi).elim (hd p i) (he p i)
 unfold q33
 by_cases hd:∀ p:T, ∀ i ∈ d p, (p:ℕ) ∣ n+h i
 · by_cases he':∀ p:T, ∀ i ∈ e p, (p:ℕ) ∣ n+h i
   · rw [if_pos hd, if_pos he', if_pos (he.mpr ⟨hd, he'⟩), one_mul]
   · rw [if_pos hd, if_neg he', if_neg (fun h => he' (he.mp h).2), mul_zero]
 · rw [if_neg hd, if_neg (fun h => hd (he.mp h).1), zero_mul]

def q0u {ι:Type*} (h:ι → ℕ) (m:Option ι) (n:ℕ):ℝ :=
 m.elim 1 (fun i => q82 (n+h i))

def q4d {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (n:ℕ):ℝ :=
 ∑ d:T → Finset ι, coeff d*q33 h n d

lemma q8y {ι:Type*} [Fintype ι] [DecidableEq ι]
   {T:Finset ℕ} (h:ι → ℕ) (coeff:(T → Finset ι) → ℝ) (S:Finset ℕ) (m:Option ι) :
   (∑ n ∈ S, q4d h coeff n^2*q0u h m n) =
     ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
       ∑ n ∈ S, q33 h n (fun p => d p ∪ e p)*q0u h m n:= by
 classical
 calc
   _ = ∑ n ∈ S, ∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
         (q33 h n (fun p => d p ∪ e p)*q0u h m n):= by
     refine sum_congr rfl (fun n _ => ?_)
     rw [pow_two, q4d, Finset.sum_mul_sum, sum_mul]
     simp only [sum_mul]
     refine sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => ?_))
     rw [← qhh]
     ring
   _ = _:= by
     rw [sum_comm]
     refine sum_congr rfl (fun d _ => ?_)
     rw [sum_comm]
     refine sum_congr rfl (fun e _ => ?_)
     rw [mul_sum]

def qb1 {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (W:ℕ) (d:T → Finset ι):ℕ :=
 W*q01 (q18 d)

lemma qh8 {W:ℕ} {T:Finset ℕ}
   (hp:∀ p ∈ T, p.Prime) (hndvd:∀ p ∈ T, ¬ p ∣ W) (s:Finset T) :
   (W*q01 s).totient = W.totient*∏ p ∈ s, ((p:ℕ)-1):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hmap:q01 s = ∏ p ∈ s.map e, p:= by rw [prod_map]; rfl
 have hprime:∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have hcop:W.Coprime (q01 s) :=
   Nat.Coprime.prod_right (fun p _ => ((hp p p.2).coprime_iff_not_dvd.mpr (hndvd p p.2)).symm)
 rw [Nat.totient_mul hcop, hmap, Nat.totient_eq_div_primeFactors_mul (∏ p ∈ s.map e, p),
   primeFactors_prod hprime, Nat.div_self (prod_pos (fun p hp => (hprime p hp).pos)),
   one_mul, prod_map]
 rfl

lemma qi0 {ι:Type*} [DecidableEq ι] {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (d:T → Finset ι) :
   0 < qb1 W d :=
 mul_posN hW (prod_pos (fun p _ => (hp p p.2).pos))

def q22 {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):ℝ :=
 m.elim 2 (fun i => q0p (y+h i) q+q0p (x+h i) q)

lemma qd3 {ι:Type*} (h:ι → ℕ) (m:Option ι)
   (x y:ℝ) (q:ℕ):0 ≤ q22 h m x y q:= by
 cases m with
 | none => norm_num [q22]
 | some i => exact add_nonneg (q27 _ _) (q27 _ _)

lemma qd4 {ι:Type*} [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ q1t W R, Injective (fun i => h i % p))
   (m:Option ι) (d:q1t W R → Finset ι) :
   |(∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]),
     q33 h n d*q0u h m n) -
     ((y-x)/(m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))) *
     (∏ p:q1t W R, q1y (p:ℕ) m (d p) ∅)| ≤
     q22 h m x y (qb1 W d):= by
 classical
 let T:= q1t W R
 let P:= q18 d
 let Q:= qb1 W d
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hp:∀ p ∈ T, p.Prime:= fun p hp => q1q hp
 have hn:∀ p ∈ T, ¬ p ∣ W:= fun p hp => q3p hp
 by_cases hg:∀ p:T, (d p).card ≤ 1 ∧ q0t m (d p) = d p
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
   obtain ⟨z, hz⟩:= qdo (ν:= ν) hW (P.map e)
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
   have hsum:(∑ n ∈ I, q33 h n d*q0u h m n) =
       ∑ n ∈ (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]), q0u h m n:= by
     have heq:I.filter (fun n => ∀ p:T, ∀ j ∈ d p, (p:ℕ) ∣ n+h j) =
         (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ z [MOD Q]):= by
       ext n
       simp only [I, mem_filter, hroot, hz, and_assoc]
     simp only [q33, ite_mul, one_mul, zero_mul]
     rw [← sum_filter, heq]
   have hmean:(∏ p:T, q1y (p:ℕ) m (d p) ∅) =
       ∏ p ∈ P, (m.elim (p:ℝ) (fun _ => (p:ℝ)-1))⁻¹:= by
     rw [show P = univF.filter (fun p => d p ≠ ∅) from rfl, prod_filter]
     refine prod_congr rfl (fun p _ => ?_)
     by_cases hu:d p = ∅
     · simp [hu, q4u]
     · have hc:(d p).card = 1:= le_antisymm (hg p).1
         (Finset.card_pos.mpr (nonempty_iff_ne_emptyF.mpr hu))
       simp [q1y, hu, hc, (hg p).2]
   rw [hsum, hmean]
   have hQpos:= qi0 hW hp d
   cases m with
   | none =>
     simp only [q0u, q22, Option.elim_none, sum_const, nsmul_eq_mul, mul_one]
     have hscale:(y-x)/(W:ℝ)*∏ p ∈ P, (↑(p:ℕ):ℝ)⁻¹ = (y-x)/(Q:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       simp only [Q, qb1, q01, P, cast_mul, cast_prod]
     rw [hscale]
     exact qd1 hx hxy hQpos
   | some j =>
     simp only [q0u, q22, Option.elim_some]
     have hscale:(y-x)/(W.totient:ℝ)*∏ p ∈ P, ((↑(p:ℕ):ℝ)-1)⁻¹ =
         (y-x)/(Q.totient:ℝ):= by
       rw [prod_inv_distrib, div_eq_mul_inv, mul_assoc, ← mul_inv]
       congr 1
       rw [show Q = W*q01 P from rfl, qh8 hp hn,
         cast_mul, cast_prod]
       congr 1
       apply congrArg (fun x:ℝ => (W.totient:ℝ)*x)
       exact prod_congr rfl (fun p _ => by rw [cast_subN (hp p p.2).one_le, cast_one])
     rw [hscale]
     apply q9h hx hxy hQpos
     change (z+h j).Coprime Q
     rw [hQ]
     have hzm:= (hz z).mp (ModEq.refl _)
     apply q8v _ (fun p hp' => by
       obtain ⟨p, _, rfl⟩:= mem_map.mp hp'
       exact hp p p.2) a hzm (hcop j)
     intro p hs
     obtain ⟨p, hp', rfl⟩:= mem_map.mp hs
     change a p % (p:ℕ) ≠ h j % (p:ℕ)
     rw [ha p hp']
     intro he
     have hj:iₚ p hp' = j:= hsep p p.2 he
     have hi:= hip p hp'
     rw [hj, ← (hg p).2, qbp] at hi
     exact hi.1 rfl
 · obtain ⟨p, hpbad⟩:= not_forall.mp hg
   have hne:d p ≠ ∅:= by
     intro h
     apply hpbad
     rw [h]
     cases m <;> simp [q0t]
   have hpzero:q1y (p:ℕ) m (d p) ∅ = 0:= by
     simp only [q1y, Finset.union_empty, if_neg hne]
     rw [if_neg (fun hh => hpbad ⟨hh.1.le, hh.2⟩)]
   have hzero:∑ n ∈ I, q33 h n d*q0u h m n = 0:= by
     refine sum_eq_zero (fun n hnI => ?_)
     by_cases hs:∀ q:T, ∀ i ∈ d q, (q:ℕ) ∣ n+h i
     · rw [q33, if_pos hs, one_mul]
       have hc:(d p).card ≤ 1:= card_le_one.mpr (fun i hi j hj => by
         apply hsep p p.2
         exact ModEq.add_left_cancel' n ((modEq_zero_iff_dvd.mpr (hs p i hi)).trans
           (modEq_zero_iff_dvd.mpr (hs p j hj)).symm))
       have hmask:q0t m (d p) ≠ d p:= fun he => hpbad ⟨hc, he⟩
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
     · rw [q33, if_neg hs, zero_mul]
   rw [hzero, prod_eq_zero (mem_univF p) hpzero, mul_zero, sub_zero, abs_zero]
   exact qd3 _ _ _ _ _

lemma qgy {α:Type*} [Fintype α] (coeff:α → ℝ)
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

lemma qh4 {ι:Type*} [DecidableEq ι]
   (p:ℝ) (m:Option ι) (d e:Finset ι) :
   q1y p m d e = q1y p m (d ∪ e) ∅:= by
 simp only [q1y, Finset.union_empty]

def q1d {ι:Type*} [Fintype ι] [DecidableEq ι]
   (W:ℕ) (R:ℝ) (y:(q1t W R → Finset ι) → ℝ) (m:Option ι):ℝ :=
 ∑ a:q1t W R → Finset ι × Finset ι, y (fun p => (a p).1)*y (fun p => (a p).2) *
   ∏ p:q1t W R, q1p (p:ℕ) m (a p)

set_option maxHeartbeats 1500000 in
lemma q8a {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   {R x y:ℝ} (hx:0 ≤ x) (hxy:x ≤ y) (hRx:R ≤ x)
   (hsep:∀ p ∈ q1t W R, Injective (fun i => h i % p))
   (a:(q1t W R → Finset ι) → ℝ)
   (m:Option ι) {B:ℝ} (hB:0 ≤ B)
   (hcoeff:∀ d, |q0d (fun p:q1t W R => (p:ℕ)) a d| ≤ B) :
   let T:= q1t W R;
   let coeff:= q0d (fun p:T => (p:ℕ)) a;
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W]);
   |(∑ n ∈ I, q4d h coeff n^2*q0u h m n) -
     ((y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ)))*q1d W R a m| ≤
     B^2*(∑ de ∈ S ×ˢ S, q22 h m x y (qb1 W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let T:= q1t W R
 let coeff:= q0d (fun p:T => (p:ℕ)) a
 let I:= (IocF ⌊x⌋₊ ⌊y⌋₊).filter (fun n => n ≡ ν [MOD W])
 let F:= (y-x)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))
 let obs:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   ∑ n ∈ I, q33 h n (fun p => de.1 p ∪ de.2 p)*q0u h m n
 let pred:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   F*∏ p:T, q1y (p:ℕ) m (de.1 p) (de.2 p)
 let err:(T → Finset ι) × (T → Finset ι) → ℝ:= fun de =>
   q22 h m x y (qb1 W (fun p => de.1 p ∪ de.2 p))
 have he:∀ de, |obs de-pred de| ≤ err de:= by
   intro de
   unfold obs pred err
   have he':(∏ p:T, q1y (p:ℕ) m (de.1 p) (de.2 p)) =
       ∏ p:T, q1y (p:ℕ) m (de.1 p ∪ de.2 p) ∅ :=
     prod_congr rfl (fun p _ => qh4 _ _ _ _)
   rw [he']
   exact qd4 hW h hcop hx hxy hRx hsep m _
 change |(∑ n ∈ I, q4d h coeff n^2*q0u h m n) -
   F*q1d W R a m| ≤ _
 rw [q8y, q1d, ← q6q]
 have hobs:(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*obs de :=
   (Fintype.sum_prod_type' (fun (d e:T → Finset ι) => coeff d*coeff e*obs (d, e))).symm
 have hpred:F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, q1y (p:ℕ) m (d p) (e p)) =
     ∑ de:(T → Finset ι) × (T → Finset ι), coeff de.1*coeff de.2*pred de:= by
   rw [sum_prod_type]
   simp only [mul_sum]
   exact sum_congr rfl (fun d _ => sum_congr rfl (fun e _ => by unfold pred; ring))
 change |(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e*obs (d, e)) -
   F*(∑ d:T → Finset ι, ∑ e:T → Finset ι, coeff d*coeff e *
     ∏ p:T, q1y (p:ℕ) m (d p) (e p))| ≤ _
 rw [hobs, hpred]
 exact qgy coeff obs pred err hB hcoeff he

lemma qff {ι:Type*} [DecidableEq ι] {T:Finset ℕ}
   (d e:T → Finset ι) :
   q18 (fun p => d p ∪ e p) = q18 d ∪ q18 e:= by
 classical
 ext p
 simp [q18, Finset.union_eq_empty]
 tauto

lemma q8t {ι:Type*} [Fintype ι] [DecidableEq ι] {T:Finset ℕ}
   (hT:∀ p ∈ T, 0 < p) (S:Finset (T → Finset ι)) (W:ℕ) {R:ℝ}
   (hS:∀ d ∈ S, (q01 (q18 d):ℝ) ≤ R)
   (E:ℕ → ℝ) (hE:∀ q, 0 ≤ E q) :
   (∑ de ∈ S ×ˢ S, E (qb1 W (fun p => de.1 p ∪ de.2 p))) ≤
     ∑ s ∈ (univF:Finset (Finset T)).filter (fun s => (q01 s:ℝ) ≤ R^2),
       ((Fintype.card (Finset ι × Finset ι):ℝ)^s.card)*E (W*q01 s):= by
 classical
 let P:((T → Finset ι) × (T → Finset ι)) → Finset T :=
   fun de => q18 de.1 ∪ q18 de.2
 let Z:= (univF:Finset (Finset T)).filter (fun s => (q01 s:ℝ) ≤ R^2)
 have hmap:∀ de ∈ S ×ˢ S, P de ∈ Z:= by
   intro de hde
   obtain ⟨hd, he⟩:= mem_productF.mp hde
   have hna:= cast_nonneg (α:= ℝ) (q01 (q18 de.2))
   have hR:0 ≤ R:= hna.trans (hS _ he)
   refine mem_filter.mpr ⟨mem_univF _, ?_⟩
   have hu:= (cast_le.mpr (qb2 hT _ _) :
     ((q01 (P de):ℕ):ℝ) ≤
       ↑(q01 (q18 de.1)*q01 (q18 de.2)))
   rw [cast_mul] at hu
   exact hu.trans ((mul_le_mul (hS _ hd) (hS _ he) hna hR).trans_eq ((pow_two R).symm))
 simp only [qb1, qff]
 change (∑ de ∈ S ×ˢ S, E (W*q01 (P de))) ≤ _
 rw [← Finset.sum_fiberwise_of_maps_to' hmap (fun s => E (W*q01 s))]
 refine sum_le_sum (fun s _ => ?_)
 let F:= (S ×ˢ S).filter (fun de => P de = s)
 change (∑ _de ∈ F, E (W*q01 s)) ≤ _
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

lemma qe3 {T:Finset ℕ} (hp:∀ p ∈ T, p.Prime) :
   Injective (q01 (T:= T)):= by
 let e:T ↪ ℕ:= ⟨Subtype.val, Subtype.val_injective⟩
 have hprime (s:Finset T):∀ p ∈ s.map e, p.Prime:= by
   intro p pp
   obtain ⟨p, _, rfl⟩:= mem_map.mp pp
   exact hp p p.2
 have he (s:Finset T):(q01 s).primeFactors = s.map e:= by
   rw [show q01 s = ∏ p ∈ s.map e, p by rw [prod_map]; rfl,
     primeFactors_prod (hprime s)]
 intro s t h
 apply Finset.map_injective e
 rw [← he, ← he, h]

lemma qcu {W:ℕ} {T:Finset ℕ}
   (hW:0 < W) (hp:∀ p ∈ T, p.Prime) (hndvd:∀ p ∈ T, ¬ p ∣ W)
   (K:ℕ) (Z:Finset (Finset T)) :
   (∑ s ∈ Z, ((K:ℝ)^s.card)^2/((W*q01 s).totient:ℝ)) ≤
     (1/(W.totient:ℝ))*(∏ p:T, (1+q24 p))^(K^2):= by
 let w:T → ℝ:= fun p => q24 p
 let z:T → ℝ:= fun p => (K:ℝ)^2*w p
 have hφ:(0:ℝ) < W.totient:= cast_posN.mpr (totient_pos.mpr hW)
 have hw:∀ p:T, 0 ≤ w p:= fun p => q3o (hp p p.2)
 have he (s:Finset T):((K:ℝ)^s.card)^2/((W*q01 s).totient:ℝ) =
     (1/(W.totient:ℝ))*∏ p ∈ s, z p:= by
   rw [qh8 hp hndvd, cast_mul, cast_prod]
   have hprod:(∏ p ∈ s, (((p:ℕ)-1:ℕ):ℝ)) = (∏ p ∈ s, (((p:ℕ):ℝ)-1)):= by
     refine prod_congr (rfl:s = s) (fun (p:T) _ => ?_)
     rw [cast_subN (hp p p.2).one_le, cast_one]
   rw [hprod]
   unfold z w q24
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

lemma qbv {α:Type*} (S:Finset α)
   (q:α → ℕ) (hq:Set.InjOn q S) (w:α → ℝ) {x:ℝ} (hx:2 ≤ x) {Q:ℕ}
   (hQ:(Q:ℝ) ≤ x) (hmap:∀ s ∈ S, q s ∈ IccF 1 Q) :
   (∑ s ∈ S, w s*q0p x (q s))^2 ≤
     (∑ q ∈ IccF 1 Q, q0p x q)*((2*realLog x+1)*x) *
     ∑ s ∈ S, (w s)^2/((q s).totient:ℝ):= by
 classical
 let E:= q0p x
 have hE:∀ j, 0 ≤ E j:= q27 x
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
   have h:= qfm hx hl ((cast_le.mpr hu).trans hQ)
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

lemma qgx {x z C D l A B:ℝ} {d j:ℕ}
   (hx:0 ≤ x) (hl:1 ≤ l) (hC:0 ≤ C) (hD:0 ≤ D)
   (hB:0 ≤ B)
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

lemma qgw (hbv:q1l) (d j:ℕ) :
   ∃ B C T : ℝ, 2 ≤ T ∧ 0 ≤ C ∧ ∀ {α:Type} (S:Finset α) (q:α → ℕ) (w:α → ℝ)
     {t D:ℝ} {Q:ℕ}, T ≤ t → 1 ≤ realLog t → (Q:ℝ) ≤ t →
     Q ≤ ⌊sqrtR t/realLog t^B⌋₊ →
     Set.InjOn q S → (∀ s ∈ S, q s ∈ IccF 1 Q) → 0 ≤ D →
     (∑ s ∈ S, (w s)^2/((q s).totient:ℝ)) ≤ D*(realLog t)^d →
     ∑ s ∈ S, w s*q0p t (q s) ≤
       sqrtR (3*C*D)*(t/(realLog t)^j):= by
 have hA:(0:ℝ) < ((d+2*j+1:ℕ):ℝ):= by positivity
 obtain ⟨B, C, T, hT, h⟩:= hbv _ hA
 refine ⟨B, max C 0, T, hT, le_max_right _ _, ?_⟩
 intro α S q w t D Q ht hlog hQt hQ hinj hmap hD htot
 have ha:= h t ht Q hQ
 rw [rpow_natCast] at ha
 have ham:∑ q ∈ IccF 1 Q, q0p _ q ≤
     max C 0*t/(realLog t)^(d+2*j+1):= ha.trans
   (divRight_le (mulRight_le (le_max_left _ _) (by linarith)) (by positivity))
 exact qgx (show 0 ≤ t by linarith) hlog (le_max_right _ _) hD
   (sum_nonneg (fun s _ => div_nonneg (sq_nonneg _) (cast_nonneg _)))
   ham htot (qbv S q hinj w (hT.trans ht) hQt hmap)

def q3b {α:Type*} [Fintype α] (c:α → ℝ):ℝ :=
 1+∑ a:α, |c a|

lemma q6j {α:Type*} [Fintype α] (c:α → ℝ) :
   0 < q3b c:= by
 unfold q3b
 linarith [sum_nonneg (s:= (univF:Finset α)) (fun a _ => abs_nonneg (c a))]

lemma q5l {α:Type*} [Fintype α] (c:α → ℝ) (a:α) :
   |c a| ≤ q3b c :=
 (Finset.single_le_sum (fun a _ => abs_nonneg (c a)) (mem_univF a)).trans
   (by unfold q3b; linarith)

def q0n (W:ℕ) (R:ℝ):ℝ :=
 ∏ p ∈ q1t W R, (1+q24 p)

lemma q2m (W:ℕ) (R:ℝ):1 ≤ q0n W R :=
 Finset.one_le_prod (fun p hp => by linarith [q3o (q1q hp)])

lemma q36 (W:ℕ) (R:ℝ) :
   (∏ p:q1t W R, (1+q24 p)) = q0n W R :=
 (Finset.prod_subtype (q1t W R) (fun _ => Iff.rfl) (fun p => 1+q24 p)).symm

lemma q2x {W:ℕ} (hW:0 < W) :
   ∃ A:ℝ, 0 < A ∧ ∀ R:ℝ, 2 ≤ R → q0n W R ≤ A*realLog R:= by
 obtain ⟨C, hC⟩:= q5r hW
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
 have hh:q0n W R ≤ 8*ρ*realLog R+C:= hC R hR
 dsimp [A]
 linarith [le_max_left C 0]

lemma q54 {W L:ℕ} (hW:0 < W) (hL:0 < L) :
   ∀ᶠ R:ℝ in atTop, q0n W R ≤ (9*(L:ℝ))*q2f W L R:= by
 obtain ⟨C, hC⟩:= q5r hW
 have hg:= (q3v (L:= 1) hW Nat.one_pos).eventually_ge_atTop C
 filter_upwards [eventually_ge_atTop (2:ℝ), hg] with R hR hc
 have hmain:q0n W R ≤ 8*((W.totient:ℝ)/W)*realLog R+C:= hC R hR
 simp only [q2f, cast_one, div_one] at hc
 have hl:(L:ℝ) ≠ 0:= cast_ne_zero.mpr hL.ne'
 have he:9*(L:ℝ)*q2f W L R = 9*((W.totient:ℝ)/W)*realLog R:= by
   unfold q2f
   calc
     _ = 9*((((W.totient:ℝ)/W)*realLog R/L)*L):= by ring
     _ = _:= by rw [div_mul_cancel₀ _ hl]; ring
 rw [he]
 linarith only [hc, hmain]

lemma qc7 {a b A U K C ε:ℝ} {n:ℕ}
   (hU:0 < U) (hA:0 ≤ A) (hC:0 ≤ C) (hε:0 ≤ ε)
   (h:|a-b| ≤ C*A^n*ε) (hAK:A ≤ K*U) :
   |a/U^n-b/U^n| ≤ C*K^n*ε:= by
 rw [← sub_div, abs_div, abs_of_pos (pow_pos hU _), div_le_iff₀ (pow_pos hU _)]
 calc
   _ ≤ C*A^n*ε:= h
   _ ≤ C*(K*U)^n*ε :=
     mulRight_le (mulLeft_le (pow_le_pow_left₀ hA hAK _) hC) hε
   _ = _:= by rw [mul_pow]; ring

lemma q5z {ι:Type*} [Fintype ι] [DecidableEq ι]
   {L:ℕ} (hL:0 < L) (c:(ι → Fin L) → ℝ) {ε:ℝ} (hε:0 < ε) :
   ∃ D:ℕ, 2 ≤ D ∧ ∀ W:ℕ, 0 < W → (∀ p ≤ D, p.Prime → p ∣ W) →
     ∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
       |q1d W R (q1e R c) m/q2f W L R^q26 m -
         q0a c m (fun _ => 1)| ≤ ε:= by
 classical
 let C:= q3b c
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
 let n:= q26 m
 let U:= q2f W L
 let Tail:= Real.exp (K/(D:ℝ))-1
 have hTail:0 ≤ Tail:= sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by dsimp [K]; positivity))
 have hK:(1:ℝ) ≤ 9*(L:ℝ):= by
   have hh:(1:ℝ) ≤ L:= by exact_mod_cast hL
   linarith
 have hn:n ≤ Fintype.card ι+1:= by cases m <;> simp [n, q26]
 have hlim:= q8c hW c m
 have herr:∀ᶠ R:ℝ in atTop,
     |q0a c m (fun j => q3a W R j/U R) -
       q0a c m (fun _ => 1)| < ε/2:= by
   simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim _ (show (0:ℝ) < ε/2 by linarith)
 filter_upwards [eventually_gt_atTop (1:ℝ), q54 hW hL, herr]
   with R hR hA hlimR
 have hU:0 < U R:= qcm hW hL hR
 have hUn:0 < U R^n:= pow_pos hU _
 have hC:0 ≤ C:= (q6j c).le
 let T:= q1t W R
 let v:(T → Finset ι × Finset ι) → ℝ:= fun z =>
   q1e R c (fun p => (z p).1)*q1e R c (fun p => (z p).2)
 have hv:∀ z, |v z| ≤ C^2:= by
   intro z
   dsimp only [v]
   rw [abs_mul, pow_two]
   exact mul_le_mul
     (q69 hR.le c hC (q5l c) _)
     (q69 hR.le c hC (q5l c) _) (abs_nonneg _) hC
 have h:= q6r hD hWD R m v (sq_nonneg C) hv
 have hd:(∑ z:T → Finset ι × Finset ι, v z *
     ∏ p:T, q0v (q24 p) m (z p)) = q0a c m (q3a W R) :=
   q9x hR.le c m
 rw [hd] at h
 have hlhs:|q1d W R (q1e R c) m -
     q0a c m (q3a W R)| ≤ C^2*q0n W R^n*Tail:= h
 have hpoly:q0a c m (fun j => q3a W R j/U R) =
     q0a c m (q3a W R)/U R^n:= by
   have he:q3a W R = fun j:Fin L => U R*(q3a W R j/U R):= by
     funext j
     rw [mul_div_left_comm, div_self hU.ne', mul_one]
   have hm:= qee c m (U R) (fun j => q3a W R j/U R)
   rw [← he] at hm
   exact (eq_div_iff hUn.ne').mpr (by rw [mul_comm]; exact hm.symm)
 have hnorm:= qc7 hU (le_trans zero_le_one (q2m W R))
   (sq_nonneg C) hTail hlhs hA
 rw [← hpoly] at hnorm
 have hnorm':_ ≤ B*Tail:= hnorm.trans
   (mulRight_le (mulLeft_le (pow_le_pow_right₀ hK hn) (sq_nonneg C)) hTail)
 have htri:= abs_sub_le
   (q1d W R (q1e R c) m/U R^n)
   (q0a c m (fun j => q3a W R j/U R))
   (q0a c m (fun _ => 1))
 exact htri.trans (by linarith only [hnorm', hlimR, hsmall])

def q09 (X:ℝ):ℝ:= X^(1/8:ℝ)

lemma q59:Tendsto q09 atTop atTop :=
 tendsto_rpow_atTop (by norm_num)

lemma qec {X:ℝ} (hX:0 ≤ X) :
   q09 X^(2:ℕ) = X^(1/4:ℝ):= by
 unfold q09
 rw [← rpow_natCast, ← rpow_mul hX]
 norm_num

lemma q1u :
   ∀ᶠ X:ℝ in atTop, 2 ≤ q09 X ∧ q09 X ≤ X/2:= by
 have hlarge:= (tendsto_rpow_atTop (y:= 7/8) (by norm_num)).eventually_ge_atTop 2
 filter_upwards [q59.eventually_ge_atTop 2, hlarge, eventually_ge_atTop (0:ℝ)]
   with X hX hpow hX₀
 refine ⟨hX, (le_div_iff₀ (by norm_num:(0:ℝ) < 2)).mpr ?_⟩
 calc
   q09 X*2 ≤ X^(1/8:ℝ)*X^(7/8:ℝ) :=
     mulLeft_le hpow (by exact zero_le_two.trans hX)
   _ = X:= by rw [← Real.rpow_add_of_nonneg hX₀ (by norm_num) (by norm_num)]; norm_num

lemma q3w (a:ℝ) {b c:ℝ} (hb:0 < b) (hc:0 < c) :
   ∀ᶠ t:ℝ in atTop, realLog t^a ≤ c*t^b:= by
 have ht:= (isLittleO_log_rpow_rpow_atTop a hb).bound hc
 filter_upwards [ht, eventually_ge_atTop (1:ℝ)] with t h ht₁
 have hn:0 ≤ realLog t:= log_nonnegR ht₁
 simpa only [Real.norm_of_nonneg (rpow_nonneg hn _),
   Real.norm_of_nonneg (rpow_nonneg (zero_le_one.trans ht₁) _)] using h

lemma q5y {A B:ℝ} (hA:0 < A) :
   ∀ᶠ t:ℝ in atTop,
     A*t^(1/4:ℝ) ≤ t ∧ A*t^(1/4:ℝ) ≤ sqrtR t/realLog t^B:= by
 have h₁:= (tendsto_rpow_atTop (y:= 3/4) (by norm_num)).eventually_ge_atTop A
 have h₂:= q3w B (b:= 1/4) (by norm_num) (inv_pos.mpr hA)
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

lemma qbo {X t:ℝ} (hX:0 ≤ X) (ht:X/2 ≤ t) :
   q09 X^(2:ℕ) ≤ 2*t^(1/4:ℝ):= by
 have ht':0 ≤ t:= by linarith
 rw [qec hX]
 calc
   X^(1/4:ℝ) ≤ (2*t)^(1/4:ℝ) :=
     rpow_le_rpow hX (by linarith) (by norm_num)
   _ = (2:ℝ)^(1/4:ℝ)*t^(1/4:ℝ):= mul_rpow (by norm_num) ht'
   _ ≤ _:= by
     refine mulRight_le ?_ (rpow_nonneg ht' _)
     conv_rhs => rw [← rpow_one (2:ℝ)]
     exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)

lemma qfk {η:ℝ} (hη:0 < η) (c:ℕ) :
   Tendsto (fun X:ℝ => η*X+(c:ℝ)) atTop atTop :=
 (tendsto_id.const_mul_atTop hη).atTop_add tendsto_const_nhds

lemma qaj {W:ℕ} (hW:0 < W) (B:ℝ) {η:ℝ}
   (hη:(1/2:ℝ) ≤ η) (c:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let t:= η*X+(c:ℝ)
     (⌊(W:ℝ)*q09 X^(2:ℕ)⌋₊:ℝ) ≤ t ∧
     ⌊(W:ℝ)*q09 X^(2:ℕ)⌋₊ ≤ ⌊sqrtR t/realLog t^B⌋₊:= by
 have hη':0 < η:= by linarith
 have hW':(0:ℝ) < W:= cast_posN.mpr hW
 have h:= (qfk hη' c).eventually
   (q5y (B:= B) (show 0 < 2*(W:ℝ) by positivity))
 filter_upwards [h, eventually_ge_atTop (0:ℝ)] with X hQ hX
 let t:= η*X+(c:ℝ)
 have ht:X/2 ≤ t:= by
   dsimp [t]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη) hX, cast_nonneg (α:= ℝ) c]
 have hbound:(W:ℝ)*q09 X^(2:ℕ) ≤ (2*(W:ℝ))*t^(1/4:ℝ):= by
   have hmul:= mulLeft_le (qbo hX ht) hW'.le
   simpa only [← mul_assoc, mul_comm (W:ℝ) 2] using hmul
 have hf:(⌊(W:ℝ)*q09 X^(2:ℕ)⌋₊:ℝ) ≤ (W:ℝ)*q09 X^(2:ℕ) :=
   floor_le (by positivity)
 exact ⟨hf.trans (hbound.trans hQ.1), le_floor (hf.trans (hbound.trans hQ.2))⟩

def qhs {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W:ℕ) (R:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ):ℕ → ℝ :=
 q4d h (q0d (fun p:q1t W R => (p:ℕ)) (q1e R c))

def qfh (W ν:ℕ) (X:ℝ):Finset ℕ :=
 (IocF ⌊X/2⌋₊ ⌊X⌋₊).filter (fun n => n ≡ ν [MOD W])

def q0o {ι:Type*} [Fintype ι] [DecidableEq ι] {L:ℕ}
   (W ν:ℕ) (X:ℝ) (c:(ι → Fin L) → ℝ) (h:ι → ℕ) (m:Option ι):ℝ :=
 ∑ n ∈ qfh W ν X, qhs W (q09 X) c h n^2*q0u h m n

lemma q7l {ι:Type*} [Fintype ι] [DecidableEq ι] {L W ν:ℕ}
   (hW:0 < W) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W) {X:ℝ}
   (hR:1 ≤ q09 X) (hRX:q09 X ≤ X/2)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (m:Option ι) :
   let R:= q09 X;
   let T:= q1t W R;
   let coeff:= q0d (fun p:T => (p:ℕ)) (q1e R c);
   let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0);
   |q0o W ν X c h m -
       ((X/2)/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
       q1d W R (q1e R c) m| ≤
     (q3b c*q0n W R^Fintype.card ι)^2 *
       (∑ de ∈ S ×ˢ S, q22 h m (X/2) X (qb1 W (fun p => de.1 p ∪ de.2 p))):= by
 classical
 dsimp only
 let R:= q09 X
 let T:= q1t W R
 let C:= q3b c
 let A:= q0n W R
 have hC:= (q6j c).le
 have hA:= (q2m W R).trans' zero_le_one
 have ha:∀ d, |q0d (fun p:T => (p:ℕ)) (q1e R c) d| ≤ C*A^Fintype.card ι:= by
   intro d
   change _ ≤ C*q0n W R^Fintype.card ι
   rw [← q36 W R]
   exact qc6 (fun p hp => (q1q hp).two_le)
     (q1e R c) hC (fun a => q69 hR c hC (q5l c) _) d
 have he:= q8a hW h hcop (show 0 ≤ X/2 by linarith)
   (show X/2 ≤ X by linarith) hRX
   (fun p hp => hsep p (q1q hp) (q3p hp))
   (q1e R c) m (mul_nonneg hC (pow_nonneg hA _)) ha
 dsimp only at he
 rw [show X-X/2 = X/2 by ring] at he
 exact he

lemma q6n {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) :
   ∀ᶠ X:ℝ in atTop,
     |q0o W ν X c h none -
       (X/2/(W:ℝ)) *
       q1d W (q09 X) (q1e (q09 X) c) none| ≤ X:= by
 classical
 obtain ⟨A₀, hA₀, hA⟩:= q2x hW
 let k:= Fintype.card ι
 let C:= q3b c
 let K:= 2*C^2*A₀^(4*k)
 have hK:0 < K:= by
   have hC:0 < C:= q6j c
   dsimp [K]
   positivity
 have hlog:= q3w (↑(4*k:ℕ)) (b:= 1/2) (by norm_num) (inv_pos.mpr hK)
 filter_upwards [q1u, eventually_ge_atTop (1:ℝ), hlog] with X hgeom hX hlogX
 let R:= q09 X
 let A:= q0n W R
 let T:= q1t W R
 let coeff:= q0d (fun p:T => (p:ℕ)) (q1e R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hR0:0 ≤ R:= zero_le_one.trans hR1
 have hA':0 ≤ A:= zero_le_one.trans (q2m W R)
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => q1q hp
 have hcount:= qdn (T:= T) (fun p hp' => (hp p hp').two_le) hR0 S
   (fun d hd => q5p (fun p hp' => (hp p hp').pos)
     (q1e R c) R (fun _ hr => q9n (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2)
 rw [q36] at hcount
 have herror:= q7l hW h hcop hR1 hgeom.2 hsep c none
 dsimp only at herror
 have hsum:(∑ de ∈ S ×ˢ S, q22 h none (X/2) X
     (qb1 W (fun p => de.1 p ∪ de.2 p))) = 2*(S.card:ℝ)^2:= by
   simp only [q22, Option.elim_none, sum_const, nsmul_eq_mul,
     Finset.card_product, cast_mul]
   ring
 have h₁:= herror.trans (show (C*A^k)^2 *
     (∑ de ∈ S ×ˢ S, q22 h none (X/2) X
       (qb1 W (fun p => de.1 p ∪ de.2 p))) ≤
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
     rw [show R^2 = X^(1/4:ℝ) from qec (by linarith)]
     calc
       _ = (K*K⁻¹)*(X^(1/4:ℝ)*X^(1/2:ℝ)):= by ring
       _ = _:= by rw [mul_inv_cancel₀ hK.ne', one_mul, ← rpow_add (by linarith)]; norm_num
   _ ≤ X:= (rpow_le_rpow_of_exponent_le hX (by norm_num:(3/4:ℝ) ≤ 1)).trans_eq (rpow_one _)

lemma qcn {C A D t l:ℝ} (hl:0 < l) (k:ℕ) :
   (C*(A*l)^k)^2*(D*(t/l^(2*k+2))) =
     ((C*A^k)^2*D)*(t/l^2):= by
 have he:l^(2*k) = (l^k)^2:= by rw [← pow_mul, Nat.mul_comm]
 rw [mul_pow, pow_add, he]
 field_simp
 ring

lemma qfu {X t l K:ℝ} (hX:0 ≤ X) (htX:t ≤ 2*X)
   (hl:1 ≤ l) (hK:0 ≤ K) (hKl:4*K ≤ l):K*(t/l^2) ≤ X/2:= by
 have hl₀:0 < l:= by linarith
 have hl':l ≤ l^2:= by nlinarith [mul_nonneg hl₀.le (sub_nonneg.mpr hl)]
 rw [← mul_div_assoc, div_le_iff₀ (sq_pos_of_pos hl₀)]
 have h₁:= mulLeft_le htX hK
 have h₂:= mulRight_le (hKl.trans hl') (show 0 ≤ X/2 by linarith)
 nlinarith only [h₁, h₂]

lemma q45 {ι:Type*} [Fintype ι] [DecidableEq ι] {W L:ℕ}
   (hW:0 < W) (hbv:q1l) (c:(ι → Fin L) → ℝ)
   {η:ℝ} (hη₀:(1/2:ℝ) ≤ η) (hη₁:η ≤ 1) (v:ℕ) :
   ∀ᶠ X:ℝ in atTop,
     let R:= q09 X;
     let t:= η*X+(v:ℝ);
     (q3b c*q0n W R^Fintype.card ι)^2 *
       (∑ s ∈ (univF:Finset (Finset (q1t W R))).filter
         (fun s => (q01 s:ℝ) ≤ R^2),
         (Fintype.card (Finset ι × Finset ι):ℝ)^s.card *
         q0p t (W*q01 s)) ≤ X/2:= by
 classical
 let k:= Fintype.card ι
 let K:= Fintype.card (Finset ι × Finset ι)
 let j:= 2*k+2
 let d:= K^2
 let C:= q3b c
 have hC:0 ≤ C:= (q6j c).le
 obtain ⟨A₀, hA₀, hEuler⟩:= q2x hW
 obtain ⟨B, Cbv, T₀, hT₀, hCbv, hbound⟩:= qgw hbv d j
 let D:= (1/(W.totient:ℝ))*A₀^d
 have hD:0 ≤ D:= by dsimp [D]; positivity
 let N:= sqrtR (3*Cbv*D)
 let Tail:= (C*A₀^k)^2*N
 have hTail:0 ≤ Tail:= by dsimp [Tail, N]; positivity
 have hη:0 < η:= by linarith
 have ht:= qfk hη v
 have hlog:= tendsto_log_atTop.comp ht
 filter_upwards [q1u, eventually_ge_atTop ((v:ℝ)+1),
   qaj hW B hη₀ v, ht.eventually_ge_atTop T₀,
   hlog.eventually_ge_atTop 1, hlog.eventually_ge_atTop (4*Tail)] with X hgeom hX hcut htT hlog₁ hlogTail
 dsimp only [Function.comp_apply] at htT hlog₁ hlogTail
 have ht₂ := hT₀.trans htT
 dsimp only
 let R:= q09 X
 let T:= q1t W R
 let A:= q0n W R
 let t:ℝ:= η*X+v
 let Z:= (univF:Finset (Finset T)).filter (fun s => (q01 s:ℝ) ≤ R^2)
 let Q:= ⌊(W:ℝ)*R^(2:ℕ)⌋₊
 let q:Finset T → ℕ:= fun s => W*q01 s
 let w:Finset T → ℝ:= fun s => (K:ℝ)^s.card
 have hX₀:0 ≤ X:= by linarith [cast_nonneg (α:= ℝ) v]
 have htX:t ≤ 2*X:= by
   dsimp only [t]
   have hmul:= mulRight_le hη₁ hX₀
   linarith only [hmul, hX]
 have hRt:R ≤ t:= hgeom.2.trans (by
   dsimp [t]
   nlinarith [mul_nonneg (sub_nonneg.mpr hη₀) hX₀, cast_nonneg (α:= ℝ) v])
 have hA:0 ≤ A:= zero_le_one.trans (q2m W R)
 have hAbound:A ≤ A₀*realLog t:= (hEuler R hgeom.1).trans
   (mulLeft_le (log_le_log (by linarith only [hgeom.1]) hRt) hA₀.le)
 have hp:∀ p ∈ T, p.Prime:= fun p hp => q1q hp
 have hnot:∀ p ∈ T, ¬ p ∣ W:= fun p hp => q3p hp
 have hinj:Injective q:= fun s t he =>
   qe3 hp (Nat.eq_of_mul_eq_mul_left hW he)
 have hmap:∀ s ∈ Z, q s ∈ IccF 1 Q:= by
   intro s hs
   have hp₀:0 < q01 s:= prod_pos (fun p _ => (hp p p.2).pos)
   refine memIccF.mpr ⟨mul_posN hW hp₀, le_floor ?_⟩
   change (↑(W*q01 s):ℝ) ≤ _
   rw [cast_mul]
   exact mulLeft_le (mem_filter.mp hs).2 (cast_nonneg W)
 have htot:= qcu hW hp hnot K Z
 rw [q36] at htot
 have htotal:∑ s ∈ Z, (w s)^2/((q s).totient:ℝ) ≤ D*realLog t^d :=
   htot.trans (by
     calc
       _ ≤ (1/(W.totient:ℝ))*(A₀*realLog t)^d :=
         mulLeft_le (pow_le_pow_left₀ hA hAbound _) (by positivity)
       _ = _:= by dsimp [D]; rw [mul_pow]; ring)
 have hBV:∑ s ∈ Z, w s*q0p t (q s) ≤ N*(t/(realLog t)^j) :=
   hbound Z q w htT hlog₁ hcut.1 hcut.2 hinj.injOn hmap hD htotal
 have hE:0 ≤ ∑ s ∈ Z, w s*q0p t (q s) :=
   sum_nonneg (fun s _ => mul_nonneg (pow_nonneg (cast_nonneg K) _) (q27 _ _))
 have hcoef:(C*A^k)^2 ≤ (C*(A₀*realLog t)^k)^2 :=
   pow_le_pow_left₀ (mul_nonneg hC (pow_nonneg hA _))
     (mulLeft_le (pow_le_pow_left₀ hA hAbound _) hC) 2
 change (C*A^k)^2*(∑ s ∈ Z, w s*q0p t (q s)) ≤ X/2
 calc
   _ ≤ (C*(A₀*realLog t)^k)^2*(N*(t/(realLog t)^j)) :=
     mul_le_mul hcoef hBV hE (sq_nonneg _)
   _ = Tail*(t/realLog t^2):= qcn (by linarith) k
   _ ≤ _:= qfu hX₀ htX hlog₁ hTail hlogTail

lemma q6o {ι:Type*} [Fintype ι] [DecidableEq ι] {W ν L:ℕ}
   (hW:0 < W) (hL:0 < L) (hbv:q1l)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) (m:ι) :
   ∀ᶠ X:ℝ in atTop,
     |q0o W ν X c h (some m) -
       (X/2/(W.totient:ℝ)) *
       q1d W (q09 X) (q1e (q09 X) c) (some m)| ≤ X:= by
 classical
 have he₁:= q45 hW hbv c (η:= 1) (by norm_num) le_rfl (h m)
 have he₂:= q45 hW hbv c (η:= 1/2) le_rfl (by norm_num) (h m)
 filter_upwards [q1u, he₁, he₂]
   with X hgeom he₁ he₂
 dsimp only at he₁ he₂
 let R:= q09 X
 let T:= q1t W R
 let coeff:= q0d (fun p:T => (p:ℕ)) (q1e R c)
 let S:Finset (T → Finset ι):= univF.filter (fun d => coeff d ≠ 0)
 let F:= (q3b c*q0n W R^Fintype.card ι)^2
 have hR1:1 ≤ R:= one_le_two.trans hgeom.1
 have hp:∀ p ∈ T, Nat.Prime p:= fun p hp => q1q hp
 have hs:∀ d ∈ S, (q01 (q18 d):ℝ) ≤ R:= fun d hd =>
   (q5p (fun p hp' => (hp p hp').pos)
     (q1e R c) R (fun _ hr => q9n (fun p hp' => (hp p hp').pos)
       hL hR1 c hc hr) (mem_filter.mp hd).2).2
 have hs₁:= q8t (fun p hp' => (hp p hp').pos) S W hs
   (q0p (X+h m)) (q27 _)
 have hs₂:= q8t (fun p hp' => (hp p hp').pos) S W hs
   (q0p (X/2+h m)) (q27 _)
 have herror:= q7l hW h hcop hR1 hgeom.2 hsep c (some m)
 dsimp only at herror
 refine herror.trans ?_
 change F*(∑ de ∈ S ×ˢ S,
   (q0p (X+h m) (qb1 W (fun p => de.1 p ∪ de.2 p)) +
   q0p (X/2+h m) (qb1 W (fun p => de.1 p ∪ de.2 p)))) ≤ X
 rw [sum_add_distrib, mul_add]
 rw [one_mul] at he₁
 rw [show (1/2:ℝ)*X = X/2 by ring] at he₂
 have hF:0 ≤ F:= sq_nonneg _
 have hb₁:= (mulLeft_le hs₁ hF).trans he₁
 have hb₂:= (mulLeft_le hs₂ hF).trans he₂
 linarith only [hb₁, hb₂]

def q23 {ι:Type*} [Fintype ι] (W L:ℕ) (X:ℝ)
   (m:Option ι):ℝ :=
 (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
   q2f W L (q09 X)^q26 m

lemma qcf {ι:Type*} [Fintype ι] {W L:ℕ}
   (hW:0 < W) (hL:0 < L) {X:ℝ} (hX:0 < X) (m:ι) :
   q23 W L X (some m) =
   q23 W L X (none:Option ι)*(realLog X/(8*(L:ℝ))):= by
 have hW':(W:ℝ) ≠ 0:= cast_ne_zero.mpr hW.ne'
 have hφ:(W.totient:ℝ) ≠ 0:= cast_ne_zero.mpr (totient_pos.mpr hW).ne'
 have hL':(L:ℝ) ≠ 0:= cast_ne_zero.mpr hL.ne'
 simp only [q23, q26, Option.elim_some, Option.elim_none, Nat.add_zero, pow_succ]
 have he:q2f W L (q09 X) =
     ((W.totient:ℝ)/W)*(realLog X/(8*(L:ℝ))):= by
   unfold q2f q09
   rw [log_rpow hX]
   field_simp
 rw [he]
 field_simp

lemma q95 {e X α U a b c:ℝ} {d:ℕ}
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

lemma q6e {ι:Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
   {W ν L:ℕ} (hW:0 < W) (hL:0 < L) (hbv:q1l)
   (h:ι → ℕ) (hcop:∀ i, (ν+h i).Coprime W)
   (hsep:∀ p, p.Prime → ¬ p ∣ W → Injective (fun i => h i % p))
   (c:(ι → Fin L) → ℝ) (hc:∀ a, L < ∑ i, ((a i).val+1) → c a = 0) {ε:ℝ} (hε:0 < ε)
   (hmodel:∀ᶠ R:ℝ in atTop, ∀ m:Option ι,
     |q1d W R (q1e R c) m/q2f W L R^q26 m -
       q0a c m (fun _ => 1)| ≤ ε) :
   ∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     (q0a c m (fun _ => 1)-2*ε)*q23 W L X m
       ≤ q0o W ν X c h m ∧
     q0o W ν X c h m
       ≤ (q0a c m (fun _ => 1)+2*ε)*q23 W L X m:= by
 let U:ℝ → ℝ:= fun X => q2f W L (q09 X)
 have hU:= (q3v hW hL).comp q59
 have hobs:∀ᶠ X:ℝ in atTop, ∀ m:Option ι,
     |q0o W ν X c h m -
       (X/2/m.elim (W:ℝ) (fun _ => (W.totient:ℝ))) *
         q1d W (q09 X) (q1e (q09 X) c) m| ≤ X:= by
   apply eventually_all.mpr
   intro m
   cases m with
   | none => exact q6n hW hL h hcop hsep c hc
   | some m => exact q6o hW hL hbv h hcop hsep c hc m
 filter_upwards [eventually_gt_atTop (0:ℝ), q59.eventually hmodel,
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
 have hdeg:1 ≤ q26 m:= by
   have hk:= Fintype.card_pos_iff.mpr (inferInstance:Nonempty ι)
   unfold q26
   omega
 have hUpos:0 < U X:= lt_of_lt_of_le zero_lt_one hU₁
 have hpow:U X ≤ U X^q26 m :=
   (pow_one (U X)).symm.trans_le (pow_le_pow_right₀ hU₁ hdeg)
 have hεpow:2*P ≤ ε*U X^q26 m:= by
   have h₁:2*(W:ℝ) ≤ U X*ε:= (div_le_iff₀ hε).mp hU₂
   have h₂:= mulRight_le hpow hε.le
   have h₃:= mulLeft_le hPW (by norm_num:(0:ℝ) ≤ 2)
   linarith only [h₁, h₂, h₃]
 have hα:0 ≤ X/2/P:= div_nonneg
   (div_nonneg hX.le (show (0:ℝ) ≤ 2 by norm_num)) hP.le
 have hXs:X ≤ ε*(X/2/P*U X^q26 m):= by
   have hh:= mulLeft_le hεpow hα
   have he:X/2/P*(2*P) = X:= by
     calc
       _ = (X/2*2/P)*P:= by ring
       _ = X/2*2:= div_mul_cancel₀ _ hP.ne'
       _ = X:= by ring
   rw [he] at hh
   exact hh.trans_eq (by ring)
 exact q95 hα hUpos hXs (ha m) (hb m)

lemma q9d {r I J L s ℓ b c:ℝ}
   (hr:0 ≤ r) (hI:0 < I) (hs:0 < s) (hℓ:0 < ℓ)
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

lemma qfj {k:ℕ} {I:ℝ} (hI:0 < I) :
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

lemma qcs {r k L:ℕ} (hk:0 < k) (hL:0 < L)
   (c:(Fin k → Fin L) → ℝ)
   (hc:∀ a, L < ∑ i:Fin k, ((a i).val+1) → c a = 0)
   (hI:0 < ∑ a:Fin k → Fin L, (c a)^2)
   (hvar:128*((r:ℝ)+1)*(∑ a:Fin k → Fin L, (c a)^2) <
     (1/(L:ℝ))*∑ m:Fin k,
       ∑ a ∈ (univF:Finset (Fin k → Fin L)).filter (fun a => a m = ⟨0, hL⟩),
         (∑ j:Fin L, c (update a m j))^2)
   (hbv:q1l) (h:Fin k → ℕ) (hinj:Injective h)
   {M b:ℕ} (hM:0 < M)
   (hadm:∀ p, p.Prime → ∃ x, ∀ i, ¬ p ∣ M*x+b+h i) (N:ℕ) :
   ∃ x, N < x ∧ r ≤ ((univF:Finset (Fin k)).filter
     (fun i => (M*x+b+h i).Prime)).card:= by
 classical
 let : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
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
 obtain ⟨ε, hε, hεI, hεJ⟩:= qfj (k:= k) hI'
 obtain ⟨D, _, hmodel⟩:= q5z hL c hε
 obtain ⟨W, ν, hW, hMW, _, hν, hWD, hcop, hsep⟩ :=
   qbi h hinj hM hadm D
 have he:= q6e hW hL hbv h hcop hsep c hc hε (hmodel W hW hWD)
 let B:ℕ:= univF.sup h
 have hB:∀ i, h i ≤ B:= fun i => Finset.le_sup (f:= h) (mem_univF i)
 have hall:∀ᶠ X:ℝ in atTop,
     (∀ m:Option (Fin k),
       (q0a c m (fun _ => 1)-2*ε)*q23 W L X m
         ≤ q0o W ν X c h m ∧
       q0o W ν X c h m
         ≤ (q0a c m (fun _ => 1)+2*ε)*q23 W L X m) ∧
     2 ≤ q09 X ∧ 2 ≤ X ∧ (B:ℝ) ≤ X ∧ 2*((M*N+b:ℕ):ℝ) ≤ X:= by
   filter_upwards [he, q1u, eventually_ge_atTop (2:ℝ),
     eventually_ge_atTop (B:ℝ), eventually_ge_atTop (2*((M*N+b:ℕ):ℝ))]
     with X hmom hR hX hBX hXN
   exact ⟨hmom, hR.1, hX, hBX, hXN⟩
 obtain ⟨X, hmom, hR, hX, hBX, hXN⟩:= hall.exists
 have hX₀:0 < X:= by linarith
 have hℓ:0 < realLog X:= log_posR (by linarith)
 let s:= q23 W L X (none:Option (Fin k))
 have hs:0 < s:= by
   unfold s q23
   simp only [Option.elim_none]
   exact mul_pos (div_pos (div_pos hX₀ (by norm_num)) (cast_posN.mpr hW))
     (pow_pos (qcm hW hL (by linarith)) _)
 let v:= s*(realLog X/(8*(L:ℝ)))
 have hv:0 ≤ v:= mul_nonneg hs.le (div_nonneg hℓ.le (by positivity))
 have hs1:q0o W ν X c h none ≤ 2*I*s:= by
   have hh:= (hmom (none:Option (Fin k))).2
   rw [qc3] at hh
   exact hh.trans (mulRight_le (by linarith only [hεI]) hs.le)
 have hpoint (m:Fin k):(Jm m-2*ε)*v ≤ q0o W ν X c h (some m):= by
   have hh:= (hmom (some m)).1
   rw [qc4 c m ⟨0, hL⟩, qcf hW hL hX₀] at hh
   exact hh
 have hs2:(J/2)*v ≤ ∑ m:Fin k, q0o W ν X c h (some m):= by
   have hh:= sum_le_sum (fun m (_:m ∈ (univF:Finset (Fin k))) => hpoint m)
   rw [← sum_mul, sum_sub_distrib, sum_const,
     card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
   exact (mulRight_le
     (show J/2 ≤ J-(k:ℝ)*(2*ε) by linarith only [hI_J, hεJ]) hv).trans hh
 have hgap:= q9d hr hI' hs hℓ hIJ hs1 hs2
 let S:= qfh W ν X
 let u:= qhs W (q09 X) c h
 have hnone:q0o W ν X c h none = ∑ n ∈ S, u n^2:= by
   simp only [q0o, q0u, Option.elim_none, mul_one, S, u]
 have hsome:(∑ m:Fin k, q0o W ν X c h (some m)) =
     ∑ n ∈ S, u n^2*∑ i:Fin k, q82 (n+h i):= by
   simp only [q0o, q0u, Option.elim_some, S, u]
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
 obtain ⟨n, hn, hrn⟩:= q77 r S (fun n i => n+h i) u
   (show 0 ≤ 2*realLog X by positivity) hlog hgap
 have hmod:n ≡ b [MOD M]:= ((mem_filter.mp hn).2.of_dvd hMW).trans hν
 have hbig:M*N+b < n:= by
   have hlt:= (Nat.floor_lt (show 0 ≤ X/2 by positivity)).mp
     (memIocF.mp (mem_filter.mp hn).1).1
   exact_mod_cast (show ((M*N+b:ℕ):ℝ) < n by linarith)
 obtain ⟨x, hx, rfl⟩:= qbh hbig hmod
 exact ⟨x, hx, hrn⟩

end MaynardH2

lemma PrimeCluster.q9w:MaynardH2.q1l → PrimeCluster.qh9:= by
 classical
 intro hbv r
 obtain ⟨k, L, hk, hL, c, _, hc, hI, hvar⟩ :=
   MaynardH2.qf5 (128*((r:ℝ)+1))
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
 obtain ⟨x, hx, hr⟩:= MaynardH2.qcs hk hL c hc hI hvar hbv h hinj hM hadm N
 let I:= (univF:Finset (Fin k)).filter (fun i => (M*x+b+h i).Prime)
 let f:Fin k ↪ ℕ:= ⟨h, hinj⟩
 have hmap:I.map f ⊆ H.filter (fun a => (M*x+b+a).Prime):= by
   intro a ha
   obtain ⟨i, hi, rfl⟩:= mem_map.mp ha
   exact mem_filter.mpr ⟨hmem i, (mem_filter.mp hi).2⟩
 refine ⟨x, hx, hr.trans ?_⟩
 simpa only [Finset.card_map] using card_le_cardF hmap

end

/-! ## Decreasing runs and the prime-gap binary series -/

private lemma qft {x w m : ℕ}
    (hcard : m + 2 ≤ ((Finset.Icc x (x + w)).filter Nat.Prime).card)
    (hgap : ∀ {a b c}, x ≤ a → c ≤ x + w → a < b → b < c →
      a.Prime → b.Prime → c.Prime → c - b < b - a) :
    ∃ n, ∀ i ∈ Finset.range m, primeGap (n + i + 1) < primeGap (n + i) := by
  let l := Nat.count Nat.Prime x
  let u := Nat.count Nat.Prime (x + w + 1)
  have hsize : ((Finset.Icc x (x + w)).filter Nat.Prime).card ≤ u - l := by
    rw [← Nat.card_Ico]
    apply Finset.card_le_card_of_injOn (Nat.count Nat.Prime)
    · intro a ha
      obtain ⟨ha, hp⟩ := Finset.mem_filter.mp ha
      obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp ha
      exact Finset.mem_Ico.mpr
        ⟨Nat.count_monotone _ hl, Nat.count_strict_mono hp (by omega)⟩
    · intro a ha b hb hab
      exact Nat.count_injective (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
  have hinf := Nat.infinite_setOfPred_prime
  refine ⟨l, ?_⟩
  intro i hi
  have hi := Finset.mem_range.mp hi
  have hleft : x ≤ Nat.nth Nat.Prime (l + i) :=
    (Nat.le_nth_count hinf x).trans (Nat.nth_monotone hinf (Nat.le_add_right l i))
  have hright : Nat.nth Nat.Prime (l + i + 1 + 1) ≤ x + w := by
    apply Nat.lt_succ_iff.mp
    have hil : l + i + 1 + 1 < u := by omega
    exact Nat.nth_lt_of_lt_count hil
  unfold primeGap
  exact hgap hleft hright
    (Nat.nth_strictMono hinf (by omega)) (Nat.nth_strictMono hinf (by omega))
    (Nat.nth_mem_of_infinite hinf _) (Nat.nth_mem_of_infinite hinf _)
    (Nat.nth_mem_of_infinite hinf _)

/-- Reflected powers of two ensure that every ordered triple has decreasing gaps. -/
private lemma qf4 (k : ℕ) :
    ∃ w : ℕ, ∃ H : Finset ℕ, H.card = k ∧
      (∀ a ∈ H, a ≤ w ∧ k.factorial ∣ a) ∧
      (∀ a ∈ H, ∀ b ∈ H, ∀ c ∈ H, a < b → b < c → c - b < b - a) := by
  let f : ℕ → ℕ := fun i => k.factorial * (2 ^ k - 2 ^ i)
  have hpos := Nat.factorial_pos k
  have hanti : StrictAntiOn f (Set.Iio k) := by
    intro i hi j hj hij
    have hpow : (2 : ℕ) ^ i < 2 ^ j := pow_lt_pow_right₀ (by decide) hij
    have htop : (2 : ℕ) ^ j ≤ 2 ^ k := pow_le_pow_right' (by decide) (Nat.le_of_lt hj)
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos
  refine ⟨k.factorial * 2 ^ k, (Finset.range k).image f, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj => hanti.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨Nat.mul_le_mul_left _ (Nat.sub_le ..), dvd_mul_right _ _⟩
  · intro a ha b hb c hc hab hbc
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hc
    simp only [Finset.mem_range] at hi hj hl
    have hji := (hanti.lt_iff_gt hi hj).mp hab
    have hlj := (hanti.lt_iff_gt hj hl).mp hbc
    have htop : (2 : ℕ) ^ i ≤ 2 ^ k := pow_le_pow_right' (by decide) hi.le
    have hji' : 2 ^ j * 2 ≤ (2 : ℕ) ^ i := by
      rw [← pow_succ]
      exact pow_le_pow_right' (by decide) hji
    have hlj' : (2 : ℕ) ^ l < 2 ^ j := pow_lt_pow_right₀ (by decide) hlj
    have hlow : 0 < (2 : ℕ) ^ l := by positivity
    dsimp only [f]
    rw [← Nat.mul_sub_left_distrib, ← Nat.mul_sub_left_distrib]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hpos

/-- A progression covering every excluded offset in a finite window. -/
private lemma qi2 {w : ℕ} {H : Finset ℕ} (hH : ∀ a ∈ H, a ≤ w) :
    ∃ M b : ℕ, 0 < M ∧
      (∀ x, M < x → ∀ a ≤ w, (M * x + b + a).Prime → a ∈ H) ∧
      (∀ p, p.Prime → p ∣ M → ∀ a ∈ H, ¬ p ∣ b + a) := by
  let S := Finset.Icc 0 w \ H
  let q (a : ℕ) := Nat.nth Nat.Prime (w + 1 + a)
  have hinf := Nat.infinite_setOfPred_prime
  have hqp (a : ℕ) : (q a).Prime := Nat.nth_mem_of_infinite hinf _
  have hqw (a : ℕ) : w < q a :=
    (Nat.lt_succ_self w).trans_le ((Nat.le_add_right (w + 1) a).trans ((Nat.nth_strictMono hinf).id_le _))
  have hqi : Function.Injective q := fun a b hab =>
    Nat.add_left_cancel (Nat.nth_injective hinf hab)
  have hpair : Set.Pairwise (S : Set ℕ) (Function.onFun Nat.Coprime q) := by
    intro a ha b hb hab
    exact (Nat.coprime_primes (hqp a) (hqp b)).2 (fun h => hab (hqi h))
  let M := ∏ a ∈ S, q a
  let b := Nat.chineseRemainderOfFinset (fun a => q a - a) q S
    (fun a _ => (hqp a).ne_zero) hpair
  have hM : 0 < M := Finset.prod_pos fun a _ => (hqp a).pos
  have hd (a : ℕ) (ha : a ∈ S) : q a ∣ (b : ℕ) + a := by
    have ha' := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp ha).1).2
    have hc := (b.property a ha).add_right a
    rw [Nat.sub_add_cancel (ha'.trans (hqw a).le)] at hc
    exact Nat.modEq_zero_iff_dvd.mp (hc.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  refine ⟨M, b, hM, ?_, ?_⟩
  · intro x hx a haw hp
    by_contra ha
    have hs : a ∈ S := Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le _, haw⟩, ha⟩
    have hqM : q a ∣ M := Finset.dvd_prod_of_mem q hs
    have hqx : q a < M * x + (b : ℕ) + a := by
      have hle := Nat.le_of_dvd hM hqM
      have hmx : x ≤ M * x := by
        calc
          x = 1 * x := (Nat.one_mul x).symm
          _ ≤ M * x := Nat.mul_le_mul_right x hM
      omega
    have hd' : q a ∣ M * x + (b : ℕ) + a := by
      rw [add_assoc]
      exact (dvd_mul_of_dvd_left hqM x).add (hd a hs)
    rcases hp.eq_one_or_self_of_dvd (q a) hd' with h | h
    · exact (hqp a).ne_one h
    · exact hqx.ne h
  · intro p hp hpM a ha hpa
    obtain ⟨u, hu, hpu⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff q).mp hpM
    have heq : p = q u := (Nat.prime_dvd_prime_iff_eq hp (hqp u)).mp hpu
    subst p
    have hcong := (Nat.modEq_zero_iff_dvd.mpr hpa).trans
      (Nat.modEq_zero_iff_dvd.mpr (hd u hu)).symm
    have hmod := Nat.ModEq.add_left_cancel' (b : ℕ) hcong
    have hua := (Finset.mem_Icc.mp (Finset.mem_sdiff.mp hu).1).2
    have hau := hmod.eq_of_lt_of_lt ((hH a ha).trans_lt (hqw u)) (hua.trans_lt (hqw u))
    exact (Finset.mem_sdiff.mp hu).2 (hau ▸ ha)

/-- A suitable affine progression has no prime dividing a form for every residue. -/
private lemma qh1 {k M b : ℕ} {H : Finset ℕ}
    (hcard : H.card = k) (hfac : ∀ a ∈ H, k.factorial ∣ a)
    (hcop : ∀ p, p.Prime → p ∣ M → ∀ a ∈ H, ¬ p ∣ b + a) :
    ∀ p, p.Prime → ∃ x, ∀ a ∈ H, ¬ p ∣ M * x + b + a := by
  classical
  intro p hp
  by_cases hM : p ∣ M
  · refine ⟨0, ?_⟩
    simpa using hcop p hp hM
  let : Fact p.Prime := ⟨hp⟩
  have hM' : (M : ZMod p) ≠ 0 := fun h => hM ((ZMod.natCast_eq_zero_iff M p).mp h)
  obtain ⟨r, hr⟩ : ∃ r : ZMod p, ∀ a ∈ H, r + (a : ZMod p) ≠ 0 := by
    by_cases hpk : p ≤ k
    · refine ⟨1, ?_⟩
      intro a ha
      have hd := (Nat.dvd_factorial hp.pos hpk).trans (hfac a ha)
      rw [(ZMod.natCast_eq_zero_iff a p).mpr hd, add_zero]
      exact one_ne_zero
    · let T : Finset (ZMod p) := H.image (fun a : ℕ => -(a : ZMod p))
      have hT : T.card < Fintype.card (ZMod p) := by
        rw [ZMod.card p]
        exact Finset.card_image_le.trans_lt (hcard.symm ▸ Nat.lt_of_not_ge hpk)
      obtain ⟨r, hr⟩ : ∃ r : ZMod p, r ∉ T := by
        by_contra! h
        have heq : T = Finset.univ := Finset.eq_univ_of_forall h
        rw [heq, Finset.card_univ] at hT
        exact (lt_irrefl _ hT)
      refine ⟨r, fun a ha h => hr ?_⟩
      exact Finset.mem_image.mpr ⟨a, ha, (eq_neg_of_add_eq_zero_left h).symm⟩
  let t : ZMod p := (M : ZMod p)⁻¹ * (r - (b : ZMod p))
  refine ⟨t.val, ?_⟩
  intro a ha hd
  have hz := (ZMod.natCast_eq_zero_iff _ p).mpr hd
  push_cast at hz
  rw [ZMod.natCast_zmod_val] at hz
  have heq : (M : ZMod p) * t + (b : ZMod p) = r := by
    dsimp [t]
    rw [← mul_assoc, mul_inv_cancel₀ hM', one_mul, sub_add_cancel]
  rw [heq] at hz
  exact hr a ha hz

private lemma q6p (m : ℕ) :
    ∃ n, ∀ i ∈ Finset.range m, primeGap (n + i + 1) < primeGap (n + i) := by
  have hmay := PrimeCluster.q9w
    (MaynardH2.qi3 OAI.LargePrimeGaps.qf1)
  obtain ⟨k, hk⟩ := hmay (m + 2)
  obtain ⟨w, H, hcard, hH, hgap⟩ := qf4 k
  obtain ⟨M, b, hM, hcover, hcop⟩ := qi2 (fun a ha => (hH a ha).1)
  have hadm := qh1 hcard (fun a ha => (hH a ha).2) hcop
  obtain ⟨x, hx, hsize⟩ := hk H M b hcard.ge hM hadm M
  let y := M * x + b
  have hwindow : m + 2 ≤ ((Finset.Icc y (y + w)).filter Nat.Prime).card := by
    refine hsize.trans (Finset.card_le_card_of_injOn (fun a => y + a) ?_ ?_)
    · intro a ha
      obtain ⟨haH, hap⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left (hH a haH).1 y⟩, hap⟩
    · intro a _ c _ hac
      exact Nat.add_left_cancel hac
  have hwindow_gap : ∀ {a c d}, y ≤ a → d ≤ y + w → a < c → c < d →
      a.Prime → c.Prime → d.Prime → d - c < c - a := by
    intro a c d hya hdw hac hcd hpa hpc hpd
    have help (z : ℕ) (hl : y ≤ z) (hu : z ≤ y + w) (hp : z.Prime) : z - y ∈ H := by
      exact hcover x hx (z - y) (by omega) (by
        change (y + (z - y)).Prime
        rwa [Nat.add_sub_of_le hl])
    have hdec := hgap (a - y) (help a hya (by omega) hpa)
      (c - y) (help c (by omega) (by omega) hpc) (d - y) (help d (by omega) hdw hpd)
      (by omega) (by omega)
    omega
  exact qft hwindow hwindow_gap

/-- Shifting a long decreasing run past a fixed index rules out an antitone tail. -/
private theorem qhe (n : ℕ) : ∃ i, primeGap (n + i) < primeGap (n + i + 1) := by
  by_contra! h
  have hmono : Antitone (fun i => primeGap (n + i)) := antitone_nat_of_succ_le h
  obtain ⟨k, hk⟩ := q6p (n + primeGap n + 1)
  have hbound (i : ℕ) (hi : i ≤ primeGap n + 1) : primeGap (k + n + i) + i ≤ primeGap n := by
    induction i with
    | zero => simpa [add_comm k n] using hmono (Nat.zero_le k)
    | succ i ih =>
      have hstep := hk (n + i) (Finset.mem_range.mpr (by omega))
      simp only [← Nat.add_assoc] at hstep ⊢
      have := ih (by omega)
      omega
  have := hbound _ le_rfl
  omega

private noncomputable def q8s (n : ℕ) : ℕ :=
  if primeGap n < primeGap (n + 1) then 1 else 0

private theorem qg7 (n : ℕ) : q8s n ≤ 1 := by
  unfold q8s
  split <;> omega

end OMAPrimeGapSeries

open OMAPrimeGapSeries OMA.S_mo_186663 in
theorem OMA.solution : type_of% @OMA.S_mo_186663.main := by
  refine ⟨q3n q8s 0, qcr q8s qg7 ?_ ?_, ?_⟩
  · intro k
    obtain ⟨n, hn⟩ := q6p k
    refine ⟨n, fun i hi => ?_⟩
    exact if_neg (not_lt_of_ge (hn i (Finset.mem_range.mpr hi)).le)
  · intro n
    obtain ⟨i, hi⟩ := qhe n
    exact ⟨i, by simp [q8s, hi]⟩
  · unfold q3n
    convert (q40 q8s qg7 0).hasSum using 1
    funext i
    by_cases hi : primeGap i < primeGap (i + 1) <;> simp [q3c, q8s, hi]
