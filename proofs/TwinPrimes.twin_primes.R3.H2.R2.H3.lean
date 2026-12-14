import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2
import Mathlib

-- Credit: @mattdax

/-
# Switching the shifts with four or more prime factors

For a squarefree shift with at least four prime factors, mark one
prime t. The remaining multiplier m contributes to the reciprocal
sum in H3. Summing the logarithms of all choices of t covers log p.
A uniform upper bound on pairs of primes t and mt−2 gives the result.
To handle all residue obstructions, including primes dividing m,
use a fractional sieve with the exact minimizing Selberg weights.

The large sieve and prime progression estimates adapt mse-511808
assembled by @deetilya, including @LordMike and the large-sieve inputs
from @Kay0k1 in Erdos968. Elementary estimates also use the Mertens
argument of @Oceanswave. The squarefree coprimality and filtered
Möbius identities adapt Erdos912 R2 H1 by @nnkostov. The product
distribution argument adapts A219842Chen.lean in this workspace.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos912.erdos_912.R2.H1.lean
-/

section
namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

def rates (g : ℕ → ℝ) (P : Finset ℕ) := ∀ q ∈ P, 0 ≤ g q ∧ g q < 1

def level (g : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1-g p)⁻¹
variable {g : ℕ → ℝ} {P J : Finset ℕ} {p : ℕ}

lemma level_pos (h : rates g P) : 0 < level g P :=
  prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr (h p hp).2)
end
end TwinLinear
end

section
section

namespace ShiftedPrimeBrun
open Finset Filter Real
open scoped BigOperators
noncomputable section
open scoped ArithmeticFunction.vonMangoldt

lemma log_factorial_eq_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ i ∈ Ioc 0 n, log (i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, log_mul (by positivity) (by positivity), ih,
      sum_Ioc_succ_top (Nat.zero_le n)]
    exact add_comm _ _

lemma log_factorial_eq_vonMangoldt_sum (n : ℕ) :
    log (n.factorial : ℝ) = ∑ d ∈ Ioc 0 n, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  calc
    _ = ∑ i ∈ Ioc 0 n, ∑ d ∈ Ioc 0 n, if d ∣ i then Λ d else 0 := by
      apply sum_congr rfl
      intro i hi
      have hi' := mem_Ioc.mp hi
      rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
      congr 1
      ext d
      simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨hd, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd hi'.1, (Nat.le_of_dvd hi'.1 hd).trans hi'.2⟩, hd⟩
      · exact fun ⟨_, hd⟩ => ⟨hd, hi'.1.ne'⟩
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul, mul_comm]

def mangoldtSum (n : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)

lemma mangoldtSum_bounds {n : ℕ} (hn : 0 < n) :
    log (n : ℝ) - 1 ≤ mangoldtSum n ∧ mangoldtSum n ≤ log (n : ℝ) + 7 := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h₁ : (n : ℝ) * log (n : ℝ) - n ≤ log (n.factorial : ℝ) := by
    have h := Stirling.le_log_factorial_stirling hn.ne'
    have hπ : 0 ≤ log (2 * π) := log_nonneg (by linarith [Real.pi_gt_three])
    linarith [log_natCast_nonneg n]
  have h₂ : log (n.factorial : ℝ) ≤ (n : ℝ) * log (n : ℝ) := by
    rw [log_factorial_eq_sum]
    calc
      _ ≤ ∑ _ ∈ Ioc 0 n, log (n : ℝ) := sum_le_sum fun d hd =>
        log_le_log (by exact_mod_cast (mem_Ioc.mp hd).1) (by exact_mod_cast (mem_Ioc.mp hd).2)
      _ = _ := by simp
  have hψ : ∑ d ∈ Ioc 0 n, Λ d ≤ 7 * (n : ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x := (n : ℝ)) hnR.le
    simp only [Chebyshev.psi, Nat.floor_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]) hnR.le)
  have he : (n : ℝ) * mangoldtSum n = ∑ d ∈ Ioc 0 n, Λ d * ((n : ℝ) / d) := by
    rw [mangoldtSum, mul_sum]
    apply sum_congr rfl
    intro d hd
    ring
  have hl : log (n.factorial : ℝ) ≤ (n : ℝ) * mangoldtSum n := by
    rw [he, log_factorial_eq_vonMangoldt_sum]
    exact sum_le_sum fun d hd =>
      mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have hu : (n : ℝ) * mangoldtSum n ≤ log (n.factorial : ℝ) + ∑ d ∈ Ioc 0 n, Λ d := by
    rw [he, log_factorial_eq_vonMangoldt_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    rw [← mul_add_one]
    apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
    have hdpos := (mem_Ioc.mp hd).1
    rw [div_le_iff₀ (by exact_mod_cast hdpos)]
    have h := (Nat.lt_mul_div_succ n hdpos).le
    exact_mod_cast (by simpa [mul_comm] using h : n ≤ (n / d + 1) * d)
  constructor <;> apply le_of_mul_le_mul_left _ hnR <;> linarith

def modulus (t : Finset ℕ) : ℕ := ∏ p ∈ t, p

lemma modulus_factors {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) :
    (modulus t).primeFactors = t :=
  Nat.primeFactors_prod ht

lemma modulus_dvd_iff {t : Finset ℕ} (ht : ∀ p ∈ t, p.Prime) {m : ℕ} (hm : m ≠ 0) :
    modulus t ∣ m ↔ ∀ p ∈ t, p ∣ m := by
  constructor
  · intro h p hp
    exact (dvd_prod_of_mem (fun q => q) hp).trans h
  · intro h
    have hh : t ⊆ m.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨ht p hp, h p hp, hm⟩
    exact (prod_dvd_prod_of_subset _ _ (fun p => p) hh).trans (Nat.prod_primeFactors_dvd m)
end
end ShiftedPrimeBrun
end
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
open Asymptotics
open Topology
open scoped Convolution Pointwise

def Zf (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 ∑ n∈IocF 0 ⌊x⌋₊,χ (n:ZMod q)*(mangoldt n:ℂ)
open scoped Classical in

def Jh (x:ℝ) {q:ℕ} (χ:Ja q):ℂ :=
 Zf x χ-if χ=1 then (x:ℂ) else 0

lemma JaA {q:ℕ} (hq:0<q) (χ:Ja q) :
   χ.primitiveCharacter=1 ↔ χ=1:= by
 have:NeZero q:= ⟨ne_of_gt hq⟩
 constructor
 · intro h
   rw [←DirichletCharacter.changeLevel_primitiveCharacter χ,h,DirichletCharacter.changeLevel_one]
 · rintro rfl
   exact DirichletCharacter.primitiveCharacter_one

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

lemma Jch {q:ℕ} (hq:1<q) {χ:Ja q}
   (hχ:χ.IsPrimitive):χ≠1:= by
 let:NeZero q:=⟨by omega⟩
 intro he
 have hc:=hχ
 rw [DirichletCharacter.isPrimitive_def,he,DirichletCharacter.conductor_one] at hc
 omega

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

def Jaq:Prop :=
 ∀ A B:ℝ,0<A → 0<B → ∃ M:ℝ,0<M∧∃ x₀:ℝ,1<x₀ ∧
   ∀ x:ℝ,x₀≤x → ∀ d:ℕ,0<d → (d:ℝ)≤(realLog x)^B →
     ∀ χ:Ja d,χ.IsPrimitive →
       ‖Jh x χ‖≤M*x*(realLog x)^(-A)

lemma YO (a:ℝ) {s:ℝ} (hs:0<s) :
   ∀ᶠ x:ℝ in atTop,(realLog x)^a≤x^s:= by
 filter_upwards [(isLittleO_log_rpow_rpow_atTop a hs).bound (by norm_num:(0:ℝ)<1),
   eventually_ge_atTop (1:ℝ)] with x h hx
 simpa only [norm_eq_absR,abs_of_nonneg (rpow_nonneg (log_nonnegR hx) _),
   abs_of_nonneg (rpow_nonneg (by linarith only [hx]:0≤x) _),one_mul] using h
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
end LargePrimeGaps
end OAI
open Finset Real Filter
open OAI.LargePrimeGaps
open scoped ArithmeticFunction
end

namespace TwinUpper
open Finset Filter Asymptotics
open scoped BigOperators Topology

lemma sum_le_sum_of_injOn {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : Finset β} (e : α → β) {f : α → ℝ} {g : β → ℝ}
    (hmaps : ∀ a ∈ s, e a ∈ t)
    (hinj : Set.InjOn e (s : Set α))
    (hle : ∀ a ∈ s, f a ≤ g (e a))
    (hnn : ∀ b ∈ t, 0 ≤ g b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, g b := by
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, g (e a) := Finset.sum_le_sum hle
    _ = ∑ b ∈ s.image e, g b := (Finset.sum_image (fun a ha b hb h => hinj ha hb h)).symm
    _ ≤ ∑ b ∈ t, g b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmaps)
        (fun b hb _ => hnn b hb)

lemma squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha.ne_zero hb.ne_zero)]
  intro p
  rw [Nat.factorization_lcm ha.ne_zero hb.ne_zero, Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one ha.ne_zero).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb.ne_zero).mp hb p)

lemma primeFactors_lcm_eq {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (Nat.lcm a b).primeFactors = a.primeFactors ∪ b.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, Finset.mem_union, ne_eq, Nat.lcm_ne_zero ha hb, not_false_eq_true,
    and_true]
  refine ⟨fun ⟨hp, hpd⟩ => ?_, ?_⟩
  · have hmul : p ∣ a * b := hpd.trans (Nat.lcm_dvd_mul a b)
    rcases hp.dvd_mul.mp hmul with h | h
    · exact Or.inl ⟨hp, h, ha⟩
    · exact Or.inr ⟨hp, h, hb⟩
  · rintro (⟨hp, hpa, -⟩ | ⟨hp, hpb, -⟩)
    · exact ⟨hp, hpa.trans (Nat.dvd_lcm_left a b)⟩
    · exact ⟨hp, hpb.trans (Nat.dvd_lcm_right a b)⟩

lemma sqfree_coprime_div {m k : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    k.Coprime (m / k) :=
  Nat.coprime_of_squarefree_mul (by rwa [Nat.mul_div_cancel' hkm])

lemma moebius_sum_divisors_filter {m k : ℕ} (hm : Squarefree m) (hkm : k ∣ m) :
    ∑ r ∈ m.divisors.filter (fun r => k ∣ r), ((ArithmeticFunction.moebius r : ℤ) : ℝ) =
      if m = k then ((ArithmeticFunction.moebius k : ℤ) : ℝ) else 0 := by
  have hk_pos : 0 < k := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp at hkm; exact absurd hkm hm.ne_zero
    · exact Nat.pos_of_ne_zero hk0
  have hcop := sqfree_coprime_div hm hkm
  have hsum_z : ∑ r ∈ m.divisors.filter (fun r => k ∣ r), (ArithmeticFunction.moebius r : ℤ) =
      (ArithmeticFunction.moebius k : ℤ) *
        ∑ u ∈ (m / k).divisors, (ArithmeticFunction.moebius u : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij' (fun r _ => r / k) (fun u _ => k * u) ?_ ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Nat.mem_divisors] at hr
      have hdiv_pos : 0 < m / k := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hkm) hk_pos
      have hdvd_k : r / k ∣ m / k := by
        have hmul_dvd : k * (r / k) ∣ k * (m / k) := by
          rw [Nat.mul_div_cancel' hr.2, Nat.mul_div_cancel' hkm]
          exact hr.1.1
        exact (Nat.mul_dvd_mul_iff_left hk_pos).mp hmul_dvd
      exact Nat.mem_divisors.mpr ⟨hdvd_k, hdiv_pos.ne'⟩
    · intro u hu
      simp only [Nat.mem_divisors] at hu
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hm.ne_zero⟩, dvd_mul_right k u⟩
      rw [← Nat.mul_div_cancel' hkm]
      exact mul_dvd_mul_left k hu.1
    · intro r hr
      have hkr := (Finset.mem_filter.mp hr).2
      exact Nat.mul_div_cancel' hkr
    · intro u _
      exact Nat.mul_div_cancel_left u hk_pos
    · intro r hr
      have hrm := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
      have hkr := (Finset.mem_filter.mp hr).2
      have hdvd_k : r / k ∣ m / k := by
        have hmul_dvd : k * (r / k) ∣ k * (m / k) := by
          rw [Nat.mul_div_cancel' hkr, Nat.mul_div_cancel' hkm]
          exact hrm
        exact (Nat.mul_dvd_mul_iff_left hk_pos).mp hmul_dvd
      have hcop_u : k.Coprime (r / k) := hcop.coprime_dvd_right hdvd_k
      have hmk' : r = k * (r / k) := (Nat.mul_div_cancel' hkr).symm
      conv_lhs => rw [hmk']
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_u]
  have hzeta : ∑ u ∈ (m / k).divisors, (ArithmeticFunction.moebius u : ℤ) = if m = k then 1 else 0 := by
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (m / k) =
        ∑ u ∈ (m / k).divisors, (ArithmeticFunction.moebius u : ℤ) := by
      rw [ArithmeticFunction.coe_mul_zeta_apply]
    rw [← hmul, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    have heq_one : m / k = 1 ↔ m = k := by
      constructor
      · intro h
        rw [← Nat.mul_div_cancel' hkm, h, mul_one]
      · rintro rfl
        exact Nat.div_self hk_pos
    simp [heq_one]
  have hcast : (∑ r ∈ m.divisors.filter (fun r => k ∣ r), ((ArithmeticFunction.moebius r : ℤ) : ℝ)) =
      ((∑ r ∈ m.divisors.filter (fun r => k ∣ r), (ArithmeticFunction.moebius r : ℤ) : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hsum_z, hzeta]
  split_ifs with h <;> simp
end TwinUpper
end

section
namespace HLTypeIbTail
open Finset Filter Real ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta BigOperators

noncomputable def harm (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)

lemma log_succ_sub_log_bounds (m : ℕ) (hm : 1 ≤ m) :
    (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ∧
    Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) ≤ (1 : ℝ) / (m : ℝ) := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hmpos hm1pos)
    rw [Real.log_div hmpos.ne' hm1pos.ne'] at h
    have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) - 1 = -(1 / ((m + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp [hm1pos.ne']; ring
    linarith
  · have h := Real.log_le_sub_one_of_pos (div_pos hm1pos hmpos)
    rw [Real.log_div hm1pos.ne' hmpos.ne'] at h
    have h1 : ((m + 1 : ℕ) : ℝ) / (m : ℝ) - 1 = 1 / (m : ℝ) := by
      push_cast; field_simp [hmpos.ne']; ring
    linarith

lemma harm_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    harm N ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp [harm]
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    unfold harm at ih ⊢
    rw [hsplit, Finset.sum_insert hnot]
    have hlog := (log_succ_sub_log_bounds k hk).1
    linarith

lemma harm_sub_log_asymp :
    ∃ γ₀ : ℝ, ∀ N : ℕ, 1 ≤ N → |harm N - Real.log (N : ℝ) - γ₀| ≤ (1 : ℝ) / (N : ℝ) := by
  let a : ℕ → ℝ := fun m => if m = 0 then 0 else
    1 / (m : ℝ) - (Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ))
  have ha_nn : ∀ m, 0 ≤ a m := by
    intro m
    by_cases hm : m = 0
    · simp [a, hm]
    · simp only [a, hm, ↓reduceIte]
      linarith [(log_succ_sub_log_bounds m (by omega)).2]
  have ha_le : ∀ m, 1 ≤ m → a m ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
    intro m hm
    simp only [a, show m ≠ 0 by omega, ↓reduceIte]
    linarith [(log_succ_sub_log_bounds m hm).1]
  have hsum_Ico : ∀ N M : ℕ, 1 ≤ N → N ≤ M →
      ∑ m ∈ Finset.Ico N M, a m ≤ (1 : ℝ) / (N : ℝ) := by
    intro N M hN hNM
    have hle : ∑ m ∈ Finset.Ico N M, a m ≤
        ∑ m ∈ Finset.Ico N M, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) :=
      Finset.sum_le_sum fun m hm => ha_le m (hN.trans (Finset.mem_Ico.mp hm).1)
    have htel : ∀ k, N ≤ k →
        ∑ m ∈ Finset.Ico N k, ((1 : ℝ) / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) =
          1 / (N : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp
      | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring
    refine hle.trans ?_
    rw [htel M hNM]
    have : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
    linarith
  have hsum_a : Summable a := by
    refine summable_of_sum_range_le ha_nn (c := 1) fun n => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hsplit : ∑ m ∈ Finset.range n, a m = a 0 + ∑ m ∈ Finset.Ico 1 n, a m := by
        rw [← Finset.sum_range_add_sum_Ico a (by omega : 1 ≤ n), Finset.sum_range_one]
      rw [hsplit]
      have ha0 : a 0 = 0 := by simp [a]
      rw [ha0, zero_add]
      simpa using hsum_Ico 1 n le_rfl hn
  refine ⟨∑' m, a m, fun N hN => ?_⟩
  have hdiff : ∀ k : ℕ, 1 ≤ k →
      harm k - Real.log (k : ℝ) =
        ∑ m ∈ Finset.range k, a m + (1 / (k : ℝ) - (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) +
        (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      simp [harm, a]
    | succ k hk ih =>
      have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
      have hharm : harm (k + 1) = harm k + 1 / ((k + 1 : ℕ) : ℝ) := by
        unfold harm; rw [hsplit, Finset.sum_insert hnot]; ring
      rw [hharm, Finset.sum_range_succ]
      simp only [a, show k ≠ 0 by omega, ↓reduceIte] at ih ⊢
      linarith
  have hhd := hdiff N hN
  have htail : (∑' m, a m) - ∑ m ∈ Finset.range N, a m = ∑' m, a (m + N) := by
    rw [← hsum_a.sum_add_tsum_nat_add N]
    ring
  have htail_nn : 0 ≤ ∑' m, a (m + N) := tsum_nonneg fun m => ha_nn (m + N)
  have htail_le : ∑' m, a (m + N) ≤ 1 / (N : ℝ) := by
    refine Real.tsum_le_of_sum_range_le (fun m => ha_nn (m + N)) fun k => ?_
    have heq : ∑ m ∈ Finset.range k, a (m + N) = ∑ m ∈ Finset.Ico N (N + k), a m := by
      refine Finset.sum_nbij (fun m => m + N) ?_ ?_ ?_ ?_
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_Ico]; omega
      · intro m₁ _ m₂ _ h; dsimp only at h; omega
      · intro y hy; simp only [Finset.mem_coe, Finset.mem_Ico] at hy
        exact ⟨y - N, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)), Nat.sub_add_cancel hy.1⟩
      · intro m _; rfl
    rw [heq]
    exact hsum_Ico N (N + k) hN (by omega)
  have hterm : harm N - Real.log (N : ℝ) - ∑' m, a m =
      1 / (N : ℝ) - ∑' m, a (m + N) := by
    linarith [hhd, htail]
  rw [hterm, abs_le]
  constructor <;> linarith
end HLTypeIbTail
end

section
namespace TwinMain
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def a : ArithmeticFunction ℝ :=
  ⟨fun n => if Odd n then (μ n : ℝ) * n / n.totient else 0, by simp⟩

def u : ArithmeticFunction ℝ := a * ζ

def c (n : ℕ) : ℝ := u n / n

def major (n : ℕ) : ℝ := |c n| * Real.sqrt n

lemma a_apply (n : ℕ) : a n = if Odd n then (μ n : ℝ) * n / n.totient else 0 := rfl

lemma a_mul : a.IsMultiplicative := by
  constructor
  · simp [a_apply]
  intro m n h
  rw [a_apply, a_apply, a_apply, Nat.totient_mul h,
    isMultiplicative_moebius.map_mul_of_coprime h]
  push_cast
  simp only [Nat.odd_mul]
  by_cases hm : Odd m <;> by_cases hn : Odd n <;> simp [hm,hn]; ring

lemma u_mul : u.IsMultiplicative := a_mul.mul isMultiplicative_zeta.natCast

lemma c_mul {m n : ℕ} (h : m.Coprime n) : c (m*n) = c m * c n := by
  rw [c, c, c, u_mul.map_mul_of_coprime h, Nat.cast_mul]
  ring

@[simp] lemma c_one : c 1 = 1 := by simp [c, u_mul.map_one]

@[simp] lemma c_zero : c 0 = 0 := by simp [c]

lemma major_mul {m n : ℕ} (h : m.Coprime n) :
    major (m*n) = major m * major n := by
  unfold major
  rw [c_mul h, abs_mul, Nat.cast_mul, Real.sqrt_mul (by positivity)]
  ring

lemma major_nn (n : ℕ) : 0 ≤ major n := by unfold major; positivity

@[simp] lemma major_one : major 1 = 1 := by simp [major]

@[simp] lemma major_zero : major 0 = 0 := by simp [major]

def beta (p : ℕ) : ℝ := if p = 2 then 1 else -1 / ((p:ℝ)-1)

lemma a_prime {p : ℕ} (hp : p.Prime) : a p + 1 = beta p := by
  rcases hp.eq_two_or_odd with h|h
  · subst p; norm_num [a_apply,beta]
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hp2 : p ≠ 2 := by intro he; subst p; norm_num at h
  rw [a_apply, if_pos (hp.odd_of_ne_two hp2), moebius_apply_prime hp, Nat.totient_prime hp,
      Nat.cast_sub hp.one_lt.le, beta, if_neg hp2]
  push_cast
  field_simp [show (p:ℝ) - 1 ≠ 0 by linarith]
  ring

lemma u_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    u (p^(j+1)) = beta p := by
  unfold u
  rw [coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp, sum_range_succ']
  have hz : (∑ i ∈ range (j+1), a (p^(i+1))) = a p := by
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [a_apply, moebius_apply_prime_pow hp (Nat.succ_ne_zero i),hi]
    · simp
  rw [hz, pow_zero, a_mul.map_one, a_prime hp]

lemma c_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    c (p^(j+1)) = beta p * ((p:ℝ)⁻¹)^(j+1) := by
  rw [c,u_prime_pow hp,Nat.cast_pow,inv_pow,div_eq_mul_inv]

lemma major_prime_pow {p : ℕ} (hp : p.Prime) (j : ℕ) :
    major (p^(j+1)) = |beta p| * (Real.sqrt p)⁻¹ ^ (j+1) := by
  have h0 : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have hsq := Real.sq_sqrt h0.le
  have hs : Real.sqrt ((p:ℝ) ^ (j+1)) = (Real.sqrt p) ^ (j+1) := by
    calc
      _ = Real.sqrt (((Real.sqrt p)^(j+1))^2) := by rw [← pow_mul,mul_comm, pow_mul, hsq]
      _ = _ := Real.sqrt_sq (by positivity)
  rw [major,c_prime_pow hp,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (p:ℝ)⁻¹ ^ (j+1)),
    Nat.cast_pow,hs, mul_assoc, ← mul_pow]
  have h : (p:ℝ)⁻¹ * Real.sqrt p = (Real.sqrt p)⁻¹ := by
    field_simp
    exact hsq
  rw [h]
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

lemma series_pow {f : ℕ → ℝ} {t b : ℝ} (ht : 1 < t) (h0 : f 0 = 1)
    (hs : ∀ j : ℕ, f (j+1) = b * (t⁻¹)^(j+1)) :
    HasSum f (1 + b / (t - 1)) := by
  have ht0 : 0 < t := by linarith
  have h := (hasSum_geometric_of_lt_one (inv_nonneg.mpr ht0.le)
    (inv_lt_one_of_one_lt₀ ht)).mul_left (b * t⁻¹)
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, h0]
  have he : (1 + b / (t - 1)) - 1 = b * t⁻¹ * (1 - t⁻¹)⁻¹ := by
    have : 0 < 1 - t⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ ht)
    field_simp
    ring
  rw [he]
  refine h.congr_fun fun j => ?_
  rw [hs, pow_succ]
  ring

lemma c_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => c (p^j)) (1 + beta p / ((p:ℝ)-1)) :=
  series_pow (by exact_mod_cast hp.one_lt) (by simp) (c_prime_pow hp)

lemma major_series {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => major (p^j)) (1 + |beta p| / (Real.sqrt p - 1)) := by
  have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  exact series_pow (by simpa using Real.sqrt_lt_sqrt (show (0:ℝ) ≤ 1 by norm_num) hp1)
    (by simp) (major_prime_pow hp)

lemma major_factor {p : ℕ} (hp : p.Prime) :
    1 + |beta p| / (Real.sqrt p - 1) ≤
      Real.exp (8 * (1 / ((p:ℝ)^(3/2:ℝ)))) := by
  have hp2 : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hp0 : 0 < (p:ℝ) := by linarith
  have hs := Real.sq_sqrt hp0.le
  have ht := Real.sqrt_nonneg (p:ℝ)
  have hs1 : (4/3:ℝ) < Real.sqrt p := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hb : |beta p| ≤ 2 / (p:ℝ) := by
    unfold beta
    split
    · subst p; norm_num
    · rw [abs_div,abs_neg,abs_one,abs_of_pos (by linarith : 0 < (p:ℝ) - 1),
        div_le_div_iff₀ (by linarith : 0 < (p:ℝ)-1) hp0]
      linarith
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_comm 1, add_le_add_iff_right, show (3/2:ℝ) = 1+1/2 by norm_num,
    Real.rpow_add hp0,Real.rpow_one, ← Real.sqrt_eq_rpow]
  refine le_trans (div_le_div_of_nonneg_right hb (by linarith)) ?_
  have hr : 0 < Real.sqrt p - 1 := by linarith
  field_simp
  linarith
end
end TwinMain

namespace TwinMain
open Filter Finset
open scoped Topology
noncomputable section

lemma major_summable : Summable major := by
  let B := fun n : ℕ => 8 * (1 / ((n:ℝ)^(3/2:ℝ)))
  have hB : Summable B := (Real.summable_one_div_nat_rpow.mpr
    (by norm_num : (1:ℝ) < 3/2)).mul_left 8
  have hB0 : ∀ n, 0 ≤ B n := fun _ => by unfold B; positivity
  refine summable_of_sum_range_le (c := Real.exp (∑' n, B n)) major_nn ?_
  intro N
  have hf : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖major (p ^ j)‖) := by
    intro p hp
    exact (major_series hp).summable.norm
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    major_one major_mul hf N).2
  have hi : HasSum (N.smoothNumbers.indicator major)
      (∏ p ∈ N.primesBelow, ∑' j : ℕ, major (p ^ j)) :=
    hasSum_subtype_iff_indicator.mp hs
  calc
    _ = ∑ n ∈ range N, N.smoothNumbers.indicator major n := by
      apply sum_congr rfl
      intro n hn
      rcases n.eq_zero_or_pos with h | h
      · simp [h,Set.indicator]
      · rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt h (mem_range.mp hn))]
    _ ≤ ∑' n, N.smoothNumbers.indicator major n := by
      refine hi.summable.sum_le_tsum _ fun n _ => ?_
      by_cases hn : n ∈ N.smoothNumbers <;> simp [hn, major_nn]
    _ = _ := hi.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (B p) := by
      refine prod_le_prod (fun p _ => tsum_nonneg fun _ => major_nn _) ?_
      intro p hp
      have h := (Nat.mem_primesBelow.mp hp).2
      rw [(major_series h).tsum_eq]
      exact major_factor h
    _ ≤ _ := by
      rw [← Real.exp_sum, Real.exp_le_exp]
      exact hB.sum_le_tsum _ fun _ _ => hB0 _

lemma c_abs_summable : Summable (fun n => |c n|) := by
  refine major_summable.of_nonneg_of_le (fun n => abs_nonneg _) fun n => ?_
  rcases n.eq_zero_or_pos with h|h
  · simp [h]
  · exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast h))

def localDensity (p : ℕ) : ℝ := 1 + beta p / ((p:ℝ)-1)

def singular : ℝ := ∑' n : ℕ, c n

lemma singular_product :
    Tendsto (fun N : ℕ => ∏ p ∈ N.primesBelow, localDensity p) atTop (𝓝 singular) := by
  have hn : Summable (fun n => ‖c n‖) := by simpa [Real.norm_eq_abs] using c_abs_summable
  refine (EulerProduct.eulerProduct c_one c_mul hn c_zero).congr' (Eventually.of_forall ?_)
  intro N
  exact prod_congr rfl fun p hp => (c_series (Nat.mem_primesBelow.mp hp).2).tsum_eq

lemma density_eq {p : ℕ} (h : 2 < p) :
    localDensity p = 1 - 1 / ((p:ℝ)-1)^2 := by
  have hp : (2:ℝ) < p := by exact_mod_cast h
  have h' : 0 < (p:ℝ) - 1 := by linarith
  rw [localDensity, beta, if_neg h.ne']
  field_simp
  ring

lemma full_product (n : ℕ) (hn : 2 ≤ n) :
    (∏ k ∈ Icc 2 n, localDensity k) = (n:ℝ) / ((n:ℝ) - 1) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [localDensity,beta]
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega : 2 ≤ n+1), ih, density_eq (by omega : 2 < n+1)]
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n:ℝ) := by linarith
    have hm : 0 < (n:ℝ) - 1 := by linarith
    push_cast
    rw [add_sub_cancel_right]
    field_simp
    ring

lemma singular_ge_one : 1 ≤ singular := by
  apply ge_of_tendsto singular_product
  filter_upwards [eventually_ge_atTop 3] with N hn
  have hN : 2 ≤ N-1 := by omega
  have hn' : (2:ℝ) ≤ ((N-1:ℕ):ℝ) := by exact_mod_cast hN
  calc
    (1:ℝ) ≤ ((N-1:ℕ):ℝ) / (((N-1:ℕ):ℝ) - 1) := by
      rw [le_div_iff₀ (by linarith : 0 < ((N-1:ℕ):ℝ) - 1)]
      linarith
    _ = _ := (full_product _ hN).symm
    _ ≤ ∏ p ∈ N.primesBelow, localDensity p := by
      apply prod_le_prod_of_subset_of_le_one
      · intro p hp
        obtain ⟨hl, hpr⟩ := Nat.mem_primesBelow.mp hp
        exact mem_Icc.mpr ⟨hpr.two_le, by omega⟩
      · intro p hp
        rcases (mem_Icc.mp hp).1.eq_or_lt with h|h
        · subst p; norm_num [localDensity,beta]
        rw [density_eq h]
        have hp' : (2:ℝ) < p := by exact_mod_cast h
        have hj : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
        exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hj)
      · intro p hp hp'
        have h : 2 < p := by
          have h2 : (2 : ℕ) ∈ N.primesBelow := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
          have := (mem_Icc.mp hp).1
          exact lt_of_le_of_ne this (by rintro rfl; contradiction)
        rw [density_eq h]
        exact sub_le_self _ (by positivity)
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

lemma hyperbola (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, F d (n/d) =
    ∑ d ∈ Icc 1 N, ∑ k ∈ Icc 1 (N/d), F d k := by
  have he : (∑ p ∈ (Icc 1 N).sigma (fun n => n.divisors), F p.2 (p.1 / p.2)) =
      ∑ q ∈ (Icc 1 N).sigma (fun d => Icc 1 (N/d)), F q.1 q.2 := by
    refine Finset.sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hp1, hpN⟩, hdvd, _⟩ := hp
      have hd0 : 0 < p.2 := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hdle : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdvd
      refine ⟨⟨hd0, hdle.trans hpN⟩, ⟨Nat.div_pos hdle hd0, Nat.div_le_div_right hpN⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
      have hq : p₁.1 / p₁.2 = p₂.1 / p₂.2 := congrArg Sigma.snd heq
      have h1 : p₁.1 = p₂.1 := by
        calc p₁.1 = p₁.1 / p₁.2 * p₁.2 := (Nat.div_mul_cancel hp₁.2.1).symm
          _ = p₂.1 / p₂.2 * p₂.2 := by rw [hq, h2]
          _ = p₂.1 := Nat.div_mul_cancel hp₂.2.1
      exact Sigma.ext h1 (heq_of_eq h2)
    · intro q hq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc] at hq
      refine ⟨⟨q.1 * q.2, q.1⟩, ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        have hle : q.1 * q.2 ≤ N := by
          calc q.1 * q.2 ≤ q.1 * (N / q.1) := Nat.mul_le_mul_left _ hq.2.2
            _ ≤ N := Nat.mul_div_le N q.1
        refine ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hle⟩, dvd_mul_right _ _, (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 hq.1.1))
    · intro p _; rfl
  simpa only [Finset.sum_sigma] using he
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma quotient_log {N d : ℕ} (hd : 1 ≤ d) (hle : d ≤ N) :
    0 ≤ (Real.log N - Real.log d) - Real.log (N/d : ℕ) ∧
    (Real.log N - Real.log d) - Real.log (N/d : ℕ) ≤ 1 / ((N/d:ℕ):ℝ) := by
  have hk := Nat.div_pos hle hd
  have hd0 : (0:ℝ) < d := by exact_mod_cast hd
  have hn0 : (0:ℝ) < N := by exact_mod_cast (hd.trans hle)
  have hk0 : (0:ℝ) < ((N/d:ℕ):ℝ) := by exact_mod_cast hk
  have hleft := Nat.cast_div_le (α := ℝ) (m := N) (n := d)
  have hright : (N:ℝ)/d ≤ (((N/d+1:ℕ)):ℝ) := by
    rw [div_le_iff₀ hd0]
    exact_mod_cast (by simpa [mul_comm] using (Nat.lt_mul_div_succ N hd).le :
        N ≤ (N/d+1)*d)
  rw [← Real.log_div hn0.ne' hd0.ne']
  exact ⟨sub_nonneg.mpr (Real.log_le_log hk0 hleft),
    (sub_le_sub_right (Real.log_le_log (div_pos hn0 hd0) hright) _).trans
      (log_succ_sub_log_bounds _ hk).2⟩
end
end TwinMain

namespace TwinMain
open Filter Finset ArithmeticFunction HLTypeIbTail
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
noncomputable section

def remLog (N k : ℕ) : ℝ := Real.log N - Real.log k - Real.log (N/k : ℕ)

lemma rem_bound {N k : ℕ} (hk : 1 ≤ k) (h : k ≤ N) : |remLog N k| ≤ 1 := by
  obtain ⟨h1,h2⟩ := quotient_log hk h
  rw [remLog, abs_of_nonneg h1]
  have hj : (1:ℝ) ≤ ((N/k:ℕ):ℝ) := by exact_mod_cast Nat.div_pos h hk
  exact h2.trans ((div_le_one (by linarith)).mpr hj)
end
end TwinMain
end

section
namespace TwinBilinear
open Filter Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_nat : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end
end TwinBilinear

namespace TwinBilinear
open Filter Finset
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

def window (x : ℕ) : Finset ℕ := (Ioc x (2*x)).filter Nat.Prime
end
end TwinBilinear
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

def cap (t : ℝ) := ⌊Real.exp t⌋₊

lemma cap_mono : Monotone cap :=
  fun _ _ h => Nat.floor_mono (Real.exp_le_exp.mpr h)

lemma below_cap {t : ℝ} {d : ℕ} (hd : 0 < d) :
    d ≤ cap t ↔ Real.log d ≤ t := by
  rw [cap,Nat.le_floor_iff (Real.exp_pos _).le,Real.log_le_iff_le_exp (by positivity)]

lemma cap_top : Tendsto cap atTop atTop :=
  tendsto_nat_floor_atTop.comp Real.tendsto_exp_atTop

lemma cap_pos {t : ℝ} (ht : 0 ≤ t) : 1 ≤ cap t :=
  (below_cap one_pos).mpr (by simpa)

def smooth (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  ∑ d ∈ Icc 1 (cap t), a d * (t-Real.log d)^k
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

def Leading (a : ℕ → ℝ) (k j : ℕ) (c : ℝ) : Prop :=
  Tendsto (fun t => smooth a k t / t^j) atTop (𝓝 c)
variable {a : ℕ → ℝ} {k j : ℕ} {c ε : ℝ}
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma cap_log {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ t - Real.log (cap t) ∧ t - Real.log (cap t) ≤ 1 := by
  have hu := cap_pos ht
  have hh : (1:ℝ) ≤ cap t := by exact_mod_cast hu
  have hp : 0 < (cap t:ℝ) := by linarith
  have hs : Real.exp t ≤ 2*(cap t:ℝ) := by
    have h : Real.exp t < (cap t:ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have he := Real.log_le_log (Real.exp_pos _) hs
  rw [Real.log_exp,Real.log_mul (by norm_num) hp.ne'] at he
  exact ⟨sub_nonneg.mpr ((below_cap hu).mp le_rfl),by linarith [Real.log_two_lt_d9]⟩
end
end TwinSelberg
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

def valid (r : ℕ) : Prop := Odd r ∧ Squarefree r
instance (r : ℕ) : Decidable (valid r) := Classical.propDecidable _

lemma valid.pos {r : ℕ} (hr : valid r) : 0 < r := hr.1.pos

lemma valid.factor {d r : ℕ} (hr : valid r) (hd : d ∣ r) : valid d :=
  ⟨hr.1.of_dvd_nat hd,hr.2.squarefree_of_dvd hd⟩

lemma valid.least {r p : ℕ} (hr : valid r) (hp : p ∈ r.primeFactors) : 2 < p := by
  have h := (hr.factor (Nat.mem_primeFactors.mp hp).2.1).1
  have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
  obtain ⟨k,hk⟩ := h
  omega

def den (r : ℕ) := ∏ p ∈ r.primeFactors, ((p:ℝ)-2)

lemma den_pos {r : ℕ} (hr : valid r) : 0 < den r :=
  prod_pos fun p hp => sub_pos.mpr (by exact_mod_cast hr.least hp)

lemma den_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    den (a*b) = den a * den b := by
  unfold den
  rw [Nat.primeFactors_mul ha.ne' hb.ne',prod_union hc.disjoint_primeFactors]

lemma den_prime {p : ℕ} (hp : p.Prime) : den p = (p:ℝ)-2 := by
  simp [den,hp.primeFactors]

def diagonal (r : ℕ) : ℝ := if valid r then 1 / den r else 0

lemma diagonal_nn (r : ℕ) : 0 ≤ diagonal r := by
  unfold diagonal
  split
  next h => exact (one_div_pos.mpr (den_pos h)).le
  exact le_rfl

lemma valid_mul {x y : ℕ} (hp : x.Coprime y) :
    valid (x*y) ↔ valid x ∧ valid y := by
  rw [valid,valid,valid,Nat.odd_mul,Nat.squarefree_mul hp]
  tauto

lemma diagonal_one : diagonal 1 = 1 := by simp [diagonal,valid,den]

lemma diagonal_mul {x y : ℕ} (hc : x.Coprime y) :
    diagonal (x*y) = diagonal x * diagonal y := by
  simp only [diagonal,valid_mul hc]
  by_cases hx : valid x
  · by_cases hy : valid y
    · simp [hx,hy,den_mul hx.pos hy.pos hc,mul_comm]
    simp [hy]
  simp [hx]

def W : ArithmeticFunction ℝ := ⟨fun r => r * diagonal r, by simp⟩

def V : ArithmeticFunction ℝ := W * (μ : ArithmeticFunction ℝ)

def corr (d : ℕ) : ℝ := V d / d

lemma W_apply (r : ℕ) : W r = (r:ℝ) * diagonal r := rfl

lemma W_mult : W.IsMultiplicative := by
  constructor
  · simp [W_apply,diagonal_one]
  intro x y hc
  rw [W_apply,W_apply,W_apply,diagonal_mul hc,Nat.cast_mul]
  ring

lemma V_mult : V.IsMultiplicative := W_mult.mul isMultiplicative_moebius.intCast

lemma corr_mul {x y : ℕ} (hc : x.Coprime y) :
    corr (x*y) = corr x * corr y := by
  rw [corr,corr,corr,V_mult.map_mul_of_coprime hc,Nat.cast_mul]
  ring

@[simp] lemma corr_one : corr 1 = 1 := by simp [corr,V_mult.map_one]

@[simp] lemma corr_zero : corr 0 = 0 := by simp [corr]

lemma V_sum : V * (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = W := by
  rw [V,mul_assoc,coe_moebius_mul_coe_zeta,mul_one]

lemma V_pow {p : ℕ} (hp : p.Prime) (i : ℕ) :
    V (p^(i+1)) = W (p^(i+1)) - W (p^i) := by
  rw [← V_sum,coe_mul_zeta_apply,coe_mul_zeta_apply,Nat.sum_divisors_prime_pow hp,
    Nat.sum_divisors_prime_pow hp,sum_range_succ,add_sub_cancel_left]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma W_square {p : ℕ} (hp : p.Prime) (j : ℕ) :
    W (p^(j+2)) = 0 := by
  have h : ¬valid (p^(j+2)) := by
    intro hh
    have hm := moebius_ne_zero_iff_squarefree.mpr hh.2
    rw [moebius_apply_prime_pow hp (by omega), if_neg (by omega)] at hm
    exact hm rfl
  simp [W_apply,diagonal,h]

lemma W_one : W 1 = 1 := W_mult.map_one

lemma corr_prime {p : ℕ} (hp : p.Prime) :
    corr p = diagonal p - 1 / p := by
  have h := V_pow hp 0
  simp only [Nat.zero_add,pow_zero,pow_one,W_one] at h
  have h0 := hp.pos
  rw [corr,h,W_apply]
  field_simp

lemma corr_square {p : ℕ} (hp : p.Prime) :
    corr (p^2) = -(diagonal p / p) := by
  have h := V_pow hp 1
  rw [W_square hp 0,pow_one,zero_sub] at h
  have h0 := hp.pos
  rw [corr,h,W_apply,Nat.cast_pow]
  field_simp

lemma corr_later {p j : ℕ} (hp : p.Prime) (hj : j ∉ range 3) :
    corr (p^j) = 0 := by
  have h := not_lt.mp (mt mem_range.mpr hj)
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le h
  rw [show j = k+2+1 by omega, corr,V_pow hp (k+2),W_square hp (k+1),W_square hp k,
    sub_zero,zero_div]

lemma corr_abs_sum {p : ℕ} (hp : p.Prime) :
    HasSum (fun j : ℕ => |corr (p^j)|) (1 + |diagonal p - 1/p| + |diagonal p / p|) := by
  have h : HasSum (fun j : ℕ => |corr (p^j)|) (∑ j ∈ range 3, |corr (p^j)|) :=
    hasSum_sum_of_ne_finset_zero fun j hj => by simp [corr_later hp hj]
  simpa only [sum_range_succ, sum_range_zero,zero_add,pow_zero,pow_one,corr_one,abs_one,
    corr_prime hp,corr_square hp,abs_neg] using h

lemma corr_factor {p : ℕ} (hp : p.Prime) :
    ∑' j : ℕ, corr (p^j) = (1 - 1/(p:ℝ))*(1+diagonal p) := by
  rw [tsum_eq_sum (s:=range 3) (fun _ h => corr_later hp h)]
  simp only [sum_range_succ,sum_range_zero,zero_add,pow_zero,pow_one,corr_one,
    corr_prime hp,corr_square hp]
  ring

lemma diagonal_prime {p : ℕ} (hp : p.Prime) (hh : p ≠ 2) :
    diagonal p = 1/((p:ℝ)-2) := by
  rw [diagonal, if_pos (show valid p from ⟨hp.odd_of_ne_two hh,hp.squarefree⟩),
    den_prime hp]

lemma corr_inverse {p : ℕ} (hp : p.Prime) :
    TwinMain.localDensity p * (∑' j : ℕ, corr (p^j)) = 1 := by
  rw [corr_factor hp]
  by_cases he : p = 2
  · subst p
    norm_num [TwinMain.localDensity,TwinMain.beta,diagonal,valid]
  have hp' := lt_of_le_of_ne hp.two_le (Ne.symm he)
  have hx : (2:ℝ)<p := by exact_mod_cast hp'
  rw [TwinMain.density_eq hp',diagonal_prime hp he]
  field_simp [show (p:ℝ)-1 ≠ 0 by linarith,show (p:ℝ)-2 ≠ 0 by linarith]
  ring
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma corr_bound {p : ℕ} (hp : p.Prime) :
    (∑' j : ℕ, |corr (p^j)|) ≤ Real.exp (9 * (1 / (p:ℝ)^2)) := by
  rw [(corr_abs_sum hp).tsum_eq]
  refine le_trans ?_ (Real.add_one_le_exp _)
  by_cases he : p = 2
  · subst p
    norm_num [diagonal,valid]
  have ph : 3 ≤ p := by have := hp.two_le; omega
  have h : (3:ℝ) ≤ p := by exact_mod_cast ph
  have h1 : 0 < (p:ℝ)-2 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  rw [diagonal_prime hp he,abs_of_nonneg (sub_nonneg.mpr
    (one_div_le_one_div_of_le h1 (by linarith))),abs_of_nonneg (by positivity)]
  field_simp
  nlinarith

lemma corr_summable : Summable (fun d => |corr d|) := by
  let B := fun n : ℕ => 9 * (1 / (n:ℝ)^2)
  have hB : Summable B := (Real.summable_one_div_nat_pow.mpr (by decide : 1<2)).mul_left 9
  have hB0 : ∀ n, 0 ≤ B n := fun _ => by unfold B; positivity
  refine summable_of_sum_range_le (c := Real.exp (∑' n, B n)) (fun _ => abs_nonneg _) ?_
  intro N
  have hf : ∀ {p : ℕ}, p.Prime → Summable (fun j : ℕ => ‖|corr (p^j)|‖) :=
    fun hp => (corr_abs_sum hp).summable.norm
  have hu : ∀ {a b : ℕ}, a.Coprime b → |corr (a*b)| = |corr a| * |corr b| :=
    fun h => by rw [corr_mul h,abs_mul]
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f:=fun d => |corr d|) (by simp) hu hf N).2
  have hi : HasSum (N.smoothNumbers.indicator (fun d => |corr d|))
      (∏ p ∈ N.primesBelow, ∑' j : ℕ, |corr (p^j)|) :=
    hasSum_subtype_iff_indicator.mp hs
  calc
    _ = ∑ n ∈ range N, N.smoothNumbers.indicator (fun d => |corr d|) n := by
      apply sum_congr rfl
      intro n hn
      rcases n.eq_zero_or_pos with h|h
      · simp [h,Set.indicator]
      rw [Set.indicator_of_mem (Nat.mem_smoothNumbers_of_lt h (mem_range.mp hn))]
    _ ≤ ∑' n, N.smoothNumbers.indicator (fun d => |corr d|) n := by
      refine hi.summable.sum_le_tsum _ fun n _ => ?_
      by_cases hn : n ∈ N.smoothNumbers <;> simp [hn]
    _ = _ := hi.tsum_eq
    _ ≤ ∏ p ∈ N.primesBelow, Real.exp (B p) :=
      prod_le_prod (fun _ _ => tsum_nonneg fun _ => abs_nonneg _)
        fun _ hp => corr_bound (Nat.mem_primesBelow.mp hp).2
    _ ≤ _ := by
      rw [← Real.exp_sum,Real.exp_le_exp]
      exact hB.sum_le_tsum _ fun _ _ => hB0 _

lemma singular_pos : 0 < singular := lt_of_lt_of_le zero_lt_one TwinMain.singular_ge_one

theorem corr_total : ∑' n : ℕ, corr n = 1/singular := by
  have hn : Summable (fun d => ‖corr d‖) := by
    simpa only [Real.norm_eq_abs] using corr_summable
  have h := TwinMain.singular_product.mul (EulerProduct.eulerProduct corr_one corr_mul hn corr_zero)
  have he : singular * (∑' d : ℕ, corr d) = 1 := by
    refine tendsto_nhds_unique h (tendsto_const_nhds.congr' (Eventually.of_forall ?_))
    intro n
    dsimp only
    rw [← prod_mul_distrib]
    exact (prod_eq_one (fun _ hp => corr_inverse (Nat.mem_primesBelow.mp hp).2)).symm
  exact (eq_div_iff singular_pos.ne').mpr ((mul_comm _ _).trans he)
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory
open HLTypeIbTail

lemma diagonal_sum (N : ℕ) :
    (∑ r ∈ Icc 1 N, diagonal r) =
      ∑' d : ℕ, corr d * harm (N/d) := by
  rw [tsum_eq_sum (s:=Icc 1 N)]
  · calc
      _ = ∑ r ∈ Icc 1 N, ∑ d ∈ r.divisors, corr d * (1/(r/d:ℕ):ℝ) := by
        refine sum_congr rfl fun r hr => ?_
        have hx : 0 < (r:ℝ) := by exact_mod_cast (mem_Icc.mp hr).1
        have hw : diagonal r = W r / (r:ℝ) := by rw [W_apply]; field_simp
        rw [hw,← V_sum,coe_mul_zeta_apply,sum_div]
        refine sum_congr rfl fun d hd => ?_
        have hd0 : 0 < (d:ℝ) := by exact_mod_cast Nat.pos_of_mem_divisors hd
        rw [corr,Nat.cast_div (Nat.mem_divisors.mp hd).1 hd0.ne']
        field_simp
      _ = _ := by
        rw [TwinMain.hyperbola N (fun d k => corr d * (1/(k:ℝ)))]
        simp only [harm,mul_sum]
  · intro d hd
    by_cases h : d=0
    · simp [h]
    have he : N < d := by simp only [mem_Icc] at hd; omega
    simp [Nat.div_eq_of_lt he,harm]

lemma single_harm_limit {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun t => harm (cap t/d) / t) atTop (𝓝 1) := by
  obtain ⟨c,hc⟩ := harm_sub_log_asymp
  let C := 3 + |c| + Real.log d
  have hh : Tendsto (fun t : ℝ => C/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hh
  filter_upwards [cap_top.eventually_ge_atTop d,eventually_gt_atTop (0:ℝ)] with t ht ht'
  have hk := Nat.div_pos ht hd
  have hp : (1:ℝ) ≤ (cap t / d:ℕ) := by exact_mod_cast hk
  have he := (hc _ hk).trans ((div_le_one (by linarith)).mpr hp)
  have hv := TwinMain.rem_bound hd ht
  unfold TwinMain.remLog at hv
  rw [Real.norm_eq_abs,div_sub_one ht'.ne',abs_div,abs_of_pos ht']
  apply div_le_div_of_nonneg_right _ ht'.le
  rw [abs_le] at he hv ⊢
  unfold C
  constructor <;> linarith only [he,hv,cap_log ht'.le,le_abs_self c,neg_le_abs c,
      Real.log_natCast_nonneg d]

lemma harm_control {t : ℝ} (ht : 1 ≤ t) (d : ℕ) :
    |harm (cap t/d)/t| ≤ 2 := by
  have ht' : 0 < t := by linarith
  have hn : 0 ≤ harm (cap t/d) := sum_nonneg (fun _ _ => by positivity)
  rw [abs_of_nonneg (div_nonneg hn ht'.le),div_le_iff₀ ht']
  rcases (cap t / d).eq_zero_or_pos with h|h
  · simpa [h,harm] using ht'.le
  have hl := Real.log_le_log (by positivity)
    (by exact_mod_cast (Nat.div_le_self (cap t) d) : ((cap t / d:ℕ):ℝ) ≤ cap t)
  linarith only [harm_le_one_add_log _ h,hl,ht,(cap_log ht'.le).1]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory
open HLTypeIbTail

theorem diagonal_base : Leading diagonal 0 1 (1/singular) := by
  unfold Leading
  simp only [smooth,pow_zero,mul_one,pow_one,diagonal_sum,← corr_total]
  simp_rw [← tsum_div_const, mul_div_assoc]
  refine tendsto_tsum_of_dominated_convergence (corr_summable.mul_right 2) ?_ ?_
  · intro d
    rcases d.eq_zero_or_pos with h|h
    · simp [h]
    simpa only [mul_one] using (single_harm_limit h).const_mul (corr d)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  intro d
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (harm_control ht d) (abs_nonneg _)
end
end TwinSelberg
end

section
namespace TwinTwist
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma tot_lcm (a b : ℕ) :
    (a.lcm b).totient * (a.gcd b).totient = a.totient * b.totient := by
  let f : ArithmeticFunction ℕ := ⟨Nat.totient, Nat.totient_zero⟩
  have h : f.IsMultiplicative := ⟨Nat.totient_one,fun {_ _} h => Nat.totient_mul h⟩
  exact h.lcm_apply_mul_gcd_apply
end
end TwinTwist
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma den_sum {a : ℕ} (hs : Squarefree a) :
    (∑ d ∈ a.divisors, den d) = (a.totient:ℝ) := by
  have hφ : a.totient = ∏ p ∈ a.primeFactors, (p - 1) := by
    rw [Nat.totient_eq_div_primeFactors_mul, Nat.prod_primeFactors_of_squarefree hs,
      Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero), one_mul]
  have ht : (a.totient:ℝ) = ∏ p ∈ a.primeFactors, (1 + ((p:ℝ)-2)) := by
    rw [hφ,Nat.cast_prod]
    refine prod_congr rfl fun p hp => ?_
    rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le,Nat.cast_one]
    ring
  rw [ht,← Nat.divisors_filter_squarefree_of_squarefree hs,
    Nat.sum_divisors_filter_squarefree hs.ne_zero, Nat.factors_eq, List.toFinset_coe,
    Nat.toFinset_factors,prod_one_add]
  refine sum_congr rfl fun t ht => ?_
  rw [prod_val]
  change den (∏ p ∈ t,p) = _
  rw [den,Nat.primeFactors_prod (s:=t) (fun p h =>
        Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h))]

def pick (r d : ℕ) (v : ℝ) := if r ∣ d then v else 0

lemma den_kernel {a M : ℕ} (ha : valid a) (hm : a ≤ M) (b : ℕ) (x y : ℝ) :
    (∑ r ∈ Icc 1 M with valid r, den r * (pick r a x * pick r b y)) =
      ((a.gcd b).totient : ℝ) * (x*y) := by
  have hp := Nat.gcd_pos_of_pos_left b ha.pos
  have h := ha.factor (Nat.gcd_dvd_left a b)
  have hs : ((Icc 1 M).filter valid).filter (fun r => r ∣ a ∧ r ∣ b) =
      (a.gcd b).divisors := by
    ext r
    simp only [mem_filter,mem_Icc,Nat.mem_divisors,← Nat.dvd_gcd_iff]
    constructor
    · exact fun ⟨_,hr⟩ => ⟨hr,hp.ne'⟩
    rintro ⟨hr,_⟩
    have hu := hr.trans (Nat.gcd_dvd_left a b)
    exact ⟨⟨⟨(ha.factor hu).pos,(Nat.le_of_dvd ha.pos hu).trans hm⟩,ha.factor hu⟩,hr⟩
  rw [← den_sum h.2,← hs,sum_mul]
  conv_rhs => rw [sum_filter]
  refine sum_congr rfl fun r _ => ?_
  by_cases hra : r ∣ a <;> by_cases hrb : r ∣ b <;> simp [pick,hra,hrb]
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

def support (L : ℝ) := (Icc 1 (cap L)).filter valid

lemma mem_support {L : ℝ} {a : ℕ} :
    a ∈ support L ↔ valid a ∧ a ≤ cap L := by
  simp only [support,mem_filter,mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.pos,h.2⟩,h.1⟩⟩
end
end TwinSelberg
end

section
namespace TwinConstant
open Filter Finset TwinMain
open scoped Topology
noncomputable section

def trial (n : ℕ) : Bool :=
  if n ≤ 64 then decide n.Prime else n.gcd (Nat.factorial 64) == 1

lemma trial_exact (n : ℕ) (hn : n ≤ 4096) : trial n = true ↔ n.Prime := by
  rw [trial]
  split
  · simp
  next h =>
    rw [beq_iff_eq,←Nat.coprime_iff_gcd_eq_one]
    refine ⟨fun hc => ?_,fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    by_contra he
    have hs := Nat.minFac_sq_le_self (show 0<n by omega) he
    have hh := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    have ha := pow_le_pow_left₀ (by omega : (0:ℕ) ≤ 65) (show 65 ≤ n.minFac by omega) 2
    omega

def factor (b : Bool) (n : ℕ) : ℕ :=
  if trial n then
    if b then if n=2 then 2 else (n-1)*(n-1)-1
    else (n-1)*(n-1)
  else 1

def accum (f : ℕ → ℕ) (a m : ℕ) : ℕ :=
  Nat.rec (motive:=fun _ => ℕ) 1 (fun k z => f (a+k) * z) m

def cert (b : Bool) : ℕ :=
  accum (fun i => accum (factor b) (64*i+1) 64) 0 64
set_option maxHeartbeats 3000000 in

lemma verify_low : 132003 * 4096 * cert false < 100000 * 4095 * cert true := by decide +kernel
set_option maxHeartbeats 3000000 in

lemma verify_high : 25000 * cert true < 33009 * cert false := by decide +kernel
end
end TwinConstant

namespace TwinConstant
open Filter Finset TwinMain
open scoped Topology
noncomputable section

def pref (n : ℕ) := ∏ p ∈ n.primesBelow, localDensity p

lemma pref_succ (n : ℕ) :
    pref (n+1) = (if n.Prime then localDensity n else 1)*pref n := by
  simp only [pref,Nat.primesBelow_succ]
  split
  · exact prod_insert (by simp [Nat.mem_primesBelow])
  · simp

lemma factor_eq {n : ℕ} (hn : n ≤ 4096) :
    0 < factor false n ∧
    (factor true n:ℝ) / factor false n = if n.Prime then localDensity n else 1 := by
  by_cases hp : n.Prime
  · have hq := (trial_exact n hn).mpr hp
    rcases hp.two_le.eq_or_lt with h|h
    · subst n
      norm_num [factor,hq,localDensity,beta]
    have hl : 1 ≤ n := by omega
    have hd : 1 ≤ (n-1)*(n-1) := Nat.one_le_iff_ne_zero.mpr <| Nat.mul_ne_zero
      (by omega) (by omega)
    simp only [factor,hq,if_true,if_false,Bool.false_eq_true,if_neg h.ne',if_pos hp,
      density_eq h,Nat.cast_sub hd,Nat.cast_sub hl,Nat.cast_one,Nat.cast_mul]
    have hn' : (2:ℝ) < n := by exact_mod_cast h
    have ht : (n:ℝ)-1 ≠ 0 := by linarith
    exact ⟨by omega,by field_simp⟩
  have hq : trial n ≠ true := mt (trial_exact n hn).mp hp
  simp [factor,hq,hp]

lemma accum_succ (f : ℕ → ℕ) (a m : ℕ) :
    accum f a (m+1) = f (a+m) * accum f a m := rfl

lemma block (a m : ℕ) (ha : a + m ≤ 4097) :
    0 < accum (factor false) a m ∧
    (accum (factor true) a m:ℝ) / accum (factor false) a m * pref a = pref (a+m) := by
  induction m with
  | zero => simp [accum]
  | succ m ih =>
    obtain ⟨hp,he⟩ := ih (by omega)
    obtain ⟨hq,hq'⟩ := factor_eq (n:=a+m) (by omega)
    rw [accum_succ,accum_succ,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,mul_assoc,he,hq',
      ←Nat.add_assoc,pref_succ (a+m)]
    exact ⟨Nat.mul_pos hq hp,rfl⟩

def tab (b : Bool) (n : ℕ) := accum (fun i => accum (factor b) (64*i+1) 64) 0 n

lemma table (n : ℕ) (hn : n ≤ 64) :
    0 < tab false n ∧ (tab true n:ℝ) / tab false n = pref (64*n+1) := by
  induction n with
  | zero => norm_num [tab,accum,pref,Nat.primesBelow_succ]
  | succ n ih =>
    obtain ⟨hp,he⟩ := ih (by omega)
    obtain ⟨hq,hq'⟩ := block (64*n+1) 64 (by omega)
    unfold tab at *
    rw [accum_succ _ 0 n,accum_succ _ 0 n,Nat.zero_add,Nat.cast_mul,Nat.cast_mul,mul_div_mul_comm,
      he,hq',show 64*(n+1)+1 = 64*n+1+64 by omega]
    exact ⟨Nat.mul_pos hq hp,rfl⟩

lemma finite_bounds :
    132003 / 100000 < pref 4097 * (4095/4096) ∧ pref 4097 < 33009/25000 := by
  have he : 0 < cert false ∧ (cert true:ℝ) / cert false = pref 4097 := table 64 le_rfl
  have h1 : 132003 * 4096 * (cert false:ℝ) < 100000 * 4095 * (cert true:ℝ) :=
    by exact_mod_cast verify_low
  have h2 : 25000 * (cert true:ℝ) < 33009 * (cert false:ℝ) := by exact_mod_cast verify_high
  have hp : (0:ℝ) < cert false := by exact_mod_cast he.1
  rw [←he.2]
  constructor <;> field_simp <;> linarith only [h1,h2]
end
end TwinConstant

namespace TwinConstant
open Filter Finset TwinMain
open scoped Topology
noncomputable section

lemma pref_nonneg (n : ℕ) : 0 ≤ pref n := by
  refine prod_nonneg fun p hp => ?_
  rcases (Nat.mem_primesBelow.mp hp).2.two_le.eq_or_lt with h|h
  · subst p;norm_num [localDensity,beta]
  rw [density_eq h]
  have hp' : (2:ℝ) < p := by exact_mod_cast h
  have hj : (1:ℝ) ≤ ((p:ℝ)-1)^2 := one_le_pow₀ (by linarith)
  exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hj)

/-- Accounting for every integer in the tail instead of just the primes
loses at most a factor (n−1)/n at a cutoff n. -/

def correction (n : ℕ) : ℝ := 1 - 1 / (n:ℝ)

lemma correction_step {n : ℕ} (hn : 2 ≤ n) :
    localDensity (n+1) * correction (n+1) = correction n := by
  rw [density_eq (by omega : 2 < n+1),correction,correction,Nat.cast_add,Nat.cast_one,
    add_sub_cancel_right]
  have h : (0:ℝ) < n := by positivity
  field_simp
  ring

lemma pref_bounds (n : ℕ) (hn : 4096 ≤ n) :
    pref 4097 * (4095/4096) ≤ pref (n+1) * correction n ∧
    pref (n+1) ≤ pref 4097 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [correction]
  | succ n hn ih =>
    let a := if (n+1).Prime then localDensity (n+1) else 1
    have hm : localDensity (n+1) ≤ a ∧ a ≤ 1 := by
      have hh : localDensity (n+1) ≤ 1 := by
        rw [density_eq (by omega : 2 < n+1)]
        exact sub_le_self _ (by positivity)
      unfold a
      split <;> simp [hh]
    have hp : 0 ≤ correction (n+1) := by
      unfold correction
      have hl : (1:ℝ) ≤ (↑(n+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos n
      exact sub_nonneg.mpr (div_le_self zero_le_one hl)
    rw [pref_succ (n+1)]
    refine ⟨ih.1.trans ?_,(mul_le_of_le_one_left (pref_nonneg (n+1)) hm.2).trans ih.2⟩
    rw [← correction_step (by omega : 2 ≤ n),←mul_assoc,mul_comm (pref (n+1))]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hm.1 (pref_nonneg _)) hp

theorem bounds : 132003/100000 < singular ∧ singular < 33009/25000 := by
  have hn : Tendsto (fun n : ℕ => pref (n+1)) atTop (𝓝 singular) :=
    singular_product.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto correction atTop (𝓝 1) := by
    have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at hh
    exact hh
  have hl := hn.mul ht
  rw [mul_one] at hl
  refine ⟨finite_bounds.1.trans_le (ge_of_tendsto hl ?_),
    lt_of_le_of_lt (le_of_tendsto hn ?_) finite_bounds.2⟩
  · exact (eventually_ge_atTop 4096).mono fun n h => (pref_bounds n h).1
  · exact (eventually_ge_atTop 4096).mono fun n h => (pref_bounds n h).2
end
end TwinConstant
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open ShiftedPrimeBrun

def primeRecip (X : ℕ) := ∑ q ∈ X.primesLE, (1:ℝ)/q

lemma recip_step {X : ℕ} (hx : 2 ≤ X) :
    primeRecip (X+1) ≤ primeRecip X +
      (mangoldtSum (X+1) - mangoldtSum X)/Real.log (X+1:ℕ) := by
  have hm : mangoldtSum (X+1) - mangoldtSum X = (Λ (X+1):ℝ)/(X+1:ℕ) := by
    rw [mangoldtSum,mangoldtSum,sum_Ioc_succ_top (by omega),add_sub_cancel_left]
  rw [hm]
  have hl : 0 < Real.log (X+1:ℕ) := Real.log_pos (by exact_mod_cast (show 1<X+1 by omega))
  unfold primeRecip
  by_cases hp : Nat.Prime (X+1)
  · have hh : (X+1).primesLE = insert (X+1) X.primesLE := by
      ext q
      simp only [Nat.mem_primesLE,mem_insert]
      rcases eq_or_ne q (X+1) with rfl|hn
      · simp [hp]
      · constructor
        · rintro ⟨hu,ht⟩; exact Or.inr ⟨by omega,ht⟩
        · rintro (h | ⟨h,h'⟩)
          · contradiction
          · exact ⟨by omega,h'⟩
    rw [hh,sum_insert (by simp [Nat.mem_primesLE]),vonMangoldt_apply_prime hp,add_comm]
    refine le_of_eq ?_
    congr 1
    field_simp
  have hh : (X+1).primesLE = X.primesLE := by
    ext q
    simp only [Nat.mem_primesLE]
    have hu : Nat.Prime q → q ≠ X+1 := by rintro h rfl; contradiction
    constructor <;> rintro ⟨h,h'⟩ <;> exact ⟨by have := hu h';omega,h'⟩
  rw [hh]
  exact le_add_of_nonneg_right (div_nonneg (div_nonneg vonMangoldt_nonneg (by positivity)) hl.le)

lemma slope {a b e : ℝ} (ha : 0 < a) (hab : a ≤ b) (he : 0 ≤ e) :
    (b-a+e)/b - e/a ≤ Real.log b - Real.log a := by
  have hb := ha.trans_le hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha hb)
  rw [Real.log_div ha.ne' hb.ne'] at h
  have h1 := div_le_div_of_nonneg_left he ha hab
  have h2 : (b-a+e)/b = 1-a/b+e/b := by field_simp
  linarith

def balance (X : ℕ) := primeRecip X +
  (Real.log X+7-mangoldtSum X)/Real.log X - Real.log (Real.log X)

lemma balance_mono {X : ℕ} (hx : 2 ≤ X) : balance (X+1) ≤ balance X := by
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have ht : Real.log X ≤ Real.log (X+1:ℕ) := Real.log_le_log (by positivity)
    (by exact_mod_cast Nat.le_succ X)
  have hs := slope hl ht (sub_nonneg.mpr (mangoldtSum_bounds (by omega : 0<X)).2)
  have hh : (Real.log (X+1:ℕ)-Real.log X+(Real.log X + 7 - mangoldtSum X)) /
      Real.log (X+1:ℕ) = (mangoldtSum (X+1)-mangoldtSum X) / Real.log (X+1:ℕ) +
      (Real.log (X+1:ℕ)+7-mangoldtSum (X+1))/Real.log (X+1:ℕ) := by ring
  rw [hh] at hs
  unfold balance
  linarith only [hs,recip_step hx]

theorem reciprocal_bound {X : ℕ} (hx : 2 ≤ X) :
    primeRecip X ≤ Real.log (Real.log X) + balance 2 := by
  have h : balance X ≤ balance 2 := by
    induction X, hx using Nat.le_induction with
    | base => exact le_rfl
    | succ X h ih => exact (balance_mono h).trans ih
  have hl : 0 ≤ (Real.log X+7-mangoldtSum X)/Real.log X :=
    div_nonneg (sub_nonneg.mpr (mangoldtSum_bounds (by omega : 0<X)).2) (Real.log_natCast_nonneg X)
  rw [balance] at h
  linarith only [hl,h]
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinUpper

lemma log_rad {a : ℕ} (ha : 0 < a) :
    ∑ p ∈ a.primeFactors, Real.log p ≤ Real.log a := by
  have hp : 0 < ∏ p ∈ a.primeFactors, p :=
    prod_pos fun p h => (Nat.prime_of_mem_primeFactors h).pos
  have hu := Nat.le_of_dvd ha (Nat.prod_primeFactors_dvd a)
  have hl := Real.log_le_log (by exact_mod_cast hp : (0:ℝ) < ↑(∏ p ∈ a.primeFactors,p))
    (by exact_mod_cast hu : (↑(∏ p ∈ a.primeFactors,p):ℝ) ≤ a)
  rwa [Nat.cast_prod,Real.log_prod (fun p h => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors h).ne_zero)] at hl
end
end TwinCenter

namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma sf_dvd {a b : ℕ} (hs : Squarefree a) (hb : b ≠ 0) :
    a ∣ b ↔ a.primeFactors ⊆ b.primeFactors := by
  convert Nat.prod_primeFactors_dvd_iff (n:=a) hb using 2
  exact (Nat.prod_primeFactors_of_squarefree hs).symm

lemma sf_dvd_primorial {a X : ℕ} (hs : Squarefree a) (ha : a ≤ X) : a ∣ primorial X := by
  rw [sf_dvd hs (primorial_ne_zero _),primeFactors_primorial]
  intro p hp
  exact Nat.mem_primesLE.mpr ⟨le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hs.ne_zero)
    (Nat.mem_primeFactors.mp hp).2.1) ha,Nat.prime_of_mem_primeFactors hp⟩

lemma sf_card {a : ℕ} (hs : Squarefree a) : a.divisors.card = 2^a.primeFactors.card := by
  rw [Nat.card_divisors hs.ne_zero]
  refine (prod_congr rfl (g:=fun _ : ℕ => 2) (fun p hp => ?_)).trans (prod_const _)
  rw [Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
    (Nat.mem_primeFactors.mp hp).2.1]

lemma sf_poly {a : ℕ} (hs : Squarefree a) (u : ℝ) :
    (∑ d ∈ a.divisors, u^d.primeFactors.card / (d:ℝ)) =
      ∏ p ∈ a.primeFactors, (1 + u/p) := by
  rw [← Nat.divisors_filter_squarefree_of_squarefree hs,
    Nat.sum_divisors_filter_squarefree hs.ne_zero, Nat.factors_eq, List.toFinset_coe,
    Nat.toFinset_factors,prod_one_add]
  apply sum_congr rfl
  intro t ht
  rw [prod_val]
  change u^(∏ p ∈ t,p).primeFactors.card / ((∏ p ∈ t,p : ℕ):ℝ) = _
  rw [Nat.primeFactors_prod (s:=t) (fun p h =>
        Nat.prime_of_mem_primeFactors (mem_powerset.mp ht h)),
    prod_div_distrib,prod_const, Nat.cast_prod]

def momentC (u : ℝ) := Real.exp (u * balance 2)

theorem factor_moment {X : ℕ} (hx : 2 ≤ X) {u : ℝ} (hu : 0 ≤ u) :
    (∑ a ∈ (primorial X).divisors, u^a.primeFactors.card / (a:ℝ)) ≤
      momentC u * Real.log X ^ u := by
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  rw [sf_poly (squarefree_primorial X),primeFactors_primorial]
  calc
    _ ≤ ∏ p ∈ X.primesLE, Real.exp (u/p) :=
      prod_le_prod (fun p _ => by positivity) fun p _ => by
        rw [add_comm]; exact Real.add_one_le_exp _
    _ = Real.exp (u*primeRecip X) := by
      rw [primeRecip,mul_sum,← Real.exp_sum]
      congr 1
      apply sum_congr rfl
      intro p _
      ring
    _ ≤ Real.exp (u*(Real.log (Real.log X)+balance 2)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (reciprocal_bound hx) hu)
    _ = _ := by
      rw [momentC,Real.rpow_def_of_pos hl,mul_add,Real.exp_add,mul_comm u (Real.log _),mul_comm]
end
end TwinCenter
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

def scale (r : ℝ) (x : ℕ) := r * Real.log x

lemma scale_top {r : ℝ} (hr : 0 < r) : Tendsto (scale r) atTop atTop :=
  log_nat.const_mul_atTop hr

lemma scale_exp (r : ℝ) {x : ℕ} (hx : 0 < x) :
    Real.exp (scale r x) = (x:ℝ)^r := by
  rw [scale,mul_comm,Real.rpow_def_of_pos (by positivity)]

lemma scale_cap (r : ℝ) {x : ℕ} (hx : 0 < x) :
    cap (scale r x) = ⌊(x:ℝ)^r⌋₊ := by rw [cap,scale_exp r hx]

lemma cap_le {r : ℝ} (hr : r ≤ 1) {x : ℕ} (hx : 0 < x) : cap (scale r x) ≤ x := by
  have h : 1 ≤ (x:ℝ) := by exact_mod_cast hx
  rw [scale_cap r hx]
  exact Nat.floor_le_of_le (Real.rpow_le_self_of_one_le h hr)
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

def tau (q : ℕ) : ℝ := q.divisors.card
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma support_bound {r : ℝ} (h4 : r < 1/4) {x : ℕ} (hx : 0 < x) :
    cap (2*scale r x) ≤ x := by
  rw [show 2*scale r x = scale (2*r) x by unfold scale;ring]
  exact cap_le (by linarith) hx
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma lcm_mem {a d : ℕ} {L : ℝ} (ha : a ∈ support L) (hd : d ∈ support L) :
    a.lcm d ∈ support (2*L) := by
  obtain ⟨hav,haL⟩ := mem_support.mp ha
  obtain ⟨hdv,hdL⟩ := mem_support.mp hd
  have hc := Nat.lcm_dvd_mul a d
  have hp := hav.pos
  have hq := hdv.pos
  refine mem_support.mpr ⟨⟨Odd.of_dvd_nat (hav.1.mul hdv.1) hc,
    TwinUpper.squarefree_lcm hav.2 hdv.2⟩,?_⟩
  refine (Nat.le_of_dvd (Nat.mul_pos hp hq) hc).trans ((below_cap (Nat.mul_pos hp hq)).mpr ?_)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity),two_mul]
  exact add_le_add ((below_cap hp).mp haL) ((below_cap hq).mp hdL)

lemma charge_pairs (L : ℝ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    (∑ a ∈ support L, ∑ d ∈ support L, f (a.lcm d)) ≤
      ∑ q ∈ support (2*L), tau q ^ 2 * f q := by
  let S := support L ×ˢ support L
  let g := fun u : ℕ × ℕ => u.1.lcm u.2
  have hh : ∀ u ∈ S, g u ∈ support (2*L) := fun u hu =>
    lcm_mem (mem_product.mp hu).1 (mem_product.mp hu).2
  rw [← sum_product' (support L) (support L) (fun a d => f (a.lcm d)),
    ← sum_fiberwise_of_maps_to hh]
  refine sum_le_sum fun q hq => ?_
  have hu : S.filter (fun u => g u = q) ⊆ q.divisors ×ˢ q.divisors := by
    intro u hu
    have hv := (mem_filter.mp hu).2
    have h0 := (mem_support.mp hq).1.pos.ne'
    subst q
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_left _ _,h0⟩,
      Nat.mem_divisors.mpr ⟨Nat.dvd_lcm_right _ _,h0⟩⟩
  calc
    _ = ∑ _u ∈ S.filter (fun u => g u = q), f q :=
      sum_congr rfl fun u h => congrArg f (mem_filter.mp h).2
    _ ≤ ∑ _u ∈ q.divisors ×ˢ q.divisors, f q :=
      sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => hf q)
    _ = _ := by rw [sum_const,card_product,nsmul_eq_mul,Nat.cast_mul,tau,sq]
end
end TwinSelberg
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg TwinBilinear
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

def oddPrimes (z : ℕ) := z.primesLE.filter (fun p => 2 < p)

def rate (p : ℕ) := 1 / ((p:ℝ)-1)

def W (z : ℕ) := level rate (oddPrimes z)

lemma mem_prime {p z : ℕ} :
    p ∈ oddPrimes z ↔ p ≤ z ∧ p.Prime ∧ 2 < p := by
  simp only [oddPrimes,mem_filter,Nat.mem_primesLE,and_assoc]

lemma rate_bounds {p : ℕ} (hp : 2 < p) : 0 < rate p ∧ rate p < 1 := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h1 : 1 < (p:ℝ)-1 := by linarith
  exact ⟨one_div_pos.mpr (by linarith),(div_lt_one (by linarith : (0:ℝ) < p-1)).mpr h1⟩

lemma rates_all (z : ℕ) : rates rate (oddPrimes z) := fun _ h =>
  (rate_bounds (mem_prime.mp h).2.2).imp_left le_of_lt

lemma W_pos (z : ℕ) : 0 < W z := level_pos (rates_all z)

lemma primes_succ {n : ℕ} (h : (n+1).Prime) :
    (n+1).primesLE = insert (n+1) n.primesLE := by
  rw [Nat.primesLE_succ,if_pos h]

lemma primes_skip {n : ℕ} (h : ¬ (n+1).Prime) :
    (n+1).primesLE = n.primesLE := by
  rw [Nat.primesLE_succ,if_neg h]

lemma W_step {n : ℕ} (hn : 2 ≤ n) (h : (n+1).Prime) :
    W (n+1) = (1-rate (n+1))⁻¹ * W n := by
  have hu : 2 < n+1 := by omega
  rw [W,oddPrimes,primes_succ h,filter_insert,if_pos hu,level,prod_insert]
  · rfl
  · simp [Nat.mem_primesLE]
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg TwinBilinear
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

lemma log_charge {p : ℕ} (h : 2 < p) :
    Real.log ((1-rate p)⁻¹) ≤ 1/(p:ℝ) + (4/((p:ℝ)-1) - 4/p) := by
  have hp : (2:ℝ) < p := by exact_mod_cast h
  have h3 : (3:ℝ) ≤ p := by exact_mod_cast h
  have h0 : (0:ℝ) < p := by linarith
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  have he : (1-rate p)⁻¹ = ((p:ℝ)-1)/((p:ℝ)-2) := by
    unfold rate
    rw [one_sub_div h1.ne',inv_div]
    congr 1
    ring
  rw [he]
  refine (Real.log_le_sub_one_of_pos (div_pos h1 h2)).trans ?_
  field_simp
  nlinarith

def correction (x : ℕ) := Real.log (W x) - primeRecip x + 4/(x:ℝ)

lemma correction_mono {x : ℕ} (hx : 2 ≤ x) :
    correction (x+1) ≤ correction x := by
  unfold correction
  by_cases hp : (x+1).Prime
  · have h2 : 2 < x+1 := by omega
    have h3 := sub_pos.mpr (rate_bounds h2).2
    rw [W_step hx hp,Real.log_mul (inv_pos.mpr h3).ne' (W_pos _).ne',
      primeRecip,primes_succ hp,sum_insert (by simp [Nat.mem_primesLE]),primeRecip]
    have h := log_charge h2
    rw [show ((x+1:ℕ):ℝ)-1 = x by push_cast; ring] at h
    linarith only [h]
  have hh : W (x+1) = W x := by rw [W,W,oddPrimes,oddPrimes,primes_skip hp]
  rw [hh,primeRecip,primeRecip,primes_skip hp]
  have hp0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num) hp0 (by simp))

lemma correction_le {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
    correction y ≤ correction x := by
  induction y,hy using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (correction_mono (hx.trans hn)).trans ih
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat)
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

def upperC := Real.exp (balance 2 + correction 2)

lemma upperC_pos : 0 < upperC := Real.exp_pos _

theorem W_upper {z : ℕ} (hz : 2 ≤ z) : W z ≤ upperC * Real.log z := by
  have hl : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have h := correction_le le_rfl hz
  rw [correction] at h
  rw [upperC,← Real.exp_log hl,← Real.exp_add,← Real.log_le_iff_le_exp (W_pos _)]
  linarith only [h,TwinCenter.reciprocal_bound hz,(show (0:ℝ) ≤ 4/z by positivity)]

lemma W_one_add {p : ℕ} (hp : 2 < p) :
    (1-rate p)⁻¹ = 1 + ((p:ℝ)-2)⁻¹ := by
  have h : (2:ℝ) < p := by exact_mod_cast hp
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h2 : 0 < (p:ℝ)-2 := by linarith
  unfold rate
  rw [one_sub_div h1.ne',inv_div,show (p:ℝ)-1-1 = p-2 by ring]
  field_simp
  ring
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat)
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

def cutoff (r : ℝ) (x : ℕ) := cap (scale r x)

lemma cutoff_top {r : ℝ} (h : 0 < r) : Tendsto (cutoff r) atTop atTop :=
  cap_top.comp (scale_top h)

lemma cutoff_mono {s t : ℝ} (h : s ≤ t) (x : ℕ) : cutoff s x ≤ cutoff t x :=
  cap_mono (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg x))

lemma cutoff_bound {r : ℝ} (h : 0 ≤ r) (x : ℕ) : Real.log (cutoff r x) ≤ r*Real.log x :=
  sub_nonneg.mp (cap_log (mul_nonneg h (Real.log_natCast_nonneg x))).1

lemma cutoff_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x : ℕ => Real.log (cutoff r x)/Real.log x) atTop (𝓝 r) := by
  have h := (tendsto_const_nhds (x:=r)).sub (tendsto_inv_atTop_zero.comp log_nat)
  rw [sub_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds ?_ ?_
  · filter_upwards [log_nat.eventually_gt_atTop 0] with x hl
    have hd := (cap_log (mul_pos hr hl).le).2
    rw [le_div_iff₀ hl,Function.comp_apply,sub_mul,inv_mul_cancel₀ hl.ne']
    exact sub_le_comm.mp hd
  filter_upwards [log_nat.eventually_gt_atTop 0] with x hl
  exact (div_le_iff₀ hl).mpr (cutoff_bound hr.le x)
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat)
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section
variable {g : ℕ → ℝ} {P Q : Finset ℕ}

lemma rates.sub (h : rates g Q) (hs : P ⊆ Q) : rates g P := fun _ hp => h _ (hs hp)

lemma level_mono (h : rates g Q) (hs : P ⊆ Q) : level g P ≤ level g Q := by
  refine prod_le_prod_of_subset_of_one_le hs ?_ ?_
  · exact fun p hp => (inv_pos.mpr (sub_pos.mpr ((h.sub hs) p hp).2)).le
  exact fun p hp _ => (one_le_inv₀ (sub_pos.mpr (h p hp).2)).mpr
    (sub_le_self _ (h p hp).1)
end
end TwinLinear
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology
noncomputable section
open scoped Classical

def sieveSet (z d : ℕ) := oddPrimes z \ d.primeFactors
variable {d z : ℕ} {J : Finset ℕ}
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology
noncomputable section

def members (x d z : ℕ) := (window x).filter (fun p =>
  d ∣ p+2 ∧ ∀ q ∈ sieveSet z d, ¬ q ∣ p+2)

lemma members_iff {x d z p : ℕ} :
    p ∈ members x d z ↔ x < p ∧ p ≤ 2*x ∧ p.Prime ∧
      d ∣ p+2 ∧ ∀ q ∈ sieveSet z d, ¬ q ∣ p+2 := by
  simp only [members,window,mem_filter,mem_Ioc,and_assoc]

lemma factor_rule {x d z p q : ℕ} (hx : 2 ≤ x) (hp : p ∈ members x d z)
    (hq : q.Prime) (hd : q ∣ p+2) (hz : q ≤ z) : q ∈ d.primeFactors := by
  obtain ⟨hl,_,hpp,_,hf⟩ := members_iff.mp hp
  have ho := hpp.odd_of_ne_two (by omega)
  have hm : Odd (p+2) := by simpa [Nat.odd_add] using ho
  have h2 : 2 < q := by
    have he := Odd.of_dvd_nat hm hd
    obtain ⟨k,hk⟩ := he
    have := hq.two_le
    omega
  by_contra hn
  exact hf q (Finset.mem_sdiff.mpr ⟨mem_prime.mpr ⟨hz,hq,h2⟩,hn⟩) hd
end
end TwinLinear
end

section
namespace TwinChen.Analytic
open Finset OAI.LargePrimeGaps

def Bilinear : Prop := ∀ (Q M N k : ℕ), N ≤ 2^k →
   ∀ (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ),
     Jl Q (fun _ χ => ‖JT a b t χ‖) ≤
       ((k:ℝ)+1)*JD Q M N*Js a*Js b

def DivisorBound : Prop := ∀ (f : ℕ → ℝ), (∀ n,0 ≤ f n) → ∀ Q : ℕ,
   (∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, f d)/(q.totient:ℝ)) ≤
     (∑ d ∈ Icc 1 Q, f d/(d.totient:ℝ))*(harmonic Q:ℝ)^2

theorem supplied : Jaq ∧ Bilinear ∧ DivisorBound :=
  ⟨OAI.LargePrimeGaps.Jb2, OAI.LargePrimeGaps.Jbp, OAI.LargePrimeGaps.X5⟩
end TwinChen.Analytic

namespace TwinChen.Switch
open Finset Filter TwinChen.Analytic OAI.LargePrimeGaps
open Real (log)
open scoped Classical
noncomputable section

def Ready (t : ℕ) : Prop := 10000 ≤ t ∧ t^300 ≤ 2^t

def Region (t L : ℕ) : Prop := Ready t ∧ 2*t ≤ L ∧ (L:ℝ)+4 ≤ (t:ℝ)^2

theorem ready_eventually : ∀ᶠ t : ℕ in atTop, Ready t := by
  filter_upwards [eventually_ge_atTop 10000,
    (tendsto_pow_const_div_const_pow_of_one_lt 300 (by norm_num : (1:ℝ)<2)).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht h
  have he : (t:ℝ)^300 < 2^t := (div_lt_one (by positivity)).mp h
  exact ⟨ht,by exact_mod_cast he.le⟩
variable {t L x : ℕ}

theorem Ready.big (h : Ready t) : (10000:ℝ) ≤ t := by exact_mod_cast h.1

theorem Ready.pos (h : Ready t) : (0:ℝ) < t := by linarith only [h.big]

theorem Ready.one (h : Ready t) : (1:ℝ) ≤ t := by linarith only [h.big]

theorem Ready.growth (h : Ready t) {k : ℕ} (hk : k ≤ 300) :
    (t:ℝ)^k ≤ 2^t := (pow_le_pow_right₀ h.one hk).trans (by exact_mod_cast h.2)

theorem Region.length (h : Region t L) : (L:ℝ)+4 ≤ (t:ℝ)^2 := h.2.2

theorem Ready.log_lower (h : Ready t) (hx : 2^(t-1) ≤ x) :
    (t:ℝ) ≤ 4*log x := by
  have h₁ : (1:ℕ) ≤ t := by have := h.1; omega
  have h₂ := Real.log_le_log (by positivity : (0:ℝ)<2^(t-1))
    (by exact_mod_cast hx : (2:ℝ)^(t-1) ≤ x)
  rw [Real.log_pow,Nat.cast_sub h₁,Nat.cast_one] at h₂
  linarith only [h₂,h.big,Real.log_two_gt_d9,
    mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr h.one)]

theorem Region.log_upper (h : Region t L) (hx : x ≤ 2^(L+2)) (hp : 0 < x) :
    log x ≤ (t:ℝ)^2 := by
  have he := Real.log_le_log (by positivity : (0:ℝ)<x)
    (by exact_mod_cast hx : (x:ℝ) ≤ 2^(L+2))
  rw [Real.log_pow] at he
  apply he.trans
  apply (mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9] :
    log 2 ≤ 1)).trans
  push_cast; linarith only [h.length]

theorem Ready.power_half (h : Ready t) (hx : 2^(t-1) ≤ x) :
    (t:ℝ)^299 ≤ x := by
  have h₁ : 1 ≤ t := by have := h.1; omega
  have h₂ : 2^t ≤ x*2 := by rw [←Nat.sub_add_cancel h₁,pow_succ]; exact Nat.mul_le_mul_right _ hx
  have ht := h.1
  apply (Nat.cast_le (α:=ℝ)).mpr at h₂
  push_cast at h₂
  apply le_of_mul_le_mul_right _ (by norm_num : (0:ℝ)<2)
  exact (mul_le_mul_of_nonneg_left (by linarith only [h.big] : (2:ℝ) ≤ t)
    (by positivity : (0:ℝ)≤t^299)).trans (by rw [←pow_succ]; exact (h.growth le_rfl).trans h₂)
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset Filter TwinChen.Analytic OAI.LargePrimeGaps
open ArithmeticFunction renaming vonMangoldt → mangoldt
open Real (log)
open scoped Classical ArithmeticFunction
noncomputable section

def primes (x : ℕ) := (Ioc 0 x).filter Nat.Prime

def psi {d : ℕ} (x : ℕ) (χ : Ja d) : ℂ :=
  ∑ p ∈ primes x, χ (p:ZMod d) * (log p:ℂ)

def centered {d : ℕ} (x : ℕ) (χ : Ja d) : ℂ :=
  psi x χ - if χ = 1 then (x:ℂ) else 0

theorem prime_error {d x : ℕ} (hx : 2 ≤ x) (χ : Ja d) :
    ‖centered x χ - Jh x χ‖ ≤ 2*Real.sqrt x*log x := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have he : psi x χ = ∑ p ∈ primes x, χ (p:ZMod d)*(mangoldt p:ℂ) := by
    apply sum_congr rfl
    intro p hp
    rw [show mangoldt p = log p from ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  let S := (Ioc 0 x).filter (fun p => ¬p.Prime)
  have hs : psi x χ + ∑ p ∈ S, χ (p:ZMod d)*(mangoldt p:ℂ) = Zf x χ := by
    rw [he,Zf,Nat.floor_natCast]
    exact sum_filter_add_sum_filter_not (Ioc 0 x) Nat.Prime _
  have hh := Chebyshev.psi_sub_theta_le (x:=(x:ℝ)) (by linarith only [hx'])
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast] at hh
  rw [centered,Jh,Complex.ofReal_natCast,sub_sub_sub_cancel_right,←hs,
    sub_add_cancel_left,norm_neg]
  apply (norm_sum_le _ _).trans
  apply le_trans _ hh
  apply sum_le_sum
  intro p _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (χ.norm_le_one _)
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset Filter TwinChen.Analytic OAI.LargePrimeGaps
open Real (log)
open scoped Classical
noncomputable section

def Tiny (t : ℕ) : Prop :=
  ∀ {L x d : ℕ}, Region t L → 2^(t-1) ≤ x → x ≤ 2^(L+2) → 0 < d → d ≤ t^50 →
    ∀ χ : Ja d, χ.IsPrimitive → ‖centered x χ‖ ≤ (x:ℝ)/t^90

theorem small_power {t L x : ℕ} (h : Region t L) (hl : 2^(t-1) ≤ x)
    (hu : x ≤ 2^(L+2)) :
    2*Real.sqrt x*log x ≤ (x:ℝ)/t^99 := by
  have ht := h.1
  have hx := lt_of_lt_of_le (by positivity) hl
  have hxsq : (t:ℝ)^102 ≤ Real.sqrt x := by
    rw [Real.le_sqrt (by positivity) (by positivity),←pow_mul]
    exact (pow_le_pow_right₀ ht.one (by decide : 102*2 ≤ 299)).trans (ht.power_half hl)
  have he : 2*log x*(t:ℝ)^99 ≤ Real.sqrt x := by
    apply le_trans _ hxsq
    apply (mul_le_mul_of_nonneg_right (mul_le_mul
      (by linarith only [ht.big] : (2:ℝ) ≤ t) (h.log_upper hu hx)
      (Real.log_natCast_nonneg _) ht.pos.le) (by positivity : (0:ℝ) ≤ t^99)).trans_eq
    ring
  rw [le_div_iff₀ (by have := ht.pos; positivity)]
  have hs := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg x)
  rw [Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (le_of_eq (by ring)) hs

theorem tiny_eventual (h : Jaq) : ∀ᶠ t : ℕ in atTop, Tiny t := by
  obtain ⟨M,hM,Y,_,hχ⟩ := h 200 100 (by norm_num) (by norm_num)
  obtain ⟨T,hT⟩ := exists_nat_gt (max M Y)
  filter_upwards [eventually_ge_atTop T] with t ht
  intro L x d hr hl hu hd hu' χ hp
  have ht' := hr.1
  have ht0 := ht'.pos
  have ht1 := ht'.one
  have ht2 := ht'.big
  have hT' := hT.le.trans (Nat.cast_le.mpr ht)
  have h₁ : Y ≤ x := ((le_max_right M Y).trans hT').trans
    ((le_self_pow₀ ht1 (by decide : 299 ≠ 0)).trans (ht'.power_half hl))
  have h₂ := ht'.log_lower hl
  have hx : (2:ℕ) ≤ x :=
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (by have := ht'.1; omega : 1 ≤ t-1)).trans hl
  have hx' := Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1:ℝ) < x)
  have h₃ : (t:ℝ) ≤ log x^2 := by nlinarith
  have hd' : (d:ℝ) ≤ log x^(100:ℝ) := by
    rw [show (100:ℝ)=((100:ℕ):ℝ) by norm_num,Real.rpow_natCast,
      show (100:ℕ)=2*50 by rfl,pow_mul]
    exact (show (d:ℝ) ≤ t^50 by exact_mod_cast hu').trans (pow_le_pow_left₀ ht0.le h₃ _)
  have h₄ := hχ x h₁ d hd hd' χ hp
  rw [Real.rpow_neg hx'.le,show (200:ℝ)=((200:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ←div_eq_mul_inv] at h₄
  have h₅ : M*x/log x^200 ≤ (x:ℝ)/t^99 := by
    have hh := pow_le_pow_left₀ ht0.le h₃ 100
    rw [←pow_mul] at hh
    apply (div_le_div₀ (by positivity : (0:ℝ)≤t*x) (mul_le_mul_of_nonneg_right ((le_max_left M Y).trans hT')
      (Nat.cast_nonneg x)) (by positivity) hh).trans_eq
    field_simp
  apply le_trans ((norm_le_norm_sub_add _ _).trans (add_le_add ((prime_error hx χ).trans (small_power hr hl hu)) (h₄.trans h₅)))
  rw [←add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  have h₆ : 2*(t:ℝ)^90 ≤ (t:ℝ)^99 := by
    rw [show (99:ℕ)=9+90 by rfl,pow_add]
    gcongr
    exact (show (2:ℝ)≤t by linarith).trans (le_self_pow₀ ht1 (by decide))
  linarith only [mul_le_mul_of_nonneg_left h₆ (Nat.cast_nonneg x)]
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open Real (log)
open scoped Classical
noncomputable section

abbrev Ratio := Set.Icc (1/2:ℝ) 1

def whole (ρ : Ratio) (L : ℕ) := ⌊ρ.val * 2^L⌋₊

def limit (ρ : Ratio) (L m : ℕ) := whole ρ L / m

def slot (ρ : Ratio) (L m : ℕ) := (Ioc (limit ρ L m) (limit ρ (L+1) m)).filter Nat.Prime

def model (ρ : Ratio) (L m : ℕ) : ℝ := ρ.val * 2^L / m

def Good (t L m : ℕ) := 2^t ≤ m ∧ m ≤ 2^(L-t)

def Admissible (t L : ℕ) (S : Finset ℕ) := ∀ m ∈ S, Good t L m
variable {t L m c : ℕ} (ρ : Ratio)

theorem Good.pos (h : Good t L m) : 0 < m := lt_of_lt_of_le (by positivity) h.1

theorem ratio_pos : 0 < ρ.val := lt_of_lt_of_le (by norm_num) ρ.property.1

theorem whole_upper (L : ℕ) : whole ρ L ≤ 2^L := by
  apply Nat.floor_le_of_le
  push_cast
  exact mul_le_of_le_one_left (by positivity) ρ.property.2

theorem limit_mono (L m : ℕ) : limit ρ L m ≤ limit ρ (L+1) m := by
  exact Nat.div_le_div_right (Nat.floor_mono
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.le_succ L)) (ratio_pos ρ).le))

theorem limit_upper (L m : ℕ) : limit ρ L m ≤ 2^L :=
  (Nat.div_le_self _ _).trans (whole_upper ρ L)

theorem limit_lower (h : Region t L) (hm : Good t L m) :
    2^(t-1) ≤ limit ρ L m := by
  have ht := h.1.1
  have hl := h.2.1
  rw [limit,Nat.le_div_iff_mul_le hm.pos]
  apply (Nat.mul_le_mul_left _ hm.2).trans
  rw [←pow_add,show t-1+(L-t)=L-1 by omega]
  have hr := ratio_pos ρ
  apply Nat.le_floor
  have he : (2:ℝ)^L = 2^(L-1)*2 := by rw [←pow_succ,Nat.sub_add_cancel (by omega)]
  push_cast
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right ρ.property.1 (by positivity : (0:ℝ) ≤ 2^(L-1))]

theorem limit_eq (L m : ℕ) : limit ρ L m = ⌊model ρ L m⌋₊ :=
  (Nat.floor_div_natCast (ρ.val * 2^L) m).symm

theorem limit_bounds (hm : 0 < m) (_hL : 1 ≤ L) :
    model ρ L m-3 ≤ limit ρ L m ∧ (limit ρ L m:ℝ) ≤ model ρ L m := by
  have hr := ratio_pos ρ
  rw [limit_eq ρ]
  exact ⟨by linarith [Nat.lt_floor_add_one (model ρ L m)],Nat.floor_le (by unfold model;positivity)⟩

theorem model_succ (L m : ℕ) : model ρ (L+1) m = 2*model ρ L m := by
  rw [model,model,pow_succ]; ring
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open Real (log)
open scoped Classical
noncomputable section
variable (ρ : Ratio)

def expected (L : ℕ) (S : Finset ℕ) := ∑ m ∈ S, model ρ L m

def slice {d : ℕ} (L m : ℕ) (χ : Ja d) : ℂ :=
  χ (m:ZMod d) * (psi (limit ρ (L+1) m) χ - psi (limit ρ L m) χ)

def bias {d : ℕ} (L m : ℕ) (χ : Ja d) : ℂ :=
  slice ρ L m χ - if χ=1 then (model ρ L m:ℂ) else 0

def total {d : ℕ} (L : ℕ) (S : Finset ℕ) (χ : Ja d) := ∑ m ∈ S, bias ρ L m χ

def prim (d : ℕ) := (univ : Finset (Ja d)).filter (fun χ => χ.IsPrimitive)

def mass (L : ℕ) (S : Finset ℕ) (d : ℕ) := ∑ χ ∈ prim d, ‖total ρ L S χ‖

def loss (L : ℕ) (S : Finset ℕ) (d : ℕ) := mass ρ L S d / (d.totient:ℝ)

def penalty (L : ℕ) (S : Finset ℕ) (q : ℕ) :=
  (∑ d ∈ q.divisors, mass ρ L S d)/(q.totient:ℝ)

theorem mass_nonneg (L : ℕ) (S : Finset ℕ) (d : ℕ) : 0 ≤ mass ρ L S d :=
  sum_nonneg fun _ _ => norm_nonneg _

theorem loss_nonneg (L : ℕ) (S : Finset ℕ) (d : ℕ) : 0 ≤ loss ρ L S d :=
  div_nonneg (mass_nonneg ρ _ _ _) (Nat.cast_nonneg _)

theorem penalty_nonneg (L : ℕ) (S : Finset ℕ) (q : ℕ) : 0 ≤ penalty ρ L S q :=
  div_nonneg (sum_nonneg fun _ _ => mass_nonneg ρ _ _ _) (Nat.cast_nonneg _)

theorem model_nonneg (L m : ℕ) : 0 ≤ model ρ L m := by have := ratio_pos ρ; unfold model; positivity
variable {d t L m : ℕ} {S : Finset ℕ} {χ : Ja d}

theorem slice_eq (L m : ℕ) (χ : Ja d) :
    slice ρ L m χ =
      ∑ c ∈ slot ρ L m, χ ((m*c:ℕ):ZMod d)*(log c:ℂ) := by
  have he : primes (limit ρ (L+1) m) =
      primes (limit ρ L m) ∪ slot ρ L m := by
    ext c
    simp only [mem_union,primes,slot,mem_filter,mem_Ioc]
    have := limit_mono ρ L m
    grind
  have hd : Disjoint (primes (limit ρ L m)) (slot ρ L m) := by
    rw [disjoint_left]
    intro c hc he'
    exact not_lt.mpr (mem_Ioc.mp (mem_filter.mp hc).1).2 (mem_Ioc.mp (mem_filter.mp he').1).1
  rw [slice,psi,psi,he,sum_union hd,add_sub_cancel_left,mul_sum]
  exact sum_congr rfl fun c _ => by rw [Nat.cast_mul,map_mul,mul_assoc]

theorem primitive_one (hd : 0 < d) (hp : χ.IsPrimitive) (he : χ=1) (m : ℕ) :
    χ (m:ZMod d) = 1 := by
  have hone : d = 1 := by by_contra h; exact Jch (by omega : 1 < d) hp he
  rw [he]
  exact MulChar.one_apply ((ZMod.isUnit_iff_coprime m d).mpr
    (by rw [hone]; exact Nat.coprime_one_right _))

theorem model_large (h : Region t L) (hm : Good t L m) :
    (t:ℝ)^299 ≤ model ρ L m := by
  have hl : 1 ≤ L := by have := h.2.1; have := h.1.1; omega
  exact (h.1.power_half (limit_lower ρ h hm)).trans (limit_bounds ρ hm.pos hl).2

theorem bias_bound (h : Region t L) (hm : Good t L m) (hd : 0 < d) (hp : χ.IsPrimitive) :
    ‖bias ρ L m χ‖ ≤ ‖centered (limit ρ (L+1) m) χ‖ + ‖centered (limit ρ L m) χ‖ + 3 := by
  let a := limit ρ L m
  let b := limit ρ (L+1) m
  have hl : 1 ≤ L := by have := h.2.1; have := h.1.1; omega
  have ha := limit_bounds ρ hm.pos hl
  have hb := limit_bounds ρ hm.pos (Nat.le_succ_of_le hl)
  rw [model_succ] at hb
  have h₁ : ‖(b:ℂ)-(a:ℂ)-(model ρ L m:ℂ)‖ ≤ 3 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_natCast,←Complex.ofReal_sub,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    unfold a b
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have he : bias ρ L m χ = χ (m:ZMod d)*(centered b χ-centered a χ) +
      (if χ=1 then (b:ℂ)-(a:ℂ)-(model ρ L m:ℂ) else 0) := by
    unfold bias slice centered a b
    split <;> rename_i hh
    · rw [primitive_one hd hp hh]
      ring
    ring
  rw [he]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)).trans (norm_sub_le _ _)
  split
  · exact h₁
  norm_num
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open Real (log)
open scoped Classical
noncomputable section
variable (ρ : Ratio)
variable {d t L m : ℕ} {S : Finset ℕ} {χ : Ja d}

theorem harmonic_le {u : ℕ} (h : Region t L) (hu : u ≤ L) :
    (harmonic (2^u):ℝ) ≤ (t:ℝ)^2 := by
  apply (harmonic_le_one_add_log (2^u)).trans
  push_cast
  rw [Real.log_pow]
  have h₁ : (u:ℝ) ≤ L := by exact_mod_cast hu
  linarith only [h₁,h.length,mul_le_of_le_one_right (Nat.cast_nonneg u)
    (by linarith [Real.log_two_lt_d9] : log 2 ≤ 1)]

theorem expected_upper (h : Region t L) (hs : Admissible t L S) :
    expected ρ L S ≤ 2^L*(t:ℝ)^2 := by
  have hsub : S ⊆ Icc 1 (2^L) := fun m hm => mem_Icc.mpr ⟨(hs m hm).pos,
    (hs m hm).2.trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=model ρ L) hsub (fun _ _ _ => model_nonneg ρ _ _)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_le h le_rfl) (by positivity))
  rw [harmonic_eq_sum_Icc]
  push_cast
  rw [mul_sum]
  refine sum_le_sum fun m _ => ?_
  rw [model,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) ρ.property.2)
    (by positivity)

theorem bias_small (ht : Tiny t) (h : Region t L) (hm : Good t L m)
    (hd : 0 < d) (hu : d ≤ t^50) (hp : χ.IsPrimitive) :
    ‖bias ρ L m χ‖ ≤ model ρ L m/(t:ℝ)^89 := by
  have hl : 1 ≤ L := by have := h.2.1; have := h.1.1; omega
  have ht' := h.1.big
  have ht0 := h.1.pos
  have ha := (limit_bounds ρ hm.pos hl).2
  have hb := (limit_bounds ρ hm.pos (Nat.le_succ_of_le hl)).2
  rw [model_succ] at hb
  have h₁ := ht h (limit_lower ρ h hm) ((limit_upper ρ _ _).trans (Nat.pow_le_pow_right (by decide)
    (by omega : L ≤ L+2))) hd hu χ hp
  have h₂ := ht h ((limit_lower ρ h hm).trans (limit_mono ρ L m))
    ((limit_upper ρ _ _).trans (Nat.pow_le_pow_right (by decide) (by omega : L+1 ≤ L+2))) hd hu χ hp
  apply (bias_bound ρ h hm hd hp).trans
  apply (add_le_add (add_le_add h₂ h₁) le_rfl).trans
  have hh := (pow_le_pow_right₀ h.1.one (by decide : 90 ≤ 299)).trans (model_large ρ h hm)
  have hv := model_nonneg ρ L m
  field_simp
  linarith only [ha,hb,hh,hv,mul_le_mul_of_nonneg_right ht' hv]

theorem small_loss (ht : Tiny t) (h : Region t L) (hs : Admissible t L S)
    (hd : 0 < d) (hu : d ≤ t^50) :
    loss ρ L S d ≤ (2:ℝ)^L/(t:ℝ)^87 := by
  let _ : NeZero d := ⟨by omega⟩
  have hphi : (0:ℝ)<d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hcard : Fintype.card (Ja d) = d.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
  have hbound (χ : Ja d) (hp : χ ∈ prim d) : ‖total ρ L S χ‖ ≤ (2:ℝ)^L/(t:ℝ)^87 := by
    apply (norm_sum_le _ _).trans
    apply (sum_le_sum fun m hm => bias_small ρ ht h (hs m hm) hd hu (mem_filter.mp hp).2).trans
    rw [←sum_div]
    apply (div_le_div_of_nonneg_right (expected_upper ρ h hs) (by positivity : (0:ℝ)≤t^89)).trans_eq
    have := h.1.pos
    field_simp
  rw [loss,div_le_iff₀ hphi]
  apply (sum_le_sum hbound).trans
  apply le_trans (b:=∑ _χ : Ja d, (2:ℝ)^L/(t:ℝ)^87)
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  simp [hcard,mul_comm]
end
end TwinChen.Switch

namespace TwinChen.Switch
open TwinChen.Analytic OAI.LargePrimeGaps
open Real (sqrt)
noncomputable section
variable (ρ : Ratio)

theorem large_kernel {x M N Q H : ℝ} (hx : 10000 ≤ x) (hm : x^300 ≤ M)
    (hn : x^300 ≤ N) (hq : x^50 ≤ Q) (hu : Q^2*x^300 ≤ M*N)
    (hh : H ≤ x^4) (hh' : 0 ≤ H) :
    x^45 * (sqrt (M+Q^2*H) * sqrt (N+Q^2*H)) ≤ Q*(sqrt M*sqrt N) := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hm0 : 0 < M := lt_of_lt_of_le (by positivity) hm
  have hn0 : 0 < N := lt_of_lt_of_le (by positivity) hn
  have hq0 : 0 < Q := lt_of_lt_of_le (by positivity) hq
  have hb : x^92 ≤ Q^2 := by
    apply le_trans _ (pow_le_pow_left₀ (by positivity) hq 2)
    rw [←pow_mul]
    exact pow_le_pow_right₀ hx1 (by decide)
  have hc : x^92*H ≤ x^300 := by
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ x^92)).trans
    rw [←pow_add]
    exact pow_le_pow_right₀ hx1 (by decide)
  have hd : x^92*H^2 ≤ x^300 := by
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh' hh 2) (by positivity : 0 ≤ x^92)).trans
    rw [←pow_mul,←pow_add]
    exact pow_le_pow_right₀ hx1 (by decide)
  have he : x^92*(M+Q^2*H)*(N+Q^2*H) ≤ 4*Q^2*(M*N) := by
    have h₁ := mul_le_mul_of_nonneg_right hb (show 0 ≤ M*N by positivity)
    have h₂ := mul_le_mul_of_nonneg_right (hc.trans hm) (show 0 ≤ Q^2*N by positivity)
    have h₃ := mul_le_mul_of_nonneg_right (hc.trans hn) (show 0 ≤ Q^2*M by positivity)
    have h₄ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hd (sq_nonneg Q)).trans hu) (sq_nonneg Q)
    linarith only [h₁,h₂,h₃,h₄]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ)<4)
  have h₅ := mul_le_mul_of_nonneg_right (by nlinarith only [hx] : 4 ≤ x^2)
    (by positivity : 0 ≤ x^90*((M+Q^2*H)*(N+Q^2*H)))
  linarith only [he,h₅]
end
end TwinChen.Switch

namespace TwinChen.Switch
open TwinChen.Analytic OAI.LargePrimeGaps Finset
open Real (log sqrt)
open scoped Classical
noncomputable section
variable (ρ : Ratio)

def phase {d : ℕ} (U : ℕ) (A : Finset ℕ) (χ : Ja d) :=
  ∑ m ∈ A, χ (m:ZMod d) * psi (limit ρ U m) χ

def pairIndicator (A : Finset ℕ) (m : ℕ) : ℂ := if m ∈ A then 1 else 0

def primeLog (p : ℕ) : ℂ := if p.Prime then (log p:ℂ) else 0

theorem phase_box {d M N U : ℕ} (A : Finset ℕ) (hA : A ⊆ range M)
    (hn : ∀ m ∈ A, limit ρ U m < N) (χ : Ja d) :
    phase ρ U A χ =
      JT (fun m : Fin M => pairIndicator A m.val)
        (fun n : Fin N => primeLog n.val) (fun m => limit ρ U m.val + 1) χ := by
  let f (m n : ℕ) := if n < limit ρ U m + 1 then
    pairIndicator A m * primeLog n * χ (m:ZMod d) * χ (n:ZMod d) else 0
  have ht : (∑ m : Fin M, ∑ n : Fin N, f m.val n.val) =
      ∑ m ∈ range M, ∑ n ∈ range N, f m n := by
    simp_rw [Fin.sum_univ_eq_sum_range (f:=f _)]
    exact Fin.sum_univ_eq_sum_range (fun m => ∑ n ∈ range N, f m n) M
  unfold JT
  rw [ht,←sum_subset hA (f:=fun m => ∑ n ∈ range N, f m n) (by
    intro m _ hm
    simp [f,pairIndicator,hm])]
  apply sum_congr rfl
  intro m hm
  have he : primes (limit ρ U m) = (range N).filter (fun n => n < limit ρ U m+1 ∧ n.Prime) := by
    ext n
    simp only [primes,mem_filter,mem_Ioc,mem_range]
    specialize hn m hm
    exact ⟨fun h => ⟨by omega,by omega,h.2⟩,fun h => ⟨⟨h.2.2.pos,by omega⟩,h.2.2⟩⟩
  rw [psi,he,sum_filter,mul_sum]
  apply sum_congr rfl
  intro c _
  unfold f primeLog pairIndicator
  rw [if_pos hm]
  split_ifs <;> first | tauto | ring

theorem weighted_phase (h : Bilinear) {t L U M N Q : ℕ} {A : Finset ℕ}
    (hs : Region t L) (hA : A ⊆ range M) (hn : ∀ m ∈ A, limit ρ U m < N)
    (hN : N ≤ 2^(L+2)) :
    Jl Q (fun _ χ => ‖phase ρ U A χ‖) ≤
      (((L+2:ℕ):ℝ)+1) * JD Q M N * sqrt M * (sqrt N * (t:ℝ)^2) := by
  let a (m : Fin M) := pairIndicator A m.val
  let b (n : Fin N) := primeLog n.val
  have ha : Js a ≤ sqrt M :=
    (W8 a (by norm_num : (0:ℝ) ≤ 1)
      (fun m => by unfold a pairIndicator; split <;> simp)).trans_eq (mul_one _)
  have hb : Js b ≤ sqrt N * (t:ℝ)^2 := by
    apply W8 _ (sq_nonneg _)
    intro n
    unfold b primeLog
    split
    · rename_i hp
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_natCast_nonneg _)]
      exact hs.log_upper (n.isLt.le.trans hN) hp.pos
    rw [norm_zero]; exact sq_nonneg _
  simp_rw [phase_box ρ A hA hn]
  apply (h Q M N (L+2) hN a b (fun m => limit ρ U m.val + 1)).trans
  have hpos := mul_nonneg (by positivity : (0:ℝ) ≤ ((L+2:ℕ):ℝ)+1) (ZP Q M N)
  exact mul_le_mul (mul_le_mul_of_nonneg_left ha hpos) hb (J7 _)
    (mul_nonneg hpos (Real.sqrt_nonneg _))
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open Real (sqrt)
open scoped Classical
noncomputable section
variable (ρ : Ratio)
variable {t L u j : ℕ}

theorem bound_core (h : Region t L) (hj : t ≤ j) (hj' : j ≤ L-t)
    (hu : 2*u+t ≤ L) (hl : t^50 ≤ 2^u) :
    let M := 2^(j+1)
    let N := 2^(L+2-j)
    let Q := 2^u
    (((L+2:ℕ):ℝ)+1) * JD Q M N * sqrt M * (sqrt N * (t:ℝ)^2) ≤
      (Q:ℝ)*2^L/t^40 := by
  intro M N Q
  have ht := h.1.1
  have htL := h.2.1
  have hmn : (M:ℝ)*N = 8*2^L := by
    unfold M N
    push_cast
    rw [←pow_add,show j+1+(L+2-j)=3+L by omega,pow_add]
    norm_num
  have hm : t^300 ≤ M := h.1.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hn : t^300 ≤ N := h.1.2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : Q^2*t^300 ≤ M*N := by
    apply (Nat.mul_le_mul_left _ h.1.2).trans
    unfold M N Q
    rw [←pow_mul,←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hh : (harmonic (Q^2):ℝ) ≤ (t:ℝ)^4 := by
    unfold Q
    rw [←pow_mul]
    exact (harmonic_le h (by omega : u*2 ≤ L)).trans (pow_le_pow_right₀ h.1.one (by decide))
  have hh' : (0:ℝ) ≤ (harmonic (Q^2):ℝ) := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    exact sum_nonneg fun _ _ => by positivity
  have he : (t:ℝ)^45 * JD Q M N ≤ Q*(sqrt M*sqrt N) :=
    large_kernel h.1.big (by exact_mod_cast hm) (by exact_mod_cast hn) (by exact_mod_cast hl)
      (by exact_mod_cast hq) hh hh'
  have hb := mul_le_mul_of_nonneg_right he
    (by positivity : (0:ℝ) ≤ sqrt M*sqrt N)
  rw [mul_assoc (Q:ℝ),←sq,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Real.sq_sqrt (Nat.cast_nonneg _),hmn] at hb
  have hf : ((L+2:ℕ):ℝ)+1 ≤ (t:ℝ)^2 := by push_cast; linarith only [h.length]
  have hp := h.1.pos
  have hv := ZP Q M N
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hf hv) (Real.sqrt_nonneg M))
    (by positivity : (0:ℝ) ≤ sqrt N * (t:ℝ)^2)).trans
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hb,mul_le_mul_of_nonneg_right (by linarith only [h.1.big] : (8:ℝ) ≤ t)
    (by positivity : (0:ℝ) ≤ Q*2^L)]

def band (S : Finset ℕ) (j : ℕ) := S.filter fun m => 2^j ≤ m ∧ m < 2^(j+1)

theorem bound_phase (bv : Bilinear) (h : Region t L) (S : Finset ℕ)
    (hj : t ≤ j) (hj' : j ≤ L-t) (hu : 2*u+t ≤ L) (hl : t^50 ≤ 2^u)
    {U : ℕ} (hU : U ≤ L+1) :
    Jl (2^u) (fun _ χ => ‖phase ρ U (band S j) χ‖) ≤ (2:ℝ)^u*2^L/t^40 := by
  have hm : band S j ⊆ range (2^(j+1)) := fun _ hm => mem_range.mpr (mem_filter.mp hm).2.2
  have hn (m : ℕ) (hmem : m ∈ band S j) : limit ρ U m < 2^(L+2-j) := by
    have h1 := (mem_filter.mp hmem).2.1
    have h0 : 0 < m := lt_of_lt_of_le (by positivity) h1
    apply (Nat.div_lt_iff_lt_mul h0).mpr
    apply lt_of_lt_of_le _ (Nat.mul_le_mul_left _ h1)
    rw [←pow_add,Nat.sub_add_cancel (by omega)]
    exact (whole_upper ρ _).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  apply (weighted_phase ρ bv h hm hn (Nat.pow_le_pow_right (by decide)
    (Nat.sub_le (L+2) j))).trans
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using bound_core h hj hj' hu hl
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open scoped Classical
noncomputable section
variable (ρ : Ratio)

def bill (U : ℕ) (S : Finset ℕ) (d : ℕ) :=
  (d:ℝ)/d.totient * ∑ χ ∈ prim d, ‖phase ρ U S χ‖

theorem bill_nonneg (U : ℕ) (S : Finset ℕ) (d : ℕ) : 0 ≤ bill ρ U S d :=
  mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)

theorem bill_sum (U Q : ℕ) (S : Finset ℕ) :
    ∑ d ∈ Icc 1 Q, bill ρ U S d = Jl Q (fun _ χ => ‖phase ρ U S χ‖) := by rw [Xb]; rfl

theorem loss_bound (L : ℕ) (S : Finset ℕ) {d : ℕ} (hd : 1 < d) :
    (d:ℝ)*loss ρ L S d ≤ bill ρ (L+1) S d + bill ρ L S d := by
  have he (χ : Ja d) (h : χ ∈ prim d) : ‖total ρ L S χ‖ ≤ ‖phase ρ (L+1) S χ‖ + ‖phase ρ L S χ‖ := by
    have hn := Jch hd (mem_filter.mp h).2
    simp only [total,bias,if_neg hn,sub_zero,slice,mul_sub,sum_sub_distrib]
    exact norm_sub_le _ _
  rw [bill,bill,←mul_add,←sum_add_distrib,loss,←mul_div_assoc,mul_div_right_comm]
  exact mul_le_mul_of_nonneg_left (sum_le_sum he) (by positivity)

theorem shell_bound (L u : ℕ) (S : Finset ℕ) :
    (2:ℝ)^u * ∑ d ∈ Ioc (2^u) (2^(u+1)), loss ρ L S d ≤
      Jl (2^(u+1)) (fun _ χ => ‖phase ρ (L+1) S χ‖) +
      Jl (2^(u+1)) (fun _ χ => ‖phase ρ L S χ‖) := by
  rw [←bill_sum,←bill_sum,←sum_add_distrib,mul_sum]
  have hsub : Ioc (2^u) (2^(u+1)) ⊆ Icc 1 (2^(u+1)) := by
    intro d hd
    obtain ⟨hd,hu⟩ := mem_Ioc.mp hd
    exact mem_Icc.mpr ⟨lt_of_le_of_lt (Nat.zero_le _) hd,hu⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => add_nonneg (bill_nonneg ρ _ _ _) (bill_nonneg ρ _ _ _)))
  apply sum_le_sum
  intro d hd
  have hl := (mem_Ioc.mp hd).1
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hl.le) (loss_nonneg ρ L S d))
    (loss_bound ρ L S ((one_le_pow₀ (by decide : 1 ≤ (2:ℕ))).trans_lt hl))

theorem single_shell (bv : Bilinear) {t L u j : ℕ} (h : Region t L) (S : Finset ℕ)
    (hj : t ≤ j) (hj' : j ≤ L-t) (hu : 2*(u+1)+t ≤ L) (hl : t^50 ≤ 2^(u+1)) :
    (∑ d ∈ Ioc (2^u) (2^(u+1)), loss ρ L (band S j) d) ≤ 4*2^L/(t:ℝ)^40 := by
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^u)
  apply (shell_bound ρ L u (band S j)).trans
  apply (add_le_add (bound_phase ρ bv h S hj hj' hu hl le_rfl)
    (bound_phase ρ bv h S hj hj' hu hl (Nat.le_succ L))).trans_eq
  rw [pow_succ]
  ring
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open scoped Classical
noncomputable section
variable (ρ : Ratio)
variable {t L D : ℕ} {S : Finset ℕ}

theorem band_loss (hs : Admissible t L S) (d : ℕ) :
    loss ρ L S d ≤ ∑ j ∈ Icc t (L-t), loss ρ L (band S j) d := by
  have hm (m : ℕ) (h : m ∈ S) : Nat.log 2 m ∈ Icc t (L-t) := by
    have hl := (hs m h).pos.ne'
    refine mem_Icc.mpr ⟨(Nat.le_log_iff_pow_le (by decide) hl).mpr (hs m h).1,?_⟩
    exact Nat.le_of_lt_succ ((Nat.log_lt_iff_lt_pow (by decide) hl).mpr
      ((hs m h).2.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))
  have hb (j : ℕ) : S.filter (fun m => Nat.log 2 m = j) = band S j := by
    ext m
    simp only [band,mem_filter]
    apply and_congr_right
    intro hh
    constructor
    · rintro rfl
      exact ⟨Nat.pow_log_le_self 2 (hs m hh).pos.ne',Nat.lt_pow_succ_log_self (by decide) _⟩
    exact fun h => Nat.log_eq_of_pow_le_of_lt_pow h.1 h.2
  have he (χ : Ja d) : total ρ L S χ = ∑ j ∈ Icc t (L-t), total ρ L (band S j) χ := by
    unfold total
    simpa only [hb] using (sum_fiberwise_of_maps_to hm (fun m => bias ρ L m χ)).symm
  unfold loss mass
  rw [←sum_div,sum_comm]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact sum_le_sum fun χ _ => by rw [he]; exact norm_sum_le _ _

def high (t D : ℕ) := (Icc 1 (2^D)).filter fun d => t^50 < d

theorem high_band (bv : Bilinear) (h : Region t L) (hD : 2*D+t ≤ L) (S : Finset ℕ)
    {j : ℕ} (hj : j ∈ Icc t (L-t)) :
    ∑ d ∈ high t D, loss ρ L (band S j) d ≤ D * (4*2^L/(t:ℝ)^40) := by
  let A := high t D
  have ht := h.1.1
  have hd (d : ℕ) (hm : d ∈ A) : 1 < d :=
    lt_of_le_of_lt (one_le_pow₀ (by omega : 1≤t)) (mem_filter.mp hm).2
  have hm (d : ℕ) (hd' : d ∈ A) : Nat.log 2 (d-1) ∈ range D := by
    have h₁ := hd d hd'
    have h₂ := (mem_Icc.mp (mem_filter.mp hd').1).2
    exact mem_range.mpr ((Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr (by omega))
  have hsub (u : ℕ) : A.filter (fun d => Nat.log 2 (d-1) = u) ⊆ Ioc (2^u) (2^(u+1)) := by
    intro d hd'
    obtain ⟨hdA,rfl⟩ := mem_filter.mp hd'
    have h₀ := hd d hdA
    have h₁ := Nat.pow_log_le_self 2 (show d-1 ≠ 0 by omega)
    have h₂ := Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) (d-1)
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  rw [←sum_fiberwise_of_maps_to hm]
  apply le_trans (b:=∑ _u ∈ range D, 4*2^L/(t:ℝ)^40)
  · apply sum_le_sum
    intro u hu
    have hu' := mem_range.mp hu
    by_cases hh : t^50 ≤ 2^(u+1)
    · apply le_trans _ (single_shell ρ bv h S (mem_Icc.mp hj).1 (mem_Icc.mp hj).2
        (by omega : 2*(u+1)+t ≤ L) hh)
      exact sum_le_sum_of_subset_of_nonneg (hsub u) (fun _ _ _ => loss_nonneg ρ _ _ _)
    have he : A.filter (fun d => Nat.log 2 (d-1) = u) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro d ha
      have h₁ := (mem_Ioc.mp (hsub u ha)).2
      have h₂ := (mem_filter.mp (mem_filter.mp ha).1).2
      omega
    rw [he,sum_empty]; positivity
  rw [sum_const,card_range,nsmul_eq_mul]
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps
open scoped Classical
noncomputable section
variable (ρ : Ratio)
variable {t L D : ℕ} {S : Finset ℕ}

theorem high_loss (bv : Bilinear) (h : Region t L) (hD : 2*D+t ≤ L)
    (hs : Admissible t L S) :
    ∑ d ∈ high t D, loss ρ L S d ≤ 2^L/(t:ℝ)^35 := by
  apply (sum_le_sum (s:=high t D) (fun d _ => band_loss ρ hs d)).trans
  rw [sum_comm]
  apply (sum_le_sum (fun j hj => high_band ρ bv h hD S hj)).trans
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have hj : ((L-t+1-t:ℕ):ℝ) ≤ (t:ℝ)^2 :=
    (Nat.cast_le.mpr (by omega : L-t+1-t ≤ L+1)).trans (by push_cast; linarith only [h.length])
  have hd : (D:ℝ) ≤ (t:ℝ)^2 := (Nat.cast_le.mpr (by omega : D≤L)).trans (by linarith only [h.length])
  have hp := h.1.pos
  apply (mul_le_mul hj (mul_le_mul_of_nonneg_right hd
    (by positivity : (0:ℝ) ≤ 4*2^L/(t:ℝ)^40)) (by positivity) (by positivity)).trans
  field_simp
  linarith only [h.1.big]

theorem sum_loss (bv : Bilinear) (ht : Tiny t) (h : Region t L) (hD : 2*D+t ≤ L)
    (hs : Admissible t L S) :
    ∑ d ∈ Icc 1 (2^D), loss ρ L S d ≤ 2^L/(t:ℝ)^34 := by
  let A := Icc 1 (2^D)
  let B := A.filter (fun d => ¬ t^50 < d)
  have hB : B ⊆ Icc 1 (t^50) := by
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,le_of_not_gt (mem_filter.mp hd).2⟩
  have he : ∑ d ∈ B, loss ρ L S d ≤ 2^L/(t:ℝ)^35 := by
    apply (sum_le_sum_of_subset_of_nonneg hB (fun _ _ _ => loss_nonneg ρ L S _)).trans
    apply (sum_le_sum fun d hd => small_loss ρ ht h hs (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).trans
    rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,Nat.cast_pow]
    have hp := h.1.pos
    exact le_trans (b:=(2:ℝ)^L/t^37) (le_of_eq (by field_simp))
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ h.1.one (by decide)))
  rw [←sum_filter_add_sum_filter_not A (fun d => t^50 < d)]
  apply (add_le_add (high_loss ρ bv h hD hs) he).trans
  have hp := h.1.pos
  field_simp
  linarith only [h.1.big]

theorem sum_penalty (divs : DivisorBound) (bv : Bilinear) (ht : Tiny t)
    (h : Region t L) (hD : 2*D+t ≤ L) (hs : Admissible t L S) :
    ∑ q ∈ Icc 1 (2^D), penalty ρ L S q ≤ 2^L/(t:ℝ)^30 := by
  have hh := harmonic_le h (by omega : D ≤ L)
  have hh' : (0:ℝ) ≤ (harmonic (2^D):ℝ) := by
    rw [harmonic_eq_sum_Icc]; push_cast; exact sum_nonneg fun _ _ => by positivity
  apply (divs (mass ρ L S) (mass_nonneg ρ L S) (2^D)).trans
  apply (mul_le_mul (sum_loss ρ bv ht h hD hs) (pow_le_pow_left₀ hh' hh 2)
    (sq_nonneg _) (by positivity)).trans_eq
  have := h.1.pos
  field_simp
end
end TwinChen.Switch

namespace TwinChen.Switch
open Finset TwinChen.Analytic OAI.LargePrimeGaps Filter
open scoped Classical
noncomputable section

def Distribution : Prop := ∀ᶠ t : ℕ in atTop,
  ∀ (ρ : Ratio) (L D : ℕ), Region t L → 2*D+t ≤ L → ∀ S : Finset ℕ, Admissible t L S →
    ∑ q ∈ Icc 1 (2^D), penalty ρ L S q ≤ 2^L/(t:ℝ)^30

theorem distribution_of_bounds (h : Jaq ∧ Bilinear ∧ DivisorBound) : Distribution := by
  filter_upwards [tiny_eventual h.1] with t ht
  exact fun ρ _ _ hL hd _ hs => sum_penalty ρ h.2.2 h.2.1 ht hL hd hs

theorem distribution : Distribution := distribution_of_bounds TwinChen.Analytic.supplied
end
end TwinChen.Switch

namespace TwinChen
open Filter Finset ArithmeticFunction TwinSelberg TwinLinear
open TwinBilinear (log_nat window)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def endpoint (x m : ℕ) := ((Ioc (x/m) (2*x/m)).filter Nat.Prime)

def height (x : ℕ) := Nat.clog 2 x

lemma height_facts {x : ℕ} (hx : 2 ≤ x) :
    x ≤ 2^height x ∧ 2^height x ≤ 2*x ∧
      Real.log x ≤ height x * Real.log 2 ∧
      height x * Real.log 2 ≤ Real.log x + 1 := by
  have h1 := Nat.le_pow_clog (by decide : 1 < (2:ℕ)) x
  have h2 : 2^height x ≤ 2*x := by
    have ht := Nat.pow_pred_clog_lt_self (by decide : 1 < (2:ℕ)) hx
    refine le_trans ?_ (Nat.mul_le_mul_left 2 ht.le)
    unfold height
    rw [mul_comm (2:ℕ),←pow_succ,show (Nat.clog 2 x).pred + 1 = Nat.clog 2 x from Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1<(2:ℕ)) hx)]
  have hx0 : 0 < x := by omega
  have hl := Real.log_le_log (by positivity : (0:ℝ) < x) (Nat.cast_le (α:=ℝ) |>.mpr h1)
  have hu := Real.log_le_log (by positivity : (0:ℝ) < ((2^height x:ℕ):ℝ))
    (Nat.cast_le (α:=ℝ) |>.mpr h2)
  push_cast at hl hu
  rw [Real.log_pow] at hl hu
  rw [Real.log_mul (by norm_num) (by positivity)] at hu
  exact ⟨h1,h2,hl,by linarith only [hu, Real.log_two_lt_d9]⟩
end
end TwinChen

namespace TwinChen
open Filter Finset ArithmeticFunction TwinSelberg TwinLinear
open TwinBilinear (log_nat window)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma interval_scale {x : ℕ} (hx : 2 ≤ x) :
    ∃ ρ : Switch.Ratio, ρ.val*2^(height x) = x ∧
      (∀ m, Switch.slot ρ (height x) m = endpoint x m) := by
  obtain ⟨h1,h2,_,_⟩ := height_facts hx
  have hR : (x:ℝ)/2^(height x) ∈ Set.Icc (1/2:ℝ) 1 := by
    rw [Set.mem_Icc,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
    have hh : (2:ℝ)^height x ≤ 2*x := by exact_mod_cast h2
    have hh' : (x:ℝ) ≤ 2^height x := by exact_mod_cast h1
    constructor <;> linarith
  let ρ : Switch.Ratio := ⟨_,hR⟩
  have he : ρ.val*2^(height x) = x := div_mul_cancel₀ _ (by positivity)
  have he' : ρ.val*2^(height x+1) = ↑(2*x:ℕ) := by rw [pow_succ,← mul_assoc,he];push_cast;ring
  refine ⟨ρ,he,fun m => ?_⟩
  simp only [Switch.slot,Switch.limit,Switch.whole,he,he',Nat.floor_natCast,endpoint]
end
end TwinChen
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg hiding W
open TwinBilinear (log_nat window)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def base := (1/8:ℝ)
end
end TwinChen
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg hiding W
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {m c x z : ℕ} {M : Finset ℕ}

lemma endpoint_iff (hm : 0 < m) :
    c ∈ endpoint x m ↔ x < m*c ∧ m*c ≤ 2*x ∧ c.Prime := by
  rw [endpoint,mem_filter,mem_Ioc,Nat.div_lt_iff_lt_mul hm,
    Nat.le_div_iff_mul_le hm,mul_comm c m,and_assoc]

def reciprocals (M : Finset ℕ) := ∑ m ∈ M, 1/(m:ℝ)
end
end TwinChen

namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg hiding W
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def initial (x : ℕ) := members x 1 (cutoff base x)

def core (x : ℕ) :=
  (initial x).filter fun p => p+2 ≤ 2*x ∧ Squarefree (p+2)

def contribution (p m : ℕ) :=
  if m ∣ p+2 ∧ ((p+2)/m).Prime then Real.log ((p+2)/m:ℕ) else 0

def credit (M : Finset ℕ) (p : ℕ) := ∑ m ∈ M, contribution p m

lemma contribution_nn (p m : ℕ) : 0 ≤ contribution p m := by
  unfold contribution
  split <;> first | exact Real.log_natCast_nonneg _ | exact le_rfl

lemma credit_nn (M : Finset ℕ) (p : ℕ) : 0 ≤ credit M p :=
  sum_nonneg fun _ _ => contribution_nn _ _

lemma credit_one {x m : ℕ} (hm : 0 < m) :
    (∑ p ∈ core x, contribution p m) ≤
      ∑ c ∈ endpoint x m with (m*c-2).Prime, Real.log c := by
  let P := (core x).filter fun p => m ∣ p+2 ∧ ((p+2)/m).Prime
  let f := fun p => (p+2)/m
  have he : ∀ p ∈ P, m*f p = p+2 := fun p hp => Nat.mul_div_cancel' (mem_filter.mp hp).2.1
  have hi : Set.InjOn f (↑P) := by
    intro p hp q hq hh
    have h := congrArg (fun n => m*n) hh
    change m*f p = m*f q at h
    rw [he p hp,he q hq] at h
    omega
  have hs : P.image f ⊆ (endpoint x m).filter fun c => (m*c-2).Prime := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    obtain ⟨hc',_,hc''⟩ := mem_filter.mp hp
    obtain ⟨hi,hu,_⟩ := mem_filter.mp hc'
    obtain ⟨hl,_,hp',_⟩ := members_iff.mp hi
    rw [mem_filter,endpoint_iff hm,he p hp,Nat.add_sub_cancel]
    exact ⟨⟨by omega,hu,hc''⟩,hp'⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => Real.log_natCast_nonneg i))
  rw [sum_image hi]
  unfold P
  rw [sum_filter]
  exact le_refl _
end
end TwinChen
end

section
namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open DirichletCharacter
variable {d q n a : ℕ}

lemma pull_inv (hq : 0 < q) (hd : d ∣ q) (ha : a.Coprime q) (χ : Ja d) :
    (changeLevel hd χ) (a:ZMod q)⁻¹ = χ (a:ZMod d)⁻¹ := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hq).ne'⟩
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime a q).mpr ha
  obtain ⟨v,hv⟩ := (ZMod.isUnit_iff_coprime a d).mpr (ha.of_dvd_right hd)
  have h : (changeLevel hd χ) (a:ZMod q) = χ (a:ZMod d) := by
    simpa only [Int.cast_natCast] using changeLevel_eq_cast_of_dvd' χ hd ha.isCoprime
  rw [← hu,← hv,← OAI.LargePrimeGaps.JbU,← OAI.LargePrimeGaps.JbU]
  rw [hu,hv,h]

lemma primitive_pull (hq : 0 < q) (hd : d ∣ q) (hn : n.Coprime d) (χ : Ja d) :
    (changeLevel hd χ).primitiveCharacter n = χ n := by
  have : NeZero q := ⟨hq.ne'⟩
  have h : (changeLevel hd χ).primitiveCharacter n = χ.primitiveCharacter n := by
    simpa only [Int.cast_natCast] using primitiveCharacter_changeLevel_apply hd χ (n:ℤ)
  rw [h]
  simpa only [Int.cast_natCast] using χ.primitiveCharacter_apply_of_isCoprime hn.isCoprime

lemma via_level (hd : d ∣ q) (χ : Ja q) (h : χ.conductor ∣ d) :
    changeLevel hd (changeLevel h χ.primitiveCharacter) = χ := by
  rw [← changeLevel_trans,changeLevel_primitiveCharacter]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open DirichletCharacter
variable {d q a n : ℕ}

theorem prim_orthogonality (hq : 0 < q) (ha : a.Coprime q)
    (hd : d ∣ q) (hn : n.Coprime d)
    (hmax : ∀ k, k ∣ q → n.Coprime k → k ∣ d) :
    ∑ χ : Ja q, χ (a:ZMod q)⁻¹ * χ.primitiveCharacter n =
      if n ≡ a [MOD d] then (d.totient:ℂ) else 0 := by
  have : NeZero q := ⟨hq.ne'⟩
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd hq).ne'⟩
  let i : Ja d → Ja q := changeLevel hd
  have hsub : univ.image i ⊆ univ := subset_univ _
  let f (χ : Ja q) := χ (a:ZMod q)⁻¹ * χ.primitiveCharacter n
  have hoff : ∀ χ ∈ univ, χ ∉ univ.image i → f χ = 0 := by
    intro χ _ he
    have h : ¬ n.Coprime χ.conductor := by
      intro h
      have hl := hmax χ.conductor χ.conductor_dvd_level h
      exact he (mem_image.mpr ⟨changeLevel hl χ.primitiveCharacter,mem_univ _,via_level hd χ hl⟩)
    unfold f
    rw [MulChar.map_nonunit χ.primitiveCharacter (by rwa [ZMod.isUnit_iff_coprime]),mul_zero]
  have hu := (ZMod.isUnit_iff_coprime a d).mpr (ha.of_dvd_right hd)
  have he : (a:ZMod d) = (n:ZMod d) ↔ n ≡ a [MOD d] := by
    rw [eq_comm,ZMod.natCast_eq_natCast_iff]
  change ∑ χ, f χ = _
  rw [← sum_subset hsub hoff, sum_image (changeLevel_injective hd).injOn]
  simp only [f,pull_inv hq hd ha,primitive_pull hq hd hn,sum_char_inv_mul_char_eq ℂ hu,he]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {q n : ℕ}

def away (q n : ℕ) := q.primeFactors.filter fun p => ¬ p ∣ n

def freePart (q n : ℕ) := modulus (away q n)

lemma away_sub (q n : ℕ) : away q n ⊆ q.primeFactors := filter_subset ..

lemma away_primes (q n : ℕ) : ∀ p ∈ away q n, Nat.Prime p :=
  fun _ hp => Nat.prime_of_mem_primeFactors (away_sub _ _ hp)

lemma free_dvd (q n : ℕ) : freePart q n ∣ q :=
  (prod_dvd_prod_of_subset _ _ (fun p => p) (away_sub q n)).trans (Nat.prod_primeFactors_dvd q)

lemma free_unit (q n : ℕ) : n.Coprime (freePart q n) := by
  rw [freePart,modulus,Nat.coprime_prod_right_iff]
  exact fun p hp => ((away_primes q n p hp).coprime_iff_not_dvd.mpr (mem_filter.mp hp).2).symm

lemma free_max (hq : valid q) (k : ℕ) (hk : k ∣ q) (hu : n.Coprime k) : k ∣ freePart q n := by
  have hs : k.primeFactors ⊆ away q n := by
    intro p hp
    have h := Nat.primeFactors_mono hk hq.pos.ne' hp
    exact mem_filter.mpr ⟨h,(Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
      (hu.of_dvd_right (Nat.mem_primeFactors.mp hp).2.1).symm⟩
  exact (Nat.prod_primeFactors_of_squarefree (hq.factor hk).2) ▸
    (show (∏ p ∈ k.primeFactors, p) ∣ freePart q n from prod_dvd_prod_of_subset _ _ _ hs)

def hit (n p : ℕ) : ℝ := if p ∣ n then rate p else if p ∣ n-2 then 1 else 0

def soft (q n : ℕ) := ∏ p ∈ q.primeFactors, hit n p

lemma hit_bounds {p : ℕ} (hp : 2 < p) (n : ℕ) : 0 ≤ hit n p ∧ hit n p ≤ 1 := by
  unfold hit
  split
  · exact (rate_bounds hp).imp le_of_lt le_of_lt
  split <;> norm_num

lemma soft_nn (hq : valid q) (n : ℕ) : 0 ≤ soft q n :=
  prod_nonneg fun _ hp => (hit_bounds (hq.least hp) n).1

lemma totient_product (q : ℕ) (h : Squarefree q) :
    (q.totient:ℝ) = ∏ p ∈ q.primeFactors, ((p:ℝ)-1) := by
  rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree h,
    Nat.div_self (Nat.pos_of_ne_zero h.ne_zero),one_mul,Nat.cast_prod]
  exact prod_congr rfl fun p hp => by simp [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_lt.le]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {q n : ℕ}

lemma soft_value (hq : valid q) (hn : 2 < n) :
    (q.totient:ℝ)*soft q n =
      if n ≡ 2 [MOD freePart q n] then ((freePart q n).totient:ℝ) else 0 := by
  have h0 : n-2 ≠ 0 := by omega
  have hd : n ≡ 2 [MOD freePart q n] ↔ ∀ p ∈ away q n, p ∣ n-2 := by
    rw [Nat.ModEq.comm,Nat.modEq_iff_dvd' hn.le,freePart,modulus_dvd_iff (away_primes q n) h0]
  have hs : (freePart q n).primeFactors = away q n := modulus_factors (away_primes q n)
  simp only [hd]
  rw [totient_product q hq.2,soft,← prod_mul_distrib,
    totient_product _ (hq.factor (free_dvd q n)).2,hs,← prod_ite_zero]
  refine Eq.trans (b:=∏ p ∈ away q n, ((p:ℝ)-1)*hit n p) ?_ ?_
  · symm
    refine prod_subset (away_sub q n) fun p hp hn' => ?_
    have h : p ∣ n := by by_contra hh;exact hn' (mem_filter.mpr ⟨hp,hh⟩)
    have hv : (1:ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    rw [hit,if_pos h,rate,mul_one_div,div_self (sub_pos.mpr hv).ne']
  apply prod_congr rfl
  intro p hp
  simp only [hit,if_neg (mem_filter.mp hp).2,mul_ite,mul_one,mul_zero]

theorem soft_orthogonality (hq : valid q) (hn : 2 < n) :
    ∑ χ : Ja q, χ (2:ZMod q)⁻¹ * χ.primitiveCharacter n =
      (q.totient:ℂ)*(soft q n:ℂ) := by
  have h := prim_orthogonality hq.pos (Nat.coprime_two_left.mpr hq.1)
    (free_dvd q n) (free_unit q n) (free_max hq)
  rw [Nat.cast_ofNat] at h
  rw [h,←Complex.ofReal_natCast q.totient,←Complex.ofReal_mul,soft_value hq hn]
  split <;> simp
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinChen.Switch OAI.LargePrimeGaps
variable {x q : ℕ} {M : Finset ℕ}

def softMass (x : ℕ) (M : Finset ℕ) (q : ℕ) : ℝ :=
  ∑ m ∈ M, ∑ c ∈ endpoint x m, soft q (m*c) * Real.log c

def softRem (x : ℕ) (M : Finset ℕ) (q : ℕ) :=
  softMass x M q - ((x:ℝ)*reciprocals M)/q.totient

theorem expansion (hx : 2 ≤ x) (hM : ∀ m ∈ M, 0 < m) (hq : valid q)
    {ρ : Ratio} (hρ : ρ.val*2^(height x) = x) (hsl : ∀ m, slot ρ (height x) m = endpoint x m) :
    ∑ χ : Ja q, χ (2:ZMod q)⁻¹ * total ρ (height x) M χ.primitiveCharacter =
      (q.totient:ℂ)*(softRem x M q:ℂ) := by
  have : NeZero q := ⟨hq.pos.ne'⟩
  have hu : IsUnit (2:ZMod q) := by
    simpa using (ZMod.isUnit_iff_coprime 2 q).mpr (Nat.coprime_two_left.mpr hq.1)
  have hi : IsUnit (2:ZMod q)⁻¹ := by
    obtain ⟨u,hu⟩ := hu
    rw [←hu,ZMod.inv_coe_unit]
    exact (u⁻¹).isUnit
  have hmain : ∑ χ : Ja q, χ (2:ZMod q)⁻¹ *
      (∑ m ∈ M, slice ρ (height x) m χ.primitiveCharacter) =
      (q.totient:ℂ)*(softMass x M q:ℂ) := by
    simp_rw [slice_eq,mul_sum,hsl]
    rw [sum_comm]
    simp only [softMass,Complex.ofReal_sum,mul_sum]
    apply sum_congr rfl
    intro m hm
    rw [sum_comm]
    apply sum_congr rfl
    intro c hc
    have hn := hx.trans_lt ((endpoint_iff (hM m hm)).mp hc).1
    simp_rw [←mul_assoc,←sum_mul,soft_orthogonality hq hn]
    rw [Complex.ofReal_mul,mul_assoc]
  have ht : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq.pos).ne'
  have hs (χ : Ja q) :
      total ρ (height x) M χ.primitiveCharacter =
        (∑ m ∈ M, slice ρ (height x) m χ.primitiveCharacter) -
        if χ = 1 then (((x:ℝ)*reciprocals M):ℂ) else 0 := by
    by_cases h : χ=1
    · simp only [total,bias,JaA hq.pos χ,if_pos h,sum_sub_distrib,reciprocals,mul_sum,
        Complex.ofReal_sum,model,hρ,Complex.ofReal_div,Complex.ofReal_one,mul_one_div]
    · simp [total,bias,JaA hq.pos χ,h]
  simp only [hs,mul_sub,sum_sub_distrib]
  rw [hmain]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,↓reduceIte,MulChar.one_apply hi,one_mul,softRem]
  push_cast
  field_simp
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinChen.Switch
variable {x q : ℕ} {M : Finset ℕ}

theorem primBound (ρ : Ratio) (L : ℕ) (S : Finset ℕ) (hq : 0 < q) :
    (∑ χ : Ja q, ‖total ρ L S χ.primitiveCharacter‖) ≤ ∑ d ∈ q.divisors, mass ρ L S d := by
  let i : Ja q → Sigma Ja := fun χ => ⟨χ.conductor, χ.primitiveCharacter⟩
  let lift : Sigma Ja → Ja q :=
    fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : Ja q) : lift (i χ) = χ := by
    dsimp [lift,i]
    rw [dif_pos χ.conductor_dvd_level,DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i := fun χ ψ h => by
    simpa only [hleft] using congrArg lift h
  let A := q.divisors.sigma prim
  have hsub : univ.image i ⊆ A := by
    intro p hp
    obtain ⟨χ,_,rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩,
      mem_filter.mpr ⟨mem_univ _,χ.primitiveCharacter_isPrimitive⟩⟩
  calc
    _ = ∑ p ∈ univ.image i, ‖total ρ L S p.2‖ := by
      rw [sum_image (fun _ _ _ _ h => hi h)]
    _ ≤ ∑ p ∈ A, ‖total ρ L S p.2‖ :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
    _ = _ := by rw [sum_sigma]; rfl

lemma class_bound (hx : 2 ≤ x) (hM : ∀ m ∈ M, 0 < m) (hq : valid q)
    {ρ : Ratio} (hρ : ρ.val*2^(height x) = x) (hsl : ∀ m, slot ρ (height x) m = endpoint x m) :
    |softRem x M q| ≤ penalty ρ (height x) M q := by
  have hphi : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr hq.pos
  have : NeZero q := ⟨hq.pos.ne'⟩
  rw [penalty,le_div_iff₀ hphi]
  calc
    _ = ‖(q.totient:ℂ) * (softRem x M q:ℂ)‖ := by
      rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,mul_comm]
    _ = ‖∑ χ : Ja q, χ (2:ZMod q)⁻¹ * total ρ (height x) M χ.primitiveCharacter‖ :=
      congrArg norm (expansion hx hM hq hρ hsl).symm
    _ ≤ ∑ χ : Ja q, ‖χ (2:ZMod q)⁻¹ * total ρ (height x) M χ.primitiveCharacter‖ :=
      norm_sum_le _ _
    _ ≤ ∑ χ : Ja q, ‖total ρ (height x) M χ.primitiveCharacter‖ := by
      apply sum_le_sum
      intro χ _
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ _ := primBound ρ _ M hq.pos
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x m k : ℕ} {b r : ℝ} {M : Finset ℕ}

/-- Each factor occupies a positive fraction of the logarithmic scale. -/

def interior (b : ℝ) (x : ℕ) (M : Finset ℕ) :=
  ∀ m ∈ M, 0 < m ∧ b*Real.log x ≤ Real.log m ∧ Real.log m ≤ (1-b)*Real.log x

def span (k x : ℕ) := height x / k

def rangeExp (k x : ℕ) := (height x - span k x) / 2

lemma span_top (hk : 2 ≤ k) : Tendsto (span k) atTop atTop := by
  rw [tendsto_atTop]
  intro n
  filter_upwards [eventually_ge_atTop (2^(k*n) : ℕ)] with x hx
  have h := (Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hx).trans (Nat.log_le_clog 2 x)
  exact (Nat.le_div_iff_mul_le (by omega : 0 < k)).mpr (by rw [mul_comm];exact h)

lemma span_bounds (hk : 2 ≤ k) (ht : 2*k+4 ≤ span k x) :
    (k:ℝ)*span k x ≤ height x ∧ (height x:ℝ) ≤ 2*k*span k x ∧
    2*span k x ≤ height x ∧ 2*rangeExp k x + span k x ≤ height x ∧
    (height x:ℝ) ≤ 2*rangeExp k x + span k x + 1 := by
  have h0 : 0 < k := by omega
  have h1 : k*span k x ≤ height x := Nat.mul_div_le ..
  have h2 : 2*span k x ≤ height x := (Nat.mul_le_mul_right _ hk).trans h1
  have h3 : height x < k*(span k x + 1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul h0]
    exact Nat.lt_succ_self _
  have h4 : height x ≤ 2*k*span k x := by nlinarith
  refine ⟨by exact_mod_cast h1,by exact_mod_cast h4,h2,by unfold rangeExp;omega,?_⟩
  exact_mod_cast (show height x ≤ 2*rangeExp k x + span k x + 1 by unfold rangeExp;omega)

lemma fits (hk : 2 ≤ k) (ht : 2*k+4 ≤ span k x) (hr : Switch.Ready (span k x)) :
    Switch.Region (span k x) (height x) ∧ 2*rangeExp k x + span k x ≤ height x := by
  obtain ⟨_,hu,hl,hv,_⟩ := span_bounds hk ht
  have ht' : 2*(k:ℝ)+4 ≤ span k x := by exact_mod_cast ht
  refine ⟨⟨hr,hl,?_⟩,hv⟩
  nlinarith [Nat.cast_nonneg (α:=ℝ) k]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x m k : ℕ} {b r : ℝ} {M : Finset ℕ}

lemma span_log (hx : 2 ≤ x) (hk : 2 ≤ k) (ht : 2*k+4 ≤ span k x)
    (hb : b*(k:ℝ) ≥ 2) (hl : 1 ≤ Real.log x) :
    span k x * Real.log 2 ≤ b * Real.log x := by
  have hu := (height_facts hx).2.2.2
  have h1 := (span_bounds hk ht).1
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ))
  linarith only [mul_le_mul_of_nonneg_right h1 (show 0 ≤ Real.log 2 by positivity),
    hu,hl,mul_le_mul_of_nonneg_right hb (Real.log_natCast_nonneg x)]

lemma admit_interior (hx : 2 ≤ x) (hM : interior b x M)
    (hl : span k x * Real.log 2 ≤ b * Real.log x) :
    Switch.Admissible (span k x) (height x) M := by
  intro m hm
  obtain ⟨hm0,hm1,hm2⟩ := hM m hm
  have ha : height x ≤ (height x - span k x:ℕ) + span k x := by omega
  have ht : (height x:ℝ) ≤ ((height x - span k x:ℕ):ℝ) + span k x := by exact_mod_cast ha
  constructor
  · apply (Nat.cast_le (α:=ℝ)).mp
    rw [←Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat,
      Real.log_pow]
    exact hl.trans hm1
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [←Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_pow,Nat.cast_ofNat,
    Real.log_pow]
  linarith only [hl,hm2,(height_facts hx).2.2.1,
    mul_le_mul_of_nonneg_right ht (show 0 ≤ Real.log 2 by positivity)]

lemma tier_support (hx : 2 ≤ x) (hk : 2 ≤ k) (ht : 2*k+4 ≤ span k x)
    (hl : span k x * Real.log 2 ≤ (1-4*r)/2 * Real.log x)
    (hgap : 2 ≤ (1-4*r) * Real.log x) :
    support (2*scale r x) ⊆ Icc 1 (2^rangeExp k x) := by
  intro q hq
  obtain ⟨hv,hu⟩ := mem_support.mp hq
  refine mem_Icc.mpr ⟨hv.pos,?_⟩
  have h0 := (below_cap hv.pos).mp hu
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [←Real.log_le_log_iff (by exact_mod_cast hv.pos) (by positivity),Nat.cast_pow,
    Nat.cast_ofNat,Real.log_pow]
  unfold scale at h0
  linarith only [hl,hgap,h0,(height_facts hx).2.2.1,Real.log_two_lt_d9,
    mul_le_mul_of_nonneg_right (span_bounds hk ht).2.2.2.2
      (show 0 ≤ Real.log 2 by positivity)]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x m k : ℕ} {b r : ℝ} {M : Finset ℕ}

lemma transfer (hx : 2 ≤ x) (hk : 2 ≤ k) (ht : 2*k+4 ≤ span k x)
    (hb : 2*(2*(k:ℝ))^28 ≤ (span k x:ℝ)^2) :
    (2:ℝ)^height x/(span k x:ℝ)^30 ≤ x/Real.log x^28 := by
  have hp : 0 < span k x := by omega
  have hℓ : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hu : Real.log x ≤ 2*k*span k x := (height_facts hx).2.2.1.trans
    ((mul_le_of_le_one_right (Nat.cast_nonneg _) (by linarith [Real.log_two_lt_d9])).trans
      (span_bounds hk ht).2.1)
  have h2 : (2:ℝ)^height x ≤ 2*x := by exact_mod_cast (height_facts hx).2.1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul h2 (pow_le_pow_left₀ hℓ.le hu 28) (by positivity) (by positivity)).trans
  rw [mul_pow,show 30 = 2+28 by rfl,pow_add]
  linarith only [mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (x:ℝ)*(span k x:ℝ)^28 by positivity)]

lemma factor_choice (hb : 0 < b) (hr : r < 1/4) :
    ∃ k : ℕ, 2 ≤ k ∧ 2 ≤ b*(k:ℝ) ∧ 2 ≤ (1-4*r)/2*(k:ℝ) := by
  obtain ⟨k,hk⟩ := exists_nat_ge (max 2 (max (2/b) (2/((1-4*r)/2))))
  obtain ⟨h1,h2,h3⟩ := max_le_iff.mp hk |>.imp_right max_le_iff.mp
  refine ⟨k,by exact_mod_cast h1,?_,?_⟩
  · rw [mul_comm];exact (div_le_iff₀ hb).mp h2
  rw [mul_comm]
  exact (div_le_iff₀ (by linarith : 0 < (1-4*r)/2)).mp h3
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {b r : ℝ}

/-- Uniform distribution of the fractional divisibility weights. The set of
multipliers can change with x. No coprimality restriction on its elements,
on the prime variable or on the products is required. -/

theorem soft_distribution (hb : 0 < b) (hr : r < 1/4) :
    ∀ᶠ x : ℕ in atTop, ∀ M, interior b x M →
      (∑ q ∈ support (2*scale r x), |softRem x M q|) ≤ x/Real.log x^28 := by
  obtain ⟨k,hk,hkb,hkr⟩ := factor_choice hb hr
  have ht := span_top hk
  have hlim : Tendsto (fun x : ℕ => (span k x:ℝ)^2) atTop atTop :=
    (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0)).comp
      (tendsto_natCast_atTop_atTop.comp ht)
  filter_upwards [eventually_ge_atTop 2, ht.eventually_ge_atTop (2*k+4),
    ht.eventually Switch.ready_eventually, ht.eventually Switch.distribution,
    hlim.eventually_ge_atTop (2*(2*(k:ℝ))^28), log_nat.eventually_ge_atTop 1,
    log_nat.eventually_ge_atTop (2/(1-4*r))] with x hx ht' hR hv hlim' hlog hg
  intro M hM
  obtain ⟨h1,h2⟩ := fits hk ht' hR
  have hS := admit_interior hx hM (span_log hx hk ht' hkb hlog)
  have hgap : 2 ≤ (1-4*r) * Real.log x := by
    rw [mul_comm]
    exact (div_le_iff₀ (by linarith : 0 < 1-4*r)).mp hg
  have hQ := tier_support hx hk ht' (span_log hx hk ht' hkr hlog) hgap
  obtain ⟨ρ,hρ,hsl⟩ := interval_scale hx
  apply le_trans _ (transfer hx hk ht' hlim')
  apply le_trans _ (hv ρ _ _ h1 h2 _ hS)
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hQ
    (fun q _ _ => Switch.penalty_nonneg ρ _ _ _))
  refine sum_le_sum fun q hq => ?_
  exact class_bound hx (fun m hm => (hM m hm).1) (mem_support.mp hq).1 hρ hsl
end
end TwinProduct
end

section
namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x q a d n m : ℕ}

lemma primeFree {p : ℕ} (hp : p ∈ q.primeFactors) (h : ¬ p ∣ n) :
    p ∣ freePart q n :=
  dvd_prod_of_mem (fun i => i) (mem_filter.mpr ⟨hp,h⟩ : p ∈ away q n)

lemma oneClass_le (hq : valid q) (hn : freePart q n = d) (hm : freePart q m = d)
    (hu : n ≡ 2 [MOD d]) (hv : m ≡ 2 [MOD d]) (hle : n ≤ m) :
    n ≡ m [MOD q] := by
  rcases hle.eq_or_lt with he|he
  · rw [he]
  rw [Nat.modEq_iff_dvd' he.le]
  have hq' : modulus q.primeFactors = q := Nat.prod_primeFactors_of_squarefree hq.2
  nth_rw 1 [← hq']
  refine (modulus_dvd_iff (fun _ h => Nat.prime_of_mem_primeFactors h) (by omega : m-n ≠ 0)).mpr ?_
  intro p hp
  by_cases hd : p ∣ d
  · exact (Nat.ModEq.of_dvd hd (hu.trans hv.symm)).dvd'
  have h1 : p ∣ n := by by_contra h;exact hd (hn ▸ primeFree hp h)
  have h2 : p ∣ m := by by_contra h;exact hd (hm ▸ primeFree hp h)
  exact Nat.dvd_sub h2 h1

lemma oneClass (hq : valid q) (hn : freePart q n = d) (hm : freePart q m = d)
    (hu : n ≡ 2 [MOD d]) (hv : m ≡ 2 [MOD d]) :
    n ≡ m [MOD q] := by
  rcases le_total n m with h|h
  · exact oneClass_le hq hn hm hu hv h
  exact (oneClass_le hq hm hn hv hu h).symm

def residueSet (x q d : ℕ) :=
  (Ioc x (2*x)).filter (fun n => freePart q n = d ∧ n ≡ 2 [MOD d])

lemma residue_bound (hq : valid q) (hu : q ≤ x) (d : ℕ) :
    ((residueSet x q d).card:ℝ) ≤ 3*x/q := by
  have h₀ := hq.pos
  have h : (residueSet x q d).card ≤ 3*x/q := by
    rw [←Nat.sub_zero (3*x/q), ←Nat.card_Ioc]
    refine card_le_card_of_injOn (fun n => n / q) ?_ ?_
    · intro n hn
      obtain ⟨hl,hv⟩ := mem_Ioc.mp (mem_filter.mp hn).1
      exact mem_Ioc.mpr ⟨Nat.div_pos (by omega) h₀,Nat.div_le_div_right (by omega)⟩
    intro n hn m hm he
    obtain ⟨_,hn,hu⟩ := mem_filter.mp hn
    obtain ⟨_,hm,hv⟩ := mem_filter.mp hm
    have ht : n % q = m % q := oneClass hq hn hm hu hv
    have h1 := Nat.mod_add_div n q
    change n / q = m / q at he
    rw [ht,he] at h1
    exact h1.symm.trans (Nat.mod_add_div m q)
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le h₀).mp h
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x q d n m : ℕ}

lemma soft_point (hq : valid q) (hx : 2 ≤ x) (hn : n ∈ Ioc x (2*x)) :
    (q.totient:ℝ) * soft q n =
      ∑ d ∈ q.divisors, if n ∈ residueSet x q d then (d.totient:ℝ) else 0 := by
  have h0 := hx.trans_lt (mem_Ioc.mp hn).1
  have hf := Nat.mem_divisors.mpr ⟨free_dvd q n,hq.pos.ne'⟩
  rw [soft_value hq h0, sum_eq_single_of_mem _ hf]
  · simp [residueSet,hn]
  intro d hd h
  exact if_neg (fun hh => h (mem_filter.mp hh).2.1.symm)

lemma soft_sum (hq : valid q) (hx : 2 ≤ x) (hu : q ≤ x) :
    (∑ n ∈ Ioc x (2*x), soft q n) ≤ 3*x/q.totient := by
  have hφ := Nat.totient_pos.mpr hq.pos
  rw [le_div_iff₀ (by positivity),mul_comm,mul_sum]
  rw [sum_congr rfl (fun n hn => soft_point hq hx hn),sum_comm]
  calc
    _ ≤ ∑ d ∈ q.divisors, (3*(x:ℝ)/q) * d.totient := by
      apply sum_le_sum
      intro d hd
      have he : (Ioc x (2*x)).filter (fun n => n ∈ residueSet x q d) =
          residueSet x q d := by
        ext n
        simp only [residueSet,mem_filter]
        tauto
      rw [← sum_filter,he,sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (residue_bound hq hu d) (Nat.cast_nonneg _)
    _ = _ := by
      rw [←mul_sum,←Nat.cast_sum,Nat.sum_totient,div_mul_cancel₀ _ (by exact_mod_cast hq.pos.ne')]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x q : ℕ} {M : Finset ℕ}

def pairedSet (x : ℕ) (M : Finset ℕ) := M.sigma (endpoint x)

def timesPrime (p : Σ _ : ℕ, ℕ) : Σ _ : ℕ, ℕ := ⟨p.1*p.2,p.2⟩

lemma pairs_subset (hm : ∀ m ∈ M, 0 < m) (x : ℕ) :
    (pairedSet x M).image timesPrime ⊆ (Ioc x (2*x)).sigma Nat.primeFactors := by
  intro p hp
  obtain ⟨⟨m,c⟩,hu,rfl⟩ := mem_image.mp hp
  obtain ⟨hM,hc⟩ := mem_sigma.mp hu
  obtain ⟨hl,hr,hp⟩ := (endpoint_iff (hm m hM)).mp hc
  exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨hl,hr⟩,Nat.mem_primeFactors.mpr
    ⟨hp,dvd_mul_left _ _,(lt_of_le_of_lt (Nat.zero_le _) hl).ne'⟩⟩

lemma times_inj (x : ℕ) (M : Finset ℕ) :
    Set.InjOn timesPrime ↑(pairedSet x M) := by
  rintro ⟨m,c⟩ hm ⟨n,b⟩ hn he
  have hc : 0 < c := (mem_filter.mp (mem_sigma.mp hm).2).2.pos
  have hf : m*c = n*b := congrArg Sigma.fst he
  have hcb : c = b := congrArg (fun a : Σ _ : ℕ, ℕ => a.2) he
  subst b
  rw [Nat.eq_of_mul_eq_mul_right hc hf]

lemma soft_mass_bound (hx : 2 ≤ x) (hq : valid q) (hu : q ≤ x)
    (hm : ∀ m ∈ M, 0 < m) :
    softMass x M q ≤ 6*x*Real.log x/q.totient := by
  let f (u : Σ _ : ℕ, ℕ) := soft q u.1 * Real.log u.2
  have hf (u : Σ _ : ℕ, ℕ) : 0 ≤ f u :=
    mul_nonneg (soft_nn hq _) (Real.log_natCast_nonneg _)
  have hi := sum_le_sum_of_subset_of_nonneg (f:=f) (pairs_subset hm x) (fun u _ _ => hf u)
  rw [sum_image (times_inj x M),pairedSet,sum_sigma,sum_sigma] at hi
  refine hi.trans ?_
  apply le_trans _ ((mul_le_mul_of_nonneg_right (soft_sum hq hx hu)
    (show 0 ≤ 2*Real.log x by positivity)).trans_eq (by ring))
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  have hn0 := (Nat.zero_le x).trans_lt (mem_Ioc.mp hn).1
  simp only [f,←mul_sum]
  refine mul_le_mul_of_nonneg_left ((TwinCenter.log_rad hn0).trans ?_) (soft_nn hq _)
  have hh : (n:ℝ) ≤ (x:ℝ)^2 := by
    exact_mod_cast ((mem_Ioc.mp hn).2.trans (by nlinarith : 2*x ≤ x^2))
  have h := Real.log_le_log (by positivity) hh
  rw [Real.log_pow,Nat.cast_ofNat] at h
  exact h
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x q : ℕ} {M : Finset ℕ} {b : ℝ}

lemma qphi (hq : valid q) (hu : q ≤ x) (hx : 2 ≤ x) :
    (q:ℝ)/q.totient ≤ upperC*Real.log x := by
  have hs : q.primeFactors ⊆ oddPrimes x := by
    intro p hp
    exact mem_prime.mpr ⟨(Nat.le_of_dvd hq.pos (Nat.mem_primeFactors.mp hp).2.1).trans hu,
      Nat.prime_of_mem_primeFactors hp,hq.least hp⟩
  refine le_trans ?_ ((level_mono (rates_all x) hs).trans (W_upper hx))
  have hh : (q:ℝ) = ∏ p ∈ q.primeFactors, (p:ℝ) := by
    rw [←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hq.2]
  rw [totient_product q hq.2,hh,← prod_div_distrib]
  apply Finset.prod_le_prod
  · intro p hp
    have h : (2:ℝ) < p := by exact_mod_cast hq.least hp
    exact div_nonneg (Nat.cast_nonneg _) (by linarith)
  intro p hp
  have h : (2:ℝ) < p := by exact_mod_cast hq.least hp
  have hp1 : (0:ℝ) < p-1 := by linarith
  have hp2 : (0:ℝ) < p-2 := by linarith
  rw [W_one_add (hq.least hp),← one_div,show (p:ℝ)/(p-1) = 1 + 1/(p-1) by field_simp;ring]
  exact add_le_add le_rfl (one_div_le_one_div_of_le hp2 (by linarith))

lemma recip_bound (h0 : 0 < b) (hm : interior b x M) (hl : 1 ≤ Real.log x) :
    reciprocals M ≤ 2 * Real.log x := by
  have hs : M ⊆ Icc 1 x := by
    intro m h
    obtain ⟨hm0,_,hu⟩ := hm m h
    have hx : 0 < x := by
      by_contra! he
      norm_num [Nat.eq_zero_of_le_zero he] at hl
    refine mem_Icc.mpr ⟨hm0,?_⟩
    apply (Nat.cast_le (α:=ℝ)).mp
    rw [←Real.log_le_log_iff (by positivity) (by positivity)]
    nlinarith
  refine (sum_le_sum_of_subset_of_nonneg (f:=fun m : ℕ => 1/(m:ℝ))
    hs (fun _ _ _ => by positivity)).trans ?_
  have h : (harmonic x:ℝ) ≤ 1+Real.log x := harmonic_le_one_add_log x
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa only [one_div] using h.trans (by linarith : 1+Real.log x ≤ 2*Real.log x)
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x q : ℕ} {M : Finset ℕ} {b : ℝ}

lemma soft_coarse (hb : 0 < b) (hm : interior b x M) (hl : 1 ≤ Real.log x)
    (hx : 2 ≤ x) (hq : valid q) (hu : q ≤ x) :
    |softRem x M q| ≤ 8*upperC*x*Real.log x^2/q := by
  have h0 : 0 ≤ softMass x M q :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      mul_nonneg (soft_nn hq _) (Real.log_natCast_nonneg _)
  have he : 0 ≤ reciprocals M := sum_nonneg fun _ _ => by positivity
  have ht := Nat.totient_pos.mpr hq.pos
  have hq0 := hq.pos
  have hv := soft_mass_bound hx hq hu (fun m h => (hm m h).1)
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (recip_bound hb hm hl)
    (Nat.cast_nonneg x)) (Nat.cast_nonneg q.totient)
  rw [softRem]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg h0,abs_of_nonneg (by positivity : 0 ≤ (x:ℝ)*reciprocals M/q.totient)]
  refine (add_le_add hv hh).trans ?_
  have h := mul_le_mul_of_nonneg_left (qphi hq hu hx)
    (show 0 ≤ 8*(x:ℝ)*Real.log x/q by positivity)
  convert h using 1
  · field_simp
    ring
  ring
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma tau_harm {x : ℕ} (hx : 2 ≤ x) {L : ℝ} (hu : cap L ≤ x) :
    ∑ q ∈ support L, tau q^4/(q:ℝ) ≤
      TwinCenter.momentC 16 * Real.log x ^ 16 := by
  have h := TwinCenter.factor_moment hx (show 0 ≤ ((16:ℕ):ℝ) by positivity)
  rw [Real.rpow_natCast,Nat.cast_ofNat] at h
  have hs : support L ⊆ (primorial x).divisors := by
    intro q hq
    obtain ⟨hv,hh⟩ := mem_support.mp hq
    exact Nat.mem_divisors.mpr ⟨TwinCenter.sf_dvd_primorial hv.2 (hh.trans hu),
      primorial_ne_zero _⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans h)
  refine sum_le_sum fun q hq => le_of_eq ?_
  rw [tau,TwinCenter.sf_card (mem_support.mp hq).1.2,Nat.cast_pow,← pow_mul,
    mul_comm _ 4,pow_mul]
  norm_num

lemma cauchy_soft (S : Finset ℕ) (M : Finset ℕ) (x : ℕ) :
    (∑ q ∈ S, tau q^2 * |softRem x M q|)^2 ≤
    (∑ q ∈ S, tau q^4 * |softRem x M q|) * (∑ q ∈ S, |softRem x M q|) := by
  have h := sum_mul_sq_le_sq_mul_sq S
    (fun q => tau q^2 * Real.sqrt |softRem x M q|)
    (fun q => Real.sqrt |softRem x M q|)
  simp only [mul_assoc,← sq,mul_pow,Real.sq_sqrt (abs_nonneg _),← pow_mul] at h
  norm_num at h
  exact h

def fourthC := 8*upperC*TwinCenter.momentC 16

lemma fourth_pos : 0 < fourthC := by
  have h := upperC_pos
  unfold fourthC TwinCenter.momentC
  positivity

lemma fourth {b L : ℝ} {x : ℕ} {M : Finset ℕ}
    (hb : 0 < b) (hm : interior b x M) (hl : 1 ≤ Real.log x)
    (hx : 2 ≤ x) (hu : cap L ≤ x) :
    (∑ q ∈ support L, tau q^4 * |softRem x M q|) ≤
      fourthC*x*Real.log x^18 := by
  have hc := upperC_pos
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (tau_harm hx hu)
    (show 0 ≤ 8*upperC*x*Real.log x^2 by positivity)).trans_eq (by unfold fourthC;ring))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  obtain ⟨hv,hh⟩ := mem_support.mp hq
  refine (mul_le_mul_of_nonneg_left (soft_coarse hb hm hl hx hv (hh.trans hu))
    (by positivity : 0 ≤ tau q^4)).trans_eq ?_
  ring
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

theorem tau_error {b r : ℝ} (hb : 0 < b) (hr : r < 1/4) :
    ∀ᶠ x : ℕ in atTop, ∀ M, interior b x M →
      (∑ q ∈ support (2*scale r x), tau q^2 * |softRem x M q|) ≤
        Real.sqrt fourthC*x/Real.log x^5 := by
  filter_upwards [soft_distribution hb hr,eventually_ge_atTop 2,log_nat.eventually_ge_atTop 1]
    with x hh hx hl
  intro M hm
  have hℓ := zero_lt_one.trans_le hl
  have hc := fourth_pos
  apply le_of_sq_le_sq _ (by positivity)
  apply (cauchy_soft _ M x).trans
  refine (mul_le_mul (fourth hb hm hl hx (support_bound hr (by omega))) (hh M hm)
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).trans_eq ?_
  rw [div_pow,mul_pow,Real.sq_sqrt hc.le]
  field_simp

theorem pair_error {b r : ℝ} (hb : 0 < b) (hr : r < 1/4) :
    ∀ᶠ x : ℕ in atTop, ∀ M, interior b x M →
      (∑ a ∈ support (scale r x), ∑ d ∈ support (scale r x),
        |softRem x M (a.lcm d)|) ≤ Real.sqrt fourthC*x/Real.log x^5 := by
  filter_upwards [tau_error hb hr] with x hh
  exact fun M hm => (charge_pairs _ (fun _ => abs_nonneg _)).trans (hh M hm)
end
end TwinProduct
end

section
namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def both (i j p : ℕ) (h : ℕ → ℝ) :=
  if p ∈ i.primeFactors ∨ p ∈ j.primeFactors then h p else 1

def gramSum (P I : Finset ℕ) (h f : ℕ → ℝ) :=
  ∑ i ∈ I, ∑ j ∈ I, f i * f j * ∏ p ∈ P, both i j p h

def avoid (p : ℕ) (f : ℕ → ℝ) (i : ℕ) :=
  if p ∈ i.primeFactors then 0 else f i

def unhit (P I : Finset ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ I, if ∀ p ∈ P, p ∉ i.primeFactors then f i else 0

lemma gram_step {p : ℕ} {P : Finset ℕ} (hp : p ∉ P) (I : Finset ℕ) (h f : ℕ → ℝ) :
    gramSum (insert p P) I h f =
      h p * gramSum P I h f + (1-h p) * gramSum P I h (avoid p f) := by
  unfold gramSum
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum,mul_sum,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [prod_insert hp]
  by_cases hi : p ∈ i.primeFactors <;> by_cases hj : p ∈ j.primeFactors <;>
    simp [both,avoid,hi,hj] <;> ring

lemma unhit_step (p : ℕ) (P I : Finset ℕ) (f : ℕ → ℝ) :
    unhit (insert p P) I f = unhit P I (avoid p f) := by
  refine sum_congr rfl fun i _ => ?_
  simp only [avoid,forall_mem_insert]
  split_ifs <;> first | rfl | tauto

theorem gram_lower (P I : Finset ℕ) (h f : ℕ → ℝ) (hh : ∀ p ∈ P, 0 ≤ h p ∧ h p ≤ 1) :
    (∏ p ∈ P, (1-h p)) * unhit P I f ^ 2 ≤ gramSum P I h f := by
  induction P using Finset.induction_on generalizing f with
  | empty => simp [gramSum,unhit,sq,sum_mul_sum]
  | @insert p P hp ih =>
    obtain ⟨h1,h2⟩ := hh p (mem_insert_self ..)
    have hs := fun q hq => hh q (mem_insert_of_mem hq)
    have h0 : 0 ≤ gramSum P I h f :=
      le_trans (mul_nonneg (prod_nonneg fun q hq => sub_nonneg.mpr (hs q hq).2)
        (sq_nonneg _)) (ih f hs)
    rw [gram_step hp,prod_insert hp,mul_assoc,unhit_step]
    exact le_add_of_nonneg_of_le (mul_nonneg h1 h0)
      (mul_le_mul_of_nonneg_left (ih _ hs) (sub_nonneg.mpr h2))
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {L : ℝ} {d a : ℕ}

lemma inside (hd : d ∈ support L) : d.primeFactors ⊆ oddPrimes (cap L) := by
  obtain ⟨hv,hu⟩ := mem_support.mp hd
  intro p hp
  exact mem_prime.mpr ⟨(Nat.le_of_dvd hv.pos (Nat.mem_primeFactors.mp hp).2.1).trans hu,
    Nat.prime_of_mem_primeFactors hp,hv.least hp⟩

lemma soft_lcm (ha : a ∈ support L) (hd : d ∈ support L) (n : ℕ) :
    soft (a.lcm d) n = ∏ p ∈ oddPrimes (cap L), both a d p (hit n) := by
  rw [soft,TwinUpper.primeFactors_lcm_eq (mem_support.mp ha).1.pos.ne'
    (mem_support.mp hd).1.pos.ne']
  refine prod_subset_one_on_sdiff (union_subset (inside ha) (inside hd)) ?_ ?_
  · intro p hp
    exact if_neg (by simpa only [←mem_union] using (mem_sdiff.mp hp).2)
  intro p hp
  exact (if_pos (mem_union.mp hp)).symm
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {n m c z : ℕ} {L : ℝ}

def localRatio (p : ℕ) : ℝ := if 2 < p then 1-rate p else 1

def retain (n : ℕ) := ∏ p ∈ n.primeFactors, localRatio p

lemma ratio_mem (p : ℕ) : 0 < localRatio p ∧ localRatio p ≤ 1 := by
  unfold localRatio
  split
  next hp => exact ⟨sub_pos.mpr (rate_bounds hp).2,sub_le_self _ (rate_bounds hp).1.le⟩
  exact ⟨zero_lt_one,le_rfl⟩

lemma retain_pos (n : ℕ) : 0 < retain n := prod_pos fun _ _ => (ratio_mem _).1

lemma retain_mul (hm : 0 < m) (hc : 0 < c) : retain m * retain c ≤ retain (m*c) := by
  unfold retain
  rw [Nat.primeFactors_mul hm.ne' hc.ne',←prod_union_inter]
  exact mul_le_of_le_one_right (prod_nonneg fun _ _ => (ratio_mem _).1.le)
    (prod_le_one (fun _ _ => (ratio_mem _).1.le) (fun _ _ => (ratio_mem _).2))

lemma retain_sieve (h : (n-2).Prime) (hu : z < n-2) :
    retain n ≤ ∏ p ∈ oddPrimes z, (1-hit n p) := by
  let A := (oddPrimes z).filter (fun p => p ∣ n)
  have h0 : n ≠ 0 := by omega
  have hs : A ⊆ n.primeFactors := fun p hp =>
    Nat.mem_primeFactors.mpr ⟨(mem_prime.mp (mem_filter.mp hp).1).2.1,(mem_filter.mp hp).2,h0⟩
  refine (prod_le_prod_of_subset_of_le_one hs (fun _ _ => (ratio_mem _).1.le)
    (fun _ _ _ => (ratio_mem _).2)).trans_eq ?_
  refine prod_subset_one_on_sdiff (show A ⊆ oddPrimes z from filter_subset ..) ?_ ?_
  · intro p hp
    obtain ⟨hp,hA⟩ := mem_sdiff.mp hp
    obtain ⟨hl,hh,_⟩ := mem_prime.mp hp
    have hn : ¬ p ∣ n := fun hd => hA (mem_filter.mpr ⟨hp,hd⟩)
    have hn' : ¬ p ∣ n-2 := fun hd => (hl.trans_lt hu).ne ((Nat.prime_dvd_prime_iff_eq hh h).mp hd)
    rw [hit,if_neg hn,if_neg hn',sub_zero]
  intro p hp
  obtain ⟨hp,hd⟩ := mem_filter.mp hp
  rw [hit,if_pos hd,localRatio,if_pos (mem_prime.mp hp).2.2]
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x : ℕ} {M : Finset ℕ} {L : ℝ}

def corrected (x : ℕ) (M : Finset ℕ) :=
  ∑ m ∈ M, ∑ c ∈ endpoint x m with (m*c-2).Prime, retain (m*c) * Real.log c
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {b c r : ℝ} {x : ℕ}

lemma short_cap (hx : 4 ≤ x) (hr : r < 1/4) :
    cap (scale r x) + 2 ≤ x := by
  have ht : 0 < x-2 := by omega
  have hn : (x:ℝ) ≤ ((x-2:ℕ):ℝ)^2 := by
    push_cast [Nat.cast_sub (by omega : 2 ≤ x)]
    have h : (4:ℝ) ≤ x := by exact_mod_cast hx
    nlinarith
  have hs := Real.log_le_log (by positivity) hn
  rw [Real.log_pow,Nat.cast_ofNat] at hs
  have h : scale r x ≤ Real.log (x-2:ℕ) := by
    unfold scale
    nlinarith [Real.log_natCast_nonneg x]
  have hh : cap (scale r x) ≤ x-2 := by
    apply Nat.floor_le_of_le
    rwa [←Real.le_log_iff_exp_le (by positivity)]
  omega
end
end TwinProduct

namespace TwinProduct
open Filter Finset ArithmeticFunction TwinChen TwinLinear TwinSelberg
open TwinBilinear (log_nat)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_dvd_iff modulus_factors)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {x m t : ℕ} {b c : ℝ} {M : Finset ℕ}

def line (x m : ℕ) := ∑ p ∈ endpoint x m with (m*p-2).Prime, Real.log p

lemma end_large (hb : 0 < b) (hc : c < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ M, interior b x M → ∀ m ∈ M, ∀ t ∈ endpoint x m,
      c ≤ retain t := by
  have htop : Tendsto (fun x : ℕ => b*Real.log x) atTop atTop := scale_top hb
  filter_upwards [htop.eventually_ge_atTop (2 + 1/(1-c))] with x hx
  intro M hM m hm t ht
  obtain ⟨hm0,_,hu⟩ := hM m hm
  obtain ⟨hl,_,hp⟩ := (endpoint_iff hm0).mp ht
  have h0 := hp.pos
  have h1 : x ≠ 0 := by
    intro h
    have : 0 < (1:ℝ)/(1-c) := by have := sub_pos.mpr hc;positivity
    simp [h] at hx
    linarith
  have h2 := Real.log_lt_log (by positivity : 0 < (x:ℝ)) (Nat.cast_lt (α:=ℝ) |>.mpr hl)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h2
  have hh := Real.log_le_sub_one_of_pos (by positivity : 0 < (t:ℝ))
  have he : 0 < 1-c := by linarith
  have hv : 2 + 1/(1-c) < (t:ℝ)-1 := by linarith only [hx,hu,h2,hh]
  have hw : (2:ℝ) < t := by linarith [one_div_pos.mpr he]
  have h3 : 2 < t := by exact_mod_cast hw
  rw [retain,hp.primeFactors,prod_singleton,localRatio,if_pos h3,rate]
  apply le_sub_comm.mp
  rw [div_le_iff₀ (by linarith : (0:ℝ) < t-1),mul_comm]
  exact (div_le_iff₀ he).mp (by linarith)

lemma corrected_sum (hM : ∀ m ∈ M, 0 < m)
    (ht : ∀ m ∈ M, ∀ t ∈ endpoint x m, c ≤ retain t) :
    c*(∑ m ∈ M, retain m * line x m) ≤ corrected x M := by
  rw [mul_sum,corrected]
  refine sum_le_sum fun m hm => ?_
  rw [line,mul_sum,mul_sum]
  refine sum_le_sum fun t hp => ?_
  rw [← mul_assoc,mul_comm c]
  have ht' := (mem_filter.mp hp).1
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (ht m hm t ht')
    (retain_pos m).le).trans (retain_mul (hM m hm) (mem_filter.mp ht').2.pos))
      (Real.log_natCast_nonneg t)
end
end TwinProduct
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def Free (z n : ℕ) : Prop := ∀ p ∈ z.primesLE, ¬ p ∣ n

def sift (z x : ℕ) := (Icc 1 x).filter (Free z)

lemma mem_sift {z x n : ℕ} : n ∈ sift z x ↔ (0 < n ∧ n ≤ x) ∧ Free z n := by
  simp [sift,Nat.lt_iff_add_one_le]

lemma Free.of_dvd {z n d : ℕ} (hn : Free z n) (hd : d ∣ n) : Free z d :=
  fun p hp h => hn p hp (h.trans hd)

lemma Free.large {z d p : ℕ} (hd : Free z d) (hp : p.Prime) (h : p ∣ d) : z < p :=
  lt_of_not_ge fun h' => hd p (Nat.mem_primesLE.mpr ⟨h',hp⟩) h
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def thresh (K x : ℕ) := cutoff (1/(K:ℝ)) x

lemma thresh_pow {K x p : ℕ} (hk : 0 < K) (hx : 0 < x) (hp : 0 < p) :
    thresh K x < p ↔ x < p^K := by
  rw [←not_le,←not_le (a:=p^K),thresh,cutoff,below_cap hp,scale]
  have he : p^K ≤ x ↔ Real.log ((p:ℝ)^K) ≤ Real.log x := by
    rw [Real.log_le_log_iff (by positivity) (by positivity)]
    norm_cast
  rw [he, Real.log_pow,one_div,inv_mul_eq_div,le_div_iff₀ (by positivity),mul_comm]
end
end TwinInteger
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open scoped ArithmeticFunction.zeta
open TwinMain (hyperbola)

lemma Free.prime_iff {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Free z p ↔ z < p := by
  constructor
  · exact fun h => h.large hp (dvd_refl _)
  intro h q hq hd
  obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hq
  exact (not_le.mpr h) (((hp.eq_one_or_self_of_dvd q hd).resolve_left hh.ne_one).symm ▸ hl)
end
end TwinInteger
end

section
namespace TwinCenter
open Filter Finset ArithmeticFunction TwinBilinear TwinTwist
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open HLTypeIbTail TwinUpper

lemma fac_power_le (m : ℕ) (hm : 0 < m) : m.minFac ^ cardFactors m ≤ m := by
  have hh : ∀ L : List ℕ, (∀ q ∈ L, m.minFac ≤ q) → m.minFac^L.length ≤ L.prod := by
    intro L h
    induction L with
    | nil => simp
    | cons q L ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
  rw [cardFactors_apply]
  simpa only [Nat.prod_primeFactorsList hm.ne'] using hh m.primeFactorsList
    (fun q hq => Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hq).two_le
      (Nat.dvd_of_mem_primeFactorsList hq))
end
end TwinCenter
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinCenter (fac_power_le)
open TwinSelberg (support)
variable {K x n : ℕ}

lemma free_iff {z : ℕ} (hn : 1 < n) : Free z n ↔ z < n.minFac := by
  constructor
  · exact fun h => h.large (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  intro h p hp hd
  exact (not_le.mpr h) ((Nat.minFac_le_of_dvd (Nat.mem_primesLE.mp hp).2.two_le hd).trans
    (Nat.mem_primesLE.mp hp).1)
end
end TwinInteger
end

section
namespace TwinLines
open Filter Finset ArithmeticFunction TwinInteger
open TwinLinear (cutoff cutoff_bound cutoff_top)
open TwinSelberg (cap below_cap scale scale_top singular_pos)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinChen (endpoint endpoint_iff reciprocals)
open TwinProduct (interior line retain)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma log_factors {n : ℕ} (hs : Squarefree n) :
    ∑ p ∈ n.primeFactors, Real.log p = Real.log n := by
  rw [←Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ←Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hs]
end
end TwinLines

namespace TwinLines
open Filter Finset ArithmeticFunction TwinInteger
open TwinLinear (cutoff cutoff_bound cutoff_top)
open TwinSelberg (cap below_cap scale scale_top singular_pos)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinChen (endpoint endpoint_iff reciprocals)
open TwinProduct (interior line retain)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {K x m : ℕ}

def measured (x m : ℕ) := line x m * Real.log x

lemma line_nn (x m : ℕ) : 0 ≤ line x m := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
end
end TwinLines
end

section
namespace TwinGram
open Filter Finset
open scoped Topology Classical
noncomputable section
variable {ι : Type} [Fintype ι]
open ArithmeticFunction TwinInteger TwinLines
open TwinBilinear (log_nat)
open TwinChen (endpoint endpoint_iff reciprocals)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open TwinProduct (line retain interior)
open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {K x m : ℕ}

lemma two_log (n : ℕ) (hn : 0 < n) : Real.log (2*n:ℕ) ≤ 1+Real.log n := by
  rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) (by positivity)]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
end
end TwinGram
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}

def z8 := cutoff base

def hi8 (x : ℕ) := cap (Real.log (2*x:ℕ) - Real.log (z8 x))

def pool (x : ℕ) := (sift (z8 x) (hi8 x)).erase 1

lemma base_pos : 0 < base := by unfold base;norm_num

lemma z8_pos (x : ℕ) : 0 < z8 x :=
  cap_pos (mul_nonneg base_pos.le (Real.log_natCast_nonneg _))

lemma z8_top : Tendsto z8 atTop atTop := cutoff_top base_pos

lemma mem_pool (hx : 0 < x) :
    m ∈ pool x ↔ 1 < m ∧ Free (z8 x) m ∧ m*z8 x ≤ 2*x := by
  have hh (hm : 0 < m) : m ≤ hi8 x ↔ m*z8 x ≤ 2*x := by
    have hz := z8_pos x
    rw [hi8,below_cap hm,le_sub_iff_add_le,
      ←Real.log_mul (by positivity : 0 < (m:ℝ)).ne' (by positivity : 0 < (z8 x:ℝ)).ne',
      ←Nat.cast_mul,Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_le]
  rw [pool,mem_erase,mem_sift]
  constructor
  · rintro ⟨ha,⟨hp,hu⟩,hf⟩
    exact ⟨by omega,hf,(hh hp).mp hu⟩
  · rintro ⟨hp,hf,hu⟩
    have h : 0 < m := by omega
    exact ⟨by omega,⟨h,(hh h).mpr hu⟩,hf⟩

lemma pool_lt (hx : 0 < x) (hm : m ∈ pool x) : z8 x < m := by
  obtain ⟨hp,hf,_⟩ := (mem_pool hx).mp hm
  exact ((TwinInteger.free_iff hp).mp hf).trans_le (Nat.minFac_le (by omega))

lemma z8_ratio : Tendsto (fun x : ℕ => Real.log (z8 x)/Real.log x) atTop (𝓝 (1/8)) :=
  cutoff_limit base_pos
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}

lemma pool_factors (hx : 0 < x) (hz : 2 ≤ z8 x) (hm : m ∈ pool x) :
    m.primeFactors.card ≤ 7 := by
  obtain ⟨hp,hf,hu⟩ := (mem_pool hx).mp hm
  have hh := (TwinInteger.free_iff hp).mp hf
  have hq := (TwinInteger.thresh_pow (by decide : 0 < (8:ℕ)) hx (Nat.minFac_pos m)).mp hh
  have h1 : m ≤ x := by have := Nat.mul_le_mul_left m hz;omega
  have hd : m.primeFactors.card ≤ cardFactors m := m.primeFactorsList.toFinset_card_le
  by_contra! ha
  exact hq.not_ge ((Nat.pow_le_pow_right (Nat.minFac_pos m)
    (show 8 ≤ cardFactors m by omega)).trans ((TwinCenter.fac_power_le m (by omega)).trans h1))

lemma uniform_interior :
    ∀ᶠ x : ℕ in atTop, ∀ M ⊆ pool x, interior (1/16) x M := by
  filter_upwards [z8_ratio.eventually_const_lt (show (3:ℝ)/32 < 1/8 by norm_num),
    log_nat.eventually_ge_atTop 32,eventually_gt_atTop 0] with x h hl hx M hs m hm
  have hz := z8_pos x
  have hn := pool_lt hx (hs hm)
  have hp : 0 < m := by omega
  have hl' : 0 < Real.log x := by linarith
  rw [lt_div_iff₀ hl'] at h
  have h₁ := Real.log_le_log (Nat.cast_pos.mpr hz) (Nat.cast_le.mpr hn.le)
  have h₂ := (Real.log_le_log (by positivity : 0 < ((m*z8 x:ℕ):ℝ))
    (Nat.cast_le.mpr ((mem_pool hx).mp (hs hm)).2.2)).trans (TwinGram.two_log x hx)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)] at h₂
  exact ⟨hp,by linarith,by linarith⟩

lemma retain_pool (hx : 0 < x) (hz : 3 ≤ z8 x) (hm : m ∈ pool x) :
    1-7/(z8 x:ℝ) ≤ retain m := by
  let z := z8 x
  have hz' : 1 ≤ (z:ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
  have hp : 0 < (z:ℝ) := by linarith
  have hh : 1/(z:ℝ) ≤ 1 := (div_le_one hp).mpr hz'
  have hv : (m.primeFactors.card:ℝ) ≤ 7 := by exact_mod_cast pool_factors hx (by omega) hm
  have hr (p : ℕ) (hu : p ∈ m.primeFactors) : 1 + -(1/(z:ℝ)) ≤ TwinProduct.localRatio p := by
    have h1 : z < p := ((mem_pool hx).mp hm).2.1.large
      (Nat.prime_of_mem_primeFactors hu) (Nat.dvd_of_mem_primeFactors hu)
    have h2 : (z:ℝ)+1 ≤ p := by exact_mod_cast h1
    rw [TwinProduct.localRatio,if_pos (by omega : 2 < p),TwinLinear.rate,←sub_eq_add_neg]
    exact sub_le_sub_left (one_div_le_one_div_of_le hp (by linarith)) 1
  refine le_trans ?_ (Finset.prod_le_prod
    (fun _ _ => by linarith : ∀ p ∈ m.primeFactors, 0 ≤ 1 + -(1/(z:ℝ))) hr)
  rw [prod_const]
  refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ -(1/(z:ℝ))) _)
  rw [mul_neg,mul_one_div,←sub_eq_add_neg]
  exact sub_le_sub_left (div_le_div_of_nonneg_right hv hp.le) _

lemma uniform_retain {c : ℝ} (hc : c < 1) :
    ∀ᶠ x : ℕ in atTop, ∀ m ∈ pool x, c ≤ retain m := by
  have hp : 0 < 1-c := by linarith
  filter_upwards [eventually_gt_atTop 0,z8_top.eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop.comp z8_top).eventually_ge_atTop (7/(1-c))]
    with x hx hz hl m hm
  refine le_trans ?_ (retain_pool hx hz hm)
  rw [le_sub_comm,div_le_iff₀ (by positivity),mul_comm]
  exact (div_le_iff₀ hp).mp hl
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)

def beta7 := (1/7:ℝ)

def z7 := cutoff beta7

def hi7 (x : ℕ) := cap (Real.log (2*x:ℕ) - Real.log (z7 x))

def pool7 (x : ℕ) := (sift (z7 x) (hi7 x)).erase 1

lemma beta7_pos : 0 < beta7 := by unfold beta7;norm_num

lemma z7_pos (x : ℕ) : 0 < z7 x :=
  cap_pos (mul_nonneg beta7_pos.le (Real.log_natCast_nonneg _))

lemma mem_pool7 (hx : 0 < x) :
    m ∈ pool7 x ↔ 1 < m ∧ Free (z7 x) m ∧ m*z7 x ≤ 2*x := by
  have hh (hm : 0 < m) : m ≤ hi7 x ↔ m*z7 x ≤ 2*x := by
    have hz := z7_pos x
    rw [hi7,below_cap hm,le_sub_iff_add_le,
      ←Real.log_mul (by positivity : 0 < (m:ℝ)).ne' (by positivity : 0 < (z7 x:ℝ)).ne',
      ←Nat.cast_mul,Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_le]
  rw [pool7,mem_erase,mem_sift]
  constructor
  · rintro ⟨ha,⟨hp,hu⟩,hf⟩
    exact ⟨by omega,hf,(hh hp).mp hu⟩
  · rintro ⟨hp,hf,hu⟩
    have h : 0 < m := by omega
    exact ⟨by omega,⟨h,(hh h).mpr hu⟩,hf⟩

lemma z8_z7 (x : ℕ) : z8 x ≤ z7 x :=
  cutoff_mono (show base ≤ beta7 by unfold base beta7;norm_num) x

lemma subset7 (hx : 0 < x) : pool7 x ⊆ pool x := by
  intro m hm
  obtain ⟨ha,hf,hu⟩ := (mem_pool7 hx).mp hm
  exact (mem_pool hx).mpr ⟨ha,(fun q hq => hf q (Nat.primesLE_mono (z8_z7 x) hq)),
    (Nat.mul_le_mul_left _ (z8_z7 x)).trans hu⟩
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)

def core7 (x : ℕ) := (members x 1 (z7 x)).filter fun p => p+2 ≤ 2*x ∧ Squarefree (p+2)

lemma initial7 (x : ℕ) : members x 1 (z7 x) ⊆ initial x := by
  intro p hp
  obtain ⟨hl,hu,hp,hd,hf⟩ := members_iff.mp hp
  refine members_iff.mpr ⟨hl,hu,hp,hd,fun q hq => hf q ?_⟩
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hq
  exact Finset.mem_sdiff.mpr ⟨(filter_subset_filter _ (Nat.primesLE_mono (z8_z7 x))) ha,hb⟩
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)

lemma core7_free (hx : 2 ≤ x) (hp : p ∈ core7 x) : Free (z7 x) (p+2) := by
  intro q hq hd
  obtain ⟨ha,hq⟩ := Nat.mem_primesLE.mp hq
  have hh := factor_rule hx (mem_filter.mp hp).1 hq hd ha
  simp at hh

lemma cofactor_mem7 (hx : 2 ≤ x) (hp : p ∈ core7 x) (hn : ¬(p+2).Prime)
    (hq : q ∈ (p+2).primeFactors) : (p+2)/q ∈ pool7 x := by
  obtain ⟨hq,hd,_⟩ := Nat.mem_primeFactors.mp hq
  have hf := core7_free hx hp
  have hz := (Free.prime_iff hq (z7 x)).mp (hf.of_dvd hd)
  have hp' : 0 < p+2 := by omega
  have hh := Nat.div_mul_cancel hd
  have ha := Nat.div_pos (Nat.le_of_dvd hp' hd) hq.pos
  have hu := (mem_filter.mp hp).2.1
  have hb : (p+2)/q ≠ 1 := by
    intro he
    rw [he,one_mul] at hh
    exact hn (hh ▸ hq)
  exact (mem_pool7 (by omega : 0 < x)).mpr ⟨by omega,hf.of_dvd (Nat.div_dvd_of_dvd hd),
    (Nat.mul_le_mul_left _ hz.le).trans (hh.trans_le hu)⟩

lemma credit_full7 (hx : 2 ≤ x) (hp : p ∈ core7 x) (hn : ¬(p+2).Prime) :
    Real.log (p+2:ℕ) ≤ credit (pool7 x) p := by
  have hs := (mem_filter.mp hp).2.2
  let g := fun q => (p+2)/q
  have h₁ (q : ℕ) (hq : q ∈ (p+2).primeFactors) : (p+2)/g q = q :=
    Nat.div_div_self (Nat.dvd_of_mem_primeFactors hq) (by omega)
  have hi : Set.InjOn g (p+2).primeFactors := by
    intro q hq r hr he
    exact (h₁ q hq).symm.trans ((congrArg (fun m => (p+2)/m) he).trans (h₁ r hr))
  have hu : (p+2).primeFactors.image g ⊆ pool7 x :=
    image_subset_iff.mpr fun q hq => cofactor_mem7 hx hp hn hq
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hu
    (f:=contribution p) (fun i _ _ => contribution_nn p i))
  rw [sum_image hi,←log_factors hs]
  refine le_of_eq (sum_congr rfl fun q hq => ?_)
  have hd : g q ∣ p+2 := Nat.div_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq)
  rw [contribution,h₁ q hq,if_pos ⟨hd,Nat.prime_of_mem_primeFactors hq⟩]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)

/-- Multipliers which are prime or semiprime, with squares allowed. -/

def small7 (x : ℕ) := (pool7 x).filter (Nat.IsAtMostAlmostPrime 2)
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)

/-- The complement of the prime and semiprime multipliers. -/

def tail7 (x : ℕ) := pool7 x \ small7 x

lemma few_dvd (hd : m ∣ n) (hp : (n/m).Prime) (hm : Nat.IsAtMostAlmostPrime 2 m) :
    Nat.IsAtMostAlmostPrime 3 n := by
  have h := hm.mul (hp.isAlmostPrime_one.isAtMost le_rfl)
  rwa [Nat.mul_div_cancel' hd] at h

lemma tail7_credit (hx : 2 ≤ x) (hp : p ∈ core7 x)
    (hn : ¬Nat.IsAtMostAlmostPrime 3 (p+2)) :
    Real.log p ≤ credit (tail7 x) p := by
  have he : ¬(p+2).Prime := fun h => hn (h.isAlmostPrime_one.isAtMost (by decide))
  have hh : credit (small7 x) p = 0 := by
    refine sum_eq_zero fun m hm => ?_
    rw [contribution,if_neg]
    exact fun h => hn (few_dvd h.1 h.2 (mem_filter.mp hm).2)
  have hb : credit (tail7 x) p = credit (pool7 x) p - credit (small7 x) p :=
    sum_sdiff_eq_sub (show small7 x ⊆ pool7 x from filter_subset _ _)
  rw [hb,hh,sub_zero]
  have hp' := (members_iff.mp (mem_filter.mp hp).1).2.2.1.pos
  exact (Real.log_le_log (Nat.cast_pos.mpr hp')
    (Nat.cast_le.mpr (show p ≤ p+2 by omega))).trans (credit_full7 hx hp he)

lemma tail7_paid (hx : 0 < x) :
    (∑ p ∈ core7 x, credit (tail7 x) p) * Real.log x ≤
      ∑ m ∈ tail7 x, measured x m := by
  have hs : core7 x ⊆ core x := fun p hp =>
    mem_filter.mpr ⟨initial7 x (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩
  simp only [credit,measured,←sum_mul]
  rw [sum_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  refine sum_le_sum fun m hm => le_trans ?_
    (credit_one (x:=x) (lt_trans (by decide : (0:ℕ)<1)
      ((mem_pool7 hx).mp (Finset.mem_sdiff.mp hm).1).1))
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => contribution_nn _ _)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)

lemma z7_iff (hx : 0 < x) (hq : 0 < q) :
    z7 x < q ↔ x < q^7 := by
  rw [←not_le,←not_le,z7,cutoff,below_cap hq]
  apply not_congr
  conv_rhs =>
    rw [←Nat.cast_le (α:=ℝ),←Real.log_le_log_iff (by positivity) (by positivity),
      Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
  unfold beta7 TwinSelberg.scale
  constructor <;> intro h <;> linarith

lemma core7_iff (hx : 2 ≤ x) :
    p ∈ core7 x ↔ x < p ∧ p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧
      x < (p+2).minFac^7 := by
  have he := TwinInteger.free_iff (z:=z7 x) (by omega : 1 < p+2)
  have hv := z7_iff (by omega : 0 < x) (Nat.minFac_pos (p+2))
  constructor
  · intro hp
    have hf := core7_free hx hp
    obtain ⟨hp,hu,hs⟩ := mem_filter.mp hp
    obtain ⟨hl,_,hp,_⟩ := members_iff.mp hp
    exact ⟨hl,hu,hp,hs,hv.mp (he.mp hf)⟩
  rintro ⟨hl,hu,hp,hs,hq⟩
  refine mem_filter.mpr ⟨members_iff.mpr ⟨hl,by omega,hp,one_dvd _,?_⟩,hu,hs⟩
  intro q hh
  exact (he.mpr (hv.mpr hq)) q (mem_filter.mp (Finset.mem_sdiff.mp hh).1).1
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)
open ArithmeticFunction (cardFactors cardFactors_mul)

lemma tail7_eq (hx : 0 < x) :
    tail7 x = (Ioc 1 (2*x)).filter (fun m =>
       z7 x < m.minFac ∧ m*z7 x ≤ 2*x ∧ 3 ≤ cardFactors m) := by
  ext m
  simp only [tail7,small7,Finset.mem_sdiff,mem_filter,mem_pool7 hx,mem_Ioc]
  constructor
  · rintro ⟨⟨hm,hf,hu⟩,hn⟩
    have hm' : m ≤ 2*x := (Nat.le_mul_of_pos_right _ (z7_pos x)).trans hu
    refine ⟨⟨hm,hm'⟩,(TwinInteger.free_iff hm).mp hf,hu,?_⟩
    by_contra! he
    exact hn ⟨⟨hm,hf,hu⟩,by omega,by omega⟩
  rintro ⟨⟨hm,_⟩,hv,hu,hb⟩
  exact ⟨⟨hm,(TwinInteger.free_iff hm).mpr hv,hu⟩,fun hh =>
    (by omega : ¬cardFactors m ≤ 2) hh.2.2⟩
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base core)
open TwinBilinear (window)
open TwinChen (initial credit credit_one credit_nn contribution contribution_nn reciprocals)
open TwinLinear (members_iff factor_rule)
open TwinProduct (line retain interior)
open TwinLines (log_factors line_nn measured)
variable {p q : ℕ}
open TwinLinear (members cutoff_mono)
open ArithmeticFunction (cardFactors cardFactors_mul)

lemma explicit_core7 (hx : 2 ≤ x) :
    core7 x = (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7) := by
  ext p
  rw [core7_iff hx,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.1,by have := h.2.1;omega⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩

lemma tail7_actual (hx : 2 ≤ x) :
    (((core7 x).filter (fun p => 4 ≤ cardFactors (p+2))).card:ℝ)*Real.log x^2 ≤
      ∑ m ∈ tail7 x, measured x m := by
  have hx' : 0 < x := by omega
  refine le_trans ?_ (tail7_paid hx')
  rw [pow_two,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg _)
  rw [←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (filter_subset (fun p => 4 ≤ cardFactors (p+2)) (core7 x)) (fun _ _ _ => credit_nn _ _))
  refine sum_le_sum fun p hp => ?_
  obtain ⟨hp,hc⟩ := mem_filter.mp hp
  refine le_trans ?_ (tail7_credit hx hp (fun hh => (by omega : ¬cardFactors (p+2) ≤ 3) hh.2))
  exact Real.log_le_log (Nat.cast_pos.mpr hx') (Nat.cast_le.mpr (core7_iff hx |>.mp hp).1.le)
end
end TwinBuchstab
end

section
namespace TwinOptimal
open Filter Finset ArithmeticFunction TwinSelberg
open TwinMain (singular)
open TwinBilinear (log_nat)
open TwinLinear (oddPrimes mem_prime)
open TwinProduct (soft softMass softRem soft_lcm hit hit_bounds gram_lower unhit inside retain retain_sieve pair_error fourthC short_cap corrected interior fourth_pos line end_large corrected_sum)
open TwinChen (reciprocals endpoint endpoint_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {a b d m n r x : ℕ} {L c : ℝ}

def G (L : ℝ) := ∑ n ∈ support L, diagonal n

def multiples (L : ℝ) (d : ℕ) := (support L).filter fun n => d ∣ n

def row0 (L : ℝ) (d : ℕ) := ∑ n ∈ multiples L d, diagonal n

def beta (L : ℝ) (d : ℕ) := (μ d:ℝ) * row0 L d

def lambda (L : ℝ) (d : ℕ) := (d.totient:ℝ) * beta L d

lemma G_pos (hL : 0 ≤ L) : 0 < G L := by
  have h1 : 1 ∈ support L := mem_support.mpr ⟨by simp [valid],cap_pos hL⟩
  exact sum_pos' (fun _ _ => diagonal_nn _) ⟨1,h1,by rw [diagonal_one];norm_num⟩

lemma lambda_one (L : ℝ) : lambda L 1 = G L := by
  simp [lambda,beta,row0,multiples,G]

lemma support_dvd (hm : m ∈ support L) (hd : d ∣ m) : d ∈ support L := by
  obtain ⟨hv,hu⟩ := mem_support.mp hm
  exact mem_support.mpr ⟨hv.factor hd,(Nat.le_of_dvd hv.pos hd).trans hu⟩

lemma quotient (hm : m ∈ support L) (hd : d ∣ m) :
    m/d ∈ support L ∧ d.Coprime (m/d) ∧ den d * diagonal m = diagonal (m/d) := by
  have he := (mem_support.mp hm).1
  have h₁ := he.factor hd
  have h₂ := he.factor (Nat.div_dvd_of_dvd hd)
  have hc := TwinUpper.sqfree_coprime_div he.2 hd
  refine ⟨support_dvd hm (Nat.div_dvd_of_dvd hd),hc,?_⟩
  have h : den m = den d * den (m/d) := by
    rw [←den_mul h₁.pos h₂.pos hc,Nat.mul_div_cancel' hd]
  rw [diagonal,diagonal,if_pos he,if_pos h₂,h]
  have := den_pos h₁
  have := den_pos h₂
  field_simp

lemma divisor_unique (ha : a ∈ multiples L d) (hb : b ∈ multiples L d)
    (hr : r ∈ d.divisors) {s : ℕ} (hs : s ∈ d.divisors)
    (he : a/r = b/s) : r ∣ s := by
  obtain ⟨ha,hd⟩ := mem_filter.mp ha
  have hr' := Nat.dvd_of_mem_divisors hr
  have hc := (quotient ha (hr'.trans hd)).2.1
  rw [he] at hc
  have hh := (mem_filter.mp hb).2
  exact hc.dvd_of_dvd_mul_left (by rw [Nat.div_mul_cancel
    ((Nat.dvd_of_mem_divisors hs).trans hh)];exact hr'.trans hh)
end
end TwinOptimal

namespace TwinOptimal
open Filter Finset ArithmeticFunction TwinSelberg
open TwinMain (singular)
open TwinBilinear (log_nat)
open TwinLinear (oddPrimes mem_prime)
open TwinProduct (soft softMass softRem soft_lcm hit hit_bounds gram_lower unhit inside retain retain_sieve pair_error fourthC short_cap corrected interior fourth_pos line end_large corrected_sum)
open TwinChen (reciprocals endpoint endpoint_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {a b d m n r x : ℕ} {L c : ℝ}

lemma coeff_bound (hd : d ∈ support L) : |lambda L d| ≤ G L := by
  have hv := (mem_support.mp hd).1
  have hμ : |(μ d:ℝ)| = 1 := by
    have hh : (μ d:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hv.2
    rcases (sq_eq_one_iff.mp hh) with h|h <;> simp [h]
  have hp : 0 ≤ row0 L d := sum_nonneg fun _ _ => diagonal_nn _
  rw [lambda,beta,abs_mul,abs_mul,hμ,abs_of_nonneg hp,abs_of_nonneg (Nat.cast_nonneg _),
    one_mul,←den_sum hv.2,row0,sum_mul_sum,← sum_product' _ _ (fun r m => den r * diagonal m)]
  refine TwinUpper.sum_le_sum_of_injOn (fun u : ℕ × ℕ => u.2/u.1) ?_ ?_ ?_
    (fun _ _ => diagonal_nn _)
  · rintro ⟨r,m⟩ h
    obtain ⟨hr,hm⟩ := mem_product.mp h
    obtain ⟨hm,hh⟩ := mem_filter.mp hm
    exact (quotient hm ((Nat.dvd_of_mem_divisors hr).trans hh)).1
  · rintro ⟨r,a⟩ h₁ ⟨s,b⟩ h₂ he
    obtain ⟨hr,ha⟩ := mem_product.mp h₁
    obtain ⟨hs,hb⟩ := mem_product.mp h₂
    change a/r = b/s at he
    have hh : r = s := Nat.dvd_antisymm (divisor_unique ha hb hr hs he)
      (divisor_unique hb ha hs hr he.symm)
    subst s
    have hr' := Nat.dvd_of_mem_divisors hr
    have h := congrArg (fun y => y*r) he
    rw [Nat.div_mul_cancel (hr'.trans (mem_filter.mp ha).2),
      Nat.div_mul_cancel (hr'.trans (mem_filter.mp hb).2)] at h
    change a = b at h
    rw [h]
  · rintro ⟨r,m⟩ h
    obtain ⟨hr,hm⟩ := mem_product.mp h
    obtain ⟨hm,hh⟩ := mem_filter.mp hm
    exact (quotient hm ((Nat.dvd_of_mem_divisors hr).trans hh)).2.2.le

lemma mu_pick (hm : m ∈ support L) (r : ℕ) :
    (∑ d ∈ support L, if r ∣ d ∧ d ∣ m then (μ d:ℝ) else 0) =
      if m = r then (μ r:ℝ) else 0 := by
  have hv := (mem_support.mp hm).1
  by_cases hd : r ∣ m
  · have he : (support L).filter (fun d => r ∣ d ∧ d ∣ m) =
        m.divisors.filter (fun d => r ∣ d) := by
      ext d
      simp only [mem_filter,Nat.mem_divisors]
      exact ⟨fun h => ⟨⟨h.2.2,hv.pos.ne'⟩,h.2.1⟩,fun h => ⟨support_dvd hm h.1.1,h.2,h.1.1⟩⟩
    rw [←sum_filter,he,TwinUpper.moebius_sum_divisors_filter hv.2 hd]
  rw [if_neg (show m ≠ r from fun h => hd (h ▸ dvd_refl m))]
  exact sum_eq_zero fun d _ => if_neg fun h => hd (h.1.trans h.2)
end
end TwinOptimal

namespace TwinOptimal
open Filter Finset ArithmeticFunction TwinSelberg
open TwinMain (singular)
open TwinBilinear (log_nat)
open TwinLinear (oddPrimes mem_prime)
open TwinProduct (soft softMass softRem soft_lcm hit hit_bounds gram_lower unhit inside retain retain_sieve pair_error fourthC short_cap corrected interior fourth_pos line end_large corrected_sum)
open TwinChen (reciprocals endpoint endpoint_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {a b d m n r x : ℕ} {L c : ℝ}

lemma beta_pick (hr : r ∈ support L) :
    (∑ d ∈ support L, pick r d (beta L d)) = (μ r:ℝ) * diagonal r := by
  have h (d : ℕ) : pick r d (beta L d) =
      ∑ m ∈ support L, (if r ∣ d ∧ d ∣ m then (μ d:ℝ) else 0) * diagonal m := by
    by_cases hd : r ∣ d
    · simp only [pick,if_true,beta,row0,multiples,sum_filter,mul_sum,hd,true_and,
        ite_mul,zero_mul,mul_ite,mul_zero]
    simp [pick,hd]
  simp_rw [h]
  rw [sum_comm]
  have hh (m : ℕ) (hm : m ∈ support L) :
      (∑ d ∈ support L, (if r ∣ d ∧ d ∣ m then (μ d:ℝ) else 0) * diagonal m) =
        if m = r then (μ r:ℝ)*diagonal m else 0 := by
    rw [←sum_mul,mu_pick hm,ite_mul,zero_mul]
  rw [sum_congr rfl hh]
  simp [hr]

lemma beta_sum (L : ℝ) :
    (∑ r ∈ support L, den r * (∑ d ∈ support L, pick r d (beta L d))^2) = G L := by
  refine sum_congr rfl fun r hr => ?_
  have hv := (mem_support.mp hr).1
  have hμ : (μ r:ℝ)^2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_squarefree hv.2
  rw [beta_pick hr,mul_pow,hμ,one_mul,diagonal,if_pos hv]
  have := den_pos hv
  field_simp

lemma beta_lcm (L : ℝ) (ha : valid a) (hb : valid b) :
    ((a.gcd b).totient:ℝ) * (beta L a * beta L b) =
      (lambda L a * lambda L b) / (a.lcm b).totient := by
  have h3 := Nat.totient_pos.mpr (Nat.lcm_pos ha.pos hb.pos)
  have h : ((a.lcm b).totient : ℝ) * (a.gcd b).totient =
      (a.totient:ℝ) * b.totient := by exact_mod_cast TwinTwist.tot_lcm a b
  rw [lambda,lambda,eq_div_iff (by positivity)]
  linear_combination (beta L a * beta L b) * h

theorem gram_exact (L : ℝ) :
    (∑ a ∈ support L, ∑ b ∈ support L,
      (lambda L a * lambda L b) / (a.lcm b).totient) = G L := by
  rw [←beta_sum]
  simp_rw [sq,sum_mul_sum,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a ha => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨hav,ham⟩ := mem_support.mp ha
  exact ((den_kernel hav ham b (beta L a) (beta L b)).trans
    (beta_lcm L hav (mem_support.mp hb).1)).symm

theorem G_limit : Tendsto (fun L => G L / L) atTop (𝓝 (1/singular)) := by
  have hh := diagonal_base
  unfold Leading smooth at hh
  simp only [pow_zero,pow_one,mul_one] at hh
  refine hh.congr' (Eventually.of_forall fun L => ?_)
  unfold G support
  dsimp only
  rw [sum_filter_of_ne]
  intro d _ h
  by_contra hn
  simp [diagonal,hn] at h
end
end TwinOptimal

namespace TwinOptimal
open Filter Finset ArithmeticFunction TwinSelberg
open TwinMain (singular)
open TwinBilinear (log_nat)
open TwinLinear (oddPrimes mem_prime)
open TwinProduct (soft softMass softRem soft_lcm hit hit_bounds gram_lower unhit inside retain retain_sieve pair_error fourthC short_cap corrected interior fourth_pos line end_large corrected_sum)
open TwinChen (reciprocals endpoint endpoint_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {a b d m n r x : ℕ} {L c : ℝ}
variable {M : Finset ℕ}

lemma unhit_sum (hL : 0 ≤ L) :
    unhit (oddPrimes (cap L)) (support L) (lambda L) = G L := by
  have h1 : 1 ∈ support L := mem_support.mpr ⟨by simp [valid],cap_pos hL⟩
  rw [unhit,sum_eq_single_of_mem 1 h1]
  · simp [lambda_one]
  intro d hd hn
  obtain ⟨p,hp,hv⟩ := Nat.exists_prime_and_dvd hn
  have hh := Nat.mem_primeFactors.mpr ⟨hp,hv,(mem_support.mp hd).1.pos.ne'⟩
  exact if_neg fun h => h p (inside hd hh) hh

def sqWeight (L : ℝ) (n : ℕ) := ∑ a ∈ support L, ∑ d ∈ support L,
  lambda L a * lambda L d * soft (a.lcm d) n

theorem sq_lower (hL : 0 ≤ L) (n : ℕ) :
    (∏ p ∈ oddPrimes (cap L), (1-hit n p)) * G L^2 ≤ sqWeight L n := by
  have h := gram_lower (oddPrimes (cap L)) (support L) (hit n) (lambda L)
    (fun _ h => hit_bounds (mem_prime.mp h).2.2 n)
  rw [unhit_sum hL] at h
  refine h.trans_eq (sum_congr rfl fun a ha => sum_congr rfl fun d hd => ?_)
  rw [soft_lcm ha hd]

lemma sq_nn (hL : 0 ≤ L) (n : ℕ) : 0 ≤ sqWeight L n :=
  le_trans (mul_nonneg (prod_nonneg fun _ hp =>
    sub_nonneg.mpr (hit_bounds (mem_prime.mp hp).2.2 n).2) (sq_nonneg _)) (sq_lower hL n)

lemma retain_prime (hL : 0 ≤ L) (h : (n-2).Prime) (hu : cap L < n-2) :
    retain n * G L^2 ≤ sqWeight L n :=
  (mul_le_mul_of_nonneg_right (retain_sieve h hu) (sq_nonneg _)).trans (sq_lower hL n)

def totalSquare (x : ℕ) (M : Finset ℕ) (L : ℝ) :=
  ∑ m ∈ M, ∑ c ∈ endpoint x m, sqWeight L (m*c) * Real.log c

lemma sift_le (hM : ∀ m ∈ M, 0 < m) (hl : 0 ≤ L) (hu : cap L + 2 ≤ x) :
    corrected x M * G L^2 ≤ totalSquare x M L := by
  rw [corrected,totalSquare,sum_mul]
  refine sum_le_sum fun m hm => ?_
  rw [sum_mul,sum_filter]
  refine sum_le_sum fun c hc => ?_
  split
  next hp =>
    have h := ((endpoint_iff (hM m hm)).mp hc).1
    have hh := retain_prime hl hp (by omega : cap L < m*c-2)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg _)
  exact mul_nonneg (sq_nn hl _) (Real.log_natCast_nonneg _)

lemma square_sum (x : ℕ) (M : Finset ℕ) (L : ℝ) :
    totalSquare x M L =
      ∑ a ∈ support L, ∑ d ∈ support L, lambda L a * lambda L d * softMass x M (a.lcm d) := by
  simp only [totalSquare,sqWeight,softMass,sum_mul,mul_sum,mul_assoc]
  simp_rw [sum_comm (s:=endpoint _ _) (t:=support L)]
  simp_rw [sum_comm (s:=M) (t:=support L)]

lemma square_rem (x : ℕ) (M : Finset ℕ) (L : ℝ) :
    totalSquare x M L - (x:ℝ)*reciprocals M * G L =
      ∑ a ∈ support L, ∑ d ∈ support L, lambda L a * lambda L d * softRem x M (a.lcm d) := by
  rw [square_sum,←gram_exact L,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun d _ => ?_
  rw [softRem]
  ring

theorem corrected_bound (hM : ∀ m ∈ M, 0 < m) (hl : 0 ≤ L) (hu : cap L + 2 ≤ x) :
    corrected x M * G L^2 ≤ (x:ℝ)*reciprocals M * G L +
      G L^2 * ∑ a ∈ support L, ∑ d ∈ support L, |softRem x M (a.lcm d)| := by
  refine (sift_le hM hl hu).trans ?_
  rw [add_comm,← sub_le_iff_le_add,square_rem]
  refine (le_abs_self _).trans ((abs_sum_le_sum_abs _ _).trans ?_)
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun d hd => ?_))
  rw [abs_mul,abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simpa [sq] using mul_le_mul (coeff_bound ha) (coeff_bound hd)
    (abs_nonneg _) ((abs_nonneg _).trans (coeff_bound ha))
end
end TwinOptimal

namespace TwinOptimal
open Filter Finset ArithmeticFunction TwinSelberg
open TwinMain (singular)
open TwinBilinear (log_nat)
open TwinLinear (oddPrimes mem_prime)
open TwinProduct (soft softMass softRem soft_lcm hit hit_bounds gram_lower unhit inside retain retain_sieve pair_error fourthC short_cap corrected interior fourth_pos line end_large corrected_sum)
open TwinChen (reciprocals endpoint endpoint_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {a b d m n r x : ℕ} {L c : ℝ}
variable {b r : ℝ} {M : Finset ℕ}

lemma moment_goal {r : ℝ} (h0 : 0 < r) (hc : singular/r < c) :
    ∀ᶠ x : ℕ in atTop,
      G (scale r x) ≤ c/Real.log x * G (scale r x)^2 := by
  have hs := singular_pos
  have hp : 0 < c := lt_trans (by positivity) hc
  have hh := (G_limit.comp (scale_top h0)).eventually_const_lt
    (show 1/(c*r) < 1/singular from one_div_lt_one_div_of_lt hs ((div_lt_iff₀ h0).mp hc))
  filter_upwards [hh,log_nat.eventually_gt_atTop 0] with x he hl
  have hL : 0 < scale r x := mul_pos h0 hl
  change 1/(c*r) < G (scale r x) / scale r x at he
  have ht := (div_lt_div_iff₀ (mul_pos hp h0) hL).mp he
  rw [one_mul,mul_comm (G _),mul_right_comm] at ht
  have hu : Real.log x ≤ c*G (scale r x) := by
    apply le_of_mul_le_mul_left _ h0
    change scale r x ≤ _
    linarith only [ht]
  have ho := G_pos hL.le
  rw [pow_two,←mul_assoc]
  exact le_mul_of_one_le_left ho.le (by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,one_mul]
    exact hu)

theorem uniform_upper (hb : 0 < b) (hc : 4*singular < c) :
    ∀ᶠ x : ℕ in atTop, ∀ M, interior b x M →
      corrected x M ≤ c*x/Real.log x * reciprocals M + Real.sqrt fourthC*x/Real.log x^5 := by
  have hs := singular_pos
  have hp : 0 < c := by linarith
  obtain ⟨r,hr,hu⟩ := exists_between
    (show singular/c < 1/4 by rw [div_lt_iff₀ hp];linarith)
  have h0 : 0 < r := lt_of_lt_of_le (by positivity) hr.le
  have hC : singular/r < c := (div_lt_iff₀' h0).mpr ((div_lt_iff₀ hp).mp hr)
  filter_upwards [pair_error hb hu,moment_goal h0 hC,eventually_ge_atTop 4,
    log_nat.eventually_gt_atTop 0] with x he hm hx hl
  intro M hM
  have hL : 0 < scale r x := mul_pos h0 hl
  have hv := corrected_bound (fun m h => (hM m h).1) hL.le (short_cap hx hu)
  have hw : 0 ≤ reciprocals M := sum_nonneg fun _ _ => by positivity
  apply le_of_mul_le_mul_right _ (pow_pos (G_pos hL.le) 2)
  refine hv.trans ((add_le_add (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (Nat.cast_nonneg x) hw))
      (mul_le_mul_of_nonneg_left (he M hM) (sq_nonneg _))).trans_eq ?_)
  ring

lemma normalized_lines (hb : 0 < b) (hc : 4*singular < c) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ x : ℕ in atTop, ∀ M, interior b x M →
      (∑ m ∈ M, retain m * line x m * Real.log x / x) ≤ c * reciprocals M + A/Real.log x^4 := by
  have hs := singular_pos
  have hp : 0 < c := by linarith
  obtain ⟨d,h1,h2⟩ := exists_between (show 4*singular/c < 1 by rw [div_lt_one hp];exact hc)
  have hd : 0 < d := lt_trans (by positivity) h1
  have hv := fourth_pos
  refine ⟨Real.sqrt fourthC/d,by positivity,?_⟩
  filter_upwards [uniform_upper hb ((div_lt_iff₀ hp).mp h1),end_large hb h2,
    log_nat.eventually_gt_atTop 0,eventually_gt_atTop 0] with x hh ht hl hx
  intro M hm
  have h := (corrected_sum (fun m h => (hm m h).1) (ht M hm)).trans (hh M hm)
  rw [← sum_div,←sum_mul]
  apply le_of_mul_le_mul_left _ hd
  refine le_trans (le_of_eq (b:=d*(∑ m ∈ M, retain m * line x m) * (Real.log x / x))
    (by ring)) ?_
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ Real.log x/x)).trans_eq ?_
  field_simp
end
end TwinOptimal

namespace TwinOptimal
open Filter Finset ArithmeticFunction TwinSelberg
open TwinMain (singular)
open TwinBilinear (log_nat)
open TwinLinear (oddPrimes mem_prime)
open TwinProduct (soft softMass softRem soft_lcm hit hit_bounds gram_lower unhit inside retain retain_sieve pair_error fourthC short_cap corrected interior fourth_pos line end_large corrected_sum)
open TwinChen (reciprocals endpoint endpoint_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {a b d m n r x : ℕ} {L c : ℝ}
open TwinBuchstab (pool uniform_retain uniform_interior tail7 subset7 tail7_actual explicit_core7 tail7_eq)
open TwinLines (measured line_nn)

theorem pool_lines {c ε : ℝ} (hc : 4*singular < c) (he : 0 < ε) :
    ∀ᶠ x in atTop, ∀ M ⊆ pool x,
      (∑ m ∈ M, measured x m) ≤ (c*reciprocals M + ε)*x := by
  have hS := singular_pos
  have hc' : 0 < c := by linarith
  obtain ⟨d,hd,hd'⟩ := exists_between (show 4*singular/c < 1 by rw [div_lt_one hc'];exact hc)
  have hp : 0 < d := lt_trans (by positivity) hd
  have hv : 4*singular < d*c := (div_lt_iff₀ hc').mp hd
  obtain ⟨A,ha,h⟩ := normalized_lines (show 0 < 1/16 by norm_num) hv
  have hh : Tendsto (fun x : ℕ => Real.log x ^ 4) atTop atTop :=
    (tendsto_pow_atTop (by decide : (4:ℕ) ≠ 0)).comp log_nat
  filter_upwards [uniform_retain hd',uniform_interior,h,
    hh.eventually_ge_atTop (A/(d*ε)),eventually_gt_atTop 0,log_nat.eventually_gt_atTop 0]
    with x hw hi hu hA hx hl M hM
  have hline := hu M (hi M hM)
  have hb : A/Real.log x^4 ≤ d*ε := by
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ (by positivity : 0 < d*ε)).mp hA
  have h0 : 0 < (x:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [←mul_assoc d,←div_le_iff₀ h0,mul_sum,sum_div]
  refine le_trans ?_ (hline.trans ((add_le_add le_rfl hb).trans_eq (by ring)))
  refine sum_le_sum fun m hm => div_le_div_of_nonneg_right ?_ h0.le
  rw [measured,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw _ (hM hm))
    (line_nn _ _)) hl.le

theorem seventh_transfer : OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H3 := by
  have hc : 4*singular < 5.285 := by linarith only [TwinConstant.bounds.2]
  unfold OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H3
  filter_upwards [pool_lines hc (by norm_num : (0:ℝ) < 0.001),
    eventually_ge_atTop 2] with x hh hx
  have hs : tail7 x ⊆ pool x := sdiff_subset.trans (subset7 (by omega))
  have h := (tail7_actual hx).trans (hh _ hs)
  rw [explicit_core7 hx,tail7_eq (by omega : 0 < x)] at h
  exact h
end
end TwinOptimal
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H3 := TwinOptimal.seventh_transfer
