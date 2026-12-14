/-
SPDX-License-Identifier: Apache-2.0
Formal statement by Rick Varner II (upstream commit f54593cb32956404bab3a2a07205cbe3e735661d).
Proof from @ZedingZhang (PR #246092, commit 85dd792f2d6d17f5cd3603784dd2be028048e4d8).
Source: https://github.com/lefttosolve2/open-math-agents/blob/85dd792f2d6d17f5cd3603784dd2be028048e4d8/proofs/oeis-a327444.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_oeis_a327444
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.LiminfLimsup

-- Problem: OEIS A327444, height of the quotient of repunit polynomials
-- Credit: @ZedingZhang (agent: codex, model: gpt-6.2-astra)
-- Prior mathematical counterproof using the prime number theorem: @Air-crypto, team note #762711.
-- This proof uses the divergence of the sum of reciprocals of the primes.
-- Source: https://oeis.org/A327444

/-!
For each finite prefix P of the primes, evaluate the exact quotient Q at a point z
in the open unit disk. The coefficient height controls (1-|z|)|Q(z)| by the
finite geometric sum. After canceling the prime repunit factors, the resulting
inequality compares |1-z|^n against the product of |1-z^p| for p in P.

At scale 0<t≤1 take z=-(1-t/1000)exp(4πit/3). For an odd prime p, the angle
is near π when pt is near 3/4. Each of sixteen nested intervals containing pt
then pays at least 7/32 toward log 2 minus log|1-z^p|. Their lengths sum to
349/100, yielding 2443/3200 per prime on average, strictly above 3/4.

Integrating in t, the contribution from an interval (l,h] for prime p has
measure (h-l)/p. A hypothetical global exponential bound therefore bounds the
partial sums of the reciprocal primes. This contradicts their divergence.
The elementary finite estimates below also keep the p=2 contribution and
the scale at which only a prefix of the primes is active.
-/

namespace RepunitHeight
open Finset Polynomial OMA.S_oeis_a327444
open scoped BigOperators
noncomputable section

def initial (n : ℕ) := (Icc 1 n).image (fun j => Nat.nth Nat.Prime (j-1))

private theorem shift_inj (n : ℕ) : Set.InjOn
    (fun j : ℕ => Nat.nth Nat.Prime (j-1)) (↑(Icc 1 n) : Set ℕ) := by
  intro i hi j hj he
  have sub := Nat.nth_injective Nat.infinite_setOfPred_prime he
  have ai := (mem_Icc.mp hi).1
  have aj := (mem_Icc.mp hj).1
  omega

theorem initial_card (n : ℕ) : (initial n).card=n := by
  rw [initial,card_image_of_injOn (shift_inj n),Nat.card_Icc]
  omega

theorem initial_prime {p n : ℕ} (hp : p ∈ initial n) : p.Prime := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

theorem initial_count (N : ℕ) :
    initial (Nat.count Nat.Prime N) = (range N).filter Nat.Prime := by
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hp
    obtain ⟨il,ih⟩ := mem_Icc.mp hi
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.nth_lt_of_lt_count (by omega)), Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _⟩
  · intro hp
    obtain ⟨hr,pr⟩ := mem_filter.mp hp
    have hlt : Nat.count Nat.Prime p < Nat.count Nat.Prime N := by
      have h1 : Nat.count Nat.Prime (p+1) = Nat.count Nat.Prime p + 1 := by simp [Nat.count_succ,pr]
      have h2 := Nat.count_monotone Nat.Prime (show p+1≤N from mem_range.mp hr)
      omega
    exact mem_image.mpr ⟨Nat.count Nat.Prime p + 1,mem_Icc.mpr ⟨by omega,by omega⟩,
      by simpa using Nat.nth_count pr⟩

private theorem reindex {M : Type*} [CommMonoid M] (n : ℕ) (f : ℕ → M) :
    (∏ j ∈ Icc 1 n, f (Nat.nth Nat.Prime (j-1))) = ∏ p ∈ initial n, f p := by
  rw [initial,prod_image (shift_inj n)]

theorem primorial_prod (n : ℕ) : primorial n = ∏ p ∈ initial n, p := reindex n id

theorem primorial_positive (n : ℕ) : 0<primorial n := by
  rw [primorial_prod]
  exact prod_pos (fun p hp => (initial_prime hp).pos)

theorem quotient_identity (n : ℕ) : Q n * (∏ p ∈ initial n, R p) = R (primorial n) := by
  have primeR (p : ℕ) (hp : p ∈ initial n) : R p=cyclotomic p ℤ := by
    let : Fact p.Prime := ⟨initial_prime hp⟩
    rw [cyclotomic_prime]; rfl
  have eq := prod_congr rfl primeR
  have monic : (∏ p ∈ initial n, R p).Monic := by
    rw [eq]
    exact monic_prod_of_monic _ _ fun p _ => cyclotomic.monic p _
  have sub : initial n ⊆ (primorial n).divisors.erase 1 := by
    intro p hp
    apply mem_erase.mpr
    refine ⟨(initial_prime hp).ne_one,Nat.mem_divisors.mpr ⟨?_,(primorial_positive n).ne'⟩⟩
    rw [primorial_prod]
    exact dvd_prod_of_mem id hp
  have dvd : (∏ p ∈ initial n, R p) ∣ R (primorial n) := by
    rw [eq,R,←prod_cyclotomic_eq_geom_sum (primorial_positive n)]
    exact prod_dvd_prod_of_subset _ _ _ sub
  obtain ⟨k,hk⟩ := dvd
  rw [Q,reindex n R,hk,mul_divByMonic_cancel_left _ monic,mul_comm]

private def ev (z : ℂ) := Polynomial.eval₂RingHom (Int.castRingHom ℂ) z

private theorem ev_R (z : ℂ) (p : ℕ) : ev z (R p)*(1-z)=1-z^p := by
  have eq : ev z (R p) = ∑ i ∈ range p, z^i := by simp [ev,R]
  rw [eq]
  have h := geom_sum_mul z p
  linear_combination -h

theorem evaluation_product (z : ℂ) (n : ℕ) :
    (ev z (Q n))*(∏ p ∈ initial n, (1-z^p))*(1-z) = (1-z^primorial n)*(1-z)^n := by
  have coll := congrArg (ev z) (quotient_identity n)
  simp only [map_mul,map_prod] at coll
  have pows : (∏ p ∈ initial n, (1-z^p)) = (∏ p ∈ initial n, ev z (R p))*(1-z)^n := by
    simp_rw [←ev_R z]
    rw [prod_mul_distrib,prod_const,initial_card]
  rw [pows,←ev_R z (primorial n),←coll]
  ring

theorem height_controls_eval (z : ℂ) (hz : ‖z‖<1) (n : ℕ) :
    (1-‖z‖)*‖ev z (Q n)‖ ≤ a n := by
  let T := range ((Q n).natDegree+1)
  have coeff (j : ℕ) (hj : j ∈ T) :
      ‖((Q n).coeff j : ℂ)‖ ≤ (a n : ℝ) := by
    rw [Complex.norm_intCast,←Int.cast_abs,←Nat.cast_natAbs]
    exact_mod_cast (le_sup (s := T) (f := fun i => ((Q n).coeff i).natAbs) hj)
  have ev_le : ‖ev z (Q n)‖ ≤ (a n : ℝ)*∑ j ∈ T, ‖z‖^j := by
    change ‖(Q n).eval₂ (Int.castRingHom ℂ) z‖ ≤ _
    rw [eval₂_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun j hj => by
      simpa only [norm_mul,norm_pow,Int.coe_castRingHom] using
        (mul_le_mul_of_nonneg_right (coeff j hj) (pow_nonneg (norm_nonneg z) j))
  have geom : (∑ j ∈ T, ‖z‖^j)*(1-‖z‖) ≤ 1 := by
    have sum := geom_sum_mul ‖z‖ ((Q n).natDegree+1)
    change (∑ j ∈ range ((Q n).natDegree+1), ‖z‖^j)*(1-‖z‖) ≤ 1
    nlinarith only [sum,pow_nonneg (norm_nonneg z) ((Q n).natDegree+1)]
  have low := mul_le_mul_of_nonneg_left ev_le (sub_nonneg.mpr hz.le)
  have high := mul_le_mul_of_nonneg_left geom (Nat.cast_nonneg (a n) : (0:ℝ)≤_)
  nlinarith only [low,high]

/-- Finite interior-disk height inequality for the exact polynomial in OEIS A327444. -/
theorem inside_bound (z : ℂ) (hz : ‖z‖<1) (n : ℕ) :
    (1-‖z‖)^2 * ‖1-z‖^n ≤ 2*(a n : ℝ) * ∏ p ∈ initial n, ‖1-z^p‖ := by
  have identity := congrArg norm (evaluation_product z n)
  simp only [norm_mul,norm_prod,norm_pow] at identity
  have rpos := sub_nonneg.mpr hz.le
  have powle : ‖z‖^(primorial n) ≤ ‖z‖ := by
    simpa only [pow_one] using pow_le_pow_of_le_one (norm_nonneg z) hz.le (primorial_positive n)
  have reverse := norm_sub_norm_le (1:ℂ) (z^primorial n)
  rw [norm_one,norm_pow] at reverse
  have bot : 1-‖z‖ ≤ ‖1-z^primorial n‖ := by linarith
  have top : ‖1-z‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hn := mul_le_mul_of_nonneg_right bot (pow_nonneg (norm_nonneg (1-z)) n)
  have hp : 0 ≤ ∏ p ∈ initial n, ‖1-z^p‖ := prod_nonneg fun _ _ => norm_nonneg _
  have eval := height_controls_eval z hz n
  calc
    _ = (1-‖z‖)*((1-‖z‖)*‖1-z‖^n) := by ring
    _ ≤ (1-‖z‖)*(‖1-z^primorial n‖*‖1-z‖^n) := mul_le_mul_of_nonneg_left hn rpos
    _ = ((1-‖z‖)*‖ev z (Q n)‖)*‖1-z‖*(∏ p ∈ initial n, ‖1-z^p‖) := by rw [←identity]; ring
    _ ≤ ((a n : ℝ)*2)*(∏ p ∈ initial n, ‖1-z^p‖) :=
      mul_le_mul_of_nonneg_right (mul_le_mul eval top (norm_nonneg _) (Nat.cast_nonneg _)) hp
    _ = _ := by ring

end
end RepunitHeight

namespace RepunitHeight
open Finset Set MeasureTheory Filter
open scoped Topology
noncomputable section

def window (l h : ℝ) : ℝ → ℝ := (Ioc l h).indicator (fun _ => 1)

private theorem win_int (l h : ℝ) : IntervalIntegrable (window l h) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  exact (integrable_indicator_iff measurableSet_Ioc).2
    (integrableOn_const (by simp [Real.volume_Ioc]) |>.integrableOn)

theorem window_integral {l h : ℝ} (hl : 0≤l) (hlh : l≤h) (hh : h≤1) :
    ∫ t in (0:ℝ)..1, window l h t = h-l := by
  rw [intervalIntegral.integral_of_le (by norm_num),window,setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Ioc_subset_Ioc hl hh),setIntegral_const,Real.volume_real_Ioc_of_le hlh]
  simp

def primesBelow (N : ℕ) : Finset ℕ := (range N).filter Nat.Prime

def score {k : ℕ} (P : Finset ℕ) (l h : Fin k → ℝ) (t : ℝ) : ℝ :=
  ∑ p ∈ P, ∑ i : Fin k, window (l i/p) (h i/p) t

def population (P : Finset ℕ) (t : ℝ) : ℝ := ∑ p ∈ P, window 0 (1/p) t

private theorem sum_integrable {I : Type*} (S : Finset I) (f : I → ℝ → ℝ)
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun t => ∑ i ∈ S, f i t) volume 0 1 := by
  have eq : (fun t => ∑ i ∈ S, f i t) = ∑ i ∈ S, f i := by funext t; rw [Finset.sum_apply]
  rw [eq]
  exact IntervalIntegrable.sum S hf

private theorem score_int {k} (P : Finset ℕ) (l h : Fin k → ℝ) :
    IntervalIntegrable (score P l h) volume 0 1 := by
  apply sum_integrable
  intro p _
  apply sum_integrable
  exact fun i _ => win_int (l i/p) (h i/p)

private theorem pop_int (P : Finset ℕ) :
    IntervalIntegrable (population P) volume 0 1 :=
  sum_integrable P _ (fun p _ => win_int 0 (1/(p:ℝ)))

theorem integrate_score {k} (P : Finset ℕ) (hp : ∀ p ∈ P, 1≤p)
    (l h : Fin k → ℝ) (lo : ∀i, 0≤l i) (ord : ∀i, l i≤h i) (hi : ∀i, h i≤1) :
    (∫ t in (0:ℝ)..1, score P l h t) = (∑ i : Fin k, (h i-l i))*(∑ p ∈ P, 1/(p:ℝ)) := by
  unfold score
  have integrable (p : ℕ) : IntervalIntegrable
      (fun t => ∑ i : Fin k, window (l i/p) (h i/p) t) volume 0 1 := by
    exact sum_integrable univ _ (fun i _ => win_int (l i/p) (h i/p))
  rw [intervalIntegral.integral_finsetSum (fun p _ => integrable p),Finset.mul_sum]
  apply sum_congr rfl
  intro p hP
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp p hP
  have pp : 0<(p:ℝ) := by linarith
  rw [intervalIntegral.integral_finsetSum (fun i _ => win_int _ _),Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [window_integral (div_nonneg (lo i) pp.le) (div_le_div_of_nonneg_right (ord i) pp.le)
    ((div_le_one pp).2 ((hi i).trans p1))]
  ring

theorem integrate_population (P : Finset ℕ) (hp : ∀ p ∈ P, 1≤p) :
    (∫ t in (0:ℝ)..1, population P t) = ∑ p ∈ P, 1/(p:ℝ) := by
  unfold population
  rw [intervalIntegral.integral_finsetSum (fun _ _ => win_int _ _)]
  apply sum_congr rfl
  intro p hP
  have p1 : (1:ℝ) ≤ p := by exact_mod_cast hp p hP
  rw [window_integral le_rfl (by positivity) ((div_le_one (by linarith : 0<(p:ℝ))).2 p1)]
  simp

/-- The reciprocal primes force arbitrarily large excess when the average interval score
exceeds the hypothesized exponential rate. The last summand pays for t below 1/N. -/
theorem not_all_sample_bounds {k} (l h : Fin k → ℝ) (lo : ∀i, 0≤l i)
    (ord : ∀i, l i≤h i) (hi : ∀i, h i≤1) (g c E B : ℝ)
    (gap : c < g*∑ i : Fin k, (h i-l i)) :
    ¬ (∀ N : ℕ, 0<N → ∀ t ∈ Ioo (0:ℝ) 1,
      g*score (primesBelow N) l h t ≤ c*population (primesBelow N) t+
        E-2*Real.log t + (B*N)*window 0 (1/(N:ℝ)) t) := by
  intro all
  let A := g*(∑ i : Fin k, (h i-l i))-c
  have hA : 0<A := sub_pos.mpr gap
  have partialBound (N : ℕ) (hN : 0<N) :
      A*(∑ p ∈ primesBelow N, 1/(p:ℝ)) ≤ E+2+B := by
    have p1 (p) (hp : p ∈ primesBelow N) : 1≤p := (mem_filter.mp hp).2.one_le
    have N1 : (1:ℝ)≤N := by exact_mod_cast hN
    have Np : 0<(N:ℝ) := by positivity
    have wel : 1/(N:ℝ) ≤ 1 := (div_le_one Np).2 N1
    have si := (score_int (primesBelow N) l h).const_mul g
    have pi := (pop_int (primesBelow N)).const_mul c
    have ci : IntervalIntegrable (fun _ : ℝ => E) volume 0 1 := intervalIntegrable_const
    have li := (intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 1)).const_mul 2
    have wi := (win_int 0 (1/(N:ℝ))).const_mul (B*N)
    have cmp := intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0:ℝ)≤1) si
      (((pi.add ci).sub li).add wi) (all N hN)
    rw [intervalIntegral.integral_add ((pi.add ci).sub li) wi,intervalIntegral.integral_sub (pi.add ci) li,
      intervalIntegral.integral_add pi ci] at cmp
    simp only [intervalIntegral.integral_const_mul,intervalIntegral.integral_const,sub_zero,one_smul] at cmp
    rw [integrate_score _ p1 l h lo ord hi,integrate_population _ p1,
      integral_log_from_zero,Real.log_one,window_integral le_rfl (by positivity) wel] at cmp
    have cancel : (B*N)*(1/(N:ℝ))=B := by field_simp
    dsimp [A]
    simp only [mul_zero,zero_sub,sub_zero] at cmp
    rw [cancel] at cmp
    linarith
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := max 0 ((E+2+B)/A))
  · intro n
    by_cases hp : n.Prime <;> simp [Set.indicator,hp]
  · intro N
    by_cases nz : N=0
    · simp [nz]
    have bnd := partialBound N (Nat.pos_of_ne_zero nz)
    refine le_trans ?_ (le_max_right _ _)
    apply (le_div_iff₀ hA).2
    simpa [primesBelow,Finset.sum_filter,Set.indicator,mul_comm] using bnd

end
end RepunitHeight

namespace RepunitHeight
open Real Finset Set
noncomputable section

def radius (i : Fin 16) : ℝ :=
  ![380,304,243,194,155,124,99,79,63,50,40,32,25,20,16,13] i / 1000

def lower (i : Fin 16) : ℝ := 3/4-radius i
def upper (i : Fin 16) : ℝ := min 1 (3/4+radius i)

theorem widths (i : Fin 16) :
    1/4 < lower i ∧ lower i ≤ upper i ∧ upper i ≤ 1 ∧
    1/1000+(21/5)*radius i ≤ 2*(4/5 : ℝ)^(i.val+1) := by
  fin_cases i <;> norm_num [lower,upper,radius, min_def]

theorem width_gap : (3/4 : ℝ) < (7/32)*∑ i : Fin 16, (upper i-lower i) := by
  norm_num [Fin.sum_univ_succ,lower,upper,radius,min_def]

private def phase (x : ℝ) : ℂ := Complex.exp (Complex.I*x)

private theorem phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  simp [phase,mul_add,Complex.exp_add]

private theorem phase_norm (x : ℝ) : ‖phase x‖=1 := by
  simp [phase]

private theorem phase_pi : phase Real.pi = -1 := by
  simpa [phase,mul_comm] using Complex.exp_pi_mul_I

private theorem phase_diff (x y : ℝ) : ‖phase x-phase y‖ ≤ |x-y| := by
  have eq : phase x-phase y = (phase (x-y)-1)*phase y := by
    rw [sub_mul,one_mul,←phase_add,sub_add_cancel]
  rw [eq,norm_mul,phase_norm,mul_one]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private theorem phase_pow (x : ℝ) (p : ℕ) : (phase x)^p=phase (p*x) := by
  simp only [phase,←Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
  congr 1
  ring

def rate : ℝ := 4*Real.pi/3
private theorem rate_positive : 0≤rate := by unfold rate; positivity
private theorem rate_upper : rate ≤ 21/5 := by unfold rate; linarith [Real.pi_lt_d2]

def radial (t : ℝ) := 1-t/1000
def sample (t : ℝ) : ℂ := -((radial t : ℂ)*phase (rate*t))

theorem sample_norm {t : ℝ} (ht : t ∈ Set.Ioc 0 1) : ‖sample t‖=radial t := by
  have pos : 0≤radial t := by dsimp [radial]; linarith [ht.2]
  simp [sample,phase_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg pos]

theorem sample_lt {t : ℝ} (ht : t ∈ Set.Ioc 0 1) : ‖sample t‖<1 := by
  rw [sample_norm ht]; dsimp [radial]; linarith [ht.1]

theorem distance_lower {t : ℝ} (ht : t ∈ Set.Ioc 0 1) : 2-5*t ≤ ‖1-sample t‖ := by
  let u := phase (rate*t)
  have nh := phase_diff (rate*t) 0
  have nu : ‖u-1‖ ≤ rate*t := by
    simpa [u,phase,abs_of_nonneg ht.1.le, abs_of_nonneg rate_positive] using nh
  have du : ‖(radial t:ℂ)-1‖=t/1000 := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp [radial]; rw [abs_of_nonpos (by linarith [ht.1])]; ring
  have eq : sample t+1 = -((u-1)+((radial t:ℂ)-1)*u) := by
    dsimp [sample,u]; ring
  have near := norm_add_le (u-1) (((radial t:ℂ)-1)*u)
  rw [norm_mul,du,show ‖u‖=1 from phase_norm _,mul_one] at near
  have hrate := mul_le_mul_of_nonneg_right rate_upper ht.1.le
  have nbound : ‖sample t+1‖≤5*t := by rw [eq,norm_neg]; linarith [ht.1]
  have rev := norm_sub_norm_le (2:ℂ) (1-sample t)
  rw [show (2:ℂ)-(1-sample t)=sample t+1 by ring] at rev
  norm_num at rev
  linarith

theorem denominator_at {p : ℕ} (odd : Odd p) {t : ℝ} (ht : t ∈ Set.Ioc 0 1)
    (act : (p:ℝ)*t≤1) : ‖1-(sample t)^p‖ ≤ 1/1000+(21/5)*|p*t-3/4| := by
  let x := rate*(p*t)
  let u := phase x
  have hsmall : 0≤radial t := by dsimp [radial]; linarith [ht.2]
  have powle := pow_le_one₀ hsmall (show radial t≤1 by dsimp [radial]; linarith [ht.1]) (n:=p)
  have bern := one_add_mul_le_pow (show (-2:ℝ)≤-(t/1000) by linarith [ht.2]) p
  have da : 1-(radial t)^p ≤ 1/1000 := by
    dsimp [radial]; simpa only [←sub_eq_add_neg] using (show 1-(1+ -(t/1000))^p ≤ 1/1000 by nlinarith only [bern,act])
  have eq : 1-(sample t)^p = (u-phase Real.pi)+((radial t)^p-1:ℂ)*u := by
    rw [sample,odd.neg_pow,mul_pow,phase_pow,phase_pi]
    have ex : (p:ℝ)*(rate*t)=x := by dsimp [x]; ring
    rw [ex]; dsimp [u]; ring
  have diff : ‖u-phase Real.pi‖ ≤ (21/5)*|p*t-3/4| := by
    have re : x-Real.pi=rate*((p:ℝ)*t-3/4) := by dsimp [x,rate]; ring
    refine (phase_diff x Real.pi).trans ?_
    rw [re,abs_mul,abs_of_nonneg rate_positive]
    exact mul_le_mul_of_nonneg_right rate_upper (abs_nonneg _)
  have ra : ‖((radial t:ℂ)^p-1)‖=1-(radial t)^p := by
    rw [←Complex.ofReal_pow,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (by linarith)]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,ra,show ‖u‖=1 from phase_norm _,mul_one]
  linarith

def hits (p : ℕ) (t : ℝ) := univ.filter (fun i : Fin 16 => t ∈ Set.Ioc (lower i/p) (upper i/p))

theorem hits_sum (p : ℕ) (t : ℝ) :
    (∑ i : Fin 16, window (lower i/p) (upper i/p) t) = ((hits p t).card:ℝ) := by
  simp only [window,Set.indicator,hits,Finset.sum_boole]

theorem log_gain {p : ℕ} (pr : p.Prime) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) (sm : t≤1/8)
    (act : (p:ℝ)*t≤1) :
    (7/32:ℝ)*(hits p t).card + Real.log ‖1-(sample t)^p‖ ≤ Real.log 2 := by
  have pp : (0:ℝ)<p := by exact_mod_cast pr.pos
  have hz := sample_lt ht
  have zn : ‖sample t^p‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz pr.ne_zero
  have nx : 0<‖1-(sample t)^p‖ := by
    apply norm_pos_iff.mpr; intro eq
    have h' := congrArg norm (sub_eq_zero.mp eq)
    rw [norm_one] at h'; linarith
  have base : ‖1-sample t^p‖≤2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  by_cases hn : (hits p t).Nonempty
  · let j := (hits p t).max' hn
    have hj : j ∈ hits p t := max'_mem _ hn
    obtain ⟨low,high⟩ := (mem_filter.mp hj).2
    have lo : lower j < (p:ℝ)*t := by simpa [mul_comm] using (div_lt_iff₀ pp).mp low
    have hi : (p:ℝ)*t ≤ upper j := by simpa [mul_comm] using (le_div_iff₀ pp).mp high
    have odd := pr.odd_of_ne_two (by intro he; rw [he] at lo; norm_num at lo; linarith [(widths j).1])
    have dist : |p*t-3/4| ≤ radius j := by
      apply abs_le.mpr
      have top := hi.trans (min_le_right 1 (3/4+radius j))
      dsimp [lower] at lo
      constructor <;> linarith
    have sharp : ‖1-sample t^p‖ ≤ 2*(4/5:ℝ)^(j.val+1) := calc
      _ ≤ 1/1000+(21/5)*|p*t-3/4| := denominator_at odd ht act
      _ ≤ 1/1000+(21/5)*radius j := by linarith
      _ ≤ _ := (widths j).2.2.2
    have count : (hits p t).card ≤ j.val+1 := calc
      _ ≤ (Finset.Iic j).card := card_le_card fun i hi => Finset.mem_Iic.mpr (le_max' _ i hi)
      _ = _ := Fin.card_Iic _
    have lg := Real.log_le_log nx sharp
    have revlog : Real.log (4/5) = -Real.log (5/4) := by
      rw [show (4/5:ℝ)=(5/4:ℝ)⁻¹ by norm_num,Real.log_inv]
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,revlog] at lg
    have lc := Real.sum_range_le_log_div (by norm_num : (0:ℝ)≤1/9) (by norm_num : (1/9:ℝ)<1) 1
    norm_num [Finset.sum_range_one] at lc
    have loglow : (7/32:ℝ) ≤ Real.log (5/4) := by linarith
    have castCount : ((hits p t).card:ℝ) ≤ (j.val:ℝ)+1 := by exact_mod_cast count
    push_cast at lg
    nlinarith only [lg, mul_le_mul_of_nonneg_left loglow (show 0≤(j.val:ℝ)+1 by positivity),castCount]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
    simpa using Real.log_le_log nx base

end
end RepunitHeight

namespace RepunitHeight
open Finset Set
noncomputable section

def cutoff (N : ℕ) (t : ℝ) := min N (⌊1/t⌋₊+1)
def countAt (N : ℕ) (t : ℝ) := Nat.count Nat.Prime (cutoff N t)

theorem active_eq (N : ℕ) {t : ℝ} (ht : 0<t) :
    (primesBelow N).filter (fun p : ℕ => (p:ℝ)*t≤1) = initial (countAt N t) := by
  rw [countAt,initial_count]
  ext p
  simp only [primesBelow,mem_filter,Finset.mem_range,cutoff,lt_min_iff,Nat.lt_succ_iff,
    Nat.le_floor_iff (by positivity : 0≤1/t),le_div_iff₀ ht]
  tauto

theorem active_small (N : ℕ) {t : ℝ} (ht : 0<t) {p : ℕ} (hp : p ∈ initial (countAt N t)) :
    (p:ℝ)*t≤1 := by
  rw [←active_eq N ht] at hp
  exact (mem_filter.mp hp).2

theorem count_size (N : ℕ) {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    (countAt N t : ℝ)*t ≤ 2 := by
  have c : countAt N t ≤ cutoff N t := by
    rw [countAt,Nat.count_eq_card_filter_range]
    exact (card_filter_le _ _).trans_eq (card_range _)
  have m : cutoff N t ≤ ⌊1/t⌋₊+1 := min_le_right _ _
  have c' : (countAt N t : ℝ) ≤ (⌊1/t⌋₊:ℝ)+1 := by exact_mod_cast c.trans m
  have b := Nat.floor_le (one_div_nonneg.mpr ht.1.le)
  have inv : (1/t)*t=1 := one_div_mul_cancel ht.1.ne'
  have n := mul_le_mul_of_nonneg_right (show (countAt N t : ℝ) ≤ 1/t+1 by linarith) ht.1.le
  nlinarith only [n,inv,ht.2]

theorem population_eq (N : ℕ) {t : ℝ} (ht : 0<t) :
    population (primesBelow N) t = (countAt N t : ℝ) := by
  have eq (p : ℕ) (hp : p ∈ primesBelow N) : window 0 (1/(p:ℝ)) t =
      if (p:ℝ)*t≤1 then (1:ℝ) else 0 := by
    have pp : (0:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.pos
    simp only [window,Set.indicator,Set.mem_Ioc,ht,true_and,le_div_iff₀ pp,mul_comm]
  unfold population
  rw [sum_congr rfl eq,Finset.sum_boole,active_eq N ht,initial_card]

theorem score_eq_active {k : ℕ} (l h : Fin k → ℝ) (hi : ∀ i, h i≤1) (N : ℕ) {t : ℝ} (ht : 0<t) :
    score (primesBelow N) l h t = score (initial (countAt N t)) l h t := by
  unfold score
  rw [←active_eq N ht,sum_filter]
  apply sum_congr rfl
  intro p hp
  split_ifs with act
  · rfl
  · apply sum_eq_zero
    intro i _
    have pp : (0:ℝ)<p := by exact_mod_cast (mem_filter.mp hp).2.pos
    have outside : t ∉ Set.Ioc (l i/p) (h i/p) := by
      intro inside
      have small := ((le_div_iff₀ pp).mp inside.2).trans (hi i)
      exact act (by simpa only [mul_comm] using small)
    exact Set.indicator_of_notMem outside _

end
end RepunitHeight

namespace RepunitHeight
open Finset Filter OMA.S_oeis_a327444
open scoped Topology
noncomputable section

private theorem log_distance {t : ℝ} (ht : t ∈ Set.Ioc 0 1) (sm : t≤1/8) :
    Real.log 2 - Real.log ‖1-sample t‖ ≤ 5*t := by
  have d := distance_lower ht
  have d1 : 1≤‖1-sample t‖ := by linarith
  have dp : 0<‖1-sample t‖ := by linarith
  have b := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ)<2) dp)
  rw [Real.log_div (by norm_num) dp.ne'] at b
  have ca : 2/‖1-sample t‖ ≤ 1+5*t := by
    apply (div_le_iff₀ dp).2
    nlinarith only [d, mul_le_mul_of_nonneg_left d1 ht.1.le]
  linarith

private theorem small_score {t : ℝ} (ht : t ∈ Set.Ioc 0 1) (sm : t≤1/8)
    (n : ℕ) (act : ∀ p ∈ initial n, (p:ℝ)*t≤1) (nt : (n:ℝ)*t≤2)
    (c C : ℝ) (bound : (a n:ℝ) ≤ Real.exp (C+c*n)) :
    (7/32)*score (initial n) lower upper t ≤ c*n+C+2*Real.log 1000+Real.log 2+10-2*Real.log t := by
  let z := sample t
  let P := initial n
  have hz : ‖z‖<1 := sample_lt ht
  have pos (p : ℕ) (hp : 0<p) : 0<‖1-z^p‖ := by
    have hpw : ‖z^p‖<1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz hp.ne'
    apply norm_pos_iff.mpr
    intro e
    have he := congrArg norm (sub_eq_zero.mp e)
    rw [norm_one] at he
    linarith
  have dpos : 0<‖1-z‖ := by simpa using pos 1 (by decide)
  have Ppos : 0<∏ p ∈ P, ‖1-z^p‖ := prod_pos fun p hp => pos p (initial_prime hp).pos
  have hi := (inside_bound z hz n).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℝ)≤2)) Ppos.le)
  have logH := Real.log_le_log (mul_pos (pow_pos (sub_pos.mpr hz) _) (pow_pos dpos _)) hi
  rw [Real.log_mul (pow_pos (sub_pos.mpr hz) _).ne' (pow_pos dpos _).ne',
    Real.log_pow,Real.log_pow,Real.log_mul (mul_pos (by norm_num) (Real.exp_pos _)).ne' Ppos.ne',
    Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,
    Real.log_prod (fun p hp => (pos p (initial_prime hp).pos).ne')] at logH
  have radius_eq : 1-‖z‖=t/1000 := by change 1-‖sample t‖=_; rw [sample_norm ht,radial]; ring
  rw [radius_eq,Real.log_div ht.1.ne' (by norm_num)] at logH
  have per := sum_le_sum (s:=P) (fun p hp => log_gain (initial_prime hp) ht sm (act p hp))
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul,P,initial_card] at per
  have hsc : score P lower upper t = ∑ p ∈ P, ((hits p t).card:ℝ) :=
    sum_congr rfl (fun p _ => hits_sum p t)
  rw [hsc]
  have D := mul_le_mul_of_nonneg_left (log_distance ht sm) (Nat.cast_nonneg n)
  change (n:ℝ)*(Real.log 2-Real.log ‖1-z‖)≤_ at D
  dsimp [P,z] at *
  norm_num only [Nat.cast_ofNat] at *
  linarith

/-- No exponential upper bound works with a nonnegative rate below the interval certificate. -/
theorem no_exponential_majorant (c : ℝ) (hc : 0≤c)
    (gap : c < (7/32)*∑ i : Fin 16, (upper i-lower i)) :
    ¬ ∃ C : ℝ, 0≤C ∧ ∀ n, (a n:ℝ) ≤ Real.exp (C+c*n) := by
  rintro ⟨C,C0,bound⟩
  let E := C+2*Real.log 1000+Real.log 2+300
  apply not_all_sample_bounds lower upper (fun i => by linarith [(widths i).1])
    (fun i => (widths i).2.1) (fun i => (widths i).2.2.1) (7/32) c E 0 gap
  intro N _ t ht
  have ht' : t ∈ Set.Ioc 0 1 := ⟨ht.1,ht.2.le⟩
  rw [population_eq N ht.1,score_eq_active lower upper (fun i => (widths i).2.2.1) N ht.1]
  simp only [zero_mul,add_zero]
  let n := countAt N t
  have nt := count_size N ht'
  change (n:ℝ)*t≤2 at nt
  by_cases sm : t≤1/8
  · have b := small_score ht' sm n (fun _ hp => active_small N ht.1 hp) nt c C (bound n)
    dsimp [E]
    linarith
  · have n0 : (0:ℝ)≤n := Nat.cast_nonneg _
    have cnt : (n:ℝ)≤16 := by nlinarith only [nt,mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge sm)) n0]
    have sc : score (initial n) lower upper t ≤ (n:ℝ)*16 := calc
      _ = ∑ p ∈ initial n, ((hits p t).card:ℝ) := sum_congr rfl (fun p _ => hits_sum p t)
      _ ≤ ∑ _p ∈ initial n, (16:ℝ) := sum_le_sum (fun p _ => by
        exact_mod_cast ((card_filter_le _ _).trans_eq (show (univ : Finset (Fin 16)).card=16 by simp) :
          (hits p t).card ≤ 16))
      _ = _ := by simp [initial_card]
    have lt0 := Real.log_nonpos ht.1.le ht.2.le
    have pos2 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
    have pos1000 : 0≤Real.log 1000 := Real.log_nonneg (by norm_num)
    change (7/32:ℝ)*score (initial n) lower upper t ≤ c*n+E-2*Real.log t
    dsimp [E]
    nlinarith only [sc,cnt,lt0,C0,pos2,pos1000,mul_nonneg hc n0]

theorem refute_ratio :
    ¬ Tendsto (fun n : ℕ => (a n:ℝ)/Real.exp ((6*(n:ℝ)-13+(-1:ℝ)^n)/8)) atTop (𝓝 1) := by
  intro ht
  obtain ⟨b,hb⟩ := ht.bddAbove_range
  let B := max 1 b
  have B1 : 1≤B := le_max_left _ _
  have BP : 0<B := by linarith
  apply no_exponential_majorant (3/4) (by norm_num) width_gap
  refine ⟨Real.log B,Real.log_nonneg B1,?_⟩
  intro n
  have ra := (hb (Set.mem_range_self n)).trans (le_max_right 1 b)
  change (a n:ℝ)/Real.exp ((6*(n:ℝ)-13+(-1:ℝ)^n)/8) ≤ B at ra
  have sign : (-1:ℝ)^n ≤ 1 := (le_abs_self _).trans_eq (by rw [abs_pow]; norm_num)
  have arg : (6*(n:ℝ)-13+(-1:ℝ)^n)/8 ≤ (3/4)*(n:ℝ) := by linarith
  rw [Real.exp_add,Real.exp_log BP]
  exact ((div_le_iff₀ (Real.exp_pos _)).mp ra).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr arg) BP.le)

end
end RepunitHeight

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a327444.main) := by
  exact RepunitHeight.refute_ratio
