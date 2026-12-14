import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2
import Mathlib

-- Credit: @mattdax

/-
# Reciprocal mass left after removing primes and semiprimes

Let z be the seventh-root cutoff. The total reciprocal mass above one
is at most 2.94 for large x. The primes and semiprimes through z^6
contribute at least 2.746. Both bounds use an integral comparison
obtained by marking a prime divisor in log n. Prime squares are
included, and factors are counted with multiplicity.

Elementary Mertens estimates adapted from mse-511808 by @deetilya,
@Oceanswave and contributors, with the squarefree sieve argument
adapted from A219842Chen.lean in this workspace.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.lean
-/

section
namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

def start (b : Bool) : ℝ := if b then 1 else 0

def stage : ℕ → Bool → ℝ → ℝ
  | 0,b,_ => start b
  | n+1,b,t => start b + ∫ v in (1:ℝ)..max 1 (t-1), stage n (!b) v / max v 1

lemma stage_cont (n : ℕ) (b : Bool) : Continuous (stage n b) := by
  induction n generalizing b with
  | zero => exact continuous_const
  | succ n ih =>
    have h : Continuous (fun v => stage n (!b) v / max v 1) :=
      (ih _).div (continuous_id.max continuous_const)
        (fun v => (lt_of_lt_of_le zero_lt_one (le_max_right v _)).ne')
    exact continuous_const.add ((intervalIntegral.continuous_primitive
      (h.intervalIntegrable) 1).comp (continuous_const.max (continuous_id.sub continuous_const)))

lemma stage_stable (b : Bool) {m n : ℕ} (hm : m ≤ n) {t : ℝ} (ht : t ≤ m+2) :
    stage n b t = stage m b t := by
  induction m generalizing n t b with
  | zero =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [Nat.cast_zero,zero_add] at ht
      simp [stage,max_eq_left (show t-1 ≤ 1 by linarith)]
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      simp only [stage]
      congr 1
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [Set.uIcc_of_le (le_max_left _ _)] at hv
      have hu : v ≤ m+2 := by
        push_cast at ht
        exact hv.2.trans (max_le (by linarith) (by linarith))
      rw [ih _ (Nat.le_of_succ_le_succ hm) hu]

def topNum (b : Bool) (s : ℝ) := stage ⌈s⌉₊ b s

lemma top_stage (b : Bool) {s : ℝ} {n : ℕ} (hs : s ≤ n+2) :
    topNum b s = stage n b s := by
  unfold topNum
  rcases le_total n ⌈s⌉₊ with h|h
  · exact stage_stable b h hs
  exact (stage_stable b h (by linarith [Nat.le_ceil s])).symm

lemma top_cont (b : Bool) : Continuous (topNum b) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hu : x < (⌈x⌉₊:ℝ)+2 := by linarith [Nat.le_ceil x]
  refine (stage_cont ⌈x⌉₊ b).continuousAt.congr ?_
  filter_upwards [gt_mem_nhds hu] with y hy
  exact (top_stage b (le_of_lt hy)).symm

def profile (b : Bool) (s : ℝ) := topNum b s / max s 1

lemma profile_cont (b : Bool) : Continuous (profile b) :=
  (top_cont _).div (continuous_id.max continuous_const)
    (fun x => (lt_of_lt_of_le zero_lt_one (le_max_right x _)).ne')

theorem delay (b : Bool) (s : ℝ) :
    topNum b s = start b + ∫ v in (1:ℝ)..max 1 (s-1), profile (!b) v := by
  have h := Nat.le_ceil s
  rw [top_stage b (n:=⌈s⌉₊+1) (by push_cast;linarith),stage]
  congr 1
  refine intervalIntegral.integral_congr fun v hv => ?_
  rw [Set.uIcc_of_le (le_max_left _ _)] at hv
  have hx : v ≤ (⌈s⌉₊:ℝ)+2 := hv.2.trans (max_le (by linarith) (by linarith))
  rw [profile,top_stage _ hx]
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

lemma top_begin (b : Bool) {x : ℝ} (hx : x ≤ 2) : topNum b x = start b := by
  rw [delay,max_eq_left (by linarith : x-1 ≤ 1)]
  simp

lemma top_profile (b : Bool) {x : ℝ} (hx : 1 ≤ x) : topNum b x = x * profile b x := by
  have h0 := zero_lt_one.trans_le hx
  rw [profile,max_eq_left hx,mul_div_cancel₀ _ h0.ne']

lemma primitive_deriv {f : ℝ → ℝ} (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun s => ∫ t in (1:ℝ)..s, f t) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 1 x)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma top_deriv (b : Bool) {s : ℝ} (hs : 2 < s) :
    HasDerivAt (topNum b) (profile (!b) (s-1)) s := by
  refine ((primitive_deriv (profile_cont (!b)) (s-1)).comp_sub_const s 1
    |>.const_add (start b)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hs] with u hu
  rw [delay,max_eq_right (by linarith : 1 ≤ u-1)]

def diff (s : ℝ) := topNum true s - topNum false s

lemma diff_cont : Continuous diff := (top_cont true).sub (top_cont false)

lemma diff_begin {s : ℝ} (h : s ≤ 2) : diff s = 1 := by
  simp [diff,top_begin _ h,start]

lemma diff_deriv {s : ℝ} (hs : 2 < s) :
    HasDerivAt diff (-(diff (s-1))/(s-1)) s := by
  have h := (top_deriv true hs).sub (top_deriv false hs)
  simp only [Bool.not_true,Bool.not_false,profile,max_eq_left (by linarith : 1 ≤ s-1)] at h
  rw [diff,neg_sub,sub_div]
  exact h

def invariant (s : ℝ) := (s-1)*diff s - (∫ t in (1:ℝ)..s, diff t)
    + ∫ t in (1:ℝ)..s-1, diff t

lemma invariant_cont : Continuous invariant := by
  have h : Continuous (fun s => ∫ t in (1:ℝ)..s, diff t) :=
    intervalIntegral.continuous_primitive diff_cont.intervalIntegrable 1
  exact (((continuous_id.sub continuous_const).mul diff_cont).sub h).add
    (h.comp (continuous_id.sub continuous_const))

lemma invariant_deriv {s : ℝ} (hs : 2 < s) : HasDerivAt invariant 0 s := by
  have h1 : 0 < s-1 := by linarith
  have h := (((((hasDerivAt_id' s).sub_const 1).mul (diff_deriv hs)).sub
    (primitive_deriv diff_cont s)).add ((primitive_deriv diff_cont (s-1)).comp_sub_const s 1))
  convert! h using 1
  rw [mul_div_cancel₀ _ h1.ne']
  ring

lemma invariant_two : invariant 2 = 0 := by
  have h : (∫ t in (1:ℝ)..2, diff t) = ∫ _t in (1:ℝ)..2, (1:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at ht
    exact diff_begin ht.2
  rw [invariant,diff_begin le_rfl,h,show (2:ℝ)-1 = 1 by norm_num]
  norm_num
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

lemma invariant_zero {s : ℝ} (hs : 2 ≤ s) : invariant s = 0 := by
  rcases hs.eq_or_lt with h|h
  · rw [← h,invariant_two]
  obtain ⟨t,_,ht⟩ := exists_hasDerivAt_eq_slope invariant (fun _ => 0) h
    invariant_cont.continuousOn (fun _ hu => invariant_deriv hu.1)
  have hv := (div_eq_iff (sub_pos.mpr h).ne').mp ht.symm
  simpa [invariant_two] using hv

theorem averaging {s : ℝ} (hs : 2 ≤ s) :
    (s-1)*diff s = ∫ t in s-1..s, diff t := by
  have h := invariant_zero hs
  rw [invariant] at h
  have ht := intervalIntegral.integral_add_adjacent_intervals
    (diff_cont.intervalIntegrable 1 (s-1)) (diff_cont.intervalIntegrable (s-1) s) (μ:=volume)
  linarith only [h,ht]

theorem diff_nonneg (s : ℝ) : 0 ≤ diff s := by
  by_cases hs : s ≤ 2
  · rw [diff_begin hs]
    norm_num
  have hs1 : 1 ≤ s := by linarith
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hs1)
    diff_cont.continuousOn
  refine le_trans ?_ (hm (show s ∈ Set.Icc 1 s from ⟨hs1,le_rfl⟩))
  by_cases h : v ≤ 2
  · rw [diff_begin h]
    norm_num
  have hh := intervalIntegral.integral_mono_on (show v-1 ≤ v by linarith)
    (continuous_const.intervalIntegrable (v-1) v (μ:=volume))
    (diff_cont.intervalIntegrable (v-1) v) (f:=fun _ => diff v) (fun t ht =>
      hm (show t ∈ Set.Icc 1 s from ⟨by linarith [ht.1],ht.2.trans hv.2⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul,← averaging (show 2 ≤ v by linarith)] at hh
  by_contra! hn
  nlinarith only [hh, mul_neg_of_pos_of_neg (show 0 < v-2 by linarith) hn]

lemma profile_le (s : ℝ) : profile false s ≤ profile true s := by
  have h : topNum false s ≤ topNum true s := sub_nonneg.mp (diff_nonneg s)
  exact div_le_div_of_nonneg_right h (zero_le_one.trans (le_max_right _ _))

lemma increment (b : Bool) {s t : ℝ} (hs : 2 ≤ s) :
    2 ≤ t → topNum b t - topNum b s = ∫ v in s-1..t-1, profile (!b) v := by
  intro ht
  rw [delay,delay,max_eq_right (by linarith : 1 ≤ s-1),max_eq_right (by linarith : 1 ≤ t-1)]
  have h := intervalIntegral.integral_add_adjacent_intervals
    ((profile_cont (!b)).intervalIntegrable 1 (s-1) (μ:=volume))
    ((profile_cont (!b)).intervalIntegrable (s-1) (t-1))
  linarith only [h]
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

lemma upper_inc {s t C : ℝ} (hs : 2 ≤ s) (ht : s ≤ t)
    (h : ∀ u ∈ Set.Icc (s-1) (t-1), profile false u ≤ C) :
    topNum true t - topNum true s ≤ (t-s)*C := by
  rw [increment _ hs (hs.trans ht),Bool.not_true]
  have hh := intervalIntegral.integral_mono_on (sub_le_sub_right ht 1)
    ((profile_cont false).intervalIntegrable _ _ (μ:=volume))
    (continuous_const.intervalIntegrable _ _) h
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] at hh

lemma lower_inc {s t C : ℝ} (hs : 2 ≤ s) (ht : s ≤ t)
    (h : ∀ u ∈ Set.Icc (s-1) (t-1), C ≤ profile true u) :
    (t-s)*C ≤ topNum false t - topNum false s := by
  rw [increment _ hs (hs.trans ht),Bool.not_false]
  have hh := intervalIntegral.integral_mono_on (sub_le_sub_right ht 1)
    (continuous_const.intervalIntegrable _ _ (μ:=volume))
    ((profile_cont true).intervalIntegrable _ _) h
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_sub_sub_cancel_right] at hh

def ordered (s t : ℝ) := profile true t ≤ profile true s ∧ profile false s ≤ profile false t

lemma ordered.trans {s t u : ℝ} (hs : ordered s t) (ht : ordered t u) :
    ordered s u := ⟨ht.1.trans hs.1,hs.2.trans ht.2⟩

lemma ordered_first {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) (ht : t ≤ 2) : ordered s t := by
  simp only [ordered,profile,max_eq_left hs,max_eq_left (hs.trans hst),
    top_begin _ ht,top_begin _ (hst.trans ht),start,if_true,Bool.false_eq_true,if_false,zero_div]
  exact ⟨one_div_le_one_div_of_le (zero_lt_one.trans_le hs) hst,le_rfl⟩

lemma ordered_single {s t : ℝ} (hs : 2 ≤ s) (ht : s ≤ t)
    (h : ∀ u ∈ Set.Icc (s-1) (t-1), ordered u s) : ordered s t := by
  have h1 : 1 ≤ s := by linarith
  have h2 := h1.trans ht
  have hp := zero_lt_one.trans_le h2
  have hu := upper_inc hs ht (C:=profile true s) (fun u h' =>
    (h u h').2.trans (profile_le _))
  have hl := lower_inc hs ht (C:=profile false s) (fun u h' =>
    (profile_le _).trans (h u h').1)
  rw [top_profile _ h2,top_profile _ h1] at hu hl
  constructor
  · apply le_of_mul_le_mul_left _ hp
    linarith only [hu]
  apply le_of_mul_le_mul_left _ hp
  linarith only [hl]

lemma ordered_interval (n : ℕ) :
    ∀ {s t : ℝ}, 1 ≤ s → s ≤ t → t ≤ n+2 → ordered s t := by
  induction n with
  | zero =>
    intro s t hs ht hu
    exact ordered_first hs ht (by simpa using hu)
  | succ n ih =>
    let v := (n:ℝ)+2
    have hv : 2 ≤ v := by unfold v;linarith
    have aux {y : ℝ} (hy : v ≤ y) (hu : y ≤ v+1) : ordered v y := by
      refine ordered_single hv hy fun u h => ?_
      exact ih (by linarith [h.1]) (by linarith [h.2]) le_rfl
    intro s t hs ht hu
    have hu' : t ≤ v+1 := by unfold v;push_cast at hu;linarith
    rcases le_total t v with h|h
    · exact ih hs ht h
    rcases le_total s v with h'|h'
    · exact (ih hs h' le_rfl).trans (aux h hu')
    refine ordered_single (hv.trans h') ht fun u hh => ?_
    exact (ih (by linarith [hh.1]) (by linarith [hh.2]) le_rfl).trans (aux h' (ht.trans hu'))

theorem profile_order {s t : ℝ} (hs : 1 ≤ s) (ht : s ≤ t) : ordered s t :=
  ordered_interval ⌈t⌉₊ hs ht (by linarith [Nat.le_ceil t])
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

lemma flat {s : ℝ} (hs : s ≤ 3) : topNum true s = 1 := by
  rw [delay,Bool.not_true]
  have h : (∫ t in (1:ℝ)..max 1 (s-1), profile false t) =
      ∫ _t in (1:ℝ)..max 1 (s-1), (0:ℝ) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (le_max_left _ _)] at ht
    have hv := ht.2.trans (max_le (by norm_num : (1:ℝ) ≤ 2) (by linarith))
    simp [profile,top_begin false hv,start]
  rw [h]
  simp [start]

lemma rise {s : ℝ} (hs : 2 ≤ s) (ht : s ≤ 3) : (s-2)/2 ≤ topNum false s := by
  have h := lower_inc le_rfl hs (C:=1/2) (fun u hu => by
    have hv : 1 ≤ u := by linarith [hu.1]
    have hw : u ≤ 2 := by linarith [hu.2]
    rw [profile,max_eq_left hv,flat (by linarith : u ≤ 3)]
    exact one_div_le_one_div_of_le (zero_lt_one.trans_le hv) hw)
  simp only [top_begin false le_rfl,start,Bool.false_eq_true,if_false,sub_zero] at h
  linarith only [h]

def normC := sSup (profile false '' Set.Ici 1)

lemma norm_upper {s : ℝ} (hs : 1 ≤ s) : normC ≤ profile true s := by
  refine csSup_le ⟨_,Set.mem_image_of_mem _ hs⟩ ?_
  rintro _ ⟨t,ht,rfl⟩
  rcases le_total t s with h|h
  · exact (profile_order ht h).2.trans (profile_le _)
  exact (profile_le _).trans (profile_order hs h).1

lemma norm_lower {s : ℝ} (hs : 1 ≤ s) : profile false s ≤ normC := by
  have h : BddAbove (profile false '' Set.Ici 1) := by
    refine ⟨profile true 1,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact (profile_le t).trans (profile_order le_rfl ht).1
  exact le_csSup h (Set.mem_image_of_mem _ hs)

theorem norm_bounds : 1/6 ≤ normC ∧ normC ≤ 1/3 := by
  have h0 := rise (show (2:ℝ) ≤ 3 by norm_num) le_rfl
  have hu := norm_upper (show (1:ℝ) ≤ 3 by norm_num)
  have hl := norm_lower (show (1:ℝ) ≤ 3 by norm_num)
  rw [profile,flat le_rfl] at hu
  rw [profile] at hl
  norm_num at hu hl
  constructor <;> linarith

lemma norm_pos : 0 < normC := lt_of_lt_of_le (by norm_num) norm_bounds.1

theorem normal {s : ℝ} (hs : 0 ≤ s) :
    topNum false s ≤ normC*s ∧ normC*s ≤ topNum true s := by
  rcases le_total 1 s with h|h
  · rw [top_profile true h,top_profile false h,mul_comm normC]
    exact ⟨mul_le_mul_of_nonneg_left (norm_lower h) hs,mul_le_mul_of_nonneg_left (norm_upper h) hs⟩
  have hu : s ≤ 2 := by linarith
  simp only [top_begin _ hu,start,Bool.false_eq_true,if_false,if_true]
  exact ⟨mul_nonneg norm_pos.le hs,(mul_le_of_le_one_right norm_pos.le h).trans
    (norm_bounds.2.trans (by norm_num))⟩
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
end
end ShiftedPrimeBrun
end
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
end

section
namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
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
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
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
open MeasureTheory

def scale (r : ℝ) (x : ℕ) := r * Real.log x

lemma scale_top {r : ℝ} (hr : 0 < r) : Tendsto (scale r) atTop atTop :=
  log_nat.const_mul_atTop hr
end
end TwinSelberg
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat)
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
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinSelberg TwinLinear
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open MeasureTheory

lemma lower_log {s : ℝ} (h : 2 ≤ s) (hs : s ≤ 4) :
    topNum false s = Real.log (s-1) := by
  rw [delay,Bool.not_false,max_eq_right (by linarith : 1 ≤ s-1)]
  have he : (∫ v in (1:ℝ)..s-1, profile true v) = ∫ v in (1:ℝ)..s-1, 1/v := by
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le (by linarith : 1 ≤ s-1)] at hv
    rw [profile,max_eq_left hv.1,flat (by linarith [hv.2] : v ≤ 3)]
  have hn : (0:ℝ) ∉ Set.uIcc 1 (s-1) := by
    rw [Set.uIcc_of_le (by linarith : 1 ≤ s-1)]
    simp
  rw [he,integral_one_div hn]
  simp [start]
end
end TwinChen
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {m c x z : ℕ} {M : Finset ℕ}

def reciprocals (M : Finset ℕ) := ∑ m ∈ M, 1/(m:ℝ)
end
end TwinChen
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology Classical
noncomputable section
open MeasureTheory
open TwinLinear (diff topNum diff_cont diff_begin averaging profile normC)

lemma diff_le_one (s : ℝ) : TwinLinear.diff s ≤ 1 := by
  by_cases h : s ≤ 2
  · rw [diff_begin h]
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr
    (show 1 ≤ s by linarith)) diff_cont.continuousOn
  refine le_trans (hm (show s ∈ Set.Icc 1 s from ⟨by linarith,le_rfl⟩)) ?_
  by_cases h : v ≤ 2
  · rw [diff_begin h]
  have hh := intervalIntegral.integral_mono_on (show v-1 ≤ v by linarith)
    (diff_cont.intervalIntegrable (v-1) v (μ:=volume))
    (continuous_const.intervalIntegrable (v-1) v) (g:=fun _ => TwinLinear.diff v) (fun t ht =>
      hm (show t ∈ Set.Icc 1 s from ⟨by linarith [ht.1],ht.2.trans hv.2⟩))
  rw [intervalIntegral.integral_const,smul_eq_mul,← averaging (show 2 ≤ v by linarith)] at hh
  by_contra! hn
  nlinarith

lemma diff_step {s A : ℝ} (hs : 2 ≤ s)
    (hA : ∀ t ∈ Set.Icc (s-1) s, TwinLinear.diff t ≤ A) :
    (s-1)*TwinLinear.diff s ≤ A := by
  have hh := intervalIntegral.integral_mono_on (show s-1 ≤ s by linarith)
    (diff_cont.intervalIntegrable (s-1) s (μ:=volume))
    (continuous_const.intervalIntegrable (s-1) s) (g:=fun _ => A) hA
  rw [intervalIntegral.integral_const,smul_eq_mul,←averaging hs] at hh
  linarith
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def Free (z n : ℕ) : Prop := ∀ p ∈ z.primesLE, ¬ p ∣ n

def sift (z x : ℕ) := (Icc 1 x).filter (Free z)

lemma mem_sift {z x n : ℕ} : n ∈ sift z x ↔ (0 < n ∧ n ≤ x) ∧ Free z n := by
  simp [sift,Nat.lt_iff_add_one_le]

lemma Free.one (z : ℕ) : Free z 1 :=
  fun _ hp => (Nat.mem_primesLE.mp hp).2.not_dvd_one

lemma Free.of_dvd {z n d : ℕ} (hn : Free z n) (hd : d ∣ n) : Free z d :=
  fun p hp h => hn p hp (h.trans hd)

lemma Free.mul {z m n : ℕ} (hm : Free z m) (hn : Free z n) : Free z (m*n) :=
  fun p hp h => ((Nat.mem_primesLE.mp hp).2.dvd_mul.mp h).elim (hm p hp) (hn p hp)

lemma Free.coprime {z d a : ℕ} (hd : Free z d) (ha : a ∈ (z+1).smoothNumbers) :
    d.Coprime a := by
  refine Nat.coprime_of_dvd fun q hq h1 h2 => hd q (Nat.mem_primesLE.mpr ⟨?_,hq⟩) h1
  exact Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp ha q hq h2)

lemma Free.large {z d p : ℕ} (hd : Free z d) (hp : p.Prime) (h : p ∣ d) : z < p :=
  lt_of_not_ge fun h' => hd p (Nat.mem_primesLE.mpr ⟨h',hp⟩) h

lemma sift_harmonic {z x : ℕ} (hz : 0 < z) (hx : 0 < x) :
    (∑ d ∈ sift z x, 1/(d:ℝ)) * Real.log z ≤ 1+Real.log x+Real.log z := by
  let T := (sift z x) ×ˢ (Icc 1 z)
  let f : ℕ × ℕ → ℕ := fun i => i.1*i.2
  have hf : ∀ i ∈ T, ∀ j ∈ T, f i = f j → i.1 ∣ j.1 := by
    intro i hi j hj he
    have hi' := (mem_sift.mp (mem_product.mp hi).1).2
    obtain ⟨ha,hb⟩ := mem_Icc.mp (mem_product.mp hj).2
    exact (hi'.coprime (Nat.mem_smoothNumbers_of_lt ha (Nat.lt_succ_of_le hb))).dvd_of_dvd_mul_right
      (show i.1 ∣ f j from he ▸ dvd_mul_right _ _)
  have hi : Set.InjOn f T := by
    rintro ⟨d,a⟩ hu ⟨e,b⟩ hv he
    have eq : d=e := Nat.dvd_antisymm (hf _ hu _ hv he) (hf _ hv _ hu he.symm)
    subst e
    exact Prod.ext rfl (Nat.mul_left_cancel (mem_sift.mp (mem_product.mp hu).1).1.1 he)
  have hs : T.image f ⊆ Icc 1 (x*z) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hn
    obtain ⟨hd,ha⟩ := mem_product.mp hi
    obtain ⟨hh,hu⟩ := (mem_sift.mp hd).1
    obtain ⟨hb,hb'⟩ := mem_Icc.mp ha
    exact mem_Icc.mpr ⟨Nat.mul_pos hh hb,Nat.mul_le_mul hu hb'⟩
  have ht : Real.log z ≤ ∑ a ∈ Icc 1 z, 1/(a:ℝ) := by
    have hh := (Real.log_le_log (by positivity : 0 < (z:ℝ))
      (show (z:ℝ) ≤ ↑(z+1:ℕ) by simp)).trans (log_add_one_le_harmonic z)
    rw [harmonic_eq_sum_Icc] at hh
    simpa [one_div] using hh
  have hx' := harmonic_le_one_add_log (x*z)
  rw [harmonic_eq_sum_Icc,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),←add_assoc] at hx'
  push_cast at hx'
  refine (mul_le_mul_of_nonneg_left ht (sum_nonneg fun i _ => by positivity)).trans ?_
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg (f:=fun n : ℕ => (n:ℝ)⁻¹)
    hs (fun _ _ _ => by positivity)).trans hx')
  rw [sum_image hi]
  rw [sum_mul_sum]
  simp only [T,f,sum_product,Nat.cast_mul,one_div,mul_inv_rev,mul_comm,le_refl]
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def thresh (K x : ℕ) := cutoff (1/(K:ℝ)) x

def radius := cutoff (1/2)

lemma cutoff_exp {r : ℝ} {x : ℕ} (hx : 0 < x) :
    (cutoff r x:ℝ) ≤ (x:ℝ)^r := by
  rw [Real.rpow_def_of_pos (by positivity),mul_comm]
  exact Nat.floor_le (Real.exp_pos _).le
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma radius_le {x : ℕ} (hx : 0 < x) : radius x ≤ x := by
  have h : (1:ℝ) ≤ x := by exact_mod_cast hx
  refine Nat.cast_le (α:=ℝ) |>.mp ((cutoff_exp (r:=1/2) hx).trans ?_)
  exact (Real.rpow_le_rpow_of_exponent_le h (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (Real.rpow_one _)
variable {K x d : ℕ}
end
end TwinInteger
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open scoped ArithmeticFunction.zeta

lemma Free.prime_iff {p : ℕ} (hp : p.Prime) (z : ℕ) :
    Free z p ↔ z < p := by
  constructor
  · exact fun h => h.large hp (dvd_refl _)
  intro h q hq hd
  obtain ⟨hl,hh⟩ := Nat.mem_primesLE.mp hq
  exact (not_le.mpr h) (((hp.eq_one_or_self_of_dvd q hd).resolve_left hh.ne_one).symm ▸ hl)
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)

lemma smooth_log {z k : ℕ} (hk : k ∈ (z+1).smoothNumbers) :
    Real.log k = ∑ p ∈ z.primesLE, Real.log p * (k.factorization p:ℝ) := by
  have hk' := (Nat.mem_smoothNumbers.mp hk).1
  have hsub : k.primeFactors ⊆ z.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨Nat.le_of_lt_succ (Nat.mem_smoothNumbers'.mp hk p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)),Nat.prime_of_mem_primeFactors hp⟩
  have he : ∏ p ∈ k.primeFactors, p ^ k.factorization p = k := by
    simpa only [Finsupp.prod,Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hk'
  rw [←sum_subset hsub (f:=fun p : ℕ => Real.log p * (k.factorization p:ℝ)) ?_]
  · conv_lhs => rw [←he,Nat.cast_prod,Real.log_prod (fun p hp => by
      have := (Nat.prime_of_mem_primeFactors hp).pos
      positivity)]
    exact sum_congr rfl fun p _ => by rw [Nat.cast_pow,Real.log_pow,mul_comm]
  · intro p hp h
    have hnd : ¬p ∣ k := fun hd => h (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primesLE.mp hp).2,hd,hk'⟩)
    simp [Nat.factorization_eq_zero_of_not_dvd hnd]
end
end TwinInteger
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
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
open TwinSelberg (cap below_cap scale scale_top)
open TwinBilinear (log_nat)
open TwinChen (reciprocals)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {K x u m : ℕ}

lemma thresh_radius (hk : 2 ≤ K) (x : ℕ) : thresh K x ≤ radius x := by
  exact TwinLinear.cutoff_mono (one_div_le_one_div_of_le (by norm_num)
    (show (2:ℝ) ≤ K by exact_mod_cast hk)) _
end
end TwinLines
end

section
namespace TwinEnergy
open Filter Finset ArithmeticFunction
open TwinInteger (smooth_log)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def loadP (p : ℕ) := Real.log p / ((p:ℝ)-1)

def psiP (R : ℕ) := ∑ p ∈ R.primesLE, loadP p

def feeP := 7 + 4 * ∑' n : ℕ, 1 / (n:ℝ)^((3:ℝ)/2)

lemma feeP_pos : 0 < feeP := by unfold feeP; positivity

theorem psi_low {R : ℕ} (hR : 0 < R) : Real.log R - 1 ≤ psiP R := by
  have h : (R:ℝ)*Real.log R - R ≤ Real.log (R.factorial:ℝ) := by
    have he := Stirling.le_log_factorial_stirling hR.ne'
    have hπ : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    linarith [Real.log_natCast_nonneg R]
  have hs : R.factorial ∈ (R+1).smoothNumbers := Nat.mem_smoothNumbers_iff_forall_le.mpr
    ⟨Nat.factorial_ne_zero _, fun p _ hp hd => Nat.lt_succ_of_le (hp.dvd_factorial.mp hd)⟩
  apply le_of_mul_le_mul_left _ (by exact_mod_cast hR : 0 < (R:ℝ))
  rw [mul_sub,mul_one,psiP,mul_sum]
  rw [smooth_log hs] at h
  refine h.trans (sum_le_sum fun p hp => ?_)
  obtain ⟨_,hp⟩ := Nat.mem_primesLE.mp hp
  have hb : (R.factorial.factorization p:ℝ) ≤ (R:ℝ) / ((p:ℝ)-1) := by
    have ht := (Nat.cast_le.mpr (Nat.factorization_factorial_le_div_pred hp R)).trans
      (Nat.cast_div_le (α:=ℝ))
    rwa [Nat.cast_sub hp.one_lt.le,Nat.cast_one] at ht
  exact (mul_le_mul_of_nonneg_left hb (Real.log_natCast_nonneg p)).trans_eq (by unfold loadP; ring)

lemma charge_est {p : ℕ} (hp : p.Prime) :
    loadP p ≤ Real.log p / (p:ℝ) + 4 * (1 / (p:ℝ)^((3:ℝ)/2)) := by
  have h : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 : 0 < (p:ℝ) := by linarith
  have hl := Real.log_le_rpow_div h0.le (by norm_num : (0:ℝ)<1/2)
  have he : (p:ℝ)^((3:ℝ)/2) * (p:ℝ)^((1:ℝ)/2) = (p:ℝ)^2 := by
    rw [←Real.rpow_add h0,show (3:ℝ)/2+1/2 = (2:ℕ) by norm_num,Real.rpow_natCast]
  rw [show 4 * (1 / (p:ℝ)^((3:ℝ)/2)) = 4*(p:ℝ)^((1:ℝ)/2)/(p:ℝ)^2 by rw [←he];field_simp]
  unfold loadP
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right hl h0.le,
    mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h0.le ((1:ℝ)/2))]

theorem psi_high {R : ℕ} (hR : 0 < R) : psiP R ≤ Real.log R + feeP := by
  have hm : (∑ p ∈ R.primesLE, Real.log p / (p:ℝ)) ≤ Real.log R + 7 := by
    have hsub : R.primesLE ⊆ Ioc 0 R :=
      fun _ h => mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,(Nat.mem_primesLE.mp h).1⟩
    refine le_trans ?_ (mangoldtSum_bounds hR).2
    unfold mangoldtSum
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
      div_nonneg vonMangoldt_nonneg (by positivity)))
    apply le_of_eq
    exact sum_congr rfl fun _ hp => by rw [vonMangoldt_apply_prime (Nat.mem_primesLE.mp hp).2]
  have h := sum_le_sum (s:=R.primesLE) (fun p hp => charge_est (Nat.mem_primesLE.mp hp).2)
  rw [sum_add_distrib, ←mul_sum] at h
  have ht := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum
    R.primesLE (fun i _ => by positivity)
  rw [feeP, ←add_assoc]
  exact h.trans (add_le_add hm (mul_le_mul_of_nonneg_left ht (by norm_num)))
end
end TwinEnergy
end

section
namespace TwinGram
open Filter Finset
open scoped Topology Classical
noncomputable section
variable {ι : Type} [Fintype ι]
open ArithmeticFunction TwinInteger TwinLines
open TwinBilinear (log_nat)
open TwinChen (reciprocals)
open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {K x m : ℕ}

def primesBetween (a b : ℕ) := (Ioc a b).filter Nat.Prime
end
end TwinGram

namespace TwinGram
open Filter Finset
open scoped Topology Classical
noncomputable section
variable {ι : Type} [Fintype ι]
open ArithmeticFunction TwinInteger TwinLines
open TwinBilinear (log_nat)
open TwinChen (reciprocals)
open scoped ArithmeticFunction ArithmeticFunction.Moebius
variable {K x m : ℕ}
open TwinEnergy (loadP psiP psi_low psi_high feeP feeP_pos charge_est)

def primeLog (R : ℕ) := ∑ p ∈ R.primesLE, Real.log p / p

lemma primeLog_err {R : ℕ} (hR : 0 < R) :
    |primeLog R - Real.log R| ≤ feeP := by
  have hl := psi_low hR
  have hu := psi_high hR
  have hb : primeLog R ≤ psiP R := by
    refine sum_le_sum fun p hp => ?_
    have ht : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) (by linarith) (by linarith)
  have h := sum_le_sum (s:=R.primesLE) (fun p hp => charge_est (Nat.mem_primesLE.mp hp).2)
  rw [sum_add_distrib,←mul_sum] at h
  have ht := (Real.summable_one_div_nat_rpow.mpr (by norm_num : (1:ℝ) < 3/2)).sum_le_tsum
    R.primesLE (fun i _ => by positivity)
  rw [abs_le]
  refine ⟨?_,by linarith only [hb,hu]⟩
  unfold psiP at hl
  unfold feeP primeLog
  linarith only [hl,h,ht]

lemma primeLog_interval {a b : ℕ} (h : a ≤ b) :
    (∑ p ∈ primesBetween a b, Real.log p / p) = primeLog b - primeLog a := by
  have hs : a.primesLE ⊆ b.primesLE := fun m hm =>
    Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp hm).1.trans h,(Nat.mem_primesLE.mp hm).2⟩
  have he : primesBetween a b = b.primesLE \ a.primesLE := by
    ext p
    rw [primesBetween,mem_filter,mem_Ioc,Finset.mem_sdiff,Nat.mem_primesLE,Nat.mem_primesLE]
    constructor
    · rintro ⟨⟨h₁,h₂⟩,hp⟩
      exact ⟨⟨h₂,hp⟩,fun h => h₁.not_ge h.1⟩
    · rintro ⟨⟨h₂,hp⟩,h₁⟩
      exact ⟨⟨lt_of_not_ge fun h => h₁ ⟨h,hp⟩,h₂⟩,hp⟩
  rw [primeLog,primeLog,he,sum_sdiff_eq_sub hs]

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
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)

/-- Limiting reciprocal sum for integers up to z^t with no prime divisor ≤ z. -/

def J (t : ℝ) := topNum true (t+1) + topNum false (t+1)

lemma J_begin (ht : t ≤ 1) : J t = 1 := by
  simp [J,top_begin _ (show t+1 ≤ 2 by linarith),start]

lemma J_cont : Continuous J :=
  ((top_cont true).comp (continuous_id'.add continuous_const)).add
    ((top_cont false).comp (continuous_id'.add continuous_const))

lemma J_deriv (ht : 1 < t) : HasDerivAt J (J (t-1)/t) t := by
  have hu : 2 < t+1 := by linarith
  have h := ((top_deriv true hu).add (top_deriv false hu)).comp_add_const t 1
  convert! h using 1
  simp only [J,sub_add_cancel,add_sub_cancel_right,Bool.not_true,Bool.not_false,
    profile,max_eq_left ht.le]
  ring

def area (f : ℝ → ℝ) (t : ℝ) := ∫ v in (0:ℝ)..t, f v

lemma area_cont {f : ℝ → ℝ} (hf : Continuous f) : Continuous (area f) :=
  intervalIntegral.continuous_primitive hf.intervalIntegrable 0

lemma area_deriv {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
    HasDerivAt (area f) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

def gap (t : ℝ) := t*J t - area J t - area J (t-1)

lemma gap_deriv (ht : 1 < t) : HasDerivAt gap 0 t := by
  have h := ((((hasDerivAt_id' t).mul (J_deriv ht)).sub
    (area_deriv J_cont t)).sub ((area_deriv J_cont (t-1)).comp_sub_const t 1))
  convert! h using 1
  rw [mul_div_cancel₀ _ (by linarith : t ≠ 0)]
  ring

lemma area_begin (ht : 0 ≤ t) (hu : t ≤ 1) : area J t = t := by
  have he : area J t = ∫ _ in (0:ℝ)..t, (1:ℝ) := by
    refine integral_congr fun u hv => ?_
    rw [Set.uIcc_of_le ht] at hv
    exact J_begin (hv.2.trans hu)
  rw [he,integral_const,smul_eq_mul,mul_one,sub_zero]

lemma gap_zero (ht : 1 ≤ t) : gap t = 0 := by
  have h1 : gap 1 = 0 := by
    rw [gap,J_begin (le_refl 1),area_begin zero_le_one le_rfl,sub_self,
      area_begin le_rfl zero_le_one]
    norm_num
  rcases ht.eq_or_lt with rfl|h
  · exact h1
  have hc : Continuous gap := ((continuous_id'.mul J_cont).sub (area_cont J_cont)).sub
    ((area_cont J_cont).comp (continuous_id'.sub continuous_const))
  obtain ⟨v,_,hv⟩ := exists_hasDerivAt_eq_slope gap (fun _ => 0) h
    hc.continuousOn (fun _ hu => gap_deriv hu.1)
  have he := (div_eq_iff (sub_pos.mpr h).ne').mp hv.symm
  simpa [h1] using he

theorem J_eq (ht : 0 ≤ t) :
    t*J t = area J t + area J (max (t-1) 0) := by
  rcases le_total t 1 with h|h
  · rw [J_begin h,area_begin ht h,max_eq_right (sub_nonpos.mpr h),
      area_begin le_rfl zero_le_one,add_zero,mul_one]
  rw [max_eq_left (sub_nonneg.mpr h)]
  have hh := gap_zero h
  unfold gap at hh
  linarith only [hh]

lemma J_diff (ht : 0 ≤ t) :
    |J t - 2*normC*(t+1)| ≤ TwinLinear.diff (t+1) := by
  obtain ⟨ha,hb⟩ := normal (show 0 ≤ t+1 by linarith)
  rw [J,TwinLinear.diff,abs_le]
  constructor <;> linarith only [ha,hb]

lemma J_upper (ht : 0 ≤ t) : J t ≤ 2*normC*(t+1) + 1 := by
  linarith only [(abs_le.mp (J_diff ht)).2,TwinInteger.diff_le_one (t+1)]

lemma J_lower (ht : 0 ≤ t) : 2*normC*(t+1) - 1 ≤ J t := by
  linarith only [(abs_le.mp (J_diff ht)).1,TwinInteger.diff_le_one (t+1)]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)

def limitN (z : ℕ) (t : ℝ) := cap (t * Real.log z)

def R (z : ℕ) (t : ℝ) := ∑ n ∈ sift z (limitN z t), 1/(n:ℝ)

def loc (z n : ℕ) := Real.log n / Real.log z

lemma loc_nn (z n : ℕ) : 0 ≤ loc z n :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma at_limit (hz : 0 < Real.log z) (hn : 0 < n) :
    n ≤ limitN z t ↔ loc z n ≤ t := by
  rw [limitN,below_cap hn,loc,div_le_iff₀ hz]

lemma R_begin (hz : 1 < z) (ht : 0 ≤ t) (hu : t ≤ 1) : R z t = 1 := by
  have hh : sift z (limitN z t) = {1} := by
    ext n
    rw [mem_sift,mem_singleton]
    constructor
    · rintro ⟨⟨hp,hi⟩,hf⟩
      by_contra hn
      have hh := (TwinInteger.free_iff (by omega : 1 < n)).mp hf
      have hb := (below_cap hp).mp hi
      have hl := Real.log_lt_log (by exact_mod_cast (show 0 < z by omega))
        (Nat.cast_lt.mpr (hh.trans_le (Nat.minFac_le (by omega))))
      exact hl.not_ge (hb.trans (mul_le_of_le_one_left (Real.log_natCast_nonneg _) hu))
    · rintro rfl
      exact ⟨⟨by decide,cap_pos (mul_nonneg ht (Real.log_natCast_nonneg _))⟩,Free.one _⟩
  simp [R,hh]

lemma R_upper (hz : 1 < z) (hl : 1 ≤ Real.log z) (ht : 0 ≤ t) : R z t ≤ t+2 := by
  have hh := mul_nonneg ht (Real.log_natCast_nonneg z)
  have h := TwinInteger.sift_harmonic (by omega : 0 < z) (cap_pos hh)
  apply le_of_mul_le_mul_right _ (by linarith : 0 < Real.log z)
  unfold R limitN
  linarith only [h,(cap_log hh).1,hl]

def stair (z : ℕ) (t : ℝ) (n : ℕ) :=
  (Set.Icc (loc z n) t).indicator (fun _ => 1/(n:ℝ))

lemma stair_int (ht : 0 ≤ t) (z n : ℕ) :
    IntervalIntegrable (stair z t n) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  exact MeasureTheory.IntegrableOn.indicator
    (MeasureTheory.integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc

lemma stair_area (ht : 0 ≤ t) (hu : t ≤ u) (z n : ℕ) :
    area (stair z u n) t = max (t-loc z n) 0 / n := by
  rw [area,integral_of_le ht,←MeasureTheory.integral_Icc_eq_integral_Ioc,stair,
    MeasureTheory.setIntegral_indicator measurableSet_Icc,Set.Icc_inter_Icc,
    MeasureTheory.setIntegral_const,smul_eq_mul,Real.volume_real_Icc,
    sup_eq_right.mpr (loc_nn z n),inf_eq_left.mpr hu,mul_one_div]

lemma R_eq_steps (hz : 0 < Real.log z) (t : ℝ) {u : ℝ} (hu : u ≤ t) :
    R z u = ∑ n ∈ sift z (limitN z t), stair z t n u := by
  have hh : sift z (limitN z u) = (sift z (limitN z t)).filter
      (fun n => u ∈ Set.Icc (loc z n) t) := by
    ext n
    simp only [mem_filter,mem_sift,Set.mem_Icc]
    constructor
    · rintro ⟨⟨hp,hq⟩,hf⟩
      have ha := (at_limit hz hp).mp hq
      exact ⟨⟨⟨hp,(at_limit hz hp).mpr (ha.trans hu)⟩,hf⟩,ha,hu⟩
    · rintro ⟨⟨⟨hp,_⟩,hf⟩,ha,_⟩
      exact ⟨⟨hp,(at_limit hz hp).mpr ha⟩,hf⟩
  rw [R,hh,sum_filter]
  exact sum_congr rfl fun _ _ => by rw [stair,Set.indicator_apply]

lemma R_int (hz : 0 < Real.log z) (ht : 0 ≤ t) :
    IntervalIntegrable (R z) volume 0 t := by
  apply IntervalIntegrable.congr (f:=∑ n ∈ sift z (limitN z t), stair z t n) ?_
    (IntervalIntegrable.sum _ (fun n _ => stair_int ht z n))
  rw [Set.uIoc_of_le ht]
  intro u hu
  rw [Finset.sum_apply,R_eq_steps hz t hu.2]

lemma R_area (hz : 0 < Real.log z) (ht : 0 ≤ t) (hu : t ≤ u) :
    area (R z) t = ∑ n ∈ sift z (limitN z u), max (t-loc z n) 0 / n := by
  have hh : area (R z) t =
      ∫ v in (0:ℝ)..t, ∑ n ∈ sift z (limitN z u), stair z u n v := by
    refine integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le ht] at hv
    exact R_eq_steps hz u (hv.2.trans hu)
  rw [hh,integral_finsetSum (f:=stair z u) (fun n _ => ?_)]
  · exact sum_congr rfl fun n _ => stair_area ht hu z n
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact MeasureTheory.IntegrableOn.indicator
      (MeasureTheory.integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)

def primePower (z x : ℕ) := ∑ d ∈ sift z x, (vonMangoldt d)/d

def cost := 10 + 2*feeP

lemma cost_pos : 0 < cost := by have := feeP_pos;unfold cost;positivity

lemma pp_above (hz : 0 < z) (hx : z ≤ x) :
    primePower z x ≤ Real.log x - Real.log z + 8 := by
  have hs : (sift z x).filter (fun d => 1 < d) ⊆ Ioc z x := by
    intro d hd
    obtain ⟨hm,hd⟩ := mem_filter.mp hd
    obtain ⟨⟨_,hu⟩,hf⟩ := mem_sift.mp hm
    exact mem_Ioc.mpr ⟨((TwinInteger.free_iff hd).mp hf).trans_le
      (Nat.minFac_le (by omega)),hu⟩
  have he : primePower z x ≤ ∑ d ∈ Ioc z x, (vonMangoldt d)/d := by
    rw [primePower,←sum_filter_of_ne (p:=fun d => 1 < d)]
    · exact sum_le_sum_of_subset_of_nonneg hs (fun d _ _ =>
        div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
    intro d hd h
    have hp := (mem_sift.mp hd).1.1
    by_contra! hh
    have : d = 1 := by omega
    simp [this,vonMangoldt_apply_one] at h
  have hi : Ioc z x = Ioc 0 x \ Ioc 0 z := by
    ext n
    rw [Finset.mem_sdiff,mem_Ioc,mem_Ioc,mem_Ioc]
    omega
  rw [hi,sum_sdiff_eq_sub (Ioc_subset_Ioc_right hx)] at he
  have ht := (mangoldtSum_bounds (hz.trans_le hx)).2
  have hl := (mangoldtSum_bounds hz).1
  unfold mangoldtSum at ht hl
  linarith only [ht,hl,he]

lemma pp_below (hz : 0 < z) (hx : z ≤ x) :
    Real.log x - Real.log z - 2*feeP ≤ primePower z x := by
  have hs : primesBetween z x ⊆ sift z x := by
    intro p hp
    obtain ⟨ha,hp⟩ := mem_filter.mp hp
    exact mem_sift.mpr ⟨⟨hp.pos,(mem_Ioc.mp ha).2⟩,(Free.prime_iff hp z).mpr (mem_Ioc.mp ha).1⟩
  have hh := sum_le_sum_of_subset_of_nonneg hs
    (f:=fun p : ℕ => (vonMangoldt p)/p) (fun _ _ _ => div_nonneg vonMangoldt_nonneg (by positivity))
  have he : (∑ p ∈ primesBetween z x, (vonMangoldt p)/p) =
      ∑ p ∈ primesBetween z x, Real.log p / p := by
    exact sum_congr rfl fun _ hp => by rw [vonMangoldt_apply_prime (mem_filter.mp hp).2]
  rw [he,primeLog_interval hx] at hh
  unfold primePower
  linarith only [hh,(abs_le.mp (primeLog_err (hz.trans_le hx))).1,
    (abs_le.mp (primeLog_err hz)).2]

lemma pp_zero (hx : x ≤ z) : primePower z x = 0 := by
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨⟨hp,hu⟩,hf⟩ := mem_sift.mp hd
  have hi : d = 1 := by
    by_contra h
    have hh := (TwinInteger.free_iff (by omega : 1 < d)).mp hf
    exact hh.not_ge ((Nat.minFac_le (by omega)).trans (hu.trans hx))
  rw [hi,vonMangoldt_apply_one,zero_div]

theorem pp_error (hz : 1 < z) (ht : 0 ≤ t) :
    |primePower z (limitN z t) - max (t-1) 0 * Real.log z| ≤ cost := by
  have hz' : 0 < z := by omega
  have hl : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hc := cap_log (mul_nonneg ht hl.le)
  unfold limitN
  rcases le_total 1 t with h|h
  · have hh : z ≤ cap (t*Real.log z) :=
      (below_cap hz').mpr (le_mul_of_one_le_left hl.le h)
    rw [max_eq_left (sub_nonneg.mpr h),abs_le,cost]
    constructor <;> linarith only [pp_above hz' hh,pp_below hz' hh,hc,feeP_pos]
  have hh : cap (t * Real.log z) ≤ z := by
    exact_mod_cast (Real.log_le_log_iff (Nat.cast_pos.mpr (cap_pos (mul_nonneg ht hl.le)))
      (Nat.cast_pos.mpr hz')).mp ((sub_nonneg.mp hc.1).trans (mul_le_of_le_one_left hl.le h))
  rw [pp_zero hh,max_eq_right (sub_nonpos.mpr h),zero_mul,sub_zero,abs_zero]
  exact cost_pos.le
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)

lemma factor_out (hz : 0 < Real.log z) (hm : 0 < m) (hd : 0 < d) :
    m*d ≤ limitN z t ↔ d ≤ limitN z (t-loc z m) := by
  rw [at_limit hz (Nat.mul_pos hm hd),at_limit hz hd,loc,loc,loc,Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity),add_div]
  constructor <;> intro h <;> linarith

lemma product_sift {a b : ℕ} (hm : m ∈ sift z x) (ha : a*b=m) :
    a ∈ sift z x ∧ Free z b ∧ 0 < b := by
  obtain ⟨⟨hp,hu⟩,hf⟩ := mem_sift.mp hm
  have had : a ∣ m := ⟨b,ha.symm⟩
  have hbd : b ∣ m := ⟨a,by rw [mul_comm,ha]⟩
  exact ⟨mem_sift.mpr ⟨⟨Nat.pos_of_dvd_of_pos had hp,(Nat.le_of_dvd hp had).trans hu⟩,
    hf.of_dvd had⟩,hf.of_dvd hbd,Nat.pos_of_dvd_of_pos hbd hp⟩

lemma divisor_swap (hz : 0 < Real.log z) (t : ℝ) (f : ℕ → ℕ → ℝ) :
    (∑ n ∈ sift z (limitN z t), ∑ d ∈ n.divisors, f n d) =
      ∑ m ∈ sift z (limitN z t), ∑ d ∈ sift z (limitN z (t-loc z m)), f (m*d) d := by
  rw [sum_sigma' _ (fun n : ℕ => n.divisors) f,
    sum_sigma' _ (fun m : ℕ => sift z (limitN z (t-loc z m))) (fun m d => f (m*d) d)]
  refine sum_bij' (fun q _ => ⟨q.1/q.2,q.2⟩) (fun r _ => ⟨r.1*r.2,r.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    have he := Nat.div_mul_cancel (Nat.mem_divisors.mp hd).1
    obtain ⟨hm,hf,hp⟩ := product_sift hn he
    refine mem_sigma.mpr ⟨hm,mem_sift.mpr ⟨⟨hp,?_⟩,hf⟩⟩
    exact (factor_out hz (mem_sift.mp hm).1.1 hp).mp (he.trans_le (mem_sift.mp hn).1.2)
  · rintro ⟨m,d⟩ h
    obtain ⟨hm,hd⟩ := mem_sigma.mp h
    obtain ⟨⟨hp,_⟩,hf⟩ := mem_sift.mp hm
    obtain ⟨⟨hd0,hdu⟩,hdf⟩ := mem_sift.mp hd
    exact mem_sigma.mpr ⟨mem_sift.mpr ⟨⟨Nat.mul_pos hp hd0,(factor_out hz hp hd0).mpr hdu⟩,
      hf.mul hdf⟩, Nat.mem_divisors.mpr ⟨dvd_mul_left d m,(Nat.mul_pos hp hd0).ne'⟩⟩
  · rintro ⟨n,d⟩ h
    have he := Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp h).2).1
    change (⟨n/d*d,d⟩ : Σ _ : ℕ, ℕ) = _
    rw [he]
  · rintro ⟨m,d⟩ h
    have hd : 0 < d := (mem_sift.mp (mem_sigma.mp h).2).1.1
    change (⟨m*d/d,d⟩ : Σ _ : ℕ, ℕ) = _
    rw [Nat.mul_div_cancel m hd]
  · rintro ⟨n,d⟩ h
    change f n d = f (n/d*d) d
    rw [Nat.div_mul_cancel (Nat.mem_divisors.mp (mem_sigma.mp h).2).1]

lemma log_sum (hz : 0 < Real.log z) (t : ℝ) :
    (∑ n ∈ sift z (limitN z t), Real.log n / n) =
    ∑ m ∈ sift z (limitN z t), primePower z (limitN z (t-loc z m)) / m := by
  simp_rw [←vonMangoldt_sum,sum_div]
  rw [divisor_swap hz t (fun n d => vonMangoldt d / (n:ℝ))]
  refine sum_congr rfl fun m _ => ?_
  rw [primePower,sum_div]
  exact sum_congr rfl fun d _ => by rw [Nat.cast_mul];ring
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)

lemma log_area (hz : 0 < Real.log z) (ht : 0 ≤ t) :
    (t*R z t-area (R z) t)*Real.log z =
      ∑ n ∈ sift z (limitN z t), Real.log n / n := by
  rw [R_area hz ht le_rfl,R,mul_sum,←sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hh := (mem_sift.mp hn).1
  have hu := (at_limit hz hh.1).mp hh.2
  rw [max_eq_left (sub_nonneg.mpr hu),loc]
  field_simp
  ring

lemma comp_error (hz : 1 < z) (hl : 0 < Real.log z) (ht : 0 ≤ t) :
    |t*R z t - area (R z) t - area (R z) (max (t-1) 0)| * Real.log z ≤ cost * R z t := by
  have hu : max (t-1) 0 ≤ t := max_le (by linarith) ht
  rw [←abs_of_pos hl,←abs_mul,sub_mul,log_area hl ht,log_sum hl,
    R_area hl (le_max_right _ _) hu,sum_mul,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [R,mul_sum]
  refine sum_le_sum fun m hm => ?_
  have hm' := (mem_sift.mp hm).1
  have h₁ := (at_limit hl hm'.1).mp hm'.2
  have h₂ : max (max (t-1) 0 - loc z m) 0 = max (t-loc z m-1) 0 := by
    have hd := loc_nn z m
    simp only [max_def];split_ifs <;> linarith
  rw [h₂,div_mul_eq_mul_div,←sub_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m),
    mul_one_div]
  exact div_le_div_of_nonneg_right (pp_error hz (sub_nonneg.mpr h₁)) (by positivity)

lemma approx_eq (hz : 1 < z) (hl : 1 ≤ Real.log z) (ht : 0 ≤ t) :
    |t*(R z t - J t) - (area (R z) t - area J t) -
      (area (R z) (max (t-1) 0) - area J (max (t-1) 0))| ≤ cost*(t+2)/Real.log z := by
  rw [mul_sub,J_eq ht,
    show t*R z t - (area J t + area J (max (t-1) 0)) - (area (R z) t-area J t) -
        (area (R z) (max (t-1) 0)-area J (max (t-1) 0)) =
      t*R z t-area (R z) t-area (R z) (max (t-1) 0) by ring,
    le_div_iff₀ (by linarith : 0 < Real.log z)]
  exact (comp_error hz (by linarith) ht).trans
    (mul_le_mul_of_nonneg_left (R_upper hz hl ht) cost_pos.le)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)

def Deviates (z : ℕ) (B : ℝ) := ∀ t : ℝ, 0 ≤ t → |R z t - J t| ≤ B*t^2

lemma dev_zero (hz : 1 < z) (ht : 0 ≤ t) (hu : t ≤ 1) : |R z t - J t| = 0 := by
  rw [R_begin hz ht hu,J_begin hu,sub_self,abs_zero]

lemma dev_start (hz : 1 < z) (hl : 1 ≤ Real.log z) : Deviates z 6 := by
  intro t ht
  rcases le_total t 1 with hu|hu
  · rw [dev_zero hz ht hu];positivity
  have h₁ : 0 ≤ R z t := sum_nonneg fun _ _ => by positivity
  have h₂ := mul_le_mul_of_nonneg_right TwinLinear.norm_bounds.2
    (show 0 ≤ t+1 by linarith)
  have h₃ := mul_nonneg norm_pos.le (show 0 ≤ t+1 by linarith)
  rw [abs_le]
  constructor <;> nlinarith only [h₁,h₂,h₃,J_lower ht,J_upper ht,
    R_upper hz hl ht,hu,mul_le_mul_of_nonneg_right hu ht]

lemma area_dev {B : ℝ} (hl : 0 < Real.log z) (h : Deviates z B) (ht : 0 ≤ t) :
    |area (R z) t - area J t| ≤ B*t^3/3 := by
  have hs := (R_int hl ht).sub (J_cont.intervalIntegrable 0 t)
  have hc : Continuous (fun v : ℝ => B*v^2) := by fun_prop
  have hi := hc.intervalIntegrable 0 t («μ»:=volume)
  have hh : (∫ v in (0:ℝ)..t, B*v^2) = B*t^3/3 := by
    rw [integral_const_mul,integral_pow]
    norm_num
    ring
  rw [area,area,←intervalIntegral.integral_sub (R_int hl ht) (J_cont.intervalIntegrable 0 t),
    ←hh,abs_le,←intervalIntegral.integral_neg]
  exact ⟨integral_mono_on ht hi.neg hs (fun v hv => (abs_le.mp (h v hv.1)).1),
    integral_mono_on ht hs hi (fun v hv => (abs_le.mp (h v hv.1)).2)⟩

lemma improve {B : ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log z)
    (hb : 0 ≤ B) (h : Deviates z B) :
    Deviates z (3*cost/Real.log z + (2/3)*B) := by
  have hl' : 0 < Real.log z := by linarith
  have hc := cost_pos
  intro t ht
  rcases le_total t 1 with hu|hu
  · rw [dev_zero hz ht hu];positivity
  have h₁ := area_dev hl' h ht
  have h₂ := area_dev hl' h (show 0 ≤ max (t-1) 0 from le_max_right _ _)
  have hpow : max (t-1) 0 ^ 3 ≤ t^3 := by
    exact pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) ht) 3
  have ha : t+2 ≤ 3*t^3 := by
    have hle := pow_le_pow_right₀ hu (by decide : 1 ≤ 3)
    rw [pow_one] at hle
    linarith
  have h₃ := (approx_eq hz hl ht).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left ha hc.le) hl'.le)
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
  rw [←abs_of_nonneg ht,←abs_mul,abs_of_nonneg ht,abs_le]
  rw [show t*((3*cost/Real.log z + (2/3)*B)*t^2) =
      cost*(3*t^3)/Real.log z + 2*B*t^3/3 by ring]
  rw [abs_le] at h₁ h₂ h₃
  constructor <;> linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hpow hb]

lemma iterate_dev (hz : 1 < z) (hl : 1 ≤ Real.log z) (n : ℕ) :
    Deviates z (9*cost/Real.log z + 6*(2/3)^n) := by
  have hc := cost_pos
  have hl' : 0 < Real.log z := by linarith
  induction n with
  | zero =>
    intro t ht
    refine (dev_start hz hl t ht).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [pow_zero,mul_one]
    exact le_add_of_nonneg_left (by positivity)
  | succ n ih =>
    convert improve hz hl (by positivity) ih using 1
    rw [pow_succ]
    ring

theorem reciprocal_error (hz : 1 < z) (hl : 1 ≤ Real.log z) (ht : 0 ≤ t) :
    |R z t - J t| ≤ (9*cost/Real.log z)*t^2 := by
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2/3 by norm_num) (by norm_num)
  have he := (((hh.const_mul 6).const_add (9*cost/Real.log z)).mul_const (t^2))
  rw [mul_zero,add_zero] at he
  exact ge_of_tendsto he (Eventually.of_forall fun n => iterate_dev hz hl n t ht)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)

theorem R_limit {Z : ℕ → ℕ} {f : ℕ → ℝ} (hz : Tendsto Z atTop atTop)
    (hf : Tendsto f atTop (𝓝 t)) (hn : ∀ᶠ n in atTop, 0 ≤ f n) :
    Tendsto (fun n => R (Z n) (f n)) atTop (𝓝 (J t)) := by
  have hlog := log_nat.comp hz
  have hu := ((tendsto_const_nhds (x:=9*cost)).div_atTop hlog).mul (hf.pow 2)
  rw [zero_mul] at hu
  have hd : Tendsto (fun n => R (Z n) (f n) - J (f n)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
    filter_upwards [hz.eventually_gt_atTop 1,hlog.eventually_ge_atTop 1,hn] with n ha hb hc
    exact reciprocal_error ha hb hc
  simpa using hd.add (J_cont.continuousAt.tendsto.comp hf)

lemma R_id (hz : 0 < Real.log z) (hx : 0 < x) :
    R z (loc z x) = ∑ m ∈ sift z x, 1/(m:ℝ) := by
  have hh : sift z (limitN z (loc z x)) = sift z x := by
    ext n
    rw [mem_sift,mem_sift]
    by_cases hp : 0 < n
    · rw [at_limit hz hp,loc,loc,div_le_div_iff_of_pos_right hz,
        Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_le]
    · simp [hp]
  rw [R,hh]

theorem reciprocal_limit {Z X : ℕ → ℕ} (hz : Tendsto Z atTop atTop)
    (hx : ∀ᶠ n in atTop, 0 < X n)
    (ht : Tendsto (fun n => Real.log (X n)/Real.log (Z n)) atTop (𝓝 t)) :
    Tendsto (fun n => ∑ m ∈ sift (Z n) (X n), 1/(m:ℝ)) atTop (𝓝 (J t)) := by
  refine (R_limit hz ht (Eventually.of_forall fun n => loc_nn (Z n) (X n))).congr' ?_
  filter_upwards [(log_nat.comp hz).eventually_gt_atTop 0,hx] with n hl hn
  exact R_id hl hn
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)

def ratio (v : ℝ) := 1-2/v

def upper (r : ℝ) := 2*r+(2/3)*r^3+(8/15)*r^5

def slope (r : ℝ) := 2+2*r^2+(8/3)*r^4

lemma ratio_deriv {v : ℝ} (hv : 0 < v) : HasDerivAt ratio (2/v^2) v := by
  convert! (((hasDerivAt_const v (2:ℝ)).div (hasDerivAt_id' v) hv.ne').const_sub (1:ℝ)) using 1
  ring

lemma upper_deriv (r : ℝ) : HasDerivAt upper (slope r) r := by
  have h := hasDerivAt_id' r
  convert! (((h.const_mul 2).add ((h.pow 3).const_mul (2/3))).add
    ((h.pow 5).const_mul (8/15))) using 1
  unfold slope
  norm_num
  ring

def saving (v : ℝ) := upper (ratio v) - Real.log (v-1)

def change (v : ℝ) := slope (ratio v)*(2/v^2) - 1/(v-1)

lemma saving_deriv {v : ℝ} (hv : 2 ≤ v) : HasDerivAt saving (change v) v :=
  ((upper_deriv (ratio v)).comp v (ratio_deriv (by linarith))).sub
    (((hasDerivAt_id' v).sub_const 1).log (by dsimp;linarith))

lemma slope_check {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    2 ≤ slope r * (1-r^2) := by
  have hh : 0 ≤ 1-4*r^2 := by nlinarith
  unfold slope
  linarith only [mul_nonneg (show 0 ≤ r^4 by positivity) hh]

lemma change_nn {v : ℝ} (hv : v ∈ Set.Icc (2:ℝ) 4) : 0 ≤ change v := by
  have hp : 0 < v := by linarith [hv.1]
  have hl : 0 ≤ ratio v := sub_nonneg.mpr ((div_le_one hp).mpr hv.1)
  have hu : ratio v ≤ 1/2 := by
    unfold ratio
    rw [sub_le_comm,le_div_iff₀ hp]
    linarith [hv.2]
  have h := slope_check hl hu
  have he : (1-ratio v^2)*v^2 = 4*(v-1) := by unfold ratio;field_simp;ring
  have hh := mul_le_mul_of_nonneg_right h (sq_nonneg v)
  rw [mul_assoc,he] at hh
  have h1 : 0 < v-1 := by linarith [hv.1]
  rw [change,sub_nonneg,←mul_div_assoc,div_le_div_iff₀ h1 (by positivity)]
  linarith only [hh]

theorem log_major {v : ℝ} (hv : v ∈ Set.Icc (2:ℝ) 4) :
    Real.log (v-1) ≤ upper (ratio v) := by
  have hz : saving 2 = 0 := by norm_num [saving,upper,ratio]
  rw [←sub_nonneg]
  change 0 ≤ saving v
  rcases hv.1.eq_or_lt with he|he
  · rw [←he,hz]
  have hh : ContinuousOn saving (Set.Icc 2 v) :=
    fun t ht => (saving_deriv ht.1).continuousAt.continuousWithinAt
  obtain ⟨t,ht,ht'⟩ := exists_hasDerivAt_eq_slope saving change he hh
    (fun t ht => saving_deriv ht.1.le)
  have h₀ := change_nn (show t ∈ Set.Icc (2:ℝ) 4 from ⟨ht.1.le,ht.2.le.trans hv.2⟩)
  rw [ht',hz,sub_zero,le_div_iff₀ (by linarith),zero_mul] at h₀
  exact h₀
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)

def poly (r : ℝ) :=
  16/5*r + 3/5*r^2 + 2/5*r^3 + 2/15*r^4 + 8/75*r^5

def pSlope (r : ℝ) := 16/5 + 6/5*r + 6/5*r^2 + 8/15*r^3 + 8/15*r^4

lemma poly_deriv (r : ℝ) : HasDerivAt poly (pSlope r) r := by
  have h := hasDerivAt_id' r
  convert! (((((h.const_mul (16/5)).add ((h.pow 2).const_mul (3/5))).add
    ((h.pow 3).const_mul (2/5))).add ((h.pow 4).const_mul (2/15))).add
    ((h.pow 5).const_mul (8/75))) using 1
  unfold pSlope
  norm_num
  ring

def integrand (v : ℝ) := upper (ratio v) / v

def primitive (v : ℝ) := 16/5 * Real.log v - poly (ratio v)

lemma primitive_diff {v : ℝ} (hv : 0 < v) :
    HasDerivAt primitive (integrand v) v := by
  have he (r : ℝ) : upper r = 16/5 - pSlope r*(1-r) := by unfold upper pSlope;ring
  convert! (((Real.hasDerivAt_log hv.ne').const_mul (16/5)).sub
    ((poly_deriv _).comp v (ratio_deriv hv))) using 1
  rw [integrand,he,show 1-ratio v = 2/v by unfold ratio;ring]
  ring

lemma integrated : (∫ v in (2:ℝ)..4, profile false v) ≤ 0.4065 := by
  have h : (2:ℝ) ≤ 4 := by norm_num
  have hc : ContinuousOn integrand (Set.uIcc 2 4) := by
    rw [Set.uIcc_of_le h]
    have hn : ∀ v ∈ Set.Icc (2:ℝ) 4, v ≠ 0 := fun v hv => by linarith [hv.1]
    unfold integrand upper ratio
    fun_prop (disch:=intro v hv; exact hn v hv)
  have hh := integral_mono_on h ((profile_cont false).intervalIntegrable 2 4)
    (hc.intervalIntegrable («μ»:=volume)) (fun v hv => by
      rw [profile,max_eq_left (by linarith [hv.1] : 1 ≤ v),
        TwinChen.lower_log hv.1 hv.2,integrand]
      exact div_le_div_of_nonneg_right (log_major hv) (by linarith [hv.1]))
  have hd : ∀ v ∈ Set.uIcc (2:ℝ) 4, HasDerivAt primitive (integrand v) v := by
    rw [Set.uIcc_of_le h]
    exact fun v hv => primitive_diff (by linarith [hv.1])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable] at hh
  refine hh.trans ?_
  rw [primitive,primitive,show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
  norm_num [poly,ratio]
  linarith only [Real.log_two_lt_d9]

theorem norm_sharp : normC ≤ 0.2813 := by
  have h := TwinLinear.increment true (by norm_num : (2:ℝ) ≤ 3)
    (by norm_num : (2:ℝ) ≤ 5)
  rw [TwinLinear.flat (by norm_num : (3:ℝ) ≤ 3),Bool.not_true,show (3:ℝ)-1=2 by norm_num,
    show (5:ℝ)-1=4 by norm_num] at h
  linarith only [h,integrated,(normal (by norm_num : (0:ℝ) ≤ 5)).2]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}

lemma decay (n : ℕ) (ht : n+2 ≤ t) :
    TwinLinear.diff t ≤ 1/((n+1).factorial:ℝ) := by
  induction n generalizing t with
  | zero => simpa using TwinInteger.diff_le_one t
  | succ n ih =>
    push_cast at ht
    have hs := TwinInteger.diff_step (by linarith : 2 ≤ t) (A:=1/((n+1).factorial:ℝ))
      (fun v hv => ih (by linarith [hv.1]))
    rw [Nat.factorial_succ,Nat.cast_mul]
    refine (le_div_iff₀ (by positivity)).mpr ?_
    rw [←mul_assoc]
    apply (le_div_iff₀ (by positivity : 0 < ((n+1).factorial:ℝ))).mp
    refine le_trans ?_ hs
    rw [mul_comm,Nat.cast_add,Nat.cast_add,Nat.cast_one]
    exact mul_le_mul_of_nonneg_right (by linarith) (TwinLinear.diff_nonneg _)
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

def slice (z k : ℕ) (t : ℝ) := (sift z (limitN z t)).filter (Nat.IsAlmostPrime k)

def H (z k : ℕ) (t : ℝ) := ∑ n ∈ slice z k t, 1/(n:ℝ)

lemma slice_mem : n ∈ slice z k t ↔ n ∈ sift z (limitN z t) ∧ Nat.IsAlmostPrime k n :=
  mem_filter

lemma H_nn (z k : ℕ) (t : ℝ) : 0 ≤ H z k t := sum_nonneg fun _ _ => by positivity

lemma H_le (z k : ℕ) (t : ℝ) : H z k t ≤ R z t :=
  sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity

lemma H_zero (z : ℕ) (ht : 0 ≤ t) : H z 0 t = 1 := by
  have hh : slice z 0 t = {1} := by
    ext n
    rw [slice_mem,Nat.isAlmostPrime_zero_iff,mem_singleton]
    refine ⟨And.right,?_⟩
    rintro rfl
    exact ⟨mem_sift.mpr ⟨⟨by decide,cap_pos (mul_nonneg ht
      (Real.log_natCast_nonneg _))⟩,Free.one _⟩,rfl⟩
  simp [H,hh]

lemma H_steps (hz : 0 < Real.log z) (k : ℕ) (t : ℝ) {u : ℝ} (hu : u ≤ t) :
    H z k u = ∑ n ∈ slice z k t, stair z t n u := by
  have hh : slice z k u = (slice z k t).filter (fun n => u ∈ Set.Icc (loc z n) t) := by
    ext n
    simp only [mem_filter,slice_mem,mem_sift,Set.mem_Icc]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,hf⟩,he⟩
      have ha := (at_limit hz hp).mp hq
      exact ⟨⟨⟨⟨hp,(at_limit hz hp).mpr (ha.trans hu)⟩,hf⟩,he⟩,ha,hu⟩
    · rintro ⟨⟨⟨⟨hp,_⟩,hf⟩,he⟩,ha,_⟩
      exact ⟨⟨⟨hp,(at_limit hz hp).mpr ha⟩,hf⟩,he⟩
  rw [H,hh,sum_filter]
  exact sum_congr rfl fun _ _ => by rw [stair,Set.indicator_apply]

lemma H_int (hz : 0 < Real.log z) (k : ℕ) (ht : 0 ≤ t) :
    IntervalIntegrable (H z k) volume 0 t := by
  apply IntervalIntegrable.congr (f:=∑ n ∈ slice z k t, stair z t n) ?_
    (IntervalIntegrable.sum _ (fun n _ => stair_int ht z n))
  rw [Set.uIoc_of_le ht]
  intro u hu
  rw [Finset.sum_apply,H_steps hz k t hu.2]

lemma H_area (hz : 0 < Real.log z) (k : ℕ) (ht : 0 ≤ t) (hu : t ≤ u) :
    area (H z k) t = ∑ n ∈ slice z k u, max (t-loc z n) 0 / n := by
  have hh : area (H z k) t =
      ∫ v in (0:ℝ)..t, ∑ n ∈ slice z k u, stair z u n v := by
    refine integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le ht] at hv
    exact H_steps hz k u (hv.2.trans hu)
  rw [hh,integral_finsetSum (f:=stair z u) (fun n _ => ?_)]
  · exact sum_congr rfl fun n _ => stair_area ht hu z n
  · rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
    exact MeasureTheory.IntegrableOn.indicator
      (MeasureTheory.integrableOn_const (hs:=isCompact_Icc.measure_lt_top.ne)) measurableSet_Icc

lemma H_log (hz : 0 < Real.log z) (k : ℕ) (ht : 0 ≤ t) :
    (t*H z k t-area (H z k) t)*Real.log z =
      ∑ n ∈ slice z k t, Real.log n / n := by
  rw [H_area hz k ht le_rfl,H,mul_sum,←sum_sub_distrib,sum_mul]
  refine sum_congr rfl fun n hn => ?_
  have hh := (mem_sift.mp (slice_mem.mp hn).1).1
  have hu := (at_limit hz hh.1).mp hh.2
  rw [max_eq_left (sub_nonneg.mpr hu),loc]
  field_simp
  ring
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

def thetaSlice (z : ℕ) (t : ℝ) := ∑ d ∈ slice z 1 t, Real.log d / d

lemma thetaSlice_nn (z : ℕ) (t : ℝ) : 0 ≤ thetaSlice z t :=
  sum_nonneg fun _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)

lemma thetaSlice_lower (hz : 1 < z) (ht : 1 ≤ t) :
    (t-1)*Real.log z - cost ≤ thetaSlice z t := by
  have hz' : 0 < z := by omega
  have hl : 0 < Real.log z := Real.log_pos (by exact_mod_cast hz)
  have hc := cap_log (mul_nonneg (by linarith : 0 ≤ t) hl.le)
  have hx : z ≤ limitN z t := (below_cap hz').mpr (le_mul_of_one_le_left hl.le ht)
  have he : slice z 1 t = primesBetween z (limitN z t) := by
    ext p
    rw [slice_mem,mem_sift,Nat.isAlmostPrime_one_iff,primesBetween,mem_filter,mem_Ioc]
    exact ⟨fun ⟨⟨⟨_,hh⟩,hf⟩,hp⟩ => ⟨⟨(Free.prime_iff hp z).mp hf,hh⟩,hp⟩,
      fun ⟨⟨hu,hh⟩,hp⟩ => ⟨⟨⟨hp.pos,hh⟩,(Free.prime_iff hp z).mpr hu⟩,hp⟩⟩
  rw [thetaSlice,he,primeLog_interval hx,cost]
  unfold limitN at *
  linarith only [hc,(abs_le.mp (primeLog_err (hz'.trans_le hx))).1,
    (abs_le.mp (primeLog_err hz')).2]

lemma thetaSlice_bound (hz : 1 < z) (t : ℝ) :
    max (t-1) 0 * Real.log z ≤ thetaSlice z t + cost := by
  rcases le_total 1 t with h|h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    linarith only [thetaSlice_lower hz h]
  rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
  exact add_nonneg (thetaSlice_nn _ _) cost_pos.le

lemma H_swap (hz : 0 < Real.log z) (k : ℕ) (t : ℝ) :
    (∑ m ∈ slice z k t, thetaSlice z (t-loc z m) / m) ≤
      ∑ n ∈ slice z (k+1) t, Real.log n / n := by
  let f := fun (n d : ℕ) => if Nat.IsAlmostPrime (k+1) n then vonMangoldt d/(n:ℝ) else 0
  have hf (n d : ℕ) : 0 ≤ f n d := by
    unfold f
    split
    · exact div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
    exact le_rfl
  have he : (∑ n ∈ slice z (k+1) t, Real.log n / n) =
      ∑ n ∈ sift z (limitN z t), ∑ d ∈ n.divisors, f n d := by
    rw [slice,sum_filter]
    refine sum_congr rfl fun n _ => ?_
    by_cases h : Nat.IsAlmostPrime (k+1) n
    · simp only [f,if_pos h,←sum_div,vonMangoldt_sum]
    simp [f,h]
  rw [he,divisor_swap hz t f]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (Nat.IsAlmostPrime k) _)
    (fun i _ _ => sum_nonneg fun d _ => hf (i*d) d))
  refine sum_le_sum fun m hm => ?_
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (Nat.IsAlmostPrime 1) _)
    (fun d _ _ => hf (m*d) d))
  rw [thetaSlice,sum_div]
  apply le_of_eq
  refine sum_congr rfl fun d hd => ?_
  have h := (mem_filter.mp hm).2.mul (mem_filter.mp hd).2
  rw [show f (m*d) d = _ from if_pos h,
    vonMangoldt_apply_prime (Nat.isAlmostPrime_one_iff.mp (mem_filter.mp hd).2),Nat.cast_mul]
  ring
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

lemma H_step (hz : 1 < z) (hl : 1 ≤ Real.log z) (k : ℕ) (ht : 1 ≤ t) :
    area (H z k) (t-1) ≤ t*H z (k+1) t - area (H z (k+1)) t + (t+2)*cost/Real.log z := by
  have ht' : 0 ≤ t := by linarith
  have hl' : 0 < Real.log z := by linarith
  apply (mul_le_mul_iff_left₀ hl').mp
  rw [add_mul,div_mul_cancel₀ _ hl'.ne',H_log hl' _ ht']
  refine le_trans ?_ (add_le_add (H_swap hl' k t)
    (mul_le_mul_of_nonneg_right ((H_le z k t).trans (R_upper hz hl ht')) cost_pos.le))
  rw [H_area hl' k (by linarith : 0 ≤ t-1) (show t-1 ≤ t by linarith),H,sum_mul,sum_mul,
    ←sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,one_mul,←add_div,
    show t-1-loc z m = t-loc z m-1 by ring]
  exact div_le_div_of_nonneg_right (thetaSlice_bound hz _) (Nat.cast_nonneg _)

def Minor (f : ℝ → ℝ) (z k : ℕ) (B : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → f t - H z k t ≤ B*t^2

lemma area_minor {f : ℝ → ℝ} (hl : 0 < Real.log z) (hf : Continuous f)
    (h : Minor f z k a) (ht : 0 ≤ t) :
    area f t - area (H z k) t ≤ a*t^3/3 := by
  have hs := (hf.intervalIntegrable 0 t).sub (H_int hl k ht)
  have hc : Continuous (fun v : ℝ => a*v^2) := by fun_prop
  have hh : (∫ v in (0:ℝ)..t, a*v^2) = a*t^3/3 := by
    rw [integral_const_mul,integral_pow]
    norm_num
    ring
  rw [area,area,←intervalIntegral.integral_sub (hf.intervalIntegrable 0 t) (H_int hl k ht),←hh]
  exact integral_mono_on ht hs (hc.intervalIntegrable _ _) fun v hv => h v hv.1

def Delayed (f g : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → t*f t - area f t ≤ area g (t-1)

lemma H_improve {f g : ℝ → ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log z)
    (hf : Continuous f) (hg : Continuous g) (hd : Delayed f g)
    (hf0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ 0)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Minor f z (k+1) a) (h' : Minor g z k b) :
    Minor f z (k+1) (3*cost/Real.log z + a/3 + b/3) := by
  intro t ht
  have hl' : 0 < Real.log z := by linarith
  have hc := cost_pos
  rcases le_total t 1 with hu|hu
  · exact (sub_nonpos.mpr ((hf0 t ht hu).trans (H_nn _ _ _))).trans (by positivity)
  have h₁ := area_minor hl' hf h ht
  have h₂ := area_minor hl' hg h' (show 0 ≤ t-1 by linarith)
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith : 0 ≤ t-1) (by linarith : t-1 ≤ t) 3) hb
  have hc' : t+2 ≤ 3*t^3 := by
    have he := pow_le_pow_right₀ hu (by decide : 1 ≤ 3)
    rw [pow_one] at he
    linarith
  have h₄ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' hc.le) hl'.le
  apply le_of_mul_le_mul_left _ (by linarith : 0 < t)
  rw [show t*((3*cost/Real.log z + a/3 + b/3)*t^2) =
      (3*t^3)*cost/Real.log z + a*t^3/3 + b*t^3/3 by ring]
  linarith only [h₁,h₂,h₃,h₄,H_step hz hl k hu,hd t hu]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

lemma H_minor {f g : ℝ → ℝ} (hz : 1 < z) (hl : 1 ≤ Real.log z)
    (hf : Continuous f) (hg : Continuous g) (hd : Delayed f g)
    (hf0 : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → f t ≤ 0)
    (hfg : ∀ t : ℝ, 1 ≤ t → f t ≤ 2*t^2)
    (hb : 0 ≤ b) (h' : Minor g z k b) :
    Minor f z (k+1) (6*cost/Real.log z + b) := by
  let a := 6*cost/Real.log z + b
  have hl' : 0 < Real.log z := by linarith
  have hc := cost_pos
  have ha : 0 ≤ a := by unfold a;positivity
  have hi (n : ℕ) : Minor f z (k+1) (a+2*(1/3)^n) := by
    induction n with
    | zero =>
      intro t ht
      rw [pow_zero,mul_one]
      have hh : f t ≤ 2*t^2 := by
        rcases le_total t 1 with h|h
        · exact (hf0 t ht h).trans (by positivity)
        exact hfg _ h
      exact ((sub_le_self _ (H_nn _ _ _)).trans hh).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
    | succ n ih =>
      have h := H_improve hz hl hf hg hd hf0 (by positivity) hb ih h'
      intro t ht
      refine (h t ht).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      rw [pow_succ]
      unfold a
      rw [mul_div_assoc (6:ℝ),mul_div_assoc (3:ℝ)]
      linarith only [hb,div_pos hc hl']
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 1/3 by norm_num) (by norm_num)
  intro t ht
  have he := ((hh.const_mul 2).const_add a).mul_const (t^2)
  rw [mul_zero,add_zero] at he
  exact ge_of_tendsto he (Eventually.of_forall fun n => hi n t ht)

lemma delayed_of_deriv {f g f' : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (ha : 1 ≤ a) (hf0 : ∀ t : ℝ, t ≤ a → f t = 0)
    (hg0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g t)
    (hf' : ∀ t : ℝ, a < t → HasDerivAt f (f' t) t)
    (hd : ∀ t : ℝ, a < t → t*f' t ≤ g (t-1)) :
    Delayed f g := by
  let D := fun t => t*f t - area f t - area g (t-1)
  have hh (t : ℝ) (ht : 1 ≤ t) (hu : t ≤ a) : D t ≤ 0 := by
    have hs : area f t = 0 := by
      suffices area f t = ∫ _ in (0:ℝ)..t, (0:ℝ) by simpa
      apply integral_congr
      intro v hv
      rw [Set.uIcc_of_le (by linarith : (0:ℝ) ≤ t)] at hv
      exact hf0 v (hv.2.trans hu)
    have h₁ : 0 ≤ area g (t-1) :=
      integral_nonneg (by linarith) (fun v hv => hg0 v hv.1)
    unfold D
    rw [hf0 t hu,hs,mul_zero]
    linarith
  intro t ht
  apply sub_nonpos.mp
  rcases le_total t a with hu|hu
  · exact hh t ht hu
  have hc : Continuous D :=
    ((continuous_id.mul hf).sub (area_cont hf)).sub
      ((area_cont hg).comp (continuous_id.sub continuous_const))
  have hm : AntitoneOn D (Set.Ici a) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f':=fun v => v*f' v - g (v-1))
      (convex_Ici a) hc.continuousOn ?_ ?_
    · rw [interior_Ici]
      intro v hv
      apply HasDerivAt.hasDerivWithinAt
      have he := ((((hasDerivAt_id' v).mul (hf' v hv)).sub
        (area_deriv hf v)).sub ((area_deriv hg (v-1)).comp_sub_const v 1))
      convert! he using 1
      ring
    rw [interior_Ici]
    exact fun v hv => sub_nonpos.mpr (hd v hv)
  exact (hm (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu).trans (hh a ha le_rfl)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

def logPlus (t : ℝ) := Real.log (max 1 t)

lemma logPlus_zero (ht : t ≤ 1) : logPlus t = 0 := by
  rw [logPlus,max_eq_left ht,Real.log_one]

lemma logPlus_nn (t : ℝ) : 0 ≤ logPlus t := Real.log_nonneg (le_max_left _ _)

lemma logPlus_cont : Continuous logPlus :=
  (continuous_const.max continuous_id).log fun x =>
    (lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (le_max_left _ x)).ne'

lemma logPlus_delay : Delayed logPlus (fun _ => 1) := by
  refine delayed_of_deriv (a:=1) (f':=fun t => t⁻¹) logPlus_cont continuous_const le_rfl
    (fun _ ht => logPlus_zero ht) (fun _ _ => zero_le_one) ?_ ?_
  · intro t ht
    refine (Real.hasDerivAt_log (by linarith : t ≠ 0)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with u hu
    rw [logPlus,max_eq_right (le_of_lt hu)]
  intro t ht
  exact le_of_eq (mul_inv_cancel₀ (by linarith))

lemma prime_minor (hz : 1 < z) (hl : 1 ≤ Real.log z) :
    Minor logPlus z 1 (6*cost/Real.log z) := by
  rw [←add_zero (6*cost/Real.log z)]
  refine H_minor (k:=0) hz hl logPlus_cont continuous_const logPlus_delay
    (fun _ _ ht => (logPlus_zero ht).le) ?_ le_rfl ?_
  · intro t ht
    rw [logPlus,max_eq_right ht]
    nlinarith only [Real.log_le_sub_one_of_pos (by linarith : 0 < t),ht]
  intro t ht
  rw [H_zero z ht]
  simp

def logTail (r : ℝ) := r + r^2/2 + r^3/3 + r^4/2

def extra (r : ℝ) := Real.log (1-r) + logTail r

lemma extra_diff {r : ℝ} (hr : r ≤ 1/2) :
    HasDerivAt extra (r^3*(1-2*r)/(1-r)) r := by
  have h := hasDerivAt_id' r
  have hh : 0 < 1-r := by linarith
  have he := (h.const_sub 1).log hh.ne'
  convert! he.add (((h.add ((h.pow 2).div_const 2)).add ((h.pow 3).div_const 3)).add
    ((h.pow 4).div_const 2)) using 1
  norm_num
  field_simp
  ring

theorem log_tail_lower {r : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1/2) :
    0 ≤ Real.log (1-r) + logTail r := by
  have hm : MonotoneOn extra (Set.Icc 0 (1/2)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun v => v^3*(1-2*v)/(1-v))
      (convex_Icc 0 (1/2)) (fun v hv => (extra_diff hv.2).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun v hv => (extra_diff hv.2.le).hasDerivWithinAt
    rw [interior_Icc]
    intro v hv
    exact div_nonneg (mul_nonneg (pow_nonneg hv.1.le 3)
      (by linarith [hv.2])) (by linarith [hv.2])
  have h := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hr,hu⟩ hr
  rw [show extra 0 = 0 by norm_num [extra,logTail]] at h
  exact h
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

def correction (v : ℝ) := v + v^2/4 + v^3/9 + v^4/8

def antider (t : ℝ) := Real.log t ^ 2/2 + correction (1/t)

def twoLow (t : ℝ) := antider (max 2 t) - antider 2

def twoDiff (t : ℝ) := (Real.log t - logTail (1/t)) / t

lemma correction_deriv (r : ℝ) :
    HasDerivAt correction (1 + r/2 + r^2/3 + r^3/2) r := by
  have h := hasDerivAt_id' r
  convert! (((h.add ((h.pow 2).div_const 4)).add ((h.pow 3).div_const 9)).add
    ((h.pow 4).div_const 8)) using 1
  norm_num
  ring

lemma antider_deriv (ht : 0 < t) : HasDerivAt antider (twoDiff t) t := by
  have h : HasDerivAt (fun t : ℝ => 1/t) (-(1/t^2)) t := by
    simpa [one_div,inv_pow] using hasDerivAt_inv ht.ne'
  have hh := ((Real.hasDerivAt_log ht.ne').pow 2).div_const (2:ℝ)
  convert! hh.add ((correction_deriv _).comp t h) using 1
  unfold twoDiff logTail
  norm_num
  field_simp
  ring

lemma twoLow_deriv (ht : 2 < t) : HasDerivAt twoLow (twoDiff t) t := by
  refine ((antider_deriv (by linarith : 0 < t)).sub_const (antider 2)).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds ht] with u hu
  rw [twoLow,max_eq_right (le_of_lt hu)]

lemma twoLow_cont : Continuous twoLow := by
  suffices Continuous (fun t : ℝ => antider (max 2 t)) from this.sub continuous_const
  rw [continuous_iff_continuousAt]
  intro t
  have hh : 0 < max (2:ℝ) t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  exact (antider_deriv hh).continuousAt.comp
    (continuous_const.max continuous_id).continuousAt

lemma twoLow_zero (ht : t ≤ 2) : twoLow t = 0 := by
  rw [twoLow,max_eq_left ht,sub_self]

lemma twoLow_delay : Delayed twoLow logPlus := by
  refine delayed_of_deriv (a:=2) twoLow_cont logPlus_cont (by norm_num)
    (fun _ ht => twoLow_zero ht) (fun _ _ => logPlus_nn _) (fun _ ht => twoLow_deriv ht) ?_
  intro t ht
  have ht' : 0 < t := by linarith
  have hu : 1/t ≤ 1/2 := (div_le_div_of_nonneg_left zero_le_one (by norm_num) ht.le)
  have hh := log_tail_lower (by positivity) hu
  rw [show 1-1/t = (t-1)/t by field_simp,Real.log_div (by linarith) ht'.ne'] at hh
  rw [twoDiff,mul_div_cancel₀ _ ht'.ne',logPlus,max_eq_right (by linarith)]
  linarith only [hh]

lemma twoLow_growth (ht : 1 ≤ t) : twoLow t ≤ 2*t^2 := by
  rcases le_total t 2 with h|h
  · rw [twoLow_zero h];positivity
  have ht' : 0 < t := by linarith
  have hu : 1/t ≤ 1/2 := div_le_div_of_nonneg_left zero_le_one (by norm_num) h
  have hc : MonotoneOn correction (Set.Ici 0) := by
    intro u hu v hv h
    unfold correction
    have : 0 ≤ u := hu
    gcongr
  have hh := hc (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (by norm_num)) hu
  have hw : Real.log t ^ 2 ≤ t^2 :=
    pow_le_pow_left₀ (Real.log_nonneg ht) (by linarith only [Real.log_le_sub_one_of_pos ht']) _
  rw [twoLow,max_eq_right h,antider,antider]
  linarith only [hh,hw,sq_nonneg t,sq_nonneg (Real.log 2)]

theorem semi_minor (hz : 1 < z) (hl : 1 ≤ Real.log z) :
    Minor twoLow z 2 (12*cost/Real.log z) := by
  rw [show 12*cost/Real.log z = 6*cost/Real.log z+6*cost/Real.log z by ring]
  exact H_minor hz hl twoLow_cont logPlus_cont twoLow_delay
    (fun _ _ ht => (twoLow_zero (by linarith)).le) (fun _ => twoLow_growth)
    (by have := cost_pos;positivity) (prime_minor hz hl)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

lemma log_six : 1.79175 < Real.log 6 := by
  rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  linarith only [Real.log_two_gt_d9,Real.log_three_gt_d9]

lemma sixth_val : 0.9549 < twoLow 6 := by
  have h₁ : (1.79175:ℝ)^2 ≤ Real.log 6 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) log_six.le _
  have h₂ : Real.log 2 ^ 2 ≤ (0.69315:ℝ)^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) (by linarith [Real.log_two_lt_d9]) _
  rw [twoLow,max_eq_right (by norm_num : (2:ℝ) ≤ 6)]
  unfold antider correction
  linarith only [h₁,h₂]

theorem two_slice_lower :
    ∀ᶠ z : ℕ in atTop, 2.746 ≤ H z 1 6 + H z 2 6 := by
  have hv := tendsto_const_nhds (x:=648*cost) |>.div_atTop log_nat
  filter_upwards [eventually_gt_atTop 1,log_nat.eventually_ge_atTop 1,
    hv.eventually_lt_const (by norm_num : (0:ℝ) < 0.0006)] with z hz hl h
  have hp := prime_minor hz hl 6 (by norm_num)
  have hs := semi_minor hz hl 6 (by norm_num)
  rw [logPlus,max_eq_right (by norm_num : (1:ℝ) ≤ 6),mul_div_assoc 6] at hp
  rw [mul_div_assoc 12] at hs
  rw [mul_div_assoc 648] at h
  linarith only [hp,hs,log_six,sixth_val,h]

theorem six : J 6 ≤ 3.9396 := by
  have hh := decay 5 (by norm_num : ((5:ℕ):ℝ)+2 ≤ 6+1)
  norm_num [Nat.factorial] at hh
  have hv := (abs_le.mp (J_diff (by norm_num : (0:ℝ) ≤ 6))).2
  norm_num at hv
  linarith only [hv,norm_sharp,hh]
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinChen (reciprocals)
variable {p q : ℕ}
open TwinLinear (cutoff_mono)

def beta7 := (1/7:ℝ)

def z7 := cutoff beta7

def hi7 (x : ℕ) := cap (Real.log (2*x:ℕ) - Real.log (z7 x))

def pool7 (x : ℕ) := (sift (z7 x) (hi7 x)).erase 1

lemma beta7_pos : 0 < beta7 := by unfold beta7;norm_num

lemma z7_pos (x : ℕ) : 0 < z7 x :=
  cap_pos (mul_nonneg beta7_pos.le (Real.log_natCast_nonneg _))

lemma z7_top : Tendsto z7 atTop atTop := cutoff_top beta7_pos

lemma z7_le (hx : 0 < x) : z7 x ≤ x := by
  exact (TwinLines.thresh_radius (K:=7) (by decide) x).trans (TwinInteger.radius_le hx)

lemma hi7_pos (hx : 0 < x) : 0 < hi7 x := by
  have hl := Real.log_le_log (Nat.cast_pos.mpr (z7_pos x))
    (Nat.cast_le.mpr (show z7 x ≤ 2*x by have := z7_le hx;omega))
  exact cap_pos (sub_nonneg.mpr hl)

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

lemma z7_ratio : Tendsto (fun x : ℕ => Real.log (z7 x)/Real.log x) atTop (𝓝 (1/7)) :=
  cutoff_limit beta7_pos

lemma hi7_ratio : Tendsto (fun x : ℕ => Real.log (hi7 x)/Real.log (z7 x)) atTop (𝓝 6) := by
  have he := z7_ratio.inv₀ (by norm_num)
  have ha := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (log_nat.comp z7_top)
  have hh : Tendsto (fun x : ℕ => Real.log (hi7 x)/Real.log (z7 x) -
      (Real.log x / Real.log (z7 x) - 1)) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero,Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ha
    filter_upwards [eventually_gt_atTop 0,(log_nat.comp z7_top).eventually_gt_atTop 0]
      with x hx hz
    have hu := TwinGram.two_log x hx
    have hl := Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr
      (show x ≤ 2*x by omega))
    have hc := cap_log (sub_nonneg.mpr (Real.log_le_log (Nat.cast_pos.mpr (z7_pos x))
      (Nat.cast_le.mpr (show z7 x ≤ 2*x by have := z7_le hx;omega))))
    change |Real.log (hi7 x)/Real.log (z7 x) - (Real.log x/Real.log (z7 x) - 1)| ≤
      1/Real.log (z7 x)
    rw [abs_le]
    unfold hi7
    change 0 < Real.log (z7 x) at hz
    constructor <;> field_simp <;> linarith only [hc,hu,hl]
  simp only [inv_div] at he
  convert (hh.add (he.sub_const 1)) using 2
  · simp
  · norm_num

theorem mass7 : ∀ᶠ x : ℕ in atTop, reciprocals (pool7 x) ≤ 2.94 := by
  have hh : ∀ᶠ x : ℕ in atTop, 0 < hi7 x := (eventually_gt_atTop 0).mono fun _ hx => hi7_pos hx
  filter_upwards [(reciprocal_limit z7_top hh hi7_ratio).eventually_lt_const
    (show J 6 < 3.94 by linarith only [six]),hh] with x h hx
  have he : 1 ∈ sift (z7 x) (hi7 x) := mem_sift.mpr ⟨⟨by decide,hx⟩,Free.one _⟩
  rw [←add_sum_erase _ _ he,Nat.cast_one,div_one] at h
  unfold reciprocals pool7
  linarith only [h]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinChen (reciprocals)
variable {p q : ℕ}
open TwinLinear (cutoff_mono)

/-- Multipliers which are prime or semiprime, with squares allowed. -/

def small7 (x : ℕ) := (pool7 x).filter (Nat.IsAtMostAlmostPrime 2)

lemma small7_mem (hx : 0 < x) :
    m ∈ small7 x ↔ (m.Prime ∨ Nat.IsSemiprime m) ∧ Free (z7 x) m ∧ m*z7 x ≤ 2*x := by
  rw [small7,mem_filter,mem_pool7 hx]
  constructor
  · rintro ⟨⟨hm,hf,hh⟩,hn,hb⟩
    have h0 : cardFactors m ≠ 0 := by
      intro h
      have : m = 1 := Nat.isAlmostPrime_zero_iff.mp ⟨hn,h⟩
      omega
    exact ⟨(show cardFactors m = 1 ∨ cardFactors m = 2 by omega).imp
      (fun h => Nat.isAlmostPrime_one_iff.mp ⟨hn,h⟩) (fun h => ⟨hn,h⟩),hf,hh⟩
  rintro ⟨hh,hf,hu⟩
  rcases hh with h|h
  · exact ⟨⟨h.one_lt,hf,hu⟩,h.isAlmostPrime_one.isAtMost (by decide)⟩
  have hn : m ≠ 1 := by
    intro he
    have h0 := Nat.isAlmostPrime_zero_iff.mpr he
    exact (by decide : (0:ℕ) ≠ 2) (h0.2.symm.trans h.2)
  exact ⟨⟨by have := h.1;omega,hf,hu⟩,h.isAtMost le_rfl⟩

lemma six_cover (hx : 0 < x) :
    slice (z7 x) 1 6 ∪ slice (z7 x) 2 6 ⊆ small7 x := by
  have hle : limitN (z7 x) 6 ≤ hi7 x := by
    refine cap_mono ?_
    have hh : Real.log x ≤ Real.log (2*x:ℕ) :=
      Real.log_le_log (Nat.cast_pos.mpr hx) (Nat.cast_le.mpr (by omega))
    have h := cutoff_bound (show 0 ≤ beta7 from beta7_pos.le) x
    unfold z7
    unfold beta7 at *
    linarith only [hh,h]
  intro m hm
  have hs : m ∈ sift (z7 x) (limitN (z7 x) 6) ∧ (m.Prime ∨ Nat.IsSemiprime m) := by
    rcases mem_union.mp hm with h|h
    · exact ⟨(slice_mem.mp h).1,Or.inl (Nat.isAlmostPrime_one_iff.mp (slice_mem.mp h).2)⟩
    exact ⟨(slice_mem.mp h).1,Or.inr (slice_mem.mp h).2⟩
  obtain ⟨⟨hp,hu⟩,hf⟩ := mem_sift.mp hs.1
  refine (small7_mem hx).mpr ⟨hs.2,hf,?_⟩
  have he := (below_cap hp).mp (hu.trans hle)
  have hz := z7_pos x
  rw [le_sub_iff_add_le,←Real.log_mul (by positivity : 0 < (m:ℝ)).ne'
    (by positivity : 0 < (z7 x:ℝ)).ne',←Nat.cast_mul,
    Real.log_le_log_iff (by positivity) (by positivity),Nat.cast_le] at he
  exact he

theorem small7_mass : ∀ᶠ x : ℕ in atTop, 2.746 ≤ reciprocals (small7 x) := by
  filter_upwards [z7_top.eventually two_slice_lower,eventually_gt_atTop 0] with x h hx
  have hd : Disjoint (slice (z7 x) 1 6) (slice (z7 x) 2 6) := by
    rw [disjoint_left]
    intro m hm hn
    exact (by decide : (1:ℕ) ≠ 2)
      ((slice_mem.mp hm).2.2.symm.trans (slice_mem.mp hn).2.2)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (six_cover hx) (fun i _ _ => by positivity))
  rw [sum_union hd]
  exact h
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinChen (reciprocals)
variable {p q : ℕ}
open TwinLinear (cutoff_mono)

/-- The complement of the prime and semiprime multipliers. -/

def tail7 (x : ℕ) := pool7 x \ small7 x

lemma tail7_mass : ∀ᶠ x : ℕ in atTop, reciprocals (tail7 x) ≤ 0.194 := by
  filter_upwards [mass7,small7_mass] with x h hh
  have hs : small7 x ⊆ pool7 x := filter_subset _ _
  have he : reciprocals (tail7 x) = reciprocals (pool7 x) - reciprocals (small7 x) :=
    sum_sdiff_eq_sub hs
  linarith only [h,hh,he]
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift thresh)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinChen (reciprocals)
variable {p q : ℕ}
open TwinLinear (cutoff_mono)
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

theorem seventh_harmonic : OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H2 := by
  unfold OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H2
  filter_upwards [tail7_mass,eventually_gt_atTop 0] with x hh hx
  rw [tail7_eq hx] at hh
  exact hh
end
end TwinBuchstab
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H2 := TwinBuchstab.seventh_harmonic
