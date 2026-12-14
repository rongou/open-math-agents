import OMAReductions.R_TwinPrimes_twin_primes_R3_H2_R2
import Mathlib

-- Credit: @mattdax

/-
# A local comparison of rough prime shifts

Apply the two sides of the finite linear sieve in the same window.
The seventh-root squarefree core has scaled count at least 4.819 and
the moving tenth-root candidates have scaled count at most 9. Use
the prime progression estimate at exponent 0.498, treating square
divisors and the two omitted boundary positions as errors. Reciprocity
for rough integers normalizes the linear sieve.

The prime distribution and elementary divisor estimates adapt mse-511808
assembled by @deetilya, including @wispiANt, @Oceanswave and @LordMike.
The large-sieve inputs there include work of @Kay0k1 in Erdos968.
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-511808.lean
The linear sieve and squarefree estimates adapt the shifted-prime
arguments in A219842Chen.lean in this workspace.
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

lemma prof_nn {s : ℝ} (hs : 1 ≤ s) : 0 ≤ profile false s := by
  refine le_trans ?_ (profile_order le_rfl hs).2
  simp [profile,top_begin _ (show (1:ℝ) ≤ 2 by norm_num),start]

theorem upper_slope {s t : ℝ} (hst : s ≤ t) (ht : 3 < t) :
    topNum true t - topNum true s ≤ (t-s)*profile false (t-1) := by
  have h : 2 ≤ max s 2 := le_max_right _ _
  have hu := upper_inc h (max_le hst (by linarith : 2 ≤ t))
    (C:=profile false (t-1)) (fun u hu =>
      (profile_order (by linarith [hu.1]) hu.2).2)
  rcases le_total 2 s with hs|hs
  · rwa [max_eq_left hs] at hu
  rw [max_eq_right hs,flat (by norm_num : (2:ℝ) ≤ 3)] at hu
  rw [flat (by linarith : s ≤ 3)]
  exact hu.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left hs _) (prof_nn (by linarith)))

theorem lower_slope {s t : ℝ} (hst : s ≤ t) (hs : 2 ≤ s) :
    (t-s)*profile true (t-1) ≤ topNum false t - topNum false s :=
  lower_inc hs hst (fun u hu => (profile_order (by linarith [hu.1]) hu.2).1)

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

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

abbrev Event := Finset ℕ → Finset ℕ → ℝ

/-- The two arguments specify required and forbidden events. -/

structure Coherent (F : Event) : Prop where
  nn : ∀ A P, 0 ≤ F A P
  split : ∀ A p P, F A (insert p P) = F A P - F (insert p A) P

def rates (g : ℕ → ℝ) (P : Finset ℕ) := ∀ q ∈ P, 0 ≤ g q ∧ g q < 1

def level (g : ℕ → ℝ) (P : Finset ℕ) := ∏ p ∈ P, (1-g p)⁻¹

def charge (g : ℕ → ℝ) (P : Finset ℕ) (q : ℕ) :=
  level g (P.filter (fun p => p < q))

def bill (g : ℕ → ℝ) (P J : Finset ℕ) := ∑ q ∈ J, charge g P q

def allowed (g : ℕ → ℝ) (P : Finset ℕ) (L : ℝ) :=
  P.powerset.filter (fun J => bill g P J ≤ L)

def toll (F : Event) (A : Finset ℕ) (g : ℕ → ℝ) (P : Finset ℕ) (X L : ℝ) :=
  ∑ J ∈ allowed g P L, |F (J ∪ A) ∅ - X * ∏ q ∈ J, g q|

def benchmark (g : ℕ → ℝ) (P : Finset ℕ) (X L : ℝ) (b : Bool) :=
  X / (normC*L) * topNum b (L / level g P)
variable {g : ℕ → ℝ} {P J : Finset ℕ} {p : ℕ}

lemma level_pos (h : rates g P) : 0 < level g P :=
  prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr (h p hp).2)

lemma rates.strip (h : rates g (insert p P)) : rates g P :=
  fun q hq => h q (mem_insert_of_mem hq)

lemma rates.at_top (h : rates g (insert p P)) : 0 ≤ g p ∧ g p < 1 :=
  h p (mem_insert_self _ _)

lemma top_out (hp : ∀ q ∈ P, q < p) : p ∉ P := fun h => (hp p h).false

lemma level_step (hp : ∀ q ∈ P, q < p) (L : ℝ) :
    L / level g (insert p P) = (1-g p)*(L / level g P) := by
  rw [level,prod_insert (top_out hp),level,div_mul_eq_div_div,div_inv_eq_mul]
  ring

lemma bill_step (hp : ∀ q ∈ P, q < p) (hj : J ⊆ P) :
    bill g (insert p P) J = bill g P J := by
  refine sum_congr rfl fun q hq => ?_
  have h := hp q (hj hq)
  rw [charge,filter_insert,if_neg (not_lt_of_ge h.le),charge]

lemma bill_with (hp : ∀ q ∈ P, q < p) (hj : J ⊆ P) :
    bill g (insert p P) (insert p J) = level g P + bill g P J := by
  have he : (insert p P).filter (fun q => q < p) = P := by
    rw [filter_insert,if_neg (lt_irrefl _),filter_eq_self.mpr hp]
  have h : charge g (insert p P) p = level g P := by rw [charge,he]
  rw [bill,sum_insert (fun hu => top_out hp (hj hu)),h]
  exact congrArg (level g P + ·) (bill_step hp hj)
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} (F : Event) (A : Finset ℕ)

lemma toll_nn (g : ℕ → ℝ) (P : Finset ℕ) (X L : ℝ) :
    0 ≤ toll F A g P X L := sum_nonneg fun _ _ => abs_nonneg _

theorem toll_step (g : ℕ → ℝ) (hp : ∀ q ∈ P, q < p) (X L : ℝ) :
    toll F A g (insert p P) X L = toll F A g P X L +
      toll F (insert p A) g P (X*g p) (L-level g P) := by
  simp only [toll,allowed,sum_filter,sum_powerset_insert (top_out hp)]
  congr 1
  · refine sum_congr rfl fun J hJ => ?_
    rw [bill_step hp (mem_powerset.mp hJ)]
  refine sum_congr rfl fun J hJ => ?_
  have hj := mem_powerset.mp hJ
  have hu : insert p J ∪ A = J ∪ insert p A := by ext x;simp
  rw [bill_with hp hj,prod_insert (fun h => top_out hp (hj h)),hu,← mul_assoc]
  simp only [le_sub_iff_add_le',add_comm (level g P)]

lemma toll_empty (g : ℕ → ℝ) {L : ℝ} (hl : 0 ≤ L) (X : ℝ) :
    toll F A g ∅ X L = |F A ∅ - X| := by
  rw [toll,allowed,sum_filter]
  simp [bill,hl]

lemma benchmark_empty (g : ℕ → ℝ) {L X : ℝ} (hL : 0 < L) (hX : 0 ≤ X) :
    benchmark g ∅ X L false ≤ X ∧ X ≤ benchmark g ∅ X L true := by
  have hc := norm_pos
  have h0 : 0 ≤ X/(normC*L) := by positivity
  have he : X/(normC*L)*(normC*L) = X := div_mul_cancel₀ _ (by positivity)
  obtain ⟨ha,hb⟩ := normal hL.le
  simp only [benchmark,level,prod_empty,div_one]
  exact ⟨(mul_le_mul_of_nonneg_left ha h0).trans_eq he,
    he.ge.trans (mul_le_mul_of_nonneg_left hb h0)⟩
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
variable {g : ℕ → ℝ} {P : Finset ℕ} {p : ℕ} {X L : ℝ}

lemma ratio_step (hp : ∀ q ∈ P, q < p) (h : rates g (insert p P)) (hL : 0 < L) :
    L / level g (insert p P) ≤ L / level g P := by
  rw [level_step hp]
  exact mul_le_of_le_one_left (div_nonneg hL.le (level_pos h.strip).le)
    (sub_le_self _ h.at_top.1)

lemma cost_pos (h : rates g P) (hL : 2 ≤ L / level g P) : 0 < L-level g P := by
  have h1 := level_pos h
  have hx := (le_div_iff₀ h1).mp hL
  linarith

lemma charge_eq (hp : ∀ q ∈ P, q < p) (h : rates g (insert p P))
    (X : ℝ) (hL : 2 ≤ L / level g P) (b : Bool) :
    benchmark g P (X*g p) (L-level g P) b =
      X/(normC*L) * ((L/level g P - L/level g (insert p P)) * profile b (L/level g P-1)) := by
  have h1 := level_pos h.strip
  have h2 := cost_pos h.strip hL
  have h3 : 0 < L := by linarith
  have hc := norm_pos
  have he : (L-level g P)/level g P = L/level g P - 1 := by
    rw [sub_div,div_self h1.ne']
  have ha : 1 ≤ (L-level g P)/level g P := by rw [he];linarith
  rw [benchmark,top_profile b ha,level_step hp,← he]
  field_simp
  ring

lemma upper_move (hp : ∀ q ∈ P, q < p) (h : rates g (insert p P))
    (hX : 0 ≤ X) (hL : 0 < L) (hs : 3 < L / level g P) :
    benchmark g P X L true - benchmark g P (X*g p) (L-level g P) false ≤
      benchmark g (insert p P) X L true := by
  rw [charge_eq hp h X (by linarith : 2 ≤ L/level g P),benchmark,benchmark,← mul_sub]
  have hc := norm_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [upper_slope (ratio_step hp h hL) hs]

lemma lower_move (hp : ∀ q ∈ P, q < p) (h : rates g (insert p P))
    (hX : 0 ≤ X) (hL : 0 < L) (hs : 2 ≤ L / level g (insert p P)) :
    benchmark g (insert p P) X L false ≤ benchmark g P X L false -
      benchmark g P (X*g p) (L-level g P) true := by
  have hh := ratio_step hp h hL
  rw [charge_eq hp h X (hs.trans hh),benchmark,benchmark,← mul_sub]
  have hc := norm_pos
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [lower_slope hh hs]
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section

def Estimate (F : Event) (A : Finset ℕ) (g : ℕ → ℝ) (P : Finset ℕ) (X L : ℝ) :=
  benchmark g P X L false ≤ F A P + toll F A g P X L ∧
  F A P ≤ benchmark g P X L true + toll F A g P X L

/-- A finite linear sieve. The budget is measured in units of the reciprocal
of the density remaining before each chosen event is removed. -/

theorem finite_sieve {F : Event} (hf : Coherent F) (A : Finset ℕ) {g : ℕ → ℝ}
    {P : Finset ℕ} (hr : rates g P) {X L : ℝ} (hX : 0 ≤ X) (hL : 0 < L) :
    Estimate F A g P X L := by
  induction P using Finset.induction_on_max generalizing A X L with
  | empty =>
    obtain ⟨ha,hb⟩ := benchmark_empty g hL hX
    rw [Estimate,toll_empty _ _ _ hL.le]
    constructor
    · linarith only [ha,neg_le_abs (F A ∅ - X)]
    linarith only [hb,le_abs_self (F A ∅ - X)]
  | insert p P hp ih =>
    obtain ⟨ha,hb⟩ := ih A hr.strip hX hL
    have hh := ratio_step hp hr hL
    have hs := mul_nonneg hX hr.at_top.1
    constructor
    · rcases le_total (L / level g (insert p P)) 2 with h|h
      · rw [benchmark,top_begin false h]
        simp only [start,Bool.false_eq_true,if_false,mul_zero]
        exact add_nonneg (hf.nn _ _) (toll_nn _ _ _ _ _ _)
      have hu := (ih (insert p A) hr.strip hs (cost_pos hr.strip (h.trans hh))).2
      rw [hf.split,toll_step F A g hp]
      linarith only [lower_move hp hr hX hL h,ha,hu]
    rw [hf.split,toll_step F A g hp]
    rcases le_or_gt (L/level g P) 3 with h|h
    · have he : benchmark g P X L true = benchmark g (insert p P) X L true := by
        rw [benchmark,benchmark,flat h,flat (hh.trans h)]
      rw [← he]
      linarith only [hb,hf.nn (insert p A) P,
        toll_nn F (insert p A) g P (X*g p) (L-level g P)]
    have hu := (ih (insert p A) hr.strip hs (cost_pos hr.strip (by linarith : 2 ≤ L/level g P))).1
    linarith only [upper_move hp hr hX hL h,hb,hu]
end
end TwinLinear

namespace TwinLinear
open Filter Finset MeasureTheory
open scoped Topology
noncomputable section
open scoped Classical
variable {ι : Type*}

def weighted (S : Finset ι) (w : ι → ℝ) (hit : ℕ → ι → Prop) : Event :=
  fun A P => ∑ n ∈ S with (∀ p ∈ A, hit p n) ∧ (∀ p ∈ P, ¬ hit p n), w n

theorem weighted_coherent (S : Finset ι) {w : ι → ℝ} (hw : ∀ i ∈ S, 0 ≤ w i)
    (hit : ℕ → ι → Prop) : Coherent (weighted S w hit) := by
  constructor
  · exact fun _ _ => sum_nonneg (fun n hn => hw n (mem_filter.mp hn).1)
  intro A p P
  simp only [weighted,sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [forall_mem_insert]
  by_cases h : hit p n <;> simp [h]
end
end TwinLinear
end

section
section

namespace ShiftedPrimeBrun
open Finset Filter Real
open scoped BigOperators
noncomputable section

def frequency (p : ℕ) : ℝ := 1 / ((p : ℝ) - 1)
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

lemma ev (r c s : ℝ) (hc : 0 < c) (hs : 0 < s) :
    ∀ᶠ x : ℕ in Filter.atTop, Real.log (x : ℝ) ^ r ≤ c * (x : ℝ) ^ s := by
  filter_upwards [((isLittleO_log_rpow_rpow_atTop r hs).def hc).natCast_atTop] with x hx
  rwa [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_natCast_nonneg x) r),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg x) s)] at hx
end M511
end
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
end

section
namespace TwinBilinear
open Filter Finset M511
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section

lemma log_nat : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
end
end TwinBilinear

namespace TwinBilinear
open Filter Finset M511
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

lemma valid_mul {x y : ℕ} (hp : x.Coprime y) :
    valid (x*y) ↔ valid x ∧ valid y := by
  rw [valid,valid,valid,Nat.odd_mul,Nat.squarefree_mul hp]
  tauto
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma singular_pos : 0 < singular := lt_of_lt_of_le zero_lt_one TwinMain.singular_ge_one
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
open Filter Finset ArithmeticFunction TwinBilinear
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
open Filter Finset ArithmeticFunction TwinBilinear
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

/-- On side false the prime is n, on side true it is n+2. -/

def offset (b : Bool) : ℕ := if b then 2 else 0

lemma offset_le (b : Bool) : offset b ≤ 2 := by cases b <;> decide

def theta (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

lemma theta_nn (n : ℕ) : 0 ≤ theta n := by
  unfold theta
  split
  · exact Real.log_natCast_nonneg _
  exact le_rfl

lemma theta_le (n : ℕ) : theta n ≤ Real.log n := by
  unfold theta
  split
  · exact le_rfl
  exact Real.log_natCast_nonneg _

def residue (b : Bool) (q : ℕ) : ℕ :=
  if Odd q then (if b then 2 else q-2) else 1

lemma residue_cop (b : Bool) (q : ℕ) : (residue b q).Coprime q := by
  by_cases ho : Odd q
  · cases b
    · simp only [residue,ho,if_true,Bool.false_eq_true,if_false]
      rcases Nat.lt_or_ge q 2 with h|h
      · have : q=1 := by have := ho.pos;omega
        rw [this]
        exact Nat.coprime_one_right _
      exact (Nat.coprime_self_sub_left h).2 (Nat.coprime_two_left.2 ho)
    simp [residue,ho]
  simp [residue,ho]

lemma residue_dvd {q : ℕ} (ho : Odd q) (b : Bool) (n : ℕ) :
    (n+offset b)%q = (residue b q)%q ↔ q ∣ n+offset (!b) := by
  cases b
  · simpa [offset,residue,ho] using M511.res ho n
  simp only [offset,residue,ho,if_true,Bool.not_true,Bool.false_eq_true,if_false,add_zero]
  change Nat.ModEq q (n+2) 2 ↔ q ∣ n
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.add_right_cancel' 2 (by simpa using h),fun h => by
    simpa using h.add_right 2⟩

def prefixSum (b : Bool) (q t : ℕ) := ∑ p ∈ (range (t+1)).filter
  (fun p => p.Prime ∧ p%q = (residue b q)%q), Real.log p

def prog (b : Bool) (x q : ℕ) := ∑ n ∈ Ioc x (2*x) with q ∣ n+offset (!b),
  theta (n+offset b)

def remainder (b : Bool) (x q : ℕ) := prog b x q - (x:ℝ)/q.totient
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma prog_as_diff (b : Bool) (x : ℕ) {q : ℕ} (ho : Odd q) :
    prog b x q = prefixSum b q (2*x+offset b) - prefixSum b q (x+offset b) := by
  let f := fun p : ℕ => if p%q = (residue b q)%q then theta p else 0
  have hh (t : ℕ) : prefixSum b q t = ∑ p ∈ range (t+1), f p := by
    rw [prefixSum,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    unfold f theta
    by_cases h : p.Prime <;> simp [h]
  have hs : range (x+offset b+1) ⊆ range (2*x+offset b+1) :=
    range_mono (by omega)
  rw [hh,hh,← sum_sdiff hs,add_sub_cancel_right,prog,sum_filter]
  refine sum_bij' (fun n _ => n+offset b) (fun p _ => p-offset b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [mem_Ioc] at hn
    simp only [Finset.mem_sdiff,mem_range]
    omega
  · intro p hp
    simp only [Finset.mem_sdiff,mem_range] at hp
    rw [mem_Ioc]
    omega
  · intro n _;omega
  · intro p hp
    simp only [Finset.mem_sdiff,mem_range] at hp
    omega
  intro n _
  simp only [f,residue_dvd ho]

lemma remainder_diff (b : Bool) (x : ℕ) {q : ℕ} (ho : Odd q) :
    remainder b x q =
      (prefixSum b q (2*x+offset b) - ((2*x+offset b:ℕ):ℝ)/q.totient)
        - (prefixSum b q (x+offset b) - ((x+offset b:ℕ):ℝ)/q.totient) := by
  rw [remainder,prog_as_diff b x ho]
  push_cast
  ring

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

lemma bv_range {r : ℝ} (h0 : 0 < r) (h4 : r < 1/4) (B : ℝ) :
    ∀ᶠ x : ℕ in atTop, ∀ t ≥ x,
      support (2*scale r x) ⊆ Icc 1 ⌊Real.sqrt t / Real.log t ^ B⌋₊ := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (M511.ev B 1 (1/2 - 2*r)
    (by norm_num) (by linarith))
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop 2] with x hT' hx
  intro t ht q hq
  obtain ⟨hv,hu⟩ := mem_support.mp hq
  have hx0 : 0 < x := by omega
  have ht0 : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have ht1 : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have hlog := hT t (hT'.trans ht)
  rw [one_mul] at hlog
  rw [show 2 * scale r x = scale (2*r) x by unfold scale;ring,
    scale_cap _ hx0,Nat.le_floor_iff (by positivity)] at hu
  have huf := hu.trans (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr ht)
    (by positivity))
  refine mem_Icc.mpr ⟨hv.pos,Nat.le_floor ((le_div_iff₀ (by positivity)).mpr ?_)⟩
  refine (mul_le_mul huf hlog (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add ht0,Real.sqrt_eq_rpow,add_sub_cancel]

/-- Uses the formal Bombieri–Vinogradov estimate from M511, via the
uniform prime form PrimeCluster.primeBV. Both residues ±2 are reduced. -/

theorem prime_bv {r : ℝ} (h0 : 0 < r) (h4 : r < 1/4) (A : ℕ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ b : Bool, ∀ t : ℕ, x ≤ t → t ≤ 3*x →
      (∑ q ∈ support (2*scale r x), |prefixSum b q t - (t:ℝ) / q.totient|) ≤
        C*x / Real.log x ^ A := by
  obtain ⟨B,C,h⟩ := PrimeCluster.primeBV OAI.LargePrimeGaps.bombieriVinogradov
    (A:ℝ) (by positivity)
  let D := max C 1
  have hd : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨3*D,by positivity,?_⟩
  filter_upwards [bv_range h0 h4 B,eventually_ge_atTop 2] with x hs hx
  intro b t ht hu
  have ht' : 2 ≤ (t:ℝ) := by exact_mod_cast hx.trans ht
  have hx0 : 0 < (x:ℝ) := by exact_mod_cast (show 0<x by omega)
  have hx1 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hl := Real.log_le_log hx0 (Nat.cast_le.mpr ht)
  have hp := h t ht' (residue b) (residue_cop b)
  rw [Nat.floor_natCast,Real.rpow_natCast] at hp
  refine (sum_le_sum_of_subset_of_nonneg (hs t ht) (fun _ _ _ => abs_nonneg _)).trans
    (hp.trans ?_)
  have hc : C*t ≤ 3*D*x := by
    have hv : (t:ℝ) ≤ 3*x := by exact_mod_cast hu
    refine (mul_le_mul_of_nonneg_right (le_max_left C 1) (Nat.cast_nonneg t)).trans ?_
    exact (mul_le_mul_of_nonneg_left hv hd.le).trans_eq (by unfold D;ring)
  exact (div_le_div_of_nonneg_right hc (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hx1.le hl A))

theorem remainder_bv {r : ℝ} (h0 : 0 < r) (h4 : r < 1/4) (A : ℕ) (ha : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ b : Bool,
      (∑ q ∈ support (2*scale r x), |remainder b x q|) ≤ C*x / Real.log x ^ A := by
  obtain ⟨C,hc,h⟩ := prime_bv h0 h4 A ha
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 2] with x hh hx
  intro b
  have := offset_le b
  have ha := hh b (2*x+offset b) (by omega) (by omega)
  have hb := hh b (x+offset b) (by omega) (by omega)
  refine le_trans ?_ ((add_le_add ha hb).trans_eq (by ring))
  rw [← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [remainder_diff b x (mem_support.mp hq).1.1]
  exact abs_sub _ _
end
end TwinSelberg

namespace TwinSelberg
open Filter Finset ArithmeticFunction TwinBilinear
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius
noncomputable section
open TwinMain (singular)
open MeasureTheory

lemma count_prog (b : Bool) {x q : ℕ} (hx : 2 ≤ x) (hq : 0 < q) :
    (((Ioc x (2*x)).filter (fun n => q ∣ n+offset (!b))).card:ℝ) ≤ 3*(x:ℝ)/q := by
  have := offset_le (!b)
  have hh : ((Ioc x (2*x)).filter (fun n => q ∣ n+offset (!b))).card ≤ 3*x/q := by
    rw [← Nat.sub_zero (3*x/q), ← Nat.card_Ioc]
    refine card_le_card_of_injOn (fun n => (n+offset (!b))/q) ?_ ?_
    · intro n hn
      obtain ⟨hi,h⟩ := mem_filter.mp hn
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) h) hq,
        Nat.div_le_div_right (by omega)⟩
    · intro m hm n hn he
      have hh := congrArg (fun j => j*q) he
      dsimp at hh
      rw [Nat.div_mul_cancel (mem_filter.mp hm).2,Nat.div_mul_cancel (mem_filter.mp hn).2] at hh
      omega
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le hq).mp hh

lemma theta_small {x n : ℕ} (hx : 3 ≤ x) (hn : n ∈ Ioc x (2*x)) (b : Bool) :
    theta (n+offset b) ≤ 2*Real.log x := by
  have hs := offset_le b
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hn
  have h0 : 0 < n+offset b := by omega
  refine (theta_le _).trans ((Real.log_le_log (by positivity)
    (show ((n+offset b:ℕ):ℝ) ≤ (x:ℝ)^2 from ?_)).trans_eq ?_)
  · exact_mod_cast (show n+offset b ≤ x^2 by nlinarith)
  rw [Real.log_pow]
  norm_num

def tau (q : ℕ) : ℝ := q.divisors.card

lemma tau_one {q : ℕ} (hq : valid q) : 1 ≤ tau q := by
  rw [tau,TwinCenter.sf_card hq.2]
  exact_mod_cast (one_le_pow₀ (show (1:ℕ) ≤ 2 by norm_num) (n:=q.primeFactors.card))

lemma prog_coarse (b : Bool) {x q : ℕ} (hx : 3 ≤ x) (hq : valid q) :
    |prog b x q| ≤ 6*x*Real.log x/q := by
  have hc := count_prog b (show 2 ≤ x by omega) hq.pos
  have hl := Real.log_natCast_nonneg x
  rw [prog,abs_of_nonneg (sum_nonneg (fun n _ => theta_nn _))]
  refine (sum_le_sum (fun n hn => theta_small hx (mem_filter.mp hn).1 b)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

lemma rem_coarse (b : Bool) {x q : ℕ} (hx : 3 ≤ x) (hl : 1 ≤ Real.log x) (hq : valid q) :
    |remainder b x q| ≤ 7*x*Real.log x*tau q/q := by
  have hτ := tau_one hq
  have hv : 0 < (q:ℝ) := by exact_mod_cast hq.pos
  have hf := Nat.totient_pos.mpr hq.pos
  have h : (q:ℝ) ≤ tau q * q.totient := by
    unfold tau
    exact_mod_cast OAI.LargePrimeGaps.QF q
  have hu : (x:ℝ)/q.totient ≤ x*Real.log x*tau q/q := by
    rw [div_le_div_iff₀ (by positivity) hv]
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg x)).trans ?_
    have := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg x) hl)
      (by positivity : 0 ≤ tau q * (q.totient:ℝ))
    convert this using 1
    ring
  rw [remainder]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (by positivity : 0 ≤ (x:ℝ)/q.totient)]
  have h1 := le_mul_of_one_le_right (by positivity : 0 ≤ 6*x*Real.log x/q) hτ
  refine (add_le_add ((prog_coarse b hx hq).trans h1) hu).trans_eq ?_
  ring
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

lemma tau_fifth {x : ℕ} (hx : 2 ≤ x) {L : ℝ} (hu : cap L ≤ x) :
    ∑ q ∈ support L, tau q^5/(q:ℝ) ≤
      TwinCenter.momentC 32 * Real.log x ^ 32 := by
  have h := TwinCenter.factor_moment hx (show 0 ≤ ((32:ℕ):ℝ) by positivity)
  rw [Real.rpow_natCast,Nat.cast_ofNat] at h
  have hs : support L ⊆ (primorial x).divisors := by
    intro q hq
    obtain ⟨hv,hh⟩ := mem_support.mp hq
    exact Nat.mem_divisors.mpr ⟨TwinCenter.sf_dvd_primorial hv.2 (hh.trans hu),
      primorial_ne_zero _⟩
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hs (by intros;positivity)).trans h)
  refine sum_le_sum fun q hq => le_of_eq ?_
  rw [tau,TwinCenter.sf_card (mem_support.mp hq).1.2,Nat.cast_pow,← pow_mul,
    mul_comm _ 5,pow_mul]
  norm_num

lemma tau_fourth (b : Bool) {x : ℕ} (hx : 3 ≤ x) (hl : 1 ≤ Real.log x)
    {L : ℝ} (hu : cap L ≤ x) :
    ∑ q ∈ support L, tau q^4 * |remainder b x q| ≤
      (7*TwinCenter.momentC 32)*x*Real.log x^33 := by
  have hp := zero_lt_one.trans_le hl
  have h := tau_fifth (show 2 ≤ x by omega) hu
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h
    (show 0 ≤ 7*(x:ℝ)*Real.log x by positivity)).trans_eq (by ring))
  rw [mul_sum]
  refine sum_le_sum fun q hq => ?_
  refine (mul_le_mul_of_nonneg_left (rem_coarse b hx hl (mem_support.mp hq).1)
    (by positivity : 0 ≤ tau q ^ 4)).trans_eq ?_
  ring

lemma cauchy_tau (S : Finset ℕ) (b : Bool) (x : ℕ) :
    (∑ q ∈ S, tau q^2 * |remainder b x q|)^2 ≤
    (∑ q ∈ S, tau q^4 * |remainder b x q|) * (∑ q ∈ S, |remainder b x q|) := by
  have h := sum_mul_sq_le_sq_mul_sq S
    (fun q => tau q^2 * Real.sqrt |remainder b x q|)
    (fun q => Real.sqrt |remainder b x q|)
  simp only [mul_assoc,← sq,mul_pow,Real.sq_sqrt (abs_nonneg _),← pow_mul] at h
  norm_num at h
  exact h

theorem tau_bv {r : ℝ} (h0 : 0 < r) (h4 : r < 1/4) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℕ in atTop, ∀ b : Bool,
      (∑ q ∈ support (2*scale r x), tau q^2 * |remainder b x q|) ≤
        C*x / Real.log x ^ 2 := by
  obtain ⟨C,hc,h⟩ := remainder_bv h0 h4 37 (by decide)
  let D := 7*TwinCenter.momentC 32
  have hd : 0 < D := by unfold D TwinCenter.momentC;positivity
  refine ⟨Real.sqrt (D*C),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop 3,log_nat.eventually_ge_atTop 1]
    with x hh hx hl
  intro b
  have hp := zero_lt_one.trans_le hl
  have hg := tau_fourth b hx hl (support_bound h4 (show 0 < x by omega))
  apply le_of_sq_le_sq _ (by positivity)
  refine (cauchy_tau _ b x).trans ((mul_le_mul hg (hh b)
    (sum_nonneg (fun _ _ => abs_nonneg _)) (by change 0 ≤ D*x*Real.log x^33;positivity)).trans_eq ?_)
  rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]
  change (D*x*Real.log x^33)*(C*x/Real.log x^37) = _
  field_simp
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

lemma charge_prime {z p : ℕ} (hp : p ∈ oddPrimes z) :
    charge rate (oddPrimes z) p = (1-rate p)*W p := by
  obtain ⟨hu,hh,h2⟩ := mem_prime.mp hp
  have h3 : 1-rate p ≠ 0 := (sub_pos.mpr (rate_bounds h2).2).ne'
  have he : oddPrimes p = insert p ((oddPrimes z).filter (fun q => q < p)) := by
    ext q
    simp only [mem_prime,mem_insert,mem_filter]
    by_cases e : q=p
    · simp [e,h2,hh]
    simp only [e,false_or]
    constructor
    · exact fun ⟨hl,hp⟩ => ⟨⟨hl.trans hu,hp⟩,lt_of_le_of_ne hl e⟩
    exact fun ⟨⟨_,hp⟩,hl⟩ => ⟨hl.le,hp⟩
  rw [W,he,level,prod_insert (by simp),mul_inv_cancel_left₀ h3,charge,level]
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

lemma recip_delta {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
    primeRecip y - primeRecip x ≤
      Real.log (Real.log y) - Real.log (Real.log x) + 8/Real.log x := by
  have hb : balance y ≤ balance x := by
    induction y,hy using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (balance_mono (hx.trans hn)).trans ih
  have ht := div_nonneg (sub_nonneg.mpr (mangoldtSum_bounds (by omega : 0<y)).2)
    (Real.log_natCast_nonneg y)
  have hl := (mangoldtSum_bounds (by omega : 0<x)).1
  have h1 := div_le_div_of_nonneg_right
    (show Real.log x+7-mangoldtSum x ≤ 8 by linarith only [hl])
    (Real.log_natCast_nonneg x)
  unfold balance at hb
  linarith only [hb,ht,h1]

lemma level_ratio {x y : ℕ} (hx : 2 ≤ x) (hy : x ≤ y) :
    Real.log x - 12 ≤ Real.log y * W x / W y := by
  have hx0 : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hx1 : 0 < Real.log x := Real.log_pos (by exact_mod_cast (show 1<x by omega))
  have hy1 : 0 < Real.log y := Real.log_pos (by exact_mod_cast (show 1<y by omega))
  have ha := correction_le hx hy
  have h4 := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num) hx1
    (show Real.log x ≤ (x:ℝ) by linarith [Real.log_le_sub_one_of_pos hx0])
  have h1 := W_pos x
  have h2 := W_pos y
  have h := Real.log_le_sub_one_of_pos
    (show 0 < (Real.log y * W x / W y) / Real.log x by positivity)
  rw [Real.log_div (by positivity) hx1.ne',Real.log_div (by positivity) h2.ne',
    Real.log_mul hy1.ne' h1.ne'] at h
  rw [correction,correction] at ha
  apply (div_le_div_iff_of_pos_right hx1).mp
  rw [sub_div,div_self hx1.ne']
  have h5 := recip_delta hx hy
  have h6 : (0:ℝ) ≤ 4/y := by positivity
  simp only [div_eq_mul_inv] at ha h4 h5 h6 h ⊢
  linarith only [ha,h4,h5,h,h6]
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
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat)
open TwinCenter (balance balance_mono primeRecip)
open ShiftedPrimeBrun (mangoldtSum mangoldtSum_bounds)
open scoped Topology
noncomputable section

lemma charge_lower {z p : ℕ} (hp : p ∈ oddPrimes z) :
    Real.log p ≤ 13 + charge rate (oddPrimes z) p * (Real.log z / W z) := by
  obtain ⟨hu,_,h⟩ := mem_prime.mp hp
  have h0 : (2:ℝ) < p := by exact_mod_cast h
  have h1 : (0:ℝ) < p := by linarith
  have h2 : (0:ℝ) < (p:ℝ)-1 := by linarith
  have hs := level_ratio h.le hu
  have hv := mul_le_mul_of_nonneg_left hs (sub_pos.mpr (rate_bounds h).2).le
  have hr : rate p * Real.log p ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos h1) (rate_bounds h).1.le
    refine hh.trans_eq ?_
    rw [rate,div_mul_cancel₀ _ h2.ne']
  rw [charge_prime hp]
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv,hr,(rate_bounds h).1]

lemma cost_linear {z : ℕ} {J : Finset ℕ} (hj : J ⊆ oddPrimes z) :
    (∑ p ∈ J, Real.log p) ≤ 13*J.card + bill rate (oddPrimes z) J * (Real.log z/W z) := by
  have h := sum_le_sum (s:=J) fun p hp => charge_lower (hj hp)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← sum_mul,mul_comm _ 13] at h
  exact h

lemma few_small {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : Finset ℕ,
      13*J.card ≤ C + δ * (∑ p ∈ J, Real.log p) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (log_nat.eventually_ge_atTop (13/δ))
  refine ⟨13*(N:ℝ),by positivity,?_⟩
  intro J
  have hh : (∑ p ∈ J, if p < N then (13:ℝ) else 0) ≤ 13*N := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
    have hu := card_le_card (show J.filter (fun p => p < N) ⊆ range N from
      fun p h => mem_range.mpr (mem_filter.mp h).2)
    rw [card_range] at hu
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (by norm_num)
  refine le_trans ?_ (add_le_add hh le_rfl)
  rw [mul_sum,← sum_add_distrib,mul_comm 13,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p _ => ?_
  by_cases hp : p < N
  · rw [if_pos hp]
    exact le_add_of_nonneg_right (mul_nonneg hd.le (Real.log_natCast_nonneg p))
  rw [if_neg hp,zero_add]
  exact (div_le_iff₀' hd).mp (hN _ (le_of_not_gt hp))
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

lemma normal_charge (h : rates g P) (q : ℕ) :
    charge g P q / level g P = (level g (P.filter (fun p => ¬p<q)))⁻¹ := by
  have hh : charge g P q * level g (P.filter (fun p => ¬p<q)) = level g P :=
    prod_filter_mul_prod_filter_not P (fun p => p<q) (fun p => (1-g p)⁻¹)
  have hc : 0 < charge g P q := level_pos (h.sub (filter_subset _ _))
  rw [← hh,div_mul_eq_div_div,div_self hc.ne',one_div]

lemma normal_mono (h : rates g Q) (hs : P ⊆ Q) (J : Finset ℕ) :
    bill g Q J / level g Q ≤ bill g P J / level g P := by
  rw [bill,bill,sum_div,sum_div]
  refine sum_le_sum fun q _ => ?_
  rw [normal_charge h,normal_charge (h.sub hs)]
  exact inv_anti₀ (level_pos ((h.sub hs).sub (filter_subset _ _)))
    (level_mono (h.sub (filter_subset _ _)) (filter_subset_filter _ hs))

theorem allowed_mono (h : rates g Q) (hs : P ⊆ Q) (s : ℝ) :
    allowed g P (s*level g P) ⊆ allowed g Q (s*level g Q) := by
  intro J hJ
  obtain ⟨hj,hu⟩ := mem_filter.mp hJ
  refine mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hj).trans hs),?_⟩
  exact (div_le_iff₀ (level_pos h)).mp ((normal_mono h hs J).trans
    ((div_le_iff₀ (level_pos (h.sub hs))).mpr hu))

lemma dom_mem {z : ℕ} {J : Finset ℕ} {s : ℝ}
    (h : J ∈ allowed rate (oddPrimes z) s) :
    ∀ p ∈ J, p.Prime ∧ 2 < p := fun _ hp =>
  (mem_prime.mp ((mem_powerset.mp (mem_filter.mp h).1) hp)).2
end
end TwinLinear
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology
noncomputable section
open scoped Classical

def pool (x d : ℕ) := (Ioc x (2*x)).filter (fun p => d ∣ p+2)

def events (x d : ℕ) := weighted (pool x d) theta (fun q n => q ∣ n+2)

theorem event_rules (x d : ℕ) : Coherent (events x d) :=
  weighted_coherent _ (fun _ _ => theta_nn _) _

def sieveSet (z d : ℕ) := oddPrimes z \ d.primeFactors

def survivors (x d z : ℕ) := events x d ∅ (sieveSet z d)

lemma sieveSet_sub (z d : ℕ) : sieveSet z d ⊆ oddPrimes z := sdiff_subset

lemma ex_rates (z d : ℕ) : rates rate (sieveSet z d) := (rates_all z).sub (sieveSet_sub z d)

lemma survive_eq (x d z : ℕ) : survivors x d z =
    ∑ p ∈ pool x d with ∀ q ∈ sieveSet z d, ¬q ∣ p+2, theta p := by
  simp [survivors,events,weighted]
variable {d z : ℕ} {J : Finset ℕ}

lemma sub_valid (h : J ⊆ sieveSet z d) : valid (modulus J) := by
  have ha : ∀ q ∈ J, q.Prime ∧ 2 < q := fun _ hq =>
    (mem_prime.mp (sieveSet_sub z d (h hq))).2
  exact ⟨modulus_odd ha,modulus_squarefree (fun _ hq => (ha _ hq).1)⟩

lemma sub_primes (h : J ⊆ sieveSet z d) : ∀ q ∈ J, q.Prime := fun _ hq =>
  (mem_prime.mp (sieveSet_sub z d (h hq))).2.1

lemma sub_coprime (hd : valid d) (h : J ⊆ sieveSet z d) :
    d.Coprime (modulus J) := by
  rw [modulus,Nat.coprime_prod_right_iff]
  intro q hq
  have hp := sub_primes h q hq
  have hu := (Finset.mem_sdiff.mp (h hq)).2
  exact (hp.coprime_iff_not_dvd.mpr (fun he =>
    hu (Nat.mem_primeFactors.mpr ⟨hp,he,hd.pos.ne'⟩))).symm

lemma event_count (x : ℕ) (hd : valid d) (h : J ⊆ sieveSet z d) :
    events x d J ∅ = prog false x (d*modulus J) := by
  rw [events,weighted,pool,prog,filter_filter]
  simp only [offset,Bool.false_eq_true,if_false,Bool.not_false,if_true,add_zero]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  have he : d*modulus J ∣ p+2 ↔ d ∣ p+2 ∧ modulus J ∣ p+2 :=
    ⟨fun h => ⟨(dvd_mul_right _ _).trans h,(dvd_mul_left _ _).trans h⟩,
      fun hh => (sub_coprime hd h).mul_dvd_of_dvd_of_dvd hh.1 hh.2⟩
  simp [he,modulus_dvd_iff (sub_primes h) (by omega : p+2 ≠ 0)]

lemma cost_eq (x : ℕ) (hd : valid d) (h : J ⊆ sieveSet z d) :
    events x d J ∅ - (x:ℝ)/d.totient * (∏ p ∈ J, rate p) =
      remainder false x (d*modulus J) := by
  have hw : (∏ p ∈ J, rate p) = 1/((modulus J).totient:ℝ) := modulus_totient (sub_primes h)
  rw [event_count x hd h,hw,remainder,Nat.totient_mul (sub_coprime hd h),Nat.cast_mul]
  ring
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology
noncomputable section

def nodes (z : ℕ) (δ : ℝ) (d : ℕ) :=
  allowed rate (sieveSet z d) ((2+δ) * level rate (sieveSet z d))

def loss (x z : ℕ) (δ : ℝ) (d : ℕ) :=
  ∑ J ∈ nodes z δ d, |remainder false x (d*modulus J)|
variable {z d x : ℕ} {δ : ℝ} {J : Finset ℕ}

lemma node_subset (h : J ∈ nodes z δ d) : J ⊆ sieveSet z d :=
  mem_powerset.mp (mem_filter.mp h).1

lemma node_lift (h : J ∈ nodes z δ d) :
    J ∈ allowed rate (oddPrimes z) ((2+δ)*W z) :=
  allowed_mono (rates_all z) (sieveSet_sub z d) _ h

lemma node_valid (hd : valid d) (h : J ∈ nodes z δ d) :
    valid (d*modulus J) :=
  (valid_mul (sub_coprime hd (node_subset h))).mpr ⟨hd,sub_valid (node_subset h)⟩

lemma telescope (x z : ℕ) (δ : ℝ) (hd : valid d) :
    toll (events x d) ∅ rate (sieveSet z d) ((x:ℝ)/d.totient)
      ((2+δ)*level rate (sieveSet z d)) = loss x z δ d := by
  refine sum_congr rfl fun J h => ?_
  rw [union_empty,cost_eq x hd (node_subset h)]
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology
noncomputable section
variable {d z x : ℕ} {δ L : ℝ} {J : Finset ℕ}

def fits (z : ℕ) (δ L : ℝ) (d : ℕ) :=
  ∀ J ∈ nodes z δ d, d * modulus J ∈ support L

lemma node_inj (hd : valid d) :
    Set.InjOn (fun J => d*modulus J) (↑(nodes z δ d)) := by
  intro A ha B hb he
  have ht := congrArg Nat.primeFactors (Nat.eq_of_mul_eq_mul_left hd.pos he)
  rwa [modulus_factors (sub_primes (node_subset ha)),
    modulus_factors (sub_primes (node_subset hb))] at ht

lemma loss_le (hd : valid d) (hf : fits z δ L d) :
    loss x z δ d ≤ ∑ q ∈ support L with d ∣ q, |remainder false x q| := by
  have hs : (nodes z δ d).image (fun J => d*modulus J) ⊆
      (support L).filter (fun q => d ∣ q) := by
    intro q hq
    obtain ⟨J,hJ,rfl⟩ := mem_image.mp hq
    exact mem_filter.mpr ⟨hf J hJ,dvd_mul_right _ _⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _))
  rw [sum_image (node_inj hd),loss]

lemma divisor_multiplicity (D : Finset ℕ) {q : ℕ} (hq : valid q) :
    (∑ d ∈ D, if d ∣ q then |remainder false x q| else 0) ≤
      tau q^2 * |remainder false x q| := by
  have hs : D.filter (fun d => d ∣ q) ⊆ q.divisors :=
    fun _ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2,hq.pos.ne'⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have h : ((D.filter (fun d => d ∣ q)).card:ℝ) ≤ tau q := by
    unfold tau
    exact_mod_cast card_le_card hs
  rw [sq]
  exact h.trans (le_mul_of_one_le_right (zero_le_one.trans (tau_one hq)) (tau_one hq))

theorem loss_total {D : Finset ℕ} (hd : ∀ d ∈ D, valid d)
    (hf : ∀ d ∈ D, fits z δ L d) :
    ∑ d ∈ D, loss x z δ d ≤
      ∑ q ∈ support L, tau q^2 * |remainder false x q| := by
  refine le_trans (sum_le_sum fun d h => loss_le (hd _ h) (hf _ h)) ?_
  simp_rw [sum_filter]
  rw [sum_comm]
  exact sum_le_sum fun q h => divisor_multiplicity D (mem_support.mp h).1
end
end TwinLinear

namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology
noncomputable section

def members (x d z : ℕ) := (window x).filter (fun p =>
  d ∣ p+2 ∧ ∀ q ∈ sieveSet z d, ¬ q ∣ p+2)

lemma members_iff {x d z p : ℕ} :
    p ∈ members x d z ↔ x < p ∧ p ≤ 2*x ∧ p.Prime ∧
      d ∣ p+2 ∧ ∀ q ∈ sieveSet z d, ¬ q ∣ p+2 := by
  simp only [members,window,mem_filter,mem_Ioc,and_assoc]

lemma mass_members (x d z : ℕ) :
    survivors x d z = ∑ p ∈ members x d z, Real.log p := by
  rw [survive_eq,pool,filter_filter,members,window,filter_filter,sum_filter,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : p.Prime <;> simp [theta,h]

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

lemma factor_away {x z p q : ℕ} (hx : 2 ≤ x) (hp : p ∈ members x 1 z)
    (hq : q.Prime) (hd : q ∣ p+2) : z < q := by
  by_contra! hn
  simpa using factor_rule hx hp hq hd hn
end
end TwinLinear
end

section
namespace TwinLinear
open Filter Finset ArithmeticFunction TwinSelberg
open TwinBilinear (log_nat window)
open scoped Topology
noncomputable section
variable {D x z : ℕ}

lemma log_prime_sum (hx : 3 ≤ x) (P : Finset ℕ) (hP : P ⊆ window x) :
    (∑ p ∈ P, Real.log p) ≤ (P.card:ℝ)*(2*Real.log x) := by
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun p hp => ?_
  have hi := mem_filter.mp (hP hp)
  simpa [offset,theta,hi.2] using theta_small hx hi.1 false
end
end TwinLinear
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinSelberg TwinLinear
open TwinBilinear (log_nat window)
open TwinMain (singular)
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

namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def base := (1/8:ℝ)

def depth := (497/1000:ℝ)

def budget (b : ℝ) := depth/b

def W₀ (x : ℕ) := W (cutoff base x)

def mainScale (x : ℕ) := (x:ℝ)/(normC * (budget base * W₀ x))

lemma scale_error {K ε : ℝ} (_hk : 0 ≤ K) (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, K*x/Real.log x^2 ≤ ε * mainScale x := by
  have hb : 0 < base := by unfold base;norm_num
  have hu : base ≤ 1 := by unfold base;norm_num
  have hc := upperC_pos
  have hn := norm_pos
  have hs : 0 < budget base := by unfold budget depth;positivity
  filter_upwards [(cutoff_top hb).eventually_ge_atTop 2,log_nat.eventually_gt_atTop 0,
    log_nat.eventually_ge_atTop (K*(normC * (budget base*upperC))/ε)] with x hx hl hv
  have hw := W_pos (cutoff base x)
  have hw0 : 0 < W₀ x := hw
  have h1 : W₀ x ≤ upperC * Real.log x := (W_upper hx).trans
    (mul_le_mul_of_nonneg_left ((cutoff_bound hb.le x).trans (mul_le_of_le_one_left hl.le hu)) hc.le)
  have h2 := (div_le_iff₀ he).mp hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg x) (by positivity)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hs.le) hn.le)) he.le)
  field_simp
  nlinarith only [h2,mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg x)]
end
end TwinChen

namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma budget_full :
    ∀ᶠ z : ℕ in atTop, ∀ s : ℝ, s ≤ 4 → ∀ J ∈ allowed rate (oddPrimes z) (s*W z),
      (∑ p ∈ J, Real.log p) ≤ (s+1/1000)*Real.log z := by
  obtain ⟨C,hc,h⟩ := few_small (show (0:ℝ) < 1/10000 by norm_num)
  filter_upwards [log_nat.eventually_ge_atTop (2000*C)] with z hz
  intro s ht J hJ
  obtain ⟨hj,hb⟩ := mem_filter.mp hJ
  have hl := Real.log_natCast_nonneg z
  have hw := W_pos z
  have hh := cost_linear (mem_powerset.mp hj)
  have hm := mul_le_mul_of_nonneg_right hb
    (show 0 ≤ Real.log z/W z by positivity)
  rw [show s*W z*(Real.log z/W z) = s*Real.log z by field_simp] at hm
  linarith only [hh,hm,h J,hz,mul_le_mul_of_nonneg_right ht hl,hl]

lemma budget_product {b s u : ℝ} (hb : 0 < b) (hub : b ≤ 1)
    (hs : 0 < s) (ht : s ≤ 4) (hf : u+s*b ≤ depth) :
    ∀ᶠ x : ℕ in atTop, ∀ J ∈ allowed rate (oddPrimes (cutoff b x)) (s*W (cutoff b x)),
      Real.log (modulus J) ≤ (498/1000-u)*Real.log x := by
  filter_upwards [(cutoff_top hb).eventually budget_full] with x h
  intro J hJ
  rw [modulus_log (fun p hp => (dom_mem hJ p hp).1)]
  refine (h s ht J hJ).trans
    ((mul_le_mul_of_nonneg_left (cutoff_bound hb.le x) (by positivity)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by unfold depth at hf;linarith) (Real.log_natCast_nonneg x)
end
end TwinChen

namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

/-- An upper bound in units of the common sieve main term, with a vanishing relative error. -/

def controlled (f : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℕ in atTop, f x ≤ (K+ε)*mainScale x
variable {f g : ℕ → ℝ} {K L : ℝ}

lemma controlled.of_eventual (h : ∀ᶠ x : ℕ in atTop, f x ≤ g x) (hh : controlled g K) :
    controlled f K := by
  intro ε he
  filter_upwards [h,hh ε he] with x hx hy
  exact hx.trans hy

lemma controlled.add (h : controlled f K) (hh : controlled g L) :
    controlled (fun x => f x + g x) (K+L) := by
  intro ε he
  filter_upwards [h (ε/2) (by positivity),hh (ε/2) (by positivity)] with x hx hy
  exact (add_le_add hx hy).trans_eq (by ring)

lemma controlled.zero_of_error {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ x : ℕ in atTop, f x ≤ c*x/Real.log x^2) : controlled f 0 := by
  intro ε he
  rw [zero_add]
  filter_upwards [h,scale_error hc he] with x hx hy
  exact hx.trans hy
end
end TwinChen

namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def fullMass (x : ℕ) := survivors x 1 (cutoff base x)
end
end TwinChen
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def initial (x : ℕ) := members x 1 (cutoff base x)

def core (x : ℕ) :=
  (initial x).filter fun p => p+2 ≤ 2*x ∧ Squarefree (p+2)
end
end TwinChen
end

section
namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma square_sum (s t : ℕ) (hs : 1 ≤ s) (ht : s ≤ t) :
    (∑ p ∈ Ioc s t, (1:ℝ)/(p:ℝ)^2) ≤ 1/(s:ℝ)-1/t := by
  induction t, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [sum_Ioc_succ_top ht]
    push_cast
    have hpos : (0:ℝ) < t := by exact_mod_cast hs.trans ht
    have h : (1:ℝ)/((t:ℝ)+1)^2 ≤ 1/t-1/((t:ℝ)+1) := by
      field_simp;linarith
    linarith

def repeated (x : ℕ) := (initial x).filter fun p => ¬Squarefree (p+2)

def discarded (x : ℕ) := initial x \ core x

lemma repeated_count {x : ℕ} (hx : 2 ≤ x) :
    ((repeated x).card:ℝ) ≤ 3*x/(cutoff base x) := by
  let z := cutoff base x
  have hb : 0 < base := by unfold base;norm_num
  have hz : 1 ≤ z := cap_pos (mul_nonneg hb.le (Real.log_natCast_nonneg x))
  have hu : z ≤ x := cap_le (by unfold base;norm_num) (by omega)
  let R := fun q => (range (3*x).succ).filter fun v => v ≠ 0 ∧ q^2 ∣ v
  let P := Ioc z (3*x)
  have ht : (repeated x).card ≤ (P.biUnion R).card := by
    apply card_le_card_of_injOn (fun p : ℕ => p+2)
    · intro p hp
      obtain ⟨hp,hn⟩ := mem_filter.mp hp
      have h2 := (members_iff.mp hp).2.1
      rw [Nat.squarefree_iff_prime_squarefree] at hn
      push Not at hn
      obtain ⟨q,hq,hdiv⟩ := hn
      have hd := (dvd_mul_right q q).trans hdiv
      have hl := factor_away hx hp hq hd
      have ha := Nat.le_of_dvd (by omega : 0 < p+2) hd
      change p+2 ∈ P.biUnion R
      exact mem_biUnion.mpr ⟨q,mem_Ioc.mpr ⟨hl,by omega⟩,mem_filter.mpr
        ⟨mem_range.mpr (by omega),by omega,by rw [pow_two];exact hdiv⟩⟩
    intro p hp q hq he
    exact Nat.add_right_cancel he
  apply (Nat.cast_le.mpr (ht.trans (card_biUnion_le (s:=P) (t:=R)))).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ q ∈ P, ((↑(3*x:ℕ):ℝ)*(1/(q:ℝ)^2)) := by
      refine sum_le_sum fun q _ => ?_
      unfold R
      rw [Nat.card_multiples',mul_one_div]
      rw [←Nat.cast_pow]
      exact Nat.cast_div_le
    _ = (↑(3*x:ℕ):ℝ)*∑ q ∈ P, 1/(q:ℝ)^2 := by rw [mul_sum]
    _ ≤ _ := by
      have h := (square_sum z (3*x) hz (by omega)).trans (sub_le_self _ (by positivity))
      push_cast
      rw [div_eq_mul_one_div (3*(x:ℝ))]
      exact mul_le_mul_of_nonneg_left h (by positivity)

lemma discarded_count {x : ℕ} (hx : 2 ≤ x) :
    ((discarded x).card:ℝ) ≤ 5*x/(cutoff base x) := by
  have hs : discarded x ⊆ repeated x ∪ {2*x-1,2*x} := by
    intro p hp
    obtain ⟨h,h'⟩ := Finset.mem_sdiff.mp hp
    by_cases ht : Squarefree (p+2)
    · have hl : ¬p+2 ≤ 2*x := fun hi => h' (mem_filter.mpr ⟨h,hi,ht⟩)
      have hu := (members_iff.mp h).2.1
      exact mem_union_right _ (by simp;omega)
    exact mem_union_left _ (mem_filter.mpr ⟨h,ht⟩)
  have h2 : ({2*x-1,2*x}:Finset ℕ).card ≤ 2 := by
    exact (card_insert_le _ _).trans (by simp)
  have h3 : ((discarded x).card:ℝ) ≤ (repeated x).card + (2:ℝ) := by
    exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left h2 _))
  have hx0 : 0 < x := by omega
  have hz : 1 ≤ cutoff base x :=
    cap_pos (mul_nonneg (by unfold base;norm_num : 0 ≤ base) (Real.log_natCast_nonneg x))
  have hu : (cutoff base x:ℝ) ≤ x :=
    by exact_mod_cast (show cutoff base x ≤ x from cap_le (by unfold base;norm_num) hx0)
  refine h3.trans ((add_le_add (repeated_count hx) le_rfl).trans ?_)
  field_simp
  linarith
end
end TwinChen

namespace TwinChen
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg
open TwinBilinear (log_nat window)
open TwinMain (singular)
open ShiftedPrimeBrun (modulus modulus_totient modulus_dvd_iff modulus_log modulus_factors modulus_squarefree modulus_odd)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def coreMass (x : ℕ) := ∑ p ∈ core x, Real.log p

lemma full_difference (x : ℕ) :
    fullMass x - coreMass x = ∑ p ∈ discarded x, Real.log p := by
  rw [fullMass,coreMass,mass_members,discarded,sum_sdiff_eq_sub (show core x ⊆ initial x from filter_subset _ _)]
  rfl

theorem core_error : controlled (fun x => fullMass x - coreMass x) 0 := by
  have hb : 0 < base := by unfold base;norm_num
  refine controlled.zero_of_error (c:=20) (by norm_num) ?_
  filter_upwards [M511.ev 3 1 base (by norm_num) hb,eventually_ge_atTop 3,
    log_nat.eventually_gt_atTop 0] with x hh hx hl
  have hx0 : 0 < x := by omega
  have h1 : Real.log x ^ (3:ℕ) ≤ (x:ℝ)^base := by simpa using hh
  have h2 : Real.log x ^ (3:ℕ) ≤ cutoff base x + (1:ℝ) := by
    rw [Real.rpow_def_of_pos (by positivity),mul_comm] at h1
    exact h1.trans (Nat.lt_floor_add_one _).le
  have h3 : (1:ℝ) ≤ cutoff base x := by
    exact_mod_cast (show 1 ≤ cutoff base x from cap_pos (mul_nonneg hb.le hl.le))
  have hs : discarded x ⊆ window x :=
    fun p hp => (mem_filter.mp (Finset.mem_sdiff.mp hp).1).1
  rw [full_difference]
  refine (log_prime_sum hx _ hs).trans ((mul_le_mul_of_nonneg_right
    (discarded_count (by omega : 2 ≤ x)) (by positivity)).trans ?_)
  have h0 := zero_lt_one.trans_le h3
  field_simp
  nlinarith only [h2,h3]
end
end TwinChen
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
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
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

def freq (q : ℕ) : ℝ := 1/(q:ℝ)

def density (z : ℕ) : ℝ := level freq z.primesLE

lemma rates_z (z : ℕ) : rates freq z.primesLE := by
  intro p hp
  have h : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact ⟨by unfold freq; positivity,(div_lt_one (by linarith : 0 < (p:ℝ))).mpr h⟩

lemma density_pos (z : ℕ) : 0 < density z := level_pos (rates_z z)

lemma smooth_sum (z : ℕ) (T : Finset ℕ)
    (hT : ∀ n ∈ T, n ∈ (z+1).smoothNumbers) :
    ∑ n ∈ T, 1/(n:ℝ) ≤ density z := by
  let f : ℕ →* ℝ := ⟨⟨freq,by simp [freq]⟩,by intros; simp [freq,mul_comm]⟩
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(1:ℝ)/p‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    exact (div_lt_one (by linarith : 0 < (p:ℝ))).mpr h
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) hp (z+1)).2
  let g : ↥T → ↥(z+1).smoothNumbers := fun n => ⟨n.val,hT _ n.property⟩
  have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg (fun y : ↥(z+1).smoothNumbers => y.val) h)
  have hh := hs.summable.sum_le_tsum (f := fun m : ↥(z+1).smoothNumbers => f m.val) (T.attach.image g) (fun n _ => show 0 ≤ 1/(n.val:ℝ) by positivity)
  rw [hs.tsum_eq,sum_image hi.injOn] at hh
  rw [← sum_attach]
  exact hh
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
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
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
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
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open scoped ArithmeticFunction.zeta

def smoothSet (z N : ℕ) := (Icc 1 N).filter fun n => n ∈ (z+1).smoothNumbers
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open scoped ArithmeticFunction.zeta

def mass (z : ℕ) (t : ℝ) := ∑ k ∈ smoothSet z (cap t), 1/(k:ℝ)
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma smooth_mono {z N : ℕ} {T : Finset ℕ} (hh : T ⊆ smoothSet z N) :
    (∑ k ∈ T, 1/(k:ℝ)) ≤ density z :=
  smooth_sum z _ (fun _ hk => (mem_filter.mp (hh hk)).2)

lemma density_le {z : ℕ} {A : ℝ} (h : ∀ N, (∑ k ∈ smoothSet z N, 1/(k:ℝ)) ≤ A) :
    density z ≤ A := by
  let f : ℕ →* ℝ := ⟨⟨freq,by simp [freq]⟩,by intros; simp [freq,mul_comm]⟩
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    change ‖(1:ℝ)/p‖ < 1
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    have h : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    exact (div_lt_one (by linarith : 0 < (p:ℝ))).mpr h
  have hs := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) hp (z+1)).2
  refine hs.tsum_eq.ge.trans (hs.summable.tsum_le_of_sum_le ?_)
  intro T
  have hsub : T.image Subtype.val ⊆ smoothSet z (T.sup (fun m => m.val)) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero (Nat.mem_smoothNumbers.mp
      m.property).1, Finset.le_sup (f:=fun k => k.val) hm⟩,m.property⟩
  have hu := (sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => 1/(k:ℝ)) hsub
    (fun _ _ _ => by positivity)).trans (h _)
  rw [sum_image Subtype.val_injective.injOn] at hu
  exact hu

lemma smooth_val (z N : ℕ) {p : ℕ} (hp : p.Prime) :
    (∑ k ∈ smoothSet z N, (k.factorization p:ℝ)/k) ≤ density z / ((p:ℝ)-1) := by
  let S := smoothSet z N
  let T := S.filter fun k => p ∣ k
  let g := fun k : ℕ => (k.factorization p:ℝ)/k
  have hsub : T.image (fun k => k/p) ⊆ S := by
    intro n hn
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hn
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    obtain ⟨hh,hs⟩ := mem_filter.mp hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hh
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hl hd) hp.pos,
      (Nat.div_le_self _ _).trans hu⟩,Nat.mem_smoothNumbers_of_dvd hs (Nat.div_dvd_of_dvd hd)⟩
  have hi : Set.InjOn (fun k => k/p) T := by
    intro a ha b hb he
    simpa only [Nat.div_mul_cancel (mem_filter.mp ha).2,Nat.div_mul_cancel (mem_filter.mp hb).2]
      using congrArg (fun k => k*p) he
  have ht : ∑ k ∈ T, g k = ∑ k ∈ S, g k := by
    refine sum_filter_of_ne fun k _ hn => by_contra fun h => hn ?_
    simp [g,Nat.factorization_eq_zero_of_not_dvd h]
  have hv : (∑ k ∈ T, g k)*(p:ℝ) ≤ (∑ k ∈ S, g k) + density z := by
    refine le_trans ?_ ((sum_add_distrib).trans_le (add_le_add
      (sum_le_sum_of_subset_of_nonneg (f:=g) hsub (fun _ _ _ => by unfold g; positivity))
      (smooth_mono hsub)))
    rw [sum_image hi,sum_mul]
    refine sum_le_sum fun k hk => le_of_eq ?_
    obtain ⟨hk,hp'⟩ := mem_filter.mp hk
    have hk' : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hq := Nat.div_pos (Nat.le_of_dvd hk' hp') hp.pos
    have hpp := hp.pos
    have he : k.factorization p = (k/p).factorization p + 1 := by
      calc
        _ = ((k/p)*p).factorization p := by rw [Nat.div_mul_cancel hp']
        _ = _ := by rw [Nat.factorization_mul hq.ne' hp.ne_zero,Finsupp.add_apply,
          hp.factorization_self]
    unfold g
    rw [he,Nat.cast_div hp' (by positivity)]
    push_cast
    field_simp
  rw [ht] at hv
  have hh : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [le_div_iff₀ (by linarith : 0 < (p:ℝ)-1)]
  change (∑ k ∈ S, g k)*_ ≤ _
  linarith only [hv]
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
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

lemma log_recip {z : ℕ} (hz : 0 < z) :
    (∑ p ∈ z.primesLE, Real.log p / ((p:ℝ)-1)) ≤ 2*(Real.log z + 7) := by
  have hsub : z.primesLE ⊆ Ioc 0 z :=
    fun _ h => mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp h).2.pos,(Nat.mem_primesLE.mp h).1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mangoldtSum_bounds hz).2 (by norm_num : (0:ℝ) ≤ 2))
  unfold mangoldtSum
  rw [mul_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ =>
    mul_nonneg (by norm_num) (div_nonneg vonMangoldt_nonneg (by positivity))))
  refine sum_le_sum fun p hp => ?_
  have h := (Nat.mem_primesLE.mp hp).2
  have h2 : 2 ≤ (p:ℝ) := by exact_mod_cast h.two_le
  have h1 : 0 < (p:ℝ)-1 := by linarith
  have h0 := h.pos
  rw [vonMangoldt_apply_prime h]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left (show (p:ℝ) ≤ 2*((p:ℝ)-1) by linarith)
    (Real.log_natCast_nonneg p)]

lemma smooth_moment {z : ℕ} (hz : 0 < z) (N : ℕ) :
    (∑ k ∈ smoothSet z N, Real.log k/k) ≤ 2*(Real.log z+7)*density z := by
  have he : (∑ k ∈ smoothSet z N, Real.log k/k) =
      ∑ p ∈ z.primesLE, Real.log p * ∑ k ∈ smoothSet z N, (k.factorization p:ℝ)/k := by
    simp only [mul_sum]
    rw [sum_comm (s:=z.primesLE)]
    refine sum_congr rfl fun k hk => ?_
    rw [smooth_log (mem_filter.mp hk).2, sum_div]
    exact sum_congr rfl fun p _ => mul_div_assoc _ _ _
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (log_recip hz) (density_pos z).le)
  rw [sum_mul]
  refine sum_le_sum fun p hp => ?_
  exact (mul_le_mul_of_nonneg_left (smooth_val z N (Nat.mem_primesLE.mp hp).2)
    (Real.log_natCast_nonneg _)).trans_eq (by ring)
end
end TwinInteger

namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section

lemma smooth_tail {z : ℕ} (hz : 0 < z) {t : ℝ} (ht : 0 < t) :
    |mass z t - density z| ≤ 2*(Real.log z+7)*density z/t := by
  have hu : mass z t ≤ density z := smooth_mono (z:=z) (N:=cap t) (Subset.refl _)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hu),sub_le_iff_le_add']
  refine density_le fun N => ?_
  let S := smoothSet z N
  have he : (S.filter (fun k => k ≤ cap t)) ⊆ smoothSet z (cap t) := by
    intro k hk
    obtain ⟨hk,hl⟩ := mem_filter.mp hk
    obtain ⟨hk,hs⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1,hl⟩,hs⟩
  rw [←sum_filter_add_sum_filter_not S (fun k => k ≤ cap t)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => by positivity)) ?_
  rw [le_div_iff₀ ht,sum_mul]
  refine le_trans ?_ (smooth_moment hz N)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => ¬ k ≤ cap t) S)
    (fun k _ _ => div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _)))
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hk,hh⟩ := mem_filter.mp hk
  have hk' : 0 < k := (mem_Icc.mp (mem_filter.mp hk).1).1
  have hl := not_le.mp (mt (below_cap hk').mpr hh)
  rw [mul_comm,mul_one_div]
  exact div_le_div_of_nonneg_right hl.le (by positivity)
end
end TwinInteger
end

section
namespace TwinInteger
open Filter Finset ArithmeticFunction TwinLinear
open TwinSelberg (cap cap_pos cap_mono below_cap cap_top cap_log scale scale_top)
open TwinBilinear (log_nat)
open ShiftedPrimeBrun (modulus modulus_factors modulus_log modulus_dvd_iff)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
open TwinSelberg (theta prog remainder support)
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
namespace TwinEnergy
open Filter Finset ArithmeticFunction
open TwinInteger (smooth_log density)
open TwinBilinear (log_nat)
open TwinLinear (primes_succ primes_skip)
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
open ArithmeticFunction TwinInteger
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open ArithmeticFunction TwinInteger
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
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
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)

lemma decompose (z : ℕ) (hn : 0 < n) :
    ∃ d a : ℕ, Free z d ∧ a ∈ (z+1).smoothNumbers ∧ d*a = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hf : Free z n
    · exact ⟨n,1,hf,Nat.mem_smoothNumbers_iff_forall_le.mpr
        ⟨one_ne_zero,fun p _ hp hd => False.elim (hp.not_dvd_one hd)⟩,by simp⟩
    unfold Free at hf
    push Not at hf
    obtain ⟨p,hp,hd⟩ := hf
    obtain ⟨hl,hq⟩ := Nat.mem_primesLE.mp hp
    have he : 0 < n/p := Nat.div_pos (Nat.le_of_dvd hn hd) hq.pos
    obtain ⟨d,a,hf,hs,hm⟩ := ih _ (Nat.div_lt_self hn hq.one_lt) he
    exact ⟨d,a*p,hf,Nat.mul_mem_smoothNumbers hs
      (Nat.mem_smoothNumbers_of_lt hq.pos (Nat.lt_succ_of_le hl)),by
        rw [←mul_assoc,hm,Nat.div_mul_cancel hd]⟩

def mult (i : ℕ × ℕ) := i.1*i.2

lemma mult_inj (z x n : ℕ) :
    Set.InjOn mult (sift z x ×ˢ smoothSet z n : Finset (ℕ × ℕ)) := by
  let T := sift z x ×ˢ smoothSet z n
  have hf : ∀ i ∈ T, ∀ j ∈ T, mult i = mult j → i.1 ∣ j.1 := by
    intro i hi j hj he
    have hi' := (mem_sift.mp (mem_product.mp hi).1).2
    have ha := (mem_filter.mp (mem_product.mp hj).2).2
    exact (hi'.coprime ha).dvd_of_dvd_mul_right (show i.1 ∣ mult j from
      he ▸ dvd_mul_right _ _)
  rintro ⟨d,a⟩ hu ⟨e,b⟩ hv he
  have eq : d=e := Nat.dvd_antisymm (hf _ hu _ hv he) (hf _ hv _ hu he.symm)
  subst e
  exact Prod.ext rfl (Nat.mul_left_cancel (mem_sift.mp (mem_product.mp hu).1).1.1 he)

lemma mult_sum (z x n : ℕ) :
    (∑ d ∈ sift z x, 1/(d:ℝ)) * (∑ a ∈ smoothSet z n, 1/(a:ℝ)) =
      ∑ j ∈ (sift z x ×ˢ smoothSet z n).image mult, (j:ℝ)⁻¹ := by
  rw [sum_image (mult_inj z x n),sum_mul_sum]
  simp only [mult,sum_product,Nat.cast_mul,one_div,mul_inv_rev,mul_comm]

lemma smooth_cover (z x : ℕ) : Real.log x ≤ (∑ m ∈ sift z x, 1/(m:ℝ)) * density z := by
  have hs : Icc 1 x ⊆ (sift z x ×ˢ smoothSet z x).image mult := by
    intro n hn
    obtain ⟨hp,hu⟩ := mem_Icc.mp hn
    obtain ⟨d,a,hf,ha,rfl⟩ := decompose z (show 0<n from hp)
    have hd := Nat.pos_of_dvd_of_pos (dvd_mul_right d a) hp
    have hb := Nat.pos_of_dvd_of_pos (dvd_mul_left a d) hp
    exact mem_image.mpr ⟨(d,a),mem_product.mpr ⟨mem_sift.mpr
      ⟨⟨hd,(Nat.le_of_dvd hp (dvd_mul_right _ _)).trans hu⟩,hf⟩,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨hb,(Nat.le_of_dvd hp (dvd_mul_left _ _)).trans hu⟩,ha⟩⟩,rfl⟩
  have hl : Real.log x ≤ ∑ a ∈ Icc 1 x, (a:ℝ)⁻¹ := by
    rcases Nat.eq_zero_or_pos x with rfl|hx
    · simp
    have hh := (Real.log_le_log (by positivity : 0 < (x:ℝ))
      (show (x:ℝ) ≤ ↑(x+1:ℕ) by simp)).trans (log_add_one_le_harmonic x)
    rw [harmonic_eq_sum_Icc] at hh
    simpa using hh
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (smooth_mono (z:=z) (N:=x)
    (Subset.refl _)) (sum_nonneg fun _ _ => by positivity))
  rw [mult_sum]
  exact hl.trans (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => by positivity)

lemma smooth_restrict (z : ℕ) (hx : 0 < x) (hn : 0 < n) :
    (∑ m ∈ sift z x, 1/(m:ℝ)) * (∑ a ∈ smoothSet z n, 1/(a:ℝ)) ≤
      1+Real.log x+Real.log n := by
  have hs : (sift z x ×ˢ smoothSet z n).image mult ⊆ Icc 1 (x*n) := by
    intro m hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,ha⟩ := mem_product.mp hi
    obtain ⟨hh,hu⟩ := (mem_sift.mp hd).1
    obtain ⟨hb,hb'⟩ := mem_Icc.mp (mem_filter.mp ha).1
    exact mem_Icc.mpr ⟨Nat.mul_pos hh hb,Nat.mul_le_mul hu hb'⟩
  have hh := harmonic_le_one_add_log (x*n)
  rw [harmonic_eq_sum_Icc,Nat.cast_mul,Real.log_mul (by positivity) (by positivity),←add_assoc] at hh
  push_cast at hh
  rw [mult_sum]
  exact (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans hh
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
variable {r : ℝ}

def D (z : ℕ) := density z / Real.log z

def Q (z : ℕ) := 2*normC*D z

lemma D_nn (z : ℕ) : 0 ≤ D z :=
  div_nonneg (density_pos z).le (Real.log_natCast_nonneg z)

lemma D_cmp (z : ℕ) : D z ≤ 3*Q z := by
  have h := mul_le_mul_of_nonneg_right TwinLinear.norm_bounds.1 (D_nn z)
  unfold Q
  linarith only [h]

lemma Q_nn (z : ℕ) : 0 ≤ Q z :=
  mul_nonneg (mul_nonneg (by norm_num) norm_pos.le) (D_nn z)

lemma mass_at (hz : 1 < z) (hl : 7 ≤ Real.log z) (hr : 0 < r) :
    (1-4/r)*density z ≤ mass z (r*Real.log z) := by
  have hl' : 0 < Real.log z := by linarith
  have h₁ := (abs_le.mp (smooth_tail (by omega : 0 < z) (mul_pos hr hl'))).1
  have h₂ : 2*(Real.log z+7)*density z/(r*Real.log z) ≤ 4/r*density z := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hl (density_pos z).le]
  linarith only [h₁,h₂]

lemma sandwich_lower (hl : 1 ≤ Real.log z) (ht : 0 ≤ t) :
    t-1 ≤ R z t * D z := by
  have hl' : 0 < Real.log z := by linarith
  have h := smooth_cover z (limitN z t)
  rw [D,←mul_div_assoc,le_div_iff₀ hl',R]
  unfold limitN at *
  linarith only [hl,h,(cap_log (mul_nonneg ht hl'.le)).2]

lemma sandwich_upper (hz : 1 < z) (hl : 7 ≤ Real.log z) (ht : 0 ≤ t) (hr : 0 < r) :
    R z t * D z * (1-4/r) ≤ t+r+1 := by
  have hl' : 0 < Real.log z := by linarith
  have h₁ := mul_nonneg ht hl'.le
  have h₂ := mul_nonneg hr.le hl'.le
  have hh := smooth_restrict z (cap_pos h₁) (cap_pos h₂)
  have hh' := (mul_le_mul_of_nonneg_left (mass_at hz hl hr) (show 0 ≤ R z t from
    sum_nonneg fun _ _ => by positivity)).trans hh
  rw [D,←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hl']
  linarith only [hl,hh',(cap_log h₁).1,(cap_log h₂).1]

lemma Q_squeeze (hz : 1 < z) (hl : 7 ≤ Real.log z) (hr : 20 ≤ r)
    (h : |R z (r^2) - J (r^2)| ≤ 1) :
    r^2-1 ≤ (r^2+9)*Q z ∧ (r^2-5*r)*Q z ≤ r^2+r+1 := by
  have hr' : 0 < r := by linarith
  have hq := D_cmp z
  have h₁ : R z (r^2) ≤ 2*normC*r^2 + 3 := by
    linarith only [(abs_le.mp h).2,J_upper (sq_nonneg r),TwinLinear.norm_bounds.2]
  have h₂ : 2*normC*r^2-2 ≤ R z (r^2) := by
    linarith only [(abs_le.mp h).1,J_lower (sq_nonneg r),norm_pos]
  constructor
  · refine (sandwich_lower (by linarith : 1 ≤ Real.log z) (sq_nonneg r)).trans ?_
    have he := mul_le_mul_of_nonneg_right h₁ (D_nn z)
    unfold Q at hq ⊢
    linarith only [hq,he]
  have hc : 0 ≤ 1-4/r := sub_nonneg.mpr ((div_le_one hr').mpr (by linarith))
  have hb : (r^2-6)*Q z ≤ R z (r^2) * D z := by
    have he := mul_le_mul_of_nonneg_right h₂ (D_nn z)
    unfold Q at hq ⊢
    linarith only [hq,he]
  have hf : r^2-5*r ≤ (r^2-6)*(1-4/r) := by
    field_simp
    nlinarith
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hb hc).trans
    (sandwich_upper hz hl (sq_nonneg r) hr'))
  exact (mul_le_mul_of_nonneg_right hf (Q_nn z)).trans_eq (by ring)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)

lemma Q_bound {r : ℝ} (hr : 20 ≤ r) :
    ∀ᶠ z : ℕ in atTop, |Q z - 1| ≤ 10/r := by
  have ht := R_limit (Z:=id) (f:=fun _ => r^2) tendsto_id tendsto_const_nhds
    (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards [eventually_gt_atTop 1,log_nat.eventually_ge_atTop 7,
    (Metric.tendsto_nhds.mp ht) 1 zero_lt_one] with z hz hl hh
  rw [Real.dist_eq] at hh
  obtain ⟨h₁,h₂⟩ := Q_squeeze hz hl hr hh.le
  have hr' : 0 < r := by linarith
  rw [abs_le]
  constructor
  · suffices 1-10/r ≤ Q z by linarith
    apply le_of_mul_le_mul_left _ (by positivity : 0 < r^2+9)
    refine le_trans ?_ h₁
    field_simp
    nlinarith
  · rw [sub_le_iff_le_add]
    apply le_of_mul_le_mul_left _ (by nlinarith : 0 < r^2-5*r)
    refine h₂.trans ?_
    field_simp
    nlinarith

theorem Q_limit : Tendsto Q atTop (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let r := 20+11/ε
  have hr : 20 ≤ r := le_add_of_nonneg_right (by positivity)
  have ht : 10/r < ε := by
    rw [div_lt_iff₀ (by linarith : 0 < r)]
    unfold r
    rw [mul_add,mul_div_cancel₀ _ he.ne']
    linarith
  filter_upwards [Q_bound hr] with z h
  rw [Real.dist_eq]
  exact h.trans_lt ht

lemma linear_product (z : ℕ) : W z * pref (z+1) = density z := by
  have hs : (z+1).primesBelow = z.primesLE := by
    ext p
    rw [Nat.mem_primesBelow,Nat.mem_primesLE,Nat.lt_succ_iff]
  rw [pref,hs,W,level,oddPrimes,prod_filter,←prod_mul_distrib,density,level]
  refine prod_congr rfl fun p hp => ?_
  have h := (Nat.mem_primesLE.mp hp).2
  by_cases ht : p = 2
  · subst p
    norm_num [rate,localDensity,TwinMain.beta,freq]
  have hu : 2 < p := by have := h.two_le;omega
  have hv : (2:ℝ) < p := by exact_mod_cast hu
  rw [if_pos hu,rate,localDensity,TwinMain.beta,if_neg ht,freq]
  have h1 : (p:ℝ)-1 ≠ 0 := by linarith
  have h2 : (p:ℝ) ≠ 0 := by linarith
  have h3 : (p:ℝ)-1-1 ≠ 0 := by linarith
  field_simp
  ring
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)

def unitAt (b s : ℝ) (x : ℕ) :=
  Real.log x / (normC * (s * W (cutoff b x)))

lemma pref_limit : Tendsto (fun z : ℕ => pref (z+1)) atTop (𝓝 singular) :=
  singular_product.comp (tendsto_add_atTop_nat 1)

lemma unit_eq {b s : ℝ} (hz : 0 < Real.log (cutoff b x)) (hl : 0 < Real.log x) :
    2 * pref (cutoff b x + 1) / Q (cutoff b x) /
        (s * (Real.log (cutoff b x)/Real.log x)) = unitAt b s x := by
  let z := cutoff b x
  have hW := W_pos z
  have hd := density_pos z
  have hn := norm_pos
  have hp : pref (z+1) = density z / W z :=
    (eq_div_iff hW.ne').mpr (by rw [mul_comm,linear_product])
  change 0 < Real.log z at hz
  change 2 * pref (z+1) / Q z / (s * (Real.log z/Real.log x)) =
    Real.log x / (normC * (s * W z))
  rw [hp,Q,D]
  by_cases hs : s = 0
  · simp [hs]
  field_simp

theorem unit_limit {b s : ℝ} (hb : 0 < b) (hs : 0 < s) :
    Tendsto (unitAt b s) atTop (𝓝 (2*singular/(s*b))) := by
  have h := cutoff_top hb
  have hi := (((pref_limit.comp h).const_mul 2).div (Q_limit.comp h) one_ne_zero).div
    ((cutoff_limit hb).const_mul s) (mul_pos hs hb).ne'
  rw [div_one] at hi
  refine hi.congr' ?_
  filter_upwards [(log_nat.comp h).eventually_gt_atTop 0,log_nat.eventually_gt_atTop 0]
    with x hz hl
  exact unit_eq hz hl

lemma basic_unit : Tendsto (unitAt base (budget base)) atTop
    (𝓝 (2*singular/(497/1000))) := by
  have hb : 0 < base := by unfold base;norm_num
  have hs : 0 < budget base := div_pos (by unfold depth;norm_num) hb
  convert unit_limit hb hs using 2
  rw [budget,div_mul_cancel₀ _ hb.ne'];rfl
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}

def z8 := cutoff base
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open MeasureTheory (volume)
open intervalIntegral (integral_finsetSum integral_const_mul integral_mul_const integral_mono_on integral_const integral_nonneg integral_congr integral_add_adjacent_intervals integral_of_le)
open TwinEnergy (feeP feeP_pos)
open TwinGram (primesBetween primeLog_err primeLog_interval)
variable {k : ℕ} {a b : ℝ}

theorem sieve_value : (0.9076:ℝ) ≤ topNum false (3479/1000) := by
  rw [TwinChen.lower_log (by norm_num) (by norm_num)]
  have h := log_tail_lower (by norm_num : (0:ℝ) ≤ 521/3000) (by norm_num)
  rw [show (1:ℝ)-521/3000=(3479/1000-1)/3 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at h
  unfold logTail at h
  linarith only [h,Real.log_three_gt_d9]
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)

def beta7 := (1/7:ℝ)

def z7 := cutoff beta7

lemma beta7_pos : 0 < beta7 := by unfold beta7;norm_num

lemma z8_z7 (x : ℕ) : z8 x ≤ z7 x :=
  cutoff_mono (show base ≤ beta7 by unfold base beta7;norm_num) x
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)
open TwinLinear (fits node_valid sub_valid node_subset node_lift loss loss_total sieveSet finite_sieve event_rules ex_rates telescope benchmark)
open TwinSelberg (support scale mem_support valid tau_bv)
open TwinChen (budget_product scale_error)
open ShiftedPrimeBrun (modulus)

def s7 := budget beta7

def unit7 (x : ℕ) := (x:ℝ)/(normC*(s7*W (z7 x)))

lemma s7_eq : s7 = 3479/1000 := by norm_num [s7,budget,depth,beta7]

lemma s7_pos : 0 < s7 := by rw [s7_eq];norm_num

lemma fits7 : ∀ᶠ x : ℕ in atTop, fits (z7 x) (s7-2) (2*scale (249/1000) x) 1 := by
  have he : 0+s7*beta7 ≤ depth := by unfold s7 budget beta7;linarith
  filter_upwards [budget_product beta7_pos (by unfold beta7;norm_num) s7_pos
    (by rw [s7_eq];norm_num) he] with x hx
  intro J hJ
  have h1 : valid 1 := by simp [valid]
  have hv := node_valid h1 hJ
  have hl := node_lift hJ
  rw [show 2+(s7-2)=s7 by ring] at hl
  refine mem_support.mpr ⟨hv,(below_cap hv.pos).mpr ?_⟩
  rw [one_mul]
  unfold scale
  linarith only [hx _ hl]

lemma loss7 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, loss x (z7 x) (s7-2) 1 ≤ ε*mainScale x := by
  obtain ⟨C,hc,h⟩ := tau_bv (r:=249/1000) (by norm_num) (by norm_num)
  filter_upwards [fits7,h,scale_error hc.le he] with x hh hx hs
  have hv : ∀ d ∈ ({1} : Finset ℕ), valid d := by simp [valid]
  have hw : ∀ d ∈ ({1} : Finset ℕ), fits (z7 x) (s7-2) (2*scale (249/1000) x) d :=
    by simpa using hh
  simpa using (loss_total hv hw).trans ((hx false).trans hs)

def full7 (x : ℕ) := survivors x 1 (z7 x)

lemma full7_lower : controlled (fun x => 0.9076 * unit7 x - full7 x) 0 := by
  intro ε he
  rw [zero_add]
  filter_upwards [loss7 he,eventually_gt_atTop 0] with x hv hx
  have hs := s7_pos
  have hw := W_pos (z7 x)
  have hz : sieveSet (z7 x) 1 = oddPrimes (z7 x) := by simp [sieveSet]
  have hl : level rate (sieveSet (z7 x) 1) = W (z7 x) := by rw [hz];rfl
  have hd : valid 1 := by simp [valid]
  have h1 := (finite_sieve (event_rules x 1) ∅ (ex_rates (z7 x) 1)
    (X:=(x:ℝ)/Nat.totient 1) (by positivity)
    (L:=(2+(s7-2))*level rate (sieveSet (z7 x) 1)) (by
      rw [hl,show 2+(s7-2) = s7 by ring]
      positivity)).1
  rw [telescope x (z7 x) (s7-2) hd,benchmark,hl,
    show 2+(s7-2) = s7 by ring,
    mul_div_cancel_right₀ _ hw.ne',Nat.totient_one,Nat.cast_one,div_one] at h1
  have hv' : 0.9076 ≤ topNum false s7 := by rw [s7_eq];exact sieve_value
  change 0.9076*unit7 x - full7 x ≤ _
  rw [sub_le_iff_le_add']
  refine le_trans ?_ (h1.trans (add_le_add (le_refl _) hv))
  rw [mul_comm (0.9076:ℝ)]
  exact mul_le_mul_of_nonneg_left hv' (by have := norm_pos;unfold unit7;positivity)
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)

def core7 (x : ℕ) := (members x 1 (z7 x)).filter fun p => p+2 ≤ 2*x ∧ Squarefree (p+2)

def coreMass7 (x : ℕ) := ∑ p ∈ core7 x, Real.log p

lemma initial7 (x : ℕ) : members x 1 (z7 x) ⊆ initial x := by
  intro p hp
  obtain ⟨hl,hu,hp,hd,hf⟩ := members_iff.mp hp
  refine members_iff.mpr ⟨hl,hu,hp,hd,fun q hq => hf q ?_⟩
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hq
  exact Finset.mem_sdiff.mpr ⟨(filter_subset_filter _ (Nat.primesLE_mono (z8_z7 x))) ha,hb⟩

lemma core7_error : controlled (fun x => full7 x - coreMass7 x) 0 := by
  refine controlled.of_eventual (Eventually.of_forall ?_) core_error
  intro x
  rw [full_difference,full7,mass_members,coreMass7,←sum_sdiff_eq_sub
    (show core7 x ⊆ members x 1 (z7 x) from filter_subset _ _)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Real.log_natCast_nonneg _)
  intro p hp
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hp
  exact Finset.mem_sdiff.mpr ⟨initial7 x ha,fun hc =>
    hb (mem_filter.mpr ⟨ha,(mem_filter.mp hc).2⟩)⟩

lemma unit7_limit : Tendsto (unitAt beta7 s7) atTop (𝓝 (2*singular/(497/1000))) := by
  convert unit_limit beta7_pos s7_pos using 2
  rw [s7,budget,div_mul_cancel₀ _ beta7_pos.ne'];rfl

theorem core7_lower :
    ∀ᶠ x : ℕ in atTop, 3.651*singular*x ≤ coreMass7 x * Real.log x := by
  have hw := unit7_limit.eventually_const_lt
    (show 4.024*singular < 2*singular/(497/1000) by linarith only [singular_pos])
  have hw' := basic_unit.eventually_lt_const
    (show 2*singular/(497/1000) < 4.03*singular by linarith only [singular_pos])
  filter_upwards [(full7_lower.add core7_error) 0.0002 (by norm_num),hw,hw']
    with x hh hu hv
  have hh' : 0.9076*unit7 x - 0.0002*mainScale x ≤ coreMass7 x := by linarith only [hh]
  have he : mainScale x * Real.log x = unitAt base (budget base) x * x := by
    unfold mainScale W₀ unitAt;ring
  have he' : unit7 x * Real.log x = unitAt beta7 s7 x * x := by
    unfold unit7 z7 unitAt;ring
  have hs := mul_le_mul_of_nonneg_right hh' (Real.log_natCast_nonneg x)
  rw [sub_mul,mul_assoc,mul_assoc (0.0002:ℝ),he,he'] at hs
  have hp := mul_nonneg singular_pos.le (Nat.cast_nonneg (α:=ℝ) x)
  linarith only [hs,hp,mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) x),
    mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg (α:=ℝ) x)]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)

lemma core7_free (hx : 2 ≤ x) (hp : p ∈ core7 x) : Free (z7 x) (p+2) := by
  intro q hq hd
  obtain ⟨ha,hq⟩ := Nat.mem_primesLE.mp hq
  have hh := factor_rule hx (mem_filter.mp hp).1 hq hd ha
  simp at hh
end
end TwinBuchstab
end

section
namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)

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
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)
open ArithmeticFunction (cardFactors cardFactors_mul)

lemma explicit_core7 (hx : 2 ≤ x) :
    core7 x = (Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7) := by
  ext p
  rw [core7_iff hx,mem_filter,mem_Ioc]
  exact ⟨fun h => ⟨⟨h.1,by have := h.2.1;omega⟩,h.2⟩, fun h => ⟨h.1.1,h.2⟩⟩
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)
open TwinLinear (fits node_valid sub_valid node_subset node_lift loss loss_total sieveSet finite_sieve event_rules ex_rates telescope benchmark)
open TwinSelberg (support scale mem_support valid tau_bv)
open TwinChen (budget_product scale_error)
open ShiftedPrimeBrun (modulus)
open TwinLinear (flat)

def beta10 := (1/10:ℝ)

def z10 := cutoff beta10

def s10 := (3:ℝ)

def unit10 (x : ℕ) := (x:ℝ)/(normC*(s10*W (z10 x)))

lemma s10_pos : 0 < s10 := by unfold s10;norm_num

lemma beta10_pos : 0 < beta10 := by unfold beta10;norm_num

lemma fits10 : ∀ᶠ x : ℕ in atTop, fits (z10 x) (s10-2) (2*scale (249/1000) x) 1 := by
  have he : 0+s10*beta10 ≤ depth := by norm_num [s10,beta10,depth]
  filter_upwards [budget_product beta10_pos (by unfold beta10;norm_num) s10_pos
    (by unfold s10;norm_num) he] with x hx
  intro J hJ
  have h1 : valid 1 := by simp [valid]
  have hv := node_valid h1 hJ
  have hl := node_lift hJ
  rw [show 2+(s10-2)=s10 by ring] at hl
  refine mem_support.mpr ⟨hv,(below_cap hv.pos).mpr ?_⟩
  rw [one_mul]
  unfold scale
  linarith only [hx _ hl]

lemma loss10 {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, loss x (z10 x) (s10-2) 1 ≤ ε*mainScale x := by
  obtain ⟨C,hc,h⟩ := tau_bv (r:=249/1000) (by norm_num) (by norm_num)
  filter_upwards [fits10,h,scale_error hc.le he] with x hh hx hs
  have hv : ∀ d ∈ ({1} : Finset ℕ), valid d := by simp [valid]
  have hw : ∀ d ∈ ({1} : Finset ℕ), fits (z10 x) (s10-2) (2*scale (249/1000) x) d :=
    by simpa using hh
  simpa using (loss_total hv hw).trans ((hx false).trans hs)

def full10 (x : ℕ) := survivors x 1 (z10 x)

lemma full10_upper : controlled (fun x => full10 x - unit10 x) 0 := by
  intro ε he
  rw [zero_add]
  filter_upwards [loss10 he,eventually_gt_atTop 0] with x hv hx
  have hs := s10_pos
  have hw := W_pos (z10 x)
  have hz : sieveSet (z10 x) 1 = oddPrimes (z10 x) := by simp [sieveSet]
  have hl : level rate (sieveSet (z10 x) 1) = W (z10 x) := by rw [hz];rfl
  have hd : valid 1 := by simp [valid]
  have h1 := (finite_sieve (event_rules x 1) ∅ (ex_rates (z10 x) 1)
    (X:=(x:ℝ)/Nat.totient 1) (by positivity)
    (L:=(2+(s10-2))*level rate (sieveSet (z10 x) 1)) (by
      rw [hl,show 2+(s10-2) = s10 by ring]
      positivity)).2
  rw [telescope x (z10 x) (s10-2) hd,benchmark,hl,
    show 2+(s10-2) = s10 by ring,
    mul_div_cancel_right₀ _ hw.ne',Nat.totient_one,Nat.cast_one,div_one] at h1
  rw [flat (by unfold s10;norm_num),mul_one] at h1
  change full10 x - unit10 x ≤ _
  rw [sub_le_iff_le_add']
  exact h1.trans (add_le_add le_rfl hv)

theorem mass10_upper :
    ∀ᶠ x : ℕ in atTop, full10 x * Real.log x ≤ 9*x := by
  have hw := (unit_limit beta10_pos s10_pos).eventually_lt_const
    (show 2*singular/(s10*beta10) < 8.81 by
      unfold s10 beta10;rw [div_lt_iff₀ (by norm_num)];linarith only [TwinConstant.bounds.2])
  have hw' := basic_unit.eventually_lt_const
    (show 2*singular/(497/1000) < 5.32 by linarith only [TwinConstant.bounds.2])
  filter_upwards [full10_upper 0.01 (by norm_num),hw,hw'] with x hh hu hv
  have he : mainScale x * Real.log x = unitAt base (budget base) x * x := by
    unfold mainScale W₀ unitAt;ring
  have he' : unit10 x * Real.log x = unitAt beta10 s10 x * x := by
    unfold unit10 z10 unitAt;ring
  have hs := mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg x)
  rw [sub_mul,he',mul_assoc (0+0.01:ℝ),he] at hs
  linarith only [hs,Nat.cast_nonneg (α:=ℝ) x,
    mul_le_mul_of_nonneg_right hu.le (Nat.cast_nonneg (α:=ℝ) x),
    mul_le_mul_of_nonneg_right hv.le (Nat.cast_nonneg (α:=ℝ) x)]
end
end TwinBuchstab

namespace TwinBuchstab
open Filter Finset ArithmeticFunction
open TwinInteger (Free sift mem_sift density density_pos)
open TwinLinear (topNum start profile normC norm_pos norm_upper norm_lower normal top_cont profile_cont top_begin top_profile delay top_deriv cutoff cutoff_top cutoff_limit cutoff_bound)
open TwinSelberg (cap below_cap cap_log cap_pos cap_mono)
open TwinBilinear (log_nat)
open TwinMain (singular)
open TwinSelberg (singular_pos)
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius Classical
noncomputable section
variable {z x m n d K : ℕ} {t u : ℝ}
open TwinInteger (smoothSet smooth_mono smooth_tail mass freq)
open TwinLinear (W W_pos rate oddPrimes level)
open TwinConstant (pref)
open TwinMain (localDensity singular_product)
open TwinChen (base depth budget W₀ mainScale core coreMass core_error)
open TwinBilinear (window)
open TwinChen (initial)
open TwinLinear (members_iff factor_rule)
variable {p q : ℕ}
open TwinLinear (members survivors mass_members cutoff_mono)
open TwinChen (controlled fullMass discarded full_difference)
open TwinLinear (fits node_valid sub_valid node_subset node_lift loss loss_total sieveSet finite_sieve event_rules ex_rates telescope benchmark)
open TwinSelberg (support scale mem_support valid tau_bv)
open TwinChen (budget_product scale_error)
open ShiftedPrimeBrun (modulus)
open TwinLinear (flat)

def localCandidates (x : ℕ) := (Ioc x (2*x)).filter (fun p : ℕ => decide (p.Prime ∧ ∀ d : Fin (p+3),
      2 ≤ d.val → d.val^10 ≤ p+2 → ¬ d.val ∣ p+2) = true)

lemma candidate_sub (hx : 0 < x) :
    localCandidates x ⊆ members x 1 (z10 x) := by
  intro p hp
  obtain ⟨hi,ht⟩ := mem_filter.mp hp
  obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
  obtain ⟨hp,hd⟩ := decide_eq_true_eq.mp ht
  refine members_iff.mpr ⟨hl,hu,hp,one_dvd _,fun q hq => ?_⟩
  obtain ⟨hq,hh⟩ := mem_filter.mp (Finset.mem_sdiff.mp hq).1
  obtain ⟨ha,hq⟩ := Nat.mem_primesLE.mp hq
  have hq0 := hq.pos
  have hb := (below_cap hq0).mp ha
  have h10 : q^10 ≤ x := by
    rw [←Nat.cast_le (α:=ℝ),←Real.log_le_log_iff (by positivity) (by positivity),
      Nat.cast_pow,Real.log_pow,Nat.cast_ofNat]
    unfold scale beta10 at hb
    linarith only [hb]
  have h1 := Nat.le_self_pow (by decide : (10:ℕ) ≠ 0) q
  exact hd ⟨q,by omega⟩ hh.le (h10.trans (by omega))

lemma local_upper :
    ∀ᶠ x : ℕ in atTop, (localCandidates x).card*Real.log x^2 ≤ 9*x := by
  filter_upwards [mass10_upper,eventually_gt_atTop 0] with x h hx
  rw [pow_two,←mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg x)) h
  rw [full10,mass_members,←nsmul_eq_mul,←sum_const]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (candidate_sub hx)
    (fun _ _ _ => Real.log_natCast_nonneg _))
  exact sum_le_sum fun p hp => Real.log_le_log (Nat.cast_pos.mpr hx)
    (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).1.le)

lemma core7_count :
    ∀ᶠ x : ℕ in atTop, 4.819*x ≤ (core7 x).card*Real.log x^2 := by
  filter_upwards [core7_lower,log_nat.eventually_ge_atTop 20000,eventually_gt_atTop 0]
    with x h hl hx
  have hh : coreMass7 x ≤ (core7 x).card*(1+Real.log x) := by
    rw [coreMass7,←nsmul_eq_mul,←sum_const]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨_,hu,hp',_⟩ := members_iff.mp (mem_filter.mp hp).1
    exact (Real.log_le_log (Nat.cast_pos.mpr hp'.pos) (Nat.cast_le.mpr hu)).trans
      (TwinGram.two_log _ hx)
  have ht : (1+Real.log x)*Real.log x ≤ 1.00005*Real.log x^2 := by
    rw [pow_two,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hl]) (Real.log_natCast_nonneg _)
  have he := mul_le_mul_of_nonneg_right hh (Real.log_natCast_nonneg x)
  rw [mul_assoc] at he
  have hw := he.trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) _))
  linarith only [h,hw,Nat.cast_nonneg (α:=ℝ) x,
    mul_le_mul_of_nonneg_right TwinConstant.bounds.1.le (Nat.cast_nonneg (α:=ℝ) x)]

theorem seventh_comparison : OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H1 := by
  unfold OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H1
  filter_upwards [local_upper,core7_count,eventually_ge_atTop 2] with x hu hl hx
  change 4.817*x + (localCandidates x).card*Real.log x^2/10000 ≤
    ((((Ioc x (2*x)).filter (fun p =>
      p+2 ≤ 2*x ∧ p.Prime ∧ Squarefree (p+2) ∧ x < (p+2).minFac^7)).card):ℝ)*Real.log x^2
  rw [←explicit_core7 hx]
  linarith only [hu,hl,Nat.cast_nonneg (α:=ℝ) x]
end
end TwinBuchstab
end

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R3_H2_R2.H1 := TwinBuchstab.seventh_comparison
