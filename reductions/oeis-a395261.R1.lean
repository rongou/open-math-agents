import OMAStatements.S_oeis_a395261
import Mathlib

/-!
Source: https://oeis.org/A395261.

The self-convolution limit follows from the logarithmic growth rate of the original
sequence. The middle summand supplies the lower bound, and concavity gives the same
exponential scale as a uniform upper bound for every summand. The number of
summands produces only a lower-order logarithmic term.

Bhatia, Prasad and Arora (1997), equation (6), give positive lower and finite upper
bounds for the normalized logarithms of multidimensional partition counts. Their
bounds do not establish convergence.
-/

open Filter Finset
open scoped Topology Asymptotics
namespace OMA.R_oeis_a395261_R1

private theorem midpoint_bound {a x y : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x^a + y^a ≤ (2 : ℝ)^(1-a)*(x+y)^a := by
  have h : (1/2 : ℝ) • x^a + (1/2 : ℝ) • y^a ≤ ((1/2 : ℝ) • x + (1/2 : ℝ) • y)^a :=
    (Real.concaveOn_rpow ha.le ha₁).2
    (show x ∈ Set.Ici (0 : ℝ) from hx) (show y ∈ Set.Ici (0 : ℝ) from hy)
    (by norm_num) (by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*x+1/2*y = (x+y)/2 by ring, Real.div_rpow (by positivity) (by norm_num)] at h
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one, div_mul_eq_mul_div]
  have hh := (le_div_iff₀ (show 0 < (2 : ℝ)^a by positivity)).mp h
  apply (le_div_iff₀ (show 0 < (2 : ℝ)^a by positivity)).mpr
  nlinarith only [hh]

private theorem floor_half :
    Tendsto (fun n : ℕ => ((n/2 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (tendsto_nat_floor_mul_div_atTop (a := (1/2 : ℝ)) (by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  apply h.congr
  intro n
  change (⌊(1/2 : ℝ)*(n : ℝ)⌋₊ : ℝ)/(n : ℝ) = ((n/2 : ℕ) : ℝ)/(n : ℝ)
  rw [show (1/2 : ℝ)*(n : ℝ) = (n : ℝ)/2 by ring]
  simpa using congrArg (fun u : ℕ => (u : ℝ) / (n : ℝ)) (Nat.floor_div_natCast (n : ℝ) 2)


private theorem ceil_half :
    Tendsto (fun n : ℕ => ((n-n/2 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 (1/2 : ℝ)) := by
  have h := (show Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) from tendsto_const_nhds).sub
    floor_half
  rw [show (1 : ℝ) - 1/2 = 1/2 by norm_num] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [Nat.cast_sub (Nat.div_le_self _ _), sub_div, div_self (by positivity)]

private theorem halfScale (a : ℝ) :
    (1/2 : ℝ)^a + (1/2 : ℝ)^a = (2 : ℝ)^(1-a) := by
  rw [Real.rpow_sub (by norm_num : (0:ℝ)<2), Real.rpow_one,
    Real.div_rpow (by norm_num : (0:ℝ)≤1) (by norm_num : (0:ℝ)≤2), Real.one_rpow]
  ring

private theorem split_limit {f : ℕ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hf : Tendsto (fun n : ℕ => Real.log (f n)/(n:ℝ)^a) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => (Real.log (f (n/2)) + Real.log (f (n-n/2)))/(n:ℝ)^a)
      atTop (𝓝 ((2 : ℝ)^(1-a)*C)) := by
  have hindex₁ : Tendsto (fun n : ℕ => n/2) atTop atTop :=
    tendsto_atTop.2 (fun N => (eventually_ge_atTop (2*N)).mono fun n hn => by omega)
  have hindex₂ : Tendsto (fun n : ℕ => n-n/2) atTop atTop :=
    tendsto_atTop.2 (fun N => (eventually_ge_atTop (2*N)).mono fun n hn => by omega)
  have hcont := Real.continuousAt_rpow_const (1/2 : ℝ) a (Or.inr ha.le)
  have hh₁ := (hf.comp hindex₁).mul (hcont.tendsto.comp floor_half)
  have hh₂ := (hf.comp hindex₂).mul (hcont.tendsto.comp ceil_half)
  have h := hh₁.add hh₂
  rw [← mul_add,halfScale,mul_comm C] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp only [Function.comp_apply]
  rw [Real.div_rpow (by positivity) (by positivity),
    Real.div_rpow (by positivity) (by positivity), add_div]
  have h₁ : 0 < ((n/2 : ℕ):ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n/2 by omega)) _
  have h₂ : 0 < ((n-n/2 : ℕ):ℝ)^a :=
    Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n-n/2 by omega)) _
  field_simp


/-- The logarithmic asymptotic of the self-convolution of a positive sequence,
at sublinear power scale. The midpoint supplies the lower bound. Concavity
bounds all summands by the same exponential scale. -/
theorem convolution_limit {f : ℕ → ℝ} {a C : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (hfpos : ∀ n, 0 < f n) (hC : 0 ≤ C)
    (hf : Tendsto (fun n : ℕ => Real.log (f n)/(n:ℝ)^a) atTop (𝓝 C)) :
    Tendsto (fun n : ℕ => Real.log (∑ k ∈ range (n+1), f k * f (n-k))/(n:ℝ)^a)
      atTop (𝓝 ((2 : ℝ)^(1-a)*C)) := by
  let A := (2 : ℝ)^(1-a)
  have hA : 0 < A := by dsimp [A]; positivity
  have hAtop : Tendsto (fun n : ℕ => (n : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have hspos n : 0 < ∑ k ∈ range (n+1), f k * f (n-k) :=
    Finset.sum_pos (fun k _ => mul_pos (hfpos k) (hfpos (n-k))) (by simp)
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro b hb
    filter_upwards [(tendsto_order.1 (split_limit ha hf)).1 b hb] with n hn
    apply hn.trans_le
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [← Real.log_mul (hfpos _).ne' (hfpos _).ne']
    exact Real.log_le_log (mul_pos (hfpos _) (hfpos _))
      (Finset.single_le_sum (fun k _ => mul_nonneg (hfpos k).le (hfpos (n-k)).le)
        (mem_range.mpr (by omega : n/2 < n+1)))
  · intro b hb
    let e := (b-A*C)/(2*A)
    have he : 0 < e := div_pos (sub_pos.mpr hb) (by positivity)
    have hCe : 0 < C+e := by linarith
    obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_order.1 hf).2 (C+e) (by linarith))
    let D := ∑ n ∈ range (N+1), |Real.log (f n)|
    have hD : 0 ≤ D := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hbound (n : ℕ) : Real.log (f n) ≤ D+(C+e)*(n:ℝ)^a := by
      by_cases h : N+1 ≤ n
      · have hn : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _
        have ht := (div_lt_iff₀ hn).mp (hN n (by omega))
        linarith
      · have hh : |Real.log (f n)| ≤ D := Finset.single_le_sum
          (fun i _ => abs_nonneg (Real.log (f i))) (mem_range.mpr (by omega))
        exact (le_abs_self _).trans (hh.trans (le_add_of_nonneg_right
          (mul_nonneg hCe.le (Real.rpow_nonneg (by positivity) _))))
    have term_upper (n k : ℕ) (hk : k ∈ range (n+1)) :
        f k * f (n-k) ≤ Real.exp (2*D+A*(C+e)*(n:ℝ)^a) := by
      have hkn : k ≤ n := by have := mem_range.mp hk; omega
      have hc := midpoint_bound ha ha₁ (show 0 ≤ (k:ℝ) by positivity)
        (show 0 ≤ ((n-k:ℕ):ℝ) by positivity)
      rw [← Nat.cast_add, Nat.add_sub_of_le hkn] at hc
      have hh := mul_le_mul_of_nonneg_left hc hCe.le
      apply Real.le_exp_of_log_le
      rw [Real.log_mul (hfpos _).ne' (hfpos _).ne']
      nlinarith only [hbound k,hbound (n-k),hh]
    have hlog (n : ℕ) : Real.log (∑ k ∈ range (n+1), f k * f (n-k)) ≤
        Real.log ((n:ℝ)+1)+2*D+A*(C+e)*(n:ℝ)^a := by
      have hh : (∑ k ∈ range (n+1), f k * f (n-k)) ≤
          ((n:ℝ)+1)*Real.exp (2*D+A*(C+e)*(n:ℝ)^a) :=
        (Finset.sum_le_sum (s := range (n+1)) (term_upper n)).trans_eq (by simp)
      have ht := Real.log_le_log (hspos n) hh
      rw [Real.log_mul (by positivity : (n:ℝ)+1 ≠ 0) (Real.exp_pos _).ne', Real.log_exp] at ht
      linarith
    have htlog : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/(n:ℝ)^a) atTop (𝓝 0) := by
      have hsmall : Tendsto (fun n : ℕ => Real.log (n:ℝ)/(n:ℝ)^a) atTop (𝓝 0) :=
        (isLittleO_log_rpow_atTop ha).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
      have hbig := (hAtop.const_div_atTop (Real.log 2)).add hsmall
      rw [zero_add] at hbig
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbig
      · exact Eventually.of_forall fun n => div_nonneg
          (Real.log_nonneg (by linarith [show 0 ≤ (n : ℝ) by positivity])) (Real.rpow_nonneg (by positivity) _)
      · filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
        have hle : Real.log ((n:ℝ)+1) ≤ Real.log (2*(n:ℝ)) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity : (n:ℝ) ≠ 0)] at hle
        rw [← add_div]
        exact div_le_div_of_nonneg_right hle (by positivity)
    have herror := htlog.add (hAtop.const_div_atTop (2*D))
    rw [zero_add] at herror
    have hmargin : 0 < b-A*(C+e) := by
      have heq : 2*A*e=b-A*C := by
        dsimp [e]
        field_simp
      nlinarith only [heq,hb]
    filter_upwards [(tendsto_order.1 herror).2 _ hmargin, eventually_gt_atTop (0:ℕ)] with n hn hnpos
    have hn' : 0 < (n:ℝ)^a := Real.rpow_pos_of_pos (by positivity) _
    have hh := (div_le_div_iff_of_pos_right hn').mpr (hlog n)
    rw [add_div, add_div, mul_div_cancel_right₀ _ hn'.ne'] at hh
    linarith


open OMA.S_oeis_a395261 Finset

theorem solid_pos (n : ℕ) : 0 < solidPartitions n := by
  classical
  unfold solidPartitions
  apply (Set.ncard_pos (Set.toFinite _)).2
  cases n with
  | zero =>
    exact ⟨∅, by simp [IsLowerSet]⟩
  | succ n =>
    let point (i : Fin (n+1)) : Fin 4 → Fin (n+1) := Pi.single 0 i
    have hpoint (i : Fin (n+1)) : point i 0 = i := Pi.single_eq_same _ _
    have hinj : Function.Injective point := by
      intro i j h
      simpa only [hpoint] using congrFun h 0
    refine ⟨Finset.univ.image point, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro x y hxy hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      apply Finset.mem_image.mpr
      refine ⟨y 0, Finset.mem_univ _, ?_⟩
      funext j
      by_cases hj : j = 0
      · subst j
        exact hpoint _
      · have hxj : point i j = 0 := Pi.single_eq_of_ne hj _
        have hyj : y j ≤ 0 := hxj ▸ hxy j
        exact (show point (y 0) j = 0 from Pi.single_eq_of_ne hj _).trans
          (le_antisymm hyj (Fin.zero_le _)).symm

/-- Existence of a finite logarithmic growth constant for solid partitions. -/
def H1 : Prop := ∃ C : ℝ,
  Tendsto (fun n : ℕ => Real.log (solidPartitions n) / (n : ℝ) ^ (3/4 : ℝ))
    atTop (𝓝 C)

/-- A positive eventual lower bound for the normalized log-count of solid
partitions, the lower bound in Bhatia–Prasad–Arora's equation (6). -/
def H2 : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ᶠ n : ℕ in atTop, c ≤ Real.log (solidPartitions n) / (n : ℝ) ^ (3/4 : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a395261.main := by
  rintro ⟨C,hC⟩ ⟨c,hc,hlo⟩
  have hcC : c ≤ C := ge_of_tendsto hC hlo
  have hCpos := hc.trans_le hcC
  refine ⟨C,hCpos,hC,?_⟩
  have h := convolution_limit (f := fun n => (solidPartitions n : ℝ))
    (by norm_num : (0 : ℝ) < 3/4) (by norm_num : (3/4 : ℝ) ≤ 1)
    (fun n => by exact_mod_cast solid_pos n) hCpos.le hC
  simpa [selfConvolution, show (1 : ℝ) - 3/4 = 1/4 by norm_num] using h

end OMA.R_oeis_a395261_R1
