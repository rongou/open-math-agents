import OMAStatements.S_mo_95260
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_95260

lemma q_succ (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) (x : ℝ) :
    quadrature A a h (n + 1) x = h (max (-1) (min x 0)) +
      A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a) := rfl

lemma q_zero (A a : ℝ) (h : ℝ → ℝ) (x : ℝ) :
    quadrature A a h 0 x = h (max (-1) (min x 0)) := rfl

lemma q_cont_pos (A a : ℝ) (h : ℝ → ℝ) (hA : 0 < A) (ha : 0 < a)
    (hc : ContinuousOn h (Set.Icc (-1) 0)) (hp : ∀ x ∈ Set.Icc (-1 : ℝ) 0, 0 < h x) (n : ℕ) :
    Continuous (quadrature A a h n) ∧ ∀ x, 0 < quadrature A a h n x := by
  have hcl : Continuous (fun x : ℝ => h (max (-1) (min x 0))) := by
    refine hc.comp_continuous (by fun_prop) fun x => ⟨le_max_left _ _, ?_⟩
    exact max_le (by norm_num) (min_le_right _ _)
  have hclp : ∀ x : ℝ, 0 < h (max (-1) (min x 0)) := fun x =>
    hp _ ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  induction n with
  | zero => exact ⟨hcl, hclp⟩
  | succ n ih =>
    obtain ⟨ic, ip⟩ := ih
    have hf : Continuous (fun t => (quadrature A a h n (t - 1)) ^ a) :=
      (Real.continuous_rpow_const ha.le).comp (ic.comp (by fun_prop))
    refine ⟨?_, fun x => ?_⟩
    · have hprim : Continuous (fun u => ∫ t in (0 : ℝ)..u, (quadrature A a h n (t - 1)) ^ a) :=
        continuous_iff_continuousAt.mpr fun u =>
          (hf.integral_hasStrictDerivAt 0 u).hasDerivAt.continuousAt
      have : quadrature A a h (n + 1) = fun x => h (max (-1) (min x 0)) +
          A * (∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a) := rfl
      rw [this]
      exact hcl.add (continuous_const.mul (hprim.comp (by fun_prop)))
    · rw [q_succ]
      have : 0 ≤ ∫ t in (0 : ℝ)..max x 0, (quadrature A a h n (t - 1)) ^ a :=
        intervalIntegral.integral_nonneg (le_max_right _ _)
          fun t _ => Real.rpow_nonneg (ip _).le _
      have := hclp x
      positivity

lemma q_agree (A a : ℝ) (h : ℝ → ℝ) (n : ℕ) :
    ∀ x : ℝ, x ≤ n → quadrature A a h (n + 1) x = quadrature A a h n x := by
  induction n with
  | zero =>
    intro x hx
    rw [q_succ, q_zero]
    simp only [Nat.cast_zero] at hx
    rw [max_eq_right hx]
    simp
  | succ n ih =>
    intro x hx
    rw [q_succ, q_succ A a h n x]
    congr 2
    refine intervalIntegral.integral_congr fun t ht => ?_
    have hmax : max x 0 ≤ (n : ℝ) + 1 := max_le (by exact_mod_cast hx) (by positivity)
    rw [Set.uIcc_of_le (le_max_right _ _)] at ht
    rw [ih (t - 1) (by linarith [ht.2])]

lemma q_agree' (A a : ℝ) (h : ℝ → ℝ) (n m : ℕ) (hnm : n ≤ m) (x : ℝ) (hx : x ≤ n) :
    quadrature A a h m x = quadrature A a h n x := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    rw [q_agree A a h m x (hx.trans (by exact_mod_cast hm)), ih]

end OMA.S_mo_95260

open OMA.S_mo_95260 in
theorem OMA.solution : type_of% @OMA.S_mo_95260.main := by
  intro A a h hA ha ha1 hc hp
  set q := quadrature A a h with hq
  have key : ∀ (n : ℕ) (x : ℝ), x ≤ n → q ⌈x⌉₊ x = q n x := by
    intro n x hx
    exact (q_agree' A a h _ _ (Nat.ceil_le.mpr hx) x (Nat.le_ceil x)).symm
  have hcp := q_cont_pos A a h hA ha hc hp
  have loc : ∀ x : ℝ, (fun u => q ⌈u⌉₊ u) =ᶠ[nhds x] q (⌈x⌉₊ + 1) := by
    intro x
    have : Set.Iio ((⌈x⌉₊ + 1 : ℕ) : ℝ) ∈ nhds x := by
      refine Iio_mem_nhds ?_
      push_cast
      linarith [Nat.le_ceil x]
    filter_upwards [this] with u hu
    exact key _ u (le_of_lt hu)
  refine ⟨fun u => q ⌈u⌉₊ u, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    exact (((hcp _).1.continuousAt).congr (loc x).symm).continuousWithinAt
  · intro x hx
    simp only
    rw [key 0 x (by simpa using hx.2)]
    show h (max (-1) (min x 0)) = h x
    rw [min_eq_left hx.2, max_eq_right hx.1]
  · intro x _
    exact (hcp _).2 x
  · intro x hx
    set m := ⌈x⌉₊
    have hf : Continuous (fun t => (q m (t - 1)) ^ a) :=
      (Real.continuous_rpow_const ha.le).comp ((hcp m).1.comp (by fun_prop))
    have hd : HasDerivAt (fun u => h 0 + A * ∫ t in (0 : ℝ)..u, (q m (t - 1)) ^ a)
        (A * (q m (x - 1)) ^ a) x :=
      ((hf.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul A).const_add _
    have e1 : q (m + 1) =ᶠ[nhds x]
        (fun u => h 0 + A * ∫ t in (0 : ℝ)..u, (q m (t - 1)) ^ a) := by
      filter_upwards [Ioi_mem_nhds hx] with u hu
      show h (max (-1) (min u 0)) + A * (∫ t in (0 : ℝ)..max u 0, (q m (t - 1)) ^ a) = _
      rw [min_eq_right (le_of_lt hu), max_eq_left (a := u) (b := 0) (le_of_lt hu)]
      norm_num
    have hy : q ⌈x - 1⌉₊ (x - 1) = q m (x - 1) :=
      key m (x - 1) (by linarith [Nat.le_ceil x])
    show HasDerivAt (fun u => q ⌈u⌉₊ u) (A * (q ⌈x - 1⌉₊ (x - 1)) ^ a) x
    rw [hy]
    exact hd.congr_of_eventuallyEq ((loc x).trans e1)
  · intro n x hx
    exact key n x hx
