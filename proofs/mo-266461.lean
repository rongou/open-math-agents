import OMAStatements.S_mo_266461
import Mathlib

namespace OMA.P_mo_266461

open Real Filter Topology MeasureTheory intervalIntegral
open OMA.S_mo_266461

/-! ### Section 1: Unified power series and calculus for J₀, J₁, I₀, I₁ -/

private noncomputable def q0 (s x : ℝ) : ℝ :=
  ∑' k : ℕ, s ^ k / ((Nat.factorial k : ℝ) ^ 2) * (x / 2) ^ (2 * k)

private noncomputable def q1 (s x : ℝ) : ℝ :=
  ∑' k : ℕ, s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
    (x / 2) ^ (2 * k + 1)

private lemma q2 : besselJ0 = q0 (-1) := rfl
private lemma q3 : besselJ1 = q1 (-1) := rfl
private lemma q4 : besselI0 = q0 1 := by
  ext x; simp [besselI0, q0]
private lemma q5 : besselI1 = q1 1 := by
  ext x; simp [besselI1, q1]

private lemma q6 (R : ℝ) :
    Summable (fun k : ℕ => (R ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) :=
  Real.summable_pow_div_factorial (R ^ 2 / 4)

private lemma q7 (y : ℝ) (k : ℕ) :
    |(y / 2) ^ (2 * k)| = (y ^ 2 / 4) ^ k := by
  rw [abs_pow, pow_mul, sq_abs, div_pow]
  norm_num

private lemma q8 {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) :
    Summable (fun k : ℕ => s ^ k / ((Nat.factorial k : ℝ) ^ 2) * (x / 2) ^ (2 * k)) := by
  refine Summable.of_norm_bounded (q6 x) (fun k => ?_)
  have hfk : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_pow,
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ)), q7]
  have hs1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
  have h1 : |s| ^ k / (Nat.factorial k : ℝ) ^ 2 ≤ 1 / (Nat.factorial k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc |s| ^ k / (Nat.factorial k : ℝ) ^ 2 * (x ^ 2 / 4) ^ k
      ≤ (1 / (Nat.factorial k : ℝ)) * (x ^ 2 / 4) ^ k := by gcongr
    _ = (x ^ 2 / 4) ^ k / (Nat.factorial k : ℝ) := by ring

private lemma q9 {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) :
    Summable (fun k : ℕ => s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
      (x / 2) ^ (2 * k + 1)) := by
  refine Summable.of_norm_bounded ((q6 x).mul_left |x / 2|) (fun k => ?_)
  have hfk : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hfk1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ)),
    abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ)),
    pow_succ, abs_mul, q7]
  have hs1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
  have h1 : |s| ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) ≤
      1 / (Nat.factorial k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  calc |s| ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
          ((x ^ 2 / 4) ^ k * |x / 2|)
      ≤ (1 / (Nat.factorial k : ℝ)) * ((x ^ 2 / 4) ^ k * |x / 2|) := by gcongr
    _ = |x / 2| * ((x ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) := by ring

private lemma q10 (s : ℝ) : q0 s 0 = 1 := by
  unfold q0
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    have : 2 * k ≠ 0 := by omega
    simp [zero_pow this]

private lemma q11 (s : ℝ) : q1 s 0 = 0 := by
  unfold q1
  simp

private lemma q12 {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) :
    HasDerivAt (q0 s) (s * q1 s x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let t : Set ℝ := Set.Ioo (-R) R
  have hx_mem : x ∈ t := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  let f : ℕ → ℝ → ℝ := fun k y => s ^ k / ((Nat.factorial k : ℝ) ^ 2) * (y / 2) ^ (2 * k)
  let f' : ℕ → ℝ → ℝ := fun k y =>
    match k with
    | 0 => 0
    | m + 1 => s * (s ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) *
        (y / 2) ^ (2 * m + 1))
  let u : ℕ → ℝ := fun k =>
    match k with
    | 0 => 0
    | m + 1 => (R / 2) * ((R ^ 2 / 4) ^ m / (Nat.factorial m : ℝ))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (q6 R).mul_left (R / 2)
  have hderiv : ∀ k y, HasDerivAt (f k) (f' k y) y := by
    intro k y
    cases k with
    | zero =>
      have hconst : f 0 = fun _ => (1 : ℝ) := by ext z; simp [f]
      rw [hconst]; exact hasDerivAt_const y 1
    | succ m =>
      have hd1 : HasDerivAt (fun z : ℝ => (z / 2) ^ (2 * (m + 1)))
          (((2 * (m + 1) : ℕ) : ℝ) * (y / 2) ^ (2 * (m + 1) - 1) * (1 / 2)) y := by
        have h := ((hasDerivAt_id y).div_const (2 : ℝ)).fun_pow (2 * (m + 1))
        simpa [one_div] using h
      have hd2 := hd1.const_mul (s ^ (m + 1) / ((Nat.factorial (m + 1) : ℝ) ^ 2))
      refine hd2.congr_deriv ?_
      have hfac : (Nat.factorial (m + 1) : ℝ) = ((m + 1 : ℕ) : ℝ) * (Nat.factorial m : ℝ) := by
        exact_mod_cast Nat.factorial_succ m
      have hexp : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      dsimp only [f']
      rw [hexp, pow_succ, hfac]
      have hne1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hne2 : (Nat.factorial m : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
  have hbound : ∀ k y, y ∈ t → ‖f' k y‖ ≤ u k := by
    intro k y hy
    cases k with
    | zero => simp [f', u]
    | succ m =>
      have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
      have hfk : (1 : ℝ) ≤ (Nat.factorial m : ℝ) := by exact_mod_cast Nat.factorial_pos m
      have hfk1 : (1 : ℝ) ≤ (Nat.factorial (m + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
      change ‖s * (s ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) *
          (y / 2) ^ (2 * m + 1))‖ ≤ R / 2 * ((R ^ 2 / 4) ^ m / (Nat.factorial m : ℝ))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial m : ℝ)),
        abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (m + 1) : ℝ)),
        pow_succ, abs_mul, q7]
      have hs1 : |s| ^ m ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
      have hy2 : |y / 2| ≤ R / 2 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hy2sq : (y ^ 2 / 4) ^ m ≤ (R ^ 2 / 4) ^ m :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [abs_le.mp hyR]) m
      have hcoeff : |s| * (|s| ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ))) ≤
          1 / (Nat.factorial m : ℝ) := by
        calc |s| * (|s| ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)))
            ≤ 1 * (1 / ((Nat.factorial m : ℝ) * 1)) := by
              apply mul_le_mul hs _ (by positivity) zero_le_one
              gcongr
          _ = 1 / (Nat.factorial m : ℝ) := by ring
      calc |s| * (|s| ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)) *
              ((y ^ 2 / 4) ^ m * |y / 2|))
          = (|s| * (|s| ^ m / ((Nat.factorial m : ℝ) * (Nat.factorial (m + 1) : ℝ)))) *
              ((y ^ 2 / 4) ^ m * |y / 2|) := by ring
        _ ≤ (1 / (Nat.factorial m : ℝ)) * ((R ^ 2 / 4) ^ m * (R / 2)) := by
            apply mul_le_mul hcoeff (mul_le_mul hy2sq hy2 (abs_nonneg _) (by positivity))
              (by positivity) (by positivity)
        _ = R / 2 * ((R ^ 2 / 4) ^ m / (Nat.factorial m : ℝ)) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hderiv k y) hbound hx_mem (q8 hs x) hx_mem
  have hsum_eq : (∑' k : ℕ, f' k x) = s * q1 s x := by
    have hsf' : Summable (fun k : ℕ => f' k x) := by
      rw [← summable_nat_add_iff 1]
      exact (q9 hs x).mul_left s
    rw [hsf'.tsum_eq_zero_add]
    simp only [f', zero_add, tsum_mul_left]
    rfl
  rwa [hsum_eq] at htsum

private lemma q13 {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) :
    HasDerivAt (fun y => y * q1 s y) (x * q0 s x) x := by
  let R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  let t : Set ℝ := Set.Ioo (-R) R
  have hx_mem : x ∈ t := ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩
  let f : ℕ → ℝ → ℝ := fun k y =>
    y * (s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) * (y / 2) ^ (2 * k + 1))
  let f' : ℕ → ℝ → ℝ := fun k y =>
    y * (s ^ k / ((Nat.factorial k : ℝ) ^ 2) * (y / 2) ^ (2 * k))
  let u : ℕ → ℝ := fun k => R * ((R ^ 2 / 4) ^ k / (Nat.factorial k : ℝ))
  have hu : Summable u := (q6 R).mul_left R
  have hderiv : ∀ k y, HasDerivAt (f k) (f' k y) y := by
    intro k y
    have hrew : f k = fun z =>
        (s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) * 2 ^ (2 * k + 1))) *
          z ^ (2 * k + 2) := by
      ext z; dsimp only [f]; rw [div_pow]; ring
    rw [hrew]
    have hd := (hasDerivAt_pow (2 * k + 2) y).const_mul
      (s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ) * 2 ^ (2 * k + 1)))
    refine hd.congr_deriv ?_
    dsimp only [f']
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast Nat.factorial_succ k
    have hexp : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hexp, hfac, div_pow, pow_succ, pow_succ]
    have hne1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hne2 : (Nat.factorial k : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
  have hbound : ∀ k y, y ∈ t → ‖f' k y‖ ≤ u k := by
    intro k y hy
    have hyR : |y| ≤ R := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hfk : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    change ‖y * (s ^ k / ((Nat.factorial k : ℝ) ^ 2) * (y / 2) ^ (2 * k))‖ ≤
      R * ((R ^ 2 / 4) ^ k / (Nat.factorial k : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_pow, abs_pow,
      abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ)), q7]
    have hs1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
    have hy2sq : (y ^ 2 / 4) ^ k ≤ (R ^ 2 / 4) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [abs_le.mp hyR]) k
    have h1 : |s| ^ k / (Nat.factorial k : ℝ) ^ 2 ≤ 1 / (Nat.factorial k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    calc |y| * (|s| ^ k / (Nat.factorial k : ℝ) ^ 2 * (y ^ 2 / 4) ^ k)
        ≤ R * ((1 / (Nat.factorial k : ℝ)) * (R ^ 2 / 4) ^ k) := by
          apply mul_le_mul hyR (mul_le_mul h1 hy2sq (by positivity) (by positivity))
            (by positivity) (by positivity)
      _ = R * ((R ^ 2 / 4) ^ k / (Nat.factorial k : ℝ)) := by ring
  have htsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hderiv k y) hbound hx_mem ((q9 hs x).mul_left x) hx_mem
  have hfun : (fun y => ∑' k, f k y) = fun y => y * q1 s y := by
    ext y; simp [f, q1, tsum_mul_left]
  have hval : (∑' k, f' k x) = x * q0 s x := by
    simp [f', q0, tsum_mul_left]
  rwa [hfun, hval] at htsum

private lemma q14 {s : ℝ} (hs : |s| ≤ 1) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (q1 s) (q0 s x - q1 s x / x) x := by
  have h1 := (q13 hs x).fun_div (hasDerivAt_id x) hx
  have hfun : q1 s =ᶠ[𝓝 x] fun y => y * q1 s y / id y := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    exact (mul_div_cancel_left₀ (q1 s y) hy).symm
  refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
  dsimp only [id]
  field_simp [hx]

private lemma q15 {s : ℝ} (hs : |s| ≤ 1) :
    HasDerivAt (q1 s) (1 / 2) 0 := by
  let t : Set ℝ := Set.Ioo (-1) 1
  let f : ℕ → ℝ → ℝ := fun k y =>
    s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) * (y / 2) ^ (2 * k + 1)
  let f' : ℕ → ℝ → ℝ := fun k y =>
    s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
      (((2 * k + 1 : ℕ) : ℝ) * (y / 2) ^ (2 * k) * (1 / 2))
  let u : ℕ → ℝ := fun k => (2 * (k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ))
  have hu : Summable u := by
    have h1 := Real.summable_pow_div_factorial (1 / 4 : ℝ)
    have h2 : Summable (fun k : ℕ => (k : ℝ) * ((1 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ))) := by
      rw [← summable_nat_add_iff 1]
      have : (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ (k + 1) /
          (Nat.factorial (k + 1) : ℝ))) =
          fun k : ℕ => (1 / 4 : ℝ) * ((1 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by
        ext k
        have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
          exact_mod_cast Nat.factorial_succ k
        rw [hfac, pow_succ]
        have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp
      rw [this]; exact h1.mul_left (1 / 4)
    simpa [u, add_mul, mul_assoc] using (h2.mul_left 2).add h1
  have hd : ∀ k y, HasDerivAt (f k) (f' k y) y := by
    intro k y
    have h := ((hasDerivAt_id y).div_const (2 : ℝ)).fun_pow (2 * k + 1)
    have h2 := h.const_mul (s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)))
    refine h2.congr_deriv ?_
    dsimp only [f', id]
    simp only [Nat.add_sub_cancel, one_div]
  have hb : ∀ k y, y ∈ t → ‖f' k y‖ ≤ u k := by
    intro k y hy
    have hy1 : |y| ≤ 1 := abs_le.mpr ⟨le_of_lt hy.1, le_of_lt hy.2⟩
    have hfk : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
    have hfk1 : (1 : ℝ) ≤ (Nat.factorial (k + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos (k + 1)
    change ‖s ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
        (((2 * k + 1 : ℕ) : ℝ) * (y / 2) ^ (2 * k) * (1 / 2))‖ ≤
      (2 * (k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ))
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ)),
      abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial (k + 1) : ℝ)),
      abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ)),
      q7, abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ))]
    have hs1 : |s| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg s) hs
    have hpow : (y ^ 2 / 4) ^ k ≤ (1 / 4 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by nlinarith [abs_le.mp hy1]) k
    have h2 : |s| ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) ≤
        1 / (Nat.factorial k : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    push_cast
    calc |s| ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) *
            ((2 * (k : ℝ) + 1) * (y ^ 2 / 4) ^ k * (1 / 2))
        ≤ (1 / (Nat.factorial k : ℝ)) * ((2 * (k : ℝ) + 1) * (1 / 4 : ℝ) ^ k * 1) := by
          apply mul_le_mul h2
          · apply mul_le_mul _ (by norm_num) (by norm_num) (by positivity)
            exact mul_le_mul_of_nonneg_left hpow (by positivity)
          · positivity
          · positivity
      _ = (2 * (k : ℝ) + 1) * ((1 / 4 : ℝ) ^ k / (Nat.factorial k : ℝ)) := by ring
  have h0_mem : (0 : ℝ) ∈ t := ⟨by norm_num, by norm_num⟩
  have ht := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun k y _ => hd k y) hb h0_mem (q9 hs 0) h0_mem
  have hval : (∑' k, f' k 0) = 1 / 2 := by
    rw [tsum_eq_single 0]
    · simp [f']
    · intro k hk
      have h2k : 2 * k ≠ 0 := by omega
      simp [f', zero_div, zero_pow h2k]
  rwa [hval] at ht

private lemma q16 {s : ℝ} (hs : |s| ≤ 1) (x : ℝ) :
    HasDerivAt (q1 s) (if x = 0 then 1 / 2 else q0 s x - q1 s x / x) x := by
  by_cases hx : x = 0
  · subst hx; simp only [ite_true]; exact q15 hs
  · simp only [hx, ite_false]; exact q14 hs hx

private lemma q17 {s : ℝ} (hs : |s| ≤ 1) : Continuous (q0 s) :=
  continuous_iff_continuousAt.mpr fun x => (q12 hs x).continuousAt

private lemma q18 {s : ℝ} (hs : |s| ≤ 1) : Continuous (q1 s) :=
  continuous_iff_continuousAt.mpr fun x => (q16 hs x).continuousAt

private lemma q19 {s : ℝ} (hs : |s| ≤ 1) : ContDiff ℝ 2 (q0 s) := by
  have h1 : ContDiff ℝ ((1 : ℕ) + 1) (q0 s) := by
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (q12 hs x).differentiableAt, ?_, ?_⟩
    · simp
    · have hdeq : deriv (q0 s) = fun x => s * q1 s x :=
        funext fun x => (q12 hs x).deriv
      rw [hdeq]
      refine ContDiff.const_smul s ?_
      rw [Nat.cast_one, contDiff_one_iff_deriv]
      refine ⟨fun x => (q16 hs x).differentiableAt, ?_⟩
      have hdeq2 : deriv (q1 s) =
          fun x => if x = 0 then 1 / 2 else q0 s x - q1 s x / x :=
        funext fun x => (q16 hs x).deriv
      rw [hdeq2, continuous_iff_continuousAt]
      intro x
      by_cases hx : x = 0
      · subst hx
        rw [ContinuousAt]; simp only [ite_true]
        have hslope : Tendsto (fun y => q1 s y / y) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
          have h := (q15 hs).tendsto_slope_zero
          simpa [q11, smul_eq_mul, div_eq_inv_mul] using h
        have h0 : Tendsto (q0 s) (𝓝[≠] 0) (𝓝 1) := by
          rw [← q10 s]
          exact (q17 hs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hdiff : Tendsto (fun y => q0 s y - q1 s y / y) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
          convert h0.sub hslope using 1; norm_num
        have hnhds : Tendsto (fun y => if y = 0 then (1 / 2 : ℝ) else
            q0 s y - q1 s y / y) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
          refine hdiff.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          simp [Set.mem_compl_singleton_iff.mp hy]
        rw [Metric.tendsto_nhds] at hnhds ⊢
        intro ε hε
        have hev := hnhds ε hε
        rw [eventually_nhdsWithin_iff] at hev
        filter_upwards [hev] with y hy
        by_cases hy0 : y = 0
        · simp [hy0, hε]
        · exact hy hy0
      · have hcont : ContinuousAt (fun y => q0 s y - q1 s y / y) x :=
          (q17 hs).continuousAt.sub
            ((q18 hs).continuousAt.div continuousAt_id hx)
        refine hcont.congr ?_
        filter_upwards [eventually_ne_nhds hx] with y hy
        simp [hy]
  exact h1.of_le (by norm_num)

-- Specializations for J0, J1, I0, I1
private lemma q20 : besselJ0 0 = 1 := q10 (-1)
private lemma q21 : besselJ1 0 = 0 := q11 (-1)
private lemma q22 : besselI0 0 = 1 := by rw [q4]; exact q10 1
private lemma q23 : besselI1 0 = 0 := by rw [q5]; exact q11 1

private lemma q24 (x : ℝ) : HasDerivAt besselJ0 (-besselJ1 x) x := by
  simpa [q2, q3] using
    q12 (s := -1) (by norm_num) x

private lemma q25 (x : ℝ) :
    HasDerivAt (fun y => y * besselJ1 y) (x * besselJ0 x) x :=
  q13 (s := -1) (by norm_num) x

private lemma q26 (x : ℝ) :
    HasDerivAt besselJ1 (if x = 0 then 1 / 2 else besselJ0 x - besselJ1 x / x) x :=
  q16 (s := -1) (by norm_num) x

private lemma q27 {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt besselJ1 (besselJ0 x - besselJ1 x / x) x :=
  q14 (s := -1) (by norm_num) hx

private lemma q28 (x : ℝ) : HasDerivAt besselI0 (besselI1 x) x := by
  rw [q4, q5]
  simpa using q12 (s := 1) (by norm_num) x

private lemma q29 (x : ℝ) :
    HasDerivAt (fun y => y * besselI1 y) (x * besselI0 x) x := by
  rw [q4, q5]
  exact q13 (s := 1) (by norm_num) x

private lemma q30 : Continuous besselJ0 :=
  q17 (s := -1) (by norm_num)

private lemma q31 : Continuous besselJ1 :=
  q18 (s := -1) (by norm_num)

private lemma q32 : Continuous besselI0 := by
  rw [q4]; exact q17 (s := 1) (by norm_num)

private lemma q33 : Continuous besselI1 := by
  rw [q5]; exact q18 (s := 1) (by norm_num)

private lemma q34 : ContDiff ℝ 2 besselI0 := by
  rw [q4]; exact q19 (s := 1) (by norm_num)

private lemma q35 (x : ℝ) : 1 ≤ besselI0 x := by
  rw [q4]; unfold q0
  have hsum := q8 (s := 1) (by norm_num) x
  have h0 := hsum.le_tsum 0 (fun k _ => by
    rw [one_pow, pow_mul]; positivity)
  simpa using h0

private lemma q36 {x : ℝ} (hx : 0 < x) : 0 < besselI1 x := by
  rw [q5]; unfold q1
  have hsum := q9 (s := 1) (by norm_num) x
  have h0 := hsum.le_tsum 0 (fun k _ => by positivity)
  have hpos : (0 : ℝ) < (1 : ℝ) ^ 0 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ)) *
      (x / 2) ^ (2 * 0 + 1) := by positivity
  exact lt_of_lt_of_le hpos h0

-- Scaled derivative helpers (used everywhere)
private lemma q37 (α r : ℝ) :
    HasDerivAt (fun t => besselJ0 (α * t)) (-α * besselJ1 (α * r)) r := by
  have h := HasDerivAt.comp r (q24 (α * r)) ((hasDerivAt_id r).const_mul α)
  refine h.congr_deriv ?_; ring

private lemma q38 (α r : ℝ) :
    HasDerivAt (fun t => t * besselJ1 (α * t)) (α * r * besselJ0 (α * r)) r := by
  by_cases hα : α = 0
  · subst hα
    have h0 : (fun t : ℝ => t * besselJ1 (0 * t)) = fun _ => 0 := by
      ext t; simp [q21]
    rw [h0]; simpa using hasDerivAt_const r (0 : ℝ)
  · have h := (HasDerivAt.comp r (q25 (α * r))
        ((hasDerivAt_id r).const_mul α)).div_const α
    have hfeq : (fun t => ((fun y => y * besselJ1 y) ∘ fun t => α * t) t / α) =
        fun t => t * besselJ1 (α * t) := by
      ext t; simp [Function.comp_apply]; field_simp
    rw [hfeq] at h
    refine h.congr_deriv ?_; field_simp

private lemma q39 {β r : ℝ} (hβ : β ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun t => besselJ1 (β * t)) (β * besselJ0 (β * r) - besselJ1 (β * r) / r) r := by
  have h := HasDerivAt.comp r (q27 (mul_ne_zero hβ hr))
    ((hasDerivAt_id r).const_mul β)
  refine h.congr_deriv ?_; field_simp

/-! ### Section 2: ODEs, Lommel integrals, energy bounds, and positive zeros of J₁ -/

private lemma q40 (α r : ℝ) :
    deriv (fun t => t * deriv (fun s => besselJ0 (α * s)) t) r +
      α ^ 2 * r * besselJ0 (α * r) = 0 := by
  have hfun : (fun t => t * deriv (fun s => besselJ0 (α * s)) t) =
      fun t => -α * (t * besselJ1 (α * t)) := by
    ext t; rw [(q37 α t).deriv]; ring
  rw [hfun, ((q38 α r).const_mul (-α)).deriv]
  ring

private lemma q41 {β r : ℝ} (hr : 0 < r) :
    deriv (fun t => t * deriv (fun s => besselJ1 (β * s)) t) r +
      (β ^ 2 * r - 1 / r) * besselJ1 (β * r) = 0 := by
  by_cases hβ : β = 0
  · subst hβ; simp [q21]
  · have hfeq : (fun t => t * deriv (fun s => besselJ1 (β * s)) t) =ᶠ[𝓝 r]
        fun t => β * t * besselJ0 (β * t) - besselJ1 (β * t) := by
      filter_upwards [eventually_ne_nhds hr.ne'] with t ht
      rw [(q39 hβ ht).deriv]
      field_simp
    have hd_a : HasDerivAt (fun t => β * t * besselJ0 (β * t))
        (β * besselJ0 (β * r) - β ^ 2 * r * besselJ1 (β * r)) r := by
      have h1 : HasDerivAt (fun t => β * t) β r := by
        simpa using (hasDerivAt_id r).const_mul β
      exact (h1.fun_mul (q37 β r)).congr_deriv (by ring)
    have hd_b := q39 hβ hr.ne'
    have hd_tot := (hd_a.fun_sub hd_b).congr_of_eventuallyEq hfeq
    rw [hd_tot.deriv]
    field_simp [hr.ne']
    ring

private lemma q42 (α r : ℝ) :
    HasDerivAt (fun t => t ^ 2 / 2 * (besselJ0 (α * t) ^ 2 + besselJ1 (α * t) ^ 2))
      (r * besselJ0 (α * r) ^ 2) r := by
  by_cases hr : r = 0
  · subst hr
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).div_const 2
    have ha := q37 α 0
    have hb : HasDerivAt (fun t => besselJ1 (α * t)) (α * (1 / 2)) 0 := by
      have h := HasDerivAt.comp (0 : ℝ) (q26 (α * 0))
        ((hasDerivAt_id (0 : ℝ)).const_mul α)
      simp only [mul_zero, ite_true] at h
      exact h.congr_deriv (by ring)
    have h2 := (ha.fun_pow 2).fun_add (hb.fun_pow 2)
    exact (h1.fun_mul h2).congr_deriv (by ring)
  · by_cases hα : α = 0
    · subst hα
      have hconst : (fun t => t ^ 2 / 2 * (besselJ0 (0 * t) ^ 2 + besselJ1 (0 * t) ^ 2)) =
          fun t => t ^ 2 / 2 := by
        ext t; simp [q20, q21]
      rw [hconst]
      simp only [zero_mul, q20, one_pow, mul_one]
      exact ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
    · have ha := q37 α r
      have hb := q39 hα hr
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) r r :=
        ((hasDerivAt_pow 2 r).div_const 2).congr_deriv (by ring)
      have h2 := (ha.fun_pow 2).fun_add (hb.fun_pow 2)
      refine (h1.fun_mul h2).congr_deriv ?_
      field_simp [hr]
      ring

private lemma q43 {α : ℝ} (hα : α ≠ 0) (r : ℝ) :
    HasDerivAt (fun t => t ^ 2 / 2 * (besselJ0 (α * t) ^ 2 + besselJ1 (α * t) ^ 2) -
        t / α * besselJ0 (α * t) * besselJ1 (α * t))
      (r * besselJ1 (α * r) ^ 2) r := by
  have hA := q42 α r
  have hB : HasDerivAt (fun t => t / α * besselJ0 (α * t) * besselJ1 (α * t))
      (r * (besselJ0 (α * r) ^ 2 - besselJ1 (α * r) ^ 2)) r := by
    have hrew : (fun t => t / α * besselJ0 (α * t) * besselJ1 (α * t)) =
        fun t => (1 / α) * (besselJ0 (α * t) * (t * besselJ1 (α * t))) := by
      ext t; ring
    rw [hrew]
    have hprod := ((q37 α r).fun_mul
      (q38 α r)).const_mul (1 / α)
    refine hprod.congr_deriv ?_
    field_simp
    ring
  exact (hA.fun_sub hB).congr_deriv (by ring)

private lemma q44 (x : ℝ) (hx : 0 ≤ x) :
    0 < besselJ0 x ^ 2 + besselJ1 x ^ 2 := by
  rcases hx.eq_or_lt with rfl | hxpos
  · simp [q20, q21]
  · let F : ℝ → ℝ := fun t => t ^ 2 / 2 * (besselJ0 t ^ 2 + besselJ1 t ^ 2)
    have hF : ∀ t, HasDerivAt F (t * besselJ0 t ^ 2) t := fun t => by
      simpa using q42 1 t
    have hmono : MonotoneOn F (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t _ => (hF t).continuousAt.continuousWithinAt)
        (fun t _ => (hF t).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          rw [(hF t).deriv]
          have : 0 ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
          positivity)
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (1 / 2 : ℝ) < besselJ0 t := by
      have : (1 / 2 : ℝ) < besselJ0 0 := by rw [q20]; norm_num
      exact q30.continuousAt.eventually (lt_mem_nhds this)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδpos, hδ⟩
    let ε := min x (δ / 2)
    have hεpos : 0 < ε := lt_min hxpos (by positivity)
    have hεle : ε ≤ x := min_le_left _ _
    have hεlt : |ε - 0| < δ := by
      rw [sub_zero, abs_of_pos hεpos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    have hJ0ε : 1 / 2 < besselJ0 ε := hδ (by simpa [Real.dist_eq] using hεlt)
    have hFε : 0 < F ε := by
      dsimp [F]
      have : 0 < besselJ0 ε ^ 2 + besselJ1 ε ^ 2 := by nlinarith
      positivity
    have hFx : 0 < F x := lt_of_lt_of_le hFε (hmono (le_of_lt hεpos) (le_of_lt hxpos) hεle)
    dsimp [F] at hFx
    nlinarith [sq_pos_of_pos hxpos]

private lemma q45 {x : ℝ} (hx : 0 ≤ x) (h1 : besselJ1 x = 0) :
    besselJ0 x ≠ 0 := by
  intro h0
  have := q44 x hx
  rw [h0, h1] at this
  norm_num at this

private lemma q46 {a α : ℝ} (h1 : besselJ1 (α * a) = 0) :
    ∫ r in (0 : ℝ)..a, r * besselJ0 (α * r) ^ 2 = a ^ 2 / 2 * besselJ0 (α * a) ^ 2 := by
  have hcont : Continuous (fun r => r * besselJ0 (α * r) ^ 2) :=
    continuous_id.mul ((q30.comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => q42 α r)
    (hcont.intervalIntegrable 0 a)]
  simp [h1]

private lemma q47 {a α : ℝ} (hα : α ≠ 0) (h1 : besselJ1 (α * a) = 0) :
    ∫ r in (0 : ℝ)..a, r * besselJ1 (α * r) ^ 2 = a ^ 2 / 2 * besselJ0 (α * a) ^ 2 := by
  have hcont : Continuous (fun r => r * besselJ1 (α * r) ^ 2) :=
    continuous_id.mul ((q31.comp (continuous_const.mul continuous_id)).pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => q43 hα r)
    (hcont.intervalIntegrable 0 a)]
  simp [h1]

private lemma q48 {a α β : ℝ} (hne : α ^ 2 ≠ β ^ 2)
    (hα : besselJ1 (α * a) = 0) (hβ : besselJ1 (β * a) = 0) :
    ∫ r in (0 : ℝ)..a, r * besselJ0 (α * r) * besselJ0 (β * r) = 0 := by
  let W : ℝ → ℝ := fun t =>
    β * (t * besselJ1 (β * t)) * besselJ0 (α * t) - α * (t * besselJ1 (α * t)) * besselJ0 (β * t)
  have hW : ∀ r, HasDerivAt W ((β ^ 2 - α ^ 2) * (r * besselJ0 (α * r) * besselJ0 (β * r))) r := by
    intro r
    have h1 := ((q38 β r).const_mul β).fun_mul (q37 α r)
    have h2 := ((q38 α r).const_mul α).fun_mul (q37 β r)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hcont : Continuous (fun r => (β ^ 2 - α ^ 2) * (r * besselJ0 (α * r) * besselJ0 (β * r))) :=
    continuous_const.mul ((continuous_id.mul
      (q30.comp (continuous_const.mul continuous_id))).mul
      (q30.comp (continuous_const.mul continuous_id)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hW r)
    (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_const_mul] at hint
  have hWa : W a = 0 := by simp [W, hα, hβ]
  have hW0 : W 0 = 0 := by simp [W]
  rw [hWa, hW0, sub_zero] at hint
  have hdiff : β ^ 2 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  exact (mul_eq_zero.mp hint).resolve_left hdiff

private lemma q49 {a α β : ℝ} (hne : α ^ 2 ≠ β ^ 2)
    (hα : besselJ1 (α * a) = 0) (hβ : besselJ1 (β * a) = 0) :
    ∫ r in (0 : ℝ)..a, r * besselJ1 (α * r) * besselJ1 (β * r) = 0 := by
  let W : ℝ → ℝ := fun t =>
    α * besselJ0 (α * t) * (t * besselJ1 (β * t)) - β * besselJ0 (β * t) * (t * besselJ1 (α * t))
  have hW : ∀ r, HasDerivAt W ((β ^ 2 - α ^ 2) * (r * besselJ1 (α * r) * besselJ1 (β * r))) r := by
    intro r
    have h1 := ((q37 α r).const_mul α).fun_mul (q38 β r)
    have h2 := ((q37 β r).const_mul β).fun_mul (q38 α r)
    exact (h1.fun_sub h2).congr_deriv (by ring)
  have hcont : Continuous (fun r => (β ^ 2 - α ^ 2) * (r * besselJ1 (α * r) * besselJ1 (β * r))) :=
    continuous_const.mul ((continuous_id.mul
      (q31.comp (continuous_const.mul continuous_id))).mul
      (q31.comp (continuous_const.mul continuous_id)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hW r)
    (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_const_mul] at hint
  have hWa : W a = 0 := by simp [W, hα, hβ]
  have hW0 : W 0 = 0 := by simp [W]
  rw [hWa, hW0, sub_zero] at hint
  have hdiff : β ^ 2 - α ^ 2 ≠ 0 := sub_ne_zero.mpr hne.symm
  exact (mul_eq_zero.mp hint).resolve_left hdiff

private lemma q50 {a α : ℝ} (h1 : besselJ1 (α * a) = 0) :
    ∫ r in (0 : ℝ)..a, r * besselI0 r * besselJ0 (α * r) =
      a * besselI1 a * besselJ0 (α * a) / (1 + α ^ 2) := by
  let W : ℝ → ℝ := fun t =>
    (t * besselI1 t) * besselJ0 (α * t) + α * besselI0 t * (t * besselJ1 (α * t))
  have hW : ∀ r, HasDerivAt W ((1 + α ^ 2) * (r * besselI0 r * besselJ0 (α * r))) r := by
    intro r
    have h1 := (q29 r).fun_mul (q37 α r)
    have h2 := ((q28 r).const_mul α).fun_mul (q38 α r)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hcont : Continuous (fun r => (1 + α ^ 2) * (r * besselI0 r * besselJ0 (α * r))) :=
    continuous_const.mul ((continuous_id.mul q32).mul
      (q30.comp (continuous_const.mul continuous_id)))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hW r)
    (hcont.intervalIntegrable 0 a)
  rw [intervalIntegral.integral_const_mul] at hint
  have hWa : W a = a * besselI1 a * besselJ0 (α * a) := by simp [W, h1]
  have hW0 : W 0 = 0 := by simp [W]
  rw [hWa, hW0, sub_zero] at hint
  have hpos : (1 : ℝ) + α ^ 2 ≠ 0 := by positivity
  exact eq_div_of_mul_eq hpos (by linarith)

/-! ### Positive zeros of J₁ and energy bounds -/

private lemma q51 {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) : 0 < besselJ1 x := by
  let a : ℕ → ℝ := fun k =>
    (-1 : ℝ) ^ k / ((Nat.factorial k : ℝ) * (Nat.factorial (k + 1) : ℝ)) * (x / 2) ^ (2 * k + 1)
  have hsum : Summable a := q9 (s := -1) (by norm_num) x
  have ht_le : (x / 2) ^ 2 ≤ 1 := by nlinarith
  have hpair_nonneg : ∀ m : ℕ, 0 ≤ a (2 * m) + a (2 * m + 1) := by
    intro m
    dsimp only [a]
    have h1' : (-1 : ℝ) ^ (2 * m) = 1 := by simp [pow_mul]
    have h2' : (-1 : ℝ) ^ (2 * m + 1) = -1 := by simp [pow_succ, pow_mul]
    rw [h1', h2']
    have hfac1 : (Nat.factorial (2 * m + 1) : ℝ) =
        ((2 * m + 1 : ℕ) : ℝ) * (Nat.factorial (2 * m) : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * m)
    have hfac2 : (Nat.factorial (2 * m + 2) : ℝ) =
        ((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ) := by
      exact_mod_cast Nat.factorial_succ (2 * m + 1)
    have hpow : (x / 2) ^ (2 * (2 * m + 1) + 1) = (x / 2) ^ (2 * (2 * m) + 1) * (x / 2) ^ 2 := by
      rw [← pow_add]; congr 1
    rw [show 2 * m + 1 + 1 = 2 * m + 2 by omega, hpow, hfac2]
    have hpos_pow : 0 ≤ (x / 2) ^ (2 * (2 * m) + 1) := by positivity
    have hpos_f1 : (0 : ℝ) < (Nat.factorial (2 * m) : ℝ) := by positivity
    have hpos_f2 : (0 : ℝ) < (Nat.factorial (2 * m + 1) : ℝ) := by positivity
    have hle_denom : (Nat.factorial (2 * m) : ℝ) ≤
        (Nat.factorial (2 * m + 1) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) := by
      rw [hfac1]
      have : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) : ℝ) := by
        have ha' : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m)
        have hb' : (1 : ℝ) ≤ ((2 * m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos (2 * m + 1)
        nlinarith
      nlinarith
    have hfrac : (x / 2) ^ 2 / ((Nat.factorial (2 * m + 1) : ℝ) *
        (((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ))) ≤
        1 / ((Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc (x / 2) ^ 2 * ((Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ))
          ≤ 1 * ((Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
        _ ≤ 1 * (((Nat.factorial (2 * m + 1) : ℝ) * ((2 * m + 2 : ℕ) : ℝ)) *
              (Nat.factorial (2 * m + 1) : ℝ)) := by gcongr
        _ = 1 * ((Nat.factorial (2 * m + 1) : ℝ) *
              (((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ))) := by ring
    have heq : 1 / ((Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ)) *
          (x / 2) ^ (2 * (2 * m) + 1) +
        -1 / ((Nat.factorial (2 * m + 1) : ℝ) * (((2 * m + 2 : ℕ) : ℝ) *
          (Nat.factorial (2 * m + 1) : ℝ))) *
          ((x / 2) ^ (2 * (2 * m) + 1) * (x / 2) ^ 2) =
        (1 / ((Nat.factorial (2 * m) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ)) -
          (x / 2) ^ 2 / ((Nat.factorial (2 * m + 1) : ℝ) *
            (((2 * m + 2 : ℕ) : ℝ) * (Nat.factorial (2 * m + 1) : ℝ)))) *
          (x / 2) ^ (2 * (2 * m) + 1) := by ring
    rw [heq]
    exact mul_nonneg (sub_nonneg.mpr hfrac) hpos_pow
  have h0_pos : 0 < a 0 + a 1 := by
    dsimp only [a]; norm_num
    have hx_half_pos : 0 < x / 2 := by positivity
    nlinarith [sq_nonneg (x / 2)]
  -- Even partial sums converge to besselJ1 x and are all ≥ a 0 + a 1 > 0
  have hsum_even : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N), a k =
      ∑ m ∈ Finset.range N, (a (2 * m) + a (2 * m + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih, Finset.sum_range_succ]
      ring
  have hge : ∀ N : ℕ, 1 ≤ N → a 0 + a 1 ≤ ∑ k ∈ Finset.range (2 * N), a k := by
    intro N hN
    rw [hsum_even]
    have hmem : (0 : ℕ) ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    exact Finset.single_le_sum (fun m _ => hpair_nonneg m) hmem
  have htend : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N), a k) atTop (𝓝 (besselJ1 x)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_atTop_mono (fun n => by show n ≤ 2 * n; omega) tendsto_id)
  have hle_lim : a 0 + a 1 ≤ besselJ1 x :=
    ge_of_tendsto htend (Filter.eventually_atTop.mpr ⟨1, hge⟩)
  linarith

-- Reduced functions u(x) = √x J₀(x) and v(x) = √x J₁(x) on (0, ∞)
private lemma q52 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJ0 t)
      (besselJ0 x / (2 * Real.sqrt x) - Real.sqrt x * besselJ1 x) x :=
  ((Real.hasDerivAt_sqrt hx.ne').fun_mul (q24 x)).congr_deriv (by ring)

private lemma q53 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => besselJ0 t / (2 * Real.sqrt t) - Real.sqrt t * besselJ1 t)
      (-(1 + 1 / (4 * x ^ 2)) * (Real.sqrt x * besselJ0 x)) x := by
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have hden : HasDerivAt (fun t => 2 * Real.sqrt t) (1 / Real.sqrt x) x :=
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv (by field_simp)
  have h1 := (q24 x).fun_div hden (by positivity)
  have h2 := (Real.hasDerivAt_sqrt hx.ne').fun_mul (q27 hx.ne')
  refine (h1.fun_sub h2).congr_deriv ?_
  field_simp [hsx, hx.ne']
  rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, hsq]
  ring

private lemma q54 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJ1 t)
      (Real.sqrt x * besselJ0 x - besselJ1 x / (2 * Real.sqrt x)) x := by
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  refine ((Real.hasDerivAt_sqrt hx.ne').fun_mul (q27 hx.ne')).congr_deriv ?_
  field_simp [hsx, hx.ne']
  rw [hsq]
  ring

private lemma q55 {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t => Real.sqrt t * besselJ0 t - besselJ1 t / (2 * Real.sqrt t))
      (-(1 - 3 / (4 * x ^ 2)) * (Real.sqrt x * besselJ1 x)) x := by
  have hsx : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
  have h1 := q52 hx
  have hden : HasDerivAt (fun t => 2 * Real.sqrt t) (1 / Real.sqrt x) x :=
    ((Real.hasDerivAt_sqrt hx.ne').const_mul 2).congr_deriv (by field_simp)
  have h2 := (q27 hx.ne').fun_div hden (by positivity)
  refine (h1.fun_sub h2).congr_deriv ?_
  field_simp [hsx, hx.ne']
  rw [show Real.sqrt x ^ 4 = (Real.sqrt x ^ 2) ^ 2 by ring, hsq]
  ring

-- Energy bound for J₀: ∃ C₀ > 0, ∀ x > 0, |J₀(x)| ≤ C₀ / √x
private lemma q56 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ x : ℝ, 0 < x → |besselJ0 x| ≤ C₀ / Real.sqrt x := by
  let u : ℝ → ℝ := fun t => Real.sqrt t * besselJ0 t
  let u' : ℝ → ℝ := fun t => besselJ0 t / (2 * Real.sqrt t) - Real.sqrt t * besselJ1 t
  let V : ℝ → ℝ := fun t => u' t ^ 2 + (1 + 1 / (4 * t ^ 2)) * u t ^ 2
  have hV_deriv : ∀ x : ℝ, 0 < x → HasDerivAt V (-(1 / (2 * x ^ 3)) * u x ^ 2) x := by
    intro x hx
    have hdu := q52 hx
    have hdu' := q53 hx
    have hp : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ => 1 / (4 * t ^ 2)) (-(8 * x) / (4 * x ^ 2) ^ 2) x := by
      simpa [one_div] using hp.fun_inv (by positivity)
    have hq : HasDerivAt (fun t : ℝ => 1 + 1 / (4 * t ^ 2)) (-(1 / (2 * x ^ 3))) x :=
      (hinv.const_add 1).congr_deriv (by field_simp [hx.ne']; ring)
    have htot := (hdu'.fun_pow 2).fun_add (hq.fun_mul (hdu.fun_pow 2))
    refine htot.congr_deriv ?_
    dsimp only [u, u']
    ring
  have hV_anti : AntitoneOn V (Set.Ici 1) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 1)
      (fun x hx => (hV_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
      (fun x hx => (hV_deriv x (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxpos : 0 < x := by
          have : 1 < x := by simpa [interior_Ici] using hx
          linarith
        rw [(hV_deriv x hxpos).deriv]
        have : 0 ≤ 1 / (2 * x ^ 3) * u x ^ 2 := by positivity
        linarith)
  have hcont : ContinuousOn (fun x => Real.sqrt x * |besselJ0 x|) (Set.Icc 0 1) :=
    (Real.continuous_sqrt.mul q30.abs).continuousOn
  rcases isCompact_Icc.exists_bound_of_continuousOn hcont with ⟨M, hM⟩
  let C₀ := max 1 (max (Real.sqrt (max 0 (V 1))) M)
  refine ⟨C₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x hx => ?_⟩
  rw [le_div_iff₀ (Real.sqrt_pos.mpr hx)]
  have hmul : |besselJ0 x| * Real.sqrt x = Real.sqrt x * |besselJ0 x| := mul_comm _ _
  rw [hmul]
  by_cases hx1 : x ≤ 1
  · have h1 := hM x ⟨hx.le, hx1⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    exact le_trans h1 (le_trans (le_max_right _ _) (le_max_right _ _))
  · push Not at hx1
    have hVx : V x ≤ V 1 := hV_anti (by simp) (le_of_lt hx1) (le_of_lt hx1)
    have hu_sq : u x ^ 2 ≤ V x := by
      dsimp only [V]
      have h1 : 0 ≤ u' x ^ 2 := sq_nonneg _
      have h2 : 0 ≤ 1 / (4 * x ^ 2) * u x ^ 2 := by positivity
      nlinarith
    have hle : u x ^ 2 ≤ max 0 (V 1) := le_trans (le_trans hu_sq hVx) (le_max_right _ _)
    have habs : |u x| ≤ Real.sqrt (max 0 (V 1)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hle
    have hu_abs : |u x| = Real.sqrt x * |besselJ0 x| := by
      dsimp only [u]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg x)]
    rw [← hu_abs]
    exact le_trans habs (le_trans (le_max_left _ _) (le_max_right _ _))

-- Energy bounds for J₁ at its zeros ≥ 2: c₁ ≤ x J₀(x)² ≤ c₂
private lemma q57 :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ ≤ c₂ ∧
      ∀ x : ℝ, 2 ≤ x → besselJ1 x = 0 → c₁ ≤ x * besselJ0 x ^ 2 ∧ x * besselJ0 x ^ 2 ≤ c₂ := by
  let v : ℝ → ℝ := fun t => Real.sqrt t * besselJ1 t
  let v' : ℝ → ℝ := fun t => Real.sqrt t * besselJ0 t - besselJ1 t / (2 * Real.sqrt t)
  let V2 : ℝ → ℝ := fun t => v' t ^ 2 + (1 - 3 / (4 * t ^ 2)) * v t ^ 2
  let W : ℝ → ℝ := fun t => v' t ^ 2 / (1 - 3 / (4 * t ^ 2)) + v t ^ 2
  have hq_pos : ∀ x : ℝ, 2 ≤ x → 0 < 1 - 3 / (4 * x ^ 2) := by
    intro x hx
    have : 3 / (4 * x ^ 2) ≤ 3 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hq_deriv : ∀ x : ℝ, 0 < x → HasDerivAt (fun t : ℝ => 1 - 3 / (4 * t ^ 2)) (3 / (2 * x ^ 3)) x := by
    intro x hx
    have hp : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (8 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul 4).congr_deriv (by ring)
    have hinv : HasDerivAt (fun t : ℝ => 3 / (4 * t ^ 2)) (3 * (-(8 * x) / (4 * x ^ 2) ^ 2)) x := by
      simpa [div_eq_mul_inv] using (hp.fun_inv (by positivity)).const_mul 3
    exact ((hasDerivAt_const x (1 : ℝ)).fun_sub hinv).congr_deriv (by field_simp [hx.ne']; ring)
  have hV2_deriv : ∀ x : ℝ, 0 < x → HasDerivAt V2 (3 / (2 * x ^ 3) * v x ^ 2) x := by
    intro x hx
    have hdv := q54 hx
    have hdv' := q55 hx
    have htot := (hdv'.fun_pow 2).fun_add ((hq_deriv x hx).fun_mul (hdv.fun_pow 2))
    refine htot.congr_deriv ?_
    dsimp only [v, v']
    ring
  have hW_deriv : ∀ x : ℝ, 2 ≤ x →
      HasDerivAt W (-(3 / (2 * x ^ 3) * v' x ^ 2 / (1 - 3 / (4 * x ^ 2)) ^ 2)) x := by
    intro x hx
    have hxpos : 0 < x := by linarith
    have hdv := q54 hxpos
    have hdv' := q55 hxpos
    have hqp : 1 - 3 / (4 * x ^ 2) ≠ 0 := (hq_pos x hx).ne'
    have htot := ((hdv'.fun_pow 2).fun_div (hq_deriv x hxpos) hqp).fun_add (hdv.fun_pow 2)
    refine htot.congr_deriv ?_
    set q : ℝ := 1 - 3 / (4 * x ^ 2)
    set a : ℝ := Real.sqrt x * besselJ0 x - besselJ1 x / (2 * Real.sqrt x)
    set b : ℝ := Real.sqrt x * besselJ1 x
    show (↑(2 : ℕ) * a ^ (2 - 1) * (-q * b) * q - a ^ 2 * (3 / (2 * x ^ 3))) / q ^ 2 +
        ↑(2 : ℕ) * b ^ (2 - 1) * a = -(3 / (2 * x ^ 3) * a ^ 2 / q ^ 2)
    push_cast
    field_simp [hqp]
    ring
  have hV2_mono : MonotoneOn V2 (Set.Ici 2) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 2)
      (fun x hx => (hV2_deriv x (by linarith [Set.mem_Ici.mp hx])).continuousAt.continuousWithinAt)
      (fun x hx => (hV2_deriv x (by linarith [Set.mem_Ici.mp (interior_subset hx)])).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hxpos : 0 < x := by
          have : 2 < x := by simpa [interior_Ici] using hx
          linarith
        rw [(hV2_deriv x hxpos).deriv]; positivity)
  have hW_anti : AntitoneOn W (Set.Ici 2) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 2)
      (fun x hx => (hW_deriv x (Set.mem_Ici.mp hx)).continuousAt.continuousWithinAt)
      (fun x hx => (hW_deriv x (Set.mem_Ici.mp (interior_subset hx))).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        have hx2 : 2 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
        have hxpos : 0 < x := by linarith
        rw [(hW_deriv x hx2).deriv]
        have : 0 ≤ 3 / (2 * x ^ 3) * v' x ^ 2 / (1 - 3 / (4 * x ^ 2)) ^ 2 := by positivity
        linarith)
  have hV2_2_pos : 0 < V2 2 := by
    dsimp only [V2, v, v']
    have hJ1_2 : 0 < besselJ1 2 := q51 (by norm_num) le_rfl
    have hq2 : (0 : ℝ) < 1 - 3 / (4 * (2 : ℝ) ^ 2) := by norm_num
    have hsq : 0 < (Real.sqrt 2 * besselJ1 2) ^ 2 := by positivity
    nlinarith [sq_nonneg (Real.sqrt 2 * besselJ0 2 - besselJ1 2 / (2 * Real.sqrt 2))]
  have hV2_le_W : V2 2 ≤ W 2 := by
    dsimp only [V2, W]
    have hq2_pos : (0 : ℝ) < 1 - 3 / (4 * (2 : ℝ) ^ 2) := by norm_num
    have hq2_le : (1 : ℝ) - 3 / (4 * (2 : ℝ) ^ 2) ≤ 1 := by norm_num
    have h1 : v' 2 ^ 2 ≤ v' 2 ^ 2 / (1 - 3 / (4 * (2 : ℝ) ^ 2)) :=
      (le_div_iff₀ hq2_pos).mpr (by nlinarith [sq_nonneg (v' 2)])
    have h2 : (1 - 3 / (4 * (2 : ℝ) ^ 2)) * v 2 ^ 2 ≤ v 2 ^ 2 := by
      nlinarith [sq_nonneg (v 2)]
    linarith
  refine ⟨V2 2, W 2, hV2_2_pos, hV2_le_W, fun x hx hJ1 => ?_⟩
  have hxpos : 0 < x := by linarith
  have hvx : v x = 0 := by simp [v, hJ1]
  have hv'x : v' x ^ 2 = x * besselJ0 x ^ 2 := by
    simp [v', hJ1, mul_pow, Real.sq_sqrt hxpos.le]
  constructor
  · have h1 := hV2_mono (by simp) hx hx
    simpa [V2, hvx, hv'x] using h1
  · have h2 := hW_anti (by simp) hx hx
    have hq_le : 1 - 3 / (4 * x ^ 2) ≤ 1 := by
      have : (0 : ℝ) ≤ 3 / (4 * x ^ 2) := by positivity
      linarith
    have hq_p := hq_pos x hx
    have h3 : v' x ^ 2 ≤ v' x ^ 2 / (1 - 3 / (4 * x ^ 2)) :=
      (le_div_iff₀ hq_p).mpr (by nlinarith [sq_nonneg (v' x)])
    have h4 : W x = v' x ^ 2 / (1 - 3 / (4 * x ^ 2)) := by simp [W, hvx]
    linarith [hv'x, h4, h2, h3]

-- Sturm comparison: every interval [x₀, x₀ + 2π] with x₀ ≥ 2 contains a zero of J₁
private lemma q58 {x₀ : ℝ} (hx₀ : 2 ≤ x₀) :
    ∃ x ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), besselJ1 x = 0 := by
  by_contra hno
  push Not at hno
  have hcont : ContinuousOn besselJ1 (Set.Icc x₀ (x₀ + 2 * Real.pi)) :=
    q31.continuousOn
  have hne : ∀ x ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), besselJ1 x ≠ 0 := hno
  have hsign : (∀ x ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), 0 < besselJ1 x) ∨
      (∀ x ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), besselJ1 x < 0) := by
    rcases lt_or_gt_of_ne (hne x₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩) with hlt | hgt
    · right
      intro x hx
      by_contra hge; push Not at hge
      have hpos : 0 < besselJ1 x := lt_of_le_of_ne hge (hne x hx).symm
      have hivt := intermediate_value_Icc hx.1 (hcont.mono (Set.Icc_subset_Icc_right hx.2))
        ⟨hlt.le, hpos.le⟩
      rcases hivt with ⟨c, hc, hc0⟩
      exact hne c ⟨hc.1, le_trans hc.2 hx.2⟩ hc0
    · left
      intro x hx
      by_contra hle; push Not at hle
      have hneg : besselJ1 x < 0 := lt_of_le_of_ne hle (hne x hx)
      have hivt := intermediate_value_Icc' hx.1 (hcont.mono (Set.Icc_subset_Icc_right hx.2))
        ⟨hneg.le, hgt.le⟩
      rcases hivt with ⟨c, hc, hc0⟩
      exact hne c ⟨hc.1, le_trans hc.2 hx.2⟩ hc0
  let v : ℝ → ℝ := fun t => Real.sqrt t * besselJ1 t
  let v' : ℝ → ℝ := fun t => Real.sqrt t * besselJ0 t - besselJ1 t / (2 * Real.sqrt t)
  let w : ℝ → ℝ := fun t => Real.sin ((t - x₀) / 2)
  let w' : ℝ → ℝ := fun t => (1 / 2) * Real.cos ((t - x₀) / 2)
  let W : ℝ → ℝ := fun t => v' t * w t - v t * w' t
  have hW_deriv : ∀ t ∈ Set.Icc x₀ (x₀ + 2 * Real.pi),
      HasDerivAt W ((1 / 4 - (1 - 3 / (4 * t ^ 2))) * v t * w t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hdv := q54 htpos
    have hdv' := q55 htpos
    have hdw : HasDerivAt w (w' t) t :=
      (((hasDerivAt_id t).sub_const x₀).div_const 2).sin.congr_deriv (by dsimp [w']; ring)
    have hdw' : HasDerivAt w' (-(1 / 4) * w t) t :=
      ((((hasDerivAt_id t).sub_const x₀).div_const 2).cos.const_mul (1 / 2)).congr_deriv
        (by dsimp [w]; ring)
    exact ((hdv'.fun_mul hdw).fun_sub (hdv.fun_mul hdw')).congr_deriv (by dsimp only [v, v', w, w']; ring)
  have hW_cont : ContinuousOn (fun t => (1 / 4 - (1 - 3 / (4 * t ^ 2))) * v t * w t)
      (Set.Icc x₀ (x₀ + 2 * Real.pi)) := by
    have hne0 : ∀ t ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), 4 * t ^ 2 ≠ 0 := fun t ht => by
      have htpos : 0 < t := by linarith [ht.1]
      positivity
    refine ContinuousOn.mul (ContinuousOn.mul ?_ ?_) ?_
    · exact continuousOn_const.sub (continuousOn_const.sub (continuousOn_const.div
        (continuousOn_const.mul (continuousOn_pow 2)) hne0))
    · exact Real.continuous_sqrt.continuousOn.mul q31.continuousOn
    · exact (Real.continuous_sin.comp ((continuous_id.sub continuous_const).div_const 2)).continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hW_deriv t (by rwa [Set.uIcc_of_le (by linarith [Real.pi_pos])] at ht))
    (hW_cont.intervalIntegrable_of_Icc (by linarith [Real.pi_pos]))
  have hW_end : W (x₀ + 2 * Real.pi) - W x₀ = (1 / 2) * (v (x₀ + 2 * Real.pi) + v x₀) := by
    dsimp only [W, w, w']
    have h1 : (x₀ + 2 * Real.pi - x₀) / 2 = Real.pi := by ring
    have h2 : (x₀ - x₀) / 2 = 0 := by ring
    rw [h1, h2, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]
    ring
  rw [hW_end] at hint
  have hcoeff_neg : ∀ t ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), 1 / 4 - (1 - 3 / (4 * t ^ 2)) < 0 := by
    intro t ht
    have ht2 : 2 ≤ t := le_trans hx₀ ht.1
    have : 3 / (4 * t ^ 2) ≤ 3 / 16 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hw_nonneg : ∀ t ∈ Set.Icc x₀ (x₀ + 2 * Real.pi), 0 ≤ w t := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
  rcases hsign with hpos | hneg
  · have hrhs : 0 < (1 / 2) * (v (x₀ + 2 * Real.pi) + v x₀) := by
      have h1 : 0 < v x₀ := mul_pos (Real.sqrt_pos.mpr (by linarith))
        (hpos x₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      have h2 : 0 < v (x₀ + 2 * Real.pi) :=
        mul_pos (Real.sqrt_pos.mpr (by linarith [Real.pi_pos]))
          (hpos (x₀ + 2 * Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩)
      linarith
    have hneg_int : 0 ≤ ∫ t in x₀..(x₀ + 2 * Real.pi), -((1 / 4 - (1 - 3 / (4 * t ^ 2))) * v t * w t) := by
      apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      intro t ht
      have hvt : 0 < v t := mul_pos (Real.sqrt_pos.mpr (by linarith [ht.1])) (hpos t ht)
      have hle0 : (1 / 4 - (1 - 3 / (4 * t ^ 2))) * v t * w t ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (hcoeff_neg t ht).le hvt.le) (hw_nonneg t ht)
      linarith
    rw [intervalIntegral.integral_neg] at hneg_int
    linarith
  · have hrhs : (1 / 2) * (v (x₀ + 2 * Real.pi) + v x₀) < 0 := by
      have h1 : v x₀ < 0 := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by linarith))
        (hneg x₀ ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      have h2 : v (x₀ + 2 * Real.pi) < 0 :=
        mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by linarith [Real.pi_pos]))
          (hneg (x₀ + 2 * Real.pi) ⟨by linarith [Real.pi_pos], le_rfl⟩)
      linarith
    have hlhs : 0 ≤ ∫ t in x₀..(x₀ + 2 * Real.pi), (1 / 4 - (1 - 3 / (4 * t ^ 2))) * v t * w t := by
      apply intervalIntegral.integral_nonneg (by linarith [Real.pi_pos])
      intro t ht
      have hvt : v t < 0 := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by linarith [ht.1])) (hneg t ht)
      exact mul_nonneg (mul_nonneg_of_nonpos_of_nonpos (hcoeff_neg t ht).le hvt.le) (hw_nonneg t ht)
    linarith

-- Sturm separation: any two distinct positive zeros of J₁ are at distance > π
private lemma q59 {x₁ x₂ : ℝ} (hx₁ : 0 < x₁) (hx₁₂ : x₁ < x₂)
    (h1 : besselJ1 x₁ = 0) (h2 : besselJ1 x₂ = 0) : Real.pi < x₂ - x₁ := by
  by_contra hle; push Not at hle
  have hx1_gt2 : 2 < x₁ := by
    by_contra h; push Not at h
    exact (q51 hx₁ h).ne' h1
  let S : Set ℝ := {t : ℝ | x₁ < t ∧ besselJ1 t = 0}
  have hS_ne : S.Nonempty := ⟨x₂, hx₁₂, h2⟩
  have hderiv1 : HasDerivAt besselJ1 (besselJ0 x₁) x₁ := by
    simpa [h1] using q27 hx₁.ne'
  have hJ0_ne : besselJ0 x₁ ≠ 0 := q45 hx₁.le h1
  have hslope := hderiv1.tendsto_slope_zero_right
  have hev_ne : {t : ℝ | besselJ1 (x₁ + t) ≠ 0} ∈ 𝓝[>] (0 : ℝ) := by
    have hne_nhds : {y : ℝ | y ≠ 0} ∈ 𝓝 (besselJ0 x₁) := isOpen_ne.mem_nhds hJ0_ne
    filter_upwards [hslope hne_nhds, self_mem_nhdsWithin] with t ht htpos
    intro h0
    have ht' : t⁻¹ * (besselJ1 (x₁ + t) - besselJ1 x₁) ≠ 0 := ht
    rw [h0, h1, sub_zero, mul_zero] at ht'
    exact ht' rfl
  rw [Metric.mem_nhdsWithin_iff] at hev_ne
  rcases hev_ne with ⟨δ, hδpos, hδ⟩
  have hS_bdd : ∀ t ∈ S, x₁ + δ ≤ t := by
    intro t ⟨ht1, ht0⟩
    by_contra hlt; push Not at hlt
    have hmem : t - x₁ ∈ Metric.ball (0 : ℝ) δ ∩ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, sub_pos.mpr ht1⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr ht1)]
      linarith
    have hne := hδ hmem
    simp [add_sub_cancel, ht0] at hne
  let y := sInf S
  have hy_ge : x₁ + δ ≤ y := le_csInf hS_ne hS_bdd
  have hy_gt : x₁ < y := by linarith
  have hy_le : y ≤ x₂ := csInf_le ⟨x₁ + δ, hS_bdd⟩ ⟨hx₁₂, h2⟩
  have hy_zero : besselJ1 y = 0 := by
    have hcl : IsClosed {t : ℝ | x₁ + δ ≤ t ∧ besselJ1 t = 0} :=
      isClosed_Ici.inter (isClosed_singleton.preimage q31)
    have hSeq : S = {t : ℝ | x₁ + δ ≤ t ∧ besselJ1 t = 0} := by
      ext t; constructor
      · intro ht; exact ⟨hS_bdd t ht, ht.2⟩
      · intro ⟨h1', h2'⟩; exact ⟨by linarith, h2'⟩
    have hmem : y ∈ S := by
      show sInf S ∈ S
      rw [hSeq] at hS_ne ⊢
      exact hcl.csInf_mem hS_ne ⟨x₁ + δ, fun t ht => ht.1⟩
    exact hmem.2
  have hno_mid : ∀ t ∈ Set.Ioo x₁ y, besselJ1 t ≠ 0 := by
    intro t ⟨ht1, hty⟩ ht0
    have : y ≤ t := csInf_le ⟨x₁ + δ, hS_bdd⟩ ⟨ht1, ht0⟩
    linarith
  have hy_gap : y - x₁ ≤ Real.pi := by linarith
  have hsign : (∀ t ∈ Set.Ioo x₁ y, 0 < besselJ1 t) ∨ (∀ t ∈ Set.Ioo x₁ y, besselJ1 t < 0) := by
    let m := (x₁ + y) / 2
    have hm : m ∈ Set.Ioo x₁ y := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
    rcases lt_or_gt_of_ne (hno_mid m hm) with hlt | hgt
    · right
      intro t ht
      by_contra hge; push Not at hge
      have hpos : 0 < besselJ1 t := lt_of_le_of_ne hge (hno_mid t ht).symm
      rcases le_total m t with hmt | htm
      · have hivt := intermediate_value_Icc hmt
          q31.continuousOn ⟨hlt.le, hpos.le⟩
        rcases hivt with ⟨c, hc, hc0⟩
        exact hno_mid c ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hc0
      · have hivt := intermediate_value_Icc' htm
          q31.continuousOn ⟨hlt.le, hpos.le⟩
        rcases hivt with ⟨c, hc, hc0⟩
        exact hno_mid c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩ hc0
    · left
      intro t ht
      by_contra hle; push Not at hle
      have hneg : besselJ1 t < 0 := lt_of_le_of_ne hle (hno_mid t ht)
      rcases le_total m t with hmt | htm
      · have hivt := intermediate_value_Icc' hmt
          q31.continuousOn ⟨hneg.le, hgt.le⟩
        rcases hivt with ⟨c, hc, hc0⟩
        exact hno_mid c ⟨lt_of_lt_of_le hm.1 hc.1, lt_of_le_of_lt hc.2 ht.2⟩ hc0
      · have hivt := intermediate_value_Icc htm
          q31.continuousOn ⟨hneg.le, hgt.le⟩
        rcases hivt with ⟨c, hc, hc0⟩
        exact hno_mid c ⟨lt_of_lt_of_le ht.1 hc.1, lt_of_le_of_lt hc.2 hm.2⟩ hc0
  let v : ℝ → ℝ := fun t => Real.sqrt t * besselJ1 t
  let v' : ℝ → ℝ := fun t => Real.sqrt t * besselJ0 t - besselJ1 t / (2 * Real.sqrt t)
  let w : ℝ → ℝ := fun t => Real.sin (t - x₁)
  let w' : ℝ → ℝ := fun t => Real.cos (t - x₁)
  let W : ℝ → ℝ := fun t => v' t * w t - v t * w' t
  have hW_deriv : ∀ t ∈ Set.Icc x₁ y, HasDerivAt W ((3 / (4 * t ^ 2)) * v t * w t) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1]
    have hdv := q54 htpos
    have hdv' := q55 htpos
    have hdw : HasDerivAt w (w' t) t :=
      ((hasDerivAt_id t).sub_const x₁).sin.congr_deriv (by dsimp [w']; ring)
    have hdw' : HasDerivAt w' (-w t) t :=
      ((hasDerivAt_id t).sub_const x₁).cos.congr_deriv (by dsimp [w]; ring)
    exact ((hdv'.fun_mul hdw).fun_sub (hdv.fun_mul hdw')).congr_deriv (by dsimp only [v, v', w, w']; ring)
  have hW_cont : ContinuousOn (fun t => 3 / (4 * t ^ 2) * v t * w t) (Set.Icc x₁ y) := by
    have hne0 : ∀ t ∈ Set.Icc x₁ y, 4 * t ^ 2 ≠ 0 := fun t ht => by
      have : 0 < t := by linarith [ht.1]
      positivity
    exact ((continuousOn_const.div (continuousOn_const.mul (continuousOn_pow 2)) hne0).mul
      (Real.continuous_sqrt.continuousOn.mul q31.continuousOn)).mul
      (Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hW_deriv t (by rwa [Set.uIcc_of_le hy_gt.le] at ht))
    (hW_cont.intervalIntegrable_of_Icc hy_gt.le)
  have hWx1 : W x₁ = 0 := by simp [W, v, w, h1]
  have hWy : W y = v' y * Real.sin (y - x₁) := by simp [W, v, w, hy_zero]
  rw [hWy, hWx1, sub_zero] at hint
  have hsin_nonneg : ∀ t ∈ Set.Icc x₁ y, 0 ≤ w t := fun t ht =>
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2, hy_gap])
  have hsin_pos : ∀ t ∈ Set.Ioo x₁ y, 0 < w t := fun t ht =>
    Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, hy_gap])
  have hmid : (x₁ + y) / 2 ∈ Set.Ioo x₁ y := ⟨by linarith, by linarith⟩
  have hmid_Icc : (x₁ + y) / 2 ∈ Set.Icc x₁ y := ⟨hmid.1.le, hmid.2.le⟩
  have hmid_pos : 0 < (x₁ + y) / 2 := by linarith
  rcases hsign with hpos | hneg
  · have hv'y_le : v' y ≤ 0 := by
      have hdv := q54 (by linarith : 0 < y)
      have hsl := hdv.tendsto_slope_zero_left
      have hnonpos : ∀ᶠ h in 𝓝[<] (0 : ℝ), h⁻¹ • (Real.sqrt (y + h) * besselJ1 (y + h) -
          Real.sqrt y * besselJ1 y) ≤ 0 := by
        have hmem : Set.Ioo (x₁ - y) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
        filter_upwards [hmem] with h ⟨h1', h2'⟩
        rw [smul_eq_mul, hy_zero, mul_zero, sub_zero]
        have hvt : 0 < Real.sqrt (y + h) * besselJ1 (y + h) :=
          mul_pos (Real.sqrt_pos.mpr (by linarith)) (hpos (y + h) ⟨by linarith, by linarith⟩)
        exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr h2'.le) hvt.le
      exact le_of_tendsto hsl hnonpos
    have hWy_le : W y ≤ 0 := by
      rw [hWy]
      exact mul_nonpos_of_nonpos_of_nonneg hv'y_le (hsin_nonneg y ⟨hy_gt.le, le_rfl⟩)
    have hint_pos : 0 < ∫ t in x₁..y, 3 / (4 * t ^ 2) * v t * w t := by
      apply intervalIntegral.integral_pos hy_gt hW_cont
      · intro t ht
        rcases eq_or_lt_of_le ht.2 with rfl | hty
        · simp [v, hy_zero]
        · have hvt : 0 < v t := mul_pos (Real.sqrt_pos.mpr (by linarith [ht.1])) (hpos t ⟨ht.1, hty⟩)
          have htpos : 0 < t := by linarith [ht.1]
          exact (mul_pos (mul_pos (by positivity : 0 < 3 / (4 * t ^ 2)) hvt) (hsin_pos t ⟨ht.1, hty⟩)).le
      · refine ⟨(x₁ + y) / 2, hmid_Icc, ?_⟩
        have hvt : 0 < v ((x₁ + y) / 2) :=
          mul_pos (Real.sqrt_pos.mpr hmid_pos) (hpos _ hmid)
        exact mul_pos (mul_pos (by positivity : 0 < 3 / (4 * ((x₁ + y) / 2) ^ 2)) hvt) (hsin_pos _ hmid)
    linarith
  · have hv'y_ge : 0 ≤ v' y := by
      have hdv := q54 (by linarith : 0 < y)
      have hsl := hdv.tendsto_slope_zero_left
      have hnonneg : ∀ᶠ h in 𝓝[<] (0 : ℝ), 0 ≤ h⁻¹ • (Real.sqrt (y + h) * besselJ1 (y + h) -
          Real.sqrt y * besselJ1 y) := by
        have hmem : Set.Ioo (x₁ - y) 0 ∈ 𝓝[<] (0 : ℝ) := Ioo_mem_nhdsLT (by linarith)
        filter_upwards [hmem] with h ⟨h1', h2'⟩
        rw [smul_eq_mul, hy_zero, mul_zero, sub_zero]
        have hvt : Real.sqrt (y + h) * besselJ1 (y + h) < 0 :=
          mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by linarith)) (hneg (y + h) ⟨by linarith, by linarith⟩)
        exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr h2'.le) hvt.le
      exact ge_of_tendsto hsl hnonneg
    have hWy_ge : 0 ≤ W y := by
      rw [hWy]
      exact mul_nonneg hv'y_ge (hsin_nonneg y ⟨hy_gt.le, le_rfl⟩)
    have hint_neg : ∫ t in x₁..y, 3 / (4 * t ^ 2) * v t * w t < 0 := by
      have hpos_neg : 0 < ∫ t in x₁..y, -(3 / (4 * t ^ 2) * v t * w t) := by
        apply intervalIntegral.integral_pos hy_gt hW_cont.neg
        · intro t ht
          rcases eq_or_lt_of_le ht.2 with rfl | hty
          · simp [v, hy_zero]
          · have hvt : v t < 0 := mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr (by linarith [ht.1])) (hneg t ⟨ht.1, hty⟩)
            have htpos : 0 < t := by linarith [ht.1]
            have hlt : 3 / (4 * t ^ 2) * v t * w t < 0 :=
              mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity : 0 < 3 / (4 * t ^ 2)) hvt)
                (hsin_pos t ⟨ht.1, hty⟩)
            change 0 ≤ -(3 / (4 * t ^ 2) * v t * w t)
            linarith
        · refine ⟨(x₁ + y) / 2, hmid_Icc, ?_⟩
          have hvt : v ((x₁ + y) / 2) < 0 :=
            mul_neg_of_pos_of_neg (Real.sqrt_pos.mpr hmid_pos) (hneg _ hmid)
          have hlt : 3 / (4 * ((x₁ + y) / 2) ^ 2) * v ((x₁ + y) / 2) * w ((x₁ + y) / 2) < 0 :=
            mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg
              (by positivity : 0 < 3 / (4 * ((x₁ + y) / 2) ^ 2)) hvt) (hsin_pos _ hmid)
          change 0 < -(3 / (4 * ((x₁ + y) / 2) ^ 2) * v ((x₁ + y) / 2) * w ((x₁ + y) / 2))
          linarith
      rw [intervalIntegral.integral_neg] at hpos_neg
      linarith
    linarith

-- Complete enumeration properties of besselJ1Zero
private lemma q60 (n : ℕ) :
    2 < besselJ1Zero n ∧ besselJ1 (besselJ1Zero n) = 0 ∧
      (∀ m, m < n → besselJ1Zero m + Real.pi < besselJ1Zero n) := by
  induction n with
  | zero =>
    have hne : besselJ1PosZeros.Nonempty := by
      rcases q58 (x₀ := 2) le_rfl with ⟨x, hx, hx0⟩
      exact ⟨x, by linarith [hx.1], hx0⟩
    have hbdd : ∀ x ∈ besselJ1PosZeros, (2 : ℝ) ≤ x := by
      intro x ⟨hxpos, hx0⟩
      by_contra hlt; push Not at hlt
      exact (q51 hxpos hlt.le).ne' hx0
    have hcl : IsClosed {x : ℝ | 2 ≤ x ∧ besselJ1 x = 0} :=
      isClosed_Ici.inter (isClosed_singleton.preimage q31)
    have hseq : besselJ1PosZeros = {x : ℝ | 2 ≤ x ∧ besselJ1 x = 0} := by
      ext x; constructor
      · intro hx; exact ⟨hbdd x hx, hx.2⟩
      · intro ⟨h1, h2⟩; exact ⟨by linarith, h2⟩
    have hmem : besselJ1Zero 0 ∈ besselJ1PosZeros := by
      change sInf besselJ1PosZeros ∈ besselJ1PosZeros
      rw [hseq] at hne ⊢
      exact hcl.csInf_mem hne ⟨2, fun x hx => hx.1⟩
    have hgt2 : 2 < besselJ1Zero 0 := by
      by_contra h; push Not at h
      exact (q51 hmem.1 h).ne' hmem.2
    exact ⟨hgt2, hmem.2, fun m hm => (Nat.not_lt_zero m hm).elim⟩
  | succ n ih =>
    rcases ih with ⟨hgt2, hzero, hgap⟩
    let S : Set ℝ := {x : ℝ | besselJ1Zero n < x ∧ besselJ1 x = 0}
    have hne : S.Nonempty := by
      rcases q58 (x₀ := besselJ1Zero n + 1) (by linarith) with ⟨x, hx, hx0⟩
      exact ⟨x, by linarith [hx.1], hx0⟩
    have hbdd : ∀ x ∈ S, besselJ1Zero n + Real.pi ≤ x := by
      intro x ⟨hgt, hx0⟩
      have := q59 (by linarith) hgt hzero hx0
      linarith
    have hcl : IsClosed {x : ℝ | besselJ1Zero n + Real.pi ≤ x ∧ besselJ1 x = 0} :=
      isClosed_Ici.inter (isClosed_singleton.preimage q31)
    have hseq : S = {x : ℝ | besselJ1Zero n + Real.pi ≤ x ∧ besselJ1 x = 0} := by
      ext x; constructor
      · intro hx; exact ⟨hbdd x hx, hx.2⟩
      · intro ⟨h1, h2⟩; exact ⟨by linarith [Real.pi_pos], h2⟩
    have hmem : besselJ1Zero (n + 1) ∈ S := by
      change sInf S ∈ S
      rw [hseq] at hne ⊢
      exact hcl.csInf_mem hne ⟨besselJ1Zero n + Real.pi, fun x hx => hx.1⟩
    have hstep : besselJ1Zero n + Real.pi < besselJ1Zero (n + 1) :=
      by linarith [q59 (by linarith) hmem.1 hzero hmem.2]
    refine ⟨by linarith [Real.pi_pos], hmem.2, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
    · linarith [hgap m hlt, Real.pi_pos]
    · exact hstep

private lemma q61 (n : ℕ) : 0 < besselJ1Zero n :=
  by linarith [(q60 n).1]

private lemma q62 (n : ℕ) : besselJ1 (besselJ1Zero n) = 0 :=
  (q60 n).2.1

private lemma q63 : StrictMono besselJ1Zero := by
  intro m n hmn
  linarith [(q60 n).2.2 m hmn, Real.pi_pos]

private lemma q64 (n : ℕ) : 2 + (n : ℝ) * Real.pi < besselJ1Zero n := by
  induction n with
  | zero => simpa using (q60 0).1
  | succ n ih =>
    have hstep := (q60 (n + 1)).2.2 n (Nat.lt_succ_self n)
    push_cast
    linarith

private lemma q65 : Tendsto besselJ1Zero atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro B
  refine ⟨Nat.ceil (max 0 (B / Real.pi)), fun n hn => ?_⟩
  have h1 := q64 n
  have h2 : B / Real.pi ≤ (n : ℝ) :=
    le_trans (le_max_right 0 _) (le_trans (Nat.le_ceil _) (by exact_mod_cast hn))
  have h3 : B ≤ (n : ℝ) * Real.pi := (div_le_iff₀ Real.pi_pos).mp h2
  linarith

private lemma q66 : Set.range besselJ1Zero = besselJ1PosZeros := by
  ext x
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨q61 n, q62 n⟩
  · intro ⟨hxpos, hx0⟩
    have hex : ∃ n : ℕ, x ≤ besselJ1Zero n := by
      have h := tendsto_atTop_atTop.mp q65 x
      rcases h with ⟨N, hN⟩
      exact ⟨N, hN N le_rfl⟩
    classical
    have hn_le : x ≤ besselJ1Zero (Nat.find hex) := Nat.find_spec hex
    rcases hn_le.eq_or_lt with heq | hlt
    · exact ⟨Nat.find hex, heq.symm⟩
    · exfalso
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0] at hlt
        have hbdd : BddBelow besselJ1PosZeros := ⟨0, fun y hy => hy.1.le⟩
        have hle : besselJ1Zero 0 ≤ x := csInf_le hbdd ⟨hxpos, hx0⟩
        linarith
      · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        have hm_lt : besselJ1Zero m < x :=
          not_le.mp (Nat.find_min hex (by omega))
        rw [hm] at hlt
        have hbdd : BddBelow {y : ℝ | besselJ1Zero m < y ∧ besselJ1 y = 0} :=
          ⟨besselJ1Zero m, fun y hy => hy.1.le⟩
        have hle : besselJ1Zero (m + 1) ≤ x := csInf_le hbdd ⟨hm_lt, hx0⟩
        linarith

/-! ### Section 3: L²([0, 1], r dr) completeness of System B and System A via Green's operator -/

/-- Weighted measure `r dr` on `(0, 1]`. -/
private noncomputable def q67 : Measure ℝ :=
  (volume.withDensity (fun r => ENNReal.ofReal r)).restrict (Set.Ioc (0 : ℝ) 1)

private lemma q68 : q67 Set.univ = ENNReal.ofReal (1 / 2) := by
  rw [q67, Measure.restrict_apply_univ, withDensity_apply _ measurableSet_Ioc]
  have h1 : ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r =
      ENNReal.ofReal (∫ r in Set.Ioc (0 : ℝ) 1, r) := by
    rw [ofReal_integral_eq_lintegral_ofReal]
    · exact continuous_id.integrableOn_Ioc
    · exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hr.1.le)
  rw [h1, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  simp

private instance instIsFiniteMeasure_rMeasure : IsFiniteMeasure q67 :=
  ⟨by rw [q68]; exact ENNReal.ofReal_lt_top⟩

private lemma q69 (f : ℝ → ℝ) :
    ∫ r, f r ∂q67 = ∫ r in (0 : ℝ)..1, r * f r := by
  rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), q67,
    restrict_withDensity measurableSet_Ioc,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
  simp [ENNReal.toReal_ofReal hr.1.le, smul_eq_mul]

private lemma q70 {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1)) :
    MemLp f 2 q67 := by
  rcases isCompact_Icc.exists_bound_of_continuousOn hf with ⟨M, hM⟩
  refine MemLp.of_bound ?_ M ?_
  · exact (hf.aestronglyMeasurable isClosed_Icc.measurableSet).mono_measure
      (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
  · rw [q67]
    exact ae_restrict_of_forall_mem measurableSet_Ioc (fun r hr => hM r ⟨hr.1.le, hr.2⟩)

private lemma q71 {f : ℝ → ℝ} (hmeas : AEStronglyMeasurable f q67)
    {C : ℝ} (hC : ∀ᵐ r ∂q67, ‖f r‖ ≤ C) : MemLp f 2 q67 :=
  MemLp.of_bound hmeas C hC

private lemma q72 (f g : Lp ℝ 2 q67) :
    inner ℝ f g = ∫ r in (0 : ℝ)..1, r * f r * g r := by
  rw [L2.inner_def, q69]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  simp [mul_assoc, mul_comm]

private lemma q73 (f : Lp ℝ 2 q67) :
    ‖f‖ ^ 2 = ∫ r in (0 : ℝ)..1, r * (f r) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, q72]
  refine intervalIntegral.integral_congr (fun r _ => ?_)
  ring

private lemma q74 {p : ℝ → Prop} (h : ∀ᵐ r ∂q67, p r) :
    ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), p r := by
  rw [q67, restrict_withDensity measurableSet_Ioc, ae_withDensity_iff (by fun_prop)] at h
  filter_upwards [h, ae_restrict_mem measurableSet_Ioc] with r hr hmem
  exact hr (ENNReal.ofReal_pos.mpr hmem.1).ne'

private lemma q75 {p : ℝ → Prop}
    (h : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), p r) : ∀ᵐ r ∂q67, p r := by
  rw [q67, restrict_withDensity measurableSet_Ioc, ae_withDensity_iff (by fun_prop)]
  filter_upwards [h] with r hr _
  exact hr

private lemma q76 {f : ℝ → ℝ} :
    AEStronglyMeasurable f q67 ↔ AEStronglyMeasurable f (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
  constructor
  · intro ⟨g, hg, hfg⟩
    exact ⟨g, hg, q74 hfg⟩
  · intro ⟨g, hg, hfg⟩
    exact ⟨g, hg, q75 hfg⟩

/-- Elementary Green's function for System B on `[0, 1] × [0, 1]`. -/
private noncomputable def q77 (r s : ℝ) : ℝ :=
  if r ≤ 0 ∨ s ≤ 0 then 0
  else if r ≤ s then (1 / 2) * r * (1 / s - s)
  else (1 / 2) * s * (1 / r - r)

private lemma q78 (r s : ℝ) : q77 r s = q77 s r := by
  unfold q77
  by_cases h0 : r ≤ 0 ∨ s ≤ 0
  · have h0' : s ≤ 0 ∨ r ≤ 0 := h0.symm
    simp [h0, h0']
  · have h0' : ¬ (s ≤ 0 ∨ r ≤ 0) := fun h => h0 h.symm
    simp only [h0, h0', ite_false]
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · simp [hlt.le, not_le.mpr hlt]
    · simp
    · simp [hgt.le, not_le.mpr hgt]

private lemma q79 {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) : 0 ≤ q77 r s := by
  unfold q77
  split_ifs with h0 hrs
  · exact le_rfl
  · push Not at h0
    have hrpos : 0 < r := h0.1
    have hspos : 0 < s := h0.2
    have h1 : s ≤ 1 / s := (le_div_iff₀ hspos).mpr (by nlinarith)
    have h2 : 0 ≤ 1 / s - s := sub_nonneg.mpr h1
    positivity
  · push Not at h0
    have hrpos : 0 < r := h0.1
    have hspos : 0 < s := h0.2
    have h1 : r ≤ 1 / r := (le_div_iff₀ hrpos).mpr (by nlinarith)
    have h2 : 0 ≤ 1 / r - r := sub_nonneg.mpr h1
    positivity

private lemma q80 {r s : ℝ} (hr : r ≤ 1) (hs : s ≤ 1) : q77 r s ≤ 1 / 2 := by
  unfold q77
  split_ifs with h0 hrs
  · norm_num
  · push Not at h0
    have h1 : r * (1 / s - s) = (r / s) * (1 - s ^ 2) := by field_simp [h0.2.ne']
    rw [mul_assoc, h1]
    have h2 : r / s ≤ 1 := (div_le_one h0.2).mpr hrs
    have h3 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
    have h4 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have h5 : r / s * (1 - s ^ 2) ≤ 1 * 1 := mul_le_mul h2 h3 h4 zero_le_one
    linarith
  · push Not at h0 hrs
    have h1 : s * (1 / r - r) = (s / r) * (1 - r ^ 2) := by field_simp [h0.1.ne']
    rw [mul_assoc, h1]
    have h2 : s / r ≤ 1 := (div_le_one h0.1).mpr hrs.le
    have h3 : 1 - r ^ 2 ≤ 1 := by nlinarith [sq_nonneg r]
    have h4 : 0 ≤ 1 - r ^ 2 := by nlinarith
    have h5 : s / r * (1 - r ^ 2) ≤ 1 * 1 := mul_le_mul h2 h3 h4 zero_le_one
    linarith

private lemma q81 (s : ℝ) : q77 0 s = 0 := by simp [q77]
private lemma q82 {s : ℝ} (hs : s ≤ 1) : q77 1 s = 0 := by
  unfold q77
  split_ifs with h0 h1
  · rfl
  · have : s = 1 := le_antisymm hs h1
    subst this; norm_num
  · norm_num

private lemma q83 (r : ℝ) : Measurable (fun s => q77 r s) := by
  unfold q77
  apply Measurable.ite
  · exact (MeasurableSet.const (r ≤ 0)).union (measurableSet_Iic : MeasurableSet {s : ℝ | s ≤ 0})
  · exact measurable_const
  · apply Measurable.ite (measurableSet_Ici : MeasurableSet {s : ℝ | r ≤ s})
    · fun_prop
    · fun_prop

private lemma q84 {r₁ r₂ : ℝ} (h0 : 0 ≤ r₁) (h12 : r₁ ≤ r₂) (h2 : r₂ ≤ 1) :
    ∫ s in (0 : ℝ)..1, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤ r₂ - r₁ := by
  rcases h12.eq_or_lt with rfl | hlt
  · simp
  have hr2_pos : 0 < r₂ := lt_of_le_of_lt h0 hlt
  -- Split [0, 1] into [0, r₁], [r₁, r₂], [r₂, 1]
  have hint_all : IntervalIntegrable (fun s => s * (q77 r₂ s - q77 r₁ s) ^ 2) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp)) ?_ ?_
    · exact (measurable_id.mul (((q83 r₂).sub
        (q83 r₁)).pow_const 2)).aestronglyMeasurable
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
      have hs0 : 0 ≤ s := hs.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hga := q79 h2 hs.2
      have hgb := q80 h2 hs.2
      have hgc := q79 (le_trans h12 h2) hs.2
      have hgd := q80 (le_trans h12 h2) hs.2
      have hsq : (q77 r₂ s - q77 r₁ s) ^ 2 ≤ 1 := by nlinarith
      nlinarith [hs.1, hs.2]
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 1 := by
    intro a b ha hab hb
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc ha hb
  have hsp1 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (hsub 0 r₁ le_rfl h0 (le_trans h12 h2)))
    (hint_all.mono_set (hsub r₁ 1 h0 (le_trans h12 h2) le_rfl))
  have hsp2 := intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (hsub r₁ r₂ h0 h12 h2))
    (hint_all.mono_set (hsub r₂ 1 hr2_pos.le h2 le_rfl))
  rw [← hsp1, ← hsp2]
  -- Piece 1: on [0, r₁]
  have hp1 : ∫ s in (0 : ℝ)..r₁, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤ (1 / 2) * (r₂ - r₁) := by
    rcases h0.eq_or_lt with rfl | hr1_pos
    · simp; linarith
    have hle : ∫ s in (0 : ℝ)..r₁, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤
        ∫ s in (0 : ℝ)..r₁, s * ((r₂ - r₁) / r₂) ^ 2 := by
      apply intervalIntegral.integral_mono_on hr1_pos.le
        (hint_all.mono_set (hsub 0 r₁ le_rfl hr1_pos.le (le_trans h12 h2)))
        ((continuous_id.mul continuous_const).intervalIntegrable 0 r₁)
      intro s ⟨hs0, hsr1⟩
      rcases hs0.eq_or_lt with rfl | hspos
      · simp
      · have hnr2 : ¬ (r₂ ≤ s) := by linarith
        have hnr1 : ¬ (r₁ ≤ s) ∨ s = r₁ := by
          rcases hsr1.eq_or_lt with rfl | hlt'
          · exact Or.inr rfl
          · exact Or.inl (not_le.mpr hlt')
        have hg2 : q77 r₂ s = (1 / 2) * s * (1 / r₂ - r₂) := by
          unfold q77
          have : ¬ (r₂ ≤ 0 ∨ s ≤ 0) := by push Not; exact ⟨hr2_pos, hspos⟩
          simp [this, hnr2]
        have hg1 : q77 r₁ s = (1 / 2) * s * (1 / r₁ - r₁) := by
          unfold q77
          rcases hnr1 with h | rfl
          · have hnn : ¬ (r₁ ≤ 0 ∨ s ≤ 0) := by push Not; exact ⟨hr1_pos, hspos⟩
            simp [hnn, h]
          · simp [not_le.mpr hspos]
        rw [hg2, hg1]
        have hdiff : (1 / 2) * s * (1 / r₂ - r₂) - (1 / 2) * s * (1 / r₁ - r₁) =
            -((1 / 2) * (s / r₁) * ((r₂ - r₁) / r₂) + (1 / 2) * s * (r₂ - r₁)) := by
          field_simp [hr1_pos.ne', hr2_pos.ne']; ring
        rw [hdiff, neg_sq]
        have ha : (s / r₁) * ((r₂ - r₁) / r₂) ≤ (r₂ - r₁) / r₂ := by
          have : s / r₁ ≤ 1 := (div_le_one hr1_pos).mpr hsr1
          have : 0 ≤ (r₂ - r₁) / r₂ := by positivity
          nlinarith
        have hb : s * (r₂ - r₁) ≤ (r₂ - r₁) / r₂ := by
          have hsr2 : s * r₂ ≤ 1 := by nlinarith
          have : s ≤ 1 / r₂ := (le_div_iff₀ hr2_pos).mpr hsr2
          have : 0 ≤ r₂ - r₁ := by linarith
          calc s * (r₂ - r₁) ≤ (1 / r₂) * (r₂ - r₁) := by gcongr
            _ = (r₂ - r₁) / r₂ := by ring
        have hsum : (1 / 2) * (s / r₁) * ((r₂ - r₁) / r₂) + (1 / 2) * s * (r₂ - r₁) ≤
            (r₂ - r₁) / r₂ := by linarith
        have hnn : 0 ≤ (1 / 2) * (s / r₁) * ((r₂ - r₁) / r₂) + (1 / 2) * s * (r₂ - r₁) := by
          have : 0 ≤ r₂ - r₁ := by linarith
          positivity
        have hsq := sq_le_sq' (by linarith) hsum
        exact mul_le_mul_of_nonneg_left hsq hspos.le
    calc ∫ s in (0 : ℝ)..r₁, s * (q77 r₂ s - q77 r₁ s) ^ 2
        ≤ ∫ s in (0 : ℝ)..r₁, s * ((r₂ - r₁) / r₂) ^ 2 := hle
      _ = ((r₂ - r₁) / r₂) ^ 2 * ∫ s in (0 : ℝ)..r₁, s := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
      _ = ((r₂ - r₁) / r₂) ^ 2 * (r₁ ^ 2 / 2) := by simp
      _ = (1 / 2) * (r₁ / r₂) ^ 2 * (r₂ - r₁) ^ 2 := by field_simp [hr2_pos.ne']
      _ ≤ (1 / 2) * 1 ^ 2 * (r₂ - r₁) := by
          have h1 : r₁ / r₂ ≤ 1 := (div_le_one hr2_pos).mpr h12
          have h2' : (r₁ / r₂) ^ 2 ≤ 1 := by nlinarith [div_nonneg hr1_pos.le hr2_pos.le]
          have h3 : (r₂ - r₁) ^ 2 ≤ r₂ - r₁ := by nlinarith
          nlinarith
      _ = (1 / 2) * (r₂ - r₁) := by ring
  -- Piece 2: on [r₁, r₂]
  have hp2 : ∫ s in r₁..r₂, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤ (1 / 4) * (r₂ - r₁) := by
    have hle : ∫ s in r₁..r₂, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤
        ∫ _ in r₁..r₂, (1 / 4 : ℝ) := by
      apply intervalIntegral.integral_mono_on h12
        (hint_all.mono_set (hsub r₁ r₂ h0 h12 h2))
        intervalIntegrable_const
      intro s ⟨hs1, hs2⟩
      have hs0 : 0 ≤ s := le_trans h0 hs1
      have hs1' : s ≤ 1 := le_trans hs2 h2
      have hga := q79 h2 hs1'
      have hgb := q80 h2 hs1'
      have hgc := q79 (le_trans h12 h2) hs1'
      have hgd := q80 (le_trans h12 h2) hs1'
      have hsq : (q77 r₂ s - q77 r₁ s) ^ 2 ≤ 1 / 4 := by nlinarith
      nlinarith
    calc ∫ s in r₁..r₂, s * (q77 r₂ s - q77 r₁ s) ^ 2
        ≤ ∫ _ in r₁..r₂, (1 / 4 : ℝ) := hle
      _ = (1 / 4) * (r₂ - r₁) := by simp [mul_comm]
  -- Piece 3: on [r₂, 1]
  have hp3 : ∫ s in r₂..1, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤ (1 / 4) * (r₂ - r₁) := by
    have hle : ∫ s in r₂..1, s * (q77 r₂ s - q77 r₁ s) ^ 2 ≤
        ∫ s in r₂..1, ((r₂ - r₁) ^ 2 / 4) * s⁻¹ := by
      apply intervalIntegral.integral_mono_on h2
        (hint_all.mono_set (hsub r₂ 1 hr2_pos.le h2 le_rfl))
        ((intervalIntegrable_inv (fun s hs => by
          rw [Set.uIcc_of_le h2] at hs; change s ≠ 0; linarith [hs.1, hr2_pos]) continuousOn_id).const_mul _)
      intro s ⟨hsr2, hs1⟩
      have hspos : 0 < s := lt_of_lt_of_le hr2_pos hsr2
      have hg2 : q77 r₂ s = (1 / 2) * r₂ * (1 / s - s) := by
        unfold q77
        have : ¬ (r₂ ≤ 0 ∨ s ≤ 0) := by push Not; exact ⟨hr2_pos, hspos⟩
        simp [this, hsr2]
      have hg1 : q77 r₁ s = (1 / 2) * r₁ * (1 / s - s) := by
        unfold q77
        rcases h0.eq_or_lt with rfl | hr1_pos
        · simp
        · have : ¬ (r₁ ≤ 0 ∨ s ≤ 0) := by push Not; exact ⟨hr1_pos, hspos⟩
          simp [this, le_trans h12 hsr2]
      rw [hg2, hg1]
      have hdiff : (1 / 2) * r₂ * (1 / s - s) - (1 / 2) * r₁ * (1 / s - s) =
          (r₂ - r₁) / 2 * (1 / s - s) := by ring
      rw [hdiff]
      have hbd : 0 ≤ 1 / s - s := sub_nonneg.mpr ((le_div_iff₀ hspos).mpr (by nlinarith))
      have hbd2 : 1 / s - s ≤ 1 / s := by linarith
      have hsq : (1 / s - s) ^ 2 ≤ (1 / s) ^ 2 := sq_le_sq' (by linarith) hbd2
      calc s * ((r₂ - r₁) / 2 * (1 / s - s)) ^ 2
          = s * ((r₂ - r₁) ^ 2 / 4) * (1 / s - s) ^ 2 := by ring
        _ ≤ s * ((r₂ - r₁) ^ 2 / 4) * (1 / s) ^ 2 := by gcongr
        _ = (r₂ - r₁) ^ 2 / 4 * s⁻¹ := by field_simp [hspos.ne']
    have hint_inv : ∫ s in r₂..1, s⁻¹ = -Real.log r₂ := by
      rw [integral_inv_of_pos hr2_pos zero_lt_one, one_div, Real.log_inv]
    have hlog_le : r₂ * (-Real.log r₂) ≤ 1 := by
      -- Since log(1/r₂) ≤ 1/r₂ - 1 ≤ 1/r₂
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hr2_pos)
      rw [Real.log_inv] at h1
      have h2 : r₂ * (-Real.log r₂) ≤ r₂ * (r₂⁻¹ - 1) := mul_le_mul_of_nonneg_left h1 hr2_pos.le
      rw [mul_sub, mul_inv_cancel₀ hr2_pos.ne', mul_one] at h2
      linarith
    calc ∫ s in r₂..1, s * (q77 r₂ s - q77 r₁ s) ^ 2
        ≤ ∫ s in r₂..1, ((r₂ - r₁) ^ 2 / 4) * s⁻¹ := hle
      _ = ((r₂ - r₁) ^ 2 / 4) * (-Real.log r₂) := by
          rw [intervalIntegral.integral_const_mul, hint_inv]
      _ = (1 / 4) * (r₂ - r₁) * ((r₂ - r₁) * (-Real.log r₂)) := by ring
      _ ≤ (1 / 4) * (r₂ - r₁) * (r₂ * (-Real.log r₂)) := by
          have hlog_nn : 0 ≤ -Real.log r₂ := neg_nonneg.mpr (Real.log_nonpos hr2_pos.le h2)
          have hsub_nn : 0 ≤ r₂ - r₁ := by linarith
          gcongr
          linarith
      _ ≤ (1 / 4) * (r₂ - r₁) * 1 := by gcongr
      _ = (1 / 4) * (r₂ - r₁) := by ring
  linarith

/-- Pointwise evaluation `(T_B f)(r) = ∫_0^1 s G_B(r, s) f(s) ds`. -/
private noncomputable def q85 (f : Lp ℝ 2 q67) (r : ℝ) : ℝ :=
  ∫ s, q77 r s * f s ∂q67

private lemma q86 (r : ℝ) (hr : r ≤ 1) : MemLp (fun s => q77 r s) 2 q67 := by
  refine q71 (q83 r).aestronglyMeasurable (C := 1 / 2) ?_
  rw [q67]
  exact ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => by
    rw [Real.norm_eq_abs, abs_of_nonneg (q79 hr hs.2)]
    exact q80 hr hs.2)

private lemma q87 (f : Lp ℝ 2 q67) {r : ℝ} (hr : r ≤ 1) :
    q85 f r = inner ℝ ((q86 r hr).toLp (fun s => q77 r s)) f := by
  rw [q85, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(q86 r hr).coeFn_toLp] with s hs
  simp [hs, mul_comm]

private lemma q88 (f : Lp ℝ 2 q67) {r : ℝ} (hr : r ≤ 1) :
    |q85 f r| ≤ (1 / 2) * ‖f‖ := by
  rw [q87 f hr]
  have hcs := abs_real_inner_le_norm ((q86 r hr).toLp (fun s => q77 r s)) f
  have hgnorm : ‖(q86 r hr).toLp (fun s => q77 r s)‖ ≤ 1 / 2 := by
    have hsq : ‖(q86 r hr).toLp (fun s => q77 r s)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [q73]
      have hcongr : ∫ s in (0 : ℝ)..1, s * ((q86 r hr).toLp (fun s => q77 r s) s) ^ 2 =
          ∫ s in (0 : ℝ)..1, s * (q77 r s) ^ 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae := (ae_restrict_iff' measurableSet_Ioc).mp
          (q74 (q86 r hr).coeFn_toLp)
        filter_upwards [hae] with s hs hmem
        rw [hs hmem]
      rw [hcongr]
      have hle : ∫ s in (0 : ℝ)..1, s * (q77 r s) ^ 2 ≤ ∫ s in (0 : ℝ)..1, s * (1 / 4 : ℝ) := by
        apply intervalIntegral.integral_mono_on (by norm_num)
        · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine Integrable.mono' (g := fun _ => (1 : ℝ)) (integrableOn_const (by simp))
            (measurable_id.mul ((q83 r).pow_const 2)).aestronglyMeasurable ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
          have hs0 : 0 ≤ s := hs.1.le
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          have h1 := q79 hr hs.2
          have h2 := q80 hr hs.2
          nlinarith [hs.1, hs.2]
        · exact (continuous_id.mul continuous_const).intervalIntegrable 0 1
        · intro s ⟨hs0, hs1⟩
          have h1 := q79 hr hs1
          have h2 := q80 hr hs1
          have hsq' : (q77 r s) ^ 2 ≤ 1 / 4 := by nlinarith
          exact mul_le_mul_of_nonneg_left hsq' hs0
      calc ∫ s in (0 : ℝ)..1, s * (q77 r s) ^ 2
          ≤ ∫ s in (0 : ℝ)..1, s * (1 / 4 : ℝ) := hle
        _ = (1 / 4) * ∫ s in (0 : ℝ)..1, s := by
            rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
        _ = 1 / 8 := by simp; norm_num
        _ ≤ (1 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [norm_nonneg ((q86 r hr).toLp (fun s => q77 r s))]
  exact le_trans hcs (mul_le_mul_of_nonneg_right hgnorm (norm_nonneg f))

private lemma q89 (f : Lp ℝ 2 q67) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Set.Icc (0 : ℝ) 1) (hr₂ : r₂ ∈ Set.Icc (0 : ℝ) 1) :
    |q85 f r₂ - q85 f r₁| ≤ Real.sqrt |r₂ - r₁| * ‖f‖ := by
  rw [q87 f hr₂.2, q87 f hr₁.2, ← inner_sub_left]
  have hcs := abs_real_inner_le_norm
    ((q86 r₂ hr₂.2).toLp (fun s => q77 r₂ s) -
      (q86 r₁ hr₁.2).toLp (fun s => q77 r₁ s)) f
  have hdiff_norm : ‖(q86 r₂ hr₂.2).toLp (fun s => q77 r₂ s) -
      (q86 r₁ hr₁.2).toLp (fun s => q77 r₁ s)‖ ≤ Real.sqrt |r₂ - r₁| := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    apply Real.sqrt_le_sqrt
    rw [q73]
    have hcongr : ∫ s in (0 : ℝ)..1, s *
        (((q86 r₂ hr₂.2).toLp (fun s => q77 r₂ s) -
          (q86 r₁ hr₁.2).toLp (fun s => q77 r₁ s)) s) ^ 2 =
        ∫ s in (0 : ℝ)..1, s * (q77 r₂ s - q77 r₁ s) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74
        (Lp.coeFn_sub ((q86 r₂ hr₂.2).toLp (fun s => q77 r₂ s))
          ((q86 r₁ hr₁.2).toLp (fun s => q77 r₁ s))))
      have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp
        (q74 (q86 r₂ hr₂.2).coeFn_toLp)
      have hae3 := (ae_restrict_iff' measurableSet_Ioc).mp
        (q74 (q86 r₁ hr₁.2).coeFn_toLp)
      filter_upwards [hae1, hae2, hae3] with s hsub h2' h1' hmem
      rw [hsub hmem, Pi.sub_apply, h2' hmem, h1' hmem]
    rw [hcongr]
    rcases le_total r₁ r₂ with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
      exact q84 hr₁.1 hle hr₂.2
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
      have hsq : ∀ s, (q77 r₂ s - q77 r₁ s) ^ 2 = (q77 r₁ s - q77 r₂ s) ^ 2 := fun s => by ring
      simp_rw [hsq]
      exact q84 hr₂.1 hle hr₁.2
  exact le_trans hcs (mul_le_mul_of_nonneg_right hdiff_norm (norm_nonneg f))

private lemma q90 (f : Lp ℝ 2 q67) :
    ContinuousOn (q85 f) (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro r hr ε hε
  let M := max 1 ‖f‖
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨(ε / M) ^ 2, by positivity, fun x hx hdist => ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have h1 := q89 f hr hx
  have hsqrt : Real.sqrt |x - r| < ε / M := by
    rw [Real.sqrt_lt' (by positivity)]
    exact hdist
  have hle : Real.sqrt |x - r| * ‖f‖ ≤ Real.sqrt |x - r| * M :=
    mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.sqrt_nonneg _)
  have hlt : Real.sqrt |x - r| * M < ε := (lt_div_iff₀ hM).mp hsqrt
  linarith

private lemma q91 (f : Lp ℝ 2 q67) : q85 f 0 = 0 := by
  simp [q85, q81]

private lemma q92 (f : Lp ℝ 2 q67) : q85 f 1 = 0 := by
  rw [q85, q69]
  have hcongr : ∫ s in (0 : ℝ)..1, s * (q77 1 s * f s) = ∫ s in (0 : ℝ)..1, (0 : ℝ) := by
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
    simp [q82 hs.2]
  rw [hcongr]; simp

/-- The Green's operator `T_B : L²(r dr) →L[ℝ] L²(r dr)`. -/
private noncomputable def q93 : Lp ℝ 2 q67 →L[ℝ] Lp ℝ 2 q67 :=
  LinearMap.mkContinuous
    { toFun := fun f => (q70 (q90 f)).toLp (q85 f)
      map_add' := fun f g => by
        apply Lp.ext
        filter_upwards [(q70 (q90 (f + g))).coeFn_toLp,
          Lp.coeFn_add ((q70 (q90 f)).toLp (q85 f))
            ((q70 (q90 g)).toLp (q85 g)),
          (q70 (q90 f)).coeFn_toLp,
          (q70 (q90 g)).coeFn_toLp,
          q75 (ae_restrict_mem measurableSet_Ioc)] with r hfg hadd hf hg hr
        rw [hfg, hadd, Pi.add_apply, hf, hg]
        simp only [q87 _ hr.2, inner_add_right]
      map_smul' := fun c f => by
        apply Lp.ext
        filter_upwards [(q70 (q90 (c • f))).coeFn_toLp,
          Lp.coeFn_smul c ((q70 (q90 f)).toLp (q85 f)),
          (q70 (q90 f)).coeFn_toLp,
          q75 (ae_restrict_mem measurableSet_Ioc)] with r hcf hsmul hf hr
        simp only [RingHom.id_apply]
        rw [hcf, hsmul, Pi.smul_apply, hf]
        simp only [q87 _ hr.2, inner_smul_right, smul_eq_mul] }
    (1 / 2)
    (fun f => by
      have hsq : ‖(q70 (q90 f)).toLp (q85 f)‖ ^ 2 ≤
          ((1 / 2) * ‖f‖) ^ 2 := by
        rw [q73]
        have hcongr : ∫ r in (0 : ℝ)..1, r *
            ((q70 (q90 f)).toLp (q85 f) r) ^ 2 =
            ∫ r in (0 : ℝ)..1, r * (q85 f r) ^ 2 := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74
            (q70 (q90 f)).coeFn_toLp)
          filter_upwards [hae] with r hr hmem
          rw [hr hmem]
        rw [hcongr]
        have hle : ∫ r in (0 : ℝ)..1, r * (q85 f r) ^ 2 ≤
            ∫ r in (0 : ℝ)..1, r * ((1 / 2) * ‖f‖) ^ 2 := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            ((continuousOn_id.mul ((q90 f).pow 2)).intervalIntegrable_of_Icc
              (by norm_num))
            ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
          intro r ⟨hr0, hr1⟩
          have habs := q88 f hr1
          have hsq' : (q85 f r) ^ 2 ≤ ((1 / 2) * ‖f‖) ^ 2 := by
            rw [← sq_abs (q85 f r)]
            exact pow_le_pow_left₀ (abs_nonneg _) habs 2
          exact mul_le_mul_of_nonneg_left hsq' hr0
        calc ∫ r in (0 : ℝ)..1, r * (q85 f r) ^ 2
            ≤ ∫ r in (0 : ℝ)..1, r * ((1 / 2) * ‖f‖) ^ 2 := hle
          _ = ((1 / 2) * ‖f‖) ^ 2 * ∫ r in (0 : ℝ)..1, r := by
              rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
          _ = (1 / 2) * ((1 / 2) * ‖f‖) ^ 2 := by simp; ring
          _ ≤ ((1 / 2) * ‖f‖) ^ 2 := by nlinarith [sq_nonneg ((1 / 2) * ‖f‖)]
      change ‖(q70 (q90 f)).toLp (q85 f)‖ ≤
        (1 / 2) * ‖f‖
      have hnn1 : 0 ≤ ‖(q70 (q90 f)).toLp (q85 f)‖ :=
        norm_nonneg _
      have hnn2 : 0 ≤ (1 / 2 : ℝ) * ‖f‖ := by positivity
      nlinarith)

private lemma q94 (f : Lp ℝ 2 q67) :
    (q93 f : ℝ → ℝ) =ᵐ[q67] q85 f :=
  (q70 (q90 f)).coeFn_toLp

private lemma q95 (f g : Lp ℝ 2 q67) :
    inner ℝ (q93 f) g = inner ℝ f (q93 g) := by
  have hmeas_G : Measurable (Function.uncurry q77) := by
    unfold Function.uncurry q77
    apply Measurable.ite
    · exact (measurableSet_Iic.preimage measurable_fst).union
        (measurableSet_Iic.preimage measurable_snd)
    · exact measurable_const
    · apply Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      · exact ((measurable_const.mul measurable_fst).mul
          ((measurable_const.div measurable_snd).sub measurable_snd))
      · exact ((measurable_const.mul measurable_snd).mul
          ((measurable_const.div measurable_fst).sub measurable_fst))
  have hint_prod : Integrable (fun p : ℝ × ℝ => q77 p.1 p.2 * f p.2 * g p.1)
      (q67.prod q67) := by
    have hf_int : Integrable (fun s => |f s|) q67 := (Lp.memLp f).integrable one_le_two |>.abs
    have hg_int : Integrable (fun r => |g r|) q67 := (Lp.memLp g).integrable one_le_two |>.abs
    have hdom : Integrable (fun p : ℝ × ℝ => (1 / 2 : ℝ) * (|g p.1| * |f p.2|))
        (q67.prod q67) := (hg_int.mul_prod hf_int).const_mul (1 / 2)
    refine hdom.mono' ?_ ?_
    · exact ((hmeas_G.aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable f).comp_snd)).mul
        ((Lp.aestronglyMeasurable g).comp_fst))
    · have hIoc : ∀ᵐ r ∂q67, r ∈ Set.Ioc (0 : ℝ) 1 :=
        q75 (ae_restrict_mem measurableSet_Ioc)
      have h1 : ∀ᵐ p : ℝ × ℝ ∂(q67.prod q67), p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_fst.ae hIoc
      have h2 : ∀ᵐ p : ℝ × ℝ ∂(q67.prod q67), p.2 ∈ Set.Ioc (0 : ℝ) 1 :=
        Measure.quasiMeasurePreserving_snd.ae hIoc
      filter_upwards [h1, h2] with ⟨r, s⟩ hr hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (q79 hr.2 hs.2)]
      have hle := q80 hr.2 hs.2
      calc q77 r s * |f s| * |g r|
          ≤ (1 / 2) * |f s| * |g r| := by gcongr
        _ = (1 / 2) * (|g r| * |f s|) := by ring
  have h1 : inner ℝ (q93 f) g = ∫ r, (∫ s, q77 r s * f s * g r ∂q67) ∂q67 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [q94 f] with r hr
    rw [hr, RCLike.inner_apply, conj_trivial, mul_comm (g r), q85,
      ← MeasureTheory.integral_mul_const]
  have h2 : inner ℝ f (q93 g) = ∫ s, (∫ r, q77 r s * f s * g r ∂q67) ∂q67 := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [q94 g] with s hs
    rw [hs, RCLike.inner_apply, conj_trivial, q85, ← MeasureTheory.integral_mul_const]
    congr 1; ext r; rw [q78]; ring
  rw [h1, h2, integral_integral_swap hint_prod]

/-- Compactness of `q93` via Arzelà-Ascoli on `[0, 1]`. -/
private lemma q96 (u : ℕ → Lp ℝ 2 q67) (hu : ∀ k, ‖u k‖ ≤ 1) :
    ∃ (φ : ℕ → ℕ) (w : Lp ℝ 2 q67), StrictMono φ ∧
      Tendsto (fun k => q93 (u (φ k))) atTop (𝓝 w) := by
  let I : Set ℝ := Set.Icc 0 1
  let F : ℕ → BoundedContinuousFunction I ℝ := fun k =>
    BoundedContinuousFunction.mkOfCompact
      ⟨fun x => q85 (u k) x.1,
        (q90 (u k)).comp_continuous continuous_subtype_val (fun x => x.2)⟩
  have hF_bd : ∀ k (x : I), F k x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := by
    intro k x
    change q85 (u k) x.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    have habs : |q85 (u k) x.1| ≤ 1 / 2 :=
      le_trans (q88 (u k) x.2.2) (by nlinarith [hu k])
    have := abs_le.mp habs
    exact ⟨by linarith, by linarith⟩
  have hpre : IsCompact (closure (Set.range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Set.Icc (-1 / 2 : ℝ) (1 / 2)) isCompact_Icc
      (Set.range F)
      (by
        intro f x hf
        rcases hf with ⟨k, rfl⟩
        exact hF_bd k x)
      (Metric.equicontinuous_of_continuity_modulus Real.sqrt
        (by simpa using (Real.continuous_sqrt.continuousAt (x := (0 : ℝ))).tendsto) _
        (by
          rintro x y ⟨f, k, rfl⟩
          change dist (q85 (u k) x.1) (q85 (u k) y.1) ≤ Real.sqrt (dist x y)
          rw [Real.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_sub_comm (q85 (u k) x.1),
            abs_sub_comm x.1]
          exact le_trans (q89 (u k) x.2 y.2)
            (by nlinarith [hu k, Real.sqrt_nonneg |y.1 - x.1|])))
  obtain ⟨g, _, φ, hφ_mono, hφ_lim⟩ :=
    hpre.tendsto_subseq (fun k => subset_closure (Set.mem_range_self k))
  -- Extend g from I to ℝ by 0 outside [0, 1]
  let gExt : ℝ → ℝ := fun r => if h : r ∈ I then g ⟨r, h⟩ else 0
  have hgExt_cont : ContinuousOn gExt I := by
    have heq : Set.EqOn gExt (fun r => if h : r ∈ I then g ⟨r, h⟩ else 0) I := fun _ _ => rfl
    rw [Metric.continuousOn_iff]
    intro r hr ε hε
    have hc := Metric.continuous_iff.mp g.continuous ⟨r, hr⟩ ε hε
    rcases hc with ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun x hx hdist => ?_⟩
    simp only [gExt, hx, hr, dite_true]
    exact h ⟨x, hx⟩ hdist
  let w : Lp ℝ 2 q67 := (q70 hgExt_cont).toLp gExt
  refine ⟨φ, w, hφ_mono, ?_⟩
  rw [Metric.tendsto_atTop] at hφ_lim ⊢
  intro ε hε
  rcases hφ_lim ε hε with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have hdist_sup : dist (F (φ k)) g < ε := hN k hk
  rw [dist_eq_norm]
  have hsq : ‖q93 (u (φ k)) - w‖ ^ 2 < ε ^ 2 := by
    rw [q73]
    have hcongr : ∫ r in (0 : ℝ)..1, r * ((q93 (u (φ k)) - w) r) ^ 2 =
        ∫ r in (0 : ℝ)..1, r * (q85 (u (φ k)) r - gExt r) ^ 2 := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp
        (q74 (Lp.coeFn_sub (q93 (u (φ k))) w))
      have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp
        (q74 (q94 (u (φ k))))
      have hae3 := (ae_restrict_iff' measurableSet_Ioc).mp
        (q74 (q70 hgExt_cont).coeFn_toLp)
      filter_upwards [hae1, hae2, hae3] with r hsub h1 h2 hmem
      rw [hsub hmem, Pi.sub_apply, h1 hmem, h2 hmem]
    rw [hcongr]
    have hle : ∫ r in (0 : ℝ)..1, r * (q85 (u (φ k)) r - gExt r) ^ 2 ≤
        ∫ r in (0 : ℝ)..1, r * (dist (F (φ k)) g) ^ 2 := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((continuousOn_id.mul (((q90 (u (φ k))).sub hgExt_cont).pow 2)).intervalIntegrable_of_Icc
          (by norm_num))
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
      intro r hr
      have hpt : |q85 (u (φ k)) r - gExt r| ≤ dist (F (φ k)) g := by
        have hrI : r ∈ I := hr
        have h := BoundedContinuousFunction.dist_coe_le_dist (f := F (φ k)) (g := g) (⟨r, hrI⟩ : I)
        simpa [F, gExt, hrI, Real.dist_eq] using h
      have hsq' : (q85 (u (φ k)) r - gExt r) ^ 2 ≤ (dist (F (φ k)) g) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hpt 2
      exact mul_le_mul_of_nonneg_left hsq' hr.1
    calc ∫ r in (0 : ℝ)..1, r * (q85 (u (φ k)) r - gExt r) ^ 2
        ≤ ∫ r in (0 : ℝ)..1, r * (dist (F (φ k)) g) ^ 2 := hle
      _ = (dist (F (φ k)) g) ^ 2 * ∫ r in (0 : ℝ)..1, r := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
      _ = (1 / 2) * (dist (F (φ k)) g) ^ 2 := by simp; ring
      _ < ε ^ 2 := by
          have hd_sq : (dist (F (φ k)) g) ^ 2 < ε ^ 2 := by
            nlinarith [dist_nonneg (x := F (φ k)) (y := g)]
          nlinarith [sq_nonneg (dist (F (φ k)) g)]
  nlinarith [norm_nonneg (q93 (u (φ k)) - w)]

/-- Abstract existence of a nonzero eigenvector for a compact symmetric operator on a closed
invariant subspace. -/
private lemma q97
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : H →L[ℝ] H) (hsym : ∀ x y, inner ℝ (T x) y = inner ℝ x (T y))
    (hcomp : ∀ (u : ℕ → H), (∀ k, ‖u k‖ ≤ 1) →
      ∃ (φ : ℕ → ℕ) (w : H), StrictMono φ ∧ Tendsto (fun k => T (u (φ k))) atTop (𝓝 w))
    (V : Submodule ℝ H) (hV_closed : IsClosed (V : Set H))
    (hV_inv : ∀ x ∈ V, T x ∈ V)
    (hV_nontriv : ∃ x ∈ V, T x ≠ 0) :
    ∃ (μ : ℝ) (v : H), μ ≠ 0 ∧ v ∈ V ∧ v ≠ 0 ∧ T v = μ • v := by
  let S : Set ℝ := {r : ℝ | ∃ x ∈ V, ‖x‖ ≤ 1 ∧ r = |inner ℝ (T x) x|}
  have hS_ne : S.Nonempty := ⟨0, 0, V.zero_mem, by simp, by simp⟩
  have hS_bdd : BddAbove S := by
    refine ⟨‖T‖, ?_⟩
    rintro r ⟨x, _, hx1, rfl⟩
    calc |inner ℝ (T x) x| ≤ ‖T x‖ * ‖x‖ := abs_real_inner_le_norm (T x) x
      _ ≤ (‖T‖ * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right (T.le_opNorm x) (norm_nonneg x)
      _ ≤ ‖T‖ * 1 * 1 := by
          have : ‖x‖ * ‖x‖ ≤ 1 := by nlinarith [norm_nonneg x]
          nlinarith [norm_nonneg T]
      _ = ‖T‖ := by ring
  let M : ℝ := sSup S
  have hM_nonneg : 0 ≤ M := le_csSup hS_bdd ⟨0, V.zero_mem, by simp, by simp⟩
  have hquad : ∀ x ∈ V, |inner ℝ (T x) x| ≤ M * ‖x‖ ^ 2 := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      let y := ‖x‖⁻¹ • x
      have hyV : y ∈ V := V.smul_mem _ hx
      have hny : ‖y‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
      have hle : |inner ℝ (T y) y| ≤ M := le_csSup hS_bdd ⟨y, hyV, hny, rfl⟩
      have hscale : inner ℝ (T y) y = ‖x‖⁻¹ ^ 2 * inner ℝ (T x) x := by
        simp only [y, map_smul, inner_smul_left, inner_smul_right, conj_trivial]; ring
      rw [hscale, abs_mul, abs_of_nonneg (sq_nonneg _)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ‖x‖)
      have hcancel : ‖x‖ ^ 2 * (‖x‖⁻¹ ^ 2 * |inner ℝ (T x) x|) = |inner ℝ (T x) x| := by
        field_simp [hnx.ne']
      linarith
  have hnorm_le : ∀ x ∈ V, ‖T x‖ ≤ M * ‖x‖ := by
    intro x hx
    by_cases hTx0 : T x = 0
    · rw [hTx0, norm_zero]; positivity
    · have hnx : 0 < ‖x‖ := by
        rcases eq_or_ne x 0 with rfl | hne
        · exfalso; exact hTx0 (map_zero T)
        · exact norm_pos_iff.mpr hne
      let y := (‖x‖ / ‖T x‖) • T x
      have hyV : y ∈ V := V.smul_mem _ (hV_inv x hx)
      have hny : ‖y‖ = ‖x‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hnx (norm_pos_iff.mpr hTx0)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hTx0)]
      -- Polarization: 4 ⟨Tx, y⟩ = ⟨T(x+y), x+y⟩ - ⟨T(x-y), x-y⟩
      have hpol : 4 * inner ℝ (T x) y =
          inner ℝ (T (x + y)) (x + y) - inner ℝ (T (x - y)) (x - y) := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
        have h1' := hsym x y
        have h2' := real_inner_comm (T y) x
        linarith
      have hpar : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) :=
        parallelogram_law_with_norm ℝ x y
      have h1 : inner ℝ (T (x + y)) (x + y) ≤ M * ‖x + y‖ ^ 2 :=
        le_trans (le_abs_self _) (hquad (x + y) (V.add_mem hx hyV))
      have h2 : -inner ℝ (T (x - y)) (x - y) ≤ M * ‖x - y‖ ^ 2 :=
        le_trans (neg_le_abs _) (hquad (x - y) (V.sub_mem hx hyV))
      have h3 : 4 * inner ℝ (T x) y ≤ 4 * M * ‖x‖ ^ 2 := by
        calc 4 * inner ℝ (T x) y
            = inner ℝ (T (x + y)) (x + y) + (-inner ℝ (T (x - y)) (x - y)) := by linarith
          _ ≤ M * ‖x + y‖ ^ 2 + M * ‖x - y‖ ^ 2 := add_le_add h1 h2
          _ = M * (‖x + y‖ ^ 2 + ‖x - y‖ ^ 2) := by ring
          _ = M * (2 * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by rw [hpar]
          _ = 4 * M * ‖x‖ ^ 2 := by rw [hny]; ring
      have h4 : inner ℝ (T x) y = ‖x‖ * ‖T x‖ := by
        simp only [y, inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp [norm_ne_zero_iff.mpr hTx0]
      rw [h4] at h3
      nlinarith
  have hM_pos : 0 < M := by
    rcases hV_nontriv with ⟨x, hxV, hTx⟩
    have h1 := hnorm_le x hxV
    have h2 : 0 < ‖T x‖ := norm_pos_iff.mpr hTx
    by_contra hle; push Not at hle
    have hM0 : M = 0 := le_antisymm hle hM_nonneg
    rw [hM0, zero_mul] at h1
    linarith
  -- Choose a maximizing sequence u_k ∈ V with ‖u_k‖ ≤ 1 and |⟨T u_k, u_k⟩| > M - 1/(k+1)
  have hex_seq : ∀ k : ℕ, ∃ x ∈ V, ‖x‖ ≤ 1 ∧ M - 1 / ((k : ℝ) + 1) < |inner ℝ (T x) x| := by
    intro k
    have hlt : M - 1 / ((k : ℝ) + 1) < sSup S := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith
    rcases exists_lt_of_lt_csSup hS_ne hlt with ⟨r, ⟨x, hxV, hx1, rfl⟩, hr⟩
    exact ⟨x, hxV, hx1, hr⟩
  choose u huV hu1 huM using hex_seq
  -- Extract a subsequence with constant sign of ⟨T u_k, u_k⟩
  have hsign_sub : ∃ (σ : ℝ) (ψ : ℕ → ℕ), (σ = 1 ∨ σ = -1) ∧ StrictMono ψ ∧
      ∀ k, 0 ≤ σ * inner ℝ (T (u (ψ k))) (u (ψ k)) := by
    by_cases hpos : ∀ N : ℕ, ∃ k ≥ N, 0 ≤ inner ℝ (T (u k)) (u k)
    · have hex : ∀ n : ℕ, ∃ k : ℕ, (if n = 0 then 0 else Nat.succ (Nat.find (hpos n))) ≤ k := fun _ => ⟨_, le_rfl⟩
      -- Simpler: use Nat.extraction_of_frequently_atTop
      have hfreq : ∃ᶠ k in atTop, 0 ≤ inner ℝ (T (u k)) (u k) := Filter.frequently_atTop.mpr hpos
      rcases extraction_of_frequently_atTop hfreq with ⟨ψ, hψ_mono, hψ⟩
      exact ⟨1, ψ, Or.inl rfl, hψ_mono, fun k => by simpa using hψ k⟩
    · push Not at hpos
      rcases hpos with ⟨N, hN⟩
      exact ⟨-1, fun k => k + N, Or.inr rfl, fun a b hab => Nat.add_lt_add_right hab N, fun k => by
        have := hN (k + N) (Nat.le_add_left N k); linarith⟩
  rcases hsign_sub with ⟨σ, ψ, hσ, hψ_mono, hσ_nn⟩
  rcases hcomp (u ∘ ψ) (fun k => hu1 (ψ k)) with ⟨φ, w, hφ_mono, hw⟩
  let idx : ℕ → ℕ := ψ ∘ φ
  have hidx_mono : StrictMono idx := hψ_mono.comp hφ_mono
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσM_ne : σ * M ≠ 0 := by
    rcases hσ with rfl | rfl <;> simp [hM_pos.ne']
  -- Show inner (T (u (idx k))) (u (idx k)) → σ * M
  have hinner_lim : Tendsto (fun k => σ * inner ℝ (T (u (idx k))) (u (idx k))) atTop (𝓝 M) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun k => M - 1 / ((idx k : ℝ) + 1))
      (h := fun _ => M) ?_ tendsto_const_nhds ?_ ?_
    · have h1 : Tendsto (fun k : ℕ => (1 : ℝ) / ((idx k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hidx_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub h1
    · intro k
      dsimp only
      have habs : |inner ℝ (T (u (idx k))) (u (idx k))| = σ * inner ℝ (T (u (idx k))) (u (idx k)) := by
        have h1 : |σ * inner ℝ (T (u (idx k))) (u (idx k))| = σ * inner ℝ (T (u (idx k))) (u (idx k)) :=
          abs_of_nonneg (hσ_nn (φ k))
        rw [abs_mul] at h1
        have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
        rw [hσabs, one_mul] at h1
        exact h1
      rw [← habs]
      exact (huM (idx k)).le
    · intro k
      dsimp only
      have h1 : |inner ℝ (T (u (idx k))) (u (idx k))| ≤ M :=
        le_csSup hS_bdd ⟨u (idx k), huV (idx k), hu1 (idx k), rfl⟩
      have hσabs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
      have : σ * inner ℝ (T (u (idx k))) (u (idx k)) ≤ |σ * inner ℝ (T (u (idx k))) (u (idx k))| :=
        le_abs_self _
      rw [abs_mul, hσabs, one_mul] at this
      linarith
  -- Show ‖T (u (idx k)) - (σ * M) • u (idx k)‖ → 0
  have hdiff_lim : Tendsto (fun k => T (u (idx k)) - (σ * M) • u (idx k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_lim : Tendsto (fun k => ‖T (u (idx k)) - (σ * M) • u (idx k)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (h := fun k => 2 * M ^ 2 - 2 * M * (σ * inner ℝ (T (u (idx k))) (u (idx k)))) ?_ ?_ ?_
      · have h := (tendsto_const_nhds (x := 2 * M ^ 2)).sub (hinner_lim.const_mul (2 * M))
        convert h using 1; ring
      · intro k; exact sq_nonneg _
      · intro k
        dsimp only
        rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_mul,
          show |σ| = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul,
          abs_of_pos hM_pos, inner_smul_right]
        have hTle : ‖T (u (idx k))‖ ≤ M := by
          have := hnorm_le (u (idx k)) (huV (idx k))
          nlinarith [hu1 (idx k)]
        have hTsq : ‖T (u (idx k))‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (T (u (idx k)))]
        have husq : ‖u (idx k)‖ ^ 2 ≤ 1 := by nlinarith [hu1 (idx k), norm_nonneg (u (idx k))]
        have hmul : (M * ‖u (idx k)‖) ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg M]
        linarith
    have hrt := hsq_lim.sqrt
    simp only [Real.sqrt_zero] at hrt
    refine hrt.congr (fun k => Real.sqrt_sq (norm_nonneg _))
  -- Therefore u (idx k) → (σ * M)⁻¹ • w
  let v : H := (σ * M)⁻¹ • w
  have hu_lim : Tendsto (fun k => u (idx k)) atTop (𝓝 v) := by
    have hsub := hw.sub hdiff_lim
    rw [sub_zero] at hsub
    have hsmul := hsub.const_smul (σ * M)⁻¹
    refine hsmul.congr (fun k => ?_)
    change (σ * M)⁻¹ • (T (u (idx k)) - (T (u (idx k)) - (σ * M) • u (idx k))) = u (idx k)
    have h1 : T (u (idx k)) - (T (u (idx k)) - (σ * M) • u (idx k)) = (σ * M) • u (idx k) := by abel
    rw [h1, smul_smul, inv_mul_cancel₀ hσM_ne, one_smul]
  have hvV : v ∈ V := hV_closed.mem_of_tendsto hu_lim (Filter.Eventually.of_forall fun k => huV (idx k))
  have hTv : T v = (σ * M) • v := by
    have h1 : Tendsto (fun k => T (u (idx k))) atTop (𝓝 (T v)) := T.continuous.continuousAt.tendsto.comp hu_lim
    have h2 : T v = w := tendsto_nhds_unique h1 hw
    rw [h2]
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hσM_ne, one_smul]
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hlim0 : Tendsto (fun k => σ * inner ℝ (T (u (idx k))) (u (idx k))) atTop (𝓝 0) := by
      have h := (hw.inner hu_lim).const_mul σ
      rw [hv0, inner_zero_right, mul_zero] at h
      exact h
    have hM0 : M = 0 := tendsto_nhds_unique hinner_lim hlim0
    linarith
  exact ⟨σ * M, v, hσM_ne, hvV, hv_ne, hTv⟩

/-! ### Section 3b: Injectivity of `q93`, eigenvector classification, and Hilbert bases -/

private lemma q98 : ∀ᵐ r ∂q67, r ∈ Set.Ioo (0 : ℝ) 1 := by
  refine q75 ?_
  have hdiff : volume (Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1) = 0 := by
    have : Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1 = {1} := by
      ext x; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff]
      constructor
      · intro ⟨⟨h1, h2⟩, h3⟩; by_contra hne; exact h3 ⟨h1, lt_of_le_of_ne h2 hne⟩
      · rintro rfl; exact ⟨⟨zero_lt_one, le_rfl⟩, fun h => lt_irrefl 1 h.2⟩
    rw [this, Real.volume_singleton]
  rw [ae_restrict_iff' measurableSet_Ioc]
  have hcompl : ∀ᵐ x ∂volume, x ∉ (Set.Ioc (0 : ℝ) 1 \ Set.Ioo (0 : ℝ) 1) :=
    compl_mem_ae_iff.mpr hdiff
  filter_upwards [hcompl] with x hx hmem
  by_contra hnot; exact hx ⟨hmem, hnot⟩

private lemma q99 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) : Tendsto f (𝓝[>] a) (𝓝 (f a)) := by
  have hc := hf a ⟨le_rfl, hab.le⟩
  refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
  exact Filter.mem_of_superset (Ioo_mem_nhdsGT hab) (fun x hx => ⟨hx.1.le, hx.2.le⟩)

private lemma q100 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) : Tendsto f (𝓝[<] b) (𝓝 (f b)) := by
  have hc := hf b ⟨hab.le, le_rfl⟩
  refine hc.tendsto.mono_left (nhdsWithin_le_iff.mpr ?_)
  exact Filter.mem_of_superset (Ioo_mem_nhdsLT hab) (fun x hx => ⟨hx.1.le, hx.2.le⟩)

private lemma q101 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun x => ∫ s in x..b, f s) (𝓝[>] a) (𝓝 (∫ s in a..b, f s)) := by
  have hint : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab.le]; exact hf.integrableOn_Icc
  have hc : ContinuousOn (fun x => ∫ s in x..b, f s) (Set.Icc a b) := by
    simpa [Set.uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval_left hint
  exact q99 hab hc

private lemma q102 {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Tendsto (fun x => ∫ s in a..x, f s) (𝓝[<] b) (𝓝 (∫ s in a..b, f s)) := by
  have hint : IntegrableOn f (Set.uIcc a b) volume := by
    rw [Set.uIcc_of_le hab.le]; exact hf.integrableOn_Icc
  have hc : ContinuousOn (fun x => ∫ s in a..x, f s) (Set.Icc a b) := by
    simpa [Set.uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval hint
  exact q100 hab hc

private lemma q103 {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / t) (-(1 / s ^ 2)) s := by
  have h : HasDerivAt (fun t : ℝ => t⁻¹) (-(s ^ 2)⁻¹) s := hasDerivAt_inv hs
  have hfeq : (fun t : ℝ => 1 / t) = (fun t : ℝ => t⁻¹) := by ext t; rw [one_div]
  rw [hfeq]
  exact h.congr_deriv (by rw [one_div])

private lemma q104 {f : Lp ℝ 2 q67} {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hfg : (f : ℝ → ℝ) =ᵐ[q67] g)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    q85 f r =
      (1 / 2) * (1 / r - r) * (∫ s in (0 : ℝ)..r, s ^ 2 * g s) +
      (r / 2) * (∫ s in r..1, (1 - s ^ 2) * g s) := by
  rw [q85, q69]
  have hcongr : ∫ s in (0 : ℝ)..1, s * (q77 r s * f s) =
      ∫ s in (0 : ℝ)..1, s * (q77 r s * g s) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hfg)
    filter_upwards [hae] with s hs hmem
    rw [hs hmem]
  rw [hcongr]
  have hint_all : IntervalIntegrable (fun s => s * (q77 r s * g s)) volume 0 1 := by
    rcases isCompact_Icc.exists_bound_of_continuousOn hg_cont with ⟨M, hM⟩
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine Integrable.mono' (g := fun _ => M) (integrableOn_const (by simp)) ?_ ?_
    · exact (measurable_id.aestronglyMeasurable.mul
        ((q83 r).aestronglyMeasurable.mul
          ((hg_cont.aestronglyMeasurable isClosed_Icc.measurableSet).mono_measure
            (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl))))
    · refine ae_restrict_of_forall_mem measurableSet_Ioc (fun s hs => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hs.1,
        abs_of_nonneg (q79 hr1 hs.2)]
      have hgb := q80 hr1 hs.2
      have hgnn : 0 ≤ q77 r s := q79 hr1 hs.2
      have hgm : |g s| ≤ M := by simpa [Real.norm_eq_abs] using hM s ⟨hs.1.le, hs.2⟩
      have hMnn : 0 ≤ M := le_trans (abs_nonneg _) hgm
      calc s * (q77 r s * |g s|) ≤ 1 * ((1 / 2) * M) := by
              apply mul_le_mul hs.2 (mul_le_mul hgb hgm (abs_nonneg _) (by norm_num))
                (mul_nonneg hgnn (abs_nonneg _)) zero_le_one
        _ ≤ M := by linarith
  have hsub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → Set.uIcc a b ⊆ Set.uIcc (0 : ℝ) 1 := by
    intro a b ha hab hb
    rw [Set.uIcc_of_le hab, Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact Set.Icc_subset_Icc ha hb
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hint_all.mono_set (hsub 0 r le_rfl hr0.le hr1))
    (hint_all.mono_set (hsub r 1 hr0.le hr1 le_rfl))]
  congr 1
  · rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hr0.le, intervalIntegral.integral_of_le hr0.le]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hmem => ?_)
    unfold q77
    have hnn : ¬ (r ≤ 0 ∨ s ≤ 0) := by push Not; exact ⟨hr0, hmem.1⟩
    rcases hmem.2.eq_or_lt with rfl | hlt
    · simp only [hnn, ite_false, le_rfl, ite_true]; ring
    · simp only [hnn, ite_false, not_le.mpr hlt]; ring
  · rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hr1, intervalIntegral.integral_of_le hr1]
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hmem => ?_)
    unfold q77
    have hspos : 0 < s := lt_trans hr0 hmem.1
    have hnn : ¬ (r ≤ 0 ∨ s ≤ 0) := by push Not; exact ⟨hr0, hspos⟩
    simp only [hnn, ite_false, hmem.1.le, ite_true]
    field_simp [hspos.ne']

private lemma q105 {φ Lφ : ℝ → ℝ}
    (hLφ_cont : ContinuousOn Lφ (Set.Icc 0 1))
    (hφ_cont : ContinuousOn φ (Set.Icc 0 1))
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0)
    (hφ_d1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ (deriv φ s) s)
    (hφ_d2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => t * deriv φ t) (φ s / s - s * Lφ s) s)
    (hbd0 : Tendsto (fun s => s * deriv φ s) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hbd1 : ∃ L1 : ℝ, Tendsto (deriv φ) (𝓝[<] (1 : ℝ)) (𝓝 L1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    q85 ((q70 hLφ_cont).toLp Lφ) r = φ r := by
  rw [q104 hLφ_cont (q70 hLφ_cont).coeFn_toLp hr0 hr1.le]
  let F1 : ℝ → ℝ := fun t => -(t * (t * deriv φ t)) + t * φ t
  let F2 : ℝ → ℝ := fun t => -(1 / t - t) * (t * deriv φ t) - (1 / t + t) * φ t
  have hd1 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F1 (s ^ 2 * Lφ s) s := by
    intro s hs
    have h1 := ((hasDerivAt_id s).fun_mul (hφ_d2 s hs)).neg
    have h2 := (hasDerivAt_id s).fun_mul (hφ_d1 s hs)
    refine (h1.fun_add h2).congr_deriv ?_
    dsimp only [id]; field_simp [hs.1.ne']; ring
  have hd2 : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F2 ((1 - s ^ 2) * Lφ s) s := by
    intro s hs
    have hinv := q103 hs.1.ne'
    have hsub : HasDerivAt (fun t : ℝ => -(1 / t - t)) (1 / s ^ 2 + 1) s :=
      (hinv.fun_sub (hasDerivAt_id s)).neg.congr_deriv (by ring)
    have hadd : HasDerivAt (fun t : ℝ => 1 / t + t) (-(1 / s ^ 2) + 1) s :=
      hinv.fun_add (hasDerivAt_id s)
    refine ((hsub.fun_mul (hφ_d2 s hs)).fun_sub (hadd.fun_mul (hφ_d1 s hs))).congr_deriv ?_
    field_simp [hs.1.ne']; ring
  have hint1 : ∫ s in (0 : ℝ)..r, s ^ 2 * Lφ s = F1 r := by
    have hcont1 : ContinuousOn (fun s => s ^ 2 * Lφ s) (Set.Icc 0 r) :=
      (continuousOn_pow 2).mul (hLφ_cont.mono (Set.Icc_subset_Icc_right hr1.le))
    have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) r, ∫ s in ε..r, s ^ 2 * Lφ s = F1 r - F1 ε := by
      intro ε hε
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
        (fun s hs => (hd1 s ⟨lt_of_lt_of_le hε.1 hs.1, lt_of_le_of_lt hs.2 hr1⟩).continuousAt.continuousWithinAt)
        (fun s hs => hd1 s ⟨lt_trans hε.1 hs.1, lt_trans hs.2 hr1⟩)
        ((hcont1.mono (Set.Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le)
    have hlim_int := q101 hr0 hcont1
    have hlim_rhs : Tendsto (fun ε => F1 r - F1 ε) (𝓝[>] (0 : ℝ)) (𝓝 (F1 r)) := by
      have hid : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hφ_lim : Tendsto φ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [hφ0] using q99 zero_lt_one hφ_cont
      have h0_lim : Tendsto F1 (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa [F1] using ((hid.mul hbd0).neg).add (hid.mul hφ_lim)
      simpa using tendsto_const_nhds.sub h0_lim
    exact tendsto_nhds_unique (hlim_int.congr' (by
      filter_upwards [Ioo_mem_nhdsGT hr0] with ε hε; exact hFTC ε hε)) hlim_rhs
  have hint2 : ∫ s in r..1, (1 - s ^ 2) * Lφ s = -F2 r := by
    have hcont2 : ContinuousOn (fun s => (1 - s ^ 2) * Lφ s) (Set.Icc r 1) :=
      (continuousOn_const.sub (continuousOn_pow 2)).mul (hLφ_cont.mono (Set.Icc_subset_Icc_left hr0.le))
    have hFTC : ∀ b ∈ Set.Ioo r (1 : ℝ), ∫ s in r..b, (1 - s ^ 2) * Lφ s = F2 b - F2 r := by
      intro b hb
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1.le
        (fun s hs => (hd2 s ⟨lt_of_lt_of_le hr0 hs.1, lt_of_le_of_lt hs.2 hb.2⟩).continuousAt.continuousWithinAt)
        (fun s hs => hd2 s ⟨lt_trans hr0 hs.1, lt_trans hs.2 hb.2⟩)
        ((hcont2.mono (Set.Icc_subset_Icc_right hb.2.le)).intervalIntegrable_of_Icc hb.1.le)
    have hlim_int := q102 hr1 hcont2
    rcases hbd1 with ⟨L1, hL1⟩
    have hlim_rhs : Tendsto (fun b => F2 b - F2 r) (𝓝[<] (1 : ℝ)) (𝓝 (-F2 r)) := by
      have hid : Tendsto (fun b : ℝ => b) (𝓝[<] (1 : ℝ)) (𝓝 1) :=
        continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hφ_lim : Tendsto φ (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        rw [← hφ1]; exact q100 zero_lt_one hφ_cont
      have h1sub : Tendsto (fun b : ℝ => -(1 / b - b)) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have hc : ContinuousAt (fun b : ℝ => -(1 / b - b)) 1 :=
          ((continuousAt_const.div continuousAt_id one_ne_zero).sub continuousAt_id).neg
        have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa using h
      have h1add : Tendsto (fun b : ℝ => 1 / b + b) (𝓝[<] (1 : ℝ)) (𝓝 2) := by
        have hc : ContinuousAt (fun b : ℝ => 1 / b + b) 1 :=
          (continuousAt_const.div continuousAt_id one_ne_zero).add continuousAt_id
        have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        have h2 : (1 : ℝ) / 1 + 1 = 2 := by norm_num
        rwa [h2] at h
      have h0_lim : Tendsto F2 (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        have h := (h1sub.mul (hid.mul hL1)).sub (h1add.mul hφ_lim)
        simpa [F2] using h
      simpa using h0_lim.sub tendsto_const_nhds
    exact tendsto_nhds_unique (hlim_int.congr' (by
      filter_upwards [Ioo_mem_nhdsLT hr1] with b hb; exact hFTC b hb)) hlim_rhs
  rw [hint1, hint2]
  dsimp only [F1, F2]
  field_simp [hr0.ne']
  ring

private lemma q106 (n : ℕ) :
    q93 ((q70
      (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
      (fun r => besselJ1 (besselJ1Zero n * r))) =
    ((besselJ1Zero n) ^ 2)⁻¹ •
      (q70
        (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
        (fun r => besselJ1 (besselJ1Zero n * r)) := by
  let β := besselJ1Zero n
  have hβpos : 0 < β := q61 n
  let φ : ℝ → ℝ := fun r => besselJ1 (β * r)
  let Lφ : ℝ → ℝ := fun r => β ^ 2 * φ r
  have hφ_cont : Continuous φ := q31.comp (continuous_const.mul continuous_id)
  have hLφ_cont : Continuous Lφ := continuous_const.mul hφ_cont
  have hgreen : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      q85 ((q70 hLφ_cont.continuousOn).toLp Lφ) r = φ r := by
    intro r ⟨hr0, hr1⟩
    refine q105 hLφ_cont.continuousOn hφ_cont.continuousOn
      (by simp [φ, q21]) (by simp [φ, β, q62]) ?_ ?_ ?_ ?_ hr0 hr1
    · intro s hs
      have h := q39 hβpos.ne' hs.1.ne'
      dsimp only [φ]
      rw [h.deriv]
      exact h
    · intro s hs
      have hfeq : (fun t => t * deriv φ t) =ᶠ[𝓝 s] fun t => β * t * besselJ0 (β * t) - besselJ1 (β * t) := by
        filter_upwards [eventually_ne_nhds hs.1.ne'] with t ht
        rw [(q39 hβpos.ne' ht).deriv]; field_simp [ht]
      have hd_a : HasDerivAt (fun t => β * t * besselJ0 (β * t))
          (β * besselJ0 (β * s) - β ^ 2 * s * besselJ1 (β * s)) s := by
        have h1 : HasDerivAt (fun t => β * t) β s := by simpa using (hasDerivAt_id s).const_mul β
        exact (h1.fun_mul (q37 β s)).congr_deriv (by ring)
      have hd_b := q39 hβpos.ne' hs.1.ne'
      refine ((hd_a.fun_sub hd_b).congr_of_eventuallyEq hfeq).congr_deriv ?_
      dsimp only [φ, Lφ]; field_simp [hs.1.ne']; ring
    · have hfeq : (fun s => s * deriv φ s) =ᶠ[𝓝[>] (0 : ℝ)]
          fun s => β * s * besselJ0 (β * s) - besselJ1 (β * s) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        rw [(q39 hβpos.ne' (Set.mem_Ioi.mp hs).ne').deriv]
        field_simp [(Set.mem_Ioi.mp hs).ne']
      have hc : Continuous (fun s => β * s * besselJ0 (β * s) - besselJ1 (β * s)) :=
        ((continuous_const.mul continuous_id).mul
          (q30.comp (continuous_const.mul continuous_id))).sub
          (q31.comp (continuous_const.mul continuous_id))
      have h0 : Tendsto (fun s => β * s * besselJ0 (β * s) - besselJ1 (β * s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := hc.continuousAt (x := 0) |>.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [q21] using h
      exact h0.congr' hfeq.symm
    · refine ⟨β * besselJ0 β - besselJ1 β / 1, ?_⟩
      have hfeq : deriv φ =ᶠ[𝓝[<] (1 : ℝ)] fun s => β * besselJ0 (β * s) - besselJ1 (β * s) / s := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs
        exact (q39 hβpos.ne' hs.1.ne').deriv
      have hc : ContinuousAt (fun s => β * besselJ0 (β * s) - besselJ1 (β * s) / s) 1 := by
        have h1 : ContinuousAt (fun s => besselJ0 (β * s)) 1 :=
          (q30.comp (continuous_const.mul continuous_id)).continuousAt
        have h2 : ContinuousAt (fun s => besselJ1 (β * s)) 1 :=
          (q31.comp (continuous_const.mul continuous_id)).continuousAt
        exact (continuousAt_const.mul h1).sub (h2.div continuousAt_id one_ne_zero)
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
      simpa using hlim.congr' hfeq.symm
  have hLφ_eq : (q70 hLφ_cont.continuousOn).toLp Lφ =
      (β ^ 2) • (q70 hφ_cont.continuousOn).toLp φ := by
    apply Lp.ext
    filter_upwards [(q70 hLφ_cont.continuousOn).coeFn_toLp,
      Lp.coeFn_smul (β ^ 2) ((q70 hφ_cont.continuousOn).toLp φ),
      (q70 hφ_cont.continuousOn).coeFn_toLp] with r h1 h2 h3
    simp [h1, h2, h3, Lφ]
  have hT_Lφ : q93 ((q70 hLφ_cont.continuousOn).toLp Lφ) =
      (q70 hφ_cont.continuousOn).toLp φ := by
    apply Lp.ext
    filter_upwards [q94 _,
      (q70 hφ_cont.continuousOn).coeFn_toLp, q98] with r h1 h2 hr
    rw [h1, h2, hgreen r hr]
  rw [hLφ_eq, map_smul] at hT_Lφ
  have hβ2_ne : β ^ 2 ≠ 0 := pow_ne_zero 2 hβpos.ne'
  calc q93 ((q70 hφ_cont.continuousOn).toLp φ)
      = (β ^ 2)⁻¹ • ((β ^ 2) • q93 ((q70 hφ_cont.continuousOn).toLp φ)) := by
          rw [smul_smul, inv_mul_cancel₀ hβ2_ne, one_smul]
    _ = (β ^ 2)⁻¹ • (q70 hφ_cont.continuousOn).toLp φ := by rw [hT_Lφ]

private lemma q107 {f : Lp ℝ 2 q67} (hf : q93 f = 0) : f = 0 := by
  have hloc : LocallyIntegrableOn (f : ℝ → ℝ) (Set.Ioo (0 : ℝ) 1) q67 :=
    ((Lp.memLp f).integrable one_le_two).locallyIntegrable.locallyIntegrableOn _
  have hzero_Ioo : ∀ᵐ r ∂q67, r ∈ Set.Ioo (0 : ℝ) 1 → (f : ℝ → ℝ) r = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun φ hφ_sm hφ_supp hφ_sub => ?_)
    let Lφ : ℝ → ℝ := fun r => if r ≤ 0 then 0 else -(deriv (deriv φ) r + deriv φ r / r - φ r / r ^ 2)
    have h0_notin : (0 : ℝ) ∉ tsupport φ := fun h => (hφ_sub h).1.ne rfl
    have h1_notin : (1 : ℝ) ∉ tsupport φ := fun h => (hφ_sub h).2.ne rfl
    have hφ_ev0 : φ =ᶠ[𝓝 (0 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp h0_notin
    have hφ_ev1 : φ =ᶠ[𝓝 (1 : ℝ)] 0 := notMem_tsupport_iff_eventuallyEq.mp h1_notin
    have hφ0 : φ 0 = 0 := hφ_ev0.eq_of_nhds
    have hφ1 : φ 1 = 0 := hφ_ev1.eq_of_nhds
    have hφ_d1_sm : ContDiff ℝ 1 (deriv φ) := by
      have h2 : ContDiff ℝ ((1 : ℕ) + 1) φ := hφ_sm.of_le (WithTop.coe_le_coe.mpr le_top)
      simpa using (contDiff_succ_iff_deriv.mp h2).2.2
    have hLφ_cont : ContinuousOn Lφ (Set.Icc 0 1) := by
      have hcont_pos : ContinuousOn Lφ (Set.Ioi 0) := by
        have hd1 : Continuous (deriv φ) := hφ_d1_sm.continuous
        have hd2 : Continuous (deriv (deriv φ)) := hφ_d1_sm.continuous_deriv le_rfl
        have h1 : ContinuousOn (fun r => -(deriv (deriv φ) r + deriv φ r / r - φ r / r ^ 2)) (Set.Ioi 0) :=
          ((hd2.continuousOn.add (hd1.continuousOn.div continuousOn_id (fun r hr => (Set.mem_Ioi.mp hr).ne'))).sub
            (hφ_sm.continuous.continuousOn.div (continuousOn_pow 2) (fun r hr => pow_ne_zero 2 (Set.mem_Ioi.mp hr).ne'))).neg
        exact h1.congr (fun r hr => by simp [Lφ, not_le.mpr (Set.mem_Ioi.mp hr)])
      intro r hr
      rcases hr.1.eq_or_lt with rfl | hrpos
      · have hev_L0 : Lφ =ᶠ[𝓝 (0 : ℝ)] 0 := by
          have hd1_0 : deriv φ =ᶠ[𝓝 (0 : ℝ)] 0 := by
            filter_upwards [hφ_ev0.eventuallyEq_nhds] with y hy
            simpa using hy.deriv_eq
          have hd2_0 : deriv (deriv φ) =ᶠ[𝓝 (0 : ℝ)] 0 := by
            filter_upwards [hd1_0.eventuallyEq_nhds] with y hy
            simpa using hy.deriv_eq
          filter_upwards [hφ_ev0, hd1_0, hd2_0] with y h1 h2 h3
          simp only [Lφ, Pi.zero_apply] at h1 h2 h3 ⊢
          split_ifs <;> simp [h1, h2, h3]
        exact (continuousAt_const.congr hev_L0.symm).continuousWithinAt
      · exact (hcont_pos.continuousAt (Ioi_mem_nhds hrpos)).continuousWithinAt
    have hgreen : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        q85 ((q70 hLφ_cont).toLp Lφ) r = φ r := by
      intro r ⟨hr0, hr1⟩
      refine q105 hLφ_cont hφ_sm.continuous.continuousOn hφ0 hφ1 ?_ ?_ ?_ ?_ hr0 hr1
      · intro s _; exact (hφ_sm.differentiable (by simp) s).hasDerivAt
      · intro s hs
        have h1 : HasDerivAt (fun t => t * deriv φ t) (1 * deriv φ s + s * deriv (deriv φ) s) s :=
          (hasDerivAt_id s).fun_mul (hφ_d1_sm.differentiable one_ne_zero s).hasDerivAt
        refine h1.congr_deriv ?_
        simp only [Lφ, not_le.mpr hs.1, ite_false]
        field_simp [hs.1.ne']; ring
      · have hd1_0 : deriv φ =ᶠ[𝓝 (0 : ℝ)] 0 := by
          filter_upwards [hφ_ev0.eventuallyEq_nhds] with y hy
          simpa using hy.deriv_eq
        have hev : (fun s => s * deriv φ s) =ᶠ[𝓝[>] (0 : ℝ)] 0 := by
          filter_upwards [nhdsWithin_le_nhds hd1_0] with s hs
          simp [hs]
        exact tendsto_const_nhds.congr' hev.symm
      · exact ⟨deriv φ 1, hφ_d1_sm.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩
    have hT_Lφ : q93 ((q70 hLφ_cont).toLp Lφ) =
        (q70 hφ_sm.continuous.continuousOn).toLp φ := by
      apply Lp.ext
      filter_upwards [q94 _,
        (q70 hφ_sm.continuous.continuousOn).coeFn_toLp, q98]
        with r h1 h2 hr
      rw [h1, h2, hgreen r hr]
    have hinner : inner ℝ ((q70 hφ_sm.continuous.continuousOn).toLp φ) f = 0 := by
      rw [← hT_Lφ, q95, hf, inner_zero_right]
    rw [L2.inner_def] at hinner
    have hcongr : ∫ r, φ r • f r ∂q67 =
        ∫ r, inner ℝ ((q70 hφ_sm.continuous.continuousOn).toLp φ r) (f r) ∂q67 := by
      refine integral_congr_ae ?_
      filter_upwards [(q70 hφ_sm.continuous.continuousOn).coeFn_toLp] with r hr
      simp [hr, RCLike.inner_apply, smul_eq_mul, mul_comm]
    rw [hcongr, hinner]
  apply Lp.ext
  filter_upwards [hzero_Ioo, q98, Lp.coeFn_zero ℝ 2 q67] with r hr1 hr2 h0
  rw [h0, Pi.zero_apply]
  exact hr1 hr2

/-- ODE uniqueness on `(0, 1)`: if `(r h')' = (1/r - β² r) h` and `h(r₀) = h'(r₀) = 0`, then `h = 0`. -/
private lemma q108 {h h' : ℝ → ℝ} {β r₀ : ℝ} (hr0 : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hh_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt h (h' r) r)
    (hrh'_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => t * h' t) ((1 / r - β ^ 2 * r) * h r) r)
    (hhr0 : h r₀ = 0) (hh'r0 : h' r₀ = 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, h r = 0 := by
  intro r hr
  let δ := min r r₀
  have hδpos : 0 < δ := lt_min hr.1 hr0.1
  let K : ℝ := 2 / δ + β ^ 2
  have hKpos : 0 < K := by positivity
  let E : ℝ → ℝ := fun t => (t * h' t) ^ 2 + (h t) ^ 2
  have hE_deriv : ∀ t ∈ Set.Ico δ 1,
      HasDerivAt E (2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t) t := by
    intro t ht
    have htI : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hδpos ht.1, ht.2⟩
    refine (((hrh'_deriv t htI).fun_pow 2).fun_add ((hh_deriv t htI).fun_pow 2)).congr_deriv ?_
    field_simp [htI.1.ne']; ring
  have hE_abs : ∀ t ∈ Set.Ico δ 1, |2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t| ≤ K * E t := by
    intro t ht
    have htpos : 0 < t := lt_of_lt_of_le hδpos ht.1
    have hcoeff : |2 / t - β ^ 2 * t| ≤ K := by
      have h1 : 2 / t ≤ 2 / δ := div_le_div_of_nonneg_left (by norm_num) hδpos ht.1
      have h2 : β ^ 2 * t ≤ β ^ 2 := by nlinarith [ht.2, sq_nonneg β]
      have h3 : 0 ≤ 2 / t := by positivity
      have h4 : 0 ≤ β ^ 2 * t := by positivity
      rw [abs_le]; constructor <;> linarith
    have ham : 2 * |(t * h' t) * h t| ≤ E t := by
      dsimp only [E]; rw [abs_mul]
      nlinarith [sq_nonneg (|t * h' t| - |h t|), sq_abs (t * h' t), sq_abs (h t)]
    calc |2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t|
        = |2 / t - β ^ 2 * t| * (2 * |(t * h' t) * h t|) := by
            simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
      _ ≤ K * E t := mul_le_mul hcoeff ham (by positivity) hKpos.le
  have hEr0 : E r₀ = 0 := by simp [E, hhr0, hh'r0]
  have hEr : E r = 0 := by
    rcases le_total r₀ r with hle | hle
    · let F : ℝ → ℝ := fun t => Real.exp (-K * t) * E t
      have hF_deriv : ∀ t ∈ Set.Icc r₀ r,
          HasDerivAt F (Real.exp (-K * t) * (2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t - K * E t)) t := by
        intro t ht
        have he : HasDerivAt (fun s => Real.exp (-K * s)) (-K * Real.exp (-K * t)) t :=
          ((hasDerivAt_id t).const_mul (-K)).exp.congr_deriv (by simp only [id]; ring)
        have hEd := hE_deriv t ⟨le_trans (min_le_right r r₀) ht.1, lt_of_le_of_lt ht.2 hr.2⟩
        exact (he.fun_mul hEd).congr_deriv (by ring)
      have hF_anti : AntitoneOn F (Set.Icc r₀ r) :=
        antitoneOn_of_deriv_nonpos (convex_Icc r₀ r)
          (fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have htI := interior_subset ht
            rw [(hF_deriv t htI).deriv]
            have hbd := hE_abs t ⟨le_trans (min_le_right r r₀) htI.1, lt_of_le_of_lt htI.2 hr.2⟩
            have hle0 : 2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t - K * E t ≤ 0 := by
              linarith [(abs_le.mp hbd).2]
            exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hle0)
      have hFr : F r ≤ F r₀ := hF_anti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      rw [show F r₀ = 0 by simp [F, hEr0]] at hFr
      have hEr_le : E r ≤ 0 := by
        by_contra hpos; push Not at hpos
        have : 0 < F r := mul_pos (Real.exp_pos _) hpos
        linarith
      exact le_antisymm hEr_le (by dsimp [E]; positivity)
    · let F : ℝ → ℝ := fun t => Real.exp (K * t) * E t
      have hF_deriv : ∀ t ∈ Set.Icc r r₀,
          HasDerivAt F (Real.exp (K * t) * (2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t + K * E t)) t := by
        intro t ht
        have he : HasDerivAt (fun s => Real.exp (K * s)) (K * Real.exp (K * t)) t :=
          ((hasDerivAt_id t).const_mul K).exp.congr_deriv (by simp only [id]; ring)
        have hEd := hE_deriv t ⟨le_trans (min_le_left r r₀) ht.1, lt_of_le_of_lt ht.2 hr0.2⟩
        exact (he.fun_mul hEd).congr_deriv (by ring)
      have hF_mono : MonotoneOn F (Set.Icc r r₀) :=
        monotoneOn_of_deriv_nonneg (convex_Icc r r₀)
          (fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
          (fun t ht => by
            have htI := interior_subset ht
            rw [(hF_deriv t htI).deriv]
            have hbd := hE_abs t ⟨le_trans (min_le_left r r₀) htI.1, lt_of_le_of_lt htI.2 hr0.2⟩
            have hge0 : 0 ≤ 2 * (2 / t - β ^ 2 * t) * (t * h' t) * h t + K * E t := by
              linarith [(abs_le.mp hbd).1]
            exact mul_nonneg (Real.exp_pos _).le hge0)
      have hFr : F r ≤ F r₀ := hF_mono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
      rw [show F r₀ = 0 by simp [F, hEr0]] at hFr
      have hEr_le : E r ≤ 0 := by
        by_contra hpos; push Not at hpos
        have : 0 < F r := mul_pos (Real.exp_pos _) hpos
        linarith
      exact le_antisymm hEr_le (by dsimp [E]; positivity)
  dsimp only [E] at hEr
  nlinarith [sq_nonneg (r * h' r), sq_nonneg (h r)]

/-- Positivity of nonzero eigenvalues of `q93` from the ODE energy identity. -/
private lemma q109 {g g' : ℝ → ℝ} {μ M : ℝ} (hμ : μ ≠ 0) (hMnn : 0 ≤ M)
    (hg_cont : ContinuousOn g (Set.Icc 0 1)) (hg1 : g 1 = 0)
    (hg_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |g r| ≤ M)
    (hg_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' r) r)
    (hrg'_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => t * g' t) (g r / r - μ⁻¹ * r * g r) r)
    (hg'_cont : ContinuousOn g' (Set.Ioo 0 1))
    (hrg'_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |r * g' r| ≤ |μ⁻¹| * M * r)
    (hnorm_pos : 0 < ∫ r in (0 : ℝ)..1, r * (g r) ^ 2) : 0 < μ := by
  have hbound_eb : ∀ ε b : ℝ, 0 < ε → ε < b → b < 1 →
      -(b * g' b * g b - ε * g' ε * g ε) ≤ μ⁻¹ * ∫ r in ε..b, r * (g r) ^ 2 := by
    intro ε b hε hεb hb1
    have hd : ∀ r ∈ Set.Icc ε b,
        HasDerivAt (fun t => (t * g' t) * g t) (r * (g' r) ^ 2 + (g r) ^ 2 / r - μ⁻¹ * r * (g r) ^ 2) r := by
      intro r hr
      have hrI : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le hε hr.1, lt_of_le_of_lt hr.2 hb1⟩
      refine ((hrg'_deriv r hrI).fun_mul (hg_deriv r hrI)).congr_deriv ?_
      field_simp [hrI.1.ne']; ring
    have hcont : ContinuousOn (fun r => r * (g' r) ^ 2 + (g r) ^ 2 / r - μ⁻¹ * r * (g r) ^ 2) (Set.Icc ε b) := by
      have hg'_c := hg'_cont.mono (Set.Icc_subset_Ioo hε hb1)
      have hg_c := hg_cont.mono (Set.Icc_subset_Icc hε.le hb1.le)
      exact ((continuousOn_id.mul (hg'_c.pow 2)).add
        ((hg_c.pow 2).div continuousOn_id (fun r hr => (lt_of_lt_of_le hε hr.1).ne'))).sub
        ((continuousOn_const.mul continuousOn_id).mul (hg_c.pow 2))
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hd r (by rwa [Set.uIcc_of_le hεb.le] at hr))
      (hcont.intervalIntegrable_of_Icc hεb.le)
    have hnonneg : 0 ≤ ∫ r in ε..b, (r * (g' r) ^ 2 + (g r) ^ 2 / r) := by
      apply intervalIntegral.integral_nonneg hεb.le
      intro r hr
      have hrpos : 0 < r := lt_of_lt_of_le hε hr.1
      positivity
    have hint_rg2 : IntervalIntegrable (fun r => μ⁻¹ * (r * (g r) ^ 2)) volume ε b :=
      ((continuousOn_const.mul (continuousOn_id.mul
        ((hg_cont.mono (Set.Icc_subset_Icc hε.le hb1.le)).pow 2))).intervalIntegrable_of_Icc hεb.le)
    have hsplit : ∫ r in ε..b, (r * (g' r) ^ 2 + (g r) ^ 2 / r - μ⁻¹ * r * (g r) ^ 2) =
        (∫ r in ε..b, (r * (g' r) ^ 2 + (g r) ^ 2 / r)) -
        μ⁻¹ * ∫ r in ε..b, r * (g r) ^ 2 := by
      have hrew : (fun r => r * (g' r) ^ 2 + (g r) ^ 2 / r - μ⁻¹ * r * (g r) ^ 2) =
          fun r => (r * (g' r) ^ 2 + (g r) ^ 2 / r) - μ⁻¹ * (r * (g r) ^ 2) := by ext r; ring
      rw [hrew, intervalIntegral.integral_sub ?_ hint_rg2, intervalIntegral.integral_const_mul]
      exact (hcont.intervalIntegrable_of_Icc hεb.le |>.add hint_rg2).congr (fun r _ => by ring)
    linarith
  have hnonneg_inv : 0 ≤ μ⁻¹ * ∫ r in (0 : ℝ)..1, r * (g r) ^ 2 := by
    have hstep1 : ∀ ε : ℝ, 0 < ε → ε < 1 →
        ε * g' ε * g ε ≤ μ⁻¹ * ∫ r in ε..1, r * (g r) ^ 2 := by
      intro ε hε hε1
      have hcont_rg2 : ContinuousOn (fun r => r * (g r) ^ 2) (Set.Icc ε 1) :=
        continuousOn_id.mul ((hg_cont.mono (Set.Icc_subset_Icc_left hε.le)).pow 2)
      have hlim_rhs : Tendsto (fun b => μ⁻¹ * ∫ r in ε..b, r * (g r) ^ 2) (𝓝[<] (1 : ℝ))
          (𝓝 (μ⁻¹ * ∫ r in ε..1, r * (g r) ^ 2)) :=
        (q102 hε1 hcont_rg2).const_mul μ⁻¹
      have hlim_b : Tendsto (fun b => b * g' b * g b) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hg_lim : Tendsto g (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          rw [← hg1]; exact q100 zero_lt_one hg_cont
        have hgb : Tendsto (fun b => |μ⁻¹| * M * |g b|) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
          simpa using hg_lim.abs.const_mul (|μ⁻¹| * M)
        refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hgb
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with b hb
        rw [Real.norm_eq_abs, abs_mul]
        have h1 := hrg'_bd b hb
        have hnn : 0 ≤ |μ⁻¹| * M := by positivity
        calc |b * g' b| * |g b| ≤ (|μ⁻¹| * M * b) * |g b| :=
              mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
          _ ≤ (|μ⁻¹| * M * 1) * |g b| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2.le hnn) (abs_nonneg _)
          _ = |μ⁻¹| * M * |g b| := by ring
      have hlim_lhs : Tendsto (fun b => -(b * g' b * g b - ε * g' ε * g ε)) (𝓝[<] (1 : ℝ))
          (𝓝 (ε * g' ε * g ε)) := by
        simpa using (hlim_b.sub tendsto_const_nhds).neg
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
        filter_upwards [Ioo_mem_nhdsLT hε1] with b hb
        exact hbound_eb ε b hε hb.1 hb.2)
    have hcont_rg2 : ContinuousOn (fun r => r * (g r) ^ 2) (Set.Icc 0 1) :=
      continuousOn_id.mul (hg_cont.pow 2)
    have hlim_rhs : Tendsto (fun ε => μ⁻¹ * ∫ r in ε..1, r * (g r) ^ 2) (𝓝[>] (0 : ℝ))
        (𝓝 (μ⁻¹ * ∫ r in (0 : ℝ)..1, r * (g r) ^ 2)) :=
      (q101 zero_lt_one hcont_rg2).const_mul μ⁻¹
    have hlim_lhs : Tendsto (fun ε => ε * g' ε * g ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun ε : ℝ => |μ⁻¹| * M * M * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h.const_mul (|μ⁻¹| * M * M)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      rw [Real.norm_eq_abs, abs_mul]
      have h1 := hrg'_bd ε hε
      have h2 := hg_bd ε ⟨hε.1.le, hε.2.le⟩
      have hnn : 0 ≤ |μ⁻¹| * M * ε := by have := hε.1; positivity
      calc |ε * g' ε| * |g ε| ≤ (|μ⁻¹| * M * ε) * M :=
            mul_le_mul h1 h2 (abs_nonneg _) hnn
        _ = |μ⁻¹| * M * M * ε := by ring
    exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      exact hstep1 ε hε.1 hε.2)
  have hμinv_pos : 0 < μ⁻¹ := by
    rcases lt_or_gt_of_ne (inv_ne_zero hμ) with hlt | hgt
    · exfalso; nlinarith
    · exact hgt
  exact inv_pos.mp hμinv_pos

/-- Any nonzero eigenvector of `q93` is a scalar multiple of `J₁(j_{1,n} r)` for some `n`. -/
private lemma q110 {u : Lp ℝ 2 q67} {μ : ℝ}
    (hu : u ≠ 0) (hμ : μ ≠ 0) (heig : q93 u = μ • u) :
    ∃ (n : ℕ) (c : ℝ), u = c • (q70
      (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
      (fun r => besselJ1 (besselJ1Zero n * r)) := by
  let g : ℝ → ℝ := fun r => μ⁻¹ * q85 u r
  have hg_cont : ContinuousOn g (Set.Icc 0 1) := (q90 u).const_smul μ⁻¹
  have hg0 : g 0 = 0 := by simp [g, q91]
  have hg1 : g 1 = 0 := by simp [g, q92]
  have hug : (u : ℝ → ℝ) =ᵐ[q67] g := by
    have h1 := q94 u
    rw [heig] at h1
    filter_upwards [h1, Lp.coeFn_smul μ u] with r hr1 hr2
    rw [hr2, Pi.smul_apply, smul_eq_mul] at hr1
    dsimp only [g]
    rw [← hr1, inv_mul_cancel_left₀ hμ]
  let A : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, s ^ 2 * g s
  let B : ℝ → ℝ := fun r => ∫ s in r..1, (1 - s ^ 2) * g s
  have hg_split : ∀ r, 0 < r → r ≤ 1 →
      g r = μ⁻¹ * ((1 / 2) * (1 / r - r) * A r + (r / 2) * B r) := fun r hr0 hr1 => by
    dsimp only [g, A, B]; rw [q104 hg_cont hug hr0 hr1]
  have hA_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt A (r ^ 2 * g r) r := by
    intro r hr
    have hcont : ContinuousOn (fun s => s ^ 2 * g s) (Set.Icc 0 1) :=
      (continuousOn_pow 2).mul hg_cont
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono (Set.Icc_subset_Icc_right hr.2.le)).intervalIntegrable_of_Icc hr.1.le)
      ((hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hcont.continuousAt (Icc_mem_nhds hr.1 hr.2))
  have hB_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt B (-((1 - r ^ 2) * g r)) r := by
    intro r hr
    have hcont : ContinuousOn (fun s => (1 - s ^ 2) * g s) (Set.Icc 0 1) :=
      (continuousOn_const.sub (continuousOn_pow 2)).mul hg_cont
    exact intervalIntegral.integral_hasDerivAt_left
      ((hcont.mono (Set.Icc_subset_Icc_left hr.1.le)).intervalIntegrable_of_Icc hr.2.le)
      ((hcont.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo r hr)
      (hcont.continuousAt (Icc_mem_nhds hr.1 hr.2))
  let g' : ℝ → ℝ := fun r => μ⁻¹ * (-(1 / 2) * (1 / r ^ 2 + 1) * A r + (1 / 2) * B r)
  have hg_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (g' r) r := by
    intro r hr
    have hev : g =ᶠ[𝓝 r] fun t => μ⁻¹ * ((1 / 2) * (1 / t - t) * A t + (t / 2) * B t) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      exact hg_split t ht.1 ht.2.le
    have hinv := q103 hr.1.ne'
    have h1 : HasDerivAt (fun t : ℝ => (1 / 2) * (1 / t - t)) (-(1 / 2) * (1 / r ^ 2 + 1)) r :=
      ((hinv.fun_sub (hasDerivAt_id r)).const_mul (1 / 2)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const 2
    have htot := ((h1.fun_mul (hA_deriv r hr)).fun_add (h2.fun_mul (hB_deriv r hr))).const_mul μ⁻¹
    refine (htot.congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [g']; field_simp [hr.1.ne']; ring
  have hrg'_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => t * g' t) (g r / r - μ⁻¹ * r * g r) r := by
    intro r hr
    have hrew : (fun t => t * g' t) =ᶠ[𝓝 r]
        fun t => μ⁻¹ * (-(1 / 2) * (1 / t + t) * A t + (t / 2) * B t) := by
      filter_upwards [Ioo_mem_nhds hr.1 hr.2] with t ht
      dsimp only [g']; field_simp [ht.1.ne']
    have hinv := q103 hr.1.ne'
    have h1 : HasDerivAt (fun t : ℝ => -(1 / 2) * (1 / t + t)) ((1 / 2) * (1 / r ^ 2 - 1)) r :=
      ((hinv.fun_add (hasDerivAt_id r)).const_mul (-(1 / 2))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r := by
      simpa using (hasDerivAt_id r).div_const 2
    have htot := ((h1.fun_mul (hA_deriv r hr)).fun_add (h2.fun_mul (hB_deriv r hr))).const_mul μ⁻¹
    refine (htot.congr_of_eventuallyEq hrew).congr_deriv ?_
    rw [hg_split r hr.1 hr.2.le]
    field_simp [hr.1.ne']; ring
  have hg'_cont : ContinuousOn g' (Set.Ioo 0 1) := by
    have hA_c : ContinuousOn A (Set.Ioo 0 1) := fun r hr => (hA_deriv r hr).continuousAt.continuousWithinAt
    have hB_c : ContinuousOn B (Set.Ioo 0 1) := fun r hr => (hB_deriv r hr).continuousAt.continuousWithinAt
    exact continuousOn_const.mul
      (((continuousOn_const.mul ((continuousOn_const.div (continuousOn_pow 2)
        (fun r hr => pow_ne_zero 2 hr.1.ne')).add continuousOn_const)).mul hA_c).add
        (continuousOn_const.mul hB_c))
  rcases isCompact_Icc.exists_bound_of_continuousOn hg_cont with ⟨M, hM⟩
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, by norm_num⟩)
  have hg_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, |g r| ≤ M := fun r hr => by simpa [Real.norm_eq_abs] using hM r hr
  have hA_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |A r| ≤ M * r ^ 3 / 3 := by
    intro r hr
    have hcont : ContinuousOn (fun s => s ^ 2 * g s) (Set.Icc 0 r) :=
      (continuousOn_pow 2).mul (hg_cont.mono (Set.Icc_subset_Icc_right hr.2.le))
    calc |A r| = ‖∫ s in (0 : ℝ)..r, s ^ 2 * g s‖ := rfl
      _ ≤ ∫ s in (0 : ℝ)..r, ‖s ^ 2 * g s‖ := intervalIntegral.norm_integral_le_integral_norm hr.1.le
      _ ≤ ∫ s in (0 : ℝ)..r, s ^ 2 * M := by
          apply intervalIntegral.integral_mono_on hr.1.le
            (hcont.norm.intervalIntegrable_of_Icc hr.1.le)
            (((continuous_pow 2).mul continuous_const).intervalIntegrable 0 r)
          intro s hs
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
          exact mul_le_mul_of_nonneg_left (hM s ⟨hs.1, le_trans hs.2 hr.2.le⟩) (sq_nonneg s)
      _ = M * ∫ s in (0 : ℝ)..r, s ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]; congr 1; ext s; ring
      _ = M * r ^ 3 / 3 := by simp; ring
  have hB_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |B r| ≤ M := by
    intro r hr
    have hcont : ContinuousOn (fun s => (1 - s ^ 2) * g s) (Set.Icc r 1) :=
      (continuousOn_const.sub (continuousOn_pow 2)).mul (hg_cont.mono (Set.Icc_subset_Icc_left hr.1.le))
    calc |B r| = ‖∫ s in r..1, (1 - s ^ 2) * g s‖ := rfl
      _ ≤ ∫ s in r..1, ‖(1 - s ^ 2) * g s‖ := intervalIntegral.norm_integral_le_integral_norm hr.2.le
      _ ≤ ∫ _ in r..1, M := by
          apply intervalIntegral.integral_mono_on hr.2.le
            (hcont.norm.intervalIntegrable_of_Icc hr.2.le) intervalIntegrable_const
          intro s hs
          have hs0 : 0 ≤ s := le_trans hr.1.le hs.1
          rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by nlinarith [hs.2])]
          have h1 : 1 - s ^ 2 ≤ 1 := by nlinarith [sq_nonneg s]
          calc (1 - s ^ 2) * ‖g s‖ ≤ 1 * M :=
                mul_le_mul h1 (hM s ⟨hs0, hs.2⟩) (norm_nonneg _) zero_le_one
            _ = M := one_mul M
      _ = M * (1 - r) := by simp [mul_comm]
      _ ≤ M := by nlinarith [hr.1]
  have hrg'_bd : ∀ r ∈ Set.Ioo (0 : ℝ) 1, |r * g' r| ≤ |μ⁻¹| * M * r := by
    intro r hr
    have hrew : r * g' r = μ⁻¹ * (-(1 / 2) * (1 / r + r) * A r + (r / 2) * B r) := by
      dsimp only [g']; field_simp [hr.1.ne']
    rw [hrew, abs_mul]
    have htri : |-(1 / 2) * (1 / r + r) * A r + (r / 2) * B r| ≤ M * r := by
      have h1 : |-(1 / 2) * (1 / r + r) * A r| ≤ (1 / 2) * M * r := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_pos (by have := hr.1; positivity : 0 < 1 / r + r)]
        have h1r : 1 / r + r ≤ 2 / r := by
          have : r ≤ 1 / r := (le_div_iff₀ hr.1).mpr (by nlinarith [hr.1, hr.2])
          have h2r : 1 / r + 1 / r = 2 / r := by ring
          linarith
        have hpos2r : (0 : ℝ) ≤ (1 / 2) * (2 / r) := by have := hr.1; positivity
        calc (1 / 2) * (1 / r + r) * |A r|
            ≤ (1 / 2) * (2 / r) * (M * r ^ 3 / 3) :=
              mul_le_mul (mul_le_mul_of_nonneg_left h1r (by norm_num)) (hA_bd r hr)
                (abs_nonneg _) hpos2r
          _ = M * r ^ 2 / 3 := by field_simp [hr.1.ne']
          _ ≤ (1 / 2) * M * r := by
            have hr2 : r ^ 2 ≤ r := by nlinarith [hr.1, hr.2]
            nlinarith [hr.1, hMnn, hr2]
      have h2 : |(r / 2) * B r| ≤ (1 / 2) * M * r := by
        rw [abs_mul, abs_of_pos (by linarith [hr.1] : 0 < r / 2)]
        calc r / 2 * |B r| ≤ r / 2 * M := mul_le_mul_of_nonneg_left (hB_bd r hr) (by linarith [hr.1])
          _ = (1 / 2) * M * r := by ring
      exact le_trans (abs_add_le _ _) (by linarith)
    calc |μ⁻¹| * |-(1 / 2) * (1 / r + r) * A r + (r / 2) * B r|
        ≤ |μ⁻¹| * (M * r) := mul_le_mul_of_nonneg_left htri (abs_nonneg _)
      _ = |μ⁻¹| * M * r := by ring
  have hnorm_pos : 0 < ∫ r in (0 : ℝ)..1, r * (g r) ^ 2 := by
    have h1 : ‖u‖ ^ 2 = ∫ r in (0 : ℝ)..1, r * (g r) ^ 2 := by
      rw [q73, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hug)
      filter_upwards [hae] with r hr hmem
      rw [hr hmem]
    rw [← h1]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu)
  have hμ_pos : 0 < μ :=
    q109 hμ hMnn hg_cont hg1 hg_bd hg_deriv hrg'_deriv hg'_cont hrg'_bd hnorm_pos
  -- Step 2: Wronskian with v(r) = J₁(β r), β = 1 / √μ
  let β : ℝ := 1 / Real.sqrt μ
  have hβpos : 0 < β := by positivity
  have hβ2 : β ^ 2 = μ⁻¹ := by
    dsimp only [β]; rw [div_pow, one_pow, Real.sq_sqrt hμ_pos.le, one_div]
  let v : ℝ → ℝ := fun r => besselJ1 (β * r)
  let v' : ℝ → ℝ := fun r => β * besselJ0 (β * r) - besselJ1 (β * r) / r
  have hv_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt v (v' r) r := fun r hr =>
    q39 hβpos.ne' hr.1.ne'
  have hrv'_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun t => t * v' t) (v r / r - β ^ 2 * r * v r) r := by
    intro r hr
    have hrew : (fun t => t * v' t) =ᶠ[𝓝 r] fun t => β * t * besselJ0 (β * t) - besselJ1 (β * t) := by
      filter_upwards [eventually_ne_nhds hr.1.ne'] with t ht
      dsimp only [v']; field_simp [ht]
    have hd_a : HasDerivAt (fun t => β * t * besselJ0 (β * t))
        (β * besselJ0 (β * r) - β ^ 2 * r * besselJ1 (β * r)) r := by
      have h1 : HasDerivAt (fun t => β * t) β r := by simpa using (hasDerivAt_id r).const_mul β
      exact (h1.fun_mul (q37 β r)).congr_deriv (by ring)
    refine ((hd_a.fun_sub (hv_deriv r hr)).congr_of_eventuallyEq hrew).congr_deriv ?_
    dsimp only [v, v']; field_simp [hr.1.ne']; ring
  let W : ℝ → ℝ := fun r => g r * (r * v' r) - (r * g' r) * v r
  have hW_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt W 0 r := by
    intro r hr
    refine (((hg_deriv r hr).fun_mul (hrv'_deriv r hr)).fun_sub
      ((hrg'_deriv r hr).fun_mul (hv_deriv r hr))).congr_deriv ?_
    rw [hβ2]; field_simp [hr.1.ne']; ring
  have hW_const : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, W r₁ = W r₂ := by
    have hle : ∀ r₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ r₂ ∈ Set.Ioo (0 : ℝ) 1, r₁ ≤ r₂ → W r₁ = W r₂ := by
      intro r₁ hr₁ r₂ hr₂ h12
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h12
        (fun t ht => (hW_deriv t ⟨lt_of_lt_of_le hr₁.1 ht.1, lt_of_le_of_lt ht.2 hr₂.2⟩).continuousAt.continuousWithinAt)
        (fun t ht => hW_deriv t ⟨lt_trans hr₁.1 ht.1, lt_trans ht.2 hr₂.2⟩)
        intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hsub
      linarith
    intro r₁ hr₁ r₂ hr₂
    rcases le_total r₁ r₂ with h | h
    · exact hle r₁ hr₁ r₂ hr₂ h
    · exact (hle r₂ hr₂ r₁ hr₁ h).symm
  have hW_lim0 : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hg_lim : Tendsto g (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa [hg0] using q99 zero_lt_one hg_cont
    have hrv'_lim : Tendsto (fun r => r * v' r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hfeq : (fun r => r * v' r) =ᶠ[𝓝[>] (0 : ℝ)]
          fun r => β * r * besselJ0 (β * r) - besselJ1 (β * r) := by
        filter_upwards [self_mem_nhdsWithin] with r hr
        dsimp only [v']; field_simp [(Set.mem_Ioi.mp hr).ne']
      have hc : Continuous (fun r => β * r * besselJ0 (β * r) - besselJ1 (β * r)) :=
        ((continuous_const.mul continuous_id).mul
          (q30.comp (continuous_const.mul continuous_id))).sub
          (q31.comp (continuous_const.mul continuous_id))
      have hlim : Tendsto (fun r => β * r * besselJ0 (β * r) - besselJ1 (β * r)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa [q21] using h
      exact hlim.congr' hfeq.symm
    have hrg'_lim : Tendsto (fun r => r * g' r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun r : ℝ => |μ⁻¹| * M * r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h := (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        simpa using h.const_mul (|μ⁻¹| * M)
      refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
      rw [Real.norm_eq_abs]; exact hrg'_bd r hr
    have hv_lim : Tendsto v (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous v := q31.comp (continuous_const.mul continuous_id)
      have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa [v, q21] using h
    simpa [W] using (hg_lim.mul hrv'_lim).sub (hrg'_lim.mul hv_lim)
  have hW_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, W r = 0 := by
    intro r hr
    have hconst_lim : Tendsto W (𝓝[>] (0 : ℝ)) (𝓝 (W r)) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact hW_const r hr t ht)
    exact tendsto_nhds_unique hconst_lim hW_lim0
  -- Step 3: Uniqueness via q108
  let r₀ : ℝ := min (1 / 2) (1 / β)
  have hr0_Ioo : r₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_min (by norm_num) (by positivity), lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
  have hβr0_pos : 0 < β * r₀ := mul_pos hβpos hr0_Ioo.1
  have hβr0_le2 : β * r₀ ≤ 2 := by
    have h1 : r₀ ≤ 1 / β := min_le_right _ _
    have h2 : β * r₀ ≤ 1 := (le_div_iff₀' hβpos).mp h1
    linarith
  have hvr0_pos : 0 < v r₀ := q51 hβr0_pos hβr0_le2
  let c : ℝ := g r₀ / v r₀
  let h : ℝ → ℝ := fun r => g r - c * v r
  let h' : ℝ → ℝ := fun r => g' r - c * v' r
  have hh_zero : ∀ r ∈ Set.Ioo (0 : ℝ) 1, h r = 0 := by
    refine q108 (β := β) hr0_Ioo
      (fun r hr => (hg_deriv r hr).fun_sub ((hv_deriv r hr).const_mul c))
      (fun r hr => ?_) ?_ ?_
    · have hrew : (fun t => t * h' t) = fun t => t * g' t - c * (t * v' t) := by
        ext t; dsimp only [h']; ring
      rw [hrew]
      refine ((hrg'_deriv r hr).fun_sub ((hrv'_deriv r hr).const_mul c)).congr_deriv ?_
      rw [hβ2]; dsimp only [h]; ring
    · dsimp only [h, c]; rw [div_mul_cancel₀ _ hvr0_pos.ne', sub_self]
    · have hWr0 := hW_zero r₀ hr0_Ioo
      dsimp only [W] at hWr0
      dsimp only [h', c]
      have hmul : r₀ * v r₀ * (g' r₀ - g r₀ / v r₀ * v' r₀) = 0 := by
        field_simp [hvr0_pos.ne']; linarith
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hr0_Ioo.1.ne' hvr0_pos.ne')
  have hg_eq_cv : ∀ r ∈ Set.Icc (0 : ℝ) 1, g r = c * v r := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hr0
    · simp [hg0, v, q21]
    · rcases hr.2.eq_or_lt with rfl | hr1
      · have hlim1 := q100 zero_lt_one hg_cont
        have hlim2 : Tendsto (fun t => c * v t) (𝓝[<] (1 : ℝ)) (𝓝 (c * v 1)) :=
          (continuous_const.mul (q31.comp
            (continuous_const.mul continuous_id))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique (hlim1.congr' (by
          filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with t ht
          exact sub_eq_zero.mp (hh_zero t ht))) hlim2
      · exact sub_eq_zero.mp (hh_zero r ⟨hr0, hr1⟩)
  have hc_ne : c ≠ 0 := by
    intro hc0
    apply hu
    apply Lp.ext
    filter_upwards [hug, q75 (ae_restrict_mem measurableSet_Ioc),
      Lp.coeFn_zero ℝ 2 q67] with r hr1 hr2 h0
    rw [hr1, hg_eq_cv r ⟨hr2.1.le, hr2.2⟩, hc0, zero_mul, h0, Pi.zero_apply]
  have hJ1_β : besselJ1 β = 0 := by
    have h1 := hg_eq_cv 1 ⟨by norm_num, le_rfl⟩
    rw [hg1] at h1
    have hv1 : v 1 = 0 := (mul_eq_zero.mp h1.symm).resolve_left hc_ne
    simpa [v] using hv1
  have hβ_mem : β ∈ Set.range besselJ1Zero := by
    rw [q66]; exact ⟨hβpos, hJ1_β⟩
  rcases hβ_mem with ⟨n, hn⟩
  refine ⟨n, c, ?_⟩
  apply Lp.ext
  filter_upwards [hug,
    Lp.coeFn_smul c ((q70
      (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
      (fun r => besselJ1 (besselJ1Zero n * r))),
    (q70 (f := fun r => besselJ1 (besselJ1Zero n * r))
      (q31.comp (continuous_const.mul continuous_id)).continuousOn).coeFn_toLp,
    q75 (ae_restrict_mem measurableSet_Ioc)] with r hr1 hr2 hr3 hrI
  rw [hr1, hr2, Pi.smul_apply, smul_eq_mul, hr3, hg_eq_cv r ⟨hrI.1.le, hrI.2⟩]
  dsimp only [v]
  rw [← hn]

/-- Normalized System B eigenfunctions in `L²([0, 1], r dr)`. -/
private noncomputable def q111 (n : ℕ) : Lp ℝ 2 q67 :=
  (q70
    ((continuous_const.mul (q31.comp
      (continuous_const.mul continuous_id))).continuousOn)).toLp
    (fun r => Real.sqrt 2 / |besselJ0 (besselJ1Zero n)| * besselJ1 (besselJ1Zero n * r))

private lemma q112 (n : ℕ) :
    (q111 n : ℝ → ℝ) =ᵐ[q67]
      fun r => Real.sqrt 2 / |besselJ0 (besselJ1Zero n)| * besselJ1 (besselJ1Zero n * r) :=
  (q70
    ((continuous_const.mul (q31.comp
      (continuous_const.mul continuous_id))).continuousOn)).coeFn_toLp

private lemma q113 : Orthonormal ℝ q111 := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [q72]
  have hcongr : ∫ r in (0 : ℝ)..1, r * q111 m r * q111 n r =
      (Real.sqrt 2 / |besselJ0 (besselJ1Zero m)|) * (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) *
      ∫ r in (0 : ℝ)..1, r * besselJ1 (besselJ1Zero m * r) * besselJ1 (besselJ1Zero n * r) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q112 m))
    have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q112 n))
    filter_upwards [hae1, hae2] with r hr1 hr2 hmem
    rw [hr1 hmem, hr2 hmem]; ring
  rw [hcongr]
  by_cases hmn : m = n
  · subst hmn
    simp only [ite_true]
    have hsq : ∫ r in (0 : ℝ)..1, r * besselJ1 (besselJ1Zero m * r) * besselJ1 (besselJ1Zero m * r) =
        1 ^ 2 / 2 * besselJ0 (besselJ1Zero m * 1) ^ 2 := by
      have h := q47 (a := 1) (q61 m).ne'
        (by simpa using q62 m)
      simpa [sq, mul_assoc] using h
    rw [hsq, mul_one]
    have hne : besselJ0 (besselJ1Zero m) ≠ 0 :=
      q45 (q61 m).le (q62 m)
    have hne_abs : |besselJ0 (besselJ1Zero m)| ≠ 0 := abs_ne_zero.mpr hne
    field_simp [hne_abs]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]
    ring
  · simp only [hmn, ite_false]
    have hsq_ne : (besselJ1Zero m) ^ 2 ≠ (besselJ1Zero n) ^ 2 := by
      intro heq
      exact hmn (q63.injective (by nlinarith [q61 m, q61 n]))
    rw [q49 hsq_ne
      (by simpa using q62 m) (by simpa using q62 n), mul_zero]

/-- Complete Hilbert basis of System B eigenfunctions on `L²([0, 1], r dr)`. -/
private noncomputable def q114 : HilbertBasis ℕ ℝ (Lp ℝ 2 q67) :=
  HilbertBasis.mkOfOrthogonalEqBot q113 (by
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx_ne
    let V : Submodule ℝ (Lp ℝ 2 q67) := (Submodule.span ℝ (Set.range q111))ᗮ
    have hV_closed : IsClosed (V : Set (Lp ℝ 2 q67)) := Submodule.isClosed_orthogonal _
    have hT_vec : ∀ n, q93 (q111 n) = ((besselJ1Zero n) ^ 2)⁻¹ • q111 n := by
      intro n
      have hsmul : q111 n = (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) •
          (q70
            (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
            (fun r => besselJ1 (besselJ1Zero n * r)) := by
        apply Lp.ext
        filter_upwards [q112 n,
          Lp.coeFn_smul (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|)
            ((q70
              (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
              (fun r => besselJ1 (besselJ1Zero n * r))),
          (q70 (f := fun r => besselJ1 (besselJ1Zero n * r))
            (q31.comp (continuous_const.mul continuous_id)).continuousOn).coeFn_toLp]
          with r h1 h2 h3
        rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
      rw [hsmul, map_smul, q106 n, smul_comm]
    have hV_inv : ∀ y ∈ V, q93 y ∈ V := by
      intro y hy
      rw [Submodule.mem_orthogonal] at hy ⊢
      intro z hz
      refine Submodule.span_induction ?_ (by simp)
        (fun a b _ _ ha hb => by rw [inner_add_left, ha, hb, add_zero])
        (fun c a _ ha => by rw [inner_smul_left, ha, mul_zero]) hz
      rintro _ ⟨n, rfl⟩
      rw [← q95, hT_vec n, inner_smul_left,
        hy (q111 n) (Submodule.subset_span (Set.mem_range_self n)), mul_zero]
    have hTx_ne : q93 x ≠ 0 := fun h0 => hx_ne (q107 h0)
    obtain ⟨μ, v, hμ_ne, hvV, hv_ne, hTv⟩ := q97 q93
      q95 q96 V hV_closed hV_inv ⟨x, hx, hTx_ne⟩
    obtain ⟨n, c, hv_eq⟩ := q110 hv_ne hμ_ne hTv
    have hv_span : v ∈ Submodule.span ℝ (Set.range q111) := by
      have hne : besselJ0 (besselJ1Zero n) ≠ 0 :=
        q45 (q61 n).le (q62 n)
      have hcoef : v = (c * |besselJ0 (besselJ1Zero n)| / Real.sqrt 2) • q111 n := by
        rw [hv_eq]
        apply Lp.ext
        filter_upwards [
          Lp.coeFn_smul c ((q70
            (q31.comp (continuous_const.mul continuous_id)).continuousOn).toLp
            (fun r => besselJ1 (besselJ1Zero n * r))),
          (q70 (f := fun r => besselJ1 (besselJ1Zero n * r))
            (q31.comp (continuous_const.mul continuous_id)).continuousOn).coeFn_toLp,
          Lp.coeFn_smul (c * |besselJ0 (besselJ1Zero n)| / Real.sqrt 2) (q111 n),
          q112 n]
          with r h1 h2 h3 h4
        rw [h1, Pi.smul_apply, smul_eq_mul, h2, h3, Pi.smul_apply, smul_eq_mul, h4]
        have ha : |besselJ0 (besselJ1Zero n)| ≠ 0 := abs_ne_zero.mpr hne
        have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        field_simp [ha, hs]
      rw [hcoef]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self n))
    have hinner0 : inner ℝ v v = 0 := (Submodule.mem_orthogonal _ _).mp hvV v hv_span
    exact hv_ne (inner_self_eq_zero.mp hinner0))

/-- Normalized System A eigenfunctions in `L²([0, 1], r dr)`. -/
private noncomputable def q115 : ℕ → Lp ℝ 2 q67
  | 0 => (q70 continuousOn_const).toLp (fun _ => Real.sqrt 2)
  | n + 1 => (q70
      ((continuous_const.mul (q30.comp
        (continuous_const.mul continuous_id))).continuousOn)).toLp
      (fun r => Real.sqrt 2 / |besselJ0 (besselJ1Zero n)| * besselJ0 (besselJ1Zero n * r))

private lemma q116 :
    (q115 0 : ℝ → ℝ) =ᵐ[q67] fun _ => Real.sqrt 2 :=
  (q70 (continuousOn_const (c := Real.sqrt 2))).coeFn_toLp

private lemma q117 (n : ℕ) :
    (q115 (n + 1) : ℝ → ℝ) =ᵐ[q67]
      fun r => Real.sqrt 2 / |besselJ0 (besselJ1Zero n)| * besselJ0 (besselJ1Zero n * r) :=
  (q70
    ((continuous_const.mul (q30.comp
      (continuous_const.mul continuous_id))).continuousOn)).coeFn_toLp

private lemma q118 : Orthonormal ℝ q115 := by
  rw [orthonormal_iff_ite]
  intro m n
  rw [q72]
  cases m with
  | zero =>
    cases n with
    | zero =>
      simp only [ite_true]
      have hcongr : ∫ r in (0 : ℝ)..1, r * q115 0 r * q115 0 r =
          ∫ r in (0 : ℝ)..1, r * 2 := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q116)
        filter_upwards [hae] with r hr hmem
        rw [hr hmem]
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        calc r * Real.sqrt 2 * Real.sqrt 2 = r * (Real.sqrt 2 * Real.sqrt 2) := by ring
          _ = r * 2 := by rw [hsq]
      rw [hcongr, intervalIntegral.integral_mul_const]; simp
    | succ n =>
      simp only [Nat.zero_ne_add_one, ite_false]
      have hcongr : ∫ r in (0 : ℝ)..1, r * q115 0 r * q115 (n + 1) r =
          (Real.sqrt 2 * (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|)) *
          ∫ r in (0 : ℝ)..1, r * besselJ0 (0 * r) * besselJ0 (besselJ1Zero n * r) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q116)
        have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 n))
        filter_upwards [hae1, hae2] with r hr1 hr2 hmem
        rw [hr1 hmem, hr2 hmem, zero_mul, q20]; ring
      rw [hcongr, q48
        (by rw [zero_pow (by norm_num)]; exact (pow_ne_zero 2 (q61 n).ne').symm)
        (by simp [q21]) (by simpa using q62 n), mul_zero]
  | succ m =>
    cases n with
    | zero =>
      simp only [Nat.add_one_ne_zero, ite_false]
      have hcongr : ∫ r in (0 : ℝ)..1, r * q115 (m + 1) r * q115 0 r =
          ((Real.sqrt 2 / |besselJ0 (besselJ1Zero m)|) * Real.sqrt 2) *
          ∫ r in (0 : ℝ)..1, r * besselJ0 (besselJ1Zero m * r) * besselJ0 (0 * r) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 m))
        have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q116)
        filter_upwards [hae1, hae2] with r hr1 hr2 hmem
        rw [hr1 hmem, hr2 hmem, zero_mul, q20]; ring
      rw [hcongr, q48
        (by rw [zero_pow (by norm_num)]; exact pow_ne_zero 2 (q61 m).ne')
        (by simpa using q62 m) (by simp [q21]), mul_zero]
    | succ n =>
      have hcongr : ∫ r in (0 : ℝ)..1, r * q115 (m + 1) r * q115 (n + 1) r =
          (Real.sqrt 2 / |besselJ0 (besselJ1Zero m)|) * (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) *
          ∫ r in (0 : ℝ)..1, r * besselJ0 (besselJ1Zero m * r) * besselJ0 (besselJ1Zero n * r) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 m))
        have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 n))
        filter_upwards [hae1, hae2] with r hr1 hr2 hmem
        rw [hr1 hmem, hr2 hmem]; ring
      rw [hcongr]
      by_cases hmn : m = n
      · subst hmn
        simp only [ite_true]
        have hsq : ∫ r in (0 : ℝ)..1, r * besselJ0 (besselJ1Zero m * r) * besselJ0 (besselJ1Zero m * r) =
            1 ^ 2 / 2 * besselJ0 (besselJ1Zero m * 1) ^ 2 := by
          have h := q46 (a := 1) (by simpa using q62 m)
          simpa [sq, mul_assoc] using h
        rw [hsq, mul_one]
        have hne : besselJ0 (besselJ1Zero m) ≠ 0 :=
          q45 (q61 m).le (q62 m)
        have hne_abs : |besselJ0 (besselJ1Zero m)| ≠ 0 := abs_ne_zero.mpr hne
        field_simp [hne_abs]
        rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), sq_abs]; ring
      · have hne' : m + 1 ≠ n + 1 := by omega
        simp only [hne', ite_false]
        have hsq_ne : (besselJ1Zero m) ^ 2 ≠ (besselJ1Zero n) ^ 2 := by
          intro heq
          exact hmn (q63.injective (by nlinarith [q61 m, q61 n]))
        rw [q48 hsq_ne
          (by simpa using q62 m) (by simpa using q62 n), mul_zero]

/-- Complete Hilbert basis of System A eigenfunctions on `L²([0, 1], r dr)`. -/
private noncomputable def q119 : HilbertBasis ℕ ℝ (Lp ℝ 2 q67) :=
  HilbertBasis.mkOfOrthogonalEqBot q118 (by
    rw [Submodule.eq_bot_iff]
    intro h hh
    have horth : ∀ n, inner ℝ (q115 n) h = 0 := fun n =>
      (Submodule.mem_orthogonal _ _).mp hh (q115 n) (Submodule.subset_span (Set.mem_range_self n))
    have hint_rh : IntervalIntegrable (fun s => s * h s) volume 0 1 := by
      have h1 : Integrable (fun r => (h : ℝ → ℝ) r) q67 := (Lp.memLp h).integrable one_le_two
      have h2 : Integrable (fun r => (h : ℝ → ℝ) r * (ENNReal.ofReal r).toReal) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
        have h1' : Integrable (fun r => (h : ℝ → ℝ) r)
            ((volume.restrict (Set.Ioc (0 : ℝ) 1)).withDensity (fun r => ENNReal.ofReal r)) := by
          rw [← restrict_withDensity measurableSet_Ioc]; exact h1
        exact (integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp h1'
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact h2.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        simp [ENNReal.toReal_ofReal hr.1.le, mul_comm])
    let F : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, s * h s
    let H : ℝ → ℝ := fun r => if r ≤ 0 then 0 else F r / r
    have hF1 : F 1 = 0 := by
      have h0 := horth 0
      rw [q72] at h0
      have hcongr : ∫ r in (0 : ℝ)..1, r * q115 0 r * h r = Real.sqrt 2 * F 1 := by
        dsimp only [F]
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q116)
        filter_upwards [hae] with r hr hmem
        rw [hr hmem]; ring
      rw [hcongr] at h0
      exact (mul_eq_zero.mp h0).resolve_left (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hH_bd : ∀ r ∈ Set.Ioc (0 : ℝ) 1, |H r| ≤ ‖h‖ := by
      intro r hr
      simp only [H, not_le.mpr hr.1, ite_false]
      rw [abs_div, abs_of_pos hr.1, div_le_iff₀ hr.1]
      let ind : ℝ → ℝ := Set.indicator (Set.Ioc 0 r) (fun _ => 1)
      have hind_mem : MemLp ind 2 q67 := by
        refine q71 (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable (C := 1) ?_
        refine ae_of_all _ fun s => ?_
        by_cases hs : s ∈ Set.Ioc 0 r <;> simp [ind, hs]
      have hF_inner : F r = inner ℝ (hind_mem.toLp ind) h := by
        rw [q72, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        have hcongr : ∫ s in Set.Ioc (0 : ℝ) 1, s * (hind_mem.toLp ind s) * h s =
            ∫ s in Set.Ioc (0 : ℝ) 1, (Set.Ioc 0 r).indicator (fun s => s * h s) s := by
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hind_mem.coeFn_toLp)
          filter_upwards [hae] with s hs hmem
          rw [hs hmem]
          by_cases hsr : s ∈ Set.Ioc 0 r <;> simp [ind, hsr]
        rw [hcongr, setIntegral_indicator measurableSet_Ioc,
          Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hr.2),
          ← intervalIntegral.integral_of_le hr.1.le]
      have hind_norm : ‖hind_mem.toLp ind‖ ≤ r := by
        have hsq : ‖hind_mem.toLp ind‖ ^ 2 ≤ r ^ 2 := by
          rw [q73, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          have hcongr : ∫ s in Set.Ioc (0 : ℝ) 1, s * (hind_mem.toLp ind s) ^ 2 =
              ∫ s in Set.Ioc (0 : ℝ) 1, (Set.Ioc 0 r).indicator (fun s => s) s := by
            refine setIntegral_congr_ae measurableSet_Ioc ?_
            have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hind_mem.coeFn_toLp)
            filter_upwards [hae] with s hs hmem
            rw [hs hmem]
            by_cases hsr : s ∈ Set.Ioc 0 r <;> simp [ind, hsr]
          rw [hcongr, setIntegral_indicator measurableSet_Ioc,
            Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc_right hr.2),
            ← intervalIntegral.integral_of_le hr.1.le]
          simp; nlinarith [sq_nonneg r]
        nlinarith [norm_nonneg (hind_mem.toLp ind), hr.1]
      rw [hF_inner]
      calc |inner ℝ (hind_mem.toLp ind) h| ≤ ‖hind_mem.toLp ind‖ * ‖h‖ := abs_real_inner_le_norm _ _
        _ ≤ r * ‖h‖ := mul_le_mul_of_nonneg_right hind_norm (norm_nonneg h)
        _ = ‖h‖ * r := mul_comm _ _
    have hF_cont : ContinuousOn F (Set.Icc 0 1) := by
      have hint_uIcc : IntegrableOn (fun s => s * h s) (Set.uIcc 0 1) volume := by
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_rh
      have hc := intervalIntegral.continuousOn_primitive_interval hint_uIcc
      simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hc
    have hH_cont : ContinuousOn H (Set.Ioc 0 1) := by
      have h1 : ContinuousOn (fun r => F r / r) (Set.Ioc 0 1) :=
        (hF_cont.mono Set.Ioc_subset_Icc_self).div continuousOn_id (fun r hr => hr.1.ne')
      exact h1.congr (fun r hr => by simp [H, not_le.mpr hr.1])
    have hH_mem : MemLp H 2 q67 := by
      refine q71 ?_ (C := ‖h‖) ?_
      · exact q76.mpr (hH_cont.aestronglyMeasurable measurableSet_Ioc)
      · exact q75 (ae_restrict_of_forall_mem measurableSet_Ioc
          (fun r hr => by simpa [Real.norm_eq_abs] using hH_bd r hr))
    have hH_orth : ∀ n : ℕ, inner ℝ (q111 n) (hH_mem.toLp H) = 0 := by
      intro n
      let α := besselJ1Zero n
      have hαpos : 0 < α := q61 n
      rw [q72]
      have hcongr : ∫ r in (0 : ℝ)..1, r * q111 n r * (hH_mem.toLp H r) =
          (Real.sqrt 2 / |besselJ0 α|) * ∫ r in (0 : ℝ)..1, F r * besselJ1 (α * r) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q112 n))
        have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hH_mem.coeFn_toLp)
        filter_upwards [hae1, hae2] with r hr1 hr2 hmem
        rw [hr1 hmem, hr2 hmem]
        simp only [H, not_le.mpr hmem.1, ite_false]
        dsimp only [α]
        field_simp [hmem.1.ne']
      rw [hcongr]
      have hFub : ∫ r in (0 : ℝ)..1, F r * besselJ1 (α * r) =
          (1 / α) * (∫ s in (0 : ℝ)..1, s * h s * besselJ0 (α * s)) -
          (besselJ0 α / α) * F 1 := by
        let μI := volume.restrict (Set.Ioc (0 : ℝ) 1)
        let K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then p.2 * h p.2 * besselJ1 (α * p.1) else 0
        have hint_K : Integrable K (μI.prod μI) := by
          rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
            (q31.comp (continuous_const.mul continuous_id)).continuousOn with ⟨C1, hC1⟩
          have hsh_int : Integrable (fun s => |s * h s|) μI :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_rh).abs
          have hdom : Integrable (fun p : ℝ × ℝ => C1 * |p.2 * h p.2|) (μI.prod μI) :=
            (integrableOn_const (by simp) : Integrable (fun _ : ℝ => C1) μI).mul_prod hsh_int
          refine hdom.mono' ?_ ?_
          · have hmeas_sh : AEStronglyMeasurable (fun s => s * h s) μI :=
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_rh).aestronglyMeasurable
            have hmeas_J1 : AEStronglyMeasurable (fun r => besselJ1 (α * r)) μI :=
              (q31.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
            have hprod_m : AEStronglyMeasurable (fun p : ℝ × ℝ => p.2 * h p.2 * besselJ1 (α * p.1)) (μI.prod μI) :=
              hmeas_sh.comp_snd.mul hmeas_J1.comp_fst
            exact (hprod_m.indicator (measurableSet_le measurable_snd measurable_fst)).congr
              (ae_of_all _ fun p => by by_cases hp : p.2 ≤ p.1 <;> simp [K, hp])
          · have h1 : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
              Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
            filter_upwards [h1] with ⟨r, s⟩ hr
            dsimp only [K]
            split_ifs
            · rw [Real.norm_eq_abs, abs_mul]
              have hleC1 : |besselJ1 (α * r)| ≤ C1 := by simpa [Real.norm_eq_abs] using hC1 r ⟨hr.1.le, hr.2⟩
              calc |s * h s| * |besselJ1 (α * r)| ≤ |s * h s| * C1 :=
                    mul_le_mul_of_nonneg_left hleC1 (abs_nonneg _)
                _ = C1 * |s * h s| := mul_comm _ _
            · rw [norm_zero]
              have hC1nn : 0 ≤ C1 := le_trans (norm_nonneg _) (hC1 0 ⟨le_rfl, by norm_num⟩)
              positivity
        have hLHS : ∫ r in (0 : ℝ)..1, F r * besselJ1 (α * r) = ∫ r, (∫ s, K (r, s) ∂μI) ∂μI := by
          rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine setIntegral_congr_fun measurableSet_Ioc (fun r hr => ?_)
          dsimp only [F, K, μI]
          rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le hr.1.le]
          have h1 : ∫ s in Set.Ioc (0 : ℝ) 1, (if s ≤ r then s * h s * besselJ1 (α * r) else 0) =
              ∫ s in Set.Ioc (0 : ℝ) 1, (Set.Iic r).indicator (fun s => s * h s * besselJ1 (α * r)) s := rfl
          rw [h1, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hr.2]
        have hRHS : ∫ s, (∫ r, K (r, s) ∂μI) ∂μI =
            (1 / α) * (∫ s in (0 : ℝ)..1, s * h s * besselJ0 (α * s)) - (besselJ0 α / α) * F 1 := by
          have hinner_eval : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
              ∫ r, K (r, s) ∂μI = s * h s * ((besselJ0 (α * s) - besselJ0 α) / α) := by
            intro s hs
            dsimp only [K, μI]
            have h1 : ∫ r in Set.Ioc (0 : ℝ) 1, (if s ≤ r then s * h s * besselJ1 (α * r) else 0) =
                ∫ r in Set.Ioc (0 : ℝ) 1, (Set.Ici s).indicator (fun r => s * h s * besselJ1 (α * r)) r := rfl
            rw [h1, setIntegral_indicator measurableSet_Ici]
            have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici s = Set.Icc s 1 := by
              ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
              exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hs.1 h1, h2⟩, h1⟩⟩
            rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc,
              ← intervalIntegral.integral_of_le hs.2, intervalIntegral.integral_const_mul]
            congr 1
            have hd : ∀ r, HasDerivAt (fun t => -(besselJ0 (α * t) / α)) (besselJ1 (α * r)) r := fun r =>
              ((q37 α r).div_const α).neg.congr_deriv (by field_simp [hαpos.ne'])
            rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r)
              ((q31.comp (continuous_const.mul continuous_id)).intervalIntegrable s 1)]
            rw [mul_one]; ring
          have hset : ∫ s, (∫ r, K (r, s) ∂μI) ∂μI =
              ∫ s in (0 : ℝ)..1, s * h s * ((besselJ0 (α * s) - besselJ0 α) / α) := by
            rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
            exact setIntegral_congr_fun measurableSet_Ioc hinner_eval
          rw [hset]
          have hrew : (fun s => s * h s * ((besselJ0 (α * s) - besselJ0 α) / α)) =
              fun s => (1 / α) * (s * h s * besselJ0 (α * s)) - (besselJ0 α / α) * (s * h s) := by
            ext s; ring
          have hint1 : IntervalIntegrable (fun s => (1 / α) * (s * h s * besselJ0 (α * s))) volume 0 1 := by
            have hJ0_c : ContinuousOn (fun s => besselJ0 (α * s)) (Set.uIcc 0 1) :=
              (q30.comp (continuous_const.mul continuous_id)).continuousOn
            exact (hint_rh.mul_continuousOn hJ0_c).const_mul (1 / α)
          have hint2 : IntervalIntegrable (fun s => (besselJ0 α / α) * (s * h s)) volume 0 1 :=
            hint_rh.const_mul _
          rw [hrew, intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const_mul,
            intervalIntegral.integral_const_mul]
        rw [hLHS, integral_integral_swap (f := fun r s => K (r, s)) hint_K, hRHS]
      rw [hFub, hF1, mul_zero, sub_zero]
      have hn1 := horth (n + 1)
      rw [q72] at hn1
      have hcongr2 : ∫ s in (0 : ℝ)..1, s * q115 (n + 1) s * h s =
          (Real.sqrt 2 / |besselJ0 α|) * ∫ s in (0 : ℝ)..1, s * h s * besselJ0 (α * s) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 n))
        filter_upwards [hae] with s hs hmem
        rw [hs hmem]; ring
      rw [hcongr2] at hn1
      have hne_fac : Real.sqrt 2 / |besselJ0 α| ≠ 0 := div_ne_zero
        (Real.sqrt_pos.mpr (by norm_num)).ne'
        (abs_ne_zero.mpr (q45 hαpos.le (q62 n)))
      have hint_zero : ∫ s in (0 : ℝ)..1, s * h s * besselJ0 (α * s) = 0 :=
        (mul_eq_zero.mp hn1).resolve_left hne_fac
      rw [hint_zero, mul_zero, mul_zero]
    have hH_zero_Lp : hH_mem.toLp H = 0 := by
      have hrepr : ∀ n, q114.repr (hH_mem.toLp H) n = 0 := fun n => by
        rw [q114.repr_apply_apply]
        have hcoe : (q114 n : Lp ℝ 2 q67) = q111 n := by
          simp [q114]
        rw [hcoe, hH_orth n]
      exact q114.repr.injective (by ext n; simp [hrepr n])
    have hH_ae : ∀ᵐ r ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), H r = 0 := by
      have h1 : (hH_mem.toLp H : ℝ → ℝ) =ᵐ[q67] 0 := by
        rw [hH_zero_Lp]; exact Lp.coeFn_zero ℝ 2 q67
      exact q74 (hH_mem.coeFn_toLp.symm.trans h1)
    have hF_zero : ∀ r ∈ Set.Icc (0 : ℝ) 1, F r = 0 := by
      have hF_Ioo : ∀ r ∈ Set.Ioo (0 : ℝ) 1, F r = 0 := by
        intro r hr
        by_contra hne
        have hHr : H r ≠ 0 := by
          simp only [H, not_le.mpr hr.1, ite_false]; exact div_ne_zero hne hr.1.ne'
        have hcont_r : ContinuousAt H r := hH_cont.continuousAt (Ioc_mem_nhds hr.1 hr.2)
        have hev : ∀ᶠ t in 𝓝 r, H t ≠ 0 := hcont_r.eventually (isOpen_ne.mem_nhds hHr)
        rw [Metric.eventually_nhds_iff] at hev
        rcases hev with ⟨δ, hδpos, hδ⟩
        let ε := min (δ / 2) (min (r / 2) ((1 - r) / 2))
        have hεpos : 0 < ε := lt_min (by positivity) (lt_min (by linarith [hr.1]) (by linarith [hr.2]))
        have hsub : Set.Ioo (r - ε) (r + ε) ⊆ Set.Ioc 0 1 := fun t ht =>
          ⟨by linarith [ht.1, min_le_left (r / 2) ((1 - r) / 2), min_le_right (δ / 2) (min (r / 2) ((1 - r) / 2))],
           by linarith [ht.2, min_le_right (r / 2) ((1 - r) / 2), min_le_right (δ / 2) (min (r / 2) ((1 - r) / 2))]⟩
        have hvol_pos : 0 < volume (Set.Ioo (r - ε) (r + ε)) := by
          rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
        have hvol_zero : volume (Set.Ioo (r - ε) (r + ε)) = 0 := by
          have hae' := (ae_restrict_iff' measurableSet_Ioc).mp hH_ae
          have hsub_null : Set.Ioo (r - ε) (r + ε) ⊆ {t | ¬ (t ∈ Set.Ioc 0 1 → H t = 0)} := by
            intro t ht hcontr
            have hdist : dist t r < δ := by
              rw [Real.dist_eq, abs_sub_lt_iff]
              have : ε ≤ δ / 2 := min_le_left _ _
              constructor <;> linarith [ht.1, ht.2]
            exact hδ hdist (hcontr (hsub ht))
          exact measure_mono_null hsub_null hae'
        exact hvol_pos.ne' hvol_zero
      intro r hr
      rcases hr.1.eq_or_lt with rfl | hr0
      · simp [F]
      · rcases hr.2.eq_or_lt with rfl | hr1
        · exact hF1
        · exact hF_Ioo r ⟨hr0, hr1⟩
    have hsh_zero : ∀ᵐ r ∂volume, r ∈ Set.Ioo (0 : ℝ) 1 → r * h r = 0 := by
      have hloc : LocallyIntegrableOn (fun s => s * h s) (Set.Ioo (0 : ℝ) 1) volume :=
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_rh).mono_set
          Set.Ioo_subset_Ioc_self).locallyIntegrableOn
      refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun φ hφ_sm hφ_supp hφ_sub => ?_)
      have h1_notin : (1 : ℝ) ∉ tsupport φ := fun h => (hφ_sub h).2.ne rfl
      have hφ1 : φ 1 = 0 := (notMem_tsupport_iff_eventuallyEq.mp h1_notin).eq_of_nhds
      have hsupp_Ioc : ∫ s, φ s • (s * h s) = ∫ s in (0 : ℝ)..1, φ s * (s * h s) := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => ?_)).symm
        have hnot : s ∉ tsupport φ := fun h => hs (Set.Ioo_subset_Ioc_self (hφ_sub h))
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      rw [hsupp_Ioc]
      let μI := volume.restrict (Set.Ioc (0 : ℝ) 1)
      let K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then -(deriv φ p.1 * (p.2 * h p.2)) else 0
      have hint_K : Integrable K (μI.prod μI) := by
        rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          (hφ_sm.continuous_deriv (by simp)).continuousOn with ⟨C1, hC1⟩
        have hsh_int : Integrable (fun s => |s * h s|) μI :=
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_rh).abs
        have hdom : Integrable (fun p : ℝ × ℝ => C1 * |p.2 * h p.2|) (μI.prod μI) :=
          (integrableOn_const (by simp) : Integrable (fun _ : ℝ => C1) μI).mul_prod hsh_int
        refine hdom.mono' ?_ ?_
        · have hmeas_sh : AEStronglyMeasurable (fun s => s * h s) μI :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint_rh).aestronglyMeasurable
          have hmeas_d : AEStronglyMeasurable (deriv φ) μI :=
            (hφ_sm.continuous_deriv (by simp)).aestronglyMeasurable
          exact ((hmeas_d.comp_fst.mul hmeas_sh.comp_snd).neg).indicator
            (measurableSet_le measurable_snd measurable_fst) |>.congr (ae_of_all _ fun p => by
              by_cases hp : p.2 ≤ p.1 <;> simp [K, hp])
        · have h1 : ∀ᵐ p : ℝ × ℝ ∂(μI.prod μI), p.1 ∈ Set.Ioc (0 : ℝ) 1 :=
            Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
          filter_upwards [h1] with ⟨r, s⟩ hr
          dsimp only [K]; split_ifs
          · rw [Real.norm_eq_abs, abs_neg, abs_mul]
            exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC1 r ⟨hr.1.le, hr.2⟩) (abs_nonneg _)
          · rw [norm_zero]
            exact mul_nonneg (le_trans (norm_nonneg _) (hC1 0 ⟨le_rfl, by norm_num⟩)) (abs_nonneg _)
      have hLHS : ∫ s in (0 : ℝ)..1, φ s * (s * h s) = ∫ s, (∫ r, K (r, s) ∂μI) ∂μI := by
        rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
        dsimp only [K, μI]
        have h1 : ∫ r in Set.Ioc (0 : ℝ) 1, (if s ≤ r then -(deriv φ r * (s * h s)) else 0) =
            ∫ r in Set.Ioc (0 : ℝ) 1, (Set.Ici s).indicator (fun r => -(deriv φ r * (s * h s))) r := rfl
        rw [h1, setIntegral_indicator measurableSet_Ici]
        have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ici s = Set.Icc s 1 := by
          ext r; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ici, Set.mem_Icc]
          exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨h3, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨lt_of_lt_of_le hs.1 h1, h2⟩, h1⟩⟩
        rw [hinter, MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs.2,
          intervalIntegral.integral_neg, intervalIntegral.integral_mul_const]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => (hφ_sm.differentiable (by simp) r).hasDerivAt)
          ((hφ_sm.continuous_deriv (by simp)).intervalIntegrable s 1)
        rw [hftc, hφ1]; ring
      have hRHS : ∫ r, (∫ s, K (r, s) ∂μI) ∂μI = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero (fun r hr => ?_)
        dsimp only [K, μI]
        have h1 : ∫ s in Set.Ioc (0 : ℝ) 1, (if s ≤ r then -(deriv φ r * (s * h s)) else 0) =
            ∫ s in Set.Ioc (0 : ℝ) 1, (Set.Iic r).indicator (fun s => -(deriv φ r * (s * h s))) s := rfl
        rw [h1, setIntegral_indicator measurableSet_Iic, Set.Ioc_inter_Iic, min_eq_right hr.2,
          ← intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_neg,
          intervalIntegral.integral_const_mul]
        change -(deriv φ r * F r) = 0
        rw [hF_zero r ⟨hr.1.le, hr.2⟩, mul_zero, neg_zero]
      rw [hLHS, ← integral_integral_swap (f := fun r s => K (r, s)) hint_K, hRHS]
    apply Lp.ext
    have hsh_r : ∀ᵐ r ∂q67, r ∈ Set.Ioo (0 : ℝ) 1 → r * h r = 0 :=
      q75 (ae_restrict_of_ae hsh_zero)
    filter_upwards [hsh_r, q98, Lp.coeFn_zero ℝ 2 q67] with r hr1 hr2 h0
    rw [h0, Pi.zero_apply]
    exact (mul_eq_zero.mp (hr1 hr2)).resolve_left hr2.1.ne')

/-! ### Section 4: Spectral properties, System B & System A endpoint convergence, and I₀ benchmark -/

/-- General forced-endpoint iff: if every eigenfunction vanishes at `x₀`, the expansion at `x₀`
converges to `f(x₀)` if and only if `f(x₀) = 0`. -/
private lemma q120 (p q x₀ : ℝ) (w : ℝ → ℝ) (φ : ℕ → ℝ → ℝ)
    (f : ℝ → ℝ) (hφ : ∀ n : ℕ, φ n x₀ = 0) :
    HasSum (weightedTerm p q w φ f x₀) (f x₀) ↔ f x₀ = 0 := by
  have hzero : weightedTerm p q w φ f x₀ = fun _ => 0 := by
    ext n; simp [weightedTerm, hφ n]
  rw [hzero]
  constructor
  · intro h; exact h.unique hasSum_zero
  · intro hf0; rw [hf0]; exact hasSum_zero

private lemma q121 (a : ℝ) (r : ℝ) : besselAEigenfun a 0 r = 1 := by
  simp [besselAEigenfun, besselAEig, q20]

private lemma q122 (a : ℝ) (n : ℕ) (r : ℝ) :
    besselAEigenfun a (n + 1) r = besselJ0 (besselJ1Zero n / a * r) := rfl

private lemma q123 (a : ℝ) (n : ℕ) (r : ℝ) :
    besselBEigenfun a n r = besselJ1 (besselJ1Zero n / a * r) := rfl

private lemma q124 (a : ℝ) (ha : 0 < a) :
    (∀ n : ℕ, ∀ r : ℝ,
      deriv (fun t => t * deriv (besselAEigenfun a n) t) r +
        (besselAEig a n) ^ 2 * r * besselAEigenfun a n r = 0) ∧
    (∀ n : ℕ, deriv (besselAEigenfun a n) a = 0) ∧
    (∀ m n : ℕ, m ≠ n →
      ∫ r in (0 : ℝ)..a, r * besselAEigenfun a m r * besselAEigenfun a n r = 0) ∧
    (∀ n : ℕ, 0 < ∫ r in (0 : ℝ)..a, r * (besselAEigenfun a n r) ^ 2) ∧
    (∀ n : ℕ, ∀ r : ℝ, 0 < r →
      deriv (fun t => t * deriv (besselBEigenfun a n) t) r +
        ((besselBEig a n) ^ 2 * r - 1 / r) * besselBEigenfun a n r = 0) ∧
    (∀ n : ℕ, besselBEigenfun a n 0 = 0 ∧ besselBEigenfun a n a = 0) ∧
    (∀ m n : ℕ, m ≠ n →
      ∫ r in (0 : ℝ)..a, r * besselBEigenfun a m r * besselBEigenfun a n r = 0) ∧
    (∀ n : ℕ, 0 < ∫ r in (0 : ℝ)..a, r * (besselBEigenfun a n r) ^ 2) := by
  have hJ1_A : ∀ n : ℕ, besselJ1 (besselAEig a n * a) = 0 := by
    intro n; cases n with
    | zero => simp [besselAEig, q21]
    | succ k => simp [besselAEig, div_mul_cancel₀ _ ha.ne', q62]
  have hJ1_B : ∀ n : ℕ, besselJ1 (besselBEig a n * a) = 0 := fun n => by
    simp [besselBEig, div_mul_cancel₀ _ ha.ne', q62]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n r
    change deriv (fun t => t * deriv (fun s => besselJ0 (besselAEig a n * s)) t) r +
      (besselAEig a n) ^ 2 * r * besselJ0 (besselAEig a n * r) = 0
    exact q40 (besselAEig a n) r
  · intro n
    have hd := (q37 (besselAEig a n) a).deriv
    change deriv (fun r => besselJ0 (besselAEig a n * r)) a = 0
    rw [hd, hJ1_A n, mul_zero]
  · intro m n hmn
    have hsq_ne : (besselAEig a m) ^ 2 ≠ (besselAEig a n) ^ 2 := by
      intro heq
      cases m with
      | zero =>
        cases n with
        | zero => exact hmn rfl
        | succ k =>
          simp only [besselAEig, zero_pow two_ne_zero] at heq
          have hpos : 0 < besselJ1Zero k / a := div_pos (q61 k) ha
          exact hpos.ne' (sq_eq_zero_iff.mp heq.symm)
      | succ j =>
        cases n with
        | zero =>
          simp only [besselAEig, zero_pow two_ne_zero] at heq
          have hpos : 0 < besselJ1Zero j / a := div_pos (q61 j) ha
          exact hpos.ne' (sq_eq_zero_iff.mp heq)
        | succ k =>
          have hj : 0 < besselAEig a (j + 1) := div_pos (q61 j) ha
          have hk : 0 < besselAEig a (k + 1) := div_pos (q61 k) ha
          have heig : besselAEig a (j + 1) = besselAEig a (k + 1) := by nlinarith
          have hjk : besselJ1Zero j = besselJ1Zero k := by
            have := congrArg (· * a) heig
            simpa [besselAEig, div_mul_cancel₀ _ ha.ne'] using this
          exact hmn (congrArg Nat.succ (q63.injective hjk))
    exact q48 hsq_ne (hJ1_A m) (hJ1_A n)
  · intro n
    have hval := q46 (a := a) (α := besselAEig a n) (hJ1_A n)
    change 0 < ∫ r in (0 : ℝ)..a, r * besselJ0 (besselAEig a n * r) ^ 2
    rw [hval]
    have hnn : 0 ≤ besselAEig a n * a := by
      cases n with
      | zero => simp [besselAEig]
      | succ k => exact (mul_pos (div_pos (q61 k) ha) ha).le
    have hne : besselJ0 (besselAEig a n * a) ≠ 0 :=
      q45 hnn (hJ1_A n)
    have hsq_pos : 0 < besselJ0 (besselAEig a n * a) ^ 2 := sq_pos_of_ne_zero hne
    positivity
  · intro n r hr
    change deriv (fun t => t * deriv (fun s => besselJ1 (besselBEig a n * s)) t) r +
      ((besselBEig a n) ^ 2 * r - 1 / r) * besselJ1 (besselBEig a n * r) = 0
    exact q41 (β := besselBEig a n) hr
  · intro n
    refine ⟨by simp [besselBEigenfun, q21], ?_⟩
    simpa [besselBEigenfun] using hJ1_B n
  · intro m n hmn
    have hsq_ne : (besselBEig a m) ^ 2 ≠ (besselBEig a n) ^ 2 := by
      intro heq
      have hm : 0 < besselBEig a m := div_pos (q61 m) ha
      have hn : 0 < besselBEig a n := div_pos (q61 n) ha
      have heig : besselBEig a m = besselBEig a n := by nlinarith
      have hmn' : besselJ1Zero m = besselJ1Zero n := by
        have := congrArg (· * a) heig
        simpa [besselBEig, div_mul_cancel₀ _ ha.ne'] using this
      exact hmn (q63.injective hmn')
    exact q49 hsq_ne (hJ1_B m) (hJ1_B n)
  · intro n
    have hβne : besselBEig a n ≠ 0 := (div_pos (q61 n) ha).ne'
    have hval := q47 (a := a) hβne (hJ1_B n)
    change 0 < ∫ r in (0 : ℝ)..a, r * besselJ1 (besselBEig a n * r) ^ 2
    rw [hval]
    have hnn : 0 ≤ besselBEig a n * a := (mul_pos (div_pos (q61 n) ha) ha).le
    have hne : besselJ0 (besselBEig a n * a) ≠ 0 :=
      q45 hnn (hJ1_B n)
    have hsq_pos : 0 < besselJ0 (besselBEig a n * a) ^ 2 := sq_pos_of_ne_zero hne
    positivity

private lemma q125 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    (HasSum (besselBTerm a f 0) (f 0) ↔ f 0 = 0) ∧
    (HasSum (besselBTerm a f a) (f a) ↔ f a = 0) :=
  ⟨q120 0 a 0 (fun r => r) (besselBEigenfun a) f
      (fun n => by simp [besselBEigenfun, q21]),
   q120 0 a a (fun r => r) (besselBEigenfun a) f
      (fun n => by simp [besselBEigenfun, besselBEig, div_mul_cancel₀ _ ha.ne', q62])⟩

private lemma q126 (a : ℝ) (ha : 0 < a) :
    ¬ HasSum (besselBTerm a besselI0 0) (besselI0 0) ∧
    ¬ HasSum (besselBTerm a besselI0 a) (besselI0 a) := by
  have hiff := q125 a ha besselI0
  refine ⟨?_, ?_⟩
  · rw [hiff.1]; linarith [q35 0]
  · rw [hiff.2]; linarith [q35 a]

/-! ### Rescaling and explicit System A coefficient formulas -/

private lemma q127 {a : ℝ} (ha : 0 < a) (n : ℕ) (t : ℝ) :
    besselAEigenfun a n (a * t) = besselAEigenfun 1 n t := by
  cases n with
  | zero => simp [besselAEigenfun, besselAEig]
  | succ k =>
    simp only [besselAEigenfun, besselAEig, div_one]
    congr 1; field_simp [ha.ne']

private lemma q128 {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (n : ℕ) :
    besselACoeff a f n = besselACoeff 1 (fun t => f (a * t)) n := by
  unfold besselACoeff weightedCoeff
  have hnum : ∫ r in (0 : ℝ)..a, r * f r * besselAEigenfun a n r =
      a ^ 2 * ∫ t in (0 : ℝ)..1, t * f (a * t) * besselAEigenfun 1 n t := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun r => r * f r * besselAEigenfun a n r) (a := (0 : ℝ)) (b := 1) (c := a)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hrew : (fun t : ℝ => a * t * f (a * t) * besselAEigenfun a n (a * t)) =
        fun t => a * (t * f (a * t) * besselAEigenfun 1 n t) := by
      ext t; rw [q127 ha n t]; ring
    rw [hrew, intervalIntegral.integral_const_mul] at hcomp
    have h1 := hcomp ha.ne'
    have h2 : a * (a * ∫ t in (0 : ℝ)..1, t * f (a * t) * besselAEigenfun 1 n t) =
        a * (a⁻¹ * ∫ r in (0 : ℝ)..a, r * f r * besselAEigenfun a n r) := congrArg (a * ·) h1
    rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul] at h2
    linarith [show a * (a * ∫ t in (0 : ℝ)..1, t * f (a * t) * besselAEigenfun 1 n t) =
      a ^ 2 * ∫ t in (0 : ℝ)..1, t * f (a * t) * besselAEigenfun 1 n t by ring]
  have hden : ∫ r in (0 : ℝ)..a, r * (besselAEigenfun a n r) ^ 2 =
      a ^ 2 * ∫ t in (0 : ℝ)..1, t * (besselAEigenfun 1 n t) ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun r => r * (besselAEigenfun a n r) ^ 2) (a := (0 : ℝ)) (b := 1) (c := a)
    simp only [mul_zero, mul_one, smul_eq_mul] at hcomp
    have hrew : (fun t : ℝ => a * t * (besselAEigenfun a n (a * t)) ^ 2) =
        fun t => a * (t * (besselAEigenfun 1 n t) ^ 2) := by
      ext t; rw [q127 ha n t]; ring
    rw [hrew, intervalIntegral.integral_const_mul] at hcomp
    have h1 := hcomp ha.ne'
    have h2 : a * (a * ∫ t in (0 : ℝ)..1, t * (besselAEigenfun 1 n t) ^ 2) =
        a * (a⁻¹ * ∫ r in (0 : ℝ)..a, r * (besselAEigenfun a n r) ^ 2) := congrArg (a * ·) h1
    rw [← mul_assoc a a⁻¹, mul_inv_cancel₀ ha.ne', one_mul] at h2
    linarith [show a * (a * ∫ t in (0 : ℝ)..1, t * (besselAEigenfun 1 n t) ^ 2) =
      a ^ 2 * ∫ t in (0 : ℝ)..1, t * (besselAEigenfun 1 n t) ^ 2 by ring]
  rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]

private lemma q129 {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (n : ℕ) :
    besselATerm a f 0 n = besselATerm 1 (fun t => f (a * t)) 0 n := by
  simp only [besselATerm, weightedTerm]
  have h1 : besselAEigenfun a n 0 = besselAEigenfun 1 n 0 := by
    simpa [mul_zero] using q127 ha n 0
  rw [show weightedCoeff 0 a (fun r => r) (besselAEigenfun a) f n = besselACoeff a f n from rfl,
    show weightedCoeff 0 1 (fun r => r) (besselAEigenfun 1) (fun t => f (a * t)) n =
      besselACoeff 1 (fun t => f (a * t)) n from rfl,
    q128 ha f n, h1]

private lemma q130 {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (n : ℕ) :
    besselATerm a f a n = besselATerm 1 (fun t => f (a * t)) 1 n := by
  simp only [besselATerm, weightedTerm]
  have h1 : besselAEigenfun a n a = besselAEigenfun 1 n 1 := by
    simpa [mul_one] using q127 ha n 1
  rw [show weightedCoeff 0 a (fun r => r) (besselAEigenfun a) f n = besselACoeff a f n from rfl,
    show weightedCoeff 0 1 (fun r => r) (besselAEigenfun 1) (fun t => f (a * t)) n =
      besselACoeff 1 (fun t => f (a * t)) n from rfl,
    q128 ha f n, h1]

private lemma q131 (f : ℝ → ℝ) :
    besselACoeff 1 f 0 = 2 * ∫ r in (0 : ℝ)..1, r * f r := by
  unfold besselACoeff weightedCoeff
  simp only [q121, mul_one, one_pow]
  have hden : ∫ r in (0 : ℝ)..1, (r : ℝ) = 1 / 2 := by simp
  rw [hden]; ring

private lemma q132 (f : ℝ → ℝ) (n : ℕ) :
    besselACoeff 1 f (n + 1) =
      (2 / besselJ0 (besselJ1Zero n) ^ 2) *
        ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (besselJ1Zero n * r) := by
  unfold besselACoeff weightedCoeff
  simp only [q122, div_one]
  have hden : ∫ r in (0 : ℝ)..1, r * besselJ0 (besselJ1Zero n * r) ^ 2 =
      besselJ0 (besselJ1Zero n) ^ 2 / 2 := by
    have h := q46 (a := 1) (α := besselJ1Zero n) (by simpa using q62 n)
    simpa [mul_one, div_eq_inv_mul, mul_comm] using h
  rw [hden]; ring

private lemma q133 (f : ℝ → ℝ) (r : ℝ) :
    besselATerm 1 f r 0 = besselACoeff 1 f 0 := by
  simp [besselATerm, weightedTerm, besselACoeff, q121]

private lemma q134 (f : ℝ → ℝ) (n : ℕ) :
    besselATerm 1 f 0 n = besselACoeff 1 f n := by
  simp [besselATerm, weightedTerm, besselACoeff, besselAEigenfun, q20]

private lemma q135 (f : ℝ → ℝ) (n : ℕ) :
    besselATerm 1 f 1 (n + 1) = besselACoeff 1 f (n + 1) * besselJ0 (besselJ1Zero n) := by
  simp [besselATerm, weightedTerm, besselACoeff, besselAEigenfun, besselAEig]

private lemma q136 {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hg : ContinuousOn g (Set.Icc 0 1)) (r : ℝ) (n : ℕ) :
    besselATerm 1 (fun t => f t + g t) r n = besselATerm 1 f r n + besselATerm 1 g r n := by
  unfold besselATerm weightedTerm weightedCoeff
  have hint : ∀ h : ℝ → ℝ, ContinuousOn h (Set.Icc 0 1) →
      IntervalIntegrable (fun x => x * h x * besselAEigenfun 1 n x) volume 0 1 := fun h hh => by
    have hφ : Continuous (besselAEigenfun 1 n) :=
      q30.comp (continuous_const.mul continuous_id)
    exact ((continuousOn_id.mul hh).mul hφ.continuousOn).intervalIntegrable_of_Icc (by norm_num)
  have hrew : (fun x => x * (f x + g x) * besselAEigenfun 1 n x) =
      fun x => x * f x * besselAEigenfun 1 n x + x * g x * besselAEigenfun 1 n x := by
    ext x; ring
  rw [hrew, intervalIntegral.integral_add (hint f hf) (hint g hg)]
  ring

private lemma q137 (c : ℝ) (f : ℝ → ℝ) (r : ℝ) (n : ℕ) :
    besselATerm 1 (fun t => c * f t) r n = c * besselATerm 1 f r n := by
  unfold besselATerm weightedTerm weightedCoeff
  have hrew : (fun x => x * (c * f x) * besselAEigenfun 1 n x) =
      fun x => c * (x * f x * besselAEigenfun 1 n x) := by ext x; ring
  rw [hrew, intervalIntegral.integral_const_mul]
  ring

private lemma q138 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (b : HilbertBasis ℕ ℝ E) (x y : E) :
    Summable (fun n => |inner ℝ x (b n) * inner ℝ (b n) y|) := by
  have hx : Summable (fun n => inner ℝ x (b n) * inner ℝ (b n) x) := b.summable_inner_mul_inner x x
  have hy : Summable (fun n => inner ℝ y (b n) * inner ℝ (b n) y) := b.summable_inner_mul_inner y y
  have hdom : Summable (fun n => ((inner ℝ (b n) x) ^ 2 + (inner ℝ (b n) y) ^ 2) / 2) := by
    have hx' : Summable (fun n => (inner ℝ (b n) x) ^ 2) := by
      refine hx.congr (fun n => by rw [real_inner_comm x (b n), sq])
    have hy' : Summable (fun n => (inner ℝ (b n) y) ^ 2) := by
      refine hy.congr (fun n => by rw [real_inner_comm y (b n), sq])
    exact (hx'.add hy').div_const 2
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hdom
  rw [abs_mul, real_inner_comm x (b n)]
  nlinarith [sq_nonneg (|inner ℝ x (b n)| - |inner ℝ (b n) y|),
    sq_abs (inner ℝ x (b n)), sq_abs (inner ℝ (b n) y)]

private lemma q139 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    ContinuousOn f (Set.Icc 0 1) ∧
    ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (derivWithin f (Set.Icc 0 1) r) (Set.Icc 0 1) r) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (derivWithin f (Set.Icc 0 1) r) r) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hc0 : ContinuousOn f (Set.Icc 0 1) := hf.continuousOn
  have hc1 : ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) :=
    hf.continuousOn_derivWithin hu le_rfl
  have hd_within : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt f (derivWithin f (Set.Icc 0 1) r) (Set.Icc 0 1) r :=
    fun r hr => (hf.differentiableOn one_ne_zero r hr).hasDerivWithinAt
  have hd_open : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (derivWithin f (Set.Icc 0 1) r) r :=
    fun r hr => (hd_within r ⟨hr.1.le, hr.2.le⟩).hasDerivAt (Icc_mem_nhds hr.1 hr.2)
  exact ⟨hc0, hc1, hd_within, hd_open⟩

private lemma q140 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) :
    ContinuousOn f (Set.Icc 0 1) ∧
    ContinuousOn (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) ∧
    ContinuousOn (derivWithin (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1)) (Set.Icc 0 1) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt f (derivWithin f (Set.Icc 0 1) r) (Set.Icc 0 1) r) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt f (derivWithin f (Set.Icc 0 1) r) r) ∧
    (∀ r ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt (derivWithin f (Set.Icc 0 1))
      (derivWithin (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) r) (Set.Icc 0 1) r) ∧
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (derivWithin f (Set.Icc 0 1))
      (derivWithin (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) r) r) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  have hf1 : ContDiffOn ℝ 1 f (Set.Icc 0 1) := hf.of_le (by norm_num)
  have hf_succ : ContDiffOn ℝ ((1 : ℕ) + 1) f (Set.Icc 0 1) := hf.of_le (by norm_num)
  have hf'_c1 : ContDiffOn ℝ 1 (derivWithin f (Set.Icc 0 1)) (Set.Icc 0 1) := by
    simpa using ((contDiffOn_succ_iff_derivWithin hu).mp hf_succ).2.2
  obtain ⟨hc0, hc1, hdw1, hdo1⟩ := q139 hf1
  obtain ⟨_, hc2, hdw2, hdo2⟩ := q139 hf'_c1
  exact ⟨hc0, hc1, hc2, hdw1, hdo1, hdw2, hdo2⟩

/-! ### System A convergence at `r = a` for `f ∈ C¹([0, a])` -/

private lemma q141 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 1)) :
    Summable (fun n => |besselATerm 1 f 1 n|) ∧ HasSum (besselATerm 1 f 1) (f 1) := by
  obtain ⟨hf_cont, hf'_cont, _, hf_deriv⟩ := q139 hf
  let f' := derivWithin f (Set.Icc 0 1)
  let u : Lp ℝ 2 q67 := (q70 hf'_cont).toLp f'
  let v : Lp ℝ 2 q67 := (q70 continuousOn_id.neg).toLp (fun r => -r)
  have hu_coe : (u : ℝ → ℝ) =ᵐ[q67] f' := (q70 hf'_cont).coeFn_toLp
  have hv_coe : (v : ℝ → ℝ) =ᵐ[q67] fun r => -r :=
    (q70 (f := fun r : ℝ => -r) continuousOn_id.neg).coeFn_toLp
  have hinner_uv : inner ℝ u v = besselATerm 1 f 1 0 - f 1 := by
    rw [q72]
    have hcongr : ∫ r in (0 : ℝ)..1, r * u r * v r = -(∫ r in (0 : ℝ)..1, r ^ 2 * f' r) := by
      rw [← intervalIntegral.integral_neg,
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hu_coe)
      have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hv_coe)
      filter_upwards [hae1, hae2] with r hr1 hr2 hmem
      rw [hr1 hmem, hr2 hmem]; ring
    rw [hcongr, q133, q131]
    have hftc : ∫ r in (0 : ℝ)..1, (2 * r * f r + r ^ 2 * f' r) = f 1 := by
      have hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun t => t ^ 2 * f t) (2 * r * f r + r ^ 2 * f' r) r := fun r hr =>
        ((hasDerivAt_pow 2 r).fun_mul (hf_deriv r hr)).congr_deriv (by ring)
      have hcont : ContinuousOn (fun r => 2 * r * f r + r ^ 2 * f' r) (Set.Icc 0 1) :=
        ((continuousOn_const.mul continuousOn_id).mul hf_cont).add ((continuousOn_pow 2).mul hf'_cont)
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
        ((continuousOn_pow 2).mul hf_cont) hd (hcont.intervalIntegrable_of_Icc (by norm_num))
      simpa using h
    have hi1 : IntervalIntegrable (fun r => 2 * r * f r) volume 0 1 :=
      ((continuousOn_const.mul continuousOn_id).mul hf_cont).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun r => r ^ 2 * f' r) volume 0 1 :=
      ((continuousOn_pow 2).mul hf'_cont).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    have h2 : ∫ r in (0 : ℝ)..1, 2 * r * f r = 2 * ∫ r in (0 : ℝ)..1, r * f r := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
    linarith
  have hterm : ∀ n : ℕ, inner ℝ u (q114 n) * inner ℝ (q114 n) v =
      -(besselATerm 1 f 1 (n + 1)) := by
    intro n
    let α := besselJ1Zero n
    have hαpos : 0 < α := q61 n
    have hJ1α : besselJ1 α = 0 := q62 n
    have hJ0ne : besselJ0 α ≠ 0 := q45 hαpos.le hJ1α
    have hcoeB : (q114 n : Lp ℝ 2 q67) = q111 n := by simp [q114]
    rw [hcoeB]
    have hinner_u : inner ℝ u (q111 n) =
        (Real.sqrt 2 / |besselJ0 α|) * (-α * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (α * r)) := by
      rw [q72]
      have hcongr : ∫ r in (0 : ℝ)..1, r * u r * q111 n r =
          (Real.sqrt 2 / |besselJ0 α|) * ∫ r in (0 : ℝ)..1, r * besselJ1 (α * r) * f' r := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hu_coe)
        have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q112 n))
        filter_upwards [hae1, hae2] with r hr1 hr2 hmem
        rw [hr1 hmem, hr2 hmem]; dsimp only [α]; ring
      rw [hcongr]; congr 1
      have hftc : ∫ r in (0 : ℝ)..1, (α * r * besselJ0 (α * r) * f r + r * besselJ1 (α * r) * f' r) = 0 := by
        have hd : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
            HasDerivAt (fun t => t * besselJ1 (α * t) * f t)
              (α * r * besselJ0 (α * r) * f r + r * besselJ1 (α * r) * f' r) r := fun r hr =>
          ((q38 α r).fun_mul (hf_deriv r hr)).congr_deriv (by ring)
        have hJ0c : Continuous (fun r => besselJ0 (α * r)) :=
          q30.comp (continuous_const.mul continuous_id)
        have hJ1c : Continuous (fun r => besselJ1 (α * r)) :=
          q31.comp (continuous_const.mul continuous_id)
        have hcont : ContinuousOn (fun r => α * r * besselJ0 (α * r) * f r + r * besselJ1 (α * r) * f' r) (Set.Icc 0 1) :=
          (((continuousOn_const.mul continuousOn_id).mul hJ0c.continuousOn).mul hf_cont).add
            ((continuousOn_id.mul hJ1c.continuousOn).mul hf'_cont)
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
          ((continuousOn_id.mul hJ1c.continuousOn).mul hf_cont) hd
          (hcont.intervalIntegrable_of_Icc (by norm_num))
        simpa [hJ1α] using h
      have hJ0c : Continuous (fun r => besselJ0 (α * r)) :=
        q30.comp (continuous_const.mul continuous_id)
      have hJ1c : Continuous (fun r => besselJ1 (α * r)) :=
        q31.comp (continuous_const.mul continuous_id)
      have hi1 : IntervalIntegrable (fun r => α * r * besselJ0 (α * r) * f r) volume 0 1 :=
        (((continuousOn_const.mul continuousOn_id).mul hJ0c.continuousOn).mul hf_cont).intervalIntegrable_of_Icc (by norm_num)
      have hi2 : IntervalIntegrable (fun r => r * besselJ1 (α * r) * f' r) volume 0 1 :=
        ((continuousOn_id.mul hJ1c.continuousOn).mul hf'_cont).intervalIntegrable_of_Icc (by norm_num)
      rw [intervalIntegral.integral_add hi1 hi2] at hftc
      have hmul : ∫ r in (0 : ℝ)..1, α * r * besselJ0 (α * r) * f r =
          α * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (α * r) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
      linarith
    have hinner_v : inner ℝ (q111 n) v = (Real.sqrt 2 / |besselJ0 α|) * (besselJ0 α / α) := by
      rw [q72]
      have hcongr : ∫ r in (0 : ℝ)..1, r * q111 n r * v r =
          (Real.sqrt 2 / |besselJ0 α|) * ∫ r in (0 : ℝ)..1, -(r ^ 2 * besselJ1 (α * r)) := by
        rw [← intervalIntegral.integral_const_mul,
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
          intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q112 n))
        have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hv_coe)
        filter_upwards [hae1, hae2] with r hr1 hr2 hmem
        rw [hr1 hmem, hr2 hmem]; dsimp only [α]; ring
      rw [hcongr]; congr 1
      let P : ℝ → ℝ := fun t => t ^ 2 * besselJ0 (α * t) / α - 2 / α ^ 2 * (t * besselJ1 (α * t))
      have hd : ∀ r, HasDerivAt P (-(r ^ 2 * besselJ1 (α * r))) r := fun r => by
        have h1 := ((hasDerivAt_pow 2 r).fun_mul (q37 α r)).div_const α
        have h2 := (q38 α r).const_mul (2 / α ^ 2)
        refine (h1.fun_sub h2).congr_deriv ?_
        field_simp [hαpos.ne']; ring
      have hcont : Continuous (fun r => -(r ^ 2 * besselJ1 (α * r))) :=
        ((continuous_pow 2).mul (q31.comp (continuous_const.mul continuous_id))).neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (hcont.intervalIntegrable 0 1)
      simpa [P, hJ1α, q21] using hftc
    rw [hinner_u, hinner_v, q135, q132]
    have ha_ne : |besselJ0 α| ≠ 0 := abs_ne_zero.mpr hJ0ne
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq_abs : |besselJ0 α| ^ 2 = besselJ0 α ^ 2 := sq_abs _
    dsimp only [α]
    have hprod : (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) * (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) =
        2 / besselJ0 (besselJ1Zero n) ^ 2 := by
      rw [div_mul_div_comm, ← sq, ← sq, hsq2, hsq_abs]
    have h1 : (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)| *
          (-besselJ1Zero n * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (besselJ1Zero n * r))) *
        (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)| * (besselJ0 (besselJ1Zero n) / besselJ1Zero n)) =
        ((Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) * (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|)) *
          ((-besselJ1Zero n * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (besselJ1Zero n * r)) *
            (besselJ0 (besselJ1Zero n) / besselJ1Zero n)) := by ring
    rw [h1, hprod]
    dsimp only [α] at hαpos hJ0ne
    field_simp [hαpos.ne', hJ0ne]
  have hsum_neg : HasSum (fun n => -(besselATerm 1 f 1 (n + 1))) (besselATerm 1 f 1 0 - f 1) := by
    have h := q114.hasSum_inner_mul_inner u v
    rw [hinner_uv] at h
    exact h.congr_fun (fun n => (hterm n).symm)
  have hsum_tail : HasSum (fun n => besselATerm 1 f 1 (n + 1)) (f 1 - besselATerm 1 f 1 0) := by
    simpa using hsum_neg.neg
  have hsum_all : HasSum (besselATerm 1 f 1) (f 1) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hsum_tail
  have habs_tail : Summable (fun n => |besselATerm 1 f 1 (n + 1)|) := by
    have h := q138 q114 u v
    exact h.congr (fun n => by rw [hterm n, abs_neg])
  have habs_all : Summable (fun n => |besselATerm 1 f 1 n|) :=
    (summable_nat_add_iff 1).mp habs_tail
  exact ⟨habs_all, hsum_all⟩

private lemma q142 {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 a)) :
    Summable (fun n => |besselATerm a f a n|) ∧ HasSum (besselATerm a f a) (f a) := by
  let g : ℝ → ℝ := fun t => f (a * t)
  have hg : ContDiffOn ℝ 1 g (Set.Icc 0 1) := by
    have hmul : ContDiffOn ℝ 1 (fun t : ℝ => a * t) (Set.Icc 0 1) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have hmaps : Set.MapsTo (fun t : ℝ => a * t) (Set.Icc 0 1) (Set.Icc 0 a) := fun t ht =>
      ⟨mul_nonneg ha.le ht.1, by nlinarith [ht.2]⟩
    exact hf.comp hmul hmaps
  obtain ⟨habs, hsum⟩ := q141 hg
  have hfeq : besselATerm a f a = besselATerm 1 g 1 := funext (q130 ha f)
  rw [hfeq]
  exact ⟨habs, by simpa [g] using hsum⟩

/-! ### System A convergence at `r = 0` for `f ∈ C²([0, a])` -/

private lemma q143 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    |Real.log r| ≤ 4 / Real.sqrt (Real.sqrt r) := by
  let u := Real.sqrt (Real.sqrt r)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr0)
  have hu4 : u ^ 4 = r := by
    have h1 : u ^ 2 = Real.sqrt r := Real.sq_sqrt (Real.sqrt_nonneg r)
    have h2 : (Real.sqrt r) ^ 2 = r := Real.sq_sqrt hr0.le
    calc u ^ 4 = (u ^ 2) ^ 2 := by ring
      _ = (Real.sqrt r) ^ 2 := by rw [h1]
      _ = r := h2
  have hlog_neg : Real.log r ≤ 0 := Real.log_nonpos hr0.le hr1
  rw [abs_of_nonpos hlog_neg]
  have hlog_inv : -Real.log r = 4 * Real.log (u⁻¹) := by
    rw [← Real.log_inv, ← hu4, ← inv_pow, Real.log_pow]; ring
  rw [hlog_inv]
  have h1 : Real.log (u⁻¹) ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
  rw [div_eq_mul_inv]
  linarith

private lemma q144 {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    r * (Real.log r) ^ 2 ≤ 16 := by
  have h1 := q143 hr0 hr1
  have h2 : (Real.log r) ^ 2 ≤ 16 / Real.sqrt r := by
    have hsq := mul_self_le_mul_self (abs_nonneg _) h1
    rw [← sq, sq_abs] at hsq
    have hden : Real.sqrt (Real.sqrt r) ^ 2 = Real.sqrt r := Real.sq_sqrt (Real.sqrt_nonneg r)
    calc (Real.log r) ^ 2 ≤ (4 / Real.sqrt (Real.sqrt r)) * (4 / Real.sqrt (Real.sqrt r)) := hsq
      _ = 16 / Real.sqrt (Real.sqrt r) ^ 2 := by ring
      _ = 16 / Real.sqrt r := by rw [hden]
  have hr_sqrt : r / Real.sqrt r = Real.sqrt r := by
    have hpos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr0
    rw [div_eq_iff hpos.ne', Real.mul_self_sqrt hr0.le]
  have hsqrt_le : Real.sqrt r ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr1
  calc r * (Real.log r) ^ 2 ≤ r * (16 / Real.sqrt r) := mul_le_mul_of_nonneg_left h2 hr0.le
    _ = 16 * (r / Real.sqrt r) := by ring
    _ = 16 * Real.sqrt r := by rw [hr_sqrt]
    _ ≤ 16 := by linarith

private lemma q145 :
    Tendsto (fun r : ℝ => r * Real.log r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun r : ℝ => 4 * Real.sqrt r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : Continuous (fun r : ℝ => 4 * Real.sqrt r) := continuous_const.mul Real.continuous_sqrt
    have h := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa using h
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ hdom
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hr.1]
  have hlog := q143 hr.1 hr.2.le
  have hle1 : Real.sqrt (Real.sqrt r) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr.2.le)
  have hu_pos : 0 < Real.sqrt (Real.sqrt r) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hr.1)
  have hr_eq : r / Real.sqrt (Real.sqrt r) = Real.sqrt r * Real.sqrt (Real.sqrt r) := by
    have h1 : Real.sqrt (Real.sqrt r) ^ 2 = Real.sqrt r := Real.sq_sqrt (Real.sqrt_nonneg r)
    have h2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.1.le
    rw [div_eq_iff hu_pos.ne']
    exact (calc Real.sqrt r * Real.sqrt (Real.sqrt r) * Real.sqrt (Real.sqrt r)
        = Real.sqrt r * Real.sqrt (Real.sqrt r) ^ 2 := by ring
      _ = Real.sqrt r ^ 2 := by rw [h1, sq]
      _ = r := h2).symm
  calc r * |Real.log r| ≤ r * (4 / Real.sqrt (Real.sqrt r)) := mul_le_mul_of_nonneg_left hlog hr.1.le
    _ = 4 * (r / Real.sqrt (Real.sqrt r)) := by ring
    _ = 4 * (Real.sqrt r * Real.sqrt (Real.sqrt r)) := by rw [hr_eq]
    _ ≤ 4 * (Real.sqrt r * 1) := by
        apply mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle1 (Real.sqrt_nonneg r)) (by norm_num)
    _ = 4 * Real.sqrt r := by ring

private noncomputable def q146 (r : ℝ) : ℝ := Real.log r - r ^ 2 / 2 + 3 / 4

private lemma q147 : MemLp q146 2 q67 := by
  have hm : Measurable q146 :=
    (Real.measurable_log.sub ((measurable_id.pow_const 2).div_const 2)).add measurable_const
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hbd : ∫⁻ r, ‖q146 r‖ₑ ^ (2 : ℝ) ∂q67 ≤ ENNReal.ofReal 34 := by
    unfold q67
    rw [restrict_withDensity measurableSet_Ioc,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (hm.enorm.pow_const 2)]
    calc ∫⁻ r in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal r * ‖q146 r‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal 34 := by
          refine lintegral_mono_ae ?_
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_
          have hsq : r * (q146 r) ^ 2 ≤ 34 := by
            have h1 := q144 hr.1 hr.2
            have h2 : (-r ^ 2 / 2 + 3 / 4) ^ 2 ≤ 1 := by
              have : 0 ≤ r ^ 2 ∧ r ^ 2 ≤ 1 := ⟨sq_nonneg r, by nlinarith [hr.1, hr.2]⟩
              nlinarith
            have h3 : (q146 r) ^ 2 ≤ 2 * (Real.log r) ^ 2 + 2 * (-r ^ 2 / 2 + 3 / 4) ^ 2 := by
              have : q146 r = Real.log r + (-r ^ 2 / 2 + 3 / 4) := by dsimp [q146]; ring
              rw [this]; nlinarith [sq_nonneg (Real.log r - (-r ^ 2 / 2 + 3 / 4))]
            nlinarith [hr.1, hr.2]
          have hpow : ‖q146 r‖ₑ ^ (2 : ℝ) = ENNReal.ofReal ((q146 r) ^ 2) := by
            rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, sq, ← ENNReal.ofReal_mul (abs_nonneg _),
              ← sq, sq_abs]
          rw [hpow, ← ENNReal.ofReal_mul hr.1.le]
          exact ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal 34 * volume (Set.Ioc (0 : ℝ) 1) := setLIntegral_const _ _
      _ = ENNReal.ofReal 34 := by rw [Real.volume_Ioc]; norm_num
  exact lt_of_le_of_lt (ENNReal.rpow_le_rpow hbd (by norm_num))
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)

private lemma q148 :
    inner ℝ (q115 0) (q147.toLp q146) = 0 := by
  rw [q72]
  have hcongr : ∫ r in (0 : ℝ)..1, r * q115 0 r * (q147.toLp q146 r) =
      Real.sqrt 2 * ∫ r in (0 : ℝ)..1, r * q146 r := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q116)
    have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q147.coeFn_toLp)
    filter_upwards [hae1, hae2] with r hr1 hr2 hmem
    rw [hr1 hmem, hr2 hmem]; ring
  rw [hcongr]
  have hint_zero : ∫ r in (0 : ℝ)..1, r * q146 r = 0 := by
    have hcont_rG : ContinuousOn (fun r => r * q146 r) (Set.Icc 0 1) := by
      have hpos : ContinuousOn (fun r => r * q146 r) (Set.Ioi 0) :=
        continuousOn_id.mul (((Real.continuousOn_log.mono (fun r hr => (Set.mem_Ioi.mp hr).ne')).sub
          ((continuousOn_pow 2).div_const 2)).add continuousOn_const)
      intro r hr
      rcases hr.1.eq_or_lt with rfl | hrpos
      · have hlim : Tendsto (fun t => t * q146 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h1 := q145
          have h2 : Tendsto (fun t : ℝ => t * (-t ^ 2 / 2 + 3 / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ => t * (-t ^ 2 / 2 + 3 / 4)) := by fun_prop
            simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          have hsum : Tendsto (fun t => t * Real.log t + t * (-t ^ 2 / 2 + 3 / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa using h1.add h2
          refine hsum.congr (fun t => by dsimp [q146]; ring)
        rw [ContinuousWithinAt]
        simp only [zero_mul]
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
        intro ε hε
        rcases hlim ε hε with ⟨δ, hδ, h⟩
        refine ⟨δ, hδ, fun t ht htd => ?_⟩
        rcases ht.1.eq_or_lt with rfl | htpos
        · simpa using hε
        · exact h htpos htd
      · exact (hpos.continuousAt (Ioi_mem_nhds hrpos)).continuousWithinAt
    let P : ℝ → ℝ := fun r => r ^ 2 / 2 * Real.log r + r ^ 2 / 8 - r ^ 4 / 8
    have hP_deriv : ∀ r : ℝ, 0 < r → HasDerivAt P (r * q146 r) r := fun r hr => by
      have h1 := ((hasDerivAt_pow 2 r).div_const 2).fun_mul (Real.hasDerivAt_log hr.ne')
      have h2 := (hasDerivAt_pow 2 r).div_const 8
      have h3 := (hasDerivAt_pow 4 r).div_const 8
      refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
      dsimp only [q146]; field_simp [hr.ne']; ring
    have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ r in ε..1, r * q146 r = -P ε := by
      intro ε hε
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
        (fun r hr => (hP_deriv r (lt_of_lt_of_le hε.1 hr.1)).continuousAt.continuousWithinAt)
        (fun r hr => hP_deriv r (lt_trans hε.1 hr.1))
        ((hcont_rG.mono (Set.Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le)
      have hP1 : P 1 = 0 := by simp [P]
      rw [hP1, zero_sub] at h; exact h
    have hlim_int := q101 zero_lt_one hcont_rG
    have hlim_P : Tendsto (fun ε => -P ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ => ε / 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((continuous_id.div_const 2).continuousAt (x := 0)).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have h1 : Tendsto (fun ε => (ε / 2) * (ε * Real.log ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hid.mul q145
      have h2 : Tendsto (fun ε : ℝ => ε ^ 2 / 8 - ε ^ 4 / 8) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ => ε ^ 2 / 8 - ε ^ 4 / 8) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hP : Tendsto P (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (h1.add h2).congr (fun ε => by dsimp [P]; ring)
      simpa using hP.neg
    exact tendsto_nhds_unique (hlim_int.congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hFTC ε hε)) hlim_P
  rw [hint_zero, mul_zero]

private lemma q149 (n : ℕ) :
    inner ℝ (q115 (n + 1)) (q147.toLp q146) =
      (Real.sqrt 2 / |besselJ0 (besselJ1Zero n)|) * (-(1 / (besselJ1Zero n) ^ 2)) := by
  let α := besselJ1Zero n
  have hαpos : 0 < α := q61 n
  have hJ1α : besselJ1 α = 0 := q62 n
  rw [q72]
  have hcongr : ∫ r in (0 : ℝ)..1, r * q115 (n + 1) r * (q147.toLp q146 r) =
      (Real.sqrt 2 / |besselJ0 α|) * ∫ r in (0 : ℝ)..1, r * q146 r * besselJ0 (α * r) := by
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 n))
    have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 q147.coeFn_toLp)
    filter_upwards [hae1, hae2] with r hr1 hr2 hmem
    rw [hr1 hmem, hr2 hmem]; dsimp only [α]; ring
  rw [hcongr]; congr 1
  have hcont_rG : ContinuousOn (fun r => r * q146 r) (Set.Icc 0 1) := by
    have hpos : ContinuousOn (fun r => r * q146 r) (Set.Ioi 0) :=
      continuousOn_id.mul (((Real.continuousOn_log.mono (fun r hr => (Set.mem_Ioi.mp hr).ne')).sub
        ((continuousOn_pow 2).div_const 2)).add continuousOn_const)
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hrpos
    · have hlim : Tendsto (fun t => t * q146 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h1 := q145
        have h2 : Tendsto (fun t : ℝ => t * (-t ^ 2 / 2 + 3 / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => t * (-t ^ 2 / 2 + 3 / 4)) := by fun_prop
          simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        have hsum : Tendsto (fun t => t * Real.log t + t * (-t ^ 2 / 2 + 3 / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using h1.add h2
        refine hsum.congr (fun t => by dsimp [q146]; ring)
      rw [ContinuousWithinAt]; simp only [zero_mul]
      rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
      intro ε hε; rcases hlim ε hε with ⟨δ, hδ, h⟩
      refine ⟨δ, hδ, fun t ht htd => ?_⟩
      rcases ht.1.eq_or_lt with rfl | htpos
      · simpa using hε
      · exact h htpos htd
    · exact (hpos.continuousAt (Ioi_mem_nhds hrpos)).continuousWithinAt
  have hcont_all : ContinuousOn (fun r => r * q146 r * besselJ0 (α * r)) (Set.Icc 0 1) :=
    hcont_rG.mul (q30.comp (continuous_const.mul continuous_id)).continuousOn
  let F : ℝ → ℝ := fun r =>
    (1 / α) * (r * besselJ1 (α * r)) * q146 r +
    (1 / α ^ 2) * besselJ0 (α * r) * (1 - r ^ 2) +
    (2 / α ^ 3) * (r * besselJ1 (α * r))
  have hF_deriv : ∀ r : ℝ, 0 < r → HasDerivAt F (r * q146 r * besselJ0 (α * r)) r := fun r hr => by
    have hG : HasDerivAt q146 (1 / r - r) r := by
      have h1 := Real.hasDerivAt_log hr.ne'
      have h2 := (hasDerivAt_pow 2 r).div_const 2
      exact ((h1.fun_sub h2).add_const (3 / 4)).congr_deriv (by rw [one_div]; ring)
    have h1 := ((q38 α r).const_mul (1 / α)).fun_mul hG
    have h2 := ((q37 α r).const_mul (1 / α ^ 2)).fun_mul
      ((hasDerivAt_pow 2 r).const_sub 1)
    have h3 := (q38 α r).const_mul (2 / α ^ 3)
    refine ((h1.fun_add h2).fun_add h3).congr_deriv ?_
    field_simp [hαpos.ne', hr.ne']; ring
  have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ r in ε..1, r * q146 r * besselJ0 (α * r) = -F ε := by
    intro ε hε
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
      (fun r hr => (hF_deriv r (lt_of_lt_of_le hε.1 hr.1)).continuousAt.continuousWithinAt)
      (fun r hr => hF_deriv r (lt_trans hε.1 hr.1))
      ((hcont_all.mono (Set.Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le)
    have hF1 : F 1 = 0 := by simp [F, hJ1α]
    rw [hF1, zero_sub] at h; exact h
  have hlim_int := q101 zero_lt_one hcont_all
  have hlim_F : Tendsto (fun ε => -F ε) (𝓝[>] (0 : ℝ)) (𝓝 (-(1 / α ^ 2))) := by
    have hrG : Tendsto (fun ε => ε * q146 ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using q99 zero_lt_one hcont_rG
    have hJ1 : Tendsto (fun ε => besselJ1 (α * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε => besselJ1 (α * ε)) :=
        q31.comp (continuous_const.mul continuous_id)
      simpa [q21] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h1 : Tendsto (fun ε => (1 / α) * (ε * q146 ε) * besselJ1 (α * ε)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa using (hrG.const_mul (1 / α)).mul hJ1
    have h2 : Tendsto (fun ε => (1 / α ^ 2) * besselJ0 (α * ε) * (1 - ε ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 / α ^ 2)) := by
      have hc : Continuous (fun ε => (1 / α ^ 2) * besselJ0 (α * ε) * (1 - ε ^ 2)) :=
        (continuous_const.mul (q30.comp (continuous_const.mul continuous_id))).mul
          (continuous_const.sub (continuous_pow 2))
      simpa [q20] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have h3 : Tendsto (fun ε => (2 / α ^ 3) * (ε * besselJ1 (α * ε))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hc : Continuous (fun ε => (2 / α ^ 3) * (ε * besselJ1 (α * ε))) :=
        continuous_const.mul (continuous_id.mul (q31.comp (continuous_const.mul continuous_id)))
      simpa [q21] using (hc.continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    have hFlim : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (1 / α ^ 2)) := by
      have htot : Tendsto (fun ε => (1 / α) * (ε * q146 ε) * besselJ1 (α * ε) +
          (1 / α ^ 2) * besselJ0 (α * ε) * (1 - ε ^ 2) +
          (2 / α ^ 3) * (ε * besselJ1 (α * ε))) (𝓝[>] (0 : ℝ)) (𝓝 (1 / α ^ 2)) := by
        simpa using (h1.add h2).add h3
      exact htot.congr (fun ε => by dsimp [F]; ring)
    exact hFlim.neg
  exact tendsto_nhds_unique (hlim_int.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hFTC ε hε)) hlim_F

/-- Case 1 at `r = 0`: `f ∈ C²([0, 1])` with `f'(0) = 0` and `f'(1) = 0`. -/
private lemma q150 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1))
    (hf'0 : derivWithin f (Set.Icc 0 1) 0 = 0)
    (hf'1 : derivWithin f (Set.Icc 0 1) 1 = 0) :
    Summable (fun n => |besselATerm 1 f 0 n|) ∧ HasSum (besselATerm 1 f 0) (f 0) := by
  obtain ⟨hf_cont, hf'_cont, hf''_cont, _, hf_deriv, hf'_dw, hf'_deriv⟩ := q140 hf
  let f' := derivWithin f (Set.Icc 0 1)
  let f'' := derivWithin f' (Set.Icc 0 1)
  let h₀ : ℝ → ℝ := fun r => if r = 0 then 2 * f'' 0 else f'' r + f' r / r
  have hh0_cont : ContinuousOn h₀ (Set.Icc 0 1) := by
    have hpos : ContinuousOn h₀ (Set.Ioc 0 1) := by
      have h1 : ContinuousOn (fun r => f'' r + f' r / r) (Set.Ioc 0 1) :=
        (hf''_cont.mono Set.Ioc_subset_Icc_self).add
          ((hf'_cont.mono Set.Ioc_subset_Icc_self).div continuousOn_id (fun r hr => hr.1.ne'))
      exact h1.congr (fun r hr => by simp [h₀, hr.1.ne'])
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hrpos
    · have hslope : Tendsto (slope f' 0) (𝓝[Set.Icc (0 : ℝ) 1 \ {0}] 0) (𝓝 (f'' 0)) :=
        hasDerivWithinAt_iff_tendsto_slope.mp (hf'_dw 0 ⟨le_rfl, zero_le_one⟩)
      have hdiv : Tendsto (fun t => if t = 0 then f'' 0 else f' t / t)
          (𝓝[Set.Icc (0 : ℝ) 1] 0) (𝓝 (f'' 0)) := by
        rw [Metric.tendsto_nhdsWithin_nhds] at hslope ⊢
        intro ε hε
        rcases hslope ε hε with ⟨δ, hδ, h⟩
        refine ⟨δ, hδ, fun t ht htd => ?_⟩
        by_cases ht0 : t = 0
        · simpa [ht0] using hε
        · have hmem : t ∈ Set.Icc (0 : ℝ) 1 \ {0} := ⟨ht, ht0⟩
          have hs := h hmem htd
          have hseq : slope f' 0 t = f' t / t := by
            simp [slope_def_field, f', hf'0]
          simpa [ht0, hseq] using hs
      have hadd := (hf''_cont 0 ⟨le_rfl, zero_le_one⟩).tendsto.add hdiv
      have hfeq : (fun t => f'' t + (if t = 0 then f'' 0 else f' t / t)) = h₀ := by
        ext t; by_cases ht0 : t = 0 <;> simp [h₀, ht0]; ring
      rw [ContinuousWithinAt, show h₀ 0 = f'' 0 + f'' 0 by simp [h₀]; ring, ← hfeq]
      exact hadd
    · exact (hpos r ⟨hrpos, hr.2⟩).mono_of_mem_nhdsWithin (by
        rw [mem_nhdsWithin]
        exact ⟨Set.Ioi 0, isOpen_Ioi, hrpos, fun t ⟨ht1, ht2⟩ => ⟨ht1, ht2.2⟩⟩)
  let hVec : Lp ℝ 2 q67 := (q70 hh0_cont).toLp h₀
  let gVec : Lp ℝ 2 q67 := q147.toLp q146
  have hh_coe : (hVec : ℝ → ℝ) =ᵐ[q67] h₀ := (q70 hh0_cont).coeFn_toLp
  have hg_coe : (gVec : ℝ → ℝ) =ᵐ[q67] q146 := q147.coeFn_toLp
  have hrf'_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t => t * f' t) (r * h₀ r) r := fun r hr => by
    have h1 := (hasDerivAt_id r).fun_mul (hf'_deriv r hr)
    refine h1.congr_deriv ?_
    simp only [h₀, hr.1.ne', ite_false, id]
    field_simp [hr.1.ne']; ring
  have hinner_hg : inner ℝ hVec gVec = f 0 - besselATerm 1 f 0 0 := by
    rw [q72]
    have hcongr : ∫ r in (0 : ℝ)..1, r * hVec r * gVec r = ∫ r in (0 : ℝ)..1, r * h₀ r * q146 r := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
        intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine setIntegral_congr_ae measurableSet_Ioc ?_
      have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hh_coe)
      have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hg_coe)
      filter_upwards [hae1, hae2] with r hr1 hr2 hmem
      rw [hr1 hmem, hr2 hmem]
    rw [hcongr, q134, q131]
    have hcont_rG : ContinuousOn (fun r => r * q146 r) (Set.Icc 0 1) := by
      have hpos : ContinuousOn (fun r => r * q146 r) (Set.Ioi 0) :=
        continuousOn_id.mul (((Real.continuousOn_log.mono (fun r hr => (Set.mem_Ioi.mp hr).ne')).sub
          ((continuousOn_pow 2).div_const 2)).add continuousOn_const)
      intro r hr
      rcases hr.1.eq_or_lt with rfl | hrpos
      · have hlim : Tendsto (fun t => t * q146 t) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have h1 := q145
          have h2 : Tendsto (fun t : ℝ => t * (-t ^ 2 / 2 + 3 / 4)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            have hc : Continuous (fun t : ℝ => t * (-t ^ 2 / 2 + 3 / 4)) := by fun_prop
            simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
          exact (by simpa using h1.add h2 : Tendsto (fun t => t * Real.log t + t * (-t ^ 2 / 2 + 3 / 4))
            (𝓝[>] (0 : ℝ)) (𝓝 0)).congr (fun t => by dsimp [q146]; ring)
        rw [ContinuousWithinAt]; simp only [zero_mul]
        rw [Metric.tendsto_nhdsWithin_nhds] at hlim ⊢
        intro ε hε; rcases hlim ε hε with ⟨δ, hδ, h⟩
        refine ⟨δ, hδ, fun t ht htd => ?_⟩
        rcases ht.1.eq_or_lt with rfl | htpos
        · simpa using hε
        · exact h htpos htd
      · exact (hpos.continuousAt (Ioi_mem_nhds hrpos)).continuousWithinAt
    have hcont_sum : ContinuousOn (fun r => r * h₀ r * q146 r + 2 * r * f r) (Set.Icc 0 1) := by
      have h1 : ContinuousOn (fun r => (r * q146 r) * h₀ r) (Set.Icc 0 1) := hcont_rG.mul hh0_cont
      have h1' : ContinuousOn (fun r => r * h₀ r * q146 r) (Set.Icc 0 1) :=
        h1.congr (fun r _ => by ring)
      exact h1'.add ((continuousOn_const.mul continuousOn_id).mul hf_cont)
    let L : ℝ → ℝ := fun r => r * f' r * q146 r - (1 - r ^ 2) * f r
    have hL_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt L (r * h₀ r * q146 r + 2 * r * f r) r := fun r hr => by
      have hG : HasDerivAt q146 (1 / r - r) r := by
        have h1 := Real.hasDerivAt_log hr.1.ne'
        have h2 := (hasDerivAt_pow 2 r).div_const 2
        exact ((h1.fun_sub h2).add_const (3 / 4)).congr_deriv (by rw [one_div]; ring)
      have h1 := (hrf'_deriv r hr).fun_mul hG
      have h2 := ((hasDerivAt_pow 2 r).const_sub 1).fun_mul (hf_deriv r hr)
      refine (h1.fun_sub h2).congr_deriv ?_
      field_simp [hr.1.ne']; ring
    have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        ∫ r in ε..1, (r * h₀ r * q146 r + 2 * r * f r) = -L ε := by
      intro ε hε
      have hL_cont_sub : ContinuousOn L (Set.Icc ε 1) := by
        have hG_c : ContinuousOn q146 (Set.Icc ε 1) :=
          ((Real.continuousOn_log.mono (fun t ht => (lt_of_lt_of_le hε.1 ht.1).ne')).sub
            ((continuousOn_pow 2).div_const 2)).add continuousOn_const
        exact ((continuousOn_id.mul (hf'_cont.mono (Set.Icc_subset_Icc_left hε.1.le))).mul hG_c).sub
          ((continuousOn_const.sub (continuousOn_pow 2)).mul (hf_cont.mono (Set.Icc_subset_Icc_left hε.1.le)))
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hε.2.le
        hL_cont_sub
        (fun r hr => hL_deriv r ⟨lt_trans hε.1 hr.1, hr.2⟩)
        ((hcont_sum.mono (Set.Icc_subset_Icc_left hε.1.le)).intervalIntegrable_of_Icc hε.2.le)
      have hL1 : L 1 = 0 := by simp [L, f', hf'1]
      rw [hL1, zero_sub] at h; exact h
    have hlim_int := q101 zero_lt_one hcont_sum
    have hlim_L : Tendsto (fun ε => -L ε) (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := by
      have hrG : Tendsto (fun ε => ε * q146 ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using q99 zero_lt_one hcont_rG
      have hf'_lim : Tendsto f' (𝓝[>] (0 : ℝ)) (𝓝 (f' 0)) :=
        q99 zero_lt_one hf'_cont
      have hf_lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
        q99 zero_lt_one hf_cont
      have h1sub : Tendsto (fun ε : ℝ => 1 - ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
        have hc : Continuous (fun ε : ℝ => 1 - ε ^ 2) := by fun_prop
        simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      have hL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 (-f 0)) := by
        have h := (hrG.mul hf'_lim).sub (h1sub.mul hf_lim)
        simpa using h.congr (fun ε => by dsimp [L]; ring)
      simpa using hL.neg
    have htot : ∫ r in (0 : ℝ)..1, (r * h₀ r * q146 r + 2 * r * f r) = f 0 :=
      tendsto_nhds_unique (hlim_int.congr' (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hFTC ε hε)) hlim_L
    have hi1 : IntervalIntegrable (fun r => r * h₀ r * q146 r) volume 0 1 := by
      have h1 : ContinuousOn (fun r => r * h₀ r * q146 r) (Set.Icc 0 1) :=
        (hcont_rG.mul hh0_cont).congr (fun r _ => by dsimp; ring)
      exact h1.intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun r => 2 * r * f r) volume 0 1 :=
      ((continuousOn_const.mul continuousOn_id).mul hf_cont).intervalIntegrable_of_Icc (by norm_num)
    rw [intervalIntegral.integral_add hi1 hi2] at htot
    have h2 : ∫ r in (0 : ℝ)..1, 2 * r * f r = 2 * ∫ r in (0 : ℝ)..1, r * f r := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext r; ring
    linarith
  have hterm : ∀ n : ℕ, inner ℝ hVec (q119 n) * inner ℝ (q119 n) gVec =
      if n = 0 then 0 else besselATerm 1 f 0 n := by
    intro n
    have hcoeA : (q119 n : Lp ℝ 2 q67) = q115 n := by simp [q119]
    rw [hcoeA]
    cases n with
    | zero =>
      simp only [ite_true]
      rw [q148, mul_zero]
    | succ k =>
      simp only [Nat.succ_ne_zero, ite_false]
      let α := besselJ1Zero k
      have hαpos : 0 < α := q61 k
      have hJ1α : besselJ1 α = 0 := q62 k
      have hJ0ne : besselJ0 α ≠ 0 := q45 hαpos.le hJ1α
      have hinner_h : inner ℝ hVec (q115 (k + 1)) =
          (Real.sqrt 2 / |besselJ0 α|) * (-(α ^ 2) * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (α * r)) := by
        rw [q72]
        have hcongr : ∫ r in (0 : ℝ)..1, r * hVec r * q115 (k + 1) r =
            (Real.sqrt 2 / |besselJ0 α|) * ∫ r in (0 : ℝ)..1, r * h₀ r * besselJ0 (α * r) := by
          rw [← intervalIntegral.integral_const_mul,
            intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
            intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
          refine setIntegral_congr_ae measurableSet_Ioc ?_
          have hae1 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 hh_coe)
          have hae2 := (ae_restrict_iff' measurableSet_Ioc).mp (q74 (q117 k))
          filter_upwards [hae1, hae2] with r hr1 hr2 hmem
          rw [hr1 hmem, hr2 hmem]; dsimp only [α]; ring
        rw [hcongr]; congr 1
        let K : ℝ → ℝ := fun r => r * f' r * besselJ0 (α * r) + α * (r * besselJ1 (α * r)) * f r
        have hK_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1,
            HasDerivAt K (r * h₀ r * besselJ0 (α * r) + α ^ 2 * (r * f r * besselJ0 (α * r))) r :=
          fun r hr => by
            have h1 := (hrf'_deriv r hr).fun_mul (q37 α r)
            have h2 := ((q38 α r).const_mul α).fun_mul (hf_deriv r hr)
            exact (h1.fun_add h2).congr_deriv (by ring)
        have hJ0c : Continuous (fun r => besselJ0 (α * r)) :=
          q30.comp (continuous_const.mul continuous_id)
        have hJ1c : Continuous (fun r => besselJ1 (α * r)) :=
          q31.comp (continuous_const.mul continuous_id)
        have hK_cont : ContinuousOn K (Set.Icc 0 1) :=
          ((continuousOn_id.mul hf'_cont).mul hJ0c.continuousOn).add
            ((continuousOn_const.mul (continuousOn_id.mul hJ1c.continuousOn)).mul hf_cont)
        have hcont : ContinuousOn (fun r => r * h₀ r * besselJ0 (α * r) +
            α ^ 2 * (r * f r * besselJ0 (α * r))) (Set.Icc 0 1) :=
          ((continuousOn_id.mul hh0_cont).mul hJ0c.continuousOn).add
            (continuousOn_const.mul ((continuousOn_id.mul hf_cont).mul hJ0c.continuousOn))
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
          hK_cont hK_deriv (hcont.intervalIntegrable_of_Icc (by norm_num))
        have hK1 : K 1 = 0 := by simp [K, f', hf'1, hJ1α]
        have hK0 : K 0 = 0 := by simp [K]
        rw [hK1, hK0, sub_zero] at hftc
        have hi1 : IntervalIntegrable (fun r => r * h₀ r * besselJ0 (α * r)) volume 0 1 :=
          ((continuousOn_id.mul hh0_cont).mul hJ0c.continuousOn).intervalIntegrable_of_Icc (by norm_num)
        have hi2 : IntervalIntegrable (fun r => α ^ 2 * (r * f r * besselJ0 (α * r))) volume 0 1 :=
          (continuousOn_const.mul ((continuousOn_id.mul hf_cont).mul hJ0c.continuousOn)).intervalIntegrable_of_Icc (by norm_num)
        rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
        linarith
      rw [hinner_h, q149 k, q134, q132]
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hsq_abs : |besselJ0 α| ^ 2 = besselJ0 α ^ 2 := sq_abs _
      dsimp only [α]
      have hprod : (Real.sqrt 2 / |besselJ0 (besselJ1Zero k)|) * (Real.sqrt 2 / |besselJ0 (besselJ1Zero k)|) =
          2 / besselJ0 (besselJ1Zero k) ^ 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, hsq2, hsq_abs]
      have h1 : (Real.sqrt 2 / |besselJ0 (besselJ1Zero k)| *
            (-(besselJ1Zero k ^ 2) * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (besselJ1Zero k * r))) *
          (Real.sqrt 2 / |besselJ0 (besselJ1Zero k)| * -(1 / besselJ1Zero k ^ 2)) =
          ((Real.sqrt 2 / |besselJ0 (besselJ1Zero k)|) * (Real.sqrt 2 / |besselJ0 (besselJ1Zero k)|)) *
            ((-(besselJ1Zero k ^ 2) * ∫ r in (0 : ℝ)..1, r * f r * besselJ0 (besselJ1Zero k * r)) *
              -(1 / besselJ1Zero k ^ 2)) := by ring
      rw [h1, hprod]
      dsimp only [α] at hαpos hJ0ne
      field_simp [hαpos.ne', hJ0ne]
  have hsum_raw : HasSum (fun n => if n = 0 then 0 else besselATerm 1 f 0 n) (f 0 - besselATerm 1 f 0 0) := by
    have h := q119.hasSum_inner_mul_inner hVec gVec
    rw [hinner_hg] at h
    exact h.congr_fun (fun n => (hterm n).symm)
  have hsum_tail : HasSum (fun n => besselATerm 1 f 0 (n + 1)) (f 0 - besselATerm 1 f 0 0) := by
    rw [← hasSum_nat_add_iff' 1] at hsum_raw
    simpa [Finset.sum_range_one] using hsum_raw
  have hsum_all : HasSum (besselATerm 1 f 0) (f 0) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hsum_tail
  have habs_raw : Summable (fun n => |if n = 0 then 0 else besselATerm 1 f 0 n|) :=
    (q138 q119 hVec gVec).congr (fun n => by rw [hterm n])
  have habs_all : Summable (fun n => |besselATerm 1 f 0 n|) := by
    rw [← summable_nat_add_iff 1]
    exact ((summable_nat_add_iff 1).mpr habs_raw).congr (fun n => by simp)
  exact ⟨habs_all, hsum_all⟩

private lemma q151 :
    Summable (fun n : ℕ => (besselJ1Zero n * Real.sqrt (besselJ1Zero n))⁻¹) := by
  have hbase : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
    have h := Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)
    rw [← summable_nat_add_iff 1] at h
    exact h.congr (fun n => by push_cast; rfl)
  refine Summable.of_nonneg_of_le (fun n => by have := q61 n; positivity) (fun n => ?_) hbase
  have hge : (n + 1 : ℝ) ≤ besselJ1Zero n := by
    have hlin := q64 n
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
    nlinarith
  have hpos1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hpow : (n + 1 : ℝ) ^ ((3 : ℝ) / 2) = (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos1, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hpow]
  exact inv_anti₀ (mul_pos hpos1 (Real.sqrt_pos.mpr hpos1))
    (mul_le_mul hge (Real.sqrt_le_sqrt hge) (Real.sqrt_nonneg _) (q61 n).le)

private lemma q152 {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (hF_cont : ∀ k, ContinuousOn (F k) (Set.Icc 0 1))
    (hf_cont : ContinuousOn f (Set.Icc 0 1))
    (hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ r ∈ Set.Icc (0 : ℝ) 1, |F k r - f r| ≤ ε)
    (n : ℕ) :
    Tendsto (fun k => besselATerm 1 (F k) 0 n) atTop (𝓝 (besselATerm 1 f 0 n)) := by
  have hJ0_bd : ∃ M > 0, ∀ r ∈ Set.Icc (0 : ℝ) 1, |besselAEigenfun 1 n r| ≤ M := by
    have hc : Continuous (besselAEigenfun 1 n) :=
      q30.comp (continuous_const.mul continuous_id)
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn with ⟨M, hM⟩
    refine ⟨max 1 M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun r hr =>
      le_trans (by simpa [Real.norm_eq_abs] using hM r hr) (le_max_right _ _)⟩
  rcases hJ0_bd with ⟨M, hMpos, hM⟩
  have hden_pos : 0 < ∫ r in (0 : ℝ)..1, r * (besselAEigenfun 1 n r) ^ 2 :=
    (q124 1 zero_lt_one).2.2.2.1 n
  have hnum : Tendsto (fun k => ∫ r in (0 : ℝ)..1, r * F k r * besselAEigenfun 1 n r)
      atTop (𝓝 (∫ r in (0 : ℝ)..1, r * f r * besselAEigenfun 1 n r)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hunif (ε / (2 * M)) (by positivity) with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    rw [Real.dist_eq]
    have hφc : Continuous (besselAEigenfun 1 n) :=
      q30.comp (continuous_const.mul continuous_id)
    have hint1 : IntervalIntegrable (fun r => r * F k r * besselAEigenfun 1 n r) volume 0 1 :=
      ((continuousOn_id.mul (hF_cont k)).mul hφc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hint2 : IntervalIntegrable (fun r => r * f r * besselAEigenfun 1 n r) volume 0 1 :=
      ((continuousOn_id.mul hf_cont).mul hφc.continuousOn).intervalIntegrable_of_Icc (by norm_num)
    rw [← intervalIntegral.integral_sub hint1 hint2]
    have hnorm : |∫ r in (0 : ℝ)..1, (r * F k r * besselAEigenfun 1 n r - r * f r * besselAEigenfun 1 n r)| ≤
        ∫ r in (0 : ℝ)..1, (ε / (2 * M)) * M := by
      calc |∫ r in (0 : ℝ)..1, (r * F k r * besselAEigenfun 1 n r - r * f r * besselAEigenfun 1 n r)|
          = ‖∫ r in (0 : ℝ)..1, (r * F k r * besselAEigenfun 1 n r - r * f r * besselAEigenfun 1 n r)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ∫ r in (0 : ℝ)..1, ‖r * F k r * besselAEigenfun 1 n r - r * f r * besselAEigenfun 1 n r‖ :=
            intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
        _ ≤ ∫ r in (0 : ℝ)..1, (ε / (2 * M)) * M := by
            apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
              (hint1.sub hint2).norm intervalIntegrable_const
            intro r hr
            rw [Real.norm_eq_abs, show r * F k r * besselAEigenfun 1 n r - r * f r * besselAEigenfun 1 n r =
              r * (F k r - f r) * besselAEigenfun 1 n r by ring, abs_mul, abs_mul, abs_of_nonneg hr.1]
            have h1 : r * |F k r - f r| ≤ 1 * (ε / (2 * M)) :=
              mul_le_mul hr.2 (hN k hk r hr) (abs_nonneg _) zero_le_one
            rw [one_mul] at h1
            exact mul_le_mul h1 (hM r hr) (abs_nonneg _) (by positivity)
    have hconst : ∫ _ in (0 : ℝ)..1, (ε / (2 * M)) * M = ε / 2 := by
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
      field_simp [hMpos.ne']
    linarith
  have hdiv := hnum.div_const (∫ r in (0 : ℝ)..1, r * (besselAEigenfun 1 n r) ^ 2)
  simpa only [q134, besselACoeff, weightedCoeff] using hdiv

/-- Case 2 at `r = 0`: `q(r) = r ^ 2`. -/
private lemma q153 :
    Summable (fun n => |besselATerm 1 (fun r => r ^ 2) 0 n|) ∧
    HasSum (besselATerm 1 (fun r => r ^ 2) 0) 0 := by
  let F : ℕ → ℝ → ℝ := fun k r => r ^ 2 - (2 / ((k + 3 : ℕ) : ℝ)) * r ^ (k + 3)
  have hF_sum : ∀ k : ℕ, HasSum (besselATerm 1 (F k) 0) 0 := by
    intro k
    have hsm : ContDiff ℝ 2 (F k) :=
      (contDiff_id.pow 2).sub (contDiff_const.mul (contDiff_id.pow (k + 3)))
    have hF' : ∀ r : ℝ, HasDerivAt (F k) (2 * r - 2 * r ^ (k + 2)) r := fun r => by
      have h1 := hasDerivAt_pow 2 r
      have h2 := (hasDerivAt_pow (k + 3) r).const_mul (2 / ((k + 3 : ℕ) : ℝ))
      refine (h1.fun_sub h2).congr_deriv ?_
      have hkpos : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [show k + 3 - 1 = k + 2 by omega]
      field_simp [hkpos]; ring
    have hdw : ∀ r ∈ Set.Icc (0 : ℝ) 1, derivWithin (F k) (Set.Icc 0 1) r = 2 * r - 2 * r ^ (k + 2) :=
      fun r hr => (hF' r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
    have h := (q150 hsm.contDiffOn
      (by rw [hdw 0 ⟨le_rfl, zero_le_one⟩]; simp)
      (by rw [hdw 1 ⟨zero_le_one, le_rfl⟩]; simp)).2
    simpa [F] using h
  rcases q56 with ⟨C₀, hC₀pos, hC₀⟩
  rcases q57 with ⟨c₁, _, hc₁pos, _, hc₁⟩
  let B : ℕ → ℝ := fun n => match n with
    | 0 => 1
    | m + 1 => (8 * C₀ / c₁) * (besselJ1Zero m * Real.sqrt (besselJ1Zero m))⁻¹
  have hB_sum : Summable B := by
    rw [← summable_nat_add_iff 1]
    exact q151.mul_left (8 * C₀ / c₁)
  have hbound : ∀ k n, |besselATerm 1 (F k) 0 n| ≤ B n := by
    intro k n
    cases n with
    | zero =>
      dsimp only [B]
      rw [q134, q131]
      have hcalc : ∫ r in (0 : ℝ)..1, r * F k r = 1 / 4 - 2 / (((k + 3 : ℕ) : ℝ) * ((k + 5 : ℕ) : ℝ)) := by
        have hrew : (fun r => r * F k r) = fun r => r ^ 3 - (2 / ((k + 3 : ℕ) : ℝ)) * r ^ (k + 4) := by
          ext r; dsimp only [F]; ring
        have hi_a : IntervalIntegrable (fun r : ℝ => r ^ 3) volume 0 1 :=
          (continuous_pow 3).intervalIntegrable 0 1
        have hi_b : IntervalIntegrable (fun r : ℝ => (2 / ((k + 3 : ℕ) : ℝ)) * r ^ (k + 4)) volume 0 1 :=
          (continuous_const.mul (continuous_pow (k + 4)) : Continuous (fun r : ℝ => (2 / ((k + 3 : ℕ) : ℝ)) * r ^ (k + 4))).intervalIntegrable 0 1
        rw [hrew, intervalIntegral.integral_sub hi_a hi_b, intervalIntegral.integral_const_mul]
        simp only [integral_pow, zero_pow (by positivity : 3 + 1 ≠ 0),
          zero_pow (by positivity : k + 4 + 1 ≠ 0), one_pow, sub_zero]
        push_cast
        have h3 : (k : ℝ) + 3 ≠ 0 := by positivity
        have h5 : (k : ℝ) + 5 ≠ 0 := by positivity
        have h41 : (k : ℝ) + 4 + 1 = (k : ℝ) + 5 := by ring
        rw [h41]
        field_simp [h3, h5]
        ring
      rw [hcalc]
      have hpos : 0 < 2 / (((k + 3 : ℕ) : ℝ) * ((k + 5 : ℕ) : ℝ)) := by positivity
      have hle : 2 / (((k + 3 : ℕ) : ℝ) * ((k + 5 : ℕ) : ℝ)) ≤ 2 / 15 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hk3 : (3 : ℝ) ≤ ((k + 3 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 3 k
        have hk5 : (5 : ℝ) ≤ ((k + 5 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 5 k
        nlinarith
      rw [abs_le]; constructor <;> linarith
    | succ m =>
      dsimp only [B]
      let α := besselJ1Zero m
      have hαpos : 0 < α := q61 m
      have hα2 : 2 ≤ α := by
        have := q64 m
        have : (0 : ℝ) ≤ (m : ℝ) * Real.pi := by positivity
        linarith
      have hJ1α : besselJ1 α = 0 := q62 m
      have hc1_m : c₁ ≤ α * besselJ0 α ^ 2 := (hc₁ α hα2 hJ1α).1
      rw [q134, q132]
      -- Double IBP on F k:
      let K : ℝ → ℝ := fun r =>
        r * (2 * r - 2 * r ^ (k + 2)) * besselJ0 (α * r) + α * (r * besselJ1 (α * r)) * F k r
      have hK_deriv : ∀ r : ℝ,
          HasDerivAt K ((4 * r - 2 * ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) * besselJ0 (α * r) +
            α ^ 2 * (r * F k r * besselJ0 (α * r))) r := fun r => by
        have hF' : HasDerivAt (F k) (2 * r - 2 * r ^ (k + 2)) r := by
          have h1 := hasDerivAt_pow 2 r
          have h2 := (hasDerivAt_pow (k + 3) r).const_mul (2 / ((k + 3 : ℕ) : ℝ))
          refine (h1.fun_sub h2).congr_deriv ?_
          have hkpos : ((k + 3 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [show k + 3 - 1 = k + 2 by omega]
          field_simp [hkpos]; ring
        have hrf' : HasDerivAt (fun t => t * (2 * t - 2 * t ^ (k + 2)))
            (4 * r - 2 * ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) r := by
          have heq : (fun t : ℝ => t * (2 * t - 2 * t ^ (k + 2))) = fun t => 2 * t ^ 2 - 2 * t ^ (k + 3) := by
            ext t; ring
          rw [heq]
          exact (((hasDerivAt_pow 2 r).const_mul 2).fun_sub
            ((hasDerivAt_pow (k + 3) r).const_mul 2)).congr_deriv (by push_cast; ring)
        have h1 := hrf'.fun_mul (q37 α r)
        have h2 := ((q38 α r).const_mul α).fun_mul hF'
        exact (h1.fun_add h2).congr_deriv (by ring)
      have hJ0c : Continuous (fun r => besselJ0 (α * r)) :=
        q30.comp (continuous_const.mul continuous_id)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hK_deriv r) (by
        have hc : Continuous (fun r => (4 * r - 2 * ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) * besselJ0 (α * r) +
            α ^ 2 * (r * F k r * besselJ0 (α * r))) := by
          have hFc : Continuous (F k) := (continuous_pow 2).sub (continuous_const.mul (continuous_pow (k + 3)))
          exact (((continuous_const.mul continuous_id).sub
            (continuous_const.mul (continuous_pow (k + 2)))).mul hJ0c).add
            (continuous_const.mul ((continuous_id.mul hFc).mul hJ0c))
        exact hc.intervalIntegrable 0 1)
      have hK1 : K 1 = 0 := by simp [K, hJ1α]
      have hK0 : K 0 = 0 := by simp [K]
      rw [hK1, hK0, sub_zero] at hftc
      have hFc : Continuous (F k) := (continuous_pow 2).sub (continuous_const.mul (continuous_pow (k + 3)))
      have hi_a : IntervalIntegrable (fun r => 4 * (r * besselJ0 (α * r))) volume 0 1 :=
        (continuous_const.mul (continuous_id.mul hJ0c)).intervalIntegrable 0 1
      have hi_b : IntervalIntegrable (fun r => (2 * ((k + 3 : ℕ) : ℝ)) * (r ^ (k + 2) * besselJ0 (α * r))) volume 0 1 :=
        (continuous_const.mul ((continuous_pow (k + 2)).mul hJ0c)).intervalIntegrable 0 1
      have hi_c : IntervalIntegrable (fun r => α ^ 2 * (r * F k r * besselJ0 (α * r))) volume 0 1 :=
        (continuous_const.mul ((continuous_id.mul hFc).mul hJ0c)).intervalIntegrable 0 1
      have hrew : (fun r => (4 * r - 2 * ((k + 3 : ℕ) : ℝ) * r ^ (k + 2)) * besselJ0 (α * r)) =
          fun r => 4 * (r * besselJ0 (α * r)) - (2 * ((k + 3 : ℕ) : ℝ)) * (r ^ (k + 2) * besselJ0 (α * r)) := by
        ext r; ring
      rw [intervalIntegral.integral_add (by rw [hrew]; exact hi_a.sub hi_b) hi_c,
        hrew, intervalIntegral.integral_sub hi_a hi_b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at hftc
      have hint_rJ0 : ∫ r in (0 : ℝ)..1, r * besselJ0 (α * r) = 0 := by
        have hcont_rJ0 : Continuous (fun r => r * besselJ0 (α * r)) := continuous_id.mul hJ0c
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun r _ => (q38 α r).div_const α |>.congr_deriv
            (by field_simp [hαpos.ne']))
          (hcont_rJ0.intervalIntegrable 0 1)
        simpa [hJ1α] using h
      rw [hint_rJ0, mul_zero, zero_sub] at hftc
      have hint_eq : ∫ r in (0 : ℝ)..1, r * F k r * besselJ0 (α * r) =
          (2 * ((k + 3 : ℕ) : ℝ) / α ^ 2) * ∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r) := by
        have hα2ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hαpos.ne'
        have hmul : α ^ 2 * ∫ r in (0 : ℝ)..1, r * F k r * besselJ0 (α * r) =
            2 * ((k + 3 : ℕ) : ℝ) * ∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r) := by linarith
        calc ∫ r in (0 : ℝ)..1, r * F k r * besselJ0 (α * r)
            = (α ^ 2 * ∫ r in (0 : ℝ)..1, r * F k r * besselJ0 (α * r)) / α ^ 2 := by
                rw [mul_div_cancel_left₀ _ hα2ne]
          _ = (2 * ((k + 3 : ℕ) : ℝ) * ∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r)) / α ^ 2 := by
                rw [hmul]
          _ = (2 * ((k + 3 : ℕ) : ℝ) / α ^ 2) * ∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r) := by
                ring
      rw [hint_eq]
      have hnorm_int : |∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r)| ≤
          (C₀ / Real.sqrt α) / ((k + 2 : ℕ) : ℝ) := by
        have hi_lhs : IntervalIntegrable (fun r => r ^ (k + 2) * besselJ0 (α * r)) volume 0 1 :=
          ((continuous_pow (k + 2)).mul hJ0c : Continuous (fun r => r ^ (k + 2) * besselJ0 (α * r))).intervalIntegrable 0 1
        have hi_rhs : IntervalIntegrable (fun r => (C₀ / Real.sqrt α) * r ^ (k + 1)) volume 0 1 :=
          (continuous_const.mul (continuous_pow (k + 1)) : Continuous (fun r => (C₀ / Real.sqrt α) * r ^ (k + 1))).intervalIntegrable 0 1
        calc |∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r)|
            = ‖∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r)‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ r in (0 : ℝ)..1, ‖r ^ (k + 2) * besselJ0 (α * r)‖ :=
              intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
          _ ≤ ∫ r in (0 : ℝ)..1, (C₀ / Real.sqrt α) * r ^ (k + 1) := by
              apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
                hi_lhs.norm hi_rhs
              intro r hr
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hr.1 _)]
              rcases hr.1.eq_or_lt with rfl | hrpos
              · simp [zero_pow (by positivity : k + 2 ≠ 0), zero_pow (by positivity : k + 1 ≠ 0)]
              · have hdec := hC₀ (α * r) (mul_pos hαpos hrpos)
                rw [Real.sqrt_mul hαpos.le] at hdec
                have hsqrt_le : Real.sqrt r ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hr.2
                have hr_eq : r ^ (k + 2) / Real.sqrt r = r ^ (k + 1) * Real.sqrt r := by
                  have hsp : 0 < Real.sqrt r := Real.sqrt_pos.mpr hrpos
                  rw [div_eq_iff hsp.ne']
                  exact (calc r ^ (k + 1) * Real.sqrt r * Real.sqrt r
                      = r ^ (k + 1) * (Real.sqrt r * Real.sqrt r) := by ring
                    _ = r ^ (k + 1) * r := by rw [Real.mul_self_sqrt hrpos.le]
                    _ = r ^ (k + 2) := by ring).symm
                calc r ^ (k + 2) * |besselJ0 (α * r)|
                    ≤ r ^ (k + 2) * (C₀ / (Real.sqrt α * Real.sqrt r)) :=
                      mul_le_mul_of_nonneg_left hdec (pow_nonneg hrpos.le _)
                  _ = (C₀ / Real.sqrt α) * (r ^ (k + 2) / Real.sqrt r) := by ring
                  _ = (C₀ / Real.sqrt α) * (r ^ (k + 1) * Real.sqrt r) := by rw [hr_eq]
                  _ ≤ (C₀ / Real.sqrt α) * (r ^ (k + 1) * 1) := by
                      apply mul_le_mul_of_nonneg_left
                        (mul_le_mul_of_nonneg_left hsqrt_le (pow_nonneg hrpos.le _)) (by positivity)
                  _ = (C₀ / Real.sqrt α) * r ^ (k + 1) := by ring
          _ = (C₀ / Real.sqrt α) / ((k + 2 : ℕ) : ℝ) := by
              rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
                zero_pow (by positivity : k + 1 + 1 ≠ 0), sub_zero]
              push_cast; ring
      have hrat : ((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; push_cast; linarith
      have hfac_le : 2 / (α ^ 2 * besselJ0 α ^ 2) ≤ 2 / (c₁ * α) := by
        have hJ0pos : 0 < besselJ0 α ^ 2 :=
          sq_pos_of_ne_zero (q45 hαpos.le hJ1α)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hc1_m, hαpos]
      have hrew_abs : |(2 / besselJ0 α ^ 2) * ((2 * ((k + 3 : ℕ) : ℝ) / α ^ 2) *
          ∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r))| =
          (2 / (α ^ 2 * besselJ0 α ^ 2)) * (2 * ((k + 3 : ℕ) : ℝ)) *
            |∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / besselJ0 α ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ 2 * ((k + 3 : ℕ) : ℝ) / α ^ 2)]
        ring
      dsimp only [α] at hrew_abs ⊢
      rw [hrew_abs]
      calc (2 / (α ^ 2 * besselJ0 α ^ 2)) * (2 * ((k + 3 : ℕ) : ℝ)) *
            |∫ r in (0 : ℝ)..1, r ^ (k + 2) * besselJ0 (α * r)|
          ≤ (2 / (c₁ * α)) * (2 * ((k + 3 : ℕ) : ℝ)) * ((C₀ / Real.sqrt α) / ((k + 2 : ℕ) : ℝ)) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right hfac_le (by positivity)) hnorm_int
              (abs_nonneg _) (by positivity)
        _ = (4 * C₀ / c₁) * (((k + 3 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * (α * Real.sqrt α)⁻¹ := by
            field_simp [hc₁pos.ne', hαpos.ne', (Real.sqrt_pos.mpr hαpos).ne',
              (by positivity : ((k + 2 : ℕ) : ℝ) ≠ 0)]
            ring
        _ ≤ (4 * C₀ / c₁) * 2 * (α * Real.sqrt α)⁻¹ := by
            apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat (by positivity)) (by positivity)
        _ = (8 * C₀ / c₁) * (α * Real.sqrt α)⁻¹ := by ring
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ r ∈ Set.Icc (0 : ℝ) 1, |F k r - r ^ 2| ≤ ε := by
    intro ε hε
    rcases exists_nat_gt (2 / ε) with ⟨N, hN⟩
    refine ⟨N, fun k hk r hr => ?_⟩
    have h1 : F k r - r ^ 2 = -((2 / ((k + 3 : ℕ) : ℝ)) * r ^ (k + 3)) := by dsimp [F]; ring
    rw [h1, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < 2 / ((k + 3 : ℕ) : ℝ)),
      abs_of_nonneg (pow_nonneg hr.1 _)]
    have hrpow : r ^ (k + 3) ≤ 1 := pow_le_one₀ hr.1 hr.2
    have h2 : 2 / ((k + 3 : ℕ) : ℝ) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hN' : 2 / ε < ((k + 3 : ℕ) : ℝ) := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        push_cast; linarith
      have := (div_lt_iff₀ hε).mp hN'
      linarith
    calc 2 / ((k + 3 : ℕ) : ℝ) * r ^ (k + 3) ≤ 2 / ((k + 3 : ℕ) : ℝ) * 1 :=
          mul_le_mul_of_nonneg_left hrpow (by positivity)
      _ ≤ ε := by linarith
  have hpt : ∀ n, Tendsto (fun k => besselATerm 1 (F k) 0 n) atTop (𝓝 (besselATerm 1 (fun r => r ^ 2) 0 n)) :=
    fun n => q152
      (fun k => ((continuous_pow 2).sub (continuous_const.mul (continuous_pow (k + 3)))).continuousOn)
      (continuous_pow 2).continuousOn hunif n
  have hdom_lim : Tendsto (fun k => ∑' n, besselATerm 1 (F k) 0 n) atTop
      (𝓝 (∑' n, besselATerm 1 (fun r => r ^ 2) 0 n)) :=
    tendsto_tsum_of_dominated_convergence hB_sum hpt (Filter.Eventually.of_forall fun k n => by
      rw [Real.norm_eq_abs]; exact hbound k n)
  have hconst_zero : (fun k => ∑' n, besselATerm 1 (F k) 0 n) = fun _ => 0 :=
    funext (fun k => (hF_sum k).tsum_eq)
  have htsum_zero : ∑' n, besselATerm 1 (fun r => r ^ 2) 0 n = 0 := by
    rw [hconst_zero] at hdom_lim
    exact tendsto_nhds_unique hdom_lim tendsto_const_nhds
  have habs_lim : Summable (fun n => |besselATerm 1 (fun r => r ^ 2) 0 n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hB_sum
    exact le_of_tendsto' (hpt n).abs (fun k => hbound k n)
  have hsum : HasSum (besselATerm 1 (fun r => r ^ 2) 0) 0 := by
    have h := (Summable.of_abs habs_lim).hasSum
    rwa [htsum_zero] at h
  exact ⟨habs_lim, hsum⟩

private lemma q154 :
    ∫ r in (0 : ℝ)..1, (1 / Real.sqrt r) = 2 := by
  have hpos : IntegrableOn (fun r : ℝ => 1 / Real.sqrt r) (Set.Ioc 0 1) volume := by
    have hpow := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
      (r := -(1 / 2 : ℝ)) (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hpow
    refine hpow.congr (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    dsimp only
    rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, one_div]
  have hint : IntervalIntegrable (fun r : ℝ => 1 / Real.sqrt r) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mpr hpos
  have hcont : ContinuousOn (fun ε => ∫ r in ε..1, 1 / Real.sqrt r) (Set.Icc 0 1) := by
    have hu : IntegrableOn (fun r : ℝ => 1 / Real.sqrt r) (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint
    simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval_left hu
  have hlim_int : Tendsto (fun ε => ∫ r in ε..1, 1 / Real.sqrt r) (𝓝[>] (0 : ℝ))
      (𝓝 (∫ r in (0 : ℝ)..1, 1 / Real.sqrt r)) :=
    q99 zero_lt_one hcont
  have hFTC : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∫ r in ε..1, 1 / Real.sqrt r = 2 - 2 * Real.sqrt ε := by
    intro ε hε
    have hd : ∀ r ∈ Set.Icc ε 1, HasDerivAt (fun t => 2 * Real.sqrt t) (1 / Real.sqrt r) r := fun r hr =>
      ((Real.hasDerivAt_sqrt (lt_of_lt_of_le hε.1 hr.1).ne').const_mul 2).congr_deriv (by ring)
    have hcont_sub : ContinuousOn (fun r : ℝ => 1 / Real.sqrt r) (Set.Icc ε 1) :=
      continuousOn_const.div Real.continuous_sqrt.continuousOn
        (fun r hr => (Real.sqrt_pos.mpr (lt_of_lt_of_le hε.1 hr.1)).ne')
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hd r (by
      rwa [Set.uIcc_of_le hε.2.le] at hr)) (hcont_sub.intervalIntegrable_of_Icc hε.2.le)
    simpa using h
  have hlim_rhs : Tendsto (fun ε => 2 - 2 * Real.sqrt ε) (𝓝[>] (0 : ℝ)) (𝓝 2) := by
    have hc : Continuous (fun ε : ℝ => 2 - 2 * Real.sqrt ε) :=
      continuous_const.sub (continuous_const.mul Real.continuous_sqrt)
    simpa using (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  exact tendsto_nhds_unique (hlim_int.congr' (by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hFTC ε hε)) hlim_rhs

/-- Helper bound for `besselATerm 1 (fun r => √(r² + ε²)) 0 (m + 1)`. -/
private lemma q155 {C₀ c₁ : ℝ} (hC₀pos : 0 < C₀) (hc₁pos : 0 < c₁)
    (hC₀ : ∀ x : ℝ, 0 < x → |besselJ0 x| ≤ C₀ / Real.sqrt x)
    (hc₁ : ∀ x : ℝ, 2 ≤ x → besselJ1 x = 0 → c₁ ≤ x * besselJ0 x ^ 2)
    {ε : ℝ} (hεpos : 0 < ε) (m : ℕ) :
    |besselATerm 1 (fun r => Real.sqrt (r ^ 2 + ε ^ 2)) 0 (m + 1)| ≤
      (2 / Real.sqrt c₁ + 8 * C₀ / c₁) * (besselJ1Zero m * Real.sqrt (besselJ1Zero m))⁻¹ := by
  let g : ℝ → ℝ := fun r => Real.sqrt (r ^ 2 + ε ^ 2)
  have hg_pos : ∀ r, 0 < r ^ 2 + ε ^ 2 := fun r => by positivity
  have hg_cont : Continuous g :=
    Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)
  have hg_deriv : ∀ r, HasDerivAt g (r / g r) r := fun r => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + ε ^ 2) (2 * r) r :=
      ((hasDerivAt_pow 2 r).add_const _).congr_deriv (by ring)
    refine (h1.sqrt (hg_pos r).ne').congr_deriv ?_
    dsimp only [g]; field_simp [(Real.sqrt_pos.mpr (hg_pos r)).ne']
  let α := besselJ1Zero m
  have hαpos : 0 < α := q61 m
  have hα2 : 2 ≤ α := by
    have := q64 m
    have : (0 : ℝ) ≤ (m : ℝ) * Real.pi := by positivity
    linarith
  have hJ1α : besselJ1 α = 0 := q62 m
  have hc1_m : c₁ ≤ α * besselJ0 α ^ 2 := hc₁ α hα2 hJ1α
  have hJ0ne : besselJ0 α ≠ 0 := q45 hαpos.le hJ1α
  rw [q134, q132]
  let H : ℝ → ℝ := fun r => r * (r ^ 2 + 2 * ε ^ 2) / ((r ^ 2 + ε ^ 2) * g r)
  have hrg'_deriv : ∀ r : ℝ, HasDerivAt (fun t => t * (t / g t)) (H r) r := fun r => by
    have hnum : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r :=
      (hasDerivAt_pow 2 r).congr_deriv (by ring)
    have hrew : (fun t => t * (t / g t)) = fun t => t ^ 2 / g t := by ext t; ring
    rw [hrew]
    have hgne : g r ≠ 0 := (Real.sqrt_pos.mpr (hg_pos r)).ne'
    refine (hnum.fun_div (hg_deriv r) hgne).congr_deriv ?_
    have hsqg : (g r) ^ 2 = r ^ 2 + ε ^ 2 := Real.sq_sqrt (hg_pos r).le
    dsimp only [H]
    field_simp [hgne, (hg_pos r).ne']
    rw [hsqg]; ring
  let K : ℝ → ℝ := fun r =>
    (r * (r / g r)) * besselJ0 (α * r) + α * (r * besselJ1 (α * r)) * g r
  have hK_deriv : ∀ r : ℝ,
      HasDerivAt K (H r * besselJ0 (α * r) + α ^ 2 * (r * g r * besselJ0 (α * r))) r := fun r => by
    have h1 := (hrg'_deriv r).fun_mul (q37 α r)
    have h2 := ((q38 α r).const_mul α).fun_mul (hg_deriv r)
    exact (h1.fun_add h2).congr_deriv (by ring)
  have hJ0c : Continuous (fun r => besselJ0 (α * r)) :=
    q30.comp (continuous_const.mul continuous_id)
  have hHc : Continuous H :=
    (continuous_id.mul ((continuous_pow 2).add continuous_const)).div
      (((continuous_pow 2).add continuous_const).mul hg_cont) (fun r =>
        mul_ne_zero (hg_pos r).ne' (Real.sqrt_pos.mpr (hg_pos r)).ne')
  have hi1 : IntervalIntegrable (fun r => H r * besselJ0 (α * r)) volume 0 1 :=
    (hHc.mul hJ0c : Continuous (fun r => H r * besselJ0 (α * r))).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun r => α ^ 2 * (r * g r * besselJ0 (α * r))) volume 0 1 :=
    (continuous_const.mul ((continuous_id.mul hg_cont).mul hJ0c) :
      Continuous (fun r => α ^ 2 * (r * g r * besselJ0 (α * r)))).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hK_deriv r) (hi1.add hi2)
  have hK1 : K 1 = (1 / g 1) * besselJ0 α := by simp [K, hJ1α]
  have hK0 : K 0 = 0 := by simp [K]
  rw [hK1, hK0, sub_zero, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul] at hftc
  have hcoeff_eq : (2 / besselJ0 α ^ 2) * ∫ r in (0 : ℝ)..1, r * g r * besselJ0 (α * r) =
      (2 / (α ^ 2 * besselJ0 α)) * (1 / g 1) -
      (2 / (α ^ 2 * besselJ0 α ^ 2)) * ∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r) := by
    have hα2ne : α ^ 2 ≠ 0 := pow_ne_zero 2 hαpos.ne'
    have hmul : ∫ r in (0 : ℝ)..1, r * g r * besselJ0 (α * r) =
        ((1 / g 1) * besselJ0 α - ∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)) / α ^ 2 := by
      rw [eq_div_iff hα2ne]; linarith
    rw [hmul]
    field_simp [hα2ne, hJ0ne]
  dsimp only [α, g] at hcoeff_eq ⊢
  rw [hcoeff_eq]
  have hg1_ge1 : 1 ≤ g 1 := by
    have h : Real.sqrt 1 ≤ Real.sqrt (1 ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    simpa [g] using h
  have hterm1 : |(2 / (α ^ 2 * besselJ0 α)) * (1 / g 1)| ≤
      (2 / Real.sqrt c₁) * (α * Real.sqrt α)⁻¹ := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul,
      abs_of_pos (pow_pos hαpos 2), abs_of_pos (by positivity : 0 < 1 / g 1)]
    have h1_g : 1 / g 1 ≤ 1 := div_le_one_of_le₀ hg1_ge1 (by linarith)
    have hJ0_lb : Real.sqrt c₁ / Real.sqrt α ≤ |besselJ0 α| := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hαpos)]
      have hsq : c₁ ≤ (|besselJ0 α| * Real.sqrt α) ^ 2 := by
        rw [mul_pow, sq_abs, Real.sq_sqrt hαpos.le]; linarith
      have hle := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by positivity)] at hle
    calc 2 / (α ^ 2 * |besselJ0 α|) * (1 / g 1)
        ≤ 2 / (α ^ 2 * |besselJ0 α|) * 1 := mul_le_mul_of_nonneg_left h1_g (by positivity)
      _ = 2 / (α ^ 2 * |besselJ0 α|) := mul_one _
      _ ≤ 2 / (α ^ 2 * (Real.sqrt c₁ / Real.sqrt α)) := by
          apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
          exact mul_le_mul_of_nonneg_left hJ0_lb (sq_nonneg α)
      _ = (2 / Real.sqrt c₁) * (α * Real.sqrt α)⁻¹ := by
          have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hαpos.le
          field_simp [hαpos.ne', (Real.sqrt_pos.mpr hαpos).ne', (Real.sqrt_pos.mpr hc₁pos).ne']
          rw [hsq]
  have hH_le2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, |H r| ≤ 2 := fun r hr => by
    have hHnn : 0 ≤ H r := by
      dsimp only [H]; exact div_nonneg (mul_nonneg hr.1 (by positivity))
        (mul_nonneg (hg_pos r).le (Real.sqrt_nonneg _))
    rw [abs_of_nonneg hHnn]
    dsimp only [H]
    rw [div_le_iff₀ (mul_pos (hg_pos r) (Real.sqrt_pos.mpr (hg_pos r)))]
    have hr_le_g : r ≤ g r := by
      have h : Real.sqrt (r ^ 2) ≤ Real.sqrt (r ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
      simpa [g, Real.sqrt_sq hr.1] using h
    have h2_le : r ^ 2 + 2 * ε ^ 2 ≤ 2 * (r ^ 2 + ε ^ 2) := by nlinarith [sq_nonneg r]
    calc r * (r ^ 2 + 2 * ε ^ 2) ≤ g r * (2 * (r ^ 2 + ε ^ 2)) :=
          mul_le_mul hr_le_g h2_le (by positivity) (Real.sqrt_nonneg _)
      _ = 2 * ((r ^ 2 + ε ^ 2) * g r) := by ring
  have hint_H : |∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)| ≤ 4 * C₀ / Real.sqrt α := by
    have hdom_int : IntervalIntegrable (fun r => (2 * C₀ / Real.sqrt α) * (1 / Real.sqrt r)) volume 0 1 := by
      have hpow := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := -(1 / 2 : ℝ)) (by norm_num)
      refine (hpow.const_mul (2 * C₀ / Real.sqrt α)).congr_ae ?_
      refine ae_restrict_of_forall_mem measurableSet_uIoc fun r hr => ?_
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
      dsimp only
      rw [Real.rpow_neg hr.1.le, ← Real.sqrt_eq_rpow, one_div]
    calc |∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)|
        = ‖∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ r in (0 : ℝ)..1, ‖H r * besselJ0 (α * r)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ ∫ r in (0 : ℝ)..1, (2 * C₀ / Real.sqrt α) * (1 / Real.sqrt r) := by
          apply intervalIntegral.integral_mono_ae_restrict (by norm_num : (0 : ℝ) ≤ 1)
            hi1.norm hdom_int
          refine ae_restrict_of_forall_mem (measurableSet_Icc (a := (0 : ℝ)) (b := 1)) (fun r hr => ?_)
          rcases hr.1.eq_or_lt with rfl | hrpos
          · simp [H]
          · dsimp only
            rw [Real.norm_eq_abs, abs_mul]
            have hdec := hC₀ (α * r) (mul_pos hαpos hrpos)
            rw [Real.sqrt_mul hαpos.le] at hdec
            calc |H r| * |besselJ0 (α * r)|
                ≤ 2 * (C₀ / (Real.sqrt α * Real.sqrt r)) :=
                  mul_le_mul (hH_le2 r hr) hdec (abs_nonneg _) (by norm_num)
              _ = (2 * C₀ / Real.sqrt α) * (1 / Real.sqrt r) := by ring
      _ = (2 * C₀ / Real.sqrt α) * 2 := by
          rw [intervalIntegral.integral_const_mul, q154]
      _ = 4 * C₀ / Real.sqrt α := by ring
  have hterm2 : |(2 / (α ^ 2 * besselJ0 α ^ 2)) * ∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)| ≤
      (8 * C₀ / c₁) * (α * Real.sqrt α)⁻¹ := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (α ^ 2 * besselJ0 α ^ 2))]
    have hfac_le : 2 / (α ^ 2 * besselJ0 α ^ 2) ≤ 2 / (c₁ * α) := by
      have hJ0pos : 0 < besselJ0 α ^ 2 := sq_pos_of_ne_zero hJ0ne
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hc1_m, hαpos]
    calc 2 / (α ^ 2 * besselJ0 α ^ 2) * |∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)|
        ≤ (2 / (c₁ * α)) * (4 * C₀ / Real.sqrt α) :=
          mul_le_mul hfac_le hint_H (abs_nonneg _) (by positivity)
      _ = (8 * C₀ / c₁) * (α * Real.sqrt α)⁻¹ := by
          field_simp [hc₁pos.ne', hαpos.ne', (Real.sqrt_pos.mpr hαpos).ne']; ring
  calc |(2 / (α ^ 2 * besselJ0 α)) * (1 / g 1) -
        (2 / (α ^ 2 * besselJ0 α ^ 2)) * ∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)|
      ≤ |(2 / (α ^ 2 * besselJ0 α)) * (1 / g 1)| +
        |(2 / (α ^ 2 * besselJ0 α ^ 2)) * ∫ r in (0 : ℝ)..1, H r * besselJ0 (α * r)| :=
        abs_sub _ _
    _ ≤ (2 / Real.sqrt c₁) * (α * Real.sqrt α)⁻¹ + (8 * C₀ / c₁) * (α * Real.sqrt α)⁻¹ :=
        add_le_add hterm1 hterm2
    _ = (2 / Real.sqrt c₁ + 8 * C₀ / c₁) * (α * Real.sqrt α)⁻¹ := by ring

/-- Case 3 at `r = 0`: `id(r) = r`. -/
private lemma q156 :
    Summable (fun n => |besselATerm 1 (fun r => r) 0 n|) ∧
    HasSum (besselATerm 1 (fun r => r) 0) 0 := by
  let ε : ℕ → ℝ := fun k => 1 / ((k + 1 : ℕ) : ℝ)
  have hεpos : ∀ k, 0 < ε k := fun k => by dsimp [ε]; positivity
  let G : ℕ → ℝ → ℝ := fun k r => Real.sqrt (r ^ 2 + (ε k) ^ 2)
  have hG_pos : ∀ k r, 0 < r ^ 2 + (ε k) ^ 2 := fun k r => by
    have := hεpos k; positivity
  have hG_c2 : ∀ k, ContDiff ℝ 2 (G k) := fun k => by
    have h1 : ContDiff ℝ 2 (fun r : ℝ => r ^ 2 + (ε k) ^ 2) := (contDiff_id.pow 2).add contDiff_const
    exact h1.sqrt (fun r => (hG_pos k r).ne')
  have hG_deriv : ∀ k r, HasDerivAt (G k) (r / G k r) r := fun k r => by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + (ε k) ^ 2) (2 * r) r :=
      ((hasDerivAt_pow 2 r).add_const _).congr_deriv (by ring)
    refine (h1.sqrt (hG_pos k r).ne').congr_deriv ?_
    dsimp only [G]; field_simp [(Real.sqrt_pos.mpr (hG_pos k r)).ne']
  have hG_sum : ∀ k, HasSum (besselATerm 1 (G k) 0) (ε k) := by
    intro k
    let c : ℝ := 1 / (2 * G k 1)
    let f₀ : ℝ → ℝ := fun r => G k r - c * r ^ 2
    have hf0_c2 : ContDiffOn ℝ 2 f₀ (Set.Icc 0 1) :=
      ((hG_c2 k).sub (contDiff_const.mul (contDiff_id.pow 2))).contDiffOn
    have hf0_d : ∀ r, HasDerivAt f₀ (r / G k r - 2 * c * r) r := fun r =>
      ((hG_deriv k r).fun_sub ((hasDerivAt_pow 2 r).const_mul c)).congr_deriv (by ring)
    have hf0_dw : ∀ r ∈ Set.Icc (0 : ℝ) 1, derivWithin f₀ (Set.Icc 0 1) r = r / G k r - 2 * c * r :=
      fun r hr => (hf0_d r).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
    have hf0_0 : derivWithin f₀ (Set.Icc 0 1) 0 = 0 := by
      rw [hf0_dw 0 ⟨le_rfl, zero_le_one⟩]; simp
    have hf0_1 : derivWithin f₀ (Set.Icc 0 1) 1 = 0 := by
      rw [hf0_dw 1 ⟨zero_le_one, le_rfl⟩]
      have hG1ne : G k 1 ≠ 0 := (Real.sqrt_pos.mpr (hG_pos k 1)).ne'
      dsimp only [c]; field_simp [hG1ne]; ring
    have h0 := (q150 hf0_c2 hf0_0 hf0_1).2
    have hsq := q153.2.mul_left c
    have hadd := h0.add hsq
    have hG_eq : G k = fun r => f₀ r + c * r ^ 2 := by ext r; dsimp only [f₀]; ring
    have hterm_eq : besselATerm 1 (G k) 0 = fun n =>
        besselATerm 1 f₀ 0 n + c * besselATerm 1 (fun r => r ^ 2) 0 n := by
      ext n
      have hcsq : ContinuousOn (fun r : ℝ => c * r ^ 2) (Set.Icc 0 1) :=
        continuousOn_const.mul (continuousOn_pow 2)
      rw [hG_eq, q136 hf0_c2.continuousOn hcsq,
        q137 c (fun r => r ^ 2)]
    rw [hterm_eq]
    have hval : f₀ 0 + c * 0 = ε k := by
      simp [f₀, G, Real.sqrt_sq (hεpos k).le]
    rwa [hval] at hadd
  rcases q56 with ⟨C₀, hC₀pos, hC₀⟩
  rcases q57 with ⟨c₁, _, hc₁pos, _, hc₁⟩
  let M₀ : ℝ := 2 / Real.sqrt c₁ + 8 * C₀ / c₁
  let B : ℕ → ℝ := fun n => match n with
    | 0 => 4
    | m + 1 => M₀ * (besselJ1Zero m * Real.sqrt (besselJ1Zero m))⁻¹
  have hB_sum : Summable B := by
    rw [← summable_nat_add_iff 1]
    exact q151.mul_left M₀
  have hbound : ∀ k n, |besselATerm 1 (G k) 0 n| ≤ B n := by
    intro k n
    cases n with
    | zero =>
      dsimp only [B]
      rw [q134, q131, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hle2 : ∀ r ∈ Set.Icc (0 : ℝ) 1, |r * G k r| ≤ 2 := fun r hr => by
        rw [abs_mul, abs_of_nonneg hr.1, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hε1 : ε k ≤ 1 := by dsimp [ε]; exact div_le_one_of_le₀ (by exact_mod_cast Nat.succ_pos k) (by positivity)
        have hsq : r ^ 2 + (ε k) ^ 2 ≤ 4 := by nlinarith [hr.1, hr.2, hεpos k, hε1]
        have hG2 : G k r ≤ 2 := by
          have h : Real.sqrt (r ^ 2 + (ε k) ^ 2) ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hsq
          have h4 : Real.sqrt 4 = 2 := by norm_num
          linarith
        nlinarith [hr.1, hr.2, Real.sqrt_nonneg (r ^ 2 + (ε k) ^ 2)]
      have hint : |∫ r in (0 : ℝ)..1, r * G k r| ≤ 2 := by
        have hi : IntervalIntegrable (fun r => r * G k r) volume 0 1 :=
          (continuous_id.mul (hG_c2 k).continuous : Continuous (fun r => r * G k r)).intervalIntegrable 0 1
        calc |∫ r in (0 : ℝ)..1, r * G k r|
            = ‖∫ r in (0 : ℝ)..1, r * G k r‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ r in (0 : ℝ)..1, ‖r * G k r‖ := intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
          _ ≤ ∫ _ in (0 : ℝ)..1, (2 : ℝ) :=
              intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
                hi.norm intervalIntegrable_const (fun r hr => by simpa [Real.norm_eq_abs] using hle2 r hr)
          _ = 2 := by simp
      linarith
    | succ m =>
      exact q155 hC₀pos hc₁pos hC₀ (fun x hx h1 => (hc₁ x hx h1).1) (hεpos k) m
  have hunif : ∀ δ > 0, ∃ N : ℕ, ∀ k ≥ N, ∀ r ∈ Set.Icc (0 : ℝ) 1, |G k r - r| ≤ δ := by
    intro δ hδ
    rcases exists_nat_gt (1 / δ) with ⟨N, hN⟩
    refine ⟨N, fun k hk r hr => ?_⟩
    have hge : r ≤ G k r := by
      have h : Real.sqrt (r ^ 2) ≤ Real.sqrt (r ^ 2 + (ε k) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (ε k)])
      simpa [G, Real.sqrt_sq hr.1] using h
    have hle : G k r ≤ r + ε k := by
      have h : Real.sqrt (r ^ 2 + (ε k) ^ 2) ≤ Real.sqrt ((r + ε k) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hr.1, hεpos k])
      simpa [G, Real.sqrt_sq (by linarith [hr.1, hεpos k] : 0 ≤ r + ε k)] using h
    have hεδ : ε k ≤ δ := by
      dsimp only [ε]
      rw [div_le_iff₀ (by positivity)]
      have hN' : 1 / δ < ((k + 1 : ℕ) : ℝ) := by
        have hkN : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        push_cast; linarith
      have := (div_lt_iff₀ hδ).mp hN'
      linarith
    rw [abs_of_nonneg (by linarith)]; linarith
  have hpt : ∀ n, Tendsto (fun k => besselATerm 1 (G k) 0 n) atTop (𝓝 (besselATerm 1 (fun r => r) 0 n)) :=
    fun n => q152 (fun k => (hG_c2 k).continuous.continuousOn)
      continuousOn_id hunif n
  have hdom_lim : Tendsto (fun k => ∑' n, besselATerm 1 (G k) 0 n) atTop
      (𝓝 (∑' n, besselATerm 1 (fun r => r) 0 n)) :=
    tendsto_tsum_of_dominated_convergence hB_sum hpt (Filter.Eventually.of_forall fun k n => by
      rw [Real.norm_eq_abs]; exact hbound k n)
  have htsum_eq : (fun k => ∑' n, besselATerm 1 (G k) 0 n) = ε :=
    funext (fun k => (hG_sum k).tsum_eq)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    have h : ε = fun k : ℕ => 1 / ((k : ℝ) + 1) := by ext k; simp [ε]
    rw [h]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  have htsum_zero : ∑' n, besselATerm 1 (fun r => r) 0 n = 0 := by
    rw [htsum_eq] at hdom_lim
    exact tendsto_nhds_unique hdom_lim hε_lim
  have habs_lim : Summable (fun n => |besselATerm 1 (fun r => r) 0 n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hB_sum
    exact le_of_tendsto' (hpt n).abs (fun k => hbound k n)
  have hsum : HasSum (besselATerm 1 (fun r => r) 0) 0 := by
    have h := (Summable.of_abs habs_lim).hasSum
    rwa [htsum_zero] at h
  exact ⟨habs_lim, hsum⟩

private lemma q157 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Set.Icc 0 1)) :
    Summable (fun n => |besselATerm 1 f 0 n|) ∧ HasSum (besselATerm 1 f 0) (f 0) := by
  let c1 : ℝ := derivWithin f (Set.Icc 0 1) 0
  let c2 : ℝ := (derivWithin f (Set.Icc 0 1) 1 - c1) / 2
  let f₀ : ℝ → ℝ := fun r => f r - c1 * r - c2 * r ^ 2
  have hf0_c2 : ContDiffOn ℝ 2 f₀ (Set.Icc 0 1) :=
    (hf.sub (contDiff_const.mul contDiff_id).contDiffOn).sub
      (contDiff_const.mul (contDiff_id.pow 2)).contDiffOn
  obtain ⟨_, _, _, hf_dw, _, _, _⟩ := q140 hf
  have hf0_dw : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      derivWithin f₀ (Set.Icc 0 1) r = derivWithin f (Set.Icc 0 1) r - c1 - 2 * c2 * r := fun r hr => by
    have h1 : HasDerivWithinAt f₀
        (derivWithin f (Set.Icc 0 1) r - c1 * 1 - c2 * (↑2 * r ^ (2 - 1))) (Set.Icc 0 1) r :=
      ((hf_dw r hr).sub (((hasDerivAt_id r).const_mul c1).hasDerivWithinAt)).sub
        (((hasDerivAt_pow 2 r).const_mul c2).hasDerivWithinAt)
    have h1' : HasDerivWithinAt f₀ (derivWithin f (Set.Icc 0 1) r - c1 - 2 * c2 * r) (Set.Icc 0 1) r :=
      h1.congr_deriv (by ring)
    exact h1'.derivWithin (uniqueDiffOn_Icc zero_lt_one r hr)
  have hf0_0 : derivWithin f₀ (Set.Icc 0 1) 0 = 0 := by
    rw [hf0_dw 0 ⟨le_rfl, zero_le_one⟩]; dsimp only [c1]; ring
  have hf0_1 : derivWithin f₀ (Set.Icc 0 1) 1 = 0 := by
    rw [hf0_dw 1 ⟨zero_le_one, le_rfl⟩]; dsimp only [c2]; ring
  obtain ⟨habs0, hsum0⟩ := q150 hf0_c2 hf0_0 hf0_1
  obtain ⟨habs1, hsum1⟩ := q156
  obtain ⟨habs2, hsum2⟩ := q153
  have hf_eq : f = fun r => (f₀ r + c1 * r) + c2 * r ^ 2 := by ext r; dsimp only [f₀]; ring
  have hterm_eq : besselATerm 1 f 0 = fun n =>
      (besselATerm 1 f₀ 0 n + c1 * besselATerm 1 (fun r => r) 0 n) +
      c2 * besselATerm 1 (fun r => r ^ 2) 0 n := by
    ext n
    have hc1r : ContinuousOn (fun r : ℝ => c1 * r) (Set.Icc 0 1) :=
      continuousOn_const.mul continuousOn_id
    have hc2r2 : ContinuousOn (fun r : ℝ => c2 * r ^ 2) (Set.Icc 0 1) :=
      continuousOn_const.mul (continuousOn_pow 2)
    have hc_lin : ContinuousOn (fun r => f₀ r + c1 * r) (Set.Icc 0 1) :=
      hf0_c2.continuousOn.add hc1r
    rw [hf_eq, q136 hc_lin hc2r2,
      q136 hf0_c2.continuousOn hc1r,
      q137 c1 (fun r => r), q137 c2 (fun r => r ^ 2)]
  rw [hterm_eq]
  refine ⟨?_, ?_⟩
  · have hdom : Summable (fun n => |besselATerm 1 f₀ 0 n| + |c1| * |besselATerm 1 (fun r => r) 0 n| +
        |c2| * |besselATerm 1 (fun r => r ^ 2) 0 n|) :=
      (habs0.add (habs1.mul_left |c1|)).add (habs2.mul_left |c2|)
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hdom
    calc |(besselATerm 1 f₀ 0 n + c1 * besselATerm 1 (fun r => r) 0 n) +
          c2 * besselATerm 1 (fun r => r ^ 2) 0 n|
        ≤ |besselATerm 1 f₀ 0 n + c1 * besselATerm 1 (fun r => r) 0 n| +
          |c2 * besselATerm 1 (fun r => r ^ 2) 0 n| := abs_add_le _ _
      _ ≤ (|besselATerm 1 f₀ 0 n| + |c1 * besselATerm 1 (fun r => r) 0 n|) +
          |c2 * besselATerm 1 (fun r => r ^ 2) 0 n| := add_le_add (abs_add_le _ _) le_rfl
      _ = |besselATerm 1 f₀ 0 n| + |c1| * |besselATerm 1 (fun r => r) 0 n| +
          |c2| * |besselATerm 1 (fun r => r ^ 2) 0 n| := by rw [abs_mul, abs_mul]
  · have h := (hsum0.add (hsum1.mul_left c1)).add (hsum2.mul_left c2)
    have hval : (f₀ 0 + c1 * 0) + c2 * 0 = f 0 := by simp [f₀]
    rwa [hval] at h

private lemma q158 {a : ℝ} (ha : 0 < a) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Set.Icc 0 a)) :
    Summable (fun n => |besselATerm a f 0 n|) ∧ HasSum (besselATerm a f 0) (f 0) := by
  let g : ℝ → ℝ := fun t => f (a * t)
  have hg : ContDiffOn ℝ 2 g (Set.Icc 0 1) := by
    have hmul : ContDiffOn ℝ 2 (fun t : ℝ => a * t) (Set.Icc 0 1) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have hmaps : Set.MapsTo (fun t : ℝ => a * t) (Set.Icc 0 1) (Set.Icc 0 a) := fun t ht =>
      ⟨mul_nonneg ha.le ht.1, by nlinarith [ht.2]⟩
    exact hf.comp hmul hmaps
  obtain ⟨habs, hsum⟩ := q157 hg
  have hfeq : besselATerm a f 0 = besselATerm 1 g 0 := funext (q129 ha f)
  rw [hfeq]
  exact ⟨habs, by simpa [g] using hsum⟩

/-! ### Part (4): Benchmark `f = besselI0` -/

private lemma q159 (a : ℝ) (ha : 0 < a) :
    deriv besselI0 a = besselI1 a ∧ 0 < besselI1 a ∧
    besselACoeff a besselI0 0 = 2 * besselI1 a / a ∧
    (∀ n : ℕ, besselACoeff a besselI0 (n + 1) =
      2 * a * besselI1 a / (besselJ0 (besselJ1Zero n) * (a ^ 2 + (besselJ1Zero n) ^ 2))) ∧
    HasSum (besselATerm a besselI0 0) (besselI0 0) ∧
    HasSum (besselATerm a besselI0 a) (besselI0 a) := by
  refine ⟨(q28 a).deriv, q36 ha, ?_, ?_, ?_, ?_⟩
  · unfold besselACoeff weightedCoeff
    simp only [q121, mul_one, one_pow]
    have hnum : ∫ r in (0 : ℝ)..a, r * besselI0 r = a * besselI1 a := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ => q29 r)
        ((continuous_id.mul q32).intervalIntegrable 0 a)
      simpa using h
    have hden : ∫ r in (0 : ℝ)..a, (r : ℝ) = a ^ 2 / 2 := by simp
    rw [hnum, hden]
    field_simp [ha.ne']
  · intro n
    unfold besselACoeff weightedCoeff
    let j := besselJ1Zero n
    have hJ1 : besselJ1 (j / a * a) = 0 := by
      rw [div_mul_cancel₀ _ ha.ne']; exact q62 n
    have hnum : ∫ r in (0 : ℝ)..a, r * besselI0 r * besselAEigenfun a (n + 1) r =
        a * besselI1 a * besselJ0 j / (1 + (j / a) ^ 2) := by
      have h := q50 (a := a) (α := j / a) hJ1
      simpa [besselAEigenfun, besselAEig, j, div_mul_cancel₀ _ ha.ne'] using h
    have hden : ∫ r in (0 : ℝ)..a, r * (besselAEigenfun a (n + 1) r) ^ 2 =
        a ^ 2 / 2 * besselJ0 j ^ 2 := by
      have h := q46 (a := a) (α := j / a) hJ1
      simpa [besselAEigenfun, besselAEig, j, div_mul_cancel₀ _ ha.ne'] using h
    rw [hnum, hden]
    have hJ0ne : besselJ0 j ≠ 0 :=
      q45 (q61 n).le (q62 n)
    have hpos : a ^ 2 + j ^ 2 ≠ 0 := by positivity
    have hpos1 : 1 + (j / a) ^ 2 ≠ 0 := by positivity
    dsimp only [j] at hJ0ne hpos hpos1 ⊢
    field_simp [ha.ne', hJ0ne, hpos, hpos1]
  · exact (q158 ha q34.contDiffOn).2
  · exact (q142 ha (q34.of_le (by norm_num)).contDiffOn).2

/-! ### Section 5: Sharpness at `r = 0` via Banach-Steinhaus -/

private lemma q160 :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 0 ∧
      ¬ Summable (besselATerm 1 f 0) := by
  let p0 : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let p1 : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  let E : Submodule ℝ (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ) :=
    LinearMap.ker (BoundedContinuousFunction.evalCLM ℝ p0).toLinearMap ⊓
    LinearMap.ker (BoundedContinuousFunction.evalCLM ℝ p1).toLinearMap
  have hE_closed : IsClosed (E : Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)) := by
    have h0 : IsClosed ((LinearMap.ker (BoundedContinuousFunction.evalCLM ℝ p0).toLinearMap :
        Submodule ℝ (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)) :
        Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)) :=
      (isClosed_singleton (x := (0 : ℝ))).preimage (BoundedContinuousFunction.evalCLM ℝ p0).continuous
    have h1 : IsClosed ((LinearMap.ker (BoundedContinuousFunction.evalCLM ℝ p1).toLinearMap :
        Submodule ℝ (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)) :
        Set (BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ)) :=
      (isClosed_singleton (x := (0 : ℝ))).preimage (BoundedContinuousFunction.evalCLM ℝ p1).continuous
    exact h0.inter h1
  let _ : SeminormedAddCommGroup ↥E := inferInstance
  let _ : NormedSpace ℝ ↥E := inferInstance
  have : CompleteSpace ↥E := hE_closed.completeSpace_coe
  let extFn : ↥E → ℝ → ℝ := fun g r => g.1 (Set.projIcc 0 1 zero_le_one r)
  have hext_cont : ∀ g : ↥E, Continuous (extFn g) := fun g =>
    g.1.continuous.comp continuous_projIcc
  have hext_eq : ∀ (g : ↥E) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1), extFn g r = g.1 ⟨r, hr⟩ := fun g r hr => by
    dsimp only [extFn]; rw [Set.projIcc_of_mem zero_le_one hr]
  have hext_abs_le : ∀ (g : ↥E) (r : ℝ), |extFn g r| ≤ ‖g‖ := fun g r => by
    have h := BoundedContinuousFunction.norm_coe_le_norm g.1 (Set.projIcc 0 1 zero_le_one r)
    simpa [extFn, Real.norm_eq_abs] using h
  let Llin : ℕ → ↥E →ₗ[ℝ] ℝ := fun n =>
    { toFun := fun g => besselACoeff 1 (extFn g) (n + 1)
      map_add' := fun g₁ g₂ => by
        have hfeq : extFn (g₁ + g₂) = fun r => extFn g₁ r + extFn g₂ r := by ext r; rfl
        rw [← q134, ← q134, ← q134,
          hfeq, q136 (hext_cont g₁).continuousOn (hext_cont g₂).continuousOn]
      map_smul' := fun c g => by
        have hfeq : extFn (c • g) = fun r => c * extFn g r := by ext r; rfl
        rw [RingHom.id_apply, smul_eq_mul, ← q134, ← q134,
          hfeq, q137] }
  let L : ℕ → ↥E →L[ℝ] ℝ := fun n =>
    (Llin n).mkContinuous
      (2 / besselJ0 (besselJ1Zero n) ^ 2 *
        (∫ r in (0 : ℝ)..1, |besselJ0 (besselJ1Zero n * r)|))
      (fun g => by
        change ‖besselACoeff 1 (extFn g) (n + 1)‖ ≤ _
        rw [q132, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity : 0 ≤ 2 / besselJ0 (besselJ1Zero n) ^ 2)]
        have hJ0c : Continuous (fun r => besselJ0 (besselJ1Zero n * r)) :=
          q30.comp (continuous_const.mul continuous_id)
        have hi1 : IntervalIntegrable (fun r => r * extFn g r * besselJ0 (besselJ1Zero n * r)) volume 0 1 :=
          ((continuous_id.mul (hext_cont g)).mul hJ0c :
            Continuous (fun r => r * extFn g r * besselJ0 (besselJ1Zero n * r))).intervalIntegrable 0 1
        have hi2 : IntervalIntegrable (fun r => ‖g‖ * |besselJ0 (besselJ1Zero n * r)|) volume 0 1 :=
          (continuous_const.mul hJ0c.abs :
            Continuous (fun r => ‖g‖ * |besselJ0 (besselJ1Zero n * r)|)).intervalIntegrable 0 1
        have hint_le : |∫ r in (0 : ℝ)..1, r * extFn g r * besselJ0 (besselJ1Zero n * r)| ≤
            (∫ r in (0 : ℝ)..1, |besselJ0 (besselJ1Zero n * r)|) * ‖g‖ := by
          calc |∫ r in (0 : ℝ)..1, r * extFn g r * besselJ0 (besselJ1Zero n * r)|
              = ‖∫ r in (0 : ℝ)..1, r * extFn g r * besselJ0 (besselJ1Zero n * r)‖ :=
                (Real.norm_eq_abs _).symm
            _ ≤ ∫ r in (0 : ℝ)..1, ‖r * extFn g r * besselJ0 (besselJ1Zero n * r)‖ :=
                intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
            _ ≤ ∫ r in (0 : ℝ)..1, ‖g‖ * |besselJ0 (besselJ1Zero n * r)| := by
                apply intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1) hi1.norm hi2
                intro r hr
                rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hr.1]
                have h1 : r * |extFn g r| ≤ 1 * ‖g‖ :=
                  mul_le_mul hr.2 (hext_abs_le g r) (abs_nonneg _) zero_le_one
                rw [one_mul] at h1
                exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
            _ = (∫ r in (0 : ℝ)..1, |besselJ0 (besselJ1Zero n * r)|) * ‖g‖ := by
                rw [intervalIntegral.integral_const_mul, mul_comm]
        calc 2 / besselJ0 (besselJ1Zero n) ^ 2 *
              |∫ r in (0 : ℝ)..1, r * extFn g r * besselJ0 (besselJ1Zero n * r)|
            ≤ 2 / besselJ0 (besselJ1Zero n) ^ 2 *
              ((∫ r in (0 : ℝ)..1, |besselJ0 (besselJ1Zero n * r)|) * ‖g‖) :=
              mul_le_mul_of_nonneg_left hint_le (by positivity)
          _ = 2 / besselJ0 (besselJ1Zero n) ^ 2 *
              (∫ r in (0 : ℝ)..1, |besselJ0 (besselJ1Zero n * r)|) * ‖g‖ := by ring)
  -- Lower bound on ‖L n‖: ‖L n‖ ≥ const * √(besselJ1Zero n)
  rcases q56 with ⟨C₀, hC₀pos, hC₀⟩
  rcases q57 with ⟨c₁, c₂, hc₁pos, hc₁₂, hc_bd⟩
  have hc₂pos : 0 < c₂ := lt_of_lt_of_le hc₁pos hc₁₂
  let ε : ℝ := min (1 / 4) (c₁ / (8 * C₀ ^ 2))
  have hεpos : 0 < ε := lt_min (by norm_num) (by positivity)
  have hε4 : ε ≤ 1 / 4 := min_le_left _ _
  have hεc : ε ≤ c₁ / (8 * C₀ ^ 2) := min_le_right _ _
  let χ : ℝ → ℝ := fun r => max 0 (min 1 (min (r / ε) ((1 - r) / ε)))
  have hχ_cont : Continuous χ :=
    continuous_const.max (continuous_const.min
      ((continuous_id.div_const ε).min ((continuous_const.sub continuous_id).div_const ε)))
  have hχ0 : χ 0 = 0 := by
    have h1 : (0 : ℝ) / ε = 0 := zero_div ε
    simp [χ, h1]
  have hχ1 : χ 1 = 0 := by simp [χ]
  have hχ_nn : ∀ r, 0 ≤ χ r := fun r => le_max_left _ _
  have hχ_le1 : ∀ r, χ r ≤ 1 := fun r => max_le zero_le_one (min_le_left _ _)
  have hχ_mid : ∀ r ∈ Set.Icc ε (1 - ε), χ r = 1 := fun r hr => by
    have h1 : 1 ≤ r / ε := (one_le_div hεpos).mpr hr.1
    have h2 : 1 ≤ (1 - r) / ε := (one_le_div hεpos).mpr (by linarith [hr.2])
    have h3 : 1 ≤ min (r / ε) ((1 - r) / ε) := le_min h1 h2
    simp [χ, min_eq_left h3]
  have hnorm_lb : ∀ n : ℕ,
      (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt (besselJ1Zero n) ≤ ‖L n‖ := by
    intro n
    let α := besselJ1Zero n
    have hαpos : 0 < α := q61 n
    have hα2 : 2 ≤ α := by
      have := q64 n
      have : (0 : ℝ) ≤ (n : ℝ) * Real.pi := by positivity
      linarith
    have hJ1α : besselJ1 α = 0 := q62 n
    obtain ⟨hc1_m, hc2_m⟩ := hc_bd α hα2 hJ1α
    have hJ0ne : besselJ0 α ≠ 0 := q45 hαpos.le hJ1α
    have hJ0c : Continuous (fun r => besselJ0 (α * r)) :=
      q30.comp (continuous_const.mul continuous_id)
    -- Tail bounds on ∫ r * J₀(α r)²
    have hpt_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, r * besselJ0 (α * r) ^ 2 ≤ C₀ ^ 2 / α := fun r hr => by
      rcases hr.1.eq_or_lt with rfl | hrpos
      · simp; positivity
      · have hdec := hC₀ (α * r) (mul_pos hαpos hrpos)
        have hsq : besselJ0 (α * r) ^ 2 ≤ C₀ ^ 2 / (α * r) := by
          have h1 := mul_self_le_mul_self (abs_nonneg _) hdec
          rw [← sq, sq_abs, ← sq, div_pow, Real.sq_sqrt (mul_pos hαpos hrpos).le] at h1
          exact h1
        calc r * besselJ0 (α * r) ^ 2 ≤ r * (C₀ ^ 2 / (α * r)) :=
              mul_le_mul_of_nonneg_left hsq hrpos.le
          _ = C₀ ^ 2 / α := by field_simp [hrpos.ne', hαpos.ne']
    have hint_sq : ∀ a b : ℝ, IntervalIntegrable (fun r => r * besselJ0 (α * r) ^ 2) volume a b :=
      fun a b => (continuous_id.mul (hJ0c.pow 2) :
        Continuous (fun r => r * besselJ0 (α * r) ^ 2)).intervalIntegrable a b
    have htail1 : ∫ r in (0 : ℝ)..ε, r * besselJ0 (α * r) ^ 2 ≤ c₁ / (8 * α) := by
      calc ∫ r in (0 : ℝ)..ε, r * besselJ0 (α * r) ^ 2
          ≤ ∫ _ in (0 : ℝ)..ε, (C₀ ^ 2 / α) :=
            intervalIntegral.integral_mono_on hεpos.le (hint_sq 0 ε) intervalIntegrable_const
              (fun r hr => hpt_bd r ⟨hr.1, by linarith [hr.2, hε4]⟩)
        _ = ε * (C₀ ^ 2 / α) := by simp; ring
        _ ≤ (c₁ / (8 * C₀ ^ 2)) * (C₀ ^ 2 / α) := mul_le_mul_of_nonneg_right hεc (by positivity)
        _ = c₁ / (8 * α) := by field_simp [hC₀pos.ne', hαpos.ne']
    have htail2 : ∫ r in (1 - ε)..1, r * besselJ0 (α * r) ^ 2 ≤ c₁ / (8 * α) := by
      calc ∫ r in (1 - ε)..1, r * besselJ0 (α * r) ^ 2
          ≤ ∫ _ in (1 - ε)..1, (C₀ ^ 2 / α) :=
            intervalIntegral.integral_mono_on (by linarith) (hint_sq (1 - ε) 1) intervalIntegrable_const
              (fun r hr => hpt_bd r ⟨by linarith [hr.1, hε4], hr.2⟩)
        _ = ε * (C₀ ^ 2 / α) := by simp; ring
        _ ≤ (c₁ / (8 * C₀ ^ 2)) * (C₀ ^ 2 / α) := mul_le_mul_of_nonneg_right hεc (by positivity)
        _ = c₁ / (8 * α) := by field_simp [hC₀pos.ne', hαpos.ne']
    have htot_sq : ∫ r in (0 : ℝ)..1, r * besselJ0 (α * r) ^ 2 = besselJ0 α ^ 2 / 2 := by
      have h := q46 (a := 1) (α := α) (by simpa using hJ1α)
      simpa [mul_one, div_eq_inv_mul, mul_comm] using h
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hint_sq 0 ε) (hint_sq ε (1 - ε))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals (hint_sq 0 (1 - ε)) (hint_sq (1 - ε) 1)
    have hmid_sq : c₁ / (4 * α) ≤ ∫ r in ε..(1 - ε), r * besselJ0 (α * r) ^ 2 := by
      have hhalf : c₁ / (2 * α) ≤ besselJ0 α ^ 2 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [hc1_m]
      have harith : c₁ / (2 * α) - c₁ / (8 * α) - c₁ / (8 * α) = c₁ / (4 * α) := by ring
      linarith
    -- Construct witness φ ∈ E with ‖φ‖ ≤ 1
    let δ : ℝ := C₀ / Real.sqrt (α * ε)
    have hδpos : 0 < δ := by positivity
    let ψ : ℝ → ℝ := fun r => χ r * besselJ0 (α * r) / Real.sqrt (besselJ0 (α * r) ^ 2 + δ ^ 2)
    have hψ_cont : Continuous ψ :=
      (hχ_cont.mul hJ0c).div
        (Real.continuous_sqrt.comp ((hJ0c.pow 2).add continuous_const))
        (fun r => (Real.sqrt_pos.mpr (by positivity : 0 < besselJ0 (α * r) ^ 2 + δ ^ 2)).ne')
    let φ_bcf : BoundedContinuousFunction (Set.Icc (0 : ℝ) 1) ℝ :=
      BoundedContinuousFunction.mkOfCompact ⟨fun x => ψ x.1, hψ_cont.comp continuous_subtype_val⟩
    let φ : ↥E :=
      ⟨φ_bcf, ⟨by change φ_bcf p0 = 0; simp [φ_bcf, ψ, p0, hχ0],
               by change φ_bcf p1 = 0; simp [φ_bcf, ψ, p1, hχ1]⟩⟩
    have hφ_ext : ∀ r ∈ Set.Icc (0 : ℝ) 1, extFn φ r = ψ r := fun r hr => by
      rw [hext_eq φ r hr]; rfl
    have hφ_norm : ‖φ‖ ≤ 1 := by
      change ‖φ.1‖ ≤ 1
      rw [BoundedContinuousFunction.norm_le zero_le_one]
      intro x
      rw [Real.norm_eq_abs]
      change |ψ x.1| ≤ 1
      dsimp only [ψ]
      rw [abs_div, abs_mul, abs_of_nonneg (hχ_nn x.1), abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
      have hden_ge : |besselJ0 (α * x.1)| ≤ Real.sqrt (besselJ0 (α * x.1) ^ 2 + δ ^ 2) := by
        have h1 : Real.sqrt (besselJ0 (α * x.1) ^ 2) ≤ Real.sqrt (besselJ0 (α * x.1) ^ 2 + δ ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [sq_nonneg δ])
        rwa [Real.sqrt_sq_eq_abs] at h1
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      calc χ x.1 * |besselJ0 (α * x.1)| ≤ 1 * |besselJ0 (α * x.1)| :=
            mul_le_mul_of_nonneg_right (hχ_le1 x.1) (abs_nonneg _)
        _ = |besselJ0 (α * x.1)| := one_mul _
        _ ≤ Real.sqrt (besselJ0 (α * x.1) ^ 2 + δ ^ 2) := hden_ge
    have hLφ_ge : (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt α ≤ L n φ := by
      change (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt α ≤
        besselACoeff 1 (extFn φ) (n + 1)
      rw [q132]
      have hcongr_int : ∫ r in (0 : ℝ)..1, r * extFn φ r * besselJ0 (α * r) =
          ∫ r in (0 : ℝ)..1, r * ψ r * besselJ0 (α * r) := by
        refine intervalIntegral.integral_congr (fun r hr => ?_)
        rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hr
        rw [hφ_ext r hr]
      dsimp only [α] at hcongr_int ⊢
      rw [hcongr_int]
      have hint_ψ : ∀ a b : ℝ, IntervalIntegrable (fun r => r * ψ r * besselJ0 (α * r)) volume a b :=
        fun a b => ((continuous_id.mul hψ_cont).mul hJ0c :
          Continuous (fun r => r * ψ r * besselJ0 (α * r))).intervalIntegrable a b
      have hψ_nn : ∀ r ∈ Set.Icc (0 : ℝ) 1, 0 ≤ r * ψ r * besselJ0 (α * r) := fun r hr => by
        have heq : r * ψ r * besselJ0 (α * r) =
            r * χ r * besselJ0 (α * r) ^ 2 / Real.sqrt (besselJ0 (α * r) ^ 2 + δ ^ 2) := by
          dsimp only [ψ]; ring
        rw [heq]; exact div_nonneg (mul_nonneg (mul_nonneg hr.1 (hχ_nn r)) (sq_nonneg _)) (Real.sqrt_nonneg _)
      have hsp1 := intervalIntegral.integral_add_adjacent_intervals (hint_ψ 0 ε) (hint_ψ ε (1 - ε))
      have hsp2 := intervalIntegral.integral_add_adjacent_intervals (hint_ψ 0 (1 - ε)) (hint_ψ (1 - ε) 1)
      have hnn1 : 0 ≤ ∫ r in (0 : ℝ)..ε, r * ψ r * besselJ0 (α * r) :=
        intervalIntegral.integral_nonneg hεpos.le (fun r hr => hψ_nn r ⟨hr.1, by linarith [hr.2, hε4]⟩)
      have hnn2 : 0 ≤ ∫ r in (1 - ε)..1, r * ψ r * besselJ0 (α * r) :=
        intervalIntegral.integral_nonneg (by linarith) (fun r hr => hψ_nn r ⟨by linarith [hr.1, hε4], hr.2⟩)
      have hint_mid_ge : (Real.sqrt (α * ε) / (Real.sqrt 2 * C₀)) * (c₁ / (4 * α)) ≤
          ∫ r in ε..(1 - ε), r * ψ r * besselJ0 (α * r) := by
        have hpt_mid : ∀ r ∈ Set.Icc ε (1 - ε),
            (Real.sqrt (α * ε) / (Real.sqrt 2 * C₀)) * (r * besselJ0 (α * r) ^ 2) ≤
              r * ψ r * besselJ0 (α * r) := fun r hr => by
          have hrpos : 0 < r := lt_of_lt_of_le hεpos hr.1
          have hJ0_le : besselJ0 (α * r) ^ 2 ≤ δ ^ 2 := by
            have hdec := hC₀ (α * r) (mul_pos hαpos hrpos)
            have h1 := mul_self_le_mul_self (abs_nonneg _) hdec
            rw [← sq, sq_abs, ← sq, div_pow, Real.sq_sqrt (mul_pos hαpos hrpos).le] at h1
            have h2 : C₀ ^ 2 / (α * r) ≤ C₀ ^ 2 / (α * ε) :=
              div_le_div_of_nonneg_left (sq_nonneg C₀) (mul_pos hαpos hεpos)
                (mul_le_mul_of_nonneg_left hr.1 hαpos.le)
            have hδ2 : δ ^ 2 = C₀ ^ 2 / (α * ε) := by
              dsimp only [δ]; rw [div_pow, Real.sq_sqrt (mul_pos hαpos hεpos).le]
            linarith
          have hden_le : Real.sqrt (besselJ0 (α * r) ^ 2 + δ ^ 2) ≤ Real.sqrt 2 * δ := by
            have h1 : Real.sqrt (besselJ0 (α * r) ^ 2 + δ ^ 2) ≤ Real.sqrt (2 * δ ^ 2) :=
              Real.sqrt_le_sqrt (by linarith)
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hδpos.le] at h1
            exact h1
          have hinv_ge : Real.sqrt (α * ε) / (Real.sqrt 2 * C₀) ≤
              1 / Real.sqrt (besselJ0 (α * r) ^ 2 + δ ^ 2) := by
            have hrew : Real.sqrt (α * ε) / (Real.sqrt 2 * C₀) = 1 / (Real.sqrt 2 * δ) := by
              dsimp only [δ]
              field_simp [hC₀pos.ne', (Real.sqrt_pos.mpr (mul_pos hαpos hεpos)).ne',
                (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            rw [hrew]
            exact div_le_div_of_nonneg_left zero_le_one
              (Real.sqrt_pos.mpr (by positivity)) hden_le
          have hrew_ψ : r * ψ r * besselJ0 (α * r) =
              (1 / Real.sqrt (besselJ0 (α * r) ^ 2 + δ ^ 2)) * (r * besselJ0 (α * r) ^ 2) := by
            dsimp only [ψ]; rw [hχ_mid r hr]; ring
          rw [hrew_ψ]
          exact mul_le_mul_of_nonneg_right hinv_ge (mul_nonneg hrpos.le (sq_nonneg _))
        have hmono := intervalIntegral.integral_mono_on (by linarith [hε4])
          ((hint_sq ε (1 - ε)).const_mul (Real.sqrt (α * ε) / (Real.sqrt 2 * C₀)))
          (hint_ψ ε (1 - ε)) hpt_mid
        rw [intervalIntegral.integral_const_mul] at hmono
        exact le_trans (mul_le_mul_of_nonneg_left hmid_sq (by positivity)) hmono
      have hint_all_ge : (Real.sqrt (α * ε) / (Real.sqrt 2 * C₀)) * (c₁ / (4 * α)) ≤
          ∫ r in (0 : ℝ)..1, r * ψ r * besselJ0 (α * r) := by linarith
      have hfac_ge : 2 * α / c₂ ≤ 2 / besselJ0 α ^ 2 := by
        have hJ0pos : 0 < besselJ0 α ^ 2 := sq_pos_of_ne_zero hJ0ne
        rw [div_le_div_iff₀ hc₂pos hJ0pos]
        nlinarith [hc2_m]
      calc (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt α
          = (2 * α / c₂) * ((Real.sqrt (α * ε) / (Real.sqrt 2 * C₀)) * (c₁ / (4 * α))) := by
            rw [Real.sqrt_mul hαpos.le]
            have hsqα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hαpos.le
            field_simp [hαpos.ne', hC₀pos.ne', hc₂pos.ne',
              (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
            norm_num
        _ ≤ (2 / besselJ0 α ^ 2) * ∫ r in (0 : ℝ)..1, r * ψ r * besselJ0 (α * r) :=
            mul_le_mul hfac_ge hint_all_ge (by positivity) (by positivity)
    calc (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt α
        ≤ L n φ := hLφ_ge
      _ ≤ |L n φ| := le_abs_self _
      _ = ‖L n φ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖L n‖ * ‖φ‖ := (L n).le_opNorm φ
      _ ≤ ‖L n‖ * 1 := mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _)
      _ = ‖L n‖ := mul_one _
  -- Apply Banach-Steinhaus by contradiction
  by_contra hall
  push Not at hall
  have hpt_bdd : ∀ g : E, ∃ C : ℝ, ∀ n : ℕ, ‖L n g‖ ≤ C := by
    intro g
    have hsum : Summable (besselATerm 1 (extFn g) 0) :=
      hall (extFn g) (hext_cont g).continuousOn
        (by rw [hext_eq g 0 ⟨le_rfl, zero_le_one⟩]; exact g.2.1)
        (by rw [hext_eq g 1 ⟨zero_le_one, le_rfl⟩]; exact g.2.2)
    have hlim : Tendsto (fun n => L n g) atTop (𝓝 0) := by
      have h0 := hsum.tendsto_atTop_zero
      have hshift : Tendsto (fun n => besselATerm 1 (extFn g) 0 (n + 1)) atTop (𝓝 0) :=
        h0.comp (tendsto_add_atTop_nat 1)
      exact hshift.congr (fun n => q134 (extFn g) (n + 1))
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
    let S := (Finset.range (N + 1)).image (fun n => ‖L n g‖)
    have hSne : S.Nonempty := (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)).image _
    refine ⟨max 1 (S.sup' hSne id), fun n => ?_⟩
    by_cases hn : n < N + 1
    · have hmem : ‖L n g‖ ∈ S := Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr hn, rfl⟩
      exact le_trans (Finset.le_sup' (s := S) (f := id) hmem) (le_max_right _ _)
    · have hge : N ≤ n := by omega
      have hlt := hN n hge
      rw [dist_zero_right] at hlt
      exact le_trans hlt.le (le_max_left _ _)
  obtain ⟨C', hC'⟩ := banach_steinhaus hpt_bdd
  have hconst_pos : 0 < c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂) := by positivity
  let K : ℝ := (max 0 C' / (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) + 1) ^ 2
  obtain ⟨n, hn⟩ := Filter.tendsto_atTop_atTop.mp q65 K
  have hsqrt : max 0 C' / (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) + 1 ≤ Real.sqrt (besselJ1Zero n) := by
    have h1 := Real.sqrt_le_sqrt (hn n le_rfl)
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hgt : C' < (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt (besselJ1Zero n) := by
    have h1 : (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) *
        (max 0 C' / (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) + 1) =
        max 0 C' + c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂) := by
      field_simp [hconst_pos.ne']
    have h2 : max 0 C' + c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂) ≤
        (c₁ * Real.sqrt ε / (2 * Real.sqrt 2 * C₀ * c₂)) * Real.sqrt (besselJ1Zero n) := by
      rw [← h1]; exact mul_le_mul_of_nonneg_left hsqrt hconst_pos.le
    linarith [le_max_right (0 : ℝ) C']
  linarith [hnorm_lb n, hC' n]

private lemma q161 (a : ℝ) (ha : 0 < a) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 a) ∧ f 0 = 0 ∧ f a = 0 ∧
      ¬ Summable (besselATerm a f 0) := by
  obtain ⟨g, hg_cont, hg0, hg1, hdiv⟩ := q160
  refine ⟨fun r => g (r / a), ?_, by simp [hg0], by simp [div_self ha.ne', hg1], ?_⟩
  · refine hg_cont.comp (continuousOn_id.div_const a) (fun r hr => ?_)
    exact ⟨div_nonneg hr.1 ha.le, (div_le_one ha).mpr hr.2⟩
  · have hfeq : besselATerm a (fun r => g (r / a)) 0 = besselATerm 1 g 0 := by
      ext n
      rw [q129 ha]
      congr 1; ext t; simp [mul_div_cancel_left₀ t ha.ne']
    rwa [hfeq]

/-! ### Section 6: Question 2 generalizations (Fourier sine, Fourier cosine, Chebyshev) and assembly -/

private lemma q162 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    (HasSum (fourierSinTerm a f 0) (f 0) ↔ f 0 = 0) ∧
    (HasSum (fourierSinTerm a f a) (f a) ↔ f a = 0) :=
  ⟨q120 0 a 0 (fun _ => 1) (fourierSinEigenfun a) f
      (fun n => by simp [fourierSinEigenfun]),
   q120 0 a a (fun _ => 1) (fourierSinEigenfun a) f
      (fun n => by
        simp only [fourierSinEigenfun, mul_div_cancel_right₀ _ ha.ne']
        exact Real.sin_nat_mul_pi (n + 1))⟩

private lemma q163 (n : ℕ) (t : ℝ) :
    fourierCosEigenfun Real.pi n t = Real.cos ((n : ℝ) * t) := by
  simp only [fourierCosEigenfun]
  congr 1
  field_simp [Real.pi_ne_zero]

private lemma q164 (n : ℕ) (hn : n ≠ 0) :
    ∫ t in (0 : ℝ)..Real.pi, Real.cos ((n : ℝ) * t) ^ 2 = Real.pi / 2 := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  let P : ℝ → ℝ := fun t => t / 2 + Real.sin (2 * (n : ℝ) * t) / (4 * (n : ℝ))
  have hd : ∀ t : ℝ, HasDerivAt P (Real.cos ((n : ℝ) * t) ^ 2) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
      simpa using (hasDerivAt_id t).div_const 2
    have h2 : HasDerivAt (fun x : ℝ => 2 * (n : ℝ) * x) (2 * (n : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * (n : ℝ))
    have h3 := (h2.sin).div_const (4 * (n : ℝ))
    refine (h1.fun_add h3).congr_deriv ?_
    have hcos2 : Real.cos (2 * (n : ℝ) * t) = 2 * Real.cos ((n : ℝ) * t) ^ 2 - 1 := by
      rw [show 2 * (n : ℝ) * t = 2 * ((n : ℝ) * t) by ring, Real.cos_two_mul]
    rw [hcos2]
    field_simp [hn']; ring
  have hc : Continuous (fun t : ℝ => Real.cos ((n : ℝ) * t) ^ 2) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).pow 2
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 Real.pi)
  have hsin : Real.sin (2 * (n : ℝ) * Real.pi) = 0 := by
    rw [show 2 * (n : ℝ) * Real.pi = ((2 * n : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * n)
  simpa [P, hsin] using hftc

private lemma q165 (f : ℝ → ℝ) (x : ℝ) :
    fourierCosTerm Real.pi f x 0 = (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f t := by
  simp only [fourierCosTerm, weightedTerm, weightedCoeff, q163,
    Nat.cast_zero, zero_mul, Real.cos_zero, one_mul, mul_one, one_pow,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

private lemma q166 (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    fourierCosTerm Real.pi f x (n + 1) =
      ((2 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos (((n + 1 : ℕ) : ℝ) * t)) *
        Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
  simp only [fourierCosTerm, weightedTerm, weightedCoeff, q163, one_mul]
  rw [q164 (n + 1) (Nat.succ_ne_zero n)]
  field_simp [Real.pi_ne_zero]

private lemma q167 {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) (x : ℝ) (n : ℕ) :
    fourierCosTerm a f x n =
      fourierCosTerm Real.pi (fun t => f (a / Real.pi * t)) (Real.pi / a * x) n := by
  unfold fourierCosTerm weightedTerm weightedCoeff
  let c := a / Real.pi
  have hc : 0 < c := div_pos ha Real.pi_pos
  have heig : ∀ t : ℝ, fourierCosEigenfun a n (c * t) = fourierCosEigenfun Real.pi n t := fun t => by
    simp only [fourierCosEigenfun, c]
    congr 1; field_simp [ha.ne', Real.pi_ne_zero]
  have heig_x : fourierCosEigenfun a n x = fourierCosEigenfun Real.pi n (Real.pi / a * x) := by
    simp only [fourierCosEigenfun]
    congr 1; field_simp [ha.ne', Real.pi_ne_zero]
  have hnum : ∫ t in (0 : ℝ)..a, 1 * f t * fourierCosEigenfun a n t =
      c * ∫ t in (0 : ℝ)..Real.pi, 1 * f (c * t) * fourierCosEigenfun Real.pi n t := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => 1 * f t * fourierCosEigenfun a n t) (a := (0 : ℝ)) (b := Real.pi) (c := c) hc.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hca : c * Real.pi = a := div_mul_cancel₀ a Real.pi_ne_zero
    rw [hca] at hcomp
    have hrew : (fun t : ℝ => 1 * f (c * t) * fourierCosEigenfun a n (c * t)) =
        fun t => 1 * f (c * t) * fourierCosEigenfun Real.pi n t := by ext t; rw [heig t]
    rw [hrew] at hcomp
    have h2 := congrArg (c * ·) hcomp
    rw [← mul_assoc c c⁻¹, mul_inv_cancel₀ hc.ne', one_mul] at h2
    exact h2.symm
  have hden : ∫ t in (0 : ℝ)..a, 1 * fourierCosEigenfun a n t ^ 2 =
      c * ∫ t in (0 : ℝ)..Real.pi, 1 * fourierCosEigenfun Real.pi n t ^ 2 := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun t => 1 * fourierCosEigenfun a n t ^ 2) (a := (0 : ℝ)) (b := Real.pi) (c := c) hc.ne'
    simp only [mul_zero, smul_eq_mul] at hcomp
    have hca : c * Real.pi = a := div_mul_cancel₀ a Real.pi_ne_zero
    rw [hca] at hcomp
    have hrew : (fun t : ℝ => 1 * fourierCosEigenfun a n (c * t) ^ 2) =
        fun t => 1 * fourierCosEigenfun Real.pi n t ^ 2 := by ext t; rw [heig t]
    rw [hrew] at hcomp
    have h2 := congrArg (c * ·) hcomp
    rw [← mul_assoc c c⁻¹, mul_inv_cancel₀ hc.ne', one_mul] at h2
    exact h2.symm
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne', heig_x]

private lemma q168 {s : ℤ → ℂ} {L : ℂ}
    (hs : HasSum s L) (habs : Summable (fun k : ℤ => ‖s k‖)) :
    HasSum (fun n : ℕ => if n = 0 then s 0 else s (n : ℤ) + s (-(n : ℤ))) L := by
  let a : ℕ → ℂ := fun n => if n = 0 then s 0 else s (n : ℤ) + s (-(n : ℤ))
  have ha_summable : Summable a := by
    have hpos : Summable (fun n : ℕ => ‖s (n : ℤ)‖) :=
      habs.comp_injective Int.ofNat_injective
    have hneg : Summable (fun n : ℕ => ‖s (-(n : ℤ))‖) :=
      habs.comp_injective (fun m n h => Int.ofNat_injective (neg_inj.mp h))
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) (hpos.add hneg))
    dsimp only [a]
    split_ifs with h0
    · subst h0; simp
    · exact norm_add_le _ _
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), a n = ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), s k := by
    intro N
    induction N with
    | zero => simp [a]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hsplit : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hm1 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      have hm2 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
        simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hm2, Finset.sum_insert hm1]
      dsimp only [a]
      simp only [Nat.succ_ne_zero, ite_false]
      ring
  have hlim_Icc : Tendsto (fun N : ℕ => ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), s k) atTop (𝓝 L) := by
    have hIcc_atTop : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro A
      refine ⟨(A.sup (fun k : ℤ => k.natAbs)), fun N hN => ?_⟩
      intro k hk
      rw [Finset.mem_Icc]
      have hle : k.natAbs ≤ N := le_trans (Finset.le_sup (f := Int.natAbs) hk) hN
      have hle' : (k.natAbs : ℤ) ≤ (N : ℤ) := Int.ofNat_le.mpr hle
      constructor <;> omega
    exact hs.comp hIcc_atTop
  have hlim_a : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), a n) atTop (𝓝 (∑' n, a n)) :=
    (ha_summable.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  have hsum_eq : ∑' n, a n = L :=
    tendsto_nhds_unique hlim_a (hlim_Icc.congr (fun N => (hpart N).symm))
  rw [← hsum_eq]
  exact ha_summable.hasSum

private lemma q169 {f : ℝ → ℝ} (hf : ContDiffOn ℝ 1 f (Set.Icc 0 Real.pi)) :
    Summable (fun n => |fourierCosTerm Real.pi f 0 n|) ∧
    HasSum (fourierCosTerm Real.pi f 0) (f 0) ∧
    Summable (fun n => |fourierCosTerm Real.pi f Real.pi n|) ∧
    HasSum (fourierCosTerm Real.pi f Real.pi) (f Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h2pi : 0 < 2 * Real.pi := by positivity
  have : Fact (0 < 2 * Real.pi) := ⟨h2pi⟩
  have hneg_lt : -Real.pi < Real.pi := by linarith
  have hperiod : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let g : ℝ → ℝ := fun x => f |x|
  let gC : ℝ → ℂ := fun x => (g x : ℂ)
  have hg_cont : ContinuousOn g (Set.Icc (-Real.pi) Real.pi) := by
    refine hf.continuousOn.comp continuous_abs.continuousOn (fun x hx => ?_)
    exact ⟨abs_nonneg x, abs_le.mpr ⟨hx.1, hx.2⟩⟩
  have hgC_cont : ContinuousOn gC (Set.Icc (-Real.pi) Real.pi) :=
    Complex.continuous_ofReal.continuousOn.comp hg_cont (Set.mapsTo_univ _ _)
  have hgC_eq : gC (-Real.pi) = gC (-Real.pi + 2 * Real.pi) := by
    rw [hperiod]; simp [gC, g]
  let F : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi) gC,
     AddCircle.liftIoc_continuous hgC_eq (by rwa [hperiod])⟩
  have hF0 : F (0 : AddCircle (2 * Real.pi)) = (f 0 : ℂ) := by
    change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) gC ((0 : ℝ) : AddCircle (2 * Real.pi)) = (f 0 : ℂ)
    rw [AddCircle.liftIoc_coe_apply (by rw [hperiod]; exact ⟨by linarith, hpi.le⟩)]
    simp [gC, g]
  have hFpi : F ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (f Real.pi : ℂ) := by
    change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) gC ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) = (f Real.pi : ℂ)
    rw [AddCircle.liftIoc_coe_apply (by rw [hperiod]; exact ⟨by linarith, le_rfl⟩)]
    simp [gC, g, abs_of_pos hpi]
  -- Exact formula for fourierCoeff F k
  have hcoeff : ∀ k : ℤ,
      fourierCoeff F k = (((1 / Real.pi) * ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos ((k : ℝ) * x) : ℝ) : ℂ) := by
    intro k
    rw [fourierCoeff_eq_intervalIntegral F k (-Real.pi), hperiod]
    have hcongr : ∫ x in (-Real.pi)..Real.pi, @fourier (2 * Real.pi) (-k) x • F x =
        ∫ x in (-Real.pi)..Real.pi, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * gC x := by
      rw [intervalIntegral.integral_of_le hneg_lt.le, intervalIntegral.integral_of_le hneg_lt.le]
      refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
      have hFx : F x = gC x := by
        change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) gC (x : AddCircle (2 * Real.pi)) = gC x
        rw [AddCircle.liftIoc_coe_apply (by rwa [hperiod])]
      rw [hFx, smul_eq_mul, fourier_coe_apply]
      congr 1
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp [hpiC]
    rw [hcongr]
    have hexp_cont : Continuous (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
    have hint_l : IntervalIntegrable (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * gC x)
        volume (-Real.pi) 0 :=
      (hexp_cont.continuousOn.mul (hgC_cont.mono (Set.Icc_subset_Icc_right hpi.le))).intervalIntegrable_of_Icc (by linarith)
    have hint_r : IntervalIntegrable (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * gC x)
        volume 0 Real.pi :=
      (hexp_cont.continuousOn.mul (hgC_cont.mono (Set.Icc_subset_Icc_left (by linarith)))).intervalIntegrable_of_Icc hpi.le
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_l hint_r]
    have hleft : ∫ x in (-Real.pi)..0, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * gC x =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) := by
      have hneg := intervalIntegral.integral_comp_neg
        (f := fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * gC x) (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero] at hneg
      rw [← hneg]
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le hpi.le] at hx
      simp only [gC, g, abs_neg, abs_of_nonneg hx.1, Complex.ofReal_neg]
      congr 1; ring_nf
    have hright : ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * gC x =
        ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) := by
      refine intervalIntegral.integral_congr (fun x hx => ?_)
      rw [Set.uIcc_of_le hpi.le] at hx
      simp only [gC, g, abs_of_nonneg hx.1]
    rw [hleft, hright]
    have hi1 : IntervalIntegrable (fun x : ℝ => Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ)) volume 0 Real.pi :=
      ((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp hf.continuousOn (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc hpi.le
    have hi2 : IntervalIntegrable (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ)) volume 0 Real.pi :=
      (hexp_cont.continuousOn.mul
        (Complex.continuous_ofReal.continuousOn.comp hf.continuousOn (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc hpi.le
    rw [← intervalIntegral.integral_add hi1 hi2]
    have hsum_cos : (fun x : ℝ => Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ) +
        Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * (f x : ℂ)) =
        fun x => ((2 * (f x * Real.cos ((k : ℝ) * x)) : ℝ) : ℂ) := by
      ext x
      have hcos : Complex.cos ((k : ℂ) * (x : ℂ)) =
          (Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) + Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I)) / 2 := by
        rw [Complex.cos]; congr 2; ring
      have hre : (Real.cos ((k : ℝ) * x) : ℂ) = Complex.cos ((k : ℂ) * (x : ℂ)) := by
        push_cast; rfl
      rw [Complex.ofReal_mul, Complex.ofReal_mul, hre, hcos]
      push_cast; ring
    rw [hsum_cos, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]
    rw [Complex.real_smul]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  -- Summability of ‖fourierCoeff F k‖ via IBP + Parseval on odd extension of f'
  have hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) Real.pi) := uniqueDiffOn_Icc hpi
  let f' := derivWithin f (Set.Icc 0 Real.pi)
  have hf'_cont : ContinuousOn f' (Set.Icc 0 Real.pi) := hf.continuousOn_derivWithin hu le_rfl
  have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt f (f' x) x := fun x hx =>
    ((hf.differentiableOn one_ne_zero x ⟨hx.1.le, hx.2.le⟩).hasDerivWithinAt).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  let hC : ℝ → ℂ := fun x => if 0 ≤ x then (f' x : ℂ) else -((f' (-x) : ℝ) : ℂ)
  have hhC_memLp : MemLp hC 2 (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) := by
    rcases (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hf'_cont with ⟨M, hM⟩
    let f'ext : ℝ → ℝ := fun x => f' (Set.projIcc 0 Real.pi hpi.le x)
    have hf'ext_cont : Continuous f'ext :=
      hf'_cont.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
        (fun x => (Set.projIcc 0 Real.pi hpi.le x).2)
    let hCm : ℝ → ℂ := fun x => if 0 ≤ x then (f'ext x : ℂ) else -((f'ext (-x) : ℝ) : ℂ)
    have hhCm_meas : Measurable hCm :=
      Measurable.ite (measurableSet_Ici (a := (0 : ℝ)))
        (Complex.continuous_ofReal.comp hf'ext_cont).measurable
        ((Complex.continuous_ofReal.comp (hf'ext_cont.comp continuous_neg)).neg).measurable
    have hhC_ae_eq : hC =ᵐ[volume.restrict (Set.Ioc (-Real.pi) Real.pi)] hCm := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => ?_)
      dsimp only [hC, hCm, f'ext]
      split_ifs with h0
      · rw [Set.projIcc_of_mem hpi.le ⟨h0, hx.2⟩]
      · push Not at h0
        rw [Set.projIcc_of_mem hpi.le ⟨by linarith, by linarith [hx.1]⟩]
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (-Real.pi) Real.pi)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    refine MemLp.of_bound (hhCm_meas.aestronglyMeasurable.congr hhC_ae_eq.symm) M ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc (fun x hx => ?_)
    dsimp only [hC]
    split_ifs with h0
    · rw [Complex.norm_real]; exact hM x ⟨h0, hx.2⟩
    · push Not at h0
      rw [norm_neg, Complex.norm_real]
      exact hM (-x) ⟨by linarith, by linarith [hx.1]⟩
  have hparseval : Summable (fun k : ℤ => ‖fourierCoeffOn hneg_lt hC k‖ ^ 2) :=
    (hasSum_sq_fourierCoeffOn hneg_lt hhC_memLp).summable
  have hrel : ∀ k : ℤ, k ≠ 0 →
      ‖fourierCoeff F k‖ = (1 / |(k : ℝ)|) * ‖fourierCoeffOn hneg_lt hC k‖ := by
    intro k hk
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    -- IBP on [0, π]
    have hibp : ∫ x in (0 : ℝ)..Real.pi, f x * Real.cos ((k : ℝ) * x) =
        -(1 / (k : ℝ)) * ∫ x in (0 : ℝ)..Real.pi, f' x * Real.sin ((k : ℝ) * x) := by
      have hd : ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi,
          HasDerivAt (fun t => f t * (Real.sin ((k : ℝ) * t) / (k : ℝ)))
            (f' x * (Real.sin ((k : ℝ) * x) / (k : ℝ)) + f x * Real.cos ((k : ℝ) * x)) x := fun x hx => by
        have hs : HasDerivAt (fun t => Real.sin ((k : ℝ) * t) / (k : ℝ)) (Real.cos ((k : ℝ) * x)) x := by
          have h1 : HasDerivAt (fun t : ℝ => (k : ℝ) * t) (k : ℝ) x := by simpa using (hasDerivAt_id x).const_mul (k : ℝ)
          exact (h1.sin.div_const (k : ℝ)).congr_deriv (by field_simp [hkR])
        exact (hf_deriv x hx).fun_mul hs
      have hsc : Continuous (fun t : ℝ => Real.sin ((k : ℝ) * t) / (k : ℝ)) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const (k : ℝ)
      have hcc : Continuous (fun t : ℝ => Real.cos ((k : ℝ) * t)) :=
        Real.continuous_cos.comp (continuous_const.mul continuous_id)
      have hi1 : IntervalIntegrable (fun x => f' x * (Real.sin ((k : ℝ) * x) / (k : ℝ))) volume 0 Real.pi :=
        (hf'_cont.mul hsc.continuousOn).intervalIntegrable_of_Icc hpi.le
      have hi2 : IntervalIntegrable (fun x => f x * Real.cos ((k : ℝ) * x)) volume 0 Real.pi :=
        (hf.continuousOn.mul hcc.continuousOn).intervalIntegrable_of_Icc hpi.le
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpi.le
        (hf.continuousOn.mul hsc.continuousOn) hd (hi1.add hi2)
      have hsin_pi : Real.sin ((k : ℝ) * Real.pi) = 0 := Real.sin_int_mul_pi k
      simp [hsin_pi] at hftc
      rw [intervalIntegral.integral_add hi1 hi2] at hftc
      have hrew : ∫ x in (0 : ℝ)..Real.pi, f' x * (Real.sin ((k : ℝ) * x) / (k : ℝ)) =
          (1 / (k : ℝ)) * ∫ x in (0 : ℝ)..Real.pi, f' x * Real.sin ((k : ℝ) * x) := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
      linarith
    -- Compute fourierCoeffOn hneg_lt hC k
    have hhC_coeff : fourierCoeffOn hneg_lt hC k =
        (-Complex.I / (Real.pi : ℂ)) * ((∫ x in (0 : ℝ)..Real.pi, f' x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ) := by
      rw [fourierCoeffOn_eq_integral]
      have hsub : Real.pi - -Real.pi = 2 * Real.pi := by ring
      have hcongr : ∫ x in (-Real.pi)..Real.pi, @fourier (Real.pi - -Real.pi) (-k) x • hC x =
          ∫ x in (-Real.pi)..Real.pi, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * hC x := by
        refine intervalIntegral.integral_congr (fun x _ => ?_)
        rw [smul_eq_mul, fourier_coe_apply, hsub]
        congr 1
        have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        push_cast; field_simp [hpiC]
      rw [hcongr, hsub]
      have hexp_cont : Continuous (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      have hleft : ∫ x in (-Real.pi)..0, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * hC x =
          ∫ x in (0 : ℝ)..Real.pi, -Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (f' x : ℂ) := by
        have hneg := intervalIntegral.integral_comp_neg
          (f := fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * hC x) (a := (0 : ℝ)) (b := Real.pi)
        simp only [neg_zero] at hneg
        rw [← hneg, intervalIntegral.integral_of_le hpi.le, intervalIntegral.integral_of_le hpi.le]
        refine setIntegral_congr_fun measurableSet_Ioc (fun x hx => ?_)
        have hnot : ¬ (0 : ℝ) ≤ -x := by linarith [hx.1]
        simp only [hC, hnot, ite_false, neg_neg, Complex.ofReal_neg]
        ring_nf
      have hright : ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * hC x =
          ∫ x in (0 : ℝ)..Real.pi, Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * (f' x : ℂ) := by
        refine intervalIntegral.integral_congr (fun x hx => ?_)
        rw [Set.uIcc_of_le hpi.le] at hx
        simp only [hC, hx.1, ite_true]
      have hi_l : IntervalIntegrable (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * hC x)
          volume (-Real.pi) 0 := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
        have h1 := hhC_memLp.integrable one_le_two
        have h2 : Integrable hC (volume.restrict (Set.Ioc (-Real.pi) 0)) :=
          h1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hpi.le) le_rfl)
        exact h2.bdd_mul hexp_cont.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [show -(k : ℂ) * (x : ℂ) * Complex.I = ((-(k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
      have hi_r : IntervalIntegrable (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * hC x)
          volume 0 Real.pi := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi.le]
        have h1 := hhC_memLp.integrable one_le_two
        have h2 : Integrable hC (volume.restrict (Set.Ioc 0 Real.pi)) :=
          h1.mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (by linarith)) le_rfl)
        exact h2.bdd_mul hexp_cont.aestronglyMeasurable (ae_of_all _ fun x => by
          rw [show -(k : ℂ) * (x : ℂ) * Complex.I = ((-(k : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I])
      rw [← intervalIntegral.integral_add_adjacent_intervals hi_l hi_r, hleft, hright]
      have hi1 : IntervalIntegrable (fun x : ℝ => -Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (f' x : ℂ)) volume 0 Real.pi :=
        (((Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).neg).continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp hf'_cont (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc hpi.le
      have hi2 : IntervalIntegrable (fun x : ℝ => Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * (f' x : ℂ)) volume 0 Real.pi :=
        (hexp_cont.continuousOn.mul
          (Complex.continuous_ofReal.continuousOn.comp hf'_cont (Set.mapsTo_univ _ _))).intervalIntegrable_of_Icc hpi.le
      rw [← intervalIntegral.integral_add hi1 hi2]
      have hsum_sin : (fun x : ℝ => -Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I) * (f' x : ℂ) +
          Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) * (f' x : ℂ)) =
          fun x => (-2 * Complex.I) * ((f' x * Real.sin ((k : ℝ) * x) : ℝ) : ℂ) := by
        ext x
        have hsin : Complex.sin ((k : ℂ) * (x : ℂ)) =
            (Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) - Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) * Complex.I / 2 := by
          rw [Complex.sin]; congr 3; ring
        have hre : (Real.sin ((k : ℝ) * x) : ℂ) = Complex.sin ((k : ℂ) * (x : ℂ)) := by
          push_cast; rfl
        rw [Complex.ofReal_mul, hre, hsin]
        have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination (Complex.exp (-(k : ℂ) * (x : ℂ) * Complex.I) -
          Complex.exp ((k : ℂ) * (x : ℂ) * Complex.I)) * (f' x : ℂ) * hI2
      rw [hsum_sin, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, Complex.real_smul]
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    simp only [hcoeff k, hibp, hhC_coeff, Complex.norm_real, norm_mul, norm_div, norm_neg, Complex.norm_I,
      Real.norm_eq_abs, abs_one, abs_of_pos hpi]
    ring
  have hsummable_norm : Summable (fun k : ℤ => ‖fourierCoeff F k‖) := by
    have hinv_sq : Summable (fun k : ℤ => (1 / |(k : ℝ)|) ^ 2) := by
      have hnat : Summable (fun n : ℕ => (1 / (n : ℝ)) ^ 2) := by
        have h := Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
        exact h.congr (fun n => by simp [one_div])
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat.congr (fun n => by simp), hnat.congr (fun n => by simp)⟩
    have hdom : Summable (fun k : ℤ => ((1 / |(k : ℝ)|) ^ 2 + ‖fourierCoeffOn hneg_lt hC k‖ ^ 2) / 2 +
        (if k = 0 then ‖fourierCoeff F 0‖ else 0)) :=
      ((hinv_sq.add hparseval).div_const 2).add (hasSum_ite_eq (0 : ℤ) ‖fourierCoeff F 0‖).summable
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
    by_cases hk : k = 0
    · subst hk; simp; positivity
    · simp only [hk, ite_false, add_zero]
      rw [hrel k hk]
      nlinarith [sq_nonneg (1 / |(k : ℝ)| - ‖fourierCoeffOn hneg_lt hC k‖)]
  have hsummable_F : Summable (fourierCoeff F) := Summable.of_norm hsummable_norm
  -- Pointwise convergence at x = 0 and x = π
  have hpt0 := has_pointwise_sum_fourier_series_of_summable hsummable_F (0 : AddCircle (2 * Real.pi))
  have hptpi := has_pointwise_sum_fourier_series_of_summable hsummable_F ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
  rw [hF0] at hpt0
  rw [hFpi] at hptpi
  have hsym0 := q168 hpt0 (hsummable_norm.congr (fun k => by
    rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]))
  have hsympi := q168 hptpi (hsummable_norm.congr (fun k => by
    rw [norm_smul, fourier_apply, Circle.norm_coe, mul_one]))
  have hterm0 : ∀ n : ℕ,
      (if n = 0 then fourierCoeff F 0 • fourier 0 (0 : AddCircle (2 * Real.pi))
       else fourierCoeff F (n : ℤ) • fourier (n : ℤ) (0 : AddCircle (2 * Real.pi)) +
            fourierCoeff F (-(n : ℤ)) • fourier (-(n : ℤ)) (0 : AddCircle (2 * Real.pi))) =
      (fourierCosTerm Real.pi f 0 n : ℂ) := by
    intro n
    cases n with
    | zero =>
      simp only [ite_true, fourier_zero, smul_eq_mul, hcoeff 0, Int.cast_zero, zero_mul, Real.cos_zero,
        mul_one, q165]
    | succ m =>
      simp only [Nat.succ_ne_zero, ite_false, fourier_eval_zero, smul_eq_mul, mul_one,
        hcoeff ((m + 1 : ℕ) : ℤ), hcoeff (-((m + 1 : ℕ) : ℤ)), Int.cast_neg, Int.cast_natCast,
        neg_mul, Real.cos_neg, q166, mul_zero, Real.cos_zero, mul_one]
      push_cast; ring
  have htermpi : ∀ n : ℕ,
      (if n = 0 then fourierCoeff F 0 • fourier 0 ((Real.pi : ℝ) : AddCircle (2 * Real.pi))
       else fourierCoeff F (n : ℤ) • fourier (n : ℤ) ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) +
            fourierCoeff F (-(n : ℤ)) • fourier (-(n : ℤ)) ((Real.pi : ℝ) : AddCircle (2 * Real.pi))) =
      (fourierCosTerm Real.pi f Real.pi n : ℂ) := by
    intro n
    have hfourier_pi : ∀ k : ℤ, fourier (T := 2 * Real.pi) k ((Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
        (Real.cos ((k : ℝ) * Real.pi) : ℂ) := fun k => by
      rw [fourier_coe_apply]
      have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hexp : 2 * ↑Real.pi * Complex.I * ↑k * ↑Real.pi / ↑(2 * Real.pi) = ((k : ℝ) * Real.pi : ℝ) * Complex.I := by
        push_cast; field_simp [hpiC]
      rw [hexp, Complex.exp_mul_I]
      have hsin : Complex.sin (((k : ℝ) * Real.pi : ℝ) : ℂ) = 0 := by
        rw [← Complex.ofReal_sin, Real.sin_int_mul_pi k, Complex.ofReal_zero]
      rw [hsin, zero_mul, add_zero, ← Complex.ofReal_cos]
    cases n with
    | zero =>
      simp only [ite_true, fourier_zero, smul_eq_mul, hcoeff 0, Int.cast_zero, zero_mul, Real.cos_zero,
        mul_one, q165]
    | succ m =>
      simp only [Nat.succ_ne_zero, ite_false, smul_eq_mul, hfourier_pi,
        hcoeff ((m + 1 : ℕ) : ℤ), hcoeff (-((m + 1 : ℕ) : ℤ)), Int.cast_neg, Int.cast_natCast,
        neg_mul, Real.cos_neg, q166]
      push_cast; ring
  have hsum0 : HasSum (fourierCosTerm Real.pi f 0) (f 0) := by
    have hC := Complex.reCLM.hasSum (hsym0.congr_fun (fun n => (hterm0 n).symm))
    simpa using hC
  have hsumpi : HasSum (fourierCosTerm Real.pi f Real.pi) (f Real.pi) := by
    have hC := Complex.reCLM.hasSum (hsympi.congr_fun (fun n => (htermpi n).symm))
    simpa using hC
  have habs0 : Summable (fun n => |fourierCosTerm Real.pi f 0 n|) := by
    have hnat : Summable (fun n : ℕ => 2 * ‖fourierCoeff F (n : ℤ)‖) :=
      (hsummable_norm.comp_injective Int.ofNat_injective).mul_left 2
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) hnat
    cases n with
    | zero =>
      rw [q165, Int.ofNat_zero, hcoeff 0, Complex.norm_real, Real.norm_eq_abs]
      simp only [Int.cast_zero, zero_mul, Real.cos_zero, mul_one]
      linarith [abs_nonneg ((1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, f t)]
    | succ m =>
      rw [q166, hcoeff ((m + 1 : ℕ) : ℤ), Complex.norm_real, Real.norm_eq_abs]
      simp only [Int.cast_natCast, mul_zero, Real.cos_zero, mul_one]
      rw [show 2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos (((m + 1 : ℕ) : ℝ) * t) =
        2 * (1 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos (((m + 1 : ℕ) : ℝ) * t)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have habspi : Summable (fun n => |fourierCosTerm Real.pi f Real.pi n|) := by
    refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) habs0
    cases n with
    | zero => rw [q165, q165]
    | succ m =>
      rw [q166, q166, mul_zero, Real.cos_zero, mul_one,
        abs_mul]
      have hle1 : |Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi)| ≤ 1 := Real.abs_cos_le_one _
      calc |2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos (((m + 1 : ℕ) : ℝ) * t)| *
            |Real.cos (((m + 1 : ℕ) : ℝ) * Real.pi)|
          ≤ |2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos (((m + 1 : ℕ) : ℝ) * t)| * 1 :=
            mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
        _ = |2 / Real.pi * ∫ t in (0 : ℝ)..Real.pi, f t * Real.cos (((m + 1 : ℕ) : ℝ) * t)| := mul_one _
  exact ⟨habs0, hsum0, habspi, hsumpi⟩

private lemma q170 (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ)
    (hf : ContDiffOn ℝ 1 f (Set.Icc 0 a)) :
    Summable (fun n => |fourierCosTerm a f 0 n|) ∧
    HasSum (fourierCosTerm a f 0) (f 0) ∧
    Summable (fun n => |fourierCosTerm a f a n|) ∧
    HasSum (fourierCosTerm a f a) (f a) := by
  let g : ℝ → ℝ := fun t => f (a / Real.pi * t)
  have hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi) := by
    have hmul : ContDiffOn ℝ 1 (fun t : ℝ => a / Real.pi * t) (Set.Icc 0 Real.pi) :=
      (contDiff_const.mul contDiff_id).contDiffOn
    have hmaps : Set.MapsTo (fun t : ℝ => a / Real.pi * t) (Set.Icc 0 Real.pi) (Set.Icc 0 a) := fun t ht =>
      ⟨mul_nonneg (div_nonneg ha.le Real.pi_pos.le) ht.1, by
        calc a / Real.pi * t ≤ a / Real.pi * Real.pi :=
              mul_le_mul_of_nonneg_left ht.2 (div_nonneg ha.le Real.pi_pos.le)
          _ = a := div_mul_cancel₀ a Real.pi_ne_zero⟩
    exact hf.comp hmul hmaps
  obtain ⟨habs0, hsum0, habspi, hsumpi⟩ := q169 hg
  have hfeq0 : fourierCosTerm a f 0 = fourierCosTerm Real.pi g 0 := by
    ext n; simpa [g] using q167 ha f 0 n
  have hfeqa : fourierCosTerm a f a = fourierCosTerm Real.pi g Real.pi := by
    ext n; simpa [g, div_mul_cancel₀ _ ha.ne'] using q167 ha f a n
  rw [hfeq0, hfeqa]
  exact ⟨habs0, by simpa [g] using hsum0, habspi, by simpa [g, div_mul_cancel₀ a Real.pi_ne_zero] using hsumpi⟩

private lemma q171 (f : ℝ → ℝ) (hf : ContDiffOn ℝ 1 f (Set.Icc (-1) 1)) :
    Summable (fun n => |chebyshevTerm f 1 n|) ∧
    HasSum (chebyshevTerm f 1) (f 1) ∧
    Summable (fun n => |chebyshevTerm f (-1) n|) ∧
    HasSum (chebyshevTerm f (-1)) (f (-1)) := by
  let g : ℝ → ℝ := fun θ => f (Real.cos θ)
  have hg : ContDiffOn ℝ 1 g (Set.Icc 0 Real.pi) :=
    hf.comp Real.contDiff_cos.contDiffOn (fun θ _ => ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  have hterm_eq : ∀ (x θ : ℝ), x = Real.cos θ →
      chebyshevTerm f x = fourierCosTerm Real.pi g θ := by
    intro x θ hx
    ext n
    unfold chebyshevTerm fourierCosTerm weightedTerm weightedCoeff
    have hnum : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2)⁻¹ * f t * chebyshevEigenfun n t =
        ∫ φ in (0 : ℝ)..Real.pi, 1 * g φ * fourierCosEigenfun Real.pi n φ := by
      have h1 : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2)⁻¹ * f t * chebyshevEigenfun n t =
          ∫ t in (-1 : ℝ)..1, (f t * chebyshevEigenfun n t) * Real.sqrt (1 - t ^ 2)⁻¹ := by
        congr 1; ext t; ring
      rw [h1, ← Polynomial.Chebyshev.integral_measureT,
        Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
      congr 1; ext φ
      simp only [g, chebyshevEigenfun, q163, one_mul,
        Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    have hden : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2)⁻¹ * (chebyshevEigenfun n t) ^ 2 =
        ∫ φ in (0 : ℝ)..Real.pi, 1 * (fourierCosEigenfun Real.pi n φ) ^ 2 := by
      have h1 : ∫ t in (-1 : ℝ)..1, Real.sqrt (1 - t ^ 2)⁻¹ * (chebyshevEigenfun n t) ^ 2 =
          ∫ t in (-1 : ℝ)..1, (chebyshevEigenfun n t) ^ 2 * Real.sqrt (1 - t ^ 2)⁻¹ := by
        congr 1; ext t; ring
      rw [h1, ← Polynomial.Chebyshev.integral_measureT,
        Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
      congr 1; ext φ
      simp only [chebyshevEigenfun, q163, one_mul,
        Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
    have heig : chebyshevEigenfun n x = fourierCosEigenfun Real.pi n θ := by
      rw [hx, chebyshevEigenfun, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast, q163]
    rw [hnum, hden, heig]
  obtain ⟨habs0, hsum0, habspi, hsumpi⟩ := q170 Real.pi Real.pi_pos g hg
  rw [hterm_eq 1 0 Real.cos_zero.symm, hterm_eq (-1) Real.pi Real.cos_pi.symm]
  exact ⟨habs0, by simpa [g, Real.cos_zero] using hsum0, habspi, by simpa [g, Real.cos_pi] using hsumpi⟩

/-- Full proof of `OMA.S_mo_266461.main`. -/
theorem q172 :
    (StrictMono besselJ1Zero ∧
      Set.range besselJ1Zero = besselJ1PosZeros ∧
      Filter.Tendsto besselJ1Zero Filter.atTop Filter.atTop) ∧
    (∀ a : ℝ, 0 < a →
      (∀ n : ℕ, ∀ r : ℝ,
        deriv (fun t => t * deriv (besselAEigenfun a n) t) r +
          (besselAEig a n) ^ 2 * r * besselAEigenfun a n r = 0) ∧
      (∀ n : ℕ, deriv (besselAEigenfun a n) a = 0) ∧
      (∀ m n : ℕ, m ≠ n →
        ∫ r in (0 : ℝ)..a, r * besselAEigenfun a m r * besselAEigenfun a n r = 0) ∧
      (∀ n : ℕ, 0 < ∫ r in (0 : ℝ)..a, r * (besselAEigenfun a n r) ^ 2) ∧
      (∀ n : ℕ, ∀ r : ℝ, 0 < r →
        deriv (fun t => t * deriv (besselBEigenfun a n) t) r +
          ((besselBEig a n) ^ 2 * r - 1 / r) * besselBEigenfun a n r = 0) ∧
      (∀ n : ℕ, besselBEigenfun a n 0 = 0 ∧ besselBEigenfun a n a = 0) ∧
      (∀ m n : ℕ, m ≠ n →
        ∫ r in (0 : ℝ)..a, r * besselBEigenfun a m r * besselBEigenfun a n r = 0) ∧
      (∀ n : ℕ, 0 < ∫ r in (0 : ℝ)..a, r * (besselBEigenfun a n r) ^ 2)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ,
      (HasSum (besselBTerm a f 0) (f 0) ↔ f 0 = 0) ∧
      (HasSum (besselBTerm a f a) (f a) ↔ f a = 0)) ∧
    (∀ a : ℝ, 0 < a →
      ¬ HasSum (besselBTerm a besselI0 0) (besselI0 0) ∧
      ¬ HasSum (besselBTerm a besselI0 a) (besselI0 a)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc 0 a) →
      Summable (fun n => |besselATerm a f a n|) ∧
      HasSum (besselATerm a f a) (f a)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, ContDiffOn ℝ 2 f (Set.Icc 0 a) →
      Summable (fun n => |besselATerm a f 0 n|) ∧
      HasSum (besselATerm a f 0) (f 0)) ∧
    (∀ a : ℝ, 0 < a →
      deriv besselI0 a = besselI1 a ∧ 0 < besselI1 a ∧
      besselACoeff a besselI0 0 = 2 * besselI1 a / a ∧
      (∀ n : ℕ, besselACoeff a besselI0 (n + 1) =
        2 * a * besselI1 a / (besselJ0 (besselJ1Zero n) * (a ^ 2 + (besselJ1Zero n) ^ 2))) ∧
      HasSum (besselATerm a besselI0 0) (besselI0 0) ∧
      HasSum (besselATerm a besselI0 a) (besselI0 a)) ∧
    (∀ a : ℝ, 0 < a →
      ∃ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 a) ∧ f 0 = 0 ∧ f a = 0 ∧
        ¬ Summable (besselATerm a f 0)) ∧
    (∀ (p q x₀ : ℝ) (w : ℝ → ℝ) (φ : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n : ℕ, φ n x₀ = 0) →
      (HasSum (weightedTerm p q w φ f x₀) (f x₀) ↔ f x₀ = 0)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ,
      (HasSum (fourierSinTerm a f 0) (f 0) ↔ f 0 = 0) ∧
      (HasSum (fourierSinTerm a f a) (f a) ↔ f a = 0)) ∧
    (∀ a : ℝ, 0 < a → ∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc 0 a) →
      Summable (fun n => |fourierCosTerm a f 0 n|) ∧
      HasSum (fourierCosTerm a f 0) (f 0) ∧
      Summable (fun n => |fourierCosTerm a f a n|) ∧
      HasSum (fourierCosTerm a f a) (f a)) ∧
    (∀ f : ℝ → ℝ, ContDiffOn ℝ 1 f (Set.Icc (-1) 1) →
      Summable (fun n => |chebyshevTerm f 1 n|) ∧
      HasSum (chebyshevTerm f 1) (f 1) ∧
      Summable (fun n => |chebyshevTerm f (-1) n|) ∧
      HasSum (chebyshevTerm f (-1)) (f (-1))) :=
  ⟨⟨q63, q66, q65⟩,
   q124,
   q125,
   q126,
   fun _ ha _ hf => q142 ha hf,
   fun _ ha _ hf => q158 ha hf,
   q159,
   q161,
   q120,
   q162,
   q170,
   q171⟩

end OMA.P_mo_266461

theorem OMA.solution : type_of% @OMA.S_mo_266461.main :=
  OMA.P_mo_266461.q172
