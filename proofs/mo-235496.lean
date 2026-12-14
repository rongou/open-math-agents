import OMAStatements.S_mo_235496
import Mathlib
open OMA.S_mo_235496
open Filter Finset
open scoped Topology BigOperators

private def LC (u : ℤ → ℝ) : Prop :=
  (∀ i, 0 ≤ u i) ∧ ∀ i j, i + 2 ≤ j → u i * u j ≤ u (i+1) * u (j-1)

private lemma lc_mix {u : ℤ → ℝ} (hu : LC u) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    LC (fun i => a * u i + b * u (i+1)) := by
  refine ⟨fun i => by positivity [hu.1 i, hu.1 (i+1)], ?_⟩
  intro i j hij
  have h₀ := hu.2 i j hij
  have h₁ := hu.2 (i+1) (j+1) (by omega)
  have h₂ := hu.2 i (j+1) (by omega)
  have h₃ : u (i+1) * u j ≤ u (i+2) * u (j-1) := by
    rcases eq_or_lt_of_le hij with he | he
    · have h : j-1 = i+1 := by omega
      rw [h, ← he, mul_comm]
    · have h : i+1+1 = i+2 := by omega
      simpa only [h] using hu.2 (i+1) j (by omega)
  have h₄ : u i * u (j+1) ≤ u (i+1) * u j := by simpa using h₂
  have hj : j-1+1=j := by omega
  have hi : i+1+1=i+2 := by omega
  have hh : j+1-1=j := by omega
  rw [hi, hh] at h₁
  dsimp only
  rw [hj, hi]
  nlinarith [mul_nonneg (sq_nonneg a) (sub_nonneg.mpr h₀),
    mul_nonneg (sq_nonneg b) (sub_nonneg.mpr h₁),
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h₄),
    mul_nonneg (mul_nonneg ha hb) (sub_nonneg.mpr h₃)]

private lemma lc_restrict {u : ℤ → ℝ} (hu : LC u) (N : ℤ) :
    LC (fun i => if 0 < i ∧ i < N then u i else 0) := by
  refine ⟨fun i => by dsimp only; split <;> first | exact hu.1 i | exact le_rfl, ?_⟩
  intro i j hij
  by_cases hi : 0 < i ∧ i < N <;> by_cases hj : 0 < j ∧ j < N
  · have hi' : 0 < i+1 ∧ i+1 < N := by omega
    have hj' : 0 < j-1 ∧ j-1 < N := by omega
    simpa only [if_pos hi, if_pos hj, if_pos hi', if_pos hj'] using hu.2 i j hij
  all_goals
    dsimp only
    simp only [hi, hj, if_false, zero_mul, mul_zero]
    exact mul_nonneg (by split <;> first | apply hu.1 | exact le_rfl)
      (by split <;> first | apply hu.1 | exact le_rfl)

private lemma lc_step {u : ℤ → ℝ} (hu : LC u) (N : ℤ) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    LC (fun i => if 0 < i ∧ i < N then
      u i + (s*(1-s)) * (u (i-1) + u (i+1) - 2*u i) else 0) := by
  have v := lc_mix (lc_mix hu s (1-s) hs (sub_nonneg.mpr hs')) (1-s) s (sub_nonneg.mpr hs') hs
  have w : LC (fun i => (1-s) * (s * u (i-1) + (1-s)*u i) +
      s * (s*u i + (1-s)*u (i+1))) := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · simpa only [sub_add_cancel] using v.1 (i-1)
    · have h := v.2 (i-1) (j-1) (by omega)
      have hi : i-1+1=i := by omega
      have hj : j-1+1=j := by omega
      simpa only [hi, hj, sub_add_cancel, add_sub_cancel_right] using h
  convert lc_restrict w N using 2
  split <;> ring

private lemma lc_delta (j : ℤ) (a : ℝ) (ha : 0 ≤ a) :
    LC (fun i => if i = j then a else 0) := by
  constructor
  · intro i
    dsimp only
    split <;> first | exact ha | exact le_rfl
  · intro i k hik
    have h : (if i = j then a else 0) * (if k = j then a else 0) = 0 := by
      split <;> split <;> first | omega | simp_all
    dsimp only
    rw [h]
    exact mul_nonneg (by split <;> first | exact ha | exact le_rfl)
      (by split <;> first | exact ha | exact le_rfl)
private noncomputable def mode (k : ℤ) (x y : ℝ) :=
  2 * Real.sin ((k:ℝ)*x) * Real.sin ((k:ℝ)*y)

private noncomputable def mesh (N : ℕ) : ℝ := Real.pi / N

private noncomputable def eig (N : ℕ) (k : ℤ) :=
  4 * Real.sin ((k:ℝ)*mesh N/2)^2

private lemma mode_cos (k : ℤ) (x y : ℝ) :
    mode k x y = Real.cos ((k:ℝ)*(x-y)) - Real.cos ((k:ℝ)*(x+y)) := by
  rw [mul_sub, mul_add, Real.cos_sub, Real.cos_add]
  unfold mode
  ring

private lemma grid_succ (N : ℕ) (k i j : ℤ) :
    mode k ((i+1:ℤ)*mesh N) (j*mesh N) +
      mode k ((i-1:ℤ)*mesh N) (j*mesh N) -
      2 * mode k (i*mesh N) (j*mesh N) =
      - eig N k * mode k (i*mesh N) (j*mesh N) := by
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul]
  simp only [mode, mul_add, mul_sub, Real.sin_add, Real.sin_sub, eig]
  rw [show (k:ℝ)*mesh N = 2*((k:ℝ)*mesh N/2) by ring, Real.cos_two_mul]
  rw [show 2*((k:ℝ)*mesh N/2)/2 = (k:ℝ)*mesh N/2 by ring]
  linear_combination
    (8 * Real.sin ((k:ℝ)*((i:ℝ)*mesh N)) * Real.sin ((k:ℝ)*((j:ℝ)*mesh N))) *
      Real.sin_sq_add_cos_sq ((k:ℝ)*mesh N/2)

private lemma grid_sum_cos (N : ℕ) (hN : 0 < N) (i : ℤ)
    (hi : -(2*(N:ℤ)) < i ∧ i < 2*(N:ℤ)) :
    ∑ k ∈ Ico (-(N:ℤ)) N, Real.cos ((k:ℝ)*((i:ℝ)*mesh N)) =
      if i = 0 then (2*N:ℕ) else 0 := by
  classical
  by_cases hz : i = 0
  · subst i
    simp [Int.card_Ico, show ((N:ℤ)+(N:ℤ)).toNat = N+N by omega, two_mul]
  simp only [if_neg hz]
  let a : ℂ := (↑((i:ℝ)*mesh N) : ℂ)*Complex.I
  let z := Complex.exp a
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hp : Real.pi ≠ 0 := Real.pi_ne_zero
  have harg (k : ℤ) : (↑k:ℂ)*a =
      (↑((k:ℝ)*((i:ℝ)*mesh N)) : ℂ)*Complex.I := by dsimp [a]; push_cast; ring
  have hz1 : z ≠ 1 := by
    intro h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
    have hh := congrArg Complex.im hm
    simp [a, Complex.mul_im] at hh
    have ee : (i:ℤ) = 2 * (N:ℤ) * m := by
      exact_mod_cast (show (i:ℝ) = 2 * (N:ℝ) * (m:ℝ) by
        dsimp [mesh] at hh
        field_simp at hh
        linarith)
    have hn' : (0:ℤ) < N := by exact_mod_cast hN
    rcases lt_trichotomy m 0 with hm' | hm' | hm'
    · have hhh := mul_le_mul_of_nonneg_left (show m ≤ -1 by omega)
          (show 0 ≤ 2*(N:ℤ) by omega)
      omega
    · simp [hm'] at ee
      contradiction
    · have hhh := mul_le_mul_of_nonneg_left (show 1 ≤ m by omega)
          (show 0 ≤ 2*(N:ℤ) by omega)
      omega
  have hzp : z^(2*N) = 1 := by
    rw [← Complex.exp_nat_mul]
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨i, ?_⟩
    simp only [a, mesh, Nat.cast_mul, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_intCast, Complex.ofReal_natCast]
    have hnC : (N:ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp
    <;> ring
  have hs : ∑ k ∈ Ico (-(N:ℤ)) N, Complex.exp ((↑k:ℂ)*a) = 0 := by
    calc
      _ = ∑ n ∈ range (2*N), Complex.exp ((↑((n:ℤ)-(N:ℤ)):ℂ)*a) := by
        symm
        apply Finset.sum_bij (fun (n : ℕ) _ => (n:ℤ)-(N:ℤ))
        · intro n hn
          simp only [mem_range] at hn
          simp only [mem_Ico]
          omega
        · intro n hn m hm hh
          omega
        · intro k hk
          simp only [mem_Ico] at hk
          refine ⟨(k+N).toNat, mem_range.mpr (by omega), by omega⟩
        · simp
      _ = Complex.exp (-(N:ℂ)*a) * ∑ n ∈ range (2*N), z^n := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n hn
        rw [← Complex.exp_nat_mul, ← Complex.exp_add]
        push_cast
        ring_nf
      _ = 0 := by rw [geom_sum_eq hz1, hzp, sub_self, zero_div, mul_zero]
  have hr := congrArg Complex.reCLM hs
  rw [map_sum, map_zero] at hr
  simpa only [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I_re, Nat.cast_zero] using hr

private noncomputable def grid (N : ℕ) (s : ℝ) (m : ℕ) (i j : ℤ) :=
  ∑ k ∈ Ico (-(N:ℤ)) N, (1-s*(1-s)*eig N k)^m *
    mode k (i*mesh N) (j*mesh N)

private lemma grid_zero (N : ℕ) (s : ℝ) (m : ℕ) (j : ℤ) :
    grid N s m 0 j = 0 := by simp [grid, mode]

private lemma grid_end (N : ℕ) (hN : 0 < N) (s : ℝ) (m : ℕ) (j : ℤ) :
    grid N s m N j = 0 := by
  have hn : (N:ℝ) ≠ 0 := by positivity
  have hh : (N:ℝ)*mesh N = Real.pi := by unfold mesh; field_simp
  simp [grid, mode, hh, Real.sin_int_mul_pi]

private lemma grid_step (N : ℕ) (s : ℝ) (m : ℕ) (i j : ℤ) :
    grid N s (m+1) i j = grid N s m i j + s*(1-s) *
      (grid N s m (i-1) j + grid N s m (i+1) j - 2*grid N s m i j) := by
  simp only [grid, pow_succ, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro k hk
  generalize h : (1-s*(1-s)*eig N k)^m = b
  have hh := grid_succ N k i j
  linear_combination (-b*s*(1-s)) * hh

private lemma grid_lc (N : ℕ) (hN : 0 < N) (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1)
    (j : ℤ) (hj : 0 < j) (hj' : j < N) (m : ℕ) :
    LC (fun i => if 0 < i ∧ i < N then grid N s m i j else 0) := by
  induction m with
  | zero =>
    convert lc_restrict (lc_delta j (2*N:ℕ) (by positivity)) N using 2
    rename_i i
    split
    next hi =>
      simp only [grid, pow_zero, one_mul, mode_cos, sum_sub_distrib]
      simp_rw [← sub_mul, ← add_mul, ← Int.cast_sub, ← Int.cast_add]
      rw [grid_sum_cos N hN (i-j) (by omega), grid_sum_cos N hN (i+j) (by omega)]
      simp [sub_eq_zero, show i+j ≠ 0 by omega]
    · rfl
  | succ m ih =>
    convert lc_step ih N s hs hs' using 2
    rename_i i
    split
    next hi =>
      have he (k : ℤ) (hk : 0 ≤ k) (hk' : k ≤ N) :
          (if 0 < k ∧ k < N then grid N s m k j else 0) = grid N s m k j := by
        by_cases h : 0 < k ∧ k < N
        · simp [h]
        · rw [if_neg h]
          rcases (show k=0 ∨ k=N by omega) with rfl | rfl
          · rw [grid_zero]
          · rw [grid_end N hN]
      rw [he (i-1) (by omega) (by omega),
        he (i+1) (by omega) (by omega), grid_step]
    · rfl
private noncomputable def heat (N : ℕ) (t : ℝ) (i j : ℤ) :=
  ∑ k ∈ Ico (-(N:ℤ)) N, Real.exp (-t * (eig N k / (mesh N)^2)) *
    mode k (i*mesh N) (j*mesh N)

private lemma heat_lc (N : ℕ) (hN : 0 < N) (t : ℝ) (ht : 0 < t)
    (i j : ℤ) (hi : 0 < i-1) (hi' : i+1 < N) (hj : 0 < j) (hj' : j < N) :
    heat N t (i-1) j * heat N t (i+1) j ≤ heat N t i j ^ 2 := by
  let A := t / (mesh N)^2
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsmall : Tendsto (fun n : ℕ => A/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul A
  have hlim (k : ℤ) : Tendsto
      (fun n : ℕ => (1-(A/(n:ℝ))*(1-A/(n:ℝ))*eig N k)^n)
      atTop (𝓝 (Real.exp (-t*(eig N k/(mesh N)^2)))) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ) *
        (-(A/(n:ℝ))*(1-A/(n:ℝ))*eig N k)) atTop (𝓝 (-t*(eig N k/(mesh N)^2))) := by
      convert (((tendsto_const_nhds.sub hsmall).const_mul (-A)).mul_const (eig N k)).congr'
        (show (fun n : ℕ => -A*(1-A/(n:ℝ))*eig N k) =ᶠ[atTop]
          (fun n : ℕ => (n:ℝ)* (-(A/(n:ℝ))*(1-A/(n:ℝ))*eig N k)) by
          filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
          have : (n:ℝ) ≠ 0 := by positivity
          field_simp) using 1
      congr 1
      dsimp [A]
      ring
    convert Real.tendsto_one_add_pow_exp_of_tendsto hh using 1
    ext n
    ring
  have hv (r : ℤ) : Tendsto (fun n : ℕ => grid N (A/(n:ℝ)) n r j)
      atTop (𝓝 (heat N t r j)) := by
    unfold grid heat
    exact tendsto_finset_sum _ (fun k _ => (hlim k).mul_const _)
  refine le_of_tendsto_of_tendsto ((hv _).mul (hv _)) ((hv _).pow 2) ?_
  filter_upwards [hsmall.eventually_lt_const zero_lt_one] with n hn
  have H := (grid_lc N hN (A/(n:ℝ)) (by positivity) hn.le j hj hj' n).2
    (i-1) (i+1) (by omega)
  simpa only [if_pos (show 0 < i-1 ∧ i-1 < N by omega),
    if_pos (show 0 < i+1 ∧ i+1 < N by omega),
    if_pos (show 0 < i ∧ i < N by omega), sub_add_cancel, add_sub_cancel_right,
    pow_two] using H

private noncomputable def phase (p : ℕ) (k : ℤ) (x y : ℝ) :=
  2 * Real.sin ((k:ℝ)*x + (p:ℝ)* (Real.pi/2)) * Real.sin ((k:ℝ)*y)

private noncomputable def amp (p : ℕ) (k : ℤ) (h : ℝ) : ℝ :=
  if p = 0 then 1 else if p = 1 then Real.sin (k*h)/h
  else (Real.sin (k*h/2)/(h/2))^2

private lemma phase_zero (k : ℤ) (x y : ℝ) : phase 0 k x y = mode k x y := by
  simp [phase, mode]

private lemma phase_one (k : ℤ) (x y : ℝ) :
    phase 1 k x y = 2 * Real.cos ((k:ℝ)*x) * Real.sin ((k:ℝ)*y) := by
  simp [phase, Real.sin_add_pi_div_two]

private lemma phase_two (k : ℤ) (x y : ℝ) :
    phase 2 k x y = -(mode k x y) := by
  simp [phase, mode, show (2:ℝ)*(Real.pi/2)=Real.pi by ring, Real.sin_add_pi]

private lemma phase_deriv (p : ℕ) (k : ℤ) (x y : ℝ) :
    HasDerivAt (fun x => phase p k x y) ((k:ℝ)*phase (p+1) k x y) x := by
  have h := ((((hasDerivAt_id x).const_mul (k:ℝ)).add_const ((p:ℝ)*(Real.pi/2))).sin.const_mul 2).mul_const
    (Real.sin ((k:ℝ)*y))
  convert h using 1 <;> try rfl
  simp only [phase, Nat.cast_add, Nat.cast_one, id_eq, mul_one]
  rw [show (k:ℝ)*x+((p:ℝ)+1)*(Real.pi/2) = ((k:ℝ)*x+(p:ℝ)*(Real.pi/2))+Real.pi/2 by ring,
    Real.sin_add_pi_div_two]
  ring

private lemma phase_bound (p : ℕ) (k : ℤ) (x y : ℝ) : |phase p k x y| ≤ 2 := by
  simp only [phase, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2 by norm_num)]
  nlinarith [abs_nonneg (Real.sin ((k:ℝ)*x+(p:ℝ)*(Real.pi/2))),
    abs_nonneg (Real.sin ((k:ℝ)*y)), Real.abs_sin_le_one ((k:ℝ)*x+(p:ℝ)*(Real.pi/2)),
    Real.abs_sin_le_one ((k:ℝ)*y),
    mul_nonneg (sub_nonneg.mpr (Real.abs_sin_le_one ((k:ℝ)*x+(p:ℝ)*(Real.pi/2))))
      (abs_nonneg (Real.sin ((k:ℝ)*y)))]

private lemma amp_bound (p : ℕ) (hp : p ≤ 2) (k : ℤ) (h : ℝ) (hh : 0 < h) :
    |amp p k h| ≤ 1 + (k:ℝ)^2 := by
  have hh' : 0 < h/2 := by positivity
  have H (r : ℝ) (hr : 0 < r) : |Real.sin (k*r)/r| ≤ |(k:ℝ)| := by
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    simpa only [abs_mul, abs_of_pos hr] using (Real.abs_sin_le_abs (x := (k:ℝ)*r))
  interval_cases p
  · simp [amp]
    positivity
  · simp only [amp, Nat.one_ne_zero, if_false, if_true]
    exact (H h hh).trans (by nlinarith [sq_nonneg (|(k:ℝ)|-1), sq_abs (k:ℝ)])
  · simp only [amp, show (2:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 1 by decide, if_false]
    rw [show (k:ℝ)*h/2=(k:ℝ)*(h/2) by ring, abs_pow, ← sq_abs (k:ℝ)]
    exact (pow_le_pow_left₀ (abs_nonneg _) (H (h/2) hh') 2).trans (by linarith)

private lemma series_bound (c : ℝ) (hc : 0 < c) :
    Summable (fun k : ℤ => 2 * (1+(k:ℝ)^2) * Real.exp (-c*(k:ℝ)^2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hg : Summable (fun n : ℕ => (2*(1+2/c)) * Real.exp (n*(-c/2))) :=
    (Real.summable_exp_nat_mul_iff.mpr (by linarith)).mul_left _
  have hb (n : ℕ) :
      2*(1+(n:ℝ)^2)*Real.exp (-c*(n:ℝ)^2) ≤ (2*(1+2/c))*Real.exp (n*(-c/2)) := by
    have ha := Real.add_one_le_exp (c/2*(n:ℝ)^2)
    have h₁ : 1+(n:ℝ)^2 ≤ (1+2/c)*Real.exp (c/2*(n:ℝ)^2) := by
      have hh := mul_le_mul_of_nonneg_left ha (show 0 ≤ 1+2/c by positivity)
      apply le_trans _ hh
      field_simp
      nlinarith [sq_nonneg c, mul_nonneg (sq_nonneg c) (sq_nonneg (n:ℝ))]
    have hn : (n:ℝ) ≤ (n:ℝ)^2 := by
      exact_mod_cast (show n ≤ n^2 by cases n <;> nlinarith)
    calc
      _ ≤ (2*(1+2/c))*Real.exp (c/2*(n:ℝ)^2)*Real.exp (-c*(n:ℝ)^2) := by exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (2*(1+2/c))*Real.exp (-c/2*(n:ℝ)^2) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
        nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hn)]
  constructor <;> apply Summable.of_nonneg_of_le (fun n => by positivity) _ hg
  · simpa using hb
  · simpa [neg_sq] using hb
private noncomputable def spectral (t : ℝ) (p : ℕ) (x y : ℝ) :=
  ∑' k : ℤ, Real.exp (-t*(k:ℝ)^2) * (k:ℝ)^p * phase p k x y

private lemma abs_freq (p : ℕ) (hp : p ≤ 2) (k : ℤ) :
    |(k:ℝ)^p| ≤ 1 + (k:ℝ)^2 := by
  interval_cases p <;> simp [pow_succ, ← sq_abs (k:ℝ)] <;>
    nlinarith [sq_nonneg (|(k:ℝ)|-1), sq_abs (k:ℝ)]

private lemma spectral_deriv (t : ℝ) (ht : 0 < t) (p : ℕ) (hp : p < 2) (x y : ℝ) :
    HasDerivAt (fun x => spectral t p x y) (spectral t (p+1) x y) x := by
  unfold spectral
  refine hasDerivAt_tsum (y₀ := (0:ℝ))
    (g := fun (k : ℤ) z => Real.exp (-t*(k:ℝ)^2) * (k:ℝ)^p * phase p k z y)
    (g' := fun (k : ℤ) z => Real.exp (-t*(k:ℝ)^2) * (k:ℝ)^(p+1) * phase (p+1) k z y)
    (series_bound t ht) ?_ ?_ ?_ x
  · intro k z
    have H := (phase_deriv p k z y).const_mul (Real.exp (-t*(k:ℝ)^2)*(k:ℝ)^p)
    convert H using 1 <;> try rfl
    rw [pow_succ]
    ring
  · intro k z
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-t*(k:ℝ)^2) * (1+(k:ℝ)^2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_freq (p+1) (by omega) k) (Real.exp_pos _).le)
          (phase_bound _ _ _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · apply Summable.of_norm_bounded (series_bound t ht)
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-t*(k:ℝ)^2) * (1+(k:ℝ)^2) * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (abs_freq p (by omega) k) (Real.exp_pos _).le)
          (phase_bound _ _ _ _) (abs_nonneg _) (by positivity)
      _ = _ := by ring

private lemma mesh_lim : Tendsto mesh atTop (𝓝 0) := by
  unfold mesh
  simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul Real.pi

private lemma sinc_lim (k : ℤ) (r : ℕ → ℝ) (hr : Tendsto r atTop (𝓝 0))
    (hr' : ∀ᶠ n in atTop, r n ≠ 0) :
    Tendsto (fun n => Real.sin ((k:ℝ)*r n)/r n) atTop (𝓝 (k:ℝ)) := by
  have hd := ((hasDerivAt_id (0:ℝ)).const_mul (k:ℝ)).sin
  have hh := hd.tendsto_slope_zero
  have hrr : Tendsto r atTop (𝓝[≠] (0:ℝ)) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨hr, hr'⟩
  simpa [div_eq_mul_inv, mul_comm, Function.comp_def] using hh.comp hrr

private lemma eig_id (N : ℕ) (k : ℤ) :
    eig N k / (mesh N)^2 = amp 2 k (mesh N) := by
  norm_num [amp, eig]
  ring

private lemma amp_lim (p : ℕ) (hp : p ≤ 2) (k : ℤ) :
    Tendsto (fun N => amp p k (mesh N)) atTop (𝓝 ((k:ℝ)^p)) := by
  have hmesh : ∀ᶠ N in atTop, mesh N ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    unfold mesh
    positivity
  interval_cases p
  · simpa [amp] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
  · simpa [amp] using sinc_lim k mesh mesh_lim hmesh
  · have H := sinc_lim k (fun N => mesh N/2)
        (by simpa using mesh_lim.div_const 2) (by filter_upwards [hmesh] with N hN; positivity)
    simpa [amp, show ∀ z : ℝ, (k:ℝ)*(z/2)=(k:ℝ)*z/2 by intro; ring] using H.pow 2

private lemma eig_bound (N : ℕ) (hN : 0 < N) (k : ℤ) (hk : k ∈ Ico (-(N:ℤ)) N) :
    (2/Real.pi)^2*(k:ℝ)^2 ≤ eig N k / (mesh N)^2 := by
  have hh : 0 < mesh N := by unfold mesh; positivity
  have ha : |(k:ℝ)| ≤ N := by
    rw [abs_le]
    simp only [mem_Ico] at hk
    exact ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2.le⟩
  have hb : |(k:ℝ)*mesh N/2| ≤ Real.pi/2 := by
    rw [abs_div, abs_two, abs_mul, abs_of_pos hh, div_le_div_iff_of_pos_right (by norm_num)]
    calc
      _ ≤ (N:ℝ)*mesh N := mul_le_mul_of_nonneg_right ha hh.le
      _ = _ := by unfold mesh; field_simp
  have hsin := Real.mul_le_sin (abs_nonneg ((k:ℝ)*mesh N/2)) hb
  have hab (u : ℝ) (hu : |u| ≤ Real.pi/2) : Real.sin |u| = |Real.sin u| := by
    have H := Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg u) (show |u| ≤ Real.pi by linarith [Real.pi_pos])
    rcases le_total 0 u with h | h
    · rw [abs_of_nonneg h] at H ⊢
      rw [abs_of_nonneg H]
    · rw [abs_of_nonpos h, Real.sin_neg] at H ⊢
      rw [abs_of_nonpos (by linarith : Real.sin u ≤ 0)]
  rw [hab _ hb] at hsin
  rw [abs_div, abs_two, abs_mul, abs_of_pos hh] at hsin
  have hs : (2/Real.pi)*|(k:ℝ)| ≤ 2*|Real.sin ((k:ℝ)*mesh N/2)|/mesh N := by
    rw [le_div_iff₀ hh]
    linear_combination 2 * hsin
  have hh' := pow_le_pow_left₀ (by positivity) hs 2
  rw [div_pow, mul_pow, sq_abs] at hh'
  simpa [eig, mul_pow, sq_abs, show (2:ℝ)^2=4 by norm_num] using hh'

private noncomputable def approx (N : ℕ) (t : ℝ) (p : ℕ) (x y : ℝ) :=
  ∑ k ∈ Ico (-(N:ℤ)) N, Real.exp (-t * (eig N k/(mesh N)^2)) *
    amp p k (mesh N) * phase p k x y

private lemma approx_lim (t : ℝ) (ht : 0 < t) (p : ℕ) (hp : p ≤ 2)
    (x y : ℕ → ℝ) (X Y : ℝ) (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y)) :
    Tendsto (fun N => approx N t p (x N) (y N)) atTop (𝓝 (spectral t p X Y)) := by
  let c := t * (2/Real.pi)^2
  have hc : 0 < c := by dsimp [c]; positivity
  let f (N : ℕ) (k : ℤ) :=
    if k ∈ Ico (-(N:ℤ)) N then Real.exp (-t*(eig N k/(mesh N)^2)) *
      amp p k (mesh N) * phase p k (x N) (y N) else 0
  have he (N : ℕ) : (∑' k, f N k) = approx N t p (x N) (y N) := by
    rw [tsum_eq_sum (s := Ico (-(N:ℤ)) N) (fun k hk => if_neg hk)]
    exact sum_congr rfl (fun k hk => if_pos hk)
  simp_rw [← he]
  refine tendsto_tsum_of_dominated_convergence (series_bound c hc) ?_ ?_
  · intro k
    have hh : Tendsto (fun N => eig N k/(mesh N)^2) atTop (𝓝 ((k:ℝ)^2)) := by
      simpa only [eig_id] using amp_lim 2 (by decide) k
    have hh' := ((Real.continuous_exp.continuousAt.tendsto.comp (hh.const_mul (-t))).mul (amp_lim p hp k)).mul
      (show Tendsto (fun N => phase p k (x N) (y N)) atTop (𝓝 (phase p k X Y)) by
        unfold phase
        have A := Real.continuous_sin.continuousAt.tendsto.comp
          ((hx.const_mul (k:ℝ)).add_const ((p:ℝ)*(Real.pi/2)))
        have B := Real.continuous_sin.continuousAt.tendsto.comp (hy.const_mul (k:ℝ))
        exact (A.const_mul 2).mul B)
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop k.natAbs] with N hN
    exact (if_pos (by simp only [mem_Ico]; omega) : f N k = _).symm
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN k
    have hm : 0 < mesh N := by unfold mesh; positivity
    by_cases hk : k ∈ Ico (-(N:ℤ)) N
    · simp only [f, if_pos hk, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      have hh := eig_bound N hN k hk
      have he : Real.exp (-t * (eig N k / mesh N ^ 2)) ≤ Real.exp (-c * (k:ℝ)^2) := by
        apply Real.exp_le_exp.mpr
        dsimp [c]
        nlinarith [mul_nonneg ht.le (sub_nonneg.mpr hh)]
      calc
        _ ≤ Real.exp (-c*(k:ℝ)^2) * (1+(k:ℝ)^2) * 2 :=
          mul_le_mul (mul_le_mul he (amp_bound p hp k _ hm) (abs_nonneg _) (Real.exp_pos _).le)
            (phase_bound _ _ _ _) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · simp only [f, if_neg hk, norm_zero]
      positivity
private lemma approx_grid (N : ℕ) (hN : 0 < N) (t : ℝ) (i j : ℤ)
    (H : heat N t (i-1) j * heat N t (i+1) j ≤ heat N t i j^2) :
    approx N t 2 (i*mesh N) (j*mesh N) * approx N t 0 (i*mesh N) (j*mesh N) ≤
      approx N t 1 (i*mesh N) (j*mesh N)^2 := by
  let h := mesh N
  have hh : h ≠ 0 := by dsimp [h, mesh]; positivity
  have H0 : approx N t 0 (i*h) (j*h) = heat N t i j := by simp [approx, heat, amp, phase_zero, h]
  have H1 : 2*h*approx N t 1 (i*h) (j*h) = heat N t (i+1) j - heat N t (i-1) j := by
    simp only [approx, heat, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro k hk
    simp only [phase_one, amp, Nat.one_ne_zero, if_false, if_true, mode, Int.cast_add,
      Int.cast_sub, Int.cast_one, add_mul, sub_mul, one_mul, mul_add, mul_sub, ← show mesh N = h from rfl,
      Real.sin_add, Real.sin_sub]
    have hm : mesh N ≠ 0 := hh
    field_simp [hm]
    <;> ring
  have H2 : h^2*approx N t 2 (i*h) (j*h) =
      heat N t (i-1) j + heat N t (i+1) j - 2*heat N t i j := by
    simp only [approx, heat, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro k hk
    rw [phase_two]
    have hg := grid_succ N k i j
    change _ = _ at hg
    dsimp [h] at *
    have hm : mesh N ≠ 0 := hh
    rw [← eig_id]
    let E := Real.exp (-t*(eig N k/mesh N^2))
    change mesh N^2 * (E * (eig N k / mesh N^2) * (- mode k (↑i * mesh N) (↑j * mesh N))) =
      E * mode k (↑(i-1) * mesh N) (↑j * mesh N) +
      E * mode k (↑(i+1) * mesh N) (↑j * mesh N) - 2*(E * mode k (↑i * mesh N) (↑j * mesh N))
    rw [show mesh N^2 * (E * (eig N k / mesh N^2) * (-mode k (↑i * mesh N) (↑j * mesh N))) =
      E * (-eig N k * mode k (↑i * mesh N) (↑j * mesh N)) by field_simp <;> ring]
    linear_combination -E * hg
  rw [H0]
  have E : h^2 * (approx N t 1 (i*h) (j*h)^2 -
      approx N t 2 (i*h) (j*h) * heat N t i j) =
      heat N t i j^2 - heat N t (i-1) j * heat N t (i+1) j +
        (h^2 * approx N t 2 (i*h) (j*h))^2/4 := by
    linear_combination
      ((2*h*approx N t 1 (i*h) (j*h)+heat N t (i+1) j-heat N t (i-1) j)/4)*H1 -
      (heat N t i j + (h^2*approx N t 2 (i*h) (j*h)+heat N t (i-1) j+
        heat N t (i+1) j-2*heat N t i j)/4)*H2
  have he : 0 ≤ h^2 * (approx N t 1 (i*h) (j*h)^2 -
      approx N t 2 (i*h) (j*h) * heat N t i j) := by
    rw [E]
    positivity [sub_nonneg.mpr H]
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right he (sq_pos_of_ne_zero hh))

private noncomputable def sample (x : ℝ) (N : ℕ) : ℤ := ⌊x/mesh N⌋

private lemma sample_lim (x : ℝ) (i : ℤ) :
    Tendsto (fun N => ((sample x N+i:ℤ):ℝ)*mesh N) atTop (𝓝 x) := by
  have hsub : Tendsto (fun N => x - (sample x N:ℝ)*mesh N) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ mesh_lim
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hh : 0 < mesh N := by unfold mesh; positivity
      exact sub_nonneg.mpr ((le_div_iff₀ hh).mp (Int.floor_le _))
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
      have hh : 0 < mesh N := by unfold mesh; positivity
      have he := (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (x/mesh N))
      change x < ((sample x N:ℝ)+1)*mesh N at he
      linarith
  have H := ((tendsto_const_nhds (x := x)).sub hsub).add (mesh_lim.const_mul (i:ℝ))
  simp only [sub_zero, mul_zero, add_zero] at H
  exact H.congr (by intro N; push_cast; ring)

private lemma spectral_lc_in (t : ℝ) (ht : 0 < t) (x y : ℝ)
    (hx : x ∈ Set.Ioo 0 Real.pi) (hy : y ∈ Set.Ioo 0 Real.pi) :
    spectral t 2 x y * spectral t 0 x y ≤ spectral t 1 x y ^ 2 := by
  have H (p : ℕ) (hp : p ≤ 2) := approx_lim t ht p hp
    (fun N => (sample x N:ℝ)*mesh N) (fun N => (sample y N:ℝ)*mesh N) x y
    (by simpa using sample_lim x 0) (by simpa using sample_lim y 0)
  refine le_of_tendsto_of_tendsto ((H 2 (by decide)).mul (H 0 (by decide)))
    ((H 1 (by decide)).pow 2) ?_
  have X₁ := (sample_lim x (-1)).eventually_const_lt hx.1
  have X₂ := (sample_lim x 1).eventually_lt_const hx.2
  have Y₁ := (sample_lim y 0).eventually_const_lt hy.1
  have Y₂ := (sample_lim y 0).eventually_lt_const hy.2
  filter_upwards [eventually_gt_atTop (0:ℕ), X₁, X₂, Y₁, Y₂] with N hN hx₁ hx₂ hy₁ hy₂
  have hm : 0 < mesh N := by unfold mesh; positivity
  have he : (N:ℝ)*mesh N = Real.pi := by unfold mesh; field_simp
  have upper (k : ℤ) (hk : (k:ℝ)*mesh N < Real.pi) : k < N := by
    rw [← he] at hk
    exact_mod_cast (lt_of_mul_lt_mul_right hk hm.le)
  have lower (k : ℤ) (hk : 0 < (k:ℝ)*mesh N) : 0 < k := by
    exact_mod_cast (pos_of_mul_pos_left hk hm.le)
  exact approx_grid N hN t _ _ (heat_lc N hN t ht _ _
    (lower _ (by simpa [sub_eq_add_neg] using hx₁)) (upper _ hx₂)
    (lower _ (by simpa using hy₁)) (upper _ (by simpa using hy₂)))

private lemma spectral_lc (t : ℝ) (ht : 0 < t) (x y : ℝ)
    (hx : x ∈ Set.Ioo 0 Real.pi) :
    spectral t 2 x y * spectral t 0 x y ≤ spectral t 1 x y ^ 2 := by
  let n : ℤ := ⌊y/(2*Real.pi)⌋
  let z := y - (n:ℝ)*(2*Real.pi)
  have hz₀ : 0 ≤ z := by
    exact sub_nonneg.mpr ((le_div_iff₀ (by positivity : 0 < 2*Real.pi)).mp (Int.floor_le _))
  have hz₂ : z < 2*Real.pi := by
    have H := (div_lt_iff₀ (by positivity : 0 < 2*Real.pi)).mp (Int.lt_floor_add_one (y/(2*Real.pi)))
    dsimp [z, n]
    linarith
  have he (p : ℕ) : spectral t p x y = spectral t p x z := by
    unfold spectral
    congr 1
    funext k
    simp only [phase]
    rw [show (k:ℝ)*z = (k:ℝ)*y - (↑(k*n):ℝ)*(2*Real.pi) by dsimp [z]; push_cast; ring,
      Real.sin_sub_int_mul_two_pi]
  simp_rw [he]
  rcases eq_or_lt_of_le hz₀ with h | h
  · simp [← h, spectral, phase]
  rcases lt_trichotomy z Real.pi with hl | hl | hl
  · exact spectral_lc_in t ht x z hx ⟨h,hl⟩
  · simp [hl, spectral, phase, Real.sin_int_mul_pi]
  let w := 2*Real.pi-z
  have hw : w ∈ Set.Ioo 0 Real.pi := ⟨by dsimp [w]; linarith, by dsimp [w]; linarith⟩
  have hs (p : ℕ) : spectral t p x w = - spectral t p x z := by
    unfold spectral
    rw [← tsum_neg]
    congr 1
    funext k
    simp only [phase]
    rw [show (k:ℝ)*w = -(k*z)+(k:ℝ)*(2*Real.pi) by dsimp [w]; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_neg]
    ring
  simpa only [hs, neg_mul_neg, neg_sq] using spectral_lc_in t ht x w hx hw

set_option maxHeartbeats 1000000 in
private lemma theta_cos (t : ℝ) (ht : 0 < t) (z : ℝ) :
    thetaThree z (Real.exp (-t)) =
      ∑' k : ℤ, Real.exp (-t*(k:ℝ)^2) * Real.cos (2*(k:ℝ)*z) := by
  unfold thetaThree jacobiTheta₂
  rw [Real.log_exp]
  have him : 0 < (-Complex.I * (↑(-t / Real.pi):ℂ)).im := by
    simpa [Complex.mul_im] using div_neg_of_neg_of_pos (neg_neg_of_pos ht) Real.pi_pos
  have hs : Summable (fun k : ℤ => jacobiTheta₂_term k (↑(z/Real.pi)) (-Complex.I * ↑(-t/Real.pi))) := by
    exact (summable_jacobiTheta₂_term_iff _ _).mpr him
  change Complex.reCLM _ = _
  rw [Complex.reCLM.map_tsum hs]
  congr 1
  funext k
  change (jacobiTheta₂_term k _ _).re = _
  rw [jacobiTheta₂_term, Complex.exp_re]
  have H : 2 * (↑Real.pi:ℂ) * Complex.I * (k:ℂ) * ↑(z/Real.pi) +
      (↑Real.pi:ℂ)*Complex.I*(k:ℂ)^2*(-Complex.I * ↑(-t/Real.pi)) =
      ↑(-t*(k:ℝ)^2) + ↑(2*(k:ℝ)*z)*Complex.I := by
    push_cast
    field_simp [Real.pi_ne_zero, show (↑Real.pi:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]
    ring_nf
    simp [Complex.I_sq, sub_eq_add_neg]
  rw [H]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
    mul_one, sub_zero, add_zero, zero_add]

private lemma theta_spectral (t : ℝ) (ht : 0 < t) (l h : ℝ) (hl : l < h) :
    thetaDifference l h (Real.exp (-t)) =
      fun x => spectral t 0 ((h-x)*(Real.pi/(h-l))) (h*(Real.pi/(h-l))) := by
  funext x
  simp only [thetaDifference, theta_cos t ht]
  have hs (z : ℝ) : Summable (fun k : ℤ => Real.exp (-t*(k:ℝ)^2)*Real.cos (2*(k:ℝ)*z)) := by
    apply Summable.of_norm_bounded (series_bound t ht)
    intro k
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ Real.exp (-t*(k:ℝ)^2)*1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [mul_comm (Real.exp _) 1]
        exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (k:ℝ)]) (Real.exp_pos _).le
  rw [← (hs _).tsum_sub (hs _)]
  unfold spectral
  congr 1
  funext k
  simp only [pow_zero, mul_one, phase_zero, mode_cos, ← mul_sub]
  · rw [show 2*(k:ℝ)*(x*Real.pi/(2*(h-l))) =
      -((k:ℝ)*((h-x)*(Real.pi/(h-l))-h*(Real.pi/(h-l)))) by field_simp; ring,
      Real.cos_neg]
    rw [show 2*(k:ℝ)*((x-2*h)*Real.pi/(2*(h-l))) =
      -((k:ℝ)*((h-x)*(Real.pi/(h-l))+h*(Real.pi/(h-l)))) by field_simp; ring,
      Real.cos_neg]

theorem OMA.solution : type_of% @OMA.S_mo_235496.main := by
  intro q l h hq hq' hl x hx
  let t := -Real.log q
  have ht : 0 < t := neg_pos.mpr (Real.log_neg hq hq')
  have he : q = Real.exp (-t) := by simp [t, Real.exp_log hq]
  rw [he, theta_spectral t ht l h hl]
  dsimp only
  let c := Real.pi/(h-l)
  let y := h*c
  have hc : 0 < c := div_pos Real.pi_pos (sub_pos.mpr hl)
  have H (p : ℕ) (hp : p < 2) (z : ℝ) :
      HasDerivAt (fun z => spectral t p ((h-z)*c) y)
        (spectral t (p+1) ((h-z)*c) y * (-c)) z := by
    simpa [Function.comp_def] using (spectral_deriv t ht p hp ((h-z)*c) y).comp z
      (((hasDerivAt_const z h).sub (hasDerivAt_id z)).mul_const c)
  change deriv (deriv (fun z => spectral t 0 ((h-z)*c) y)) x *
    spectral t 0 ((h-x)*c) y ≤ (deriv (fun z => spectral t 0 ((h-z)*c) y) x)^2
  have Hd : deriv (fun z => spectral t 0 ((h-z)*c) y) =
      fun z => spectral t 1 ((h-z)*c) y * (-c) := funext fun z => (H 0 (by decide) z).deriv
  rw [Hd, ((H 1 (by decide) x).mul_const (-c)).deriv]
  have hx' : (h-x)*c ∈ Set.Ioo 0 Real.pi := by
    refine ⟨mul_pos (sub_pos.mpr hx.2) hc, ?_⟩
    have hh : (h-l)*c = Real.pi := by dsimp [c]; field_simp [ne_of_gt (sub_pos.mpr hl)]
    rw [← hh]
    exact mul_lt_mul_of_pos_right (by linarith [hx.1]) hc
  have HH := spectral_lc t ht _ y hx'
  nlinarith [mul_nonneg (sq_nonneg c) (sub_nonneg.mpr HH)]
