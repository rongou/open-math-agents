import OMAStatements.S_mo_297421
import Mathlib

-- Problem: mo-297421
-- Upstream: https://mathoverflow.net/questions/297421
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_297421

open OMA.S_mo_297421

private noncomputable def weight (N : ℤ) : ℝ := 1 / ((N : ℝ) ^ 2 + 1)

private theorem weight_nonneg (N : ℤ) : 0 ≤ weight N := by
  unfold weight
  positivity

private theorem weight_le_diff {k : ℕ} (hk : 1 ≤ k) :
    weight (k + 1 : ℤ) ≤ (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ := by
  have hp : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  simp only [weight, Int.cast_add, Int.cast_natCast, Int.cast_one]
  have he : (k : ℝ)⁻¹ - ((k : ℝ) + 1)⁻¹ = 1 / ((k : ℝ) * ((k : ℝ) + 1)) := by
    field_simp
    ring
  rw [he]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith

private theorem sum_weight_le (M : ℕ) :
    ∑ N ∈ Finset.Icc (-(M : ℤ)) M, weight N ≤ 4 := by
  have hs (k : ℕ) (hk : 1 ≤ k) :
      ∑ N ∈ Finset.Icc (-(k : ℤ)) k, weight N ≤ 4 - 2 / (k : ℝ) := by
    induction k with
    | zero => omega
    | succ k ih =>
      by_cases h : k = 0
      · subst k
        have he : Finset.Icc (-1 : ℤ) 1 = {-1, 0, 1} := by decide
        norm_num [he, weight]
      · have hk' : 1 ≤ k := by omega
        have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
        rw [hcast]
        have he : Finset.Icc (-(↑k + 1) : ℤ) (↑k + 1) =
            insert (↑k + 1 : ℤ)
              (insert (-(↑k + 1) : ℤ) (Finset.Icc (-(k : ℤ)) k)) := by
          ext i
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [he, Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp)]
        have hw : weight (-(↑k + 1) : ℤ) = weight (↑k + 1) := by simp [weight]; ring
        rw [hw]
        have hb := weight_le_diff hk'
        have hi := ih hk'
        push_cast
        simp only [div_eq_mul_inv] at hi ⊢
        linarith
  cases M with
  | zero => norm_num [weight]
  | succ M =>
    exact (hs _ (by omega)).trans (by have : 0 ≤ (2 : ℝ) / ↑(M + 1) := by positivity
                                      linarith)

private theorem interval_bounds {G : ℝ → ℂ} {a b B : ℝ} (hab : a ≤ b)
    (hB : ∀ t ∈ Set.Icc a b, ‖G t‖ ≤ B) :
    0 ≤ intervalSup G a b ∧ intervalSup G a b ≤ B := by
  have hb : BddAbove ((fun t => ‖G t‖) '' Set.Icc a b) :=
    ⟨B, by rintro _ ⟨t, ht, rfl⟩; exact hB t ht⟩
  have ha : ‖G a‖ ∈ (fun t => ‖G t‖) '' Set.Icc a b := ⟨a, ⟨le_rfl, hab⟩, rfl⟩
  exact ⟨(norm_nonneg _).trans (le_csSup hb ha), csSup_le ⟨_, ha⟩
    (by rintro _ ⟨t, ht, rfl⟩; exact hB t ht)⟩

private theorem center_subset {M : ℕ} {N : ℤ}
    (hN : N ∈ Finset.Icc (-(M : ℤ)) M) :
    Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) ⊆
      Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hN
  have hl' : -(M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hl
  have hu' : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast hu
  rintro t ⟨htl, htu⟩
  exact ⟨by linarith, by linarith⟩

private theorem upper (G : ℝ → ℂ) (M : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hG : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2), ‖G t‖ ≤ B) :
    halaszL G M ≤ 2 * B := by
  unfold halaszL
  rw [Real.sqrt_le_left (by positivity)]
  change (∑ N ∈ Finset.Icc (-(M : ℤ)) M, weight N * _) ≤ _
  calc
    _ ≤ ∑ N ∈ Finset.Icc (-(M : ℤ)) M, weight N * B ^ 2 := by
      apply Finset.sum_le_sum
      intro N hN
      obtain ⟨hl, hu⟩ := interval_bounds (G := G) (a := (N : ℝ) - 1 / 2)
        (b := (N : ℝ) + 1 / 2) (by linarith) fun t ht => hG t (center_subset hN ht)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu 2) (weight_nonneg N)
    _ = (∑ N ∈ Finset.Icc (-(M : ℤ)) M, weight N) * B ^ 2 := by rw [Finset.sum_mul]
    _ ≤ (2 * B) ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right (sum_weight_le M) (sq_nonneg B)]

private theorem upper_sup (G : ℝ → ℂ) (M : ℕ)
    (h : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2))) :
    halaszL G M ≤ 2 * intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
  have hsup t (ht : t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) :
      ‖G t‖ ≤ intervalSup G (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) :=
    le_csSup h ⟨t, ht, rfl⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
    have := Nat.cast_nonneg (α := ℝ) M
    constructor <;> linarith
  exact upper G M _ ((norm_nonneg _).trans (hsup 0 h0)) hsup

private theorem lower (G : ℝ → ℂ) (M : ℕ)
    (h : BddAbove ((fun t => ‖G t‖) '' Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)))
    (t : ℝ) (ht : t ∈ Set.Icc (-(M : ℝ)) (M : ℝ)) :
    ‖G t‖ / (Real.sqrt 2 * (1 + |t|)) ≤ halaszL G M := by
  let N := round t
  have hr : |t - (N : ℝ)| ≤ 1 / 2 := abs_sub_round t
  have hN : N ∈ Finset.Icc (-(M : ℤ)) M := by
    rcases abs_le.mp hr with ⟨hl, hu⟩
    rw [Finset.mem_Icc]
    constructor
    · by_contra! h
      have hh : N ≤ -(M : ℤ) - 1 := by omega
      have hh' : (N : ℝ) ≤ -(M : ℝ) - 1 := by exact_mod_cast hh
      linarith [ht.1]
    · by_contra! h
      have hh : (M : ℤ) + 1 ≤ N := by omega
      have hh' : (M : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hh
      linarith [ht.2]
  have htN : t ∈ Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) := by
    rw [abs_le] at hr
    exact ⟨by linarith, by linarith⟩
  have hloc : BddAbove ((fun u => ‖G u‖) '' Set.Icc ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) :=
    h.mono (Set.image_mono (center_subset hN))
  have hs : ‖G t‖ ≤ intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2) :=
    le_csSup hloc ⟨t, htN, rfl⟩
  have han : |(N : ℝ)| ≤ |t| + 1 / 2 := by
    calc
      _ = |t - (t - (N : ℝ))| := by ring_nf
      _ ≤ |t| + |t - (N : ℝ)| := abs_sub _ _
      _ ≤ _ := by linarith
  have hsq : (N : ℝ) ^ 2 + 1 ≤ 2 * (1 + |t|) ^ 2 := by
    have hc : |(N : ℝ)| ^ 2 ≤ (|t| + 1 / 2) ^ 2 := by gcongr
    rw [sq_abs] at hc
    nlinarith [abs_nonneg t, sq_nonneg |t|]
  have hpos : 0 < Real.sqrt 2 * (1 + |t|) := by positivity
  unfold halaszL
  change _ ≤ Real.sqrt (∑ k ∈ Finset.Icc (-(M : ℤ)) M,
    weight k * (intervalSup G ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) ^ 2)
  rw [Real.le_sqrt (by positivity) (Finset.sum_nonneg fun k _ =>
    mul_nonneg (weight_nonneg k) (sq_nonneg _))]
  change _ ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) M, weight k * _
  refine le_trans ?_ (Finset.single_le_sum (f := fun k =>
    weight k * (intervalSup G ((k : ℝ) - 1 / 2) ((k : ℝ) + 1 / 2)) ^ 2)
    (fun k _ => mul_nonneg (weight_nonneg k) (sq_nonneg _)) hN)
  rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  unfold weight
  rw [one_div_mul_eq_div]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  have hgs : ‖G t‖ ^ 2 ≤ (intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)) ^ 2 := by gcongr
  exact mul_le_mul hgs hsq (by positivity) (by positivity)

private theorem profile_mono (u v : ℝ) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    halaszProfile u ≤ halaszProfile v := by
  by_cases hu' : u = 0
  · subst u
    by_cases hv' : v ≤ 0
    · simp [halaszProfile, hv']
    · simp only [halaszProfile, le_refl, if_true, hv', if_false]
      exact mul_nonneg huv (by linarith [Real.log_nonpos huv hv])
  · have hu₀ : 0 < u := lt_of_le_of_ne hu (Ne.symm hu')
    have hv₀ := hu₀.trans_le huv
    simp only [halaszProfile, hu₀.not_ge, hv₀.not_ge, if_false]
    let g : ℝ → ℝ := fun x => x * (1 - Real.log x)
    have hd (x : ℝ) (hx : 0 < x) : HasDerivAt g (-Real.log x) x := by
      have h := (hasDerivAt_id x).mul ((hasDerivAt_const x (1 : ℝ)).sub
        (Real.hasDerivAt_log hx.ne'))
      change HasDerivAt g (1 * (1 - Real.log x) + x * (0 - x⁻¹)) x at h
      have he : 1 * (1 - Real.log x) + x * (0 - x⁻¹) = -Real.log x := by
        field_simp
        ring
      rw [he] at h
      exact h
    have hm : MonotoneOn g (Set.Ioc 0 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      · exact fun x hx => (hd x hx.1).continuousAt.continuousWithinAt
      · exact fun x hx => (hd x (interior_subset hx).1).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx' := interior_subset hx
        rw [(hd x hx'.1).deriv]
        exact neg_nonneg.mpr (Real.log_nonpos hx'.1.le hx'.2)
    exact hm ⟨hu₀, huv.trans hv⟩ ⟨hv₀, hv⟩ huv

private theorem profile_exp (m : ℝ) (_ : 0 ≤ m) :
    halaszProfile (Real.exp (-m)) = (1 + m) * Real.exp (-m) := by
  simp [halaszProfile, (Real.exp_pos _).not_ge]
  ring

private theorem profile_bound (G : ℝ → ℂ) (M : ℕ) (x C₀ m : ℝ)
    (hx : 1 < x) (hC : 1 ≤ C₀) (hm : 0 ≤ m)
    (hG : ∀ t ∈ Set.Icc (-(M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2),
      ‖G t‖ ≤ C₀ * Real.log x * Real.exp (-m)) :
    halaszProfile (min 1 (halaszL G M / Real.log x)) ≤
      2 * C₀ * (1 + m) * Real.exp (-m) := by
  have hx' := Real.log_pos hx
  have hc : 0 < C₀ := by linarith
  have hu : 0 ≤ halaszL G M / Real.log x := div_nonneg (Real.sqrt_nonneg _) hx'.le
  have hb : halaszL G M / Real.log x ≤ 2 * C₀ * Real.exp (-m) := by
    apply (div_le_iff₀ hx').2
    calc
      _ ≤ 2 * (C₀ * Real.log x * Real.exp (-m)) := upper G M _ (by positivity) hG
      _ = _ := by ring
  let z := 2 * C₀ * Real.exp (-m)
  have hz : 0 < z := by dsimp [z]; positivity
  by_cases h : z ≤ 1
  · refine (profile_mono _ z (le_min zero_le_one hu) ((min_le_right _ _).trans hb) h).trans ?_
    have he : Real.log z = Real.log (2 * C₀) - m := by
      unfold z
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hp : 0 ≤ Real.log (2 * C₀) := Real.log_nonneg (by linarith)
    simp only [halaszProfile, hz.not_ge, if_false, he]
    calc
      z * (1 - (Real.log (2 * C₀) - m)) ≤ z * (1 + m) :=
        mul_le_mul_of_nonneg_left (by linarith) hz.le
      _ = _ := by dsimp [z]; ring
  · refine (profile_mono _ 1 (le_min zero_le_one hu) (min_le_left _ _) le_rfl).trans ?_
    have hm' : 1 ≤ 1 + m := by linarith
    have hmul := mul_le_mul_of_nonneg_left hm' hz.le
    norm_num [halaszProfile]
    have : 1 ≤ z := le_of_lt (lt_of_not_ge h)
    calc
      1 ≤ z * (1 + m) := this.trans (by simpa using hmul)
      _ = _ := by dsimp [z]; ring

private noncomputable def phase (a x : ℝ) : ℂ :=
  Complex.exp ((↑(a * x) : ℂ) * Complex.I)

private theorem norm_phase (a x : ℝ) : ‖phase a x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (a x y : ℝ) : phase a (x + y) = phase a x * phase a y := by
  simp [phase, mul_add, add_mul, Complex.exp_add]

private theorem phase_sub_le (a x y : ℝ) : ‖phase a x - phase a y‖ ≤ |a| * |x - y| := by
  have he : phase a x = phase a y * phase a (x - y) := by
    rw [← phase_add]
    congr 1
    ring
  rw [he, ← mul_sub_one, norm_mul, norm_phase, one_mul]
  simpa [phase, mul_comm Complex.I, Real.norm_eq_abs, abs_mul] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := a * (x - y)))

private theorem log_increment {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x ∧
    Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  have hy : 0 < x + 1 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hx.ne' hy.ne'] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  constructor
  · have he : x / (x + 1) - 1 = -(x + 1)⁻¹ := by field_simp; ring
    linarith
  · have he : (x + 1) / x - 1 = x⁻¹ := by field_simp; ring
    linarith

private theorem phase_error (a x : ℝ) (hx : 0 < x) :
    ‖phase a (Real.log x) * ((x : ℂ)⁻¹) -
        ∫ s in Real.log x..Real.log (x + 1), phase a s‖ ≤
      (|a| + 1) * (1 / x ^ 2) := by
  let l := Real.log x
  let u := Real.log (x + 1)
  have hd := log_increment hx
  change (x + 1)⁻¹ ≤ u - l ∧ u - l ≤ x⁻¹ at hd
  have hlu : l ≤ u := by linarith [inv_nonneg.mpr (show 0 ≤ x + 1 by positivity)]
  have hc : Continuous (phase a) := by unfold phase; fun_prop
  have hi : IntervalIntegrable (phase a) MeasureTheory.volume l u := hc.intervalIntegrable _ _
  have hdiff : ‖∫ s in l..u, phase a l - phase a s‖ ≤ |a| * (1 / x ^ 2) := by
    calc
      _ ≤ (|a| * x⁻¹) * |u - l| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro s hs
        rw [Set.uIoc_of_le hlu] at hs
        refine (phase_sub_le a l s).trans ?_
        rw [abs_of_nonpos (sub_nonpos.mpr hs.1.le)]
        exact mul_le_mul_of_nonneg_left (by linarith [hs.2, hd.2]) (abs_nonneg _)
      _ ≤ (|a| * x⁻¹) * x⁻¹ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hlu)]
        gcongr
        exact hd.2
      _ = _ := by ring
  have hinv : x⁻¹ - (u - l) ≤ 1 / x ^ 2 := by
    calc
      _ ≤ x⁻¹ - (x + 1)⁻¹ := by linarith [hd.1]
      _ = 1 / (x * (x + 1)) := by
        field_simp
        ring
      _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const]
    at hdiff
  change ‖phase a l * (x : ℂ)⁻¹ - ∫ s in l..u, phase a s‖ ≤ _
  calc
    _ ≤ ‖phase a l * (x : ℂ)⁻¹ - (u - l) • phase a l‖ +
        ‖(u - l) • phase a l - ∫ s in l..u, phase a s‖ := by
          simpa only [dist_eq_norm] using
            (dist_triangle (phase a l * (x : ℂ)⁻¹) ((u - l) • phase a l)
              (∫ s in l..u, phase a s))
    _ ≤ 1 / x ^ 2 + |a| * (1 / x ^ 2) := by
      apply add_le_add _ hdiff
      rw [Complex.real_smul, mul_comm ((↑(u - l)) : ℂ), ← mul_sub, norm_mul, norm_phase, one_mul,
        ← Complex.ofReal_inv, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hd.2)]
      exact hinv
    _ = _ := by ring

private noncomputable def twisted (a : ℝ) (n : ℕ) : ℂ := phase a (Real.log n)

private theorem twisted_bounded (a : ℝ) : IsCompletelyMultiplicativeBounded (twisted a) := by
  refine ⟨by simp [twisted, phase], ?_, fun n => (norm_phase a _).le⟩
  intro m n hm hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [twisted, Nat.cast_mul, Real.log_mul hm'.ne' hn'.ne', phase_add]

private theorem trunc_twisted (T : ℝ) (X : ℕ) (t : ℝ) :
    truncDirichlet (twisted T) X t =
      ∑ n ∈ Finset.Icc 1 X, phase (T - t) (Real.log n) * (((n : ℝ) : ℂ)⁻¹) := by
  unfold truncDirichlet
  apply Finset.sum_congr rfl
  intro n _
  unfold twisted phase
  rw [mul_right_comm, ← Complex.exp_add]
  push_cast
  ring_nf

private noncomputable def mass (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, (n : ℝ)⁻¹

private theorem mass_nonneg (X : ℕ) : 0 ≤ mass X := by
  apply Finset.sum_nonneg
  intro n _
  positivity

private theorem mass_le_norm_at (T : ℝ) (X : ℕ) :
    mass X = ‖truncDirichlet (twisted T) X T‖ := by
  rw [trunc_twisted]
  simp only [sub_self, phase, zero_mul, Complex.ofReal_zero, Complex.exp_zero, one_mul]
  simp_rw [← Complex.ofReal_inv]
  rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_eq_abs]
  exact (abs_of_nonneg (mass_nonneg X)).symm

private theorem norm_le_mass (T : ℝ) (X : ℕ) (t : ℝ) :
    ‖truncDirichlet (twisted T) X t‖ ≤ mass X := by
  rw [trunc_twisted]
  refine (norm_sum_le _ _).trans ?_
  unfold mass
  apply Finset.sum_le_sum
  intro n _
  rw [norm_mul, norm_phase, one_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]

private noncomputable def inverseSquares : ℝ := ∑' n : ℕ, 1 / (n : ℝ) ^ 2

private theorem squares_summable : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by decide)

private theorem inverseSquares_nonneg : 0 ≤ inverseSquares :=
  tsum_nonneg fun _ => by positivity

private theorem norm_twisted_off_peak (T t A : ℝ) (X : ℕ) (hX : 1 ≤ X)
    (h₁ : 1 ≤ |T - t|) (hA : |T - t| ≤ A) :
    ‖truncDirichlet (twisted T) X t‖ ≤ 2 + (A + 1) * inverseSquares := by
  let a := T - t
  let l (n : ℕ) := Real.log (n : ℝ)
  let F (n : ℕ) := phase a (l n) * (((n : ℝ) : ℂ)⁻¹)
  let J (n : ℕ) := ∫ s in l n..l (n + 1), phase a s
  have hc : Continuous (phase a) := by unfold phase; fun_prop
  have hj :
      ∑ n ∈ Finset.Icc 1 X, J n = ∫ s in l 1..l (X + 1), phase a s := by
    rw [← Finset.Ico_add_one_right_eq_Icc]
    exact intervalIntegral.sum_integral_adjacent_intervals_Ico (by omega)
      (fun k _ => hc.intervalIntegrable (l k) (l (k + 1)))
  have ha : a ≠ 0 := by
    change 1 ≤ |a| at h₁
    intro ha
    rw [ha] at h₁
    norm_num at h₁
  have hc' : (↑a : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr ha) Complex.I_ne_zero
  have hphase (s : ℝ) : phase a s = Complex.exp (((↑a : ℂ) * Complex.I) * (s : ℂ)) := by
    unfold phase
    push_cast
    ring_nf
  have hJ : ‖∑ n ∈ Finset.Icc 1 X, J n‖ ≤ 2 := by
    rw [hj]
    simp_rw [hphase]
    rw [integral_exp_mul_complex hc']
    rw [norm_div]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
    apply (div_le_iff₀ (abs_pos.mpr ha)).2
    have hb := norm_sub_le (phase a (l (X + 1))) (phase a (l 1))
    simp only [norm_phase] at hb
    rw [← hphase, ← hphase]
    linarith
  have hE : ‖∑ n ∈ Finset.Icc 1 X, (F n - J n)‖ ≤ (A + 1) * inverseSquares := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (A + 1) * (1 / (n : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro n hn
        have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by
          have := (Finset.mem_Icc.mp hn).1
          omega)
        have he := phase_error a (n : ℝ) hnp
        simp only [F, J, l, Nat.cast_add, Nat.cast_one]
        exact he.trans (mul_le_mul_of_nonneg_right (by dsimp [a]; linarith) (by positivity))
      _ = (A + 1) * (∑ n ∈ Finset.Icc 1 X, 1 / (n : ℝ) ^ 2) := by rw [Finset.mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left
          (squares_summable.sum_le_tsum _ (fun n _ => by positivity))
        linarith [abs_nonneg (T - t)]
  rw [Finset.sum_sub_distrib] at hE
  rw [trunc_twisted]
  change ‖∑ n ∈ Finset.Icc 1 X, F n‖ ≤ _
  calc
    _ ≤ ‖(∑ n ∈ Finset.Icc 1 X, F n) - ∑ n ∈ Finset.Icc 1 X, J n‖ +
        ‖∑ n ∈ Finset.Icc 1 X, J n‖ := by
          simpa only [dist_eq_norm, sub_zero] using
            (dist_triangle (∑ n ∈ Finset.Icc 1 X, F n) (∑ n ∈ Finset.Icc 1 X, J n) (0 : ℂ))
    _ ≤ _ := by linarith

private theorem weight_summable : Summable weight := by
  apply (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2)).of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with N hN
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg N)]
  unfold weight
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  exact one_div_le_one_div_of_le (sq_pos_of_ne_zero hn) (by linarith)

private theorem small_weight_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ s : Finset ℤ, Disjoint s (Finset.Icc (-(K : ℤ)) K) →
      (∑ N ∈ s, weight N) < ε := by
  obtain ⟨s, hs⟩ := weight_summable.vanishing (Iio_mem_nhds hε)
  let K := s.sup Int.natAbs
  have hK : s ⊆ Finset.Icc (-(K : ℤ)) K := by
    intro N hN
    have hh : N.natAbs ≤ K := Finset.le_sup (f := Int.natAbs) hN
    have hh' : (N.natAbs : ℤ) ≤ (K : ℤ) := by exact_mod_cast hh
    rw [← Int.abs_eq_natAbs, abs_le] at hh'
    exact Finset.mem_Icc.mpr hh'
  exact ⟨K, fun t ht => hs t (ht.mono_right hK)⟩

private theorem log_le_mass {X : ℕ} (hX : 1 ≤ X) : Real.log (X : ℝ) ≤ mass X := by
  have hpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  calc
    _ ≤ Real.log ((↑(X + 1)) : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast Nat.le_succ X)
    _ ≤ (harmonic X : ℝ) := log_add_one_le_harmonic X
    _ = _ := by simp [mass, harmonic_eq_sum_Icc]

private theorem counterexample (c : ℝ) (hc : 0 < c) :
    ∃ (X : ℕ) (f : ℕ → ℂ),
      3 ≤ X ∧
      IsCompletelyMultiplicativeBounded f ∧
      halaszL (truncDirichlet f X) (Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1) <
        c * intervalSup (truncDirichlet f X)
          (-((Real.log (X : ℝ)) ^ 2)) ((Real.log (X : ℝ)) ^ 2) := by
  obtain ⟨K, hK⟩ := small_weight_tail (ε := (c / 2) ^ 2) (by positivity)
  let T : ℝ := (K : ℝ) + 2
  let A : ℝ := 2 * T
  let B : ℝ := 2 + (A + 1) * inverseSquares
  have hT : 0 < T := by dsimp [T]; positivity
  have hB : 0 < B := by
    have hb := mul_nonneg (show 0 ≤ A + 1 by dsimp [A]; positivity) inverseSquares_nonneg
    dsimp [B]
    linarith
  obtain ⟨X, hX⟩ := exists_nat_gt (max 3 (Real.exp (max (T + 1) (4 * B / c))))
  have hX₃ : 3 ≤ X := by
    have h := (le_max_left (3 : ℝ) _).trans_lt hX
    exact_mod_cast h.le
  have hlog : max (T + 1) (4 * B / c) < Real.log (X : ℝ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).2 ((le_max_right _ _).trans_lt hX)
  have hlog₁ := (le_max_left (T + 1) (4 * B / c)).trans_lt hlog
  have hlog₂ := (le_max_right (T + 1) (4 * B / c)).trans_lt hlog
  have hlog_sq : T ≤ (Real.log (X : ℝ)) ^ 2 := by
    nlinarith [sq_nonneg (Real.log (X : ℝ) - 1)]
  let H := mass X
  have hHlog : Real.log (X : ℝ) ≤ H := log_le_mass (by omega)
  have hH : 0 < H := by linarith
  have hBc : 4 * B < c * H := by
    have hh := (div_lt_iff₀ hc).1 (hlog₂.trans_le hHlog)
    linarith
  let M := Nat.floor ((Real.log (X : ℝ)) ^ 2) + 1
  let G := truncDirichlet (twisted T) X
  have hMK : K ≤ M := by
    have h := Nat.le_floor (show (K : ℝ) ≤ (Real.log (X : ℝ)) ^ 2 by
      exact (show (K : ℝ) ≤ T by dsimp [T]; linarith).trans hlog_sq)
    exact h.trans (Nat.le_succ _)
  let small : Finset ℤ := Finset.Icc (-(K : ℤ)) K
  let all : Finset ℤ := Finset.Icc (-(M : ℤ)) M
  have hsub : small ⊆ all := by
    intro N hN
    have hk : (K : ℤ) ≤ M := by exact_mod_cast hMK
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hN
    exact Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩
  let V (N : ℤ) := intervalSup G ((N : ℝ) - 1 / 2) ((N : ℝ) + 1 / 2)
  have hsmall : ∀ N ∈ small, 0 ≤ V N ∧ V N ≤ B := by
    intro N hN
    apply interval_bounds (by linarith)
    intro t ht
    have ht' := center_subset hN ht
    have ht₁ : -(K : ℝ) - 1 / 2 ≤ t := ht'.1
    have ht₂ : t ≤ (K : ℝ) + 1 / 2 := ht'.2
    have hpos : 0 ≤ T - t := by dsimp [T]; linarith
    apply norm_twisted_off_peak T t A X (by omega)
    · rw [abs_of_nonneg hpos]
      dsimp [T]
      linarith
    · rw [abs_of_nonneg hpos]
      dsimp [A, T]
      linarith
  have hall (N : ℤ) : 0 ≤ V N ∧ V N ≤ H :=
    interval_bounds (by linarith) fun t _ => norm_le_mass T X t
  have hsmall_sum : (∑ N ∈ small, weight N * (V N) ^ 2) ≤ 4 * B ^ 2 := by
    calc
      _ ≤ ∑ N ∈ small, weight N * B ^ 2 := by
        apply Finset.sum_le_sum
        intro N hN
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hsmall N hN).1 (hsmall N hN).2 2)
          (weight_nonneg N)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sum_weight_le K) (sq_nonneg _)
  have htail_sum : (∑ N ∈ all \ small, weight N * (V N) ^ 2) ≤ (c / 2) ^ 2 * H ^ 2 := by
    calc
      _ ≤ ∑ N ∈ all \ small, weight N * H ^ 2 := by
        apply Finset.sum_le_sum
        intro N _
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hall N).1 (hall N).2 2)
          (weight_nonneg N)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right
          (hK (all \ small) Finset.sdiff_disjoint).le (sq_nonneg _)
  have hL : halaszL G M < c * H := by
    unfold halaszL
    change Real.sqrt (∑ N ∈ all, weight N * (V N) ^ 2) < c * H
    rw [Real.sqrt_lt' (mul_pos hc hH)]
    rw [← Finset.sum_sdiff hsub]
    have hsq : (4 * B) ^ 2 ≤ (c * H) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hBc.le 2
    have hp : 0 < (c * H) ^ 2 := by positivity
    nlinarith only [hsmall_sum, htail_sum, hsq, hp]
  refine ⟨X, twisted T, hX₃, twisted_bounded T, hL.trans_le ?_⟩
  apply mul_le_mul_of_nonneg_left _ hc.le
  have hpeak : T ∈ Set.Icc (-(Real.log (X : ℝ) ^ 2)) (Real.log (X : ℝ) ^ 2) :=
    ⟨by linarith [sq_nonneg (Real.log (X : ℝ))], hlog_sq⟩
  have hbounded : BddAbove ((fun t => ‖G t‖) ''
      Set.Icc (-(Real.log (X : ℝ) ^ 2)) (Real.log (X : ℝ) ^ 2)) :=
    ⟨H, by rintro _ ⟨t, _, rfl⟩; exact norm_le_mass T X t⟩
  exact (mass_le_norm_at T X).trans_le (le_csSup hbounded ⟨T, hpeak, rfl⟩)

end OMA.Aux_mo_297421

theorem OMA.solution : type_of% @OMA.S_mo_297421.main := by
  exact ⟨Aux_mo_297421.upper, Aux_mo_297421.upper_sup, Aux_mo_297421.lower,
    Aux_mo_297421.profile_mono, Aux_mo_297421.profile_exp, Aux_mo_297421.profile_bound,
    Aux_mo_297421.counterexample⟩
