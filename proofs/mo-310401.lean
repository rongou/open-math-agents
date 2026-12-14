import OMAStatements.S_mo_310401

open Filter MeasureTheory Set OMA.S_mo_310401
open scoped Topology ENNReal Interval

noncomputable section

private theorem abs_prod_summable {A B : Type*} {f : A → ℝ} {g : B → ℝ}
    (hf : Summable fun a => ‖f a‖) (hg : Summable fun b => ‖g b‖) :
    Summable fun x : A × B => ‖f x.1 * g x.2‖ := by
  simp only [norm_mul]
  have hn : ∀ x : A × B, 0 ≤ ‖f x.1‖ * ‖g x.2‖ :=
    fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  apply (summable_prod_of_nonneg hn).2
  refine ⟨fun a => hg.mul_left ‖f a‖, ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right (∑' b, ‖g b‖)

set_option maxHeartbeats 400000 in
private theorem hasSum_fin_prod {A R : Type*} [NormedCommRing R] [CompleteSpace R] (n : ℕ) (f : Fin n → A → R)
    (hf : ∀ i, Summable fun a => ‖f i a‖) :
    (Summable fun x : Fin n → A => ‖∏ i, f i (x i)‖) ∧
    HasSum (fun x : Fin n → A => ∏ i, f i (x i)) (∏ i, ∑' a, f i a) := by
  induction n with
  | zero =>
    letI : Unique (Fin 0 → A) := ⟨⟨Fin.elim0⟩, fun x => funext fun i => i.elim0⟩
    letI := Fintype.ofFinite (Fin 0 → A)
    constructor
    · exact (hasSum_fintype _).summable
    · simp
  | succ n ih =>
    obtain ⟨hab, hb⟩ := ih (fun i => f i.succ) (fun i => hf i.succ)
    let e : A × (Fin n → A) ≃ (Fin (n + 1) → A) := Fin.consEquiv (fun _ => A)
    let F (x : Fin (n + 1) → A) : R := ∏ i, f i (x i)
    let G (x : A × (Fin n → A)) : R := f 0 x.1 * ∏ i, f i.succ (x.2 i)
    have he (x : A × (Fin n → A)) : F (e x) = G x := by
      simp only [F, G, e, Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ]
    have hn : (fun x => ‖F x‖) ∘ e = fun x => ‖G x‖ :=
      funext fun x => congrArg (fun z : R => ‖z‖) (he x)
    have hp := (hf 0).mul_norm hab
    change Summable (fun x => ‖G x‖) at hp
    constructor
    · apply e.summable_iff.1
      change Summable ((fun x => ‖F x‖) ∘ e)
      rw [hn]
      exact hp
    · apply e.hasSum_iff.1
      change HasSum (F ∘ e) _
      rw [show F ∘ e = G from funext he, Fin.prod_univ_succ]
      have hs := (hf 0).of_norm.hasSum.mul hb hp.of_norm
      exact hs

private theorem weight_reflect (t : ℝ) (a : ℤ) : weight t (1 - a) = -weight t a := by
  unfold weight
  rw [show (2 * (1 - a) - 1 : ℤ) = 1 - 2 * a by ring,
    show (1 - 2 * (1 - a) : ℤ) = 2 * a - 1 by ring, ← neg_sub, inv_neg]

private theorem weight_eq {t : ℝ} (ht : 0 < t) (a : ℤ) :
    weight t a = t ^ (2 * a - 1 : ℤ) / (t ^ (4 * a - 2 : ℤ) - 1) := by
  let u : ℝ := t ^ (2 * a - 1 : ℤ)
  have hu : u ≠ 0 := (zpow_pos ht _).ne'
  have h₁ : t ^ (1 - 2 * a : ℤ) = u⁻¹ := by
    rw [show (1 - 2 * a : ℤ) = -(2 * a - 1) by ring, zpow_neg]
  have h₂ : t ^ (4 * a - 2 : ℤ) = u * u := by
    rw [show (4 * a - 2 : ℤ) = (2 * a - 1) + (2 * a - 1) by ring,
      zpow_add₀ ht.ne']
  rw [weight, h₁, h₂, show t ^ (2 * a - 1 : ℤ) = u from rfl,
    show u - u⁻¹ = (u * u - 1) / u by field_simp,
    inv_div]

private theorem abs_weight_summable {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    Summable fun a : ℤ => ‖weight t a‖ := by
  have hpos : Summable fun n : ℕ => ‖weight t ((n : ℤ) + 1)‖ := by
    have hgeom := (summable_geometric_of_abs_lt_one
      (r := t ^ 2) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith)).mul_left
        (t / (1 - t ^ 2))
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
    intro n
    have hpow : t ^ (2 * ((n : ℤ) + 1) - 1 : ℤ) = (t ^ 2) ^ n * t := by
      rw [show (2 * ((n : ℤ) + 1) - 1 : ℤ) = 2 * (n : ℤ) + 1 by ring,
        zpow_add₀ ht.ne', zpow_mul, zpow_natCast]
      simp
    have hpow' : t ^ (4 * ((n : ℤ) + 1) - 2 : ℤ) =
        (t ^ 2) ^ (2 * n) * t ^ 2 := by
      rw [show (4 * ((n : ℤ) + 1) - 2 : ℤ) = 2 * ((2 * n : ℕ) : ℤ) + 2 by
        push_cast; ring, zpow_add₀ ht.ne', zpow_mul, zpow_natCast]
      norm_num
    have hle : t ^ (4 * ((n : ℤ) + 1) - 2 : ℤ) ≤ t ^ 2 := by
      rw [hpow']
      exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (sq_nonneg _) (by nlinarith))
    rw [weight_eq ht, Real.norm_eq_abs, abs_div, abs_of_pos (zpow_pos ht _),
      abs_of_neg (by nlinarith : t ^ (4 * ((n : ℤ) + 1) - 2 : ℤ) - 1 < 0), neg_sub, hpow]
    calc
      (t ^ 2) ^ n * t / (1 - t ^ (4 * ((n : ℤ) + 1) - 2 : ℤ))
          ≤ (t ^ 2) ^ n * t / (1 - t ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by nlinarith) (by linarith)
      _ = t / (1 - t ^ 2) * (t ^ 2) ^ n := by ring
  apply Summable.of_nat_of_neg
  · exact (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hpos)
  · exact hpos.congr fun n => by
      rw [show -(n : ℤ) = 1 - ((n : ℤ) + 1) by omega, weight_reflect, norm_neg]

private def stepValue (t : ℝ) (a : ℤ) : ℝ :=
  (1 - t ^ (4 * a - 2 : ℤ))⁻¹

private theorem exponent_ne_one {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    {j : ℤ} (hj : j ≠ 0) : t ^ j ≠ 1 := by
  intro h
  exact hj ((zpow_right_injective₀ ht ht'.ne) (h.trans (zpow_zero t).symm))

/-- Partial fractions convert the Fourier convolution into a telescoping difference. -/
private theorem convolution_identity {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (a m : ℤ) :
    (1 - t ^ (4 * m : ℤ)) * (weight t a * weight t (m + 1 - a)) =
      t ^ (2 * m : ℤ) * (stepValue t a - stepValue t (a - m)) := by
  let u : ℝ := t ^ (2 * a - 1 : ℤ)
  let v : ℝ := t ^ (2 * (m + 1 - a) - 1 : ℤ)
  have huv : u * v = t ^ (2 * m : ℤ) := by
    rw [← zpow_add₀ ht.ne']
    congr 1
    ring
  have hu : t ^ (4 * a - 2 : ℤ) = u * u := by
    rw [← zpow_add₀ ht.ne']
    congr 1
    ring
  have hv : t ^ (4 * (m + 1 - a) - 2 : ℤ) = v * v := by
    rw [← zpow_add₀ ht.ne']
    congr 1
    ring
  have hneg : t ^ (4 * (a - m) - 2 : ℤ) = (v * v)⁻¹ := by
    rw [← zpow_add₀ ht.ne', ← zpow_neg]
    congr 1
    ring
  have hm : t ^ (4 * m : ℤ) = (u * v) * (u * v) := by
    rw [huv, ← zpow_add₀ ht.ne']
    congr 1
    ring
  have hnu := exponent_ne_one ht ht' (show (4 * a - 2 : ℤ) ≠ 0 by omega)
  have hnv := exponent_ne_one ht ht' (show (4 * (m + 1 - a) - 2 : ℤ) ≠ 0 by omega)
  have hneg' := exponent_ne_one ht ht' (show (4 * (a - m) - 2 : ℤ) ≠ 0 by omega)
  rw [hu] at hnu
  rw [hv] at hnv
  rw [hneg] at hneg'
  have hv0 : v * v ≠ 0 := (mul_pos (zpow_pos ht _) (zpow_pos ht _)).ne'
  rw [weight_eq ht, weight_eq ht, stepValue, stepValue, hu, hv, hneg, hm, ← huv]
  change (1 - u * v * (u * v)) * (u / (u * u - 1) * (v / (v * v - 1))) =
    u * v * ((1 - u * u)⁻¹ - (1 - (v * v)⁻¹)⁻¹)
  have hfrac : (1 - (v * v)⁻¹)⁻¹ = (v * v) / (v * v - 1) := by
    rw [show 1 - (v * v)⁻¹ = (v * v - 1) / (v * v) by
      rw [sub_div, div_self hv0, one_div], inv_div]
  rw [hfrac]
  have hU : u * u - 1 ≠ 0 := sub_ne_zero.mpr hnu
  have hV : v * v - 1 ≠ 0 := sub_ne_zero.mpr hnv
  have hU' : 1 - u * u ≠ 0 := sub_ne_zero.mpr hnu.symm
  rw [← one_div, div_sub_div 1 (v * v) hU' hV, div_mul_div_comm]
  simp only [← mul_div_assoc]
  apply (div_eq_div_iff (mul_ne_zero hU hV) (mul_ne_zero hU' hV)).2
  ring

private theorem step_reflect {t : ℝ} (ht : 0 < t) (ht' : t < 1) (a : ℤ) :
    stepValue t (1 - a) = 1 - stepValue t a := by
  have h := exponent_ne_one ht ht' (show (4 * a - 2 : ℤ) ≠ 0 by omega)
  unfold stepValue
  rw [show (4 * (1 - a) - 2 : ℤ) = -(4 * a - 2) by ring, zpow_neg]
  have h₀ : t ^ (4 * a - 2 : ℤ) ≠ 0 := (zpow_pos ht _).ne'
  field_simp [h₀, sub_ne_zero.mpr h, sub_ne_zero.mpr h.symm]
  <;> ring

private theorem hasSum_differences (f : ℕ → ℝ) (L : ℝ)
    (hf : Tendsto f atTop (𝓝 L)) (hs : Summable fun n => f (n + 1) - f n) :
    HasSum (fun n => f (n + 1) - f n) (L - f 0) := by
  have he (N : ℕ) : (∑ n ∈ Finset.range N, (f (n + 1) - f n)) = f N - f 0 := by
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; ring
  have hlim := hs.hasSum.tendsto_sum_nat
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim (hf.sub_const (f 0)) ▸ hs.hasSum

set_option maxHeartbeats 400000 in
/-- The unit step sums to the difference of the two limiting values. -/
private theorem step_hasSum {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hw : Summable fun a : ℤ => ‖weight t a‖) :
    HasSum (fun a : ℤ => stepValue t a - stepValue t (a - 1)) 1 := by
  have hc := ((abs_prod_summable hw hw).comp_injective
    (show Function.Injective (fun a : ℤ => (a, (2 : ℤ) - a)) from
      fun _ _ h => congrArg Prod.fst h)).of_norm
  have hd := (hc.mul_left (1 - t ^ (4 : ℤ))).mul_left ((t ^ (2 : ℤ))⁻¹)
  have hs : Summable fun a : ℤ => stepValue t a - stepValue t (a - 1) :=
    hd.congr fun a => by
      change (t ^ (2 : ℤ))⁻¹ * ((1 - t ^ (4 : ℤ)) *
        (weight t a * weight t (2 - a))) = _
      have he := convolution_identity ht ht' a 1
      norm_num only [Int.mul_one, Int.reduceAdd] at he
      rw [he, ← mul_assoc, inv_mul_cancel₀ (zpow_pos ht _).ne', one_mul]
  have hlim (j : ℤ) : Tendsto (fun n : ℕ => stepValue t ((n : ℤ) + j)) atTop (𝓝 1) := by
    have hz : Tendsto (fun n : ℕ => (t ^ 4) ^ n * t ^ (4 * j - 2 : ℤ)) atTop
        (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : (0 : ℝ) ≤ t ^ 4)
        (pow_lt_one₀ ht.le ht' (by decide))).mul_const (t ^ (4 * j - 2 : ℤ))
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
    have h' := h.inv₀ (by norm_num : (1 - 0 : ℝ) ≠ 0)
    simpa only [stepValue, show ∀ n : ℕ, (4 * ((n : ℤ) + j) - 2 : ℤ) =
        4 * (n : ℤ) + (4 * j - 2) by intro; ring,
      zpow_add₀ ht.ne', zpow_mul, zpow_natCast, zpow_ofNat, sub_zero, inv_one] using h'
  have hpos : HasSum (fun n : ℕ => stepValue t n - stepValue t ((n : ℤ) - 1))
      (1 - stepValue t (-1)) := by
    have hs' : Summable (fun n : ℕ => stepValue t n - stepValue t ((n : ℤ) - 1)) :=
      hs.comp_injective (Nat.cast_injective (R := ℤ))
    have h' := hasSum_differences (fun n : ℕ => stepValue t ((n : ℤ) - 1)) 1
      (by simpa only [sub_eq_add_neg] using hlim (-1))
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_zero, zero_sub,
      Function.comp_apply] using h' (by simpa only [Nat.cast_add, Nat.cast_one,
        add_sub_cancel_right] using hs')
  have hn : HasSum (fun n : ℕ => stepValue t (-((n : ℤ) + 1)) -
      stepValue t (-((n : ℤ) + 1) - 1)) (1 - stepValue t 2) := by
    have he (n : ℕ) : stepValue t (-((n : ℤ) + 1)) - stepValue t (-((n : ℤ) + 1) - 1) =
        stepValue t (n + 3 : ℤ) - stepValue t (n + 2 : ℤ) := by
      rw [show -((n : ℤ) + 1) = 1 - ((n : ℤ) + 2) by omega,
        show (1 - ((n : ℤ) + 2) - 1 : ℤ) = 1 - ((n : ℤ) + 3) by omega,
        step_reflect ht ht', step_reflect ht ht']
      ring
    have hs' := hs.comp_injective (show Function.Injective (fun n : ℕ => -((n : ℤ) + 1)) from
      fun x y hxy => Nat.cast_injective (R := ℤ) (by simpa using neg_injective hxy))
    change Summable (fun n : ℕ => stepValue t (-((n : ℤ) + 1)) -
      stepValue t (-((n : ℤ) + 1) - 1)) at hs'
    simp only [he] at hs'
    simp_rw [he]
    have h' := hasSum_differences (fun n : ℕ => stepValue t ((n : ℤ) + 2)) 1 (hlim 2)
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc, show (1 : ℤ) + 2 = 3 from rfl,
      Nat.cast_zero, zero_add] using h' (by simpa only [Nat.cast_add, Nat.cast_one, add_assoc,
        show (1 : ℤ) + 2 = 3 from rfl] using hs')
  have hfull := HasSum.of_nat_of_neg_add_one
    (f := fun a : ℤ => stepValue t a - stepValue t (a - 1)) hpos hn
  have he : (1 - stepValue t (-1)) + (1 - stepValue t 2) = 1 := by
    have h := step_reflect ht ht' (-1)
    norm_num at h
    linarith
  exact he ▸ hfull

set_option maxHeartbeats 400000 in
private theorem steps_hasSum {t : ℝ}
    (h : HasSum (fun a : ℤ => stepValue t a - stepValue t (a - 1)) 1) :
    ∀ m : ℤ, HasSum (fun a : ℤ => stepValue t a - stepValue t (a - m)) (m : ℝ) := by
  have shift (k : ℤ) :
      HasSum (fun a : ℤ => stepValue t (a - k) - stepValue t (a - k - 1)) 1 :=
    (Equiv.subRight k).hasSum_iff.2 h
  have positive (k : ℕ) :
      HasSum (fun a : ℤ => stepValue t a - stepValue t (a - (k : ℤ))) (k : ℝ) := by
    induction k with
    | zero => simp
    | succ k hk =>
      have he : (fun a : ℤ => stepValue t a - stepValue t (a - (((k + 1 : ℕ) : ℤ)))) =
          (fun a : ℤ => (stepValue t a - stepValue t (a - (k : ℤ))) +
            (stepValue t (a - (k : ℤ)) - stepValue t (a - (k : ℤ) - 1))) := by
        funext a
        rw [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
        ring
      rw [he, Nat.cast_succ]
      exact hk.add (shift (k : ℤ))
  intro m
  cases m with
  | ofNat k =>
    simpa using positive k
  | negSucc k =>
    have hm := positive (k + 1)
    have h' := (Equiv.addRight ((k + 1 : ℕ) : ℤ)).hasSum_iff.2 hm
    change HasSum (fun a : ℤ => stepValue t (a + ((k + 1 : ℕ) : ℤ)) -
      stepValue t (a + ((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ))) ((k + 1 : ℕ) : ℝ) at h'
    have he : (fun a : ℤ => stepValue t a - stepValue t (a - Int.negSucc k)) =
        (fun a : ℤ => -(stepValue t (a + ((k + 1 : ℕ) : ℤ)) -
          stepValue t (a + ((k + 1 : ℕ) : ℤ) - ((k + 1 : ℕ) : ℤ)))) := by
      funext a
      rw [add_sub_cancel_right, show (Int.negSucc k) = -((k + 1 : ℕ) : ℤ) by omega,
        sub_neg_eq_add]
      ring
    rw [he]
    simpa only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one] using h'.neg

private theorem coefficient_hasSum {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hw : Summable fun a : ℤ => ‖weight t a‖) (m : ℤ) :
    HasSum (fun a : ℤ => weight t a * weight t (m + 1 - a)) (coefficient t m) := by
  by_cases hm : m = 0
  · subst m
    have hab := ((abs_prod_summable hw hw).comp_injective
      (show Function.Injective (fun a : ℤ => (a, a)) from
        fun _ _ h => congrArg Prod.fst h)).of_norm.hasSum.neg
    simpa only [coefficient, if_true, zeroCoefficient, zero_add, weight_reflect,
      mul_neg, pow_two, Function.comp_apply] using hab
  · simp only [coefficient, if_neg hm]
    have hb := (steps_hasSum (step_hasSum ht ht' hw) m).mul_left (t ^ (2 * m : ℤ))
    simp_rw [← convolution_identity ht ht' _ m] at hb
    have hn : 1 - t ^ (4 * m : ℤ) ≠ 0 :=
      sub_ne_zero.mpr (exponent_ne_one ht ht' (by omega)).symm
    have hh := hb.mul_left ((1 - t ^ (4 * m : ℤ))⁻¹)
    have he (a : ℤ) : (1 - t ^ (4 * m : ℤ))⁻¹ * ((1 - t ^ (4 * m : ℤ)) *
        (weight t a * weight t (m + 1 - a))) = weight t a * weight t (m + 1 - a) := by
      rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
    have hf : (fun a : ℤ => (1 - t ^ (4 * m : ℤ))⁻¹ * ((1 - t ^ (4 * m : ℤ)) *
        (weight t a * weight t (m + 1 - a)))) =
        (fun a => weight t a * weight t (m + 1 - a)) := funext he
    rw [hf] at hh
    have he' : (1 - t ^ (4 * m : ℤ))⁻¹ * (t ^ (2 * m : ℤ) * (m : ℝ)) =
        (m : ℝ) * t ^ (2 * m : ℤ) / (1 - t ^ (4 * m : ℤ)) := by
      rw [div_eq_mul_inv]
      ring
    exact he' ▸ hh

private def siteWeight (t : ℝ) (x : Quad) : ℝ :=
  weight t x.1 * weight t x.2.1 * weight t x.2.2.1 * weight t x.2.2.2

private def siteIndices (r s : ℤ) (x : ℤ × ℤ) : Quad :=
  (x.2, r - 2 * x.1 - s + 2 - x.2, x.1 + s, x.1)

private theorem siteIndices_injective (r s : ℤ) : Function.Injective (siteIndices r s) := by
  intro x y h
  exact Prod.ext (congrArg (fun z : Quad => z.2.2.2) h) (congrArg Prod.fst h)

private theorem site_abs_summable {t : ℝ} (hw : Summable fun a : ℤ => ‖weight t a‖) :
    Summable fun x : Quad => ‖siteWeight t x‖ := by
  simpa only [siteWeight, mul_assoc] using
    abs_prod_summable hw (abs_prod_summable hw (abs_prod_summable hw hw))

private theorem norm_fibers_summable {A B : Type*} {f : A × B → ℝ}
    (hf : Summable fun x => ‖f x‖) :
    Summable fun a => ‖∑' b, f (a, b)‖ := by
  refine hf.prod.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
  exact norm_tsum_le_tsum_norm (hf.prod_factor a)

private theorem transition_hasSum {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) (hw : Summable fun a : ℤ => ‖weight t a‖)
    (r s : ℤ) :
    (Summable fun d =>
      ‖coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d‖) ∧
    (Summable fun x => ‖siteWeight t (siteIndices r s x)‖) ∧
    HasSum (fun x => siteWeight t (siteIndices r s x)) (transition t r s) := by
  have hab := (site_abs_summable hw).comp_injective (siteIndices_injective r s)
  have hf (d : ℤ) : HasSum (fun a => siteWeight t (siteIndices r s (d, a)))
      (coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d) := by
    have h := ((coefficient_hasSum ht ht' hw (r - 2 * d - s + 1)).mul_right
      (weight t (d + s))).mul_right (weight t d)
    simpa only [siteWeight, siteIndices, show (1 : ℤ) + 1 = 2 by decide, add_assoc] using h
  refine ⟨?_, hab, ?_⟩
  · simpa only [fun d => (hf d).tsum_eq] using norm_fibers_summable hab
  · unfold transition
    have he := hab.of_norm.tsum_prod
    simp only [fun d => (hf d).tsum_eq] at he
    exact he ▸ hab.of_norm.hasSum

/-- Retain the outgoing difference and two free indices at each site. -/
private def pathEquiv {n : ℕ} (p : Fin n → Fin n) :
    ((Fin n → ℤ) × (Fin n → ℤ × ℤ)) ≃ {x : Fin n → Quad // constrained p x} where
  toFun x := ⟨fun i => siteIndices (x.1 (p i)) (x.1 i) (x.2 i), by
    intro i
    dsimp [siteIndices]
    ring⟩
  invFun x := (fun i => (x.val i).2.2.1 - (x.val i).2.2.2,
    fun i => ((x.val i).2.2.2, (x.val i).1))
  left_inv x := by
    apply Prod.ext <;> funext i <;> simp [siteIndices]
  right_inv x := by
    apply Subtype.ext
    funext i
    have hi := x.property i
    dsimp [siteIndices]
    ext <;> simp <;> omega

set_option maxHeartbeats 400000 in
private theorem evaluate {n : ℕ} (p : Fin n → Fin n) {t : ℝ}
    (ht : 0 < t) (ht' : t < 1) :
    (Summable fun x => ‖fourierTerm t p x‖) ∧
    (∀ r s : ℤ, Summable fun d =>
      ‖coefficient t (r - 2 * d - s + 1) * weight t (d + s) * weight t d‖) ∧
    (Summable fun m : Fin n → ℤ => ‖∏ i, transition t (m (p i)) (m i)‖) ∧
    (∑' x, fourierTerm t p x) = ∑' m : Fin n → ℤ, ∏ i, transition t (m (p i)) (m i) := by
  classical
  let g : (Fin n → ℤ) × (Fin n → ℤ × ℤ) → ℝ :=
    fun z => ∏ i, siteWeight t (siteIndices (z.1 (p i)) (z.1 i) (z.2 i))
  have hw := abs_weight_summable ht ht'
  have hab := (hasSum_fin_prod n (fun _ => siteWeight t) (fun _ => site_abs_summable hw)).1
  have hf : Summable fun x => ‖fourierTerm t p x‖ := by
    apply hab.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro x
    by_cases hx : constrained p x
    · simp [fourierTerm, hx, siteWeight]
    · rw [fourierTerm, if_neg hx, norm_zero]
      exact norm_nonneg _
  have hu := (hab.comp_injective
    (Subtype.val_injective (p := constrained p))).comp_injective (pathEquiv p).injective
  have hg : Summable fun z => ‖g z‖ := hu
  have hrow (m : Fin n → ℤ) :
      HasSum (fun x => g (m, x)) (∏ i, transition t (m (p i)) (m i)) := by
    have h i := transition_hasSum ht ht' hw (m (p i)) (m i)
    have hs := (hasSum_fin_prod n (fun i x => siteWeight t (siteIndices (m (p i)) (m i) x))
      (fun i => (h i).2.1)).2
    simpa only [g, Prod.fst, Prod.snd, fun i => (h i).2.2.tsum_eq] using hs
  refine ⟨hf, fun r s => (transition_hasSum ht ht' hw r s).1, ?_, ?_⟩
  · simpa only [fun m => (hrow m).tsum_eq] using norm_fibers_summable hg
  · calc
      (∑' x, fourierTerm t p x) =
          ∑' x : {x : Fin n → Quad // constrained p x}, ∏ i, siteWeight t (x.val i) := by
        let S : Set (Fin n → Quad) := {x | constrained p x}
        have he : fourierTerm t p = S.indicator (fun x => ∏ i, siteWeight t (x i)) := by
          funext x
          by_cases hx : constrained p x <;> simp [fourierTerm, hx, S, Set.indicator, siteWeight]
        rw [he]
        exact (tsum_subtype S (fun x => ∏ i, siteWeight t (x i))).symm
      _ = ∑' z, g z := ((pathEquiv p).tsum_eq _).symm
      _ = _ := (hg.of_norm.hasSum.prod_fiberwise hrow).tsum_eq.symm

private def modeTerm (t x : ℝ) (a : ℤ) : ℂ :=
  (weight t a : ℂ) * halfMode a x

private theorem norm_modeTerm (t x : ℝ) (a : ℤ) :
    ‖modeTerm t x a‖ = ‖weight t a‖ := by
  rw [modeTerm, norm_mul, Complex.norm_real, halfMode, Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem continuous_snModes {t : ℝ} (hw : Summable fun a => ‖weight t a‖) :
    Continuous (snModes t) := by
  apply continuous_tsum (u := fun a => ‖weight t a‖)
  · intro a
    unfold halfMode
    fun_prop
  · exact hw
  · intro a x
    exact (norm_modeTerm t x a).le

private theorem snModes_neg (t x : ℝ) : snModes t (-x) = -snModes t x := by
  let e : ℤ ≃ ℤ := ⟨fun a => 1 - a, fun a => 1 - a,
    by intro a; change 1 - (1 - a) = a; omega,
    by intro a; change 1 - (1 - a) = a; omega⟩
  have he (a : ℤ) : modeTerm t (-x) (e a) = -modeTerm t x a := by
    have hm : halfMode (1 - a) (-x) = halfMode a x := by
      unfold halfMode
      congr 2
      push_cast
      ring
    simp [modeTerm, e, weight_reflect, hm]
  change (∑' a, modeTerm t (-x) a) = -(∑' a, modeTerm t x a)
  rw [← e.tsum_eq (modeTerm t (-x))]
  simp only [he, tsum_neg]

private theorem halfMode_add_period (a : ℤ) (x : ℝ) :
    halfMode a (x + 2 * Real.pi) = -halfMode a x := by
  have hp : Complex.exp ((a : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) -
      (Real.pi : ℂ) * Complex.I) = -1 := by
    rw [Complex.exp_sub, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow,
      Complex.exp_pi_mul_I]
    norm_num
  unfold halfMode
  rw [show ((((a : ℝ) - 1 / 2) * (x + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      ((((a : ℝ) - 1 / 2) * x : ℝ) : ℂ) * Complex.I +
      ((a : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) - (Real.pi : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_add, hp, mul_neg_one]

private theorem snModes_add_period (t x : ℝ) : snModes t (x + 2 * Real.pi) = -snModes t x := by
  simp [snModes, halfMode_add_period, tsum_neg]

private theorem snModes_sub_period (t x : ℝ) : snModes t (x - 2 * Real.pi) = -snModes t x := by
  have h := snModes_add_period t (x - 2 * Real.pi)
  rw [sub_add_cancel] at h
  rw [h, neg_neg]

private theorem snModes_reflect (t x : ℝ) : snModes t (2 * Real.pi - x) = snModes t x := by
  rw [show 2 * Real.pi - x = -x + 2 * Real.pi by ring, snModes_add_period, snModes_neg, neg_neg]

private theorem rho_reflect_left (t x y : ℝ) : rho t (2 * Real.pi - x) y = rho t x y := by
  unfold rho jacobiSnScaled
  rw [show 2 * Real.pi - x + y = 2 * Real.pi - (x - y) by ring,
    show 2 * Real.pi - x - y = 2 * Real.pi - (x + y) by ring]
  simp only [snModes_reflect]
  ring

private theorem rho_reflect_right (t x y : ℝ) : rho t x (2 * Real.pi - y) = rho t x y := by
  unfold rho jacobiSnScaled
  rw [show x + (2 * Real.pi - y) = x - y + 2 * Real.pi by ring,
    show x - (2 * Real.pi - y) = x + y - 2 * Real.pi by ring,
    snModes_add_period, snModes_sub_period]
  ring

private def foldInterval (x : ℝ) : ℝ :=
  if x ≤ Real.pi then x else 2 * Real.pi - x

private theorem measurable_foldInterval : Measurable foldInterval := by
  exact measurable_id.piecewise measurableSet_Iic (by fun_prop)

private theorem foldInterval_measure :
    MeasurePreserving foldInterval (volume.restrict (Ioc 0 (2 * Real.pi)))
      ((2 : ℝ≥0∞) • volume.restrict (Ioc 0 Real.pi)) := by
  refine ⟨measurable_foldInterval, ?_⟩
  have hu : Ioc 0 (2 * Real.pi) = Ioc 0 Real.pi ∪ Ioc Real.pi (2 * Real.pi) := by
    ext x
    simp only [mem_Ioc, mem_union]
    constructor
    · intro hx
      by_cases h : x ≤ Real.pi
      · exact Or.inl ⟨hx.1, h⟩
      · exact Or.inr ⟨lt_of_not_ge h, hx.2⟩
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2, Real.pi_pos]
  have hd : Disjoint (Ioc (0 : ℝ) Real.pi) (Ioc Real.pi (2 * Real.pi)) := by
    rw [Set.disjoint_left]
    exact fun _ a b => (not_lt_of_ge a.2) b.1
  have h₁ : foldInterval =ᵐ[volume.restrict (Ioc 0 Real.pi)] id := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact if_pos hx.2
  have h₂ : foldInterval =ᵐ[volume.restrict (Ioc Real.pi (2 * Real.pi))]
      (fun x => 2 * Real.pi - x) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact if_neg (not_le.mpr hx.1)
  have hpre : (fun x : ℝ => 2 * Real.pi - x) ⁻¹' Ico 0 Real.pi =
      Ioc Real.pi (2 * Real.pi) := by
    ext x
    simp only [mem_preimage, mem_Ico, mem_Ioc]
    constructor <;> intro h <;> exact ⟨by linarith [h.2], by linarith [h.1]⟩
  rw [hu, Measure.restrict_union hd measurableSet_Ioc,
    Measure.map_add _ _ measurable_foldInterval, Measure.map_congr h₁, Measure.map_id,
    Measure.map_congr h₂, ← hpre, ← Measure.restrict_map (by fun_prop) measurableSet_Ico,
    (volume.measurePreserving_sub_left (2 * Real.pi)).map_eq,
    Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact (two_smul ℝ≥0∞ _).symm

private theorem twice_interval_finite (b : ℝ) :
    IsFiniteMeasure ((2 : ℝ≥0∞) • volume.restrict (Ioc 0 b)) :=
  ⟨by
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩

private theorem product_measure_scale (n : ℕ) (b : ℝ) :
    Measure.pi (fun _ : Fin n => (2 : ℝ≥0∞) • volume.restrict (Ioc 0 b)) =
      (2 : ℝ≥0∞) ^ n • boxMeasure n b := by
  have := twice_interval_finite b
  apply Measure.pi_eq (μ := fun _ : Fin n => (2 : ℝ≥0∞) • volume.restrict (Ioc 0 b))
  intro s hs
  simp [boxMeasure, Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

/-- Folding each coordinate doubles its restricted Lebesgue measure. -/
private theorem reflect_integral {t : ℝ} (hw : Summable fun a => ‖weight t a‖) (n : ℕ) :
    cyclicIntegral t n (2 * Real.pi) = (2 : ℂ) ^ (n + 1) * cyclicIntegral t n Real.pi := by
  let F (x : Fin (n + 1) → ℝ) : ℂ := ∏ i, rho t (x i) (x (i + 1))
  let fold (x : Fin (n + 1) → ℝ) (i : Fin (n + 1)) := foldInterval (x i)
  have hf : Continuous F := by
    have hc : Continuous (jacobiSnScaled t) := continuous_const.mul (continuous_snModes hw)
    unfold F rho
    fun_prop
  have he (x : Fin (n + 1) → ℝ) : F (fold x) = F x := by
    apply Finset.prod_congr rfl
    intro i _
    change rho t (foldInterval (x i)) (foldInterval (x (i + 1))) = _
    unfold foldInterval
    split <;> split <;> simp [rho_reflect_left, rho_reflect_right]
  have := twice_interval_finite Real.pi
  have hm : MeasurePreserving fold (boxMeasure (n + 1) (2 * Real.pi))
      (Measure.pi fun _ : Fin (n + 1) => (2 : ℝ≥0∞) • volume.restrict (Ioc 0 Real.pi)) :=
    measurePreserving_pi _ _ fun _ => foldInterval_measure
  have hi := integral_map hm.measurable.aemeasurable
    (f := F) (μ := boxMeasure (n + 1) (2 * Real.pi)) hf.aestronglyMeasurable
  rw [hm.map_eq, product_measure_scale, integral_smul_measure] at hi
  change (∫ x, F x ∂boxMeasure (n + 1) (2 * Real.pi)) =
    (2 : ℂ) ^ (n + 1) * ∫ x, F x ∂boxMeasure (n + 1) Real.pi
  simpa [he, Algebra.smul_def, ENNReal.toReal_pow] using hi.symm

private def outgoing (q : Quad) : ℤ := q.2.2.1 - q.2.2.2

private def incoming (q : Quad) : ℤ := q.1 + q.2.1 + q.2.2.1 + q.2.2.2 - 2

private def intExponent (m : ℤ) (x : ℝ) : ℂ :=
  (((m : ℝ) * x : ℝ) : ℂ) * Complex.I

/-- The third index is assigned to the difference and the fourth to the sum. -/
private def siteMode (t x y : ℝ) (q : Quad) : ℂ :=
  (siteWeight t q : ℂ) * Complex.exp
    (intExponent (incoming q) x - intExponent (outgoing q) y)

private theorem siteMode_eq (t x y : ℝ) (q : Quad) :
    siteMode t x y q = modeTerm t x q.1 *
      (modeTerm t x q.2.1 * (modeTerm t (x - y) q.2.2.1 * modeTerm t (x + y) q.2.2.2)) := by
  let E (a : ℤ) (z : ℝ) : ℂ := ((((a : ℝ) - 1 / 2) * z : ℝ) : ℂ) * Complex.I
  have h : intExponent (incoming q) x - intExponent (outgoing q) y =
      E q.1 x + E q.2.1 x + E q.2.2.1 (x - y) + E q.2.2.2 (x + y) := by
    simp only [intExponent, incoming, outgoing, E]
    push_cast
    ring
  unfold siteMode
  rw [h]
  simp only [Complex.exp_add, siteWeight, modeTerm, halfMode, E, Complex.ofReal_mul]
  ring

private theorem siteMode_hasSum {t : ℝ} (hw : Summable fun a => ‖weight t a‖) (x y : ℝ) :
    (Summable fun q => ‖siteMode t x y q‖) ∧
    HasSum (siteMode t x y) (snModes t x ^ 2 * snModes t (x + y) * snModes t (x - y)) := by
  have hn (z : ℝ) : Summable fun a => ‖modeTerm t z a‖ := by
    simpa only [norm_modeTerm] using hw
  have hm {A B : Type} {f : A → ℂ} {g : B → ℂ}
      (hf : Summable (fun a => ‖f a‖)) (hg : Summable (fun b => ‖g b‖)) :
      (Summable fun p : A × B => ‖f p.1 * g p.2‖) ∧
      HasSum (fun p : A × B => f p.1 * g p.2) ((∑' a, f a) * ∑' b, g b) :=
    ⟨hf.mul_norm hg, hf.of_norm.hasSum.mul hg.of_norm.hasSum (hf.mul_norm hg).of_norm⟩
  obtain ⟨hcd, hcd'⟩ := hm (hn (x - y)) (hn (x + y))
  obtain ⟨hbcd, hbcd'⟩ := hm (hn x) hcd
  obtain ⟨habcd, habcd'⟩ := hm (hn x) hbcd
  rw [hbcd'.tsum_eq, hcd'.tsum_eq] at habcd'
  rw [show siteMode t x y = _ from funext (siteMode_eq t x y)]
  exact ⟨habcd, by simpa only [snModes, modeTerm, pow_two, mul_assoc, mul_left_comm,
    mul_comm] using habcd'⟩

private def cyclicMode {n : ℕ} (t : ℝ) (q : Fin (n + 1) → Quad)
    (x : Fin (n + 1) → ℝ) : ℂ :=
  ∏ i, siteMode t (x i) (x (i + 1)) (q i)

private theorem norm_cyclicMode {n : ℕ} (t : ℝ) (q : Fin (n + 1) → Quad)
    (x : Fin (n + 1) → ℝ) :
    ‖cyclicMode t q x‖ = ‖∏ i, siteWeight t (q i)‖ := by
  simp only [cyclicMode, norm_prod, siteMode, norm_mul, Complex.norm_real]
  apply Finset.prod_congr rfl
  intro i _
  rw [show intExponent (incoming (q i)) (x i) - intExponent (outgoing (q i)) (x (i + 1)) =
      (((incoming (q i) : ℝ) * x i - (outgoing (q i) : ℝ) * x (i + 1) : ℝ) : ℂ) *
        Complex.I by unfold intExponent; push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem cycle_expansion {n : ℕ} {t : ℝ} (hw : Summable fun a => ‖weight t a‖)
    (x : Fin (n + 1) → ℝ) :
    (∏ i, rho t (x i) (x (i + 1))) =
      (2 * Complex.I / (thetaTwo t : ℂ) ^ 2) ^ (4 * (n + 1)) *
        ∑' q, cyclicMode t q x := by
  have he := (hasSum_fin_prod (n + 1) (fun i => siteMode t (x i) (x (i + 1)))
    (fun i => (siteMode_hasSum hw _ _).1)).2.tsum_eq
  simp only [(siteMode_hasSum hw _ _).2.tsum_eq] at he
  rw [show (fun q => ∏ i, siteMode t (x i) (x (i + 1)) (q i)) =
    (fun q => cyclicMode t q x) from rfl] at he
  rw [he]
  unfold rho jacobiSnScaled
  let c : ℂ := 2 * Complex.I / (thetaTwo t : ℂ) ^ 2
  have hc : (∏ _i : Fin (n + 1), c ^ 4) = c ^ (4 * (n + 1)) := by
    simp [pow_mul]
  rw [← hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  ring

private theorem regroup_modes {n : ℕ} (t : ℝ) (q : Fin (n + 1) → Quad)
    (x : Fin (n + 1) → ℝ) :
    cyclicMode t q x =
      ((∏ i, siteWeight t (q i) : ℝ) : ℂ) *
        ∏ i, Complex.exp
          (intExponent (incoming (q i) - outgoing (q (i - 1))) (x i)) := by
  have hshift :
      (∑ i, intExponent (outgoing (q i)) (x (i + 1))) =
        ∑ i, intExponent (outgoing (q (i - 1))) (x i) := by
    let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.addRight 1
    simpa [e] using
      (e.sum_comp (fun i => intExponent (outgoing (q (i - 1))) (x i)))
  unfold cyclicMode siteMode
  rw [Finset.prod_mul_distrib, Complex.ofReal_prod, ← Complex.exp_sum, ← Complex.exp_sum,
    Finset.sum_sub_distrib, hshift, ← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  unfold intExponent
  push_cast
  ring

/-- Orthogonality on the doubled interval for the integer modes of the cyclic product. -/
private theorem integral_integer_mode (m : ℤ) :
    (∫ x, Complex.exp (intExponent m x) ∂volume.restrict (Ioc 0 (2 * Real.pi))) =
      if m = 0 then (2 : ℂ) * Real.pi else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  by_cases hm : m = 0
  · simp [hm, intExponent, intervalIntegral.integral_const, Algebra.smul_def]
  · have hc : (m : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hm) Complex.I_ne_zero
    have hf (x : ℝ) : intExponent m x = ((m : ℂ) * Complex.I) * x := by
      unfold intExponent
      push_cast
      ring
    simp_rw [hf]
    rw [integral_exp_mul_complex hc, if_neg hm]
    have he : Complex.exp ((m : ℂ) * Complex.I * ↑(2 * Real.pi)) = 1 := by
      rw [show (m : ℂ) * Complex.I * ↑(2 * Real.pi) =
        (m : ℂ) * ((2 : ℂ) * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    push_cast at he
    simp [he]

private theorem integrate_cyclicMode {n : ℕ} (t : ℝ) (q : Fin (n + 1) → Quad) :
    (∫ x, cyclicMode t q x ∂boxMeasure (n + 1) (2 * Real.pi)) =
      ((2 : ℂ) * Real.pi) ^ (n + 1) *
        (fourierTerm t (fun i : Fin (n + 1) => i - 1) q : ℂ) := by
  classical
  simp_rw [regroup_modes]
  rw [integral_const_mul, boxMeasure,
    integral_fintype_prod_eq_prod (fun i (z : ℝ) =>
      Complex.exp (intExponent (incoming (q i) - outgoing (q (i - 1))) z))]
  simp_rw [integral_integer_mode]
  have he (i : Fin (n + 1)) :
      incoming (q i) - outgoing (q (i - 1)) = 0 ↔
        (q i).1 + (q i).2.1 + (q i).2.2.1 + (q i).2.2.2 =
          (q (i - 1)).2.2.1 - (q (i - 1)).2.2.2 + 2 := by
    unfold incoming outgoing
    omega
  by_cases h : constrained (fun i : Fin (n + 1) => i - 1) q
  · simp only [fourierTerm, if_pos h]
    simp_rw [if_pos ((he _).2 (h _))]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]
    rfl
  · rw [fourierTerm, if_neg h, Complex.ofReal_zero, mul_zero]
    unfold constrained at h
    push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : (∏ j : Fin (n + 1),
        if incoming (q j) - outgoing (q (j - 1)) = 0 then (2 : ℂ) * Real.pi else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (mt (he i).1 hi))
    rw [hz, mul_zero]

private theorem integrate_expansion {t : ℝ} (hw : Summable fun a => ‖weight t a‖) (n : ℕ) :
    cyclicIntegral t n (2 * Real.pi) =
      (2 * Complex.I / (thetaTwo t : ℂ) ^ 2) ^ (4 * (n + 1)) *
        (((2 : ℂ) * Real.pi) ^ (n + 1) *
          (∑' q, fourierTerm t (fun i : Fin (n + 1) => i - 1) q : ℝ)) := by
  let μ := boxMeasure (n + 1) (2 * Real.pi)
  have : IsFiniteMeasure μ := by unfold μ boxMeasure; infer_instance
  have hi (q : Fin (n + 1) → Quad) : Integrable (cyclicMode t q) μ := by
    have hc : Continuous (cyclicMode t q) := by
      unfold cyclicMode siteMode intExponent
      fun_prop
    exact (integrable_const ‖∏ i, siteWeight t (q i)‖).mono'
      hc.aestronglyMeasurable (Eventually.of_forall fun x => (norm_cyclicMode t q x).le)
  have hs : Summable fun q : Fin (n + 1) → Quad => ∫ x, ‖cyclicMode t q x‖ ∂μ := by
    have hab := (hasSum_fin_prod (n + 1) (fun _ => siteWeight t)
      (fun _ => site_abs_summable hw)).1
    simpa only [norm_cyclicMode, integral_const, smul_eq_mul] using hab.mul_left (μ.real univ)
  unfold cyclicIntegral
  simp_rw [cycle_expansion hw]
  rw [integral_const_mul, ← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [show μ = boxMeasure (n + 1) (2 * Real.pi) from rfl, integrate_cyclicMode]
  rw [tsum_mul_left, Complex.ofReal_tsum]

private theorem integral_fourier_sum {t : ℝ} (hw : Summable fun a => ‖weight t a‖) (n : ℕ) :
    cyclicIntegral t n Real.pi =
      normalization t (n + 1) * (∑' q, fourierTerm t (fun i : Fin (n + 1) => i - 1) q : ℝ) := by
  have h := (reflect_integral hw n).symm.trans (integrate_expansion hw n)
  have hI : (2 * Complex.I / (thetaTwo t : ℂ) ^ 2) ^ (4 * (n + 1)) =
      (2 / (thetaTwo t : ℂ) ^ 2) ^ (4 * (n + 1)) := by
    rw [show 2 * Complex.I / (thetaTwo t : ℂ) ^ 2 =
      (2 / (thetaTwo t : ℂ) ^ 2) * Complex.I by ring, mul_pow]
    have hfour : Complex.I ^ 4 = 1 := by
      calc
        Complex.I ^ 4 = (Complex.I ^ 2) ^ 2 := pow_mul Complex.I 2 2
        _ = 1 := by rw [Complex.I_sq]; norm_num
    rw [pow_mul Complex.I 4, hfour, one_pow, mul_one]
  rw [hI, mul_pow] at h
  unfold normalization
  apply mul_left_cancel₀ (pow_ne_zero (n + 1) (by norm_num : (2 : ℂ) ≠ 0))
  exact h.trans (by ring)

theorem OMA.solution : type_of% @OMA.S_mo_310401.main := by
  intro t ht ht' n
  have hw := abs_weight_summable ht ht'
  have hf := integral_fourier_sum hw n
  obtain ⟨hSum, hTransition, hPaths, he⟩ :=
    evaluate (fun i : Fin (n + 1) => i - 1) ht ht'
  exact ⟨reflect_integral hw n, hf, hSum, hTransition, hPaths, he, he ▸ hf⟩
