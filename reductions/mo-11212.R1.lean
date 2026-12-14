import OMAStatements.S_mo_11212

-- Credit: @bigdegenenergy
namespace OMA.R_mo_11212_R1

/-- In the periodic sector there is a uniform gap, not just an asymptotic one.
The second clause handles the unequal-modulus example for every positive height. -/
def H1 : Prop :=
  (∀ (a x y : ℂ) (p : ℕ), 0 < p → x ^ p = 1 → y ^ p = 1 →
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ,
      let θ := Complex.arg (a * x ^ n + y ^ n)
      θ ≠ 0 → δ ≤ |θ|) ∧
  (∀ t : ℝ, 0 < t →
    let θ := Complex.arg (Complex.I * (t : ℂ) + 1)
    0 < θ ∧ θ ≤ t)

/-- The remaining estimate concerns the imaginary part of a sum of algebraic
unit-modulus powers when the two bases do not have a common positive period. -/
def H2 : Prop :=
  ∀ (a x y : ℂ), IsAlgebraic ℚ a → IsAlgebraic ℚ x → IsAlgebraic ℚ y →
    ‖x‖ = 1 → ‖y‖ = 1 → (¬ ∃ p : ℕ, 0 < p ∧ x ^ p = 1 ∧ y ^ p = 1) →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
      let b := (a * x ^ n + y ^ n).im
      b ≠ 0 → Real.exp (-ε * (n : ℝ)) < |b|

/-- Minimize over one period, assigning a positive dummy value to zero angles. -/
theorem periodic_case : H1 := by
  classical
  constructor
  · intro a x y p hp hx hy
    let θ : ℕ → ℝ := fun n => Complex.arg (a * x ^ n + y ^ n)
    let f : ℕ → ℝ := fun n => if θ n = 0 then 1 else |θ n|
    have hf : ∀ n, 0 < f n := by
      intro n
      dsimp only [f]
      split_ifs with h
      · exact zero_lt_one
      · exact abs_pos.mpr h
    have hne : (Finset.range p).Nonempty := ⟨0, Finset.mem_range.mpr hp⟩
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image (Finset.range p) f hne
    refine ⟨f m, hf m, ?_⟩
    intro n
    dsimp only
    intro hn
    change θ n ≠ 0 at hn
    change f m ≤ |θ n|
    have hper : θ n = θ (n % p) := by
      dsimp only [θ]
      rw [pow_eq_pow_mod n hx, pow_eq_pow_mod n hy]
    calc
      f m ≤ f (n % p) := hm _ (Finset.mem_range.mpr (Nat.mod_lt _ hp))
      _ = |θ n| := by simp [f, ← hper, hn]
  · intro t ht
    let z : ℂ := Complex.I * (t : ℂ) + 1
    change 0 < Complex.arg z ∧ Complex.arg z ≤ t
    have hre : z.re = 1 := by simp [z, Complex.mul_re]
    have him : z.im = t := by simp [z, Complex.mul_im]
    have hnonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (him.symm ▸ ht.le)
    have hzero : Complex.arg z ≠ 0 := fun h => ht.ne' (him.symm.trans (Complex.arg_eq_zero_iff.mp h).2)
    have hpos : 0 < Complex.arg z := lt_of_le_of_ne hnonneg hzero.symm
    have hlt : Complex.arg z < Real.pi / 2 :=
      (Complex.arg_lt_pi_div_two_iff.mpr (Or.inl (hre.symm ▸ zero_lt_one)))
    refine ⟨hpos, (Real.le_tan hpos.le hlt).trans_eq ?_⟩
    rw [Complex.tan_arg, hre, him, div_one]

private theorem exp_eventually_lt {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, Real.exp (-ε * (n : ℝ)) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (-Real.log δ / ε)
  refine ⟨N, fun n hn => ?_⟩
  have hcast : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hmul := (div_lt_iff₀ hε).mp (hN.trans_le hcast)
  rw [← Real.exp_log hδ, Real.exp_lt_exp]
  linarith

private theorem algebraic_norm {u : ℂ} (hu : IsAlgebraic ℚ u) :
    IsAlgebraic ℚ (‖u‖ : ℂ) := by
  have hc := IsAlgebraic.algHom (Complex.conjAe.restrictScalars ℚ).toAlgHom hu
  apply IsAlgebraic.of_pow (n := 2) (by decide)
  rw [← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  exact hu.mul hc

private theorem arg_normalize (a u v : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    Complex.arg (a * u ^ n + v ^ n) =
      Complex.arg (a * (u / (r : ℂ)) ^ n + (v / (r : ℂ)) ^ n) := by
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hu : (r : ℂ) * (u / (r : ℂ)) = u := by rw [mul_comm, div_mul_cancel₀ _ hrc]
  have hv : (r : ℂ) * (v / (r : ℂ)) = v := by rw [mul_comm, div_mul_cancel₀ _ hrc]
  calc
    _ = Complex.arg ((r : ℂ) ^ n *
          (a * (u / (r : ℂ)) ^ n + (v / (r : ℂ)) ^ n)) := by
      rw [mul_add, mul_left_comm ((r : ℂ) ^ n) a, ← mul_pow, ← mul_pow, hu, hv]
    _ = _ := by rw [← Complex.ofReal_pow, Complex.arg_real_mul _ (pow_pos hr n)]

/-- The transfer loses at most the constant norm bound. Halving the exponent
in the imaginary-part estimate absorbs that constant for large indices. -/
private theorem arg_bound_of_im (a x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∃ N : ℕ, ∀ n ≥ N, (a * x ^ n + y ^ n).im ≠ 0 →
      Real.exp (-(ε / 2) * (n : ℝ)) < |(a * x ^ n + y ^ n).im|) :
    ∃ N : ℕ, ∀ n ≥ N, Complex.arg (a * x ^ n + y ^ n) ≠ 0 →
      Real.exp (-ε * (n : ℝ)) < |Complex.arg (a * x ^ n + y ^ n)| := by
  let C : ℝ := ‖a‖ + 1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  obtain ⟨N₁, h₁⟩ := h
  obtain ⟨N₂, h₂⟩ := exp_eventually_lt (show 0 < ε / 2 by positivity) (inv_pos.mpr hC)
  refine ⟨max N₁ N₂, fun n hn hθ => ?_⟩
  let z := a * x ^ n + y ^ n
  change Complex.arg z ≠ 0 at hθ
  change Real.exp (-ε * (n : ℝ)) < |Complex.arg z|
  by_cases hz : z.im = 0
  · have hre : z.re < 0 := lt_of_not_ge (fun h => hθ (Complex.arg_eq_zero_iff.mpr ⟨h, hz⟩))
    rw [Complex.arg_eq_pi_iff.mpr ⟨hre, hz⟩, abs_of_pos Real.pi_pos]
    have hle : -ε * (n : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε.le) (Nat.cast_nonneg _)
    exact (Real.exp_le_one_iff.mpr hle).trans_lt (by linarith [Real.pi_gt_three])
  · have hnC : ‖z‖ ≤ C := by
      dsimp [z, C]
      calc
        _ ≤ ‖a * x ^ n‖ + ‖y ^ n‖ := norm_add_le _ _
        _ = _ := by simp [norm_pow, hx, hy]
    have him : |z.im| ≤ C * |Complex.arg z| := by
      rw [← Complex.norm_mul_sin_arg, abs_mul, abs_of_nonneg (norm_nonneg z)]
      exact mul_le_mul hnC Real.abs_sin_le_abs (abs_nonneg _) hC.le
    have hexp := h₂ n ((le_max_right N₁ N₂).trans hn)
    have habsorb : C * Real.exp (-(ε / 2) * (n : ℝ)) < 1 := by
      simpa [mul_inv_cancel₀ hC.ne'] using mul_lt_mul_of_pos_left hexp hC
    have hsquare : Real.exp (-ε * (n : ℝ)) =
        Real.exp (-(ε / 2) * (n : ℝ)) * Real.exp (-(ε / 2) * (n : ℝ)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    apply (mul_lt_mul_iff_of_pos_left hC).mp
    let E := Real.exp (-(ε / 2) * (n : ℝ))
    calc
      C * Real.exp (-ε * (n : ℝ)) = (C * E) * E := by rw [hsquare, mul_assoc]
      _ < 1 * E := mul_lt_mul_of_pos_right habsorb (Real.exp_pos _)
      _ = E := one_mul _
      _ < |z.im| := h₁ n ((le_max_left N₁ N₂).trans hn) hz
      _ ≤ C * |Complex.arg z| := him

theorem main : H1 → H2 → type_of% @OMA.S_mo_11212.main := by
  intro h₁ h₂
  constructor
  · intro a u v ha hu hv heq ε hε
    by_cases hzero : ‖u‖ = 0
    · have hu0 : u = 0 := norm_eq_zero.mp hzero
      have hv0 : v = 0 := norm_eq_zero.mp (heq.symm.trans hzero)
      refine ⟨1, fun n hn hθ => ?_⟩
      have hn0 : n ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)
      exact (hθ (by simp [hu0, hv0, zero_pow hn0])).elim
    · have hr : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
      let x : ℂ := u / (‖u‖ : ℂ)
      let y : ℂ := v / (‖u‖ : ℂ)
      have harg : ∀ n : ℕ, Complex.arg (a * u ^ n + v ^ n) = Complex.arg (a * x ^ n + y ^ n) :=
        arg_normalize a u v hr
      by_cases hper : ∃ p : ℕ, 0 < p ∧ x ^ p = 1 ∧ y ^ p = 1
      · obtain ⟨p, hp, hx, hy⟩ := hper
        obtain ⟨δ, hδ, hgap⟩ := h₁.1 a x y p hp hx hy
        obtain ⟨N, hN⟩ := exp_eventually_lt hε hδ
        refine ⟨N, fun n hn => ?_⟩
        dsimp only
        rw [harg n]
        exact fun hθ => (hN n hn).trans_le (hgap n hθ)
      · have hnorm : ‖(‖u‖ : ℂ)‖ = ‖u‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.le]
        have hx : ‖x‖ = 1 := by
          change ‖u / (‖u‖ : ℂ)‖ = 1
          rw [norm_div, hnorm, div_self hzero]
        have hy : ‖y‖ = 1 := by
          change ‖v / (‖u‖ : ℂ)‖ = 1
          rw [norm_div, hnorm, ← heq, div_self hzero]
        have hinv := IsAlgebraic.inv_iff.mpr (algebraic_norm hu)
        have hxa : IsAlgebraic ℚ x := by simpa only [x, div_eq_mul_inv] using hu.mul hinv
        have hya : IsAlgebraic ℚ y := by simpa only [y, div_eq_mul_inv] using hv.mul hinv
        obtain ⟨N, hN⟩ := arg_bound_of_im a x y hx hy hε
          (h₂ a x y ha hxa hya hx hy hper (ε / 2) (by positivity))
        refine ⟨N, fun n hn => ?_⟩
        dsimp only
        rw [harg n]
        exact hN n hn
  · intro n
    have ht : 0 < (1 / 2 : ℝ) ^ n := by positivity
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      using h₁.2 _ ht

end OMA.R_mo_11212_R1
