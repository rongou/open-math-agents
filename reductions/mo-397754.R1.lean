import OMAStatements.S_mo_397754

-- Credit: @bigdegenenergy

namespace OMA.R_mo_397754_R1

open OMA.S_mo_397754 (IsOrderedMarkoffTriple IsRepresentative Equivalent)

/-- The golden class is excluded already at the √8 bound, and hence at
all stricter Markoff bounds. This special case uses only a quadratic norm. -/
def H1 : Prop :=
  ∀ α : ℝ, Irrational α → Equivalent ((Real.sqrt 5 - 1) / 2) α →
    Set.Finite {q : ℕ | 0 < q ∧ ∃ p : ℤ,
      |α - (p : ℝ) / q| < 1 / (Real.sqrt 8 * (q : ℝ) ^ 2)}

/-- The sufficiency part of the classification: outside the lower classes,
the strict bound at the current level has infinitely many solutions. -/
def H2 : Prop :=
  ∀ m : ℕ, (∃ r s : ℕ, IsOrderedMarkoffTriple r s m) →
    ∀ α : ℝ, Irrational α →
      (¬ ∃ n : ℕ, n < m ∧ ∃ x : ℝ, IsRepresentative n x ∧ Equivalent x α) →
      Set.Infinite {q : ℕ | 0 < q ∧ ∃ p : ℤ,
        |α - (p : ℝ) / q| < 1 / (Real.sqrt (9 - 4 / (m : ℝ) ^ 2) * (q : ℝ) ^ 2)}

/-- The remaining exclusions: representatives from lower levels other than
level one, along with their entire unimodular classes. -/
def H3 : Prop :=
  ∀ m n : ℕ, (∃ r s : ℕ, IsOrderedMarkoffTriple r s m) → 2 ≤ n → n < m →
    ∀ α : ℝ, Irrational α → ∀ x : ℝ, IsRepresentative n x → Equivalent x α →
      Set.Finite {q : ℕ | 0 < q ∧ ∃ p : ℤ,
        |α - (p : ℝ) / q| < 1 / (Real.sqrt (9 - 4 / (m : ℝ) ^ 2) * (q : ℝ) ^ 2)}

lemma golden_quadratic {α : ℝ} (h : Equivalent ((Real.sqrt 5 - 1) / 2) α) :
    ∃ A B C : ℤ, (B : ℝ) ^ 2 - 4 * (A : ℝ) * C = 5 ∧
      (A : ℝ) * α ^ 2 + (B : ℝ) * α + C = 0 := by
  let x : ℝ := (Real.sqrt 5 - 1) / 2
  change Equivalent x α at h
  rcases h with ⟨a, b, c, d, hdet, hden, hα⟩
  let A : ℤ := d ^ 2 - d * c - c ^ 2
  let B : ℤ := -2 * d * b + d * a + b * c + 2 * c * a
  let C : ℤ := b ^ 2 - b * a - a ^ 2
  have hdetR : |(a : ℝ) * d - (b : ℝ) * c| = 1 := by exact_mod_cast hdet
  have hdetSq : ((a : ℝ) * d - (b : ℝ) * c) ^ 2 = 1 := by
    rw [← sq_abs, hdetR]
    norm_num
  have hx : x ^ 2 + x - 1 = 0 := by
    dsimp [x]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hcross := (eq_div_iff hden).mp hα
  have hlin : (d : ℝ) * α - b = x * ((a : ℝ) - c * α) := by
    linear_combination hcross
  refine ⟨A, B, C, ?_, ?_⟩
  · calc
      (B : ℝ) ^ 2 - 4 * (A : ℝ) * C = 5 * ((a : ℝ) * d - (b : ℝ) * c) ^ 2 := by
        dsimp [A, B, C]
        push_cast
        ring
      _ = 5 := by rw [hdetSq, mul_one]
  · calc
      (A : ℝ) * α ^ 2 + (B : ℝ) * α + C =
          ((d : ℝ) * α - b) ^ 2 + ((d : ℝ) * α - b) * ((a : ℝ) - c * α) -
            ((a : ℝ) - c * α) ^ 2 := by
        dsimp [A, B, C]
        push_cast
        ring
      _ = (x ^ 2 + x - 1) * ((a : ℝ) - c * α) ^ 2 := by rw [hlin]; ring
      _ = 0 := by rw [hx, zero_mul]

/-- At discriminant 5 the integer form at `(p,q)` cannot have absolute
value below 1. For large `q`, a √8 approximation would force just that. -/
lemma disc_five_finite {α : ℝ} (hα : Irrational α) {A B C : ℤ}
    (hD : (B : ℝ) ^ 2 - 4 * (A : ℝ) * C = 5)
    (hroot : (A : ℝ) * α ^ 2 + (B : ℝ) * α + C = 0) :
    Set.Finite {q : ℕ | 0 < q ∧ ∃ p : ℤ,
      |α - (p : ℝ) / q| < 1 / (Real.sqrt 8 * (q : ℝ) ^ 2)} := by
  have ha : (A : ℝ) ≠ 0 := by
    intro ha
    have hb : (B : ℝ) ≠ 0 := by
      intro hb
      rw [ha, hb] at hD
      norm_num at hD
    apply hα.ne_rational (-C) B
    push_cast
    apply (eq_div_iff hb).mpr
    rw [ha] at hroot
    linarith
  have hderiv : (2 * (A : ℝ) * α + B) ^ 2 = 5 := by
    linear_combination hD + 4 * (A : ℝ) * hroot
  have hderiv_lt : |2 * (A : ℝ) * α + B| < 9 / 4 := by
    apply abs_lt_of_sq_lt_sq _ (by norm_num)
    rw [hderiv]
    norm_num
  have hs8 : (5 : ℝ) / 2 < Real.sqrt 8 := by
    apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |(A : ℝ)| + 1)
  apply (Set.finite_lt_nat N).subset
  intro q hq
  rcases hq with ⟨hq0, p, hp⟩
  change q < N
  by_contra hqN
  let Q : ℝ := q
  have hQ : 0 < Q := by
    change (0 : ℝ) < (q : ℝ)
    exact_mod_cast hq0
  have hQ1 : 1 ≤ Q := by
    change (1 : ℝ) ≤ (q : ℝ)
    exact_mod_cast (show 1 ≤ q by omega)
  have hQN : (N : ℝ) ≤ Q := by
    change (N : ℝ) ≤ (q : ℝ)
    exact_mod_cast (le_of_not_gt hqN)
  have hQa : 2 * |(A : ℝ)| ≤ Q ^ 2 := by
    nlinarith only [hN, hQN, mul_nonneg (sub_nonneg.mpr hQ1) hQ.le]
  let t : ℝ := (p : ℝ) / Q
  let z : ℤ := A * p ^ 2 + B * p * (q : ℤ) + C * (q : ℤ) ^ 2
  have htQ : t * Q = p := div_mul_cancel₀ _ hQ.ne'
  have heval : (z : ℝ) = ((A : ℝ) * t ^ 2 + (B : ℝ) * t + C) * Q ^ 2 := by
    dsimp [z]
    push_cast
    change (A : ℝ) * (p : ℝ) ^ 2 + (B : ℝ) * p * Q + (C : ℝ) * Q ^ 2 = _
    rw [← htQ]
    ring
  have hz : z ≠ 0 := by
    intro hz
    rw [hz, Int.cast_zero] at heval
    have htroot := (mul_eq_zero.mp heval.symm).resolve_right (pow_ne_zero 2 hQ.ne')
    have hfac : (α - t) * ((A : ℝ) * (α + t) + B) = 0 := by
      linear_combination hroot - htroot
    have hne : α ≠ t := by simpa [t, Q] using hα.ne_rational p (q : ℤ)
    have hlin := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    apply hα.ne_rational (-A * p - B * (q : ℤ)) (A * (q : ℤ))
    push_cast
    change α = (-(A : ℝ) * (p : ℝ) - (B : ℝ) * Q) / ((A : ℝ) * Q)
    apply (eq_div_iff (mul_ne_zero ha hQ.ne')).mpr
    linear_combination Q * hlin - (A : ℝ) * htQ
  have hz1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast (Int.one_le_abs hz)
  change |α - t| < 1 / (Real.sqrt 8 * Q ^ 2) at hp
  rw [abs_sub_comm] at hp
  have hprod := (lt_div_iff₀ (mul_pos (lt_trans (by norm_num) hs8) (pow_pos hQ 2))).mp hp
  have hscaled : |t - α| * Q ^ 2 < 2 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hs8.le
      (mul_nonneg (abs_nonneg (t - α)) (sq_nonneg Q))
    nlinarith only [hmul, hprod]
  have heA : |(A : ℝ)| * |t - α| ≤ 1 / 5 := by
    have hmul := mul_le_mul_of_nonneg_left hQa (abs_nonneg (t - α))
    nlinarith only [hmul, hscaled]
  have htight : |(A : ℝ) * (t - α) + (2 * (A : ℝ) * α + B)| ≤ 5 / 2 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    linarith only [heA, hderiv_lt]
  have hevalFactor : (A : ℝ) * t ^ 2 + (B : ℝ) * t + C =
      (t - α) * ((A : ℝ) * (t - α) + (2 * (A : ℝ) * α + B)) := by
    linear_combination hroot
  have hzlt : |(z : ℝ)| < 1 := calc
    |(z : ℝ)| = (|t - α| * Q ^ 2) * |(A : ℝ) * (t - α) + (2 * (A : ℝ) * α + B)| := by
      rw [heval, hevalFactor, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg Q)]
      ring
    _ ≤ (|t - α| * Q ^ 2) * (5 / 2) :=
      mul_le_mul_of_nonneg_left htight (mul_nonneg (abs_nonneg _) (sq_nonneg _))
    _ < 1 := by nlinarith only [hscaled]
  exact (not_lt_of_ge hz1) hzlt

theorem golden_case : H1 := by
  intro α hα he
  obtain ⟨A, B, C, hD, hroot⟩ := golden_quadratic he
  exact disc_five_finite hα hD hroot

lemma level_one_value {x : ℝ} (hx : IsRepresentative 1 x) :
    x = (Real.sqrt 5 - 1) / 2 := by
  rcases hx with ⟨r, s, u, _, hu, rfl⟩
  have hone : (1 : ℕ) ∈ {k : ℕ | 0 < k ∧ (Nat.ModEq 1 (k * s) r ∨ 1 ∣ k * s + r)} :=
    ⟨by decide, Or.inr (one_dvd _)⟩
  have hup : 0 < u := hu.1.1
  have hul : u ≤ 1 := hu.2 hone
  have hue : u = 1 := by omega
  norm_num [hue]
  ring

lemma level_bound_le_eight {m q : ℕ} (hm : 2 ≤ m) (hq : 0 < q) :
    (1 : ℝ) / (Real.sqrt (9 - 4 / (m : ℝ) ^ 2) * (q : ℝ) ^ 2) ≤
      1 / (Real.sqrt 8 * (q : ℝ) ^ 2) := by
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm2 : (4 : ℝ) ≤ (m : ℝ) ^ 2 := by
    have hsq := (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 2) (by positivity)).mpr hmR
    norm_num at hsq
    exact hsq
  have hquot : (4 : ℝ) / (m : ℝ) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hm2)).mpr
    simpa using hm2
  have hs : Real.sqrt 8 ≤ Real.sqrt (9 - 4 / (m : ℝ) ^ 2) :=
    Real.sqrt_le_sqrt (by linarith)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  exact one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

/-- Split a lower-level exception at level one versus level at least two.
Only the converse, that absence of all lower exceptions ensures infinitely
many approximations, needs the sufficiency hypothesis. -/
theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_397754.main := by
  intro h1 h2 h3 m hm α hα
  constructor
  · intro hinf hex
    obtain ⟨n, hn, x, hx, he⟩ := hex
    apply hinf
    by_cases hn1 : n = 1
    · subst n
      rw [level_one_value hx] at he
      apply (h1 α hα he).subset
      intro q hq
      rcases hq with ⟨hq0, p, hp⟩
      exact ⟨hq0, p, hp.trans_le (level_bound_le_eight (by omega) hq0)⟩
    · have hn0 : 0 < n := by
        obtain ⟨r, s, u, ⟨hr, hrs, hsn, _⟩, _, _⟩ := hx
        omega
      exact h3 m n hm (by omega) hn α hα x hx he
  · exact h2 m hm α hα

end OMA.R_mo_397754_R1
