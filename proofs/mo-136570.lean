import OMAStatements.S_mo_136570

namespace OMA.P_mo_136570

open OMA.S_mo_136570

/-! ## Part 1: Minimal tube radius and strict radial area maximization -/

private lemma nat_cast_nonneg_q (n : ℕ) : (0 : ℚ) ≤ (n : ℚ) :=
  Nat.cast_nonneg n

private lemma denom_pos (p q : ℕ) : (0 : ℚ) < 2 * ((p + q : ℕ) : ℚ) + 2 := by
  have h : (0 : ℚ) ≤ ((p + q : ℕ) : ℚ) := Nat.cast_nonneg _
  have h2 : (0 : ℚ) ≤ 2 * ((p + q : ℕ) : ℚ) := mul_nonneg (by norm_num) h
  exact add_pos_of_nonneg_of_pos h2 (by norm_num)

private lemma two_mul_add_one_pos (n : ℕ) : (0 : ℚ) < 2 * (n : ℚ) + 1 := by
  have h : (0 : ℚ) ≤ 2 * (n : ℚ) := mul_nonneg (by norm_num) (Nat.cast_nonneg n)
  exact add_pos_of_nonneg_of_pos h (by norm_num)

private lemma minTubeCosSq_pos (p q : ℕ) : 0 < minTubeCosSq p q :=
  div_pos (two_mul_add_one_pos p) (denom_pos p q)

private lemma one_sub_minTubeCosSq (p q : ℕ) :
    1 - minTubeCosSq p q = (2 * (q : ℚ) + 1) / (2 * ((p + q : ℕ) : ℚ) + 2) := by
  unfold minTubeCosSq
  have hd : 2 * ((p + q : ℕ) : ℚ) + 2 ≠ 0 := ne_of_gt (denom_pos p q)
  rw [Nat.cast_add]
  field_simp [hd]
  ring

private lemma minTubeCosSq_lt_one (p q : ℕ) : minTubeCosSq p q < 1 := by
  have hpos : 0 < 1 - minTubeCosSq p q := by
    rw [one_sub_minTubeCosSq]
    exact div_pos (two_mul_add_one_pos q) (denom_pos p q)
  exact sub_pos.mp hpos

private lemma weighted_amgm_one_step :
    ∀ (r : ℕ), 1 ≤ r → ∀ (d : ℚ), d ≠ 0 → 0 < 1 + d → 0 < 1 - (r : ℚ) * d →
      (1 - (r : ℚ) * d) * (1 + d) ^ r < 1
  | 0, hr, _, _, _, _ => by omega
  | 1, _, d, hd, _, _ => by
    have hsq : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hcalc : (1 - (1 : ℕ) * d) * (1 + d) ^ 1 = 1 - d ^ 2 := by
      simp; ring
    rw [hcalc]
    exact sub_lt_self 1 hsq
  | r + 2, _, d, hd, h1d, h1rd => by
    have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
    have h1rd_prev : 0 < 1 - ((r + 1 : ℕ) : ℚ) * d := by
      rcases lt_or_gt_of_ne hd with hneg | hpos
      · have hle : ((r + 1 : ℕ) : ℚ) * d ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_lt hneg)
        exact sub_pos.mpr (lt_of_le_of_lt hle (by norm_num))
      · have hstep : ((r + 1 : ℕ) : ℚ) * d < ((r + 2 : ℕ) : ℚ) * d := by
          apply mul_lt_mul_of_pos_right _ hpos
          have : (r + 1 : ℕ) < r + 2 := Nat.lt_succ_self (r + 1)
          exact Nat.cast_lt.mpr this
        exact lt_trans h1rd (sub_lt_sub_left hstep 1)
    have hih := weighted_amgm_one_step (r + 1) hr1 d hd h1d h1rd_prev
    have hpow_pos : 0 < (1 + d) ^ (r + 1) := pow_pos h1d (r + 1)
    have hsq : 0 < d ^ 2 := sq_pos_of_ne_zero hd
    have hdrop : (1 - ((r + 2 : ℕ) : ℚ) * d) * (1 + d) < 1 - ((r + 1 : ℕ) : ℚ) * d := by
      have hdiff : (1 - ((r + 1 : ℕ) : ℚ) * d) - (1 - ((r + 2 : ℕ) : ℚ) * d) * (1 + d) =
          ((r + 2 : ℕ) : ℚ) * d ^ 2 := by
        push_cast; ring
      have hpos_r2 : (0 : ℚ) < ((r + 2 : ℕ) : ℚ) := by
        exact Nat.cast_pos.mpr (Nat.succ_pos (r + 1))
      exact sub_pos.mp (hdiff ▸ mul_pos hpos_r2 hsq)
    calc
      (1 - ((r + 2 : ℕ) : ℚ) * d) * (1 + d) ^ (r + 2)
        = ((1 - ((r + 2 : ℕ) : ℚ) * d) * (1 + d)) * (1 + d) ^ (r + 1) := by
            rw [pow_succ]; ring
      _ < (1 - ((r + 1 : ℕ) : ℚ) * d) * (1 + d) ^ (r + 1) :=
            mul_lt_mul_of_pos_right hdrop hpow_pos
      _ < 1 := hih

private lemma weighted_amgm :
    ∀ (m k : ℕ), 1 ≤ m → 1 ≤ k → ∀ (a b : ℚ),
      0 < a → 0 < b → a ≠ 1 → (m : ℚ) * a + (k : ℚ) * b = (m : ℚ) + (k : ℚ) →
      a ^ m * b ^ k < 1
  | 0, _, hm, _, _, _, _, _, _, _ => by omega
  | 1, k, _, hk, a, b, ha, hb, hane, hsum => by
    set d := b - 1
    have hd : d ≠ 0 := by
      intro h0
      have hb1 : b = 1 := sub_eq_zero.mp h0
      rw [hb1] at hsum
      have ha1 : a = 1 := by
        have : a - 1 = 0 := by
          calc a - 1 = ((1 : ℕ) * a + (k : ℚ) * 1) - ((1 : ℕ) + (k : ℚ)) := by simp
            _ = 0 := by rw [hsum]; ring
        exact sub_eq_zero.mp this
      exact hane ha1
    have hb_eq : b = 1 + d := by simp [d]
    have ha_eq : a = 1 - (k : ℚ) * d := by
      have : a - (1 - (k : ℚ) * (b - 1)) =
          ((1 : ℕ) * a + (k : ℚ) * b) - ((1 : ℕ) + (k : ℚ)) := by simp; ring
      rw [hsum, sub_self] at this
      exact sub_eq_zero.mp this
    rw [pow_one, ha_eq, hb_eq]
    exact weighted_amgm_one_step k hk d hd (by rwa [← hb_eq]) (by rwa [← ha_eq])
  | m + 2, k, _, hk, a, b, ha, hb, hane, hsum => by
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have hmk_pos_nat : 0 < (m + 1) + k := by omega
    have hmk_pos : (0 : ℚ) < (((m + 1) + k : ℕ) : ℚ) := Nat.cast_pos.mpr hmk_pos_nat
    have hmk_ne : (((m + 1) + k : ℕ) : ℚ) ≠ 0 := ne_of_gt hmk_pos
    set c := (((m + 1 : ℕ) : ℚ) * a + (k : ℚ) * b) / (((m + 1) + k : ℕ) : ℚ)
    have hc_pos : 0 < c := by
      apply div_pos _ hmk_pos
      exact add_pos (mul_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) ha)
        (mul_pos (Nat.cast_pos.mpr (by omega)) hb)
    have hsum_ac : a + (((m + 1) + k : ℕ) : ℚ) * c = 1 + (((m + 1) + k : ℕ) : ℚ) := by
      have hc_mul : (((m + 1) + k : ℕ) : ℚ) * c = ((m + 1 : ℕ) : ℚ) * a + (k : ℚ) * b :=
        mul_div_cancel₀ _ hmk_ne
      rw [hc_mul]
      calc
        a + (((m + 1 : ℕ) : ℚ) * a + (k : ℚ) * b)
          = ((m + 2 : ℕ) : ℚ) * a + (k : ℚ) * b := by push_cast; ring
        _ = ((m + 2 : ℕ) : ℚ) + (k : ℚ) := hsum
        _ = 1 + (((m + 1) + k : ℕ) : ℚ) := by push_cast; ring
    have hac_ne : a / c ≠ 1 := by
      intro heq
      have hac : a = c := (div_eq_one_iff_eq (ne_of_gt hc_pos)).mp heq
      rw [← hac] at hsum_ac
      have htot_ne : (1 + (((m + 1) + k : ℕ) : ℚ)) ≠ 0 :=
        ne_of_gt (add_pos (by norm_num) hmk_pos)
      have ha1 : a = 1 := by
        have hfac : (1 + (((m + 1) + k : ℕ) : ℚ)) * (a - 1) = 0 := by
          calc
            (1 + (((m + 1) + k : ℕ) : ℚ)) * (a - 1)
              = (a + (((m + 1) + k : ℕ) : ℚ) * a) - (1 + (((m + 1) + k : ℕ) : ℚ)) := by ring
            _ = 0 := by rw [hsum_ac]; ring
        exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left htot_ne)
      exact hane ha1
    have hsum_scaled : ((m + 1 : ℕ) : ℚ) * (a / c) + (k : ℚ) * (b / c) =
        ((m + 1 : ℕ) : ℚ) + (k : ℚ) := by
      have hc_ne : c ≠ 0 := ne_of_gt hc_pos
      have hnum : ((m + 1 : ℕ) : ℚ) * a + (k : ℚ) * b =
          (((m + 1 : ℕ) : ℚ) + (k : ℚ)) * c := by
        have hc_mul : (((m + 1) + k : ℕ) : ℚ) * c = ((m + 1 : ℕ) : ℚ) * a + (k : ℚ) * b :=
          mul_div_cancel₀ _ hmk_ne
        rw [← hc_mul]
        push_cast; ring
      field_simp [hc_ne]
      rw [mul_comm c]; exact hnum
    have hih := weighted_amgm (m + 1) k hm1 hk (a / c) (b / c)
      (div_pos ha hc_pos) (div_pos hb hc_pos) hac_ne hsum_scaled
    have hpow_c_pos : 0 < c ^ ((m + 1) + k) := pow_pos hc_pos _
    have hstep1 : a ^ (m + 1) * b ^ k < c ^ ((m + 1) + k) := by
      have hrewrite : (a / c) ^ (m + 1) * (b / c) ^ k =
          (a ^ (m + 1) * b ^ k) / c ^ ((m + 1) + k) := by
        rw [div_pow a c, div_pow b c, div_mul_div_comm, ← pow_add]
      rw [hrewrite, div_lt_iff₀ hpow_c_pos, one_mul] at hih
      exact hih
    have hstep2 : a * c ^ ((m + 1) + k) < 1 := by
      have h1 : a ^ 1 * c ^ ((m + 1) + k) < 1 :=
        weighted_amgm 1 ((m + 1) + k) le_rfl (by omega) a c ha hc_pos hane
          (by simpa [Nat.cast_one, one_mul] using hsum_ac)
      simpa [pow_one] using h1
    calc
      a ^ (m + 2) * b ^ k = a * (a ^ (m + 1) * b ^ k) := by rw [pow_succ]; ring
      _ < a * c ^ ((m + 1) + k) := mul_lt_mul_of_pos_left hstep1 ha
      _ < 1 := hstep2

private lemma part1_minimal_radius_and_area (p q : ℕ) :
    0 < minTubeCosSq p q ∧ minTubeCosSq p q < 1 ∧
    (∀ c : ℚ, tubeMeanCurvNum p q c = 0 ↔ c = minTubeCosSq p q) ∧
    (1 - minTubeCosSq 0 q) / minTubeCosSq 0 q = 2 * (q : ℚ) + 1 ∧
    (∀ c : ℚ, 0 < c → c < 1 → c ≠ minTubeCosSq p q →
      tubeAreaSqFactor p q c < tubeAreaSqFactor p q (minTubeCosSq p q)) := by
  have hc0_pos : 0 < minTubeCosSq p q := minTubeCosSq_pos p q
  have hc0_lt1 : minTubeCosSq p q < 1 := minTubeCosSq_lt_one p q
  refine ⟨hc0_pos, hc0_lt1, ?_, ?_, ?_⟩
  · intro c
    unfold tubeMeanCurvNum minTubeCosSq
    have hd : 2 * ((p + q : ℕ) : ℚ) + 2 ≠ 0 := ne_of_gt (denom_pos p q)
    constructor
    · intro h0
      have hlin : (2 * ((p + q : ℕ) : ℚ) + 2) * c = 2 * (p : ℚ) + 1 := by
        rw [Nat.cast_add]
        have : (2 * ((p : ℚ) + (q : ℚ)) + 2) * c - (2 * (p : ℚ) + 1) =
            (2 * (q : ℚ) + 1) * c - (2 * (p : ℚ) + 1) * (1 - c) := by ring
        rw [h0] at this
        exact sub_eq_zero.mp this
      exact (eq_div_iff hd).mpr (by rw [mul_comm]; exact hlin)
    · intro hEq
      rw [hEq, Nat.cast_add]
      field_simp [hd]
      ring
  · rw [one_sub_minTubeCosSq]
    unfold minTubeCosSq
    have hd : 2 * ((0 + q : ℕ) : ℚ) + 2 ≠ 0 := ne_of_gt (denom_pos 0 q)
    field_simp [hd]
    ring
  · intro c hc0 hc1 hcne
    set c₀ := minTubeCosSq p q
    have h1c0_pos : 0 < 1 - c₀ := sub_pos.mpr hc0_lt1
    have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
    set a := c / c₀
    set b := (1 - c) / (1 - c₀)
    have ha_pos : 0 < a := div_pos hc0 hc0_pos
    have hb_pos : 0 < b := div_pos h1c_pos h1c0_pos
    have ha_ne : a ≠ 1 := by
      intro h1
      exact hcne ((div_eq_one_iff_eq (ne_of_gt hc0_pos)).mp h1)
    have hsum : ((2 * p + 1 : ℕ) : ℚ) * a + ((2 * q + 1 : ℕ) : ℚ) * b =
        ((2 * p + 1 : ℕ) : ℚ) + ((2 * q + 1 : ℕ) : ℚ) := by
      have hc0_eq : c₀ = (2 * (p : ℚ) + 1) / (2 * ((p + q : ℕ) : ℚ) + 2) := rfl
      have h1c0_eq : 1 - c₀ = (2 * (q : ℚ) + 1) / (2 * ((p + q : ℕ) : ℚ) + 2) :=
        one_sub_minTubeCosSq p q
      have hp_ne : (2 * (p : ℚ) + 1) ≠ 0 := ne_of_gt (two_mul_add_one_pos p)
      have hq_ne : (2 * (q : ℚ) + 1) ≠ 0 := ne_of_gt (two_mul_add_one_pos q)
      have hd_ne : 2 * ((p + q : ℕ) : ℚ) + 2 ≠ 0 := ne_of_gt (denom_pos p q)
      change ((2 * p + 1 : ℕ) : ℚ) * (c / c₀) + ((2 * q + 1 : ℕ) : ℚ) * ((1 - c) / (1 - c₀)) = _
      rw [h1c0_eq, hc0_eq]
      push_cast
      field_simp [hp_ne, hq_ne, hd_ne]
      ring
    have hamgm := weighted_amgm (2 * p + 1) (2 * q + 1) (by omega) (by omega) a b ha_pos hb_pos ha_ne hsum
    have hfac_pos : 0 < tubeAreaSqFactor p q c₀ :=
      mul_pos (pow_pos hc0_pos _) (pow_pos h1c0_pos _)
    have hratio : tubeAreaSqFactor p q c / tubeAreaSqFactor p q c₀ = a ^ (2 * p + 1) * b ^ (2 * q + 1) := by
      unfold tubeAreaSqFactor
      change (c ^ (2 * p + 1) * (1 - c) ^ (2 * q + 1)) /
          (c₀ ^ (2 * p + 1) * (1 - c₀) ^ (2 * q + 1)) =
          (c / c₀) ^ (2 * p + 1) * ((1 - c) / (1 - c₀)) ^ (2 * q + 1)
      rw [div_pow, div_pow, div_mul_div_comm]
    have hlt := (div_lt_iff₀ hfac_pos).mp (hratio ▸ hamgm)
    rwa [one_mul] at hlt

/-! ## Part 2: Universal ||A||² = 2n and Jacobi instability of the minimal geodesic sphere -/

private lemma part2_shape_and_jacobi (p q : ℕ) :
    tubeShapeNormSq p q (minTubeCosSq p q) = 2 * ((p + q : ℕ) : ℚ) ∧
    cpRicciNormal (p + q) + tubeShapeNormSq p q (minTubeCosSq p q) =
      4 * ((p + q : ℕ) : ℚ) + 4 ∧
    minSphereLambda1 (p + q) -
      (cpRicciNormal (p + q) + tubeShapeNormSq p q (minTubeCosSq p q)) = -2 := by
  have hA : tubeShapeNormSq p q (minTubeCosSq p q) = 2 * ((p + q : ℕ) : ℚ) := by
    unfold tubeShapeNormSq
    rw [one_sub_minTubeCosSq]
    unfold minTubeCosSq
    have hp_ne : (2 * (p : ℚ) + 1) ≠ 0 := ne_of_gt (two_mul_add_one_pos p)
    have hq_ne : (2 * (q : ℚ) + 1) ≠ 0 := ne_of_gt (two_mul_add_one_pos q)
    have hd_ne : 2 * ((p + q : ℕ) : ℚ) + 2 ≠ 0 := ne_of_gt (denom_pos p q)
    rw [Nat.cast_add] at hd_ne ⊢
    field_simp [hp_ne, hq_ne, hd_ne]
    ring
  refine ⟨hA, ?_, ?_⟩
  · rw [hA]; unfold cpRicciNormal; ring
  · rw [hA]; unfold minSphereLambda1 cpRicciNormal; ring

/-! ## Part 3: Strict log-convexity of the minimal tube area factor -/

private lemma fact_pos (n : ℕ) : 0 < fact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos (Nat.succ_pos k) ih

private lemma tubeSingleFactor_pos (p : ℕ) : 0 < tubeSingleFactor p := by
  unfold tubeSingleFactor
  apply div_pos
  · exact pow_pos (Nat.cast_pos.mpr (Nat.succ_pos (2 * p))) _
  · exact pow_pos (Nat.cast_pos.mpr (fact_pos p)) 2

private lemma cubic_binom_coeff_nonneg (k : ℕ) :
    (0 : ℚ) ≤ (k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) := by
  rcases k with _ | _ | _ | m
  · simp
  · simp
  · norm_num
  · have h1 : (0 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) := Nat.cast_nonneg _
    have h2 : (0 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) - 1 := by
      have : ((m + 3 : ℕ) : ℚ) - 1 = (m : ℚ) + 2 := by push_cast; ring
      rw [this]; exact add_nonneg (Nat.cast_nonneg m) (by norm_num)
    have h3 : (0 : ℚ) ≤ ((m + 3 : ℕ) : ℚ) - 2 := by
      have : ((m + 3 : ℕ) : ℚ) - 2 = (m : ℚ) + 1 := by push_cast; ring
      rw [this]; exact add_nonneg (Nat.cast_nonneg m) (by norm_num)
    exact mul_nonneg (mul_nonneg h1 h2) h3

private lemma one_sub_pow_ge_cubic (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ,
      1 - (k : ℚ) * x + ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2 -
        ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) * x ^ 3 ≤ (1 - x) ^ k
  | 0 => by simp
  | k + 1 => by
    have hih := one_sub_pow_ge_cubic x hx0 hx1 k
    have h1x : 0 ≤ 1 - x := sub_nonneg.mpr hx1
    have hmul := mul_le_mul_of_nonneg_left hih h1x
    have hstep :
        1 - ((k + 1 : ℕ) : ℚ) * x + (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2) * x ^ 2 -
          (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) * (((k + 1 : ℕ) : ℚ) - 2) / 6) * x ^ 3 ≤
        (1 - x) * (1 - (k : ℚ) * x + ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2 -
          ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) * x ^ 3) := by
      have hdiff :
          (1 - x) * (1 - (k : ℚ) * x + ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2 -
            ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) * x ^ 3) -
          (1 - ((k + 1 : ℕ) : ℚ) * x + (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2) * x ^ 2 -
            (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) * (((k + 1 : ℕ) : ℚ) - 2) / 6) * x ^ 3) =
          ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) * x ^ 4 := by
        push_cast; ring
      have hnonneg : (0 : ℚ) ≤ ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) * x ^ 4 :=
        mul_nonneg (div_nonneg (cubic_binom_coeff_nonneg k) (by norm_num)) (pow_nonneg hx0 4)
      exact sub_nonneg.mp (hdiff ▸ hnonneg)
    calc
      1 - ((k + 1 : ℕ) : ℚ) * x + (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) / 2) * x ^ 2 -
          (((k + 1 : ℕ) : ℚ) * (((k + 1 : ℕ) : ℚ) - 1) * (((k + 1 : ℕ) : ℚ) - 2) / 6) * x ^ 3
        ≤ (1 - x) * (1 - (k : ℚ) * x + ((k : ℚ) * ((k : ℚ) - 1) / 2) * x ^ 2 -
            ((k : ℚ) * ((k : ℚ) - 1) * ((k : ℚ) - 2) / 6) * x ^ 3) := hstep
      _ ≤ (1 - x) * (1 - x) ^ k := hmul
      _ = (1 - x) ^ (k + 1) := by rw [pow_succ']

private lemma log_convex_poly_pos (t : ℚ) (ht : 0 ≤ t) :
    (0 : ℚ) < 4 * t ^ 9 + 84 * t ^ 8 + 1016 * t ^ 7 + 9016 * t ^ 6 +
      53568 * t ^ 5 + 196640 * t ^ 4 + 436360 * t ^ 3 + 591048 * t ^ 2 +
      487484 * t + 203148 := by
  have h1 : (0 : ℚ) ≤ 4 * t ^ 9 := mul_nonneg (by norm_num) (pow_nonneg ht 9)
  have h2 : (0 : ℚ) ≤ 84 * t ^ 8 := mul_nonneg (by norm_num) (pow_nonneg ht 8)
  have h3 : (0 : ℚ) ≤ 1016 * t ^ 7 := mul_nonneg (by norm_num) (pow_nonneg ht 7)
  have h4 : (0 : ℚ) ≤ 9016 * t ^ 6 := mul_nonneg (by norm_num) (pow_nonneg ht 6)
  have h5 : (0 : ℚ) ≤ 53568 * t ^ 5 := mul_nonneg (by norm_num) (pow_nonneg ht 5)
  have h6 : (0 : ℚ) ≤ 196640 * t ^ 4 := mul_nonneg (by norm_num) (pow_nonneg ht 4)
  have h7 : (0 : ℚ) ≤ 436360 * t ^ 3 := mul_nonneg (by norm_num) (pow_nonneg ht 3)
  have h8 : (0 : ℚ) ≤ 591048 * t ^ 2 := mul_nonneg (by norm_num) (pow_nonneg ht 2)
  have h9 : (0 : ℚ) ≤ 487484 * t := mul_nonneg (by norm_num) ht
  have hsum : (0 : ℚ) ≤ 4 * t ^ 9 + 84 * t ^ 8 + 1016 * t ^ 7 + 9016 * t ^ 6 +
      53568 * t ^ 5 + 196640 * t ^ 4 + 436360 * t ^ 3 + 591048 * t ^ 2 + 487484 * t :=
    add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (add_nonneg (add_nonneg h1 h2) h3) h4) h5) h6) h7) h8) h9
  exact add_pos_of_nonneg_of_pos hsum (by norm_num)

private lemma tubeSingleFactor_log_convex (p : ℕ) :
    tubeSingleFactor (p + 1) / tubeSingleFactor p <
      tubeSingleFactor (p + 2) / tubeSingleFactor (p + 1) := by
  set m : ℚ := ((2 * p + 3 : ℕ) : ℚ)
  set t : ℚ := ((2 * p : ℕ) : ℚ)
  have ht0 : (0 : ℚ) ≤ t := nat_cast_nonneg_q (2 * p)
  have hm_eq : m = t + 3 := by simp [m, t]
  have hm_pos : (0 : ℚ) < m := by rw [hm_eq]; exact add_pos_of_nonneg_of_pos ht0 (by norm_num)
  have hm_ne : m ≠ 0 := ne_of_gt hm_pos
  have hm_sq_pos : (0 : ℚ) < m ^ 2 := pow_pos hm_pos 2
  have hm_sq_ge9 : (9 : ℚ) ≤ m ^ 2 := by
    have hdiff : m ^ 2 - 9 = t ^ 2 + 6 * t := by rw [hm_eq]; ring
    have hnn : (0 : ℚ) ≤ t ^ 2 + 6 * t :=
      add_nonneg (pow_nonneg ht0 2) (mul_nonneg (by norm_num) ht0)
    exact sub_nonneg.mp (hdiff ▸ hnn)
  set x : ℚ := 4 / m ^ 2
  have hx0 : 0 ≤ x := div_nonneg (by norm_num) (le_of_lt hm_sq_pos)
  have hx1 : x ≤ 1 := (div_le_iff₀ hm_sq_pos).mpr (by rw [one_mul]; exact le_trans (by norm_num) hm_sq_ge9)
  have hbinom := one_sub_pow_ge_cubic x hx0 hx1 (2 * p + 1)
  have h1x_eq : 1 - x = ((m - 2) * (m + 2)) / m ^ 2 := by
    simp only [x]
    field_simp [hm_ne]
    ring
  have hpow_eq :
      (1 - x) ^ (2 * p + 1) * ((m + 2) / m) ^ 4 =
      ((m - 2) ^ (2 * p + 1) * (m + 2) ^ (2 * p + 5)) / m ^ (4 * p + 6) := by
    rw [h1x_eq, div_pow, mul_pow, div_pow, div_mul_div_comm]
    have hnum : (m - 2) ^ (2 * p + 1) * (m + 2) ^ (2 * p + 1) * (m + 2) ^ 4 =
        (m - 2) ^ (2 * p + 1) * (m + 2) ^ (2 * p + 5) := by
      rw [mul_assoc, ← pow_add]
    have hden : (m ^ 2) ^ (2 * p + 1) * m ^ 4 = m ^ (4 * p + 6) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    rw [hnum, hden]
  have hpoly_pos :
      (0 : ℚ) < (m - 1) ^ 2 * (m + 2) ^ 4 *
        (3 * m ^ 6 - 12 * ((2 * p + 1 : ℕ) : ℚ) * m ^ 4 +
         24 * ((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * m ^ 2 -
         32 * ((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * (((2 * p + 1 : ℕ) : ℚ) - 2)) -
        3 * m ^ 10 * (m + 1) ^ 2 := by
    have hid :
        (m - 1) ^ 2 * (m + 2) ^ 4 *
          (3 * m ^ 6 - 12 * ((2 * p + 1 : ℕ) : ℚ) * m ^ 4 +
           24 * ((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * m ^ 2 -
           32 * ((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * (((2 * p + 1 : ℕ) : ℚ) - 2)) -
          3 * m ^ 10 * (m + 1) ^ 2 =
        4 * t ^ 9 + 84 * t ^ 8 + 1016 * t ^ 7 + 9016 * t ^ 6 +
          53568 * t ^ 5 + 196640 * t ^ 4 + 436360 * t ^ 3 + 591048 * t ^ 2 +
          487484 * t + 203148 := by
      have hk_eq : ((2 * p + 1 : ℕ) : ℚ) = t + 1 := by simp [t]
      rw [hm_eq, hk_eq]
      ring
    rw [hid]
    exact log_convex_poly_pos t ht0
  have hlb_strict :
      (m + 1) ^ 2 <
        (m - 1) ^ 2 * ((m + 2) / m) ^ 4 *
          (1 - ((2 * p + 1 : ℕ) : ℚ) * x +
           (((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) / 2) * x ^ 2 -
           (((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * (((2 * p + 1 : ℕ) : ℚ) - 2) / 6) * x ^ 3) := by
    have hden_pos : (0 : ℚ) < 3 * m ^ 10 := mul_pos (by norm_num) (pow_pos hm_pos 10)
    have hdiv := div_pos hpoly_pos hden_pos
    have hrew :
        ((m - 1) ^ 2 * (m + 2) ^ 4 *
          (3 * m ^ 6 - 12 * ((2 * p + 1 : ℕ) : ℚ) * m ^ 4 +
           24 * ((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * m ^ 2 -
           32 * ((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * (((2 * p + 1 : ℕ) : ℚ) - 2)) -
          3 * m ^ 10 * (m + 1) ^ 2) / (3 * m ^ 10) =
        (m - 1) ^ 2 * ((m + 2) / m) ^ 4 *
          (1 - ((2 * p + 1 : ℕ) : ℚ) * x +
           (((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) / 2) * x ^ 2 -
           (((2 * p + 1 : ℕ) : ℚ) * (((2 * p + 1 : ℕ) : ℚ) - 1) * (((2 * p + 1 : ℕ) : ℚ) - 2) / 6) * x ^ 3) -
          (m + 1) ^ 2 := by
      simp only [x]
      field_simp [hm_ne]
      ring
    exact sub_pos.mp (hrew ▸ hdiv)
  have hfactor_nonneg : (0 : ℚ) ≤ (m - 1) ^ 2 * ((m + 2) / m) ^ 4 :=
    mul_nonneg (sq_nonneg _) (pow_nonneg (div_nonneg (add_nonneg (le_of_lt hm_pos) (by norm_num)) (le_of_lt hm_pos)) 4)
  have hmain_ineq :
      (m + 1) ^ 2 <
        (m - 1) ^ 2 * (((m - 2) ^ (2 * p + 1) * (m + 2) ^ (2 * p + 5)) / m ^ (4 * p + 6)) := by
    have hmul := mul_le_mul_of_nonneg_left hbinom hfactor_nonneg
    have hle := lt_of_lt_of_le hlb_strict hmul
    have hrhs :
        (m - 1) ^ 2 * ((m + 2) / m) ^ 4 * (1 - x) ^ (2 * p + 1) =
        (m - 1) ^ 2 * (((m - 2) ^ (2 * p + 1) * (m + 2) ^ (2 * p + 5)) / m ^ (4 * p + 6)) := by
      rw [mul_assoc, mul_comm (((m + 2) / m) ^ 4), hpow_eq]
    rwa [hrhs] at hle
  -- Translate to tubeSingleFactor ratios
  have hp1_pos : (0 : ℚ) < ((p + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos p)
  have hp2_pos : (0 : ℚ) < ((p + 2 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos (p + 1))
  have hfp_ne : (fact p : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (fact_pos p))
  have h2p1_pos : (0 : ℚ) < ((2 * p + 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos (2 * p))
  have h2p3_pos : (0 : ℚ) < ((2 * p + 3 : ℕ) : ℚ) := Nat.cast_pos.mpr (Nat.succ_pos (2 * p + 2))
  have hL : tubeSingleFactor (p + 1) / tubeSingleFactor p =
      (m ^ (2 * p + 3)) / (((2 * p + 1 : ℕ) : ℚ) ^ (2 * p + 1) * ((p + 1 : ℕ) : ℚ) ^ 2) := by
    unfold tubeSingleFactor
    have hfact1 : (fact (p + 1) : ℚ) = ((p + 1 : ℕ) : ℚ) * (fact p : ℚ) := by
      simp [fact]
    rw [hfact1]
    have h2p3_eq : ((2 * (p + 1) + 1 : ℕ) : ℚ) = m := by simp [m]; ring
    have hexp : 2 * (p + 1) + 1 = 2 * p + 3 := by omega
    rw [h2p3_eq, hexp]
    have h1 : ((2 * p + 1 : ℕ) : ℚ) ^ (2 * p + 1) ≠ 0 := ne_of_gt (pow_pos h2p1_pos _)
    have h2 : ((p + 1 : ℕ) : ℚ) ≠ 0 := ne_of_gt hp1_pos
    field_simp [hfp_ne, h1, h2]
  have hR : tubeSingleFactor (p + 2) / tubeSingleFactor (p + 1) =
      (((2 * p + 5 : ℕ) : ℚ) ^ (2 * p + 5)) / (m ^ (2 * p + 3) * ((p + 2 : ℕ) : ℚ) ^ 2) := by
    unfold tubeSingleFactor
    have hfact2 : (fact (p + 2) : ℚ) = ((p + 2 : ℕ) : ℚ) * (fact (p + 1) : ℚ) := by
      rw [fact, Nat.cast_mul]
    rw [hfact2]
    have hfp1_ne : (fact (p + 1) : ℚ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (fact_pos (p + 1)))
    have h2p3_eq : ((2 * (p + 1) + 1 : ℕ) : ℚ) = m := by simp [m]; ring
    have h2p5_eq : ((2 * (p + 2) + 1 : ℕ) : ℚ) = ((2 * p + 5 : ℕ) : ℚ) := by push_cast; ring
    have hexp1 : 2 * (p + 1) + 1 = 2 * p + 3 := by omega
    have hexp2 : 2 * (p + 2) + 1 = 2 * p + 5 := by omega
    rw [h2p3_eq, h2p5_eq, hexp1, hexp2]
    have h1 : m ^ (2 * p + 3) ≠ 0 := ne_of_gt (pow_pos hm_pos _)
    have h2 : ((p + 2 : ℕ) : ℚ) ≠ 0 := ne_of_gt hp2_pos
    field_simp [hfp1_ne, h1, h2]
  rw [hL, hR]
  have hdenL_pos : (0 : ℚ) < ((2 * p + 1 : ℕ) : ℚ) ^ (2 * p + 1) * ((p + 1 : ℕ) : ℚ) ^ 2 :=
    mul_pos (pow_pos h2p1_pos _) (pow_pos hp1_pos 2)
  have hdenR_pos : (0 : ℚ) < m ^ (2 * p + 3) * ((p + 2 : ℕ) : ℚ) ^ 2 :=
    mul_pos (pow_pos hm_pos _) (pow_pos hp2_pos 2)
  rw [div_lt_div_iff₀ hdenL_pos hdenR_pos]
  have hm_m2 : m - 2 = ((2 * p + 1 : ℕ) : ℚ) := by simp [m]; ring
  have hm_p2 : m + 2 = ((2 * p + 5 : ℕ) : ℚ) := by simp [m]; ring
  have hm_m1 : m - 1 = 2 * ((p + 1 : ℕ) : ℚ) := by simp [m]; ring
  have hm_p1 : m + 1 = 2 * ((p + 2 : ℕ) : ℚ) := by simp [m]; ring
  rw [hm_m2, hm_p2, hm_m1, hm_p1] at hmain_ineq
  have hm_pow_pos : (0 : ℚ) < m ^ (4 * p + 6) := pow_pos hm_pos _
  have hcross := mul_lt_mul_of_pos_right hmain_ineq hm_pow_pos
  have hcancel :
      (2 * ((p + 1 : ℕ) : ℚ)) ^ 2 *
        (((2 * p + 1 : ℕ) : ℚ) ^ (2 * p + 1) * ((2 * p + 5 : ℕ) : ℚ) ^ (2 * p + 5) / m ^ (4 * p + 6)) *
        m ^ (4 * p + 6) =
      4 * (((2 * p + 5 : ℕ) : ℚ) ^ (2 * p + 5) *
        (((2 * p + 1 : ℕ) : ℚ) ^ (2 * p + 1) * ((p + 1 : ℕ) : ℚ) ^ 2)) := by
    have hne : m ^ (4 * p + 6) ≠ 0 := ne_of_gt hm_pow_pos
    field_simp [hne]
    ring
  have hleft :
      (2 * ((p + 2 : ℕ) : ℚ)) ^ 2 * m ^ (4 * p + 6) =
      4 * (m ^ (2 * p + 3) * (m ^ (2 * p + 3) * ((p + 2 : ℕ) : ℚ) ^ 2)) := by
    have hpow2 : m ^ (2 * p + 3) * m ^ (2 * p + 3) = m ^ (4 * p + 6) := by
      rw [← pow_add]; congr 1; omega
    calc
      (2 * ((p + 2 : ℕ) : ℚ)) ^ 2 * m ^ (4 * p + 6)
        = 4 * ((p + 2 : ℕ) : ℚ) ^ 2 * (m ^ (2 * p + 3) * m ^ (2 * p + 3)) := by
            rw [hpow2]; ring
      _ = 4 * (m ^ (2 * p + 3) * (m ^ (2 * p + 3) * ((p + 2 : ℕ) : ℚ) ^ 2)) := by ring
  rw [hleft, hcancel] at hcross
  exact lt_of_mul_lt_mul_left hcross (by norm_num)

/-! ## Part 4: Complete ordering of minimal tube areas and refutation of geodesic-sphere guess -/

private lemma ratio_strict_mono :
    ∀ {p r : ℕ}, p < r →
      tubeSingleFactor (p + 1) / tubeSingleFactor p <
        tubeSingleFactor (r + 1) / tubeSingleFactor r := by
  intro p r hpr
  induction r with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hpr) with rfl | hlt
    · exact tubeSingleFactor_log_convex p
    · exact lt_trans (ih hlt) (tubeSingleFactor_log_convex k)

private lemma tube_area_strict_step (p q : ℕ) (hpq : p + 1 < q) :
    tubeMinAreaSqNorm (p + 1) (q - 1) < tubeMinAreaSqNorm p q := by
  have hlt : p < q - 1 := by omega
  have hrat := ratio_strict_mono hlt
  have hq_eq : (q - 1) + 1 = q := by omega
  rw [hq_eq] at hrat
  have hfp : 0 < tubeSingleFactor p := tubeSingleFactor_pos p
  have hfq1 : 0 < tubeSingleFactor (q - 1) := tubeSingleFactor_pos (q - 1)
  unfold tubeMinAreaSqNorm
  have h := (div_lt_div_iff₀ hfp hfq1).mp hrat
  rwa [mul_comm (tubeSingleFactor q) (tubeSingleFactor p)] at h

private lemma tube_area_strict_left :
    ∀ {n p : ℕ}, p < n / 2 →
      tubeMinAreaSqNorm (n / 2) (n - n / 2) < tubeMinAreaSqNorm p (n - p) := by
  intro n p hlt
  set d := n / 2 - p
  have hp_eq : p + d = n / 2 := by omega
  have hd : 1 ≤ d := by omega
  clear_value d
  induction d generalizing p with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · have hp1 : p + 1 = n / 2 := by omega
      have hstep : tubeMinAreaSqNorm (p + 1) (n - p - 1) < tubeMinAreaSqNorm p (n - p) :=
        tube_area_strict_step p (n - p) (by omega)
      have hsub : n - p - 1 = n - n / 2 := by omega
      rwa [hp1, hsub] at hstep
    · have hstep : tubeMinAreaSqNorm (p + 1) (n - p - 1) < tubeMinAreaSqNorm p (n - p) :=
        tube_area_strict_step p (n - p) (by omega)
      have hsub : n - p - 1 = n - (p + 1) := by omega
      rw [hsub] at hstep
      have hih := ih (p := p + 1) (by omega) (by omega) (by omega)
      exact lt_trans hih hstep

private lemma tube_area_symm (p q : ℕ) :
    tubeMinAreaSqNorm p q = tubeMinAreaSqNorm q p := by
  unfold tubeMinAreaSqNorm
  exact mul_comm _ _

private lemma tube_area_strict_min (n p : ℕ) (hpn : p ≤ n) (h1 : p ≠ n / 2) (h2 : p ≠ n - n / 2) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) < tubeMinAreaSqNorm p (n - p) := by
  by_cases hlt : p < n / 2
  · exact tube_area_strict_left hlt
  · have hgt : n - p < n / 2 := by omega
    have hleft := tube_area_strict_left hgt
    have hsub : n - (n - p) = p := by omega
    rw [hsub, tube_area_symm (n - p) p] at hleft
    exact hleft

private lemma tube_area_le_min (n p : ℕ) (hpn : p ≤ n) :
    tubeMinAreaSqNorm (n / 2) (n - n / 2) ≤ tubeMinAreaSqNorm p (n - p) := by
  by_cases h1 : p = n / 2
  · subst h1; exact le_rfl
  · by_cases h2 : p = n - n / 2
    · rw [h2]
      have hsub : n - (n - n / 2) = n / 2 := by omega
      rw [hsub, tube_area_symm]
    · exact le_of_lt (tube_area_strict_min n p hpn h1 h2)

private lemma tube_area_strict_below_sphere_left :
    ∀ {n p : ℕ}, 2 ≤ n → 1 ≤ p → p ≤ n / 2 →
      tubeMinAreaSqNorm p (n - p) < tubeMinAreaSqNorm 0 n := by
  intro n p hn hp1 hple
  induction p with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k'
    · have hstep := tube_area_strict_step 0 n (by omega)
      simpa using hstep
    · have hstep : tubeMinAreaSqNorm (k' + 2) (n - (k' + 1) - 1) <
          tubeMinAreaSqNorm (k' + 1) (n - (k' + 1)) :=
        tube_area_strict_step (k' + 1) (n - (k' + 1)) (by omega)
      have hsub : n - (k' + 1) - 1 = n - (k' + 2) := by omega
      rw [hsub] at hstep
      exact lt_trans hstep (ih (by omega) (by omega))

private lemma tube_area_strict_below_sphere (n p : ℕ) (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p < n) :
    tubeMinAreaSqNorm p (n - p) < tubeMinAreaSqNorm 0 n := by
  by_cases hle : p ≤ n / 2
  · exact tube_area_strict_below_sphere_left hn hp1 hle
  · have hle' : n - p ≤ n / 2 := by omega
    have hlt := tube_area_strict_below_sphere_left hn (by omega) hle'
    have hsub : n - (n - p) = p := by omega
    rw [hsub, tube_area_symm (n - p) p] at hlt
    exact hlt

private lemma cp3_explicit_counterexample :
    tubeMinAreaSqNorm 1 1 = 729 ∧ tubeMinAreaSqNorm 0 2 = 3125 / 4 ∧
      tubeMinAreaSqNorm 1 1 < tubeMinAreaSqNorm 0 2 := by
  have h11 : tubeMinAreaSqNorm 1 1 = 729 := by
    simp [tubeMinAreaSqNorm, tubeSingleFactor, fact]
    norm_num
  have h02 : tubeMinAreaSqNorm 0 2 = 3125 / 4 := by
    simp [tubeMinAreaSqNorm, tubeSingleFactor, fact]
    norm_num
  refine ⟨h11, h02, ?_⟩
  rw [h11, h02]
  norm_num

end OMA.P_mo_136570

theorem OMA.solution : type_of% @OMA.S_mo_136570.main := by
  refine ⟨OMA.P_mo_136570.part1_minimal_radius_and_area,
    OMA.P_mo_136570.part2_shape_and_jacobi, ?_, ?_⟩
  · intro p
    exact ⟨OMA.P_mo_136570.tubeSingleFactor_pos p,
      OMA.P_mo_136570.tubeSingleFactor_log_convex p⟩
  · exact ⟨OMA.P_mo_136570.tube_area_symm,
      OMA.P_mo_136570.tube_area_strict_step,
      OMA.P_mo_136570.tube_area_le_min,
      OMA.P_mo_136570.tube_area_strict_min,
      OMA.P_mo_136570.tube_area_strict_below_sphere,
      OMA.P_mo_136570.cp3_explicit_counterexample⟩
