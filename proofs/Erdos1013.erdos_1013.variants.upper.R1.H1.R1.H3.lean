import OMAReductions.R_Erdos1013_erdos_1013_variants_upper_R1_H1_R1

set_option maxHeartbeats 1000000 in
open Filter in
theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_variants_upper_R1_H1_R1.H3 := by
  intro ε hε hε1
  have p : 0 < 1 - ε := by linarith
  set a := 1 / (1 - ε) with q
  have r : 1 < a := by
    rw [q, lt_div_iff₀ p]
    linarith
  have u : 0 < a := by linarith
  have v : (1 - ε) * a = 1 := by
    rw [q]
    field_simp
  set β := a ^ 2 with w
  have x : 1 < β := by
    rw [w]
    nlinarith
  set τ := (β - 1) / 16 with y
  have z : 0 < τ := by
    rw [y]
    linarith
  refine ⟨(β - 1) / (4 * β), by positivity, ?_⟩
  have b : (1 / 2 - (β - 1) / (4 * β)) * β = 1 / 2 + 4 * τ := by
    rw [y]
    field_simp
    ring
  have c : (1 / 2 - (β - 1) / (4 * β)) ≤ 1 / 2 := sub_le_self _ (by positivity)
  have d : 0 ≤ (1 / 2 - (β - 1) / (4 * β)) := by
    have g : (β - 1) / (4 * β) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  intro K
  have t : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have l := t.eventually (Real.isLittleO_log_id_atTop.bound z)
  filter_upwards [t.eventually_ge_atTop (max 1 (Real.log a / τ)), l,
    eventually_ge_atTop (⌈(a / τ) ^ 2⌉₊ + (K + 1) ^ 2)] with n h1 h2 h3
  obtain ⟨L, hL⟩ : ∃ L, L = Real.log (n : ℝ) := ⟨_, rfl⟩
  rw [← hL] at h1 h2 ⊢
  have i : 1 ≤ L := le_trans (le_max_left _ _) h1
  have j : Real.log a / τ ≤ L := le_trans (le_max_right _ _) h1
  have o : 0 < L := by linarith
  have g : Real.log a ≤ τ * L := by
    rw [div_le_iff₀ z] at j
    linarith
  have h : Real.log L ≤ τ * L := by
    have i := h2
    simp only [id, Real.norm_eq_abs, abs_of_pos o] at i
    exact (le_abs_self _).trans i
  have m : ((⌈(a / τ) ^ 2⌉₊ + (K + 1) ^ 2 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
  push_cast at m
  have e1 := Nat.le_ceil ((a / τ) ^ 2)
  have e2 : (0 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := sq_nonneg _
  have e3 : (0 : ℝ) ≤ (⌈(a / τ) ^ 2⌉₊ : ℝ) := Nat.cast_nonneg _
  have P : (0 : ℝ) < n := by
    have h : (1 : ℝ) ≤ ((K : ℝ) + 1) ^ 2 := by
      nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
    linarith
  set X := (n : ℝ) * L with hX
  have Q : (n : ℝ) ≤ X := by
    rw [hX]
    nlinarith
  have R : 0 < X := by linarith
  set s := Real.sqrt X with hs
  have S : s ^ 2 = X := by
    rw [hs, Real.sq_sqrt R.le]
  have T : 0 < s := by
    rw [hs]
    exact Real.sqrt_pos.2 R
  have U : (K : ℝ) + 1 ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    linarith
  have V : a / τ ≤ s := by
    rw [hs]
    apply Real.le_sqrt_of_sq_le
    linarith
  have W : a ≤ τ * s := by
    rw [div_le_iff₀ z] at V
    linarith
  have A : 1 ≤ s := by
    have h : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    linarith
  have B : 0 ≤ a * s := by positivity
  refine ⟨⌊a * s⌋₊, ?_, ?_, ?_⟩
  · exact_mod_cast (show (K : ℝ) ≤ (⌊a * s⌋₊ : ℝ) by
      have h := Nat.sub_one_lt_floor (a * s)
      nlinarith)
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, k = ⌊a * s⌋₊ := ⟨_, rfl⟩
    rw [← hk]
    have C : (k : ℝ) ≤ a * s := by
      rw [hk]
      exact Nat.floor_le B
    have E : a * s - 1 < (k : ℝ) := by
      rw [hk]
      exact Nat.sub_one_lt_floor _
    have F : (0 : ℝ) < k := by nlinarith
    have G : Real.log k ≤ Real.log a + (L + Real.log L) / 2 := by
      have e := Real.log_le_log F C
      rw [Real.log_mul u.ne' T.ne', hs, Real.log_sqrt R.le, hX,
        Real.log_mul P.ne' o.ne', ← hL] at e
      exact e
    have H : 0 ≤ τ * L := by positivity
    have I : Real.log k ≤ (1 / 2 + 2 * τ) * L := by nlinarith
    have J : (n : ℝ) * Real.log k ≤ (1 / 2 + 2 * τ) * X := by
      rw [hX]
      have h := mul_le_mul_of_nonneg_left I P.le
      linarith
    have k0 : 0 ≤ a * s - 1 := by
      have h := one_le_mul_of_one_le_of_one_le r.le A
      linarith
    have M : (a * s - 1) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ k0 E.le 2
    have e : (a * s) ^ 2 = β * X := by
      rw [w, ← S]
      ring
    have O : a * s ≤ τ * X := by
      have h := mul_le_mul_of_nonneg_right W T.le
      have i : τ * s * s = τ * X := by
        rw [← S]
        ring
      linarith
    have Y : β * X - 2 * (τ * X) ≤ (a * s - 1) ^ 2 := by nlinarith [e, O]
    obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 1 / 2 - (β - 1) / (4 * β) := ⟨_, rfl⟩
    rw [← hD]
    rw [← hD] at b c d
    have f : 0 ≤ τ * X := by positivity
    have p : D * (β * X) = (1 / 2 + 4 * τ) * X := by
      rw [← b]
      ring
    have q : D * (2 * (τ * X)) ≤ 1 / 2 * (2 * (τ * X)) :=
      mul_le_mul_of_nonneg_right c (by positivity)
    have h : D * (β * X - 2 * (τ * X)) ≤ D * (k : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left (le_trans Y M) d
    linarith
  · have C : (⌊a * s⌋₊ : ℝ) ≤ a * s := Nat.floor_le B
    have e : s = Real.sqrt n * Real.sqrt L := by
      rw [hs, hX, Real.sqrt_mul P.le]
    have T : 0 < Real.sqrt L := Real.sqrt_pos.2 o
    have U : 0 ≤ (1 - ε) * Real.sqrt n / Real.sqrt L := by positivity
    calc (1 - ε) * Real.sqrt n / Real.sqrt L * (⌊a * s⌋₊ : ℝ)
        ≤ (1 - ε) * Real.sqrt n / Real.sqrt L * (a * s) :=
          mul_le_mul_of_nonneg_left C U
      _ = ((1 - ε) * a) * (Real.sqrt n * Real.sqrt n) * (Real.sqrt L / Real.sqrt L) := by
          rw [e]
          ring
      _ = n := by
          rw [v, Real.mul_self_sqrt P.le, div_self T.ne']
          ring
