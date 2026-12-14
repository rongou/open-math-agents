import OMAReductions.R_oeis_a145300_R1

-- Step oeis-a145300.R1.H1: hypothesis H1 of reduction oeis-a145300.R1
-- Credit: @MatEE404
-- H1 := for odd primes p ≤ q, the ceiling square minus q p is a square iff sqrt q - sqrt p < sqrt 2.
-- Proof: with c the ceiling of sqrt (q p), c^2 - q p = d^2 gives u (u + 2 d) = q p for u = c - d.
-- The factor u is 1, p, q or q p; u = 1 contradicts c - 1 < sqrt (q p), and the cases u = p, q give
-- 2 c = p + q. Conversely 2 c = p + q holds exactly when (sqrt q - sqrt p)^2 < 2, by AM-GM.

theorem OMA.solution : OMA.R_oeis_a145300_R1.H1 := by
  intro p q hp hp3 hq hpq
  have hq3 : 3 ≤ q := le_trans hp3 hpq
  have hpo : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqo : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hN9 : 9 ≤ q * p := Nat.mul_le_mul hq3 hp3
  have hx0 : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hy0 : 0 ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hx2 : Real.sqrt (p : ℝ) ^ 2 = p := Real.sq_sqrt (Nat.cast_nonneg _)
  have hy2 : Real.sqrt (q : ℝ) ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hxy : Real.sqrt (p : ℝ) ≤ Real.sqrt (q : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hpq)
  have hsN : Real.sqrt (((q * p : ℕ)) : ℝ) = Real.sqrt (q : ℝ) * Real.sqrt (p : ℝ) := by
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hcge : Real.sqrt (q : ℝ) * Real.sqrt (p : ℝ) ≤ (⌈Real.sqrt (((q * p : ℕ)) : ℝ)⌉₊ : ℝ) :=
    hsN ▸ Nat.le_ceil _
  have hclt : (⌈Real.sqrt (((q * p : ℕ)) : ℝ)⌉₊ : ℝ) <
      Real.sqrt (q : ℝ) * Real.sqrt (p : ℝ) + 1 :=
    hsN ▸ Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  generalize ⌈Real.sqrt (((q * p : ℕ)) : ℝ)⌉₊ = c at hcge hclt ⊢
  generalize Real.sqrt (p : ℝ) = x at hx0 hx2 hxy hcge hclt ⊢
  generalize Real.sqrt (q : ℝ) = y at hy0 hy2 hxy hcge hclt ⊢
  have hqp : ((q * p : ℕ) : ℝ) = (y * x) ^ 2 := by
    push_cast
    rw [mul_pow, hx2, hy2]
  have key : IsSquare (c ^ 2 - q * p) ↔ c * 2 = p + q := by
    constructor
    · rintro ⟨d, hd⟩
      have hNle : q * p ≤ c ^ 2 := by
        have h : ((q * p : ℕ) : ℝ) ≤ ((c ^ 2 : ℕ) : ℝ) := by
          rw [hqp]
          push_cast
          exact pow_le_pow_left₀ (by positivity) hcge 2
        exact_mod_cast h
      have hc2 : c ^ 2 = d * d + q * p := (Nat.sub_eq_iff_eq_add hNle).mp hd
      have hdc : d ≤ c := by nlinarith
      obtain ⟨u, hu⟩ : ∃ u, c = d + u := ⟨c - d, by omega⟩
      have huv : u * (u + 2 * d) = q * p := by
        have e : d * d + u * (u + 2 * d) = d * d + q * p := by
          rw [← hc2, hu]
          ring
        exact Nat.add_left_cancel e
      obtain ⟨k1, k2, hk1, hk2, hk⟩ := Nat.dvd_mul.mp (Dvd.intro _ huv)
      rcases hq.eq_one_or_self_of_dvd k1 hk1 with h1 | h1 <;>
        rcases hp.eq_one_or_self_of_dvd k2 hk2 with h2 | h2 <;>
        rw [h1, h2] at hk <;> subst hk
      · exfalso
        have hs : ((1 * 1 * (1 * 1 + 2 * d) : ℕ) : ℝ) = (y * x) ^ 2 := by rw [huv, hqp]
        push_cast at hs
        have hcr : (c : ℝ) = d + 1 := by rw [hu]; push_cast; ring
        have h9 : (9 : ℝ) ≤ (y * x) ^ 2 := by rw [← hqp]; exact_mod_cast hN9
        have h3 : 3 ≤ y * x := by nlinarith [mul_nonneg hy0 hx0]
        nlinarith
      · have e : p * (p + 2 * d) = p * q := by rw [mul_comm p q, ← huv]; ring
        have := Nat.eq_of_mul_eq_mul_left hp.pos e
        omega
      · have e : q * (q + 2 * d) = q * p := by rw [← huv]; ring
        have := Nat.eq_of_mul_eq_mul_left hq.pos e
        omega
      · exfalso
        have e : (q * p) * (q * p + 2 * d) = (q * p) * 1 := by rw [huv]; ring
        have := Nat.eq_of_mul_eq_mul_left (by omega) e
        omega
    · intro h2c
      have hcp : p ≤ c := by omega
      refine ⟨c - p, ?_⟩
      have hq' : q = 2 * c - p := by omega
      subst hq'
      have hle : (2 * c - p) * p ≤ c ^ 2 := by
        obtain ⟨t, rfl⟩ : ∃ t, c = p + t := ⟨c - p, by omega⟩
        have : 2 * (p + t) - p = p + 2 * t := by omega
        rw [this]
        ring_nf
        omega
      apply Nat.sub_eq_of_eq_add
      obtain ⟨t, rfl⟩ : ∃ t, c = p + t := ⟨c - p, by omega⟩
      have : 2 * (p + t) - p = p + 2 * t := by omega
      rw [this, show p + t - p = t by omega]
      ring
  rw [key]
  constructor
  · intro h2c
    have hr : (c : ℝ) * 2 = x ^ 2 + y ^ 2 := by
      rw [hx2, hy2]
      exact_mod_cast h2c
    rw [show Real.sqrt 2 = Real.sqrt (2 : ℝ) from rfl]
    apply (Real.lt_sqrt (sub_nonneg.mpr hxy)).mpr
    nlinarith
  · intro hlt
    have hsq : (y - x) ^ 2 < 2 := by
      have := (Real.lt_sqrt (sub_nonneg.mpr hxy)).mp hlt
      exact this
    have hm : ((p + q) / 2) * 2 = p + q := by omega
    have hmr : (((p + q) / 2 : ℕ) : ℝ) * 2 = x ^ 2 + y ^ 2 := by
      rw [hx2, hy2]
      exact_mod_cast hm
    have h1 : ((p + q) / 2 : ℕ) ≤ c := by
      have : (((p + q) / 2 : ℕ) : ℝ) < (c : ℝ) + 1 := by nlinarith
      have : (p + q) / 2 < c + 1 := by exact_mod_cast this
      omega
    have h2 : c ≤ (p + q) / 2 := by
      have : (c : ℝ) < (((p + q) / 2 : ℕ) : ℝ) + 1 := by nlinarith [sq_nonneg (y - x)]
      have : c < (p + q) / 2 + 1 := by exact_mod_cast this
      omega
    omega
