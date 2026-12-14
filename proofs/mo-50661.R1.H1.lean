import OMAReductions.R_mo_50661_R1

/-!
# Proof of H1 for MathOverflow 50661 (reduction R1)

-- Credit: @bigdegenenergy

We prove `OMA.R_mo_50661_R1.H1`: there exists a globally minimal Weierstrass curve over `ℚ`
whose set of integral points is finite and has cardinality at least `4`.

We take the Mordell curve `W : y² = x³ - 4` (`a₁ = a₂ = a₃ = a₄ = 0`, `a₆ = -4`), whose
discriminant is `Δ = -6912 = -2⁸ · 3³`. Since `6912` is not divisible by any twelfth power
`d¹²` with `d ≥ 2`, `W` is globally minimal. Using unique factorization in the Gaussian integers
`ℤ[i]`, we show that `integralPoints W = {(2, -2), (2, 2), (5, -11), (5, 11)}`, establishing
both finiteness and cardinality `4`.
-/

namespace OMA.P_mo_50661_R1_H1

open OMA.S_mo_50661

/-- The Mordell curve `y² = x³ - 4` over `ℚ`. -/
private def mordellW : WeierstrassCurve ℚ :=
  ⟨0, 0, 0, 0, -4⟩

private lemma mordellW_Δ : mordellW.Δ = -6912 := by
  simp [mordellW, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  norm_num

private lemma mordellW_isIntegral : IsIntegralModel mordellW := by
  intro c hc
  simp only [mordellW, Set.mem_insert_iff, Set.mem_singleton_iff] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨0, by norm_num⟩
  · exact ⟨-4, by norm_num⟩

private lemma exists_int_Δ_of_isIntegral {W : WeierstrassCurve ℚ} (hW : IsIntegralModel W) :
    ∃ d : ℤ, (d : ℚ) = W.Δ := by
  obtain ⟨z₁, hz₁⟩ := hW W.a₁ (by simp)
  obtain ⟨z₂, hz₂⟩ := hW W.a₂ (by simp)
  obtain ⟨z₃, hz₃⟩ := hW W.a₃ (by simp)
  obtain ⟨z₄, hz₄⟩ := hW W.a₄ (by simp)
  obtain ⟨z₆, hz₆⟩ := hW W.a₆ (by simp)
  let Wz : WeierstrassCurve ℤ := ⟨z₁, z₂, z₃, z₄, z₆⟩
  have hmap : Wz.map (Int.castRingHom ℚ) = W := by
    cases W
    simp [Wz, WeierstrassCurve.map, hz₁, hz₂, hz₃, hz₄, hz₆]
  refine ⟨Wz.Δ, ?_⟩
  simpa [hmap] using (Wz.map_Δ (Int.castRingHom ℚ)).symm

private lemma mordellW_isGlobalMinimal : IsGlobalMinimal mordellW := by
  refine ⟨mordellW_isIntegral, ?_, ?_⟩
  · rw [mordellW_Δ]
    norm_num
  · intro C hInt
    obtain ⟨d, hd⟩ := exists_int_Δ_of_isIntegral hInt
    have hΔ : (C • mordellW).Δ = ((C.u⁻¹ : ℚˣ) : ℚ) ^ 12 * mordellW.Δ :=
      mordellW.variableChange_Δ C
    set q : ℚ := ((C.u⁻¹ : ℚˣ) : ℚ)
    have hq_ne : q ≠ 0 := Units.ne_zero C.u⁻¹
    have hq_eq : (d : ℚ) = q ^ 12 * (-6912 : ℚ) := by
      rw [hd, hΔ, mordellW_Δ]
    have hden_pos : 0 < q.den := q.pos
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
    have hrat : (d : ℚ) * (q.den : ℚ) ^ 12 = (q.num : ℚ) ^ 12 * (-6912 : ℚ) := by
      rw [hq_eq]
      nth_rw 1 [← Rat.num_div_den q]
      rw [div_pow]
      field_simp [hden_ne]
    have hint : d * (q.den : ℤ) ^ 12 = q.num ^ 12 * (-6912 : ℤ) := by
      exact_mod_cast hrat
    have hdvd_nat : q.den ^ 12 ∣ q.num.natAbs ^ 12 * 6912 := by
      refine ⟨d.natAbs, ?_⟩
      have h1 : (d * (q.den : ℤ) ^ 12).natAbs = (q.num ^ 12 * (-6912 : ℤ)).natAbs :=
        congrArg Int.natAbs hint
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h1
      norm_num at h1
      linarith
    have hcop : Nat.Coprime (q.den ^ 12) (q.num.natAbs ^ 12) :=
      (q.reduced.symm).pow 12 12
    have hdvd : q.den ^ 12 ∣ 6912 := hcop.dvd_of_dvd_mul_left hdvd_nat
    have hden_eq_one : q.den = 1 := by
      have hle : q.den ^ 12 ≤ 6912 := Nat.le_of_dvd (by decide) hdvd
      by_contra hne
      have hge2 : 2 ≤ q.den := by omega
      rcases eq_or_lt_of_le hge2 with h2 | hgt2
      · rw [← h2] at hdvd
        norm_num at hdvd
      · have hge3 : 3 ≤ q.den := by omega
        have h3 : 3 ^ 12 ≤ q.den ^ 12 := Nat.pow_le_pow_left hge3 12
        norm_num at h3
        omega
    have hq_int : q = (q.num : ℚ) := by
      rw [← Rat.num_div_den q, hden_eq_one]
      simp
    have hnum_ne : q.num ≠ 0 := by
      intro h0
      apply hq_ne
      rw [hq_int, h0]
      simp
    have h1_le_abs : (1 : ℚ) ≤ |q| := by
      rw [hq_int]
      have h1z : (1 : ℤ) ≤ |q.num| := by
        have := abs_pos.mpr hnum_ne
        omega
      exact_mod_cast h1z
    have h1_le_pow : (1 : ℚ) ≤ |q ^ 12| := by
      rw [abs_pow]
      exact one_le_pow₀ h1_le_abs
    rw [hΔ, abs_mul]
    calc
      |mordellW.Δ| = 1 * |mordellW.Δ| := (one_mul _).symm
      _ ≤ |q ^ 12| * |mordellW.Δ| :=
        mul_le_mul_of_nonneg_right h1_le_pow (abs_nonneg _)

private lemma gaussianInt_unit_is_cube (u : GaussianIntˣ) :
    ∃ v : GaussianInt, (u : GaussianInt) = v ^ 3 := by
  have hnorm : (u : GaussianInt).norm = 1 :=
    (Zsqrtd.norm_eq_one_iff' (by decide) (u : GaussianInt)).mpr u.isUnit
  have hsq : (u : GaussianInt).re ^ 2 + (u : GaussianInt).im ^ 2 = 1 := by
    simpa [Zsqrtd.norm, pow_two] using hnorm
  have hre_lo : -1 ≤ (u : GaussianInt).re := by nlinarith
  have hre_hi : (u : GaussianInt).re ≤ 1 := by nlinarith
  have him_lo : -1 ≤ (u : GaussianInt).im := by nlinarith
  have him_hi : (u : GaussianInt).im ≤ 1 := by nlinarith
  generalize hre : (u : GaussianInt).re = a at hsq hre_lo hre_hi
  generalize him : (u : GaussianInt).im = b at hsq him_lo him_hi
  have hu_eq : (u : GaussianInt) = ⟨a, b⟩ := by
    ext
    · exact hre
    · exact him
  rw [hu_eq]
  interval_cases a <;> interval_cases b
  all_goals try omega
  · exact ⟨⟨-1, 0⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨0, 1⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨0, -1⟩, by ext <;> simp [pow_succ]⟩
  · exact ⟨⟨1, 0⟩, by ext <;> simp [pow_succ]⟩

private lemma gaussianInt_exists_cube_of_coprime_mul_eq_cube {a b c : GaussianInt}
    (hcop : IsCoprime a b) (h : a * b = c ^ 3) : ∃ d : GaussianInt, a = d ^ 3 := by
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop h
  obtain ⟨v, hv⟩ := gaussianInt_unit_is_cube u
  refine ⟨d * v, ?_⟩
  rw [mul_pow, ← hv, hu]

private lemma gaussianInt_isCoprime_of_norm_odd {a b c : GaussianInt}
    (ha : a.norm % 2 = 1)
    (hc_dvd : ∀ d : GaussianInt, d ∣ a → d ∣ b → d ∣ c)
    (hc_norm : c.norm ∣ 16) : IsCoprime a b := by
  refine EuclideanDomain.isCoprime_of_dvd ?_ ?_
  · rintro ⟨rfl, -⟩
    simp [Zsqrtd.norm] at ha
  · intro d hd_nonunit hd0 hda hdb
    have hdc : d ∣ c := hc_dvd d hda hdb
    have hd_norm_dvd_a : d.norm ∣ a.norm := by
      rcases hda with ⟨q, rfl⟩
      exact ⟨q.norm, Zsqrtd.norm_mul d q⟩
    have hd_norm_dvd_c : d.norm ∣ c.norm := by
      rcases hdc with ⟨q, rfl⟩
      exact ⟨q.norm, Zsqrtd.norm_mul d q⟩
    have hd_norm_dvd_16 : d.norm ∣ 16 := dvd_trans hd_norm_dvd_c hc_norm
    have hd_norm_pos : 0 < d.norm := GaussianInt.norm_pos.mpr hd0
    have hd_norm_ne_one : d.norm ≠ 1 := by
      intro h1
      exact hd_nonunit ((Zsqrtd.norm_eq_one_iff' (by decide) d).mp h1)
    have hd_norm_le : d.norm ≤ 16 := Int.le_of_dvd (by decide) hd_norm_dvd_16
    have hd_norm_ge : 2 ≤ d.norm := by omega
    have h2_dvd : (2 : ℤ) ∣ d.norm := by
      generalize d.norm = m at hd_norm_dvd_16 hd_norm_le hd_norm_ge
      interval_cases m <;> omega
    have h2_dvd_a : (2 : ℤ) ∣ a.norm := dvd_trans h2_dvd hd_norm_dvd_a
    omega

private lemma int_cube_eq_eight {x : ℤ} (h : x ^ 3 = 8) : x = 2 := by
  have hfac : (x - 2) * (x ^ 2 + 2 * x + 4) = 0 := by linarith
  have hpos : 0 < x ^ 2 + 2 * x + 4 := by nlinarith [sq_nonneg (x + 1)]
  nlinarith

private lemma int_cube_eq_125 {x : ℤ} (h : x ^ 3 = 125) : x = 5 := by
  have hfac : (x - 5) * (x ^ 2 + 5 * x + 25) = 0 := by linarith
  have hpos : 0 < x ^ 2 + 5 * x + 25 := by nlinarith [sq_nonneg (2 * x + 5)]
  nlinarith

private lemma mordell_int_solutions {x y : ℤ} (h : y ^ 2 = x ^ 3 - 4) :
    (x, y) = (2, -2) ∨ (x, y) = (2, 2) ∨ (x, y) = (5, -11) ∨ (x, y) = (5, 11) := by
  by_cases hy : y % 2 = 1
  · -- Odd `y` case: `(y + 2i)(y - 2i) = x³` in `ℤ[i]`.
    let z : GaussianInt := ⟨y, 2⟩
    let w : GaussianInt := ⟨y, -2⟩
    have hmul : z * w = (⟨x, 0⟩ : GaussianInt) ^ 3 := by
      ext
      · simp [z, w, pow_succ]
        linarith
      · simp [z, w, pow_succ]
        ring
    have hcop : IsCoprime z w := by
      refine gaussianInt_isCoprime_of_norm_odd (c := ⟨0, 4⟩) ?_ ?_ ?_
      · obtain ⟨t, ht⟩ : ∃ t, y = 2 * t + 1 := ⟨y / 2, by omega⟩
        have : z.norm = 2 * (2 * t ^ 2 + 2 * t + 2) + 1 := by
          simp [z, Zsqrtd.norm, ht]
          ring
        rw [this]
        omega
      · intro d hdz hdw
        have : z - w = ⟨0, 4⟩ := by ext <;> simp [z, w]
        rw [← this]
        exact dvd_sub hdz hdw
      · simp [Zsqrtd.norm]
    obtain ⟨d, hd⟩ := gaussianInt_exists_cube_of_coprime_mul_eq_cube hcop hmul
    rcases d with ⟨a, b⟩
    have hre : y = a ^ 3 - 3 * a * b ^ 2 := by
      have := congrArg Zsqrtd.re hd
      simp [z, pow_succ] at this
      linarith
    have him : 2 = b * (3 * a ^ 2 - b ^ 2) := by
      have := congrArg Zsqrtd.im hd
      simp [z, pow_succ] at this
      linarith
    have hb_dvd : b ∣ 2 := ⟨3 * a ^ 2 - b ^ 2, him⟩
    have hb_le : b ≤ 2 := Int.le_of_dvd (by decide) hb_dvd
    have hb_ge : -2 ≤ b := by
      have : -b ∣ 2 := neg_dvd.mpr hb_dvd
      have := Int.le_of_dvd (by decide) this
      omega
    interval_cases b
    · have ha2 : a ^ 2 = 1 := by linarith
      have ha : a = 1 ∨ a = -1 := by
        have : (a - 1) * (a + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2 <;> omega
      rcases ha with rfl | rfl
      · have hy' : y = -11 := by linarith
        have hx' : x = 5 := int_cube_eq_125 (by rw [hy'] at h; linarith)
        exact Or.inr (Or.inr (Or.inl (Prod.ext hx' hy')))
      · have hy' : y = 11 := by linarith
        have hx' : x = 5 := int_cube_eq_125 (by rw [hy'] at h; linarith)
        exact Or.inr (Or.inr (Or.inr (Prod.ext hx' hy')))
    · nlinarith [sq_nonneg a]
    · omega
    · have ha2 : a ^ 2 = 1 := by linarith
      have ha : a = 1 ∨ a = -1 := by
        have : (a - 1) * (a + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2 <;> omega
      rcases ha with rfl | rfl
      · have hy' : y = -2 := by linarith
        have hx' : x = 2 := int_cube_eq_eight (by rw [hy'] at h; linarith)
        exact Or.inl (Prod.ext hx' hy')
      · have hy' : y = 2 := by linarith
        have hx' : x = 2 := int_cube_eq_eight (by rw [hy'] at h; linarith)
        exact Or.inr (Or.inl (Prod.ext hx' hy'))
    · have h3a2 : 3 * a ^ 2 = 5 := by linarith
      omega
  · -- Even `y` case: write `y = 2u`, `x = 2v`, `u = 2k + 1`, giving `((k+1) - ki)((k+1) + ki) = v³`.
    have hy2 : y % 2 = 0 := by omega
    obtain ⟨u, rfl⟩ : ∃ u, y = 2 * u := ⟨y / 2, by omega⟩
    have hx_even : x % 2 = 0 := by
      by_contra hxo
      have hx1 : x % 2 = 1 := by omega
      have hx_eq : x = 2 * (x / 2) + 1 := by omega
      have : (2 * u) ^ 2 = (2 * (x / 2) + 1) ^ 3 - 4 := by rw [← hx_eq]; exact h
      have hmod : ((2 * u) ^ 2) % 2 = ((2 * (x / 2) + 1) ^ 3 - 4) % 2 := congrArg (· % 2) this
      ring_nf at hmod
      omega
    obtain ⟨v, rfl⟩ : ∃ v, x = 2 * v := ⟨x / 2, by omega⟩
    have huv : u ^ 2 + 1 = 2 * v ^ 3 := by linarith
    have hu_odd : u % 2 = 1 := by
      by_contra hue
      have hu0 : u % 2 = 0 := by omega
      have hu_eq : u = 2 * (u / 2) := by omega
      have h1 : (2 * (u / 2)) ^ 2 + 1 = 2 * v ^ 3 := by rw [← hu_eq]; exact huv
      have h2 : 2 * (2 * (u / 2) ^ 2 - v ^ 3) + 1 = 0 := by linarith
      omega
    obtain ⟨k, rfl⟩ : ∃ k, u = 2 * k + 1 := ⟨u / 2, by omega⟩
    have hkv : (k + 1) ^ 2 + k ^ 2 = v ^ 3 := by linarith
    let z : GaussianInt := ⟨k + 1, -k⟩
    let w : GaussianInt := ⟨k + 1, k⟩
    have hmul : z * w = (⟨v, 0⟩ : GaussianInt) ^ 3 := by
      ext
      · simp [z, w, pow_succ]
        linarith
      · simp [z, w, pow_succ]
        ring
    have hcop : IsCoprime z w := by
      refine gaussianInt_isCoprime_of_norm_odd (c := ⟨2, 0⟩) ?_ ?_ ?_
      · have : z.norm = 2 * (k * k + k) + 1 := by
          simp [z, Zsqrtd.norm]
          ring
        rw [this]
        omega
      · intro d hdz hdw
        have hc : (z + w) - ⟨0, 1⟩ * (z - w) = ⟨2, 0⟩ := by
          ext <;> simp [z, w] <;> ring
        rw [← hc]
        exact dvd_sub (dvd_add hdz hdw) (dvd_mul_of_dvd_right (dvd_sub hdz hdw) _)
      · simp [Zsqrtd.norm]
    obtain ⟨d, hd⟩ := gaussianInt_exists_cube_of_coprime_mul_eq_cube hcop hmul
    rcases d with ⟨a, b⟩
    have hre : k + 1 = a ^ 3 - 3 * a * b ^ 2 := by
      have := congrArg Zsqrtd.re hd
      simp [z, pow_succ] at this
      linarith
    have him : -k = 3 * a ^ 2 * b - b ^ 3 := by
      have := congrArg Zsqrtd.im hd
      simp [z, pow_succ] at this
      linarith
    have hsum : (a - b) * (a ^ 2 + 4 * a * b + b ^ 2) = 1 := by linarith
    have hab_unit : a - b = 1 ∨ a - b = -1 := by
      have hdvd1 : a - b ∣ 1 := ⟨a ^ 2 + 4 * a * b + b ^ 2, hsum.symm⟩
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1)
    rcases hab_unit with hab1 | habm1
    · have ha : a = b + 1 := by omega
      have hb_eq : 6 * b ^ 2 + 6 * b = 0 := by
        rw [ha] at hsum
        linarith
      have hb : b = 0 ∨ b = -1 := by
        have : b * (b + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2 <;> omega
      rcases hb with rfl | rfl
      · have hk : k = 0 := by rw [ha] at hre; norm_num at hre; linarith
        have hv1 : v = 1 := by
          have : v ^ 3 = 1 := by rw [hk] at hkv; norm_num at hkv; linarith
          have : (v - 1) * (v ^ 2 + v + 1) = 0 := by linarith
          have : 0 < v ^ 2 + v + 1 := by nlinarith [sq_nonneg (2 * v + 1)]
          nlinarith
        exact Or.inr (Or.inl (Prod.ext (by omega) (by omega)))
      · have hk : k = -1 := by rw [ha] at hre; norm_num at hre; linarith
        have hv1 : v = 1 := by
          have : v ^ 3 = 1 := by rw [hk] at hkv; norm_num at hkv; linarith
          have : (v - 1) * (v ^ 2 + v + 1) = 0 := by linarith
          have : 0 < v ^ 2 + v + 1 := by nlinarith [sq_nonneg (2 * v + 1)]
          nlinarith
        exact Or.inl (Prod.ext (by omega) (by omega))
    · have ha : a = b - 1 := by omega
      have hquad : 6 * b ^ 2 - 6 * b + 2 = 0 := by
        rw [ha] at hsum
        linarith
      nlinarith [sq_nonneg (2 * b - 1)]

private lemma mordellW_integralPoints :
    integralPoints mordellW = {(2, -2), (2, 2), (5, -11), (5, 11)} := by
  ext ⟨x, y⟩
  simp only [integralPoints, mordellW, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · intro h
    have hq : (y : ℚ) ^ 2 = (x : ℚ) ^ 3 - 4 := by linarith
    have hz : y ^ 2 = x ^ 3 - 4 := by exact_mod_cast hq
    have hsol := mordell_int_solutions hz
    simpa [Prod.mk.injEq] using hsol
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

end OMA.P_mo_50661_R1_H1

theorem OMA.solution : OMA.R_mo_50661_R1.H1 := by
  refine ⟨OMA.P_mo_50661_R1_H1.mordellW, OMA.P_mo_50661_R1_H1.mordellW_isGlobalMinimal, ?_, ?_⟩
  · rw [OMA.P_mo_50661_R1_H1.mordellW_integralPoints]
    rw [Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite _),
      Set.ncard_singleton]
  · rw [OMA.P_mo_50661_R1_H1.mordellW_integralPoints]
    exact Set.toFinite _
