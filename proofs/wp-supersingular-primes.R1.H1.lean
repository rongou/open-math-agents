import OMAReductions.R_wp_supersingular_primes_R1

-- Proof of wp-supersingular-primes.R1.H1
-- Credit: @Oceanswave

/-!
Proves `wp-supersingular-primes.R1.H1`: deduces `A ≠ 0` and `B ≠ 0` from `jInv A B ∉ cmJ`, reduces
to a minimal short Weierstrass model via strong induction and `ZMod p` curve isomorphisms, and lifts
the integer-threshold asymptotic bounds on `piSS` to real `X`.
-/

open OMA.S_wp_supersingular_primes (cmJ jInv IsSupersingular piSS)

private lemma minimal_model (A B : ℤ) (hA : A ≠ 0) :
    ∃ (u : ℕ) (A' B' : ℤ), 0 < u ∧ A = (u : ℤ) ^ 4 * A' ∧ B = (u : ℤ) ^ 6 * B' ∧
      ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A' ∧ (q : ℤ) ^ 6 ∣ B') := by
  induction hn : A.natAbs using Nat.strong_induction_on generalizing A B with
  | h n ih =>
    by_cases hmin : ∀ q : ℕ, q.Prime → ¬ ((q : ℤ) ^ 4 ∣ A ∧ (q : ℤ) ^ 6 ∣ B)
    · exact ⟨1, A, B, Nat.one_pos, by norm_num, by norm_num, hmin⟩
    · have hex : ∃ q : ℕ, q.Prime ∧ (q : ℤ) ^ 4 ∣ A ∧ (q : ℤ) ^ 6 ∣ B := by
        by_contra h
        exact hmin fun q hq hdiv => h ⟨q, hq, hdiv⟩
      obtain ⟨q, hq, ⟨A₁, hA₁⟩, ⟨B₁, hB₁⟩⟩ := hex
      have hA₁_ne : A₁ ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hA₁
        exact hA hA₁
      have hnatAbs : A.natAbs = q ^ 4 * A₁.natAbs := by
        rw [hA₁, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
      have hq4 : 2 ≤ q ^ 4 := by
        calc 2 ≤ q := hq.two_le
          _ = q ^ 1 := (pow_one q).symm
          _ ≤ q ^ 4 := Nat.pow_le_pow_right hq.pos (by omega)
      have hpos1 : 0 < A₁.natAbs := Int.natAbs_pos.mpr hA₁_ne
      have hlt : A₁.natAbs < n := by
        rw [← hn, hnatAbs]
        nlinarith
      obtain ⟨u₁, A', B', hu₁, hA', hB', hmin'⟩ := ih A₁.natAbs hlt A₁ B₁ hA₁_ne rfl
      refine ⟨q * u₁, A', B', Nat.mul_pos hq.pos hu₁, ?_, ?_, hmin'⟩
      · rw [hA₁, hA']
        push_cast
        ring
      · rw [hB₁, hB']
        push_cast
        ring

private lemma isSupersingular_iff_of_scale {A B A' B' : ℤ} {u p : ℕ}
    (hA : A = (u : ℤ) ^ 4 * A') (hB : B = (u : ℤ) ^ 6 * B')
    (hp : p.Prime) (hpu : ¬ p ∣ u) :
    IsSupersingular A B p ↔ IsSupersingular A' B' p := by
  have hcop : Nat.Coprime u p := (hp.coprime_iff_not_dvd.mpr hpu).symm
  let w : (ZMod p)ˣ := ZMod.unitOfCoprime u hcop
  let wi : ZMod p := ((w⁻¹ : (ZMod p)ˣ) : ZMod p)
  have hw_coe : (w : ZMod p) = (u : ZMod p) := ZMod.coe_unitOfCoprime u hcop
  have hw1 : wi * (w : ZMod p) = 1 := Units.inv_mul w
  have hw2 : (w : ZMod p) * wi = 1 := Units.mul_inv w
  have hA_mod : (A : ZMod p) = (w : ZMod p) ^ 4 * (A' : ZMod p) := by
    rw [hA]
    push_cast
    rw [hw_coe]
  have hB_mod : (B : ZMod p) = (w : ZMod p) ^ 6 * (B' : ZMod p) := by
    rw [hB]
    push_cast
    rw [hw_coe]
  have hdvd : (p : ℤ) ∣ 4 * A ^ 3 + 27 * B ^ 2 ↔ (p : ℤ) ∣ 4 * A' ^ 3 + 27 * B' ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hΔ : ((4 * A ^ 3 + 27 * B ^ 2 : ℤ) : ZMod p) =
        (w : ZMod p) ^ 12 * ((4 * A' ^ 3 + 27 * B' ^ 2 : ℤ) : ZMod p) := by
      rw [hA, hB]
      push_cast
      rw [hw_coe]
      ring
    constructor
    · intro h0
      rw [hΔ] at h0
      calc ((4 * A' ^ 3 + 27 * B' ^ 2 : ℤ) : ZMod p)
          = (wi * (w : ZMod p)) ^ 12 * ((4 * A' ^ 3 + 27 * B' ^ 2 : ℤ) : ZMod p) := by
              rw [hw1, one_pow, one_mul]
        _ = wi ^ 12 * ((w : ZMod p) ^ 12 * ((4 * A' ^ 3 + 27 * B' ^ 2 : ℤ) : ZMod p)) := by
              rw [mul_pow, mul_assoc]
        _ = 0 := by rw [h0, mul_zero]
    · intro h0
      rw [hΔ, h0, mul_zero]
  have hcard :
      Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + B} =
      Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + A' * xy.1 + B'} := by
    refine Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, hxy⟩ => ⟨⟨wi ^ 2 * x, wi ^ 3 * y⟩, by
          calc (wi ^ 3 * y) ^ 2
              = wi ^ 6 * y ^ 2 := by ring
            _ = wi ^ 6 * (x ^ 3 + (A : ZMod p) * x + (B : ZMod p)) := by rw [hxy]
            _ = wi ^ 6 * (x ^ 3 + (w : ZMod p) ^ 4 * (A' : ZMod p) * x +
                  (w : ZMod p) ^ 6 * (B' : ZMod p)) := by rw [hA_mod, hB_mod]
            _ = (wi ^ 2 * x) ^ 3 + (wi * (w : ZMod p)) ^ 4 * ((A' : ZMod p) * (wi ^ 2 * x)) +
                  (wi * (w : ZMod p)) ^ 6 * (B' : ZMod p) := by ring
            _ = (wi ^ 2 * x) ^ 3 + (A' : ZMod p) * (wi ^ 2 * x) + (B' : ZMod p) := by
                  rw [hw1, one_pow, one_pow, one_mul, one_mul]⟩
        invFun := fun ⟨⟨x, y⟩, hxy⟩ => ⟨⟨(w : ZMod p) ^ 2 * x, (w : ZMod p) ^ 3 * y⟩, by
          calc ((w : ZMod p) ^ 3 * y) ^ 2
              = (w : ZMod p) ^ 6 * y ^ 2 := by ring
            _ = (w : ZMod p) ^ 6 * (x ^ 3 + (A' : ZMod p) * x + (B' : ZMod p)) := by rw [hxy]
            _ = ((w : ZMod p) ^ 2 * x) ^ 3 +
                  ((w : ZMod p) ^ 4 * (A' : ZMod p)) * ((w : ZMod p) ^ 2 * x) +
                  ((w : ZMod p) ^ 6 * (B' : ZMod p)) := by ring
            _ = ((w : ZMod p) ^ 2 * x) ^ 3 + (A : ZMod p) * ((w : ZMod p) ^ 2 * x) +
                  (B : ZMod p) := by rw [← hA_mod, ← hB_mod]⟩
        left_inv := by
          rintro ⟨⟨x, y⟩, _⟩
          apply Subtype.ext
          apply Prod.ext
          · calc (w : ZMod p) ^ 2 * (wi ^ 2 * x) = ((w : ZMod p) * wi) ^ 2 * x := by ring
              _ = x := by rw [hw2, one_pow, one_mul]
          · calc (w : ZMod p) ^ 3 * (wi ^ 3 * y) = ((w : ZMod p) * wi) ^ 3 * y := by ring
              _ = y := by rw [hw2, one_pow, one_mul]
        right_inv := by
          rintro ⟨⟨x, y⟩, _⟩
          apply Subtype.ext
          apply Prod.ext
          · calc wi ^ 2 * ((w : ZMod p) ^ 2 * x) = (wi * (w : ZMod p)) ^ 2 * x := by ring
              _ = x := by rw [hw1, one_pow, one_mul]
          · calc wi ^ 3 * ((w : ZMod p) ^ 3 * y) = (wi * (w : ZMod p)) ^ 3 * y := by ring
              _ = y := by rw [hw1, one_pow, one_mul] }
  unfold IsSupersingular
  rw [hdvd, hcard]

private lemma eventually_le_sqrt_div_log (M : ℝ) :
    ∀ᶠ X : ℝ in Filter.atTop, M ≤ Real.sqrt X / Real.log X := by
  have hM_pos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  have hc : 0 < (max M 1)⁻¹ := inv_pos.mpr hM_pos
  have hlo : ∀ᶠ X : ℝ in Filter.atTop, ‖Real.log X‖ ≤ (max M 1)⁻¹ * ‖X ^ (1 / 2 : ℝ)‖ :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).def hc
  filter_upwards [hlo, Filter.eventually_gt_atTop (1 : ℝ)] with X hXlo hX1
  have hlog : 0 < Real.log X := Real.log_pos hX1
  rw [Real.norm_of_nonneg hlog.le, ← Real.sqrt_eq_rpow,
    Real.norm_of_nonneg (Real.sqrt_nonneg X)] at hXlo
  have hmul : max M 1 * Real.log X ≤ Real.sqrt X := by
    calc max M 1 * Real.log X
        ≤ max M 1 * ((max M 1)⁻¹ * Real.sqrt X) := mul_le_mul_of_nonneg_left hXlo hM_pos.le
      _ = Real.sqrt X := by rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]
  exact (le_div_iff₀ hlog).mpr
    (le_trans (mul_le_mul_of_nonneg_right (le_max_left M 1) hlog.le) hmul)

theorem OMA.solution : OMA.R_wp_supersingular_primes_R1.H1 := by
  intro hmin A B hΔ hcm
  have hA_ne : A ≠ 0 := by
    intro h0
    apply hcm
    have hj : jInv A B = 0 := by
      unfold jInv
      rw [h0]
      norm_num
    rw [hj]
    exact Or.inl rfl
  have hB_ne : B ≠ 0 := by
    intro h0
    apply hcm
    have hA_q : (4 : ℚ) * (A : ℚ) ^ 3 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 3 (Int.cast_ne_zero.mpr hA_ne))
    have hj : jInv A B = 1728 := by
      unfold jInv
      rw [h0, Int.cast_zero, zero_pow (by norm_num), mul_zero, add_zero,
        mul_div_cancel_right₀ _ hA_q]
    rw [hj]
    exact Or.inr (Or.inl rfl)
  obtain ⟨u, A', B', hu, hA_eq, hB_eq, hminimal⟩ := minimal_model A B hA_ne
  have hA'_ne : A' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hA_eq
    exact hA_ne hA_eq
  have hB'_ne : B' ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hB_eq
    exact hB_ne hB_eq
  have hΔ_eq : 4 * A ^ 3 + 27 * B ^ 2 = (u : ℤ) ^ 12 * (4 * A' ^ 3 + 27 * B' ^ 2) := by
    rw [hA_eq, hB_eq]
    ring
  have hΔ' : 4 * A' ^ 3 + 27 * B' ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hΔ_eq
    exact hΔ hΔ_eq
  have hj_eq : jInv A B = jInv A' B' := by
    unfold jInv
    have hu12 : ((u : ℚ) ^ 12) ≠ 0 := pow_ne_zero 12 (Nat.cast_ne_zero.mpr hu.ne')
    have hnum : 1728 * (4 * (A : ℚ) ^ 3) = (u : ℚ) ^ 12 * (1728 * (4 * (A' : ℚ) ^ 3)) := by
      rw [hA_eq]; push_cast; ring
    have hden : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 =
        (u : ℚ) ^ 12 * (4 * (A' : ℚ) ^ 3 + 27 * (B' : ℚ) ^ 2) := by
      rw [hA_eq, hB_eq]; push_cast; ring
    rw [hnum, hden, mul_div_mul_left _ _ hu12]
  have hcm' : jInv A' B' ∉ cmJ := by
    rw [← hj_eq]
    exact hcm
  obtain ⟨c₁, c₂, hc₁, hN_ev⟩ := hmin A' B' hA'_ne hB'_ne hΔ' hcm' hminimal
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hN_ev
  have hc₂_pos : 0 < c₂ := by
    have hM := hN₀ (max N₀ 2) (le_max_left _ _)
    have h2 : (2 : ℝ) ≤ (max N₀ 2 : ℕ) := by exact_mod_cast le_max_right N₀ 2
    have hlog : 0 < Real.log ((max N₀ 2 : ℕ) : ℝ) := Real.log_pos (by linarith)
    have hsq : 0 < Real.sqrt ((max N₀ 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by linarith)
    have hq : 0 < Real.sqrt ((max N₀ 2 : ℕ) : ℝ) / Real.log ((max N₀ 2 : ℕ) : ℝ) :=
      div_pos hsq hlog
    have hle : c₁ * (Real.sqrt ((max N₀ 2 : ℕ) : ℝ) / Real.log ((max N₀ 2 : ℕ) : ℝ)) ≤
        c₂ * (Real.sqrt ((max N₀ 2 : ℕ) : ℝ) / Real.log ((max N₀ 2 : ℕ) : ℝ)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      exact le_trans hM.1 hM.2
    have hc12 : c₁ ≤ c₂ := le_of_mul_le_mul_right hle hq
    linarith
  have hfin : ∀ (C D : ℤ) (X : ℝ),
      ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular C D p}).Finite := by
    intro C D X
    refine (Set.finite_le_nat ⌊max X 0⌋₊).subset ?_
    intro p hp
    exact Nat.le_floor (le_trans hp.1 (le_max_left X 0))
  have hpi_le : ∀ X : ℝ, piSS A B X ≤ piSS A' B' X := by
    intro X
    unfold piSS
    change Nat.card ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A B p} : Set ℕ) ≤
      Nat.card ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A' B' p} : Set ℕ)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    refine Set.ncard_le_ncard ?_ (hfin A' B' X)
    rintro p ⟨hpX, hss⟩
    have hpu : ¬ p ∣ u := by
      intro hd
      apply hss.2.2.1
      rw [hΔ_eq]
      rcases hd with ⟨k, hk⟩
      have hdZ : (p : ℤ) ∣ (u : ℤ) := ⟨(k : ℤ), by exact_mod_cast hk⟩
      exact dvd_mul_of_dvd_left (dvd_pow hdZ (by norm_num)) _
    exact ⟨hpX, (isSupersingular_iff_of_scale hA_eq hB_eq hss.1 hpu).mp hss⟩
  have hpi_ge : ∀ X : ℝ, piSS A' B' X ≤ piSS A B X + (u + 1) := by
    intro X
    unfold piSS
    change Nat.card ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A' B' p} : Set ℕ) ≤
      Nat.card ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A B p} : Set ℕ) + (u + 1)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    have hsub : {p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A' B' p} ⊆
        {p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A B p} ∪ (Finset.range (u + 1) : Set ℕ) := by
      rintro p ⟨hpX, hss'⟩
      by_cases hpu : p ∣ u
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_of_dvd hu hpu))))
      · exact Or.inl ⟨hpX, (isSupersingular_iff_of_scale hA_eq hB_eq hss'.1 hpu).mpr hss'⟩
    calc ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A' B' p}).ncard
        ≤ ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A B p} ∪
            (Finset.range (u + 1) : Set ℕ)).ncard :=
          Set.ncard_le_ncard hsub ((hfin A B X).union (Finset.finite_toSet _))
      _ ≤ ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A B p}).ncard +
            ((Finset.range (u + 1) : Set ℕ)).ncard := Set.ncard_union_le _ _
      _ = ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A B p}).ncard + (u + 1) := by
          rw [Set.ncard_coe_finset, Finset.card_range]
  have hpi_floor : ∀ X : ℝ, 0 ≤ X → piSS A' B' X = piSS A' B' (⌊X⌋₊ : ℝ) := by
    intro X hX0
    unfold piSS
    change Nat.card ({p : ℕ | (p : ℝ) ≤ X ∧ IsSupersingular A' B' p} : Set ℕ) =
      Nat.card ({p : ℕ | (p : ℝ) ≤ (⌊X⌋₊ : ℝ) ∧ IsSupersingular A' B' p} : Set ℕ)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    congr 1
    ext p
    constructor
    · rintro ⟨hpX, hss⟩
      exact ⟨by exact_mod_cast (Nat.le_floor_iff hX0).mpr hpX, hss⟩
    · rintro ⟨hpN, hss⟩
      have hpN' : p ≤ ⌊X⌋₊ := by exact_mod_cast hpN
      exact ⟨(Nat.le_floor_iff hX0).mp hpN', hss⟩
  refine ⟨c₁ / 4, 2 * c₂, by linarith, ?_⟩
  have hbig := eventually_le_sqrt_div_log (((u + 1 : ℕ) : ℝ) / (c₁ / 4))
  filter_upwards [hbig, Filter.eventually_ge_atTop (max (N₀ : ℝ) 4)] with X hXbig hXge
  have hX4 : (4 : ℝ) ≤ X := le_trans (le_max_right _ _) hXge
  have hXN0 : (N₀ : ℝ) ≤ X := le_trans (le_max_left _ _) hXge
  let N : ℕ := ⌊X⌋₊
  have hN_ge4 : 4 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hN_geN0 : N₀ ≤ N := Nat.le_floor hXN0
  have hN_leX : (N : ℝ) ≤ X := Nat.floor_le (by linarith)
  have hX_ltN1 : X < (N : ℝ) + 1 := Nat.lt_floor_add_one X
  have hN_real4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge4
  have hX_le2N : X ≤ 2 * (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogN_le : Real.log (N : ℝ) ≤ Real.log X := Real.log_le_log (by linarith) hN_leX
  have hlogX_le : Real.log X ≤ 2 * Real.log (N : ℝ) := by
    calc Real.log X
        ≤ Real.log (2 * (N : ℝ)) := Real.log_le_log (by linarith) hX_le2N
      _ = Real.log 2 + Real.log (N : ℝ) := Real.log_mul (by norm_num) (by linarith)
      _ ≤ Real.log (N : ℝ) + Real.log (N : ℝ) := by
            linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ N)]
      _ = 2 * Real.log (N : ℝ) := by ring
  have hsqX_le : Real.sqrt X ≤ 2 * Real.sqrt (N : ℝ) := by
    calc Real.sqrt X
        ≤ Real.sqrt (2 ^ 2 * (N : ℝ)) := Real.sqrt_le_sqrt (by linarith)
      _ = Real.sqrt (2 ^ 2) * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) (N : ℝ)
      _ = 2 * Real.sqrt (N : ℝ) := by rw [Real.sqrt_sq (by norm_num)]
  have hsqN_le : Real.sqrt (N : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hN_leX
  have hN_bds := hN₀ N hN_geN0
  have hfloor : piSS A' B' X = piSS A' B' (N : ℝ) := hpi_floor X (by linarith)
  have hle_real : (piSS A B X : ℝ) ≤ (piSS A' B' (N : ℝ) : ℝ) := by
    rw [← hfloor]
    exact_mod_cast hpi_le X
  have hge_real : (piSS A' B' (N : ℝ) : ℝ) ≤ (piSS A B X : ℝ) + ((u + 1 : ℕ) : ℝ) := by
    rw [← hfloor]
    exact_mod_cast hpi_ge X
  have hu_le : ((u + 1 : ℕ) : ℝ) ≤ (c₁ / 4) * Real.sqrt X / Real.log X := by
    have hmul : ((u + 1 : ℕ) : ℝ) ≤ (c₁ / 4) * (Real.sqrt X / Real.log X) := by
      have h1 := mul_le_mul_of_nonneg_left hXbig (show (0 : ℝ) ≤ c₁ / 4 by linarith)
      rwa [mul_div_cancel₀ _ (show (c₁ / 4) ≠ 0 by linarith)] at h1
    rwa [← mul_div_assoc] at hmul
  constructor
  · have hhalf : (c₁ / 2) * Real.sqrt X / Real.log X ≤ c₁ * Real.sqrt (N : ℝ) / Real.log (N : ℝ) := by
      calc (c₁ / 2) * Real.sqrt X / Real.log X
          ≤ (c₁ / 2) * (2 * Real.sqrt (N : ℝ)) / Real.log X :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsqX_le (by linarith)) hlogX_pos.le
        _ = c₁ * Real.sqrt (N : ℝ) / Real.log X := by ring
        _ ≤ c₁ * Real.sqrt (N : ℝ) / Real.log (N : ℝ) :=
            div_le_div_of_nonneg_left (mul_nonneg hc₁.le (Real.sqrt_nonneg _)) hlogN_pos hlogN_le
    have hsplit : (c₁ / 4) * Real.sqrt X / Real.log X + (c₁ / 4) * Real.sqrt X / Real.log X =
        (c₁ / 2) * Real.sqrt X / Real.log X := by ring
    linarith [hN_bds.1]
  · calc (piSS A B X : ℝ)
        ≤ (piSS A' B' (N : ℝ) : ℝ) := hle_real
      _ ≤ c₂ * Real.sqrt (N : ℝ) / Real.log (N : ℝ) := hN_bds.2
      _ ≤ c₂ * Real.sqrt X / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqN_le hc₂_pos.le) hlogN_pos.le
      _ = (2 * c₂) * Real.sqrt X / (2 * Real.log (N : ℝ)) := by
          rw [mul_assoc 2 c₂, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
      _ ≤ (2 * c₂) * Real.sqrt X / Real.log X :=
          div_le_div_of_nonneg_left
            (mul_nonneg (by linarith) (Real.sqrt_nonneg _)) hlogX_pos hlogX_le
