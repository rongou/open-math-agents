import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R3_H1_R2_H1_R2.H2 := by
  intro N M q hM hNM hq hb c
  classical
  let A : Fin q → Finset ℕ := fun j => (Finset.Icc 1 N).filter fun x => c x = j
  let W : Fin q → Finset (ℕ × ℕ) := fun j =>
    (A j ×ˢ Finset.Icc 1 N).filter fun p => p.1 + p.2 ∈ A j ∧ p.1 + 2 * p.2 ∈ A j
  let S : Finset (ℕ × ℕ) := Finset.range (N / 2 + 1) ×ˢ Finset.Icc 1 (N / (2 * M))
  let witness : ℕ × ℕ → ℕ × ℕ := fun p =>
    let b : ℕ → Fin q := fun i => c (p.1 + i * p.2)
    let h := hb b
    (h.choose, h.choose_spec.choose)
  have hw_spec : ∀ p : ℕ × ℕ,
      let a := (witness p).1
      let d := (witness p).2
      1 ≤ a ∧ 0 < d ∧ a + 2 * d ≤ M ∧
        c (p.1 + a * p.2) = c (p.1 + (a + d) * p.2) ∧
        c (p.1 + a * p.2) = c (p.1 + (a + 2 * d) * p.2) := by
    intro p
    exact (hb (fun i => c (p.1 + i * p.2))).choose_spec.choose_spec
  let f : ℕ × ℕ → (Σ j : Fin q, ℕ × ℕ) × (ℕ × ℕ) := fun p =>
    let a := (witness p).1
    let d := (witness p).2
    (⟨c (p.1 + a * p.2), (p.1 + a * p.2, d * p.2)⟩, (a, d))
  have hS_le : S.card ≤ ((Finset.univ.sigma W) ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro p hp
      rcases Finset.mem_product.mp hp with ⟨hx, hs⟩
      rw [Finset.mem_range] at hx
      rw [Finset.mem_Icc] at hs
      have hx_le : p.1 ≤ N / 2 := Nat.lt_succ_iff.mp hx
      have hM_mul : M * p.2 ≤ N / 2 := (Nat.le_div_iff_mul_le zero_lt_two).mpr <| by
        calc
          M * p.2 * 2 = 2 * M * p.2 := by ring
          _ ≤ 2 * M * (N / (2 * M)) := Nat.mul_le_mul_left _ hs.2
          _ ≤ N := Nat.mul_div_le N (2 * M)
      have h_ub : p.1 + M * p.2 ≤ N := by omega
      obtain ⟨ha, hd, had, hcol1, hcol2⟩ := hw_spec p
      set a := (witness p).1
      set d := (witness p).2
      set j := c (p.1 + a * p.2)
      have haM : a ≤ M := by omega
      have hdM : d ≤ M := by omega
      have hu1 : 1 ≤ p.1 + a * p.2 := by
        have : 1 ≤ a * p.2 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
        omega
      have hu2 : p.1 + a * p.2 ≤ N := by
        have : a * p.2 ≤ M * p.2 := Nat.mul_le_mul_right p.2 haM
        omega
      have hv1 : 1 ≤ d * p.2 := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hd.ne' (by omega))
      have hv2 : d * p.2 ≤ N := by
        have : d * p.2 ≤ M * p.2 := Nat.mul_le_mul_right p.2 hdM
        omega
      have huv2 : p.1 + a * p.2 + d * p.2 ≤ N := by
        have : (a + d) * p.2 ≤ M * p.2 := Nat.mul_le_mul_right p.2 (by omega)
        calc
          p.1 + a * p.2 + d * p.2 = p.1 + (a + d) * p.2 := by ring
          _ ≤ p.1 + M * p.2 := by omega
          _ ≤ N := h_ub
      have hu2v2 : p.1 + a * p.2 + 2 * (d * p.2) ≤ N := by
        have : (a + 2 * d) * p.2 ≤ M * p.2 := Nat.mul_le_mul_right p.2 had
        calc
          p.1 + a * p.2 + 2 * (d * p.2) = p.1 + (a + 2 * d) * p.2 := by ring
          _ ≤ p.1 + M * p.2 := by omega
          _ ≤ N := h_ub
      have huA : p.1 + a * p.2 ∈ A j := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu1, hu2⟩, rfl⟩
      have huvA : p.1 + a * p.2 + d * p.2 ∈ A j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, huv2⟩, ?_⟩
        calc
          c (p.1 + a * p.2 + d * p.2) = c (p.1 + (a + d) * p.2) := by ring_nf
          _ = j := hcol1.symm
      have hu2vA : p.1 + a * p.2 + 2 * (d * p.2) ∈ A j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hu2v2⟩, ?_⟩
        calc
          c (p.1 + a * p.2 + 2 * (d * p.2)) = c (p.1 + (a + 2 * d) * p.2) := by ring_nf
          _ = j := hcol2.symm
      refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, haM⟩, Finset.mem_Icc.mpr ⟨hd, hdM⟩⟩⟩
      refine Finset.mem_sigma.mpr ⟨Finset.mem_univ j, ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨huA, Finset.mem_Icc.mpr ⟨hv1, hv2⟩⟩, huvA, hu2vA⟩
    · intro p₁ _ p₂ _ hfp
      have h_ad := congrArg Prod.snd hfp
      have ha_eq : (witness p₁).1 = (witness p₂).1 := congrArg Prod.fst h_ad
      have hd_eq : (witness p₁).2 = (witness p₂).2 := congrArg Prod.snd h_ad
      have h_uv := congrArg (fun x => x.1.2) hfp
      have hu_eq : p₁.1 + (witness p₁).1 * p₁.2 = p₂.1 + (witness p₂).1 * p₂.2 := congrArg Prod.fst h_uv
      have hv_eq : (witness p₁).2 * p₁.2 = (witness p₂).2 * p₂.2 := congrArg Prod.snd h_uv
      have hd₁ : 0 < (witness p₁).2 := (hw_spec p₁).2.1
      have hs_eq : p₁.2 = p₂.2 := by
        rw [← hd_eq] at hv_eq
        exact Nat.eq_of_mul_eq_mul_left hd₁ hv_eq
      have hx_eq : p₁.1 = p₂.1 := by
        rw [← ha_eq, ← hs_eq] at hu_eq
        omega
      exact Prod.ext hx_eq hs_eq
  have hS_lower : N ^ 2 ≤ 8 * M * S.card := by
    have hk_ge2 : 2 ≤ N / (2 * M) := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have h_div_lt : N < (N / (2 * M) + 1) * (2 * M) := by
      have hdm := Nat.div_add_mod N (2 * M)
      have hmod := Nat.mod_lt N (by omega : 0 < 2 * M)
      nlinarith
    have hk_ub : N ≤ 4 * M * (N / (2 * M)) := by nlinarith
    have hhalf : N ≤ 2 * (N / 2 + 1) := by omega
    have hS_card : S.card = (N / 2 + 1) * (N / (2 * M)) := by
      simp [S, Finset.card_product, Finset.card_range, Nat.card_Icc]
    rw [hS_card]
    nlinarith
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j => (W j).card) Finset.univ_nonempty
  have h_sum_le : ∑ j : Fin q, (W j).card ≤ q * (W j₀).card := by
    calc
      ∑ j : Fin q, (W j).card ≤ ∑ _j : Fin q, (W j₀).card :=
        Finset.sum_le_sum fun j _ => hj₀ j (Finset.mem_univ j)
      _ = q * (W j₀).card := by simp
  have hprod_card : ((Finset.univ.sigma W) ×ˢ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M)).card =
      (∑ j : Fin q, (W j).card) * (M * M) := by
    simp [Finset.card_product, Finset.card_sigma, Nat.card_Icc]
  have hN2_le : N ^ 2 ≤ 8 * q * M ^ 3 * (W j₀).card := by
    have h1 : S.card ≤ q * (W j₀).card * (M * M) := by
      calc
        S.card ≤ (∑ j : Fin q, (W j).card) * (M * M) := hprod_card ▸ hS_le
        _ ≤ q * (W j₀).card * (M * M) := Nat.mul_le_mul_right (M * M) h_sum_le
    calc
      N ^ 2 ≤ 8 * M * S.card := hS_lower
      _ ≤ 8 * M * (q * (W j₀).card * (M * M)) := Nat.mul_le_mul_left (8 * M) h1
      _ = 8 * q * M ^ 3 * (W j₀).card := by ring
  refine ⟨j₀, ?_⟩
  have h_real : (N : ℝ) ^ 2 ≤ 16 * (q : ℝ) * (M : ℝ) ^ 3 * ((W j₀).card : ℝ) := by
    have h_nat : N ^ 2 ≤ 16 * q * M ^ 3 * (W j₀).card := by
      have h_double : 8 * q * M ^ 3 * (W j₀).card ≤ 16 * q * M ^ 3 * (W j₀).card := by
        rw [show 16 * q * M ^ 3 * (W j₀).card = 2 * (8 * q * M ^ 3 * (W j₀).card) by ring]
        exact Nat.le_mul_of_pos_left _ zero_lt_two
      exact hN2_le.trans h_double
    exact_mod_cast h_nat
  have hden_pos : (0 : ℝ) < 16 * (q : ℝ) * (M : ℝ) ^ 3 := by positivity
  exact (div_le_iff₀ hden_pos).mpr (by linarith)
