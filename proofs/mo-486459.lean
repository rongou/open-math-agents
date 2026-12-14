import OMAStatements.S_mo_486459

section
open Finset

private lemma holder_three {q₁ q₂ q₃ : ℝ} (hq₁ : 1 < q₁) (hq₂ : 1 < q₂) (hq₃ : 1 < q₃)
    (hsum : 1 / q₁ + 1 / q₂ + 1 / q₃ = 1) (T : Finset ℤ) (f g h : ℤ → ℝ)
    (hf : ∀ m ∈ T, 0 ≤ f m) (hg : ∀ m ∈ T, 0 ≤ g m) (hh : ∀ m ∈ T, 0 ≤ h m) :
    ∑ m ∈ T, f m * g m * h m ≤
      (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) *
      (∑ m ∈ T, g m ^ q₂) ^ (1 / q₂) *
      (∑ m ∈ T, h m ^ q₃) ^ (1 / q₃) := by
  have hq₁_pos : 0 < q₁ := by linarith
  have hq₂_pos : 0 < q₂ := by linarith
  have hq₃_pos : 0 < q₃ := by linarith
  set r : ℝ := (1 - 1 / q₁)⁻¹
  have h1_sub_pos : 0 < 1 - 1 / q₁ := by
    have : 1 / q₁ < 1 := by rw [div_lt_one hq₁_pos]; exact hq₁
    linarith
  have hr_pos : 0 < r := inv_pos.mpr h1_sub_pos
  have hconj1 : q₁.HolderConjugate r := by
    rw [Real.holderConjugate_iff]
    refine ⟨hq₁, ?_⟩
    simp only [r, one_div, inv_inv]
    ring
  have h1r : 1 / r = 1 / q₂ + 1 / q₃ := by
    have : 1 / r = 1 - 1 / q₁ := by simp [r]
    linarith
  have hq₂_gt_r : r < q₂ := by
    have hlt : 1 / q₂ < 1 / r := by
      have : 0 < 1 / q₃ := one_div_pos.mpr hq₃_pos
      linarith
    rw [one_div_lt_one_div hq₂_pos hr_pos] at hlt
    exact hlt
  have hconj2 : (q₂ / r).HolderConjugate (q₃ / r) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hr_pos).mpr hq₂_gt_r, ?_⟩
    have hr_ne : r ≠ 0 := hr_pos.ne'
    calc (q₂ / r)⁻¹ + (q₃ / r)⁻¹
        = r * (1 / q₂ + 1 / q₃) := by field_simp
      _ = r * (1 / r) := by rw [h1r]
      _ = 1 := by field_simp
  have hstep1 : ∑ m ∈ T, f m * (g m * h m) ≤
      (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) * (∑ m ∈ T, (g m * h m) ^ r) ^ (1 / r) := by
    have h0 := Real.inner_le_Lp_mul_Lq T f (fun m => g m * h m) hconj1
    have hfa : ∑ m ∈ T, |f m| ^ q₁ = ∑ m ∈ T, f m ^ q₁ :=
      Finset.sum_congr rfl fun m hm => by rw [abs_of_nonneg (hf m hm)]
    have hgha : ∑ m ∈ T, |g m * h m| ^ r = ∑ m ∈ T, (g m * h m) ^ r :=
      Finset.sum_congr rfl fun m hm => by rw [abs_of_nonneg (mul_nonneg (hg m hm) (hh m hm))]
    rw [hfa, hgha] at h0
    simpa [one_div] using h0
  have hstep1' : ∑ m ∈ T, f m * g m * h m ≤
      (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) * (∑ m ∈ T, g m ^ r * h m ^ r) ^ (1 / r) := by
    have heq1 : ∑ m ∈ T, f m * g m * h m = ∑ m ∈ T, f m * (g m * h m) := by
      refine Finset.sum_congr rfl fun m _ => by ring
    have heq2 : ∑ m ∈ T, (g m * h m) ^ r = ∑ m ∈ T, g m ^ r * h m ^ r := by
      refine Finset.sum_congr rfl fun m hm => Real.mul_rpow (hg m hm) (hh m hm)
    rw [heq1, ← heq2]
    exact hstep1
  have hstep2 : ∑ m ∈ T, g m ^ r * h m ^ r ≤
      (∑ m ∈ T, (g m ^ r) ^ (q₂ / r)) ^ (1 / (q₂ / r)) *
      (∑ m ∈ T, (h m ^ r) ^ (q₃ / r)) ^ (1 / (q₃ / r)) := by
    have h0 := Real.inner_le_Lp_mul_Lq T (fun m => g m ^ r) (fun m => h m ^ r) hconj2
    have hga : ∑ m ∈ T, |g m ^ r| ^ (q₂ / r) = ∑ m ∈ T, (g m ^ r) ^ (q₂ / r) :=
      Finset.sum_congr rfl fun m hm => by rw [abs_of_nonneg (Real.rpow_nonneg (hg m hm) _)]
    have hha : ∑ m ∈ T, |h m ^ r| ^ (q₃ / r) = ∑ m ∈ T, (h m ^ r) ^ (q₃ / r) :=
      Finset.sum_congr rfl fun m hm => by rw [abs_of_nonneg (Real.rpow_nonneg (hh m hm) _)]
    rw [hga, hha] at h0
    simpa [one_div] using h0
  have hg_pow : ∑ m ∈ T, (g m ^ r) ^ (q₂ / r) = ∑ m ∈ T, g m ^ q₂ := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Real.rpow_mul (hg m hm), mul_div_cancel₀ q₂ hr_pos.ne']
  have hh_pow : ∑ m ∈ T, (h m ^ r) ^ (q₃ / r) = ∑ m ∈ T, h m ^ q₃ := by
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [← Real.rpow_mul (hh m hm), mul_div_cancel₀ q₃ hr_pos.ne']
  rw [hg_pow, hh_pow] at hstep2
  have hsum_g_nn : 0 ≤ ∑ m ∈ T, g m ^ q₂ :=
    Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hg m hm) _
  have hsum_h_nn : 0 ≤ ∑ m ∈ T, h m ^ q₃ :=
    Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hh m hm) _
  have hsum_gh_nn : 0 ≤ ∑ m ∈ T, g m ^ r * h m ^ r :=
    Finset.sum_nonneg fun m hm => mul_nonneg (Real.rpow_nonneg (hg m hm) _) (Real.rpow_nonneg (hh m hm) _)
  have hstep2_rpow : (∑ m ∈ T, g m ^ r * h m ^ r) ^ (1 / r) ≤
      (∑ m ∈ T, g m ^ q₂) ^ (1 / q₂) * (∑ m ∈ T, h m ^ q₃) ^ (1 / q₃) := by
    calc (∑ m ∈ T, g m ^ r * h m ^ r) ^ (1 / r)
        ≤ ((∑ m ∈ T, g m ^ q₂) ^ (1 / (q₂ / r)) *
           (∑ m ∈ T, h m ^ q₃) ^ (1 / (q₃ / r))) ^ (1 / r) :=
          Real.rpow_le_rpow hsum_gh_nn hstep2 (one_div_nonneg.mpr hr_pos.le)
      _ = ((∑ m ∈ T, g m ^ q₂) ^ (1 / (q₂ / r))) ^ (1 / r) *
          ((∑ m ∈ T, h m ^ q₃) ^ (1 / (q₃ / r))) ^ (1 / r) :=
          Real.mul_rpow (Real.rpow_nonneg hsum_g_nn _) (Real.rpow_nonneg hsum_h_nn _)
      _ = (∑ m ∈ T, g m ^ q₂) ^ (1 / q₂) * (∑ m ∈ T, h m ^ q₃) ^ (1 / q₃) := by
          rw [← Real.rpow_mul hsum_g_nn, ← Real.rpow_mul hsum_h_nn]
          have h1 : 1 / (q₂ / r) * (1 / r) = 1 / q₂ := by field_simp
          have h2 : 1 / (q₃ / r) * (1 / r) = 1 / q₃ := by field_simp
          rw [h1, h2]
  have hsum_f_nn : 0 ≤ (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hf m hm) _) _
  calc ∑ m ∈ T, f m * g m * h m
      ≤ (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) * (∑ m ∈ T, g m ^ r * h m ^ r) ^ (1 / r) := hstep1'
    _ ≤ (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) *
        ((∑ m ∈ T, g m ^ q₂) ^ (1 / q₂) * (∑ m ∈ T, h m ^ q₃) ^ (1 / q₃)) :=
        mul_le_mul_of_nonneg_left hstep2_rpow hsum_f_nn
    _ = (∑ m ∈ T, f m ^ q₁) ^ (1 / q₁) *
        (∑ m ∈ T, g m ^ q₂) ^ (1 / q₂) * (∑ m ∈ T, h m ^ q₃) ^ (1 / q₃) := by ring

private lemma geom_sum_le_inv {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ k ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ := by
  set x : ℝ := (2 : ℝ) ^ (-ε)
  have hx_pos : 0 < x := Real.rpow_pos_of_pos (by norm_num) (-ε)
  have hx_lt_one : x < 1 := by
    simpa [x] using Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.mpr hε)
  have h1_sub_pos : 0 < 1 - x := by linarith
  have hgs : ∑ k ∈ Finset.range N, x ^ k = (1 - x ^ N) / (1 - x) := by
    have hne : x ≠ 1 := hx_lt_one.ne
    rw [geom_sum_eq hne]
    field_simp
    ring
  rw [hgs, inv_eq_one_div]
  have hpow_nn : 0 ≤ x ^ N := pow_nonneg hx_pos.le N
  exact div_le_div_of_nonneg_right (by linarith) h1_sub_pos.le

theorem OMA.solution : type_of% @OMA.S_mo_486459.main := by
  intro ε q₁ q₂ q₃ hε hq₁ hq₂ hq₃ hsum S a b c ha hb hc
  by_cases hS : S.Nonempty
  · set M := S.max' hS
    set m₀ := S.min' hS
    set N : ℕ := (M - m₀).toNat + 1
    have hbound : ∀ l ∈ S, ∀ m ∈ S, l ≤ m → (m - l).toNat < N := by
      intro l hl m hm _
      have h1 : m ≤ M := Finset.le_max' S m hm
      have h2 : m₀ ≤ l := Finset.min'_le S l hl
      have h3 : m - l ≤ M - m₀ := by omega
      have h4 : (m - l).toNat ≤ (M - m₀).toNat := Int.toNat_le_toNat h3
      omega
    have hlhs :
        ∑ m ∈ S, (∑ l ∈ S.filter (· ≤ m), (2 : ℝ) ^ (ε * ((l - m : ℤ) : ℝ)) * a l) * b m * c m =
        ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ k *
          ∑ m ∈ S.filter (fun m => m - (k : ℤ) ∈ S), a (m - (k : ℤ)) * b m * c m := by
      have h1 :
          ∑ m ∈ S, (∑ l ∈ S.filter (· ≤ m), (2 : ℝ) ^ (ε * ((l - m : ℤ) : ℝ)) * a l) * b m * c m =
          ∑ m ∈ S, ∑ l ∈ S.filter (· ≤ m),
            (2 : ℝ) ^ (ε * ((l - m : ℤ) : ℝ)) * (a l * b m * c m) := by
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by ring
      rw [h1]
      have h2 :
          ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ k *
            ∑ m ∈ S.filter (fun m => m - (k : ℤ) ∈ S), a (m - (k : ℤ)) * b m * c m =
          ∑ k ∈ Finset.range N, ∑ m ∈ S.filter (fun m => m - (k : ℤ) ∈ S),
            ((2 : ℝ) ^ (-ε)) ^ k * (a (m - (k : ℤ)) * b m * c m) := by
        refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
      rw [h2, Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_nbij'
        (fun p => ⟨(p.1 - p.2).toNat, p.1⟩)
        (fun p => ⟨p.2, p.2 - (p.1 : ℤ)⟩) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp ⊢
        refine ⟨hbound p.2 hp.2.1 p.1 hp.1 hp.2.2, hp.1, ?_⟩
        have hsub : p.1 - ((p.1 - p.2).toNat : ℤ) = p.2 := by omega
        rw [hsub]
        exact hp.2.1
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨hp.2.1, hp.2.2, by omega⟩
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        ext
        · rfl
        · simp only [heq_eq_eq]
          omega
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        ext
        · simp only [sub_sub_cancel, Int.toNat_natCast]
        · rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_filter] at hp
        have hsub : p.1 - ((p.1 - p.2).toNat : ℤ) = p.2 := by omega
        rw [hsub]
        congr 1
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        have hcast : (((p.2 - p.1 : ℤ) : ℝ)) = -(((p.1 - p.2).toNat : ℕ) : ℝ) := by
          have : (p.2 - p.1 : ℤ) = -((p.1 - p.2).toNat : ℤ) := by omega
          exact_mod_cast this
        rw [hcast]
        ring
    rw [hlhs]
    set P : ℝ :=
      (∑ l ∈ S, a l ^ q₁) ^ (1 / q₁) *
      (∑ m ∈ S, b m ^ q₂) ^ (1 / q₂) *
      (∑ m ∈ S, c m ^ q₃) ^ (1 / q₃)
    have hP_nn : 0 ≤ P := by
      refine mul_nonneg (mul_nonneg ?_ ?_) ?_
      · exact Real.rpow_nonneg (Finset.sum_nonneg fun l hl => Real.rpow_nonneg (ha l hl) _) _
      · exact Real.rpow_nonneg (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hb m hm) _) _
      · exact Real.rpow_nonneg (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hc m hm) _) _
    have hterm : ∀ k ∈ Finset.range N,
        ∑ m ∈ S.filter (fun m => m - (k : ℤ) ∈ S), a (m - (k : ℤ)) * b m * c m ≤ P := by
      intro k _
      set T := S.filter (fun m => m - (k : ℤ) ∈ S)
      have hT_sub : T ⊆ S := Finset.filter_subset _ S
      have h1 := holder_three hq₁ hq₂ hq₃ hsum T (fun m => a (m - (k : ℤ))) b c
        (fun m hm => ha _ (Finset.mem_filter.mp hm).2)
        (fun m hm => hb m (hT_sub hm))
        (fun m hm => hc m (hT_sub hm))
      have ha_le : ∑ m ∈ T, a (m - (k : ℤ)) ^ q₁ ≤ ∑ l ∈ S, a l ^ q₁ := by
        have hbij : ∑ m ∈ T, a (m - (k : ℤ)) ^ q₁ =
            ∑ l ∈ T.image (fun m => m - (k : ℤ)), a l ^ q₁ := by
          symm
          refine Finset.sum_image fun x _ y _ hxy => by omega
        rw [hbij]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun l hl _ => Real.rpow_nonneg (ha l hl) _)
        intro l hl
        rcases Finset.mem_image.mp hl with ⟨m, hm, rfl⟩
        exact (Finset.mem_filter.mp hm).2
      have hb_le : ∑ m ∈ T, b m ^ q₂ ≤ ∑ m ∈ S, b m ^ q₂ :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun m hm _ => Real.rpow_nonneg (hb m hm) _)
      have hc_le : ∑ m ∈ T, c m ^ q₃ ≤ ∑ m ∈ S, c m ^ q₃ :=
        Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun m hm _ => Real.rpow_nonneg (hc m hm) _)
      have h1a : (∑ m ∈ T, a (m - (k : ℤ)) ^ q₁) ^ (1 / q₁) ≤ (∑ l ∈ S, a l ^ q₁) ^ (1 / q₁) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (ha _ (Finset.mem_filter.mp hm).2) _)
          ha_le (one_div_nonneg.mpr (by linarith))
      have h1b : (∑ m ∈ T, b m ^ q₂) ^ (1 / q₂) ≤ (∑ m ∈ S, b m ^ q₂) ^ (1 / q₂) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hb m (hT_sub hm)) _)
          hb_le (one_div_nonneg.mpr (by linarith))
      have h1c : (∑ m ∈ T, c m ^ q₃) ^ (1 / q₃) ≤ (∑ m ∈ S, c m ^ q₃) ^ (1 / q₃) :=
        Real.rpow_le_rpow
          (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hc m (hT_sub hm)) _)
          hc_le (one_div_nonneg.mpr (by linarith))
      have h1a_nn : 0 ≤ (∑ m ∈ T, a (m - (k : ℤ)) ^ q₁) ^ (1 / q₁) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (ha _ (Finset.mem_filter.mp hm).2) _) _
      have h1b_nn : 0 ≤ (∑ m ∈ T, b m ^ q₂) ^ (1 / q₂) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hb m (hT_sub hm)) _) _
      have h1c_nn : 0 ≤ (∑ m ∈ T, c m ^ q₃) ^ (1 / q₃) :=
        Real.rpow_nonneg (Finset.sum_nonneg fun m hm => Real.rpow_nonneg (hc m (hT_sub hm)) _) _
      exact h1.trans (mul_le_mul (mul_le_mul h1a h1b h1b_nn (h1a_nn.trans h1a)) h1c h1c_nn
        (mul_nonneg (h1a_nn.trans h1a) (h1b_nn.trans h1b)))
    calc ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ k *
          ∑ m ∈ S.filter (fun m => m - (k : ℤ) ∈ S), a (m - (k : ℤ)) * b m * c m
        ≤ ∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ k * P := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hterm k hk)
            (pow_nonneg (Real.rpow_nonneg (by norm_num) _) _)
      _ = (∑ k ∈ Finset.range N, ((2 : ℝ) ^ (-ε)) ^ k) * P := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 - (2 : ℝ) ^ (-ε))⁻¹ * P := mul_le_mul_of_nonneg_right (geom_sum_le_inv hε N) hP_nn
      _ = (1 - (2 : ℝ) ^ (-ε))⁻¹ * (∑ l ∈ S, a l ^ q₁) ^ (1 / q₁) *
          (∑ m ∈ S, b m ^ q₂) ^ (1 / q₂) * (∑ m ∈ S, c m ^ q₃) ^ (1 / q₃) := by
          simp only [P]; ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    simp only [Finset.sum_empty, Real.zero_rpow (one_div_ne_zero (by linarith : q₁ ≠ 0)),
      mul_zero, zero_mul, le_refl]
end
