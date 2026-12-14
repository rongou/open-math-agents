import OMAStatements.S_mo_336342

open OMA.S_mo_336342

private lemma cube_nonempty {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (x : Fin n → ℝ) :
    (cube n r x).Nonempty := by
  refine ⟨x, fun i => ?_⟩
  simp
  linarith

private lemma grid_cover_point {n m : ℕ} (hm : 0 < m) {y : Fin n → ℝ}
    (hy : y ∈ cube n (1 / 2) 0) :
    ∃ k : Fin n → Fin m, y ∈ cube n (1 / (2 * (m : ℝ))) (gridCenter n m k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hcoord : ∀ i : Fin n, ∃ j : Fin m,
      |y i - (-1 / 4 + ((j : ℝ) + 1 / 2) / (2 * (m : ℝ)))| ≤ 1 / (2 * (m : ℝ)) / 2 := by
    intro i
    have hyi : |y i| ≤ 1 / 4 := by
      have h := hy i
      simp only [Pi.zero_apply, sub_zero] at h
      linarith
    have hy_lo : -1 / 4 ≤ y i := by linarith [(abs_le.mp hyi).1]
    have hy_hi : y i ≤ 1 / 4 := (abs_le.mp hyi).2
    set t : ℝ := (y i + 1 / 4) * (2 * (m : ℝ))
    have ht_lo : 0 ≤ t := by
      dsimp [t]
      nlinarith
    have ht_hi : t ≤ (m : ℝ) := by
      dsimp [t]
      nlinarith
    set jnat : ℕ := min (Nat.floor t) (m - 1)
    have hj_lt : jnat < m := by
      have : jnat ≤ m - 1 := Nat.min_le_right _ _
      omega
    refine ⟨⟨jnat, hj_lt⟩, ?_⟩
    have hj_le : (jnat : ℝ) ≤ t := by
      have h1 : (jnat : ℝ) ≤ (Nat.floor t : ℝ) := by
        exact_mod_cast Nat.min_le_left _ _
      exact le_trans h1 (Nat.floor_le ht_lo)
    have ht_le : t ≤ (jnat : ℝ) + 1 := by
      by_cases hfl : Nat.floor t ≤ m - 1
      · have hjeq : jnat = Nat.floor t := Nat.min_eq_left hfl
        rw [hjeq]
        exact le_of_lt (Nat.lt_floor_add_one t)
      · have hjeq : jnat = m - 1 := Nat.min_eq_right (by omega)
        rw [hjeq]
        have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
          rw [Nat.cast_sub (Nat.succ_le_of_lt hm)]
          simp
        linarith
    have hdiff : y i - (-1 / 4 + ((jnat : ℝ) + 1 / 2) / (2 * (m : ℝ))) =
        (t - ((jnat : ℝ) + 1 / 2)) / (2 * (m : ℝ)) := by
      dsimp [t]
      field_simp
      ring
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have habs : |t - ((jnat : ℝ) + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]
      constructor <;> linarith
    calc |t - ((jnat : ℝ) + 1 / 2)| / (2 * (m : ℝ))
        ≤ (1 / 2) / (2 * (m : ℝ)) := by
          exact div_le_div_of_nonneg_right habs (by positivity)
      _ = 1 / (2 * (m : ℝ)) / 2 := by ring
  choose k hk using hcoord
  exact ⟨k, hk⟩

private lemma adj_cube_subset {n m : ℕ} (hm : 0 < m) {k k' : Fin n → Fin m}
    (hadj : ∀ i, |(k i : ℝ) - (k' i : ℝ)| ≤ 1) :
    cube n (1 / (2 * (m : ℝ))) (gridCenter n m k') ⊆
      cube n (3 / (2 * (m : ℝ))) (gridCenter n m k) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  intro z hz i
  have h1 : |z i - gridCenter n m k' i| ≤ 1 / (2 * (m : ℝ)) / 2 := hz i
  have h2 : |gridCenter n m k' i - gridCenter n m k i| ≤ 1 / (2 * (m : ℝ)) := by
    have hsub : gridCenter n m k' i - gridCenter n m k i =
        ((k' i : ℝ) - (k i : ℝ)) / (2 * (m : ℝ)) := by
      dsimp [gridCenter]
      ring
    rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (m : ℝ))]
    have hsym : |(k' i : ℝ) - (k i : ℝ)| ≤ 1 := by
      rw [abs_sub_comm]
      exact hadj i
    exact div_le_div_of_nonneg_right hsym (by positivity)
  have htri : |z i - gridCenter n m k i| ≤
      |z i - gridCenter n m k' i| + |gridCenter n m k' i - gridCenter n m k i| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (z i - gridCenter n m k' i) (gridCenter n m k' i - gridCenter n m k i)
  have h3 : 1 / (2 * (m : ℝ)) / 2 + 1 / (2 * (m : ℝ)) = 3 / (2 * (m : ℝ)) / 2 := by ring
  linarith

private def gridDist {n m : ℕ} (k k₀ : Fin n → Fin m) : ℕ :=
  ∑ i : Fin n, Int.natAbs ((k i : ℤ) - (k₀ i : ℤ))

private lemma gridDist_le {n m : ℕ} (k k₀ : Fin n → Fin m) :
    gridDist k k₀ ≤ n * m := by
  unfold gridDist
  calc ∑ i : Fin n, Int.natAbs ((k i : ℤ) - (k₀ i : ℤ))
      ≤ ∑ _i : Fin n, m := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hk : (k i : ℕ) < m := (k i).isLt
        have hk₀ : (k₀ i : ℕ) < m := (k₀ i).isLt
        omega
    _ = n * m := by simp

private lemma exists_adj_closer {n m : ℕ} {k k₀ : Fin n → Fin m}
    (hd : 0 < gridDist k k₀) :
    ∃ k' : Fin n → Fin m,
      (∀ i, |(k i : ℝ) - (k' i : ℝ)| ≤ 1) ∧ gridDist k' k₀ + 1 = gridDist k k₀ := by
  have hne : ∃ i : Fin n, k i ≠ k₀ i := by
    by_contra h
    push Not at h
    have h0 : gridDist k k₀ = 0 := by
      unfold gridDist
      apply Finset.sum_eq_zero
      intro i _
      rw [h i]
      simp
    omega
  rcases hne with ⟨i₀, hi₀⟩
  have hval_ne : (k i₀ : ℕ) ≠ (k₀ i₀ : ℕ) := fun h => hi₀ (Fin.ext h)
  have hex_step : ∃ v : Fin m,
      |(k i₀ : ℝ) - (v : ℝ)| ≤ 1 ∧
      Int.natAbs ((v : ℤ) - (k₀ i₀ : ℤ)) + 1 = Int.natAbs ((k i₀ : ℤ) - (k₀ i₀ : ℤ)) := by
    by_cases hlt : (k i₀ : ℕ) < (k₀ i₀ : ℕ)
    · refine ⟨⟨(k i₀ : ℕ) + 1, by omega⟩, ?_, ?_⟩
      · simp only [Nat.cast_add, Nat.cast_one]
        norm_num
      · simp only [Fin.val_mk]
        omega
    · refine ⟨⟨(k i₀ : ℕ) - 1, by omega⟩, ?_, ?_⟩
      · have hpos : 1 ≤ (k i₀ : ℕ) := by omega
        rw [Nat.cast_sub hpos]
        simp only [Nat.cast_one]
        norm_num
      · simp only [Fin.val_mk]
        omega
  rcases hex_step with ⟨v, hv_adj, hv_dist⟩
  let k' : Fin n → Fin m := Function.update k i₀ v
  refine ⟨k', ?_, ?_⟩
  · intro i
    by_cases hi : i = i₀
    · subst hi
      simp [k', hv_adj]
    · simp [k', hi]
  · unfold gridDist
    have hsplit : ∀ f : Fin n → ℕ,
        ∑ i : Fin n, f i = f i₀ + ∑ i ∈ Finset.univ.erase i₀, f i := fun f =>
      (Finset.add_sum_erase Finset.univ f (Finset.mem_univ i₀)).symm
    rw [hsplit (fun i => Int.natAbs ((k' i : ℤ) - (k₀ i : ℤ))),
        hsplit (fun i => Int.natAbs ((k i : ℤ) - (k₀ i : ℤ)))]
    have hrest :
        ∑ i ∈ Finset.univ.erase i₀, Int.natAbs ((k' i : ℤ) - (k₀ i : ℤ)) =
        ∑ i ∈ Finset.univ.erase i₀, Int.natAbs ((k i : ℤ) - (k₀ i : ℤ)) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hne' : i ≠ i₀ := Finset.ne_of_mem_erase hi
      simp [k', hne']
    rw [hrest]
    simp only [k', Function.update_self]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_336342.main := by
  intro n m hm C hC
  refine ⟨((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1), by positivity, ?_⟩
  intro u A F hu hF hA_ge hA_le k
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hC_pos : 0 < C := by linarith
  have hC'_pos : 0 < ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) := by positivity
  have hstep : ∀ k₁ k₂ : Fin n → Fin m,
      (∀ i, |(k₁ i : ℝ) - (k₂ i : ℝ)| ≤ 1) → A k₁ ≤ C * (A k₂ + F) := by
    intro k₁ k₂ hadj
    have hsub := adj_cube_subset hm hadj
    have hne : (u '' cube n (1 / (2 * (m : ℝ))) (gridCenter n m k₂)).Nonempty :=
      (cube_nonempty (by positivity) _).image u
    have hbdd : BddBelow (u '' cube n (3 / (2 * (m : ℝ))) (gridCenter n m k₁)) :=
      ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hu x⟩
    have hinf : sInf (u '' cube n (3 / (2 * (m : ℝ))) (gridCenter n m k₁)) ≤
        sInf (u '' cube n (1 / (2 * (m : ℝ))) (gridCenter n m k₂)) :=
      csInf_le_csInf hbdd hne (Set.image_mono hsub)
    have h1 := hA_le k₁
    have h2 := hA_ge k₂
    nlinarith
  have hbound_y : ∀ y ∈ cube n (1 / 2) 0,
      A k ≤ ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) * (u y + F) := by
    intro y hy
    rcases grid_cover_point hm hy with ⟨k₀, hk₀⟩
    have hbase : A k₀ ≤ C * (u y + F) := by
      have hy3 : y ∈ cube n (3 / (2 * (m : ℝ))) (gridCenter n m k₀) := by
        intro i
        have h := hk₀ i
        have hpos : (0 : ℝ) < 1 / (2 * (m : ℝ)) := by positivity
        have h3 : 3 / (2 * (m : ℝ)) / 2 = 3 * (1 / (2 * (m : ℝ)) / 2) := by ring
        linarith
      have hbdd : BddBelow (u '' cube n (3 / (2 * (m : ℝ))) (gridCenter n m k₀)) :=
        ⟨0, by rintro _ ⟨x, _, rfl⟩; exact hu x⟩
      have hinf : sInf (u '' cube n (3 / (2 * (m : ℝ))) (gridCenter n m k₀)) ≤ u y :=
        csInf_le hbdd ⟨y, hy3, rfl⟩
      have h1 := hA_le k₀
      nlinarith
    have hind : ∀ d : ℕ, ∀ k₁ : Fin n → Fin m, gridDist k₁ k₀ = d →
        A k₁ ≤ C ^ (d + 1) * u y + ((d + 1 : ℕ) : ℝ) * C ^ (d + 1) * F := by
      intro d
      induction d with
      | zero =>
        intro k₁ hd0
        have heq : k₁ = k₀ := by
          funext i
          have hsum : ∑ j : Fin n, Int.natAbs ((k₁ j : ℤ) - (k₀ j : ℤ)) = 0 := hd0
          have hi : Int.natAbs ((k₁ i : ℤ) - (k₀ i : ℤ)) = 0 :=
            (Finset.sum_eq_zero_iff.mp hsum) i (Finset.mem_univ i)
          exact Fin.ext (by omega)
        subst heq
        simpa [pow_one, mul_add] using hbase
      | succ d ih =>
        intro k₁ hd
        rcases exists_adj_closer (by omega : 0 < gridDist k₁ k₀) with ⟨k₂, hadj, hdist⟩
        have hk₂ : gridDist k₂ k₀ = d := by omega
        have h1 := hstep k₁ k₂ hadj
        have h2 := ih k₂ hk₂
        have hC_le_pow : C ≤ C ^ (d + 2) := by
          have : C ^ 1 ≤ C ^ (d + 2) := pow_le_pow_right₀ hC (by omega)
          simpa using this
        calc A k₁ ≤ C * (A k₂ + F) := h1
          _ ≤ C * (C ^ (d + 1) * u y + ((d + 1 : ℕ) : ℝ) * C ^ (d + 1) * F + F) := by
              nlinarith
          _ = C ^ (d + 2) * u y + (((d + 1 : ℕ) : ℝ) * C ^ (d + 2) + C) * F := by
              ring
          _ ≤ C ^ (d + 2) * u y + (((d + 1 : ℕ) : ℝ) * C ^ (d + 2) + C ^ (d + 2)) * F := by
              nlinarith
          _ = C ^ (d + 2) * u y + ((d + 2 : ℕ) : ℝ) * C ^ (d + 2) * F := by
              push_cast
              ring
    have hd_le : gridDist k k₀ ≤ n * m := gridDist_le k k₀
    have hk_est := hind (gridDist k k₀) k rfl
    have hpow_le : C ^ (gridDist k k₀ + 1) ≤ C ^ (n * m + 1) :=
      pow_le_pow_right₀ hC (by omega)
    have hnat_le : ((gridDist k k₀ + 1 : ℕ) : ℝ) ≤ ((n * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show gridDist k k₀ + 1 ≤ n * m + 1 by omega)
    have h1_le : (1 : ℝ) ≤ ((n * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ n * m + 1 by omega)
    have huy : 0 ≤ u y := hu y
    have hpow_nonneg : 0 ≤ C ^ (n * m + 1) := by positivity
    calc A k
        ≤ C ^ (gridDist k k₀ + 1) * u y +
            ((gridDist k k₀ + 1 : ℕ) : ℝ) * C ^ (gridDist k k₀ + 1) * F := hk_est
      _ ≤ ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) * u y +
            ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) * F := by
          have t1 : C ^ (gridDist k k₀ + 1) * u y ≤
              ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) * u y := by
            have h1' : C ^ (gridDist k k₀ + 1) ≤ ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) := by
              nlinarith
            exact mul_le_mul_of_nonneg_right h1' huy
          have t2 : ((gridDist k k₀ + 1 : ℕ) : ℝ) * C ^ (gridDist k k₀ + 1) * F ≤
              ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) * F := by
            have hmul : ((gridDist k k₀ + 1 : ℕ) : ℝ) * C ^ (gridDist k k₀ + 1) ≤
                ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) := by
              exact mul_le_mul hnat_le hpow_le (by positivity) (by positivity)
            exact mul_le_mul_of_nonneg_right hmul hF
          linarith
      _ = ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1) * (u y + F) := by ring
  set C' : ℝ := ((n * m + 1 : ℕ) : ℝ) * C ^ (n * m + 1)
  have hle_inf : A k / C' - F ≤ sInf (u '' cube n (1 / 2) 0) := by
    apply le_csInf
    · exact (cube_nonempty (by norm_num) 0).image u
    · rintro _ ⟨y, hy, rfl⟩
      have h := hbound_y y hy
      rw [sub_le_iff_le_add, div_le_iff₀ hC'_pos]
      nlinarith
  have : A k / C' ≤ sInf (u '' cube n (1 / 2) 0) + F := by linarith
  have h' := (div_le_iff₀ hC'_pos).mp this
  linarith
