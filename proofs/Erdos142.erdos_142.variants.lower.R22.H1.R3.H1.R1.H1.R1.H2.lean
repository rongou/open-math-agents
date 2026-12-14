import OMAReductions.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R22_H1_R3_H1_R1_H1_R1.H2 := by
  intro k hk h_arb
  classical
  have step : ∀ M_prev : ℕ, ∃ (M : ℕ) (B : Finset ℕ),
      M_prev ≤ M ∧
      (∀ x ∈ B, 2 * M_prev + 1 ≤ x ∧ x ≤ M ∧ (2 * M_prev + 1) ∣ x) ∧
      (∀ u r : ℕ, 0 < r → (∀ i < k, u + i * r ∈ B) → False) ∧
      (1 : ℝ) < ∑ x ∈ B, (x : ℝ)⁻¹ := by
    intro M_prev
    let D : ℕ := 2 * M_prev + 1
    have hD_pos : 0 < D := Nat.succ_pos _
    obtain ⟨A, hA_free, hA_sum⟩ := h_arb (D : ℝ)
    let A' : Finset ℕ := A.erase 0
    have hA'_sub : (A' : Set ℕ) ⊆ (A : Set ℕ) := by
      intro x hx
      exact Finset.erase_subset 0 A hx
    have hA'_sum : (D : ℝ) < ∑ a ∈ A', (a : ℝ)⁻¹ := by
      have h_eq : ∑ a ∈ A', (a : ℝ)⁻¹ = ∑ a ∈ A, (a : ℝ)⁻¹ := by
        by_cases h0 : (0 : ℕ) ∈ A
        · have := Finset.add_sum_erase A (fun a : ℕ => (a : ℝ)⁻¹) h0
          simp only [Nat.cast_zero, inv_zero, zero_add] at this
          exact this
        · simp [A', Finset.erase_eq_of_notMem h0]
      linarith
    let B : Finset ℕ := A'.image (D * ·)
    let M : ℕ := max M_prev (B.sup id)
    refine ⟨M, B, le_max_left _ _, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, haA', rfl⟩ := Finset.mem_image.mp hx
      have ha_ne0 : a ≠ 0 := (Finset.mem_erase.mp haA').1
      have ha_pos : 1 ≤ a := Nat.pos_of_ne_zero ha_ne0
      refine ⟨?_, ?_, dvd_mul_right D a⟩
      · calc
          D = D * 1 := (mul_one D).symm
          _ ≤ D * a := Nat.mul_le_mul_left D ha_pos
      · exact le_trans (Finset.le_sup (f := id) hx) (le_max_right _ _)
    · intro u r hr h_all
      have hDu : D ∣ u := by
        have hx0 := h_all 0 (by omega)
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hx0
        simp only [zero_mul, add_zero] at ha_eq
        exact ⟨a, ha_eq.symm⟩
      have hDur : D ∣ u + r := by
        have hx1 := h_all 1 (by omega)
        obtain ⟨a, _, ha_eq⟩ := Finset.mem_image.mp hx1
        simp only [one_mul] at ha_eq
        exact ⟨a, ha_eq.symm⟩
      have hDr : D ∣ r := by
        simpa [Nat.add_sub_cancel_left] using Nat.dvd_sub hDur hDu
      obtain ⟨u', rfl⟩ := hDu
      obtain ⟨r', rfl⟩ := hDr
      have hr'_pos : 0 < r' := by
        by_contra h
        simp only [not_lt, Nat.le_zero] at h
        subst h
        simp at hr
      let s : Finset ℕ := (Finset.range k).image (fun i => u' + i * r')
      have hs_sub : (s : Set ℕ) ⊆ (A : Set ℕ) := by
        intro y hy
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
        rw [Finset.mem_range] at hi
        have h_inB : D * u' + i * (D * r') ∈ B := h_all i hi
        obtain ⟨a, haA', ha_eq⟩ := Finset.mem_image.mp h_inB
        have h_mul_eq : D * a = D * (u' + i * r') := by
          calc
            D * a = D * u' + i * (D * r') := ha_eq
            _ = D * (u' + i * r') := by ring
        have ha_eq' : a = u' + i * r' := Nat.eq_of_mul_eq_mul_left hD_pos h_mul_eq
        rw [← ha_eq']
        exact hA'_sub haA'
      have hs_inj : Set.InjOn (fun i : ℕ => u' + i * r') (Finset.range k) := by
        intro i _ j _ hij
        have : i * r' = j * r' := Nat.add_left_cancel hij
        exact Nat.eq_of_mul_eq_mul_right hr'_pos this
      have hs_card : s.card = k := by
        rw [Finset.card_image_of_injOn hs_inj, Finset.card_range]
      have hs_ap : (s : Set ℕ).IsAPOfLength (k : ℕ∞) := by
        refine ⟨u', r', ?_, ?_⟩
        · simp [hs_card]
        · ext y
          simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, s,
            Set.mem_ofPred_eq, Nat.cast_lt, smul_eq_mul]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨i, hi, rfl⟩
          · rintro ⟨i, hi, rfl⟩
            exact ⟨i, hi, rfl⟩
      have hk_le : (k : ℕ∞) ≤ 1 := hA_free (s : Set ℕ) hs_sub hs_ap
      have hk_nat : k ≤ 1 := by exact_mod_cast hk_le
      omega
    · have hB_eq : ∑ x ∈ B, (x : ℝ)⁻¹ = (D : ℝ)⁻¹ * ∑ a ∈ A', (a : ℝ)⁻¹ := by
        rw [Finset.sum_image]
        · simp only [Nat.cast_mul, mul_inv, Finset.mul_sum]
        · intro a _ b _ hab
          exact Nat.eq_of_mul_eq_mul_left hD_pos hab
      rw [hB_eq]
      have hD_real_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD_pos
      rw [← div_eq_inv_mul, lt_div_iff₀ hD_real_pos, one_mul]
      exact hA'_sum
  let nextM : ℕ → ℕ := fun M_prev => (step M_prev).choose
  let nextB : ℕ → Finset ℕ := fun M_prev => (step M_prev).choose_spec.choose
  let M_seq : ℕ → ℕ := Nat.rec 0 (fun _ M_prev => nextM M_prev)
  let B : ℕ → Finset ℕ := fun n => nextB (M_seq n)
  have hM_step : ∀ n : ℕ, M_seq n ≤ M_seq (n + 1) := by
    intro n
    exact (step (M_seq n)).choose_spec.choose_spec.1
  have hM_mono : ∀ m n : ℕ, m ≤ n → M_seq m ≤ M_seq n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (hM_step _)
  have hB_bound : ∀ n : ℕ, ∀ x ∈ B n,
      2 * M_seq n + 1 ≤ x ∧ x ≤ M_seq (n + 1) ∧ (2 * M_seq n + 1) ∣ x := by
    intro n
    exact (step (M_seq n)).choose_spec.choose_spec.2.1
  have hB_free : ∀ n : ℕ, ∀ u r : ℕ, 0 < r → (∀ i < k, u + i * r ∈ B n) → False := by
    intro n
    exact (step (M_seq n)).choose_spec.choose_spec.2.2.1
  have hB_sum : ∀ n : ℕ, (1 : ℝ) < ∑ x ∈ B n, (x : ℝ)⁻¹ := by
    intro n
    exact (step (M_seq n)).choose_spec.choose_spec.2.2.2
  have hB_lt : ∀ m n : ℕ, m < n → ∀ x ∈ B m, ∀ y ∈ B n, x < y := by
    intro m n hmn x hx y hy
    have hx_ub : x ≤ M_seq (m + 1) := (hB_bound m x hx).2.1
    have hm_le : M_seq (m + 1) ≤ M_seq n := hM_mono (m + 1) n hmn
    have hy_lb : 2 * M_seq n + 1 ≤ y := (hB_bound n y hy).1
    omega
  have hB_disj : ∀ m n : ℕ, m ≠ n → Disjoint (B m) (B n) := by
    intro m n hne
    rw [Finset.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hB_lt m n h x hxm x hxn).false
    · exact (hB_lt n m h x hxn x hxm).false
  let S : Set ℕ := ⋃ n : ℕ, (B n : Set ℕ)
  refine ⟨S, ?_, ?_⟩
  · intro t ht ht_ap
    obtain ⟨u, r, hcard, ht_eq⟩ := ht_ap
    have hr_pos : 0 < r := by
      by_contra hr0
      simp only [not_lt, Nat.le_zero] at hr0
      subst hr0
      have h_sub : t ⊆ ({u} : Set ℕ) := by
        rw [ht_eq]
        rintro y ⟨n, _, rfl⟩
        simp
      have h_card_le : ENat.card t ≤ 1 := by
        calc
          ENat.card t ≤ ENat.card ({u} : Set ℕ) :=
            ENat.card_le_card_of_injective (Set.inclusion_injective h_sub)
          _ = 1 := by simp
      rw [hcard] at h_card_le
      have hk_nat : k ≤ 1 := by exact_mod_cast h_card_le
      omega
    have h_mem_S : ∀ i < k, u + i * r ∈ S := by
      intro i hi
      apply ht
      rw [ht_eq]
      exact ⟨i, by exact_mod_cast hi, by simp⟩
    let idx : ℕ → ℕ := fun i =>
      if h : u + i * r ∈ S then (Set.mem_iUnion.mp h).choose else 0
    have hidx_mem : ∀ i < k, u + i * r ∈ B (idx i) := by
      intro i hi
      have hmem := h_mem_S i hi
      simpa [idx, hmem] using (Set.mem_iUnion.mp hmem).choose_spec
    obtain ⟨i_max, hi_max_mem, hi_max⟩ :=
      Finset.exists_max_image (Finset.range k) idx ⟨0, Finset.mem_range.mpr (by omega)⟩
    set m : ℕ := idx i_max
    have h_le_m : ∀ i < k, idx i ≤ m := fun i hi => hi_max i (Finset.mem_range.mpr hi)
    let hit : Finset ℕ := (Finset.range k).filter fun i => idx i = m
    have hhit_ne : hit.Nonempty := ⟨i_max, Finset.mem_filter.mpr ⟨hi_max_mem, rfl⟩⟩
    let t0 : ℕ := hit.min' hhit_ne
    have ht0_mem : t0 ∈ hit := Finset.min'_mem hit hhit_ne
    have ht0_lt : t0 < k := Finset.mem_range.mp (Finset.mem_filter.mp ht0_mem).1
    have ht0_idx : idx t0 = m := (Finset.mem_filter.mp ht0_mem).2
    have hm_in_Bm : ∀ i, t0 ≤ i → i < k → u + i * r ∈ B m := by
      intro i hti hik
      by_contra hnot
      have h_ne : idx i ≠ m := by
        intro heq
        apply hnot
        rw [← heq]
        exact hidx_mem i hik
      have h_lt : idx i < m := lt_of_le_of_ne (h_le_m i hik) h_ne
      have h_gt : u + i * r < u + t0 * r := by
        have hx := hidx_mem t0 ht0_lt
        rw [ht0_idx] at hx
        exact hB_lt (idx i) m h_lt (u + i * r) (hidx_mem i hik) (u + t0 * r) hx
      have h_le : u + t0 * r ≤ u + i * r := Nat.add_le_add_left (Nat.mul_le_mul_right r hti) u
      omega
    by_cases ht0_zero : t0 = 0
    · exact False.elim <| hB_free m u r hr_pos fun i hi =>
        hm_in_Bm i (by rw [ht0_zero]; exact Nat.zero_le i) hi
    · by_cases ht0_top : t0 + 1 < k
      · have h0_in := hm_in_Bm t0 le_rfl ht0_lt
        have h1_in := hm_in_Bm (t0 + 1) (Nat.le_succ t0) ht0_top
        have hD0 : 2 * M_seq m + 1 ∣ u + t0 * r := (hB_bound m _ h0_in).2.2
        have hD1 : 2 * M_seq m + 1 ∣ u + (t0 + 1) * r := (hB_bound m _ h1_in).2.2
        have hDr : 2 * M_seq m + 1 ∣ r := by
          have hsub := Nat.dvd_sub hD1 hD0
          rwa [show u + (t0 + 1) * r = (u + t0 * r) + r by ring, Nat.add_sub_cancel_left] at hsub
        have hDu : 2 * M_seq m + 1 ∣ u := by
          have hmul : 2 * M_seq m + 1 ∣ t0 * r := dvd_mul_of_dvd_right hDr t0
          have hsub := Nat.dvd_sub hD0 hmul
          simpa [Nat.add_sub_cancel] using hsub
        have h0_lt_m : idx 0 < m := by
          refine lt_of_le_of_ne (h_le_m 0 (by omega)) ?_
          intro heq
          have h0_hit : 0 ∈ hit := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), heq⟩
          have ht0_le0 : t0 ≤ 0 := Finset.min'_le hit 0 h0_hit
          omega
        have hu_in : u ∈ B (idx 0) := by simpa using hidx_mem 0 (by omega)
        have hu_pos : 0 < u := by
          have := (hB_bound (idx 0) u hu_in).1
          omega
        have hu_ub : u ≤ M_seq m := by
          have := (hB_bound (idx 0) u hu_in).2.1
          have := hM_mono (idx 0 + 1) m h0_lt_m
          omega
        have hD_le_u : 2 * M_seq m + 1 ≤ u := Nat.le_of_dvd hu_pos hDu
        omega
      · have ht0_eq : t0 = k - 1 := by omega
        have hk2_lt : k - 2 < k := by omega
        have hk2_notin_hit : k - 2 ∉ hit := by
          intro hmem
          have := Finset.min'_le hit (k - 2) hmem
          omega
        have hk2_lt_m : idx (k - 2) < m := by
          refine lt_of_le_of_ne (h_le_m (k - 2) hk2_lt) ?_
          intro heq
          exact hk2_notin_hit (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk2_lt, heq⟩)
        have hk2_ub : u + (k - 2) * r ≤ M_seq m := by
          have h1 := (hB_bound (idx (k - 2)) (u + (k - 2) * r) (hidx_mem (k - 2) hk2_lt)).2.1
          have h2 := hM_mono (idx (k - 2) + 1) m hk2_lt_m
          omega
        have h_top_lb : 2 * M_seq m + 1 ≤ u + t0 * r := by
          have ht0_in : u + t0 * r ∈ B m := hm_in_Bm t0 le_rfl ht0_lt
          exact (hB_bound m (u + t0 * r) ht0_in).1
        have hr_le : r ≤ u + (k - 2) * r := by
          have h1 : 1 ≤ k - 2 := by omega
          nlinarith
        have h_top_ub : u + t0 * r ≤ 2 * M_seq m := by
          rw [ht0_eq]
          have hk_step : k - 1 = (k - 2) + 1 := by omega
          rw [hk_step, add_mul, one_mul]
          omega
        omega
  · intro h_summ
    set L : ℝ := ∑' a : S, ((a.val : ℕ) : ℝ)⁻¹
    let N : ℕ := Nat.ceil L + 1
    let T : Finset ℕ := (Finset.range N).biUnion B
    have hTS : ∀ x ∈ T, x ∈ S := by
      intro x hx
      obtain ⟨n, _, hxn⟩ := Finset.mem_biUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n, hxn⟩
    let f_embed : { x : ℕ // x ∈ T } ↪ S :=
      ⟨fun x => ⟨x.1, hTS x.1 x.2⟩, fun _ _ hab => Subtype.ext (congrArg (Subtype.val : S → ℕ) hab)⟩
    let T_S : Finset S := T.attach.map f_embed
    have h_sum_le : ∑ a ∈ T_S, ((a.val : ℕ) : ℝ)⁻¹ ≤ L :=
      Summable.sum_le_tsum T_S (fun _ _ => by positivity) h_summ
    have h_sum_T : ∑ a ∈ T_S, ((a.val : ℕ) : ℝ)⁻¹ = ∑ x ∈ T, (x : ℝ)⁻¹ := by
      rw [Finset.sum_map]
      simp only [f_embed]
      exact Finset.sum_attach T (fun x : ℕ => (x : ℝ)⁻¹)
    have h_sum_bi : ∑ x ∈ T, (x : ℝ)⁻¹ = ∑ n ∈ Finset.range N, ∑ x ∈ B n, (x : ℝ)⁻¹ := by
      refine Finset.sum_biUnion ?_
      intro m _ n _ hne
      exact hB_disj m n hne
    have hN_lt : (N : ℝ) < ∑ n ∈ Finset.range N, ∑ x ∈ B n, (x : ℝ)⁻¹ := by
      calc
        (N : ℝ) = ∑ _n ∈ Finset.range N, (1 : ℝ) := by simp
        _ < ∑ n ∈ Finset.range N, ∑ x ∈ B n, (x : ℝ)⁻¹ := by
          refine Finset.sum_lt_sum (fun n _ => (hB_sum n).le) ?_
          exact ⟨0, Finset.mem_range.mpr (Nat.succ_pos _), hB_sum 0⟩
    have hL_le : L < (N : ℝ) := by
      have hceil : L ≤ (Nat.ceil L : ℝ) := Nat.le_ceil L
      have hN_cast : (N : ℝ) = (Nat.ceil L : ℝ) + 1 := by simp [N]
      linarith
    linarith
