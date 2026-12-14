import OMAReductions.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1

theorem OMA.cast_injOn_Icc (M : ℕ) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 M) : Set.InjOn (fun x : ℕ => (x : ZMod (4 * M + 1))) (B : Set ℕ) := by
  intro x hx y hy h
  have hx' := Finset.mem_Icc.mp (hB (Finset.mem_coe.mp hx))
  have hy' := Finset.mem_Icc.mp (hB (Finset.mem_coe.mp hy))
  have h' : (x : ZMod (4 * M + 1)) = (y : ZMod (4 * M + 1)) := h
  rw [ZMod.natCast_eq_natCast_iff'] at h'
  have e1 : x % (4 * M + 1) = x := Nat.mod_eq_of_lt (by omega)
  have e2 : y % (4 * M + 1) = y := Nat.mod_eq_of_lt (by omega)
  rw [e1, e2] at h'
  exact h'

theorem OMA.ap_not_free_aux (B : Finset ℕ) (k : ℕ) (hk : 2 ≤ k) (hfree : (B : Set ℕ).IsAPOfLengthFree k) (b e : ℕ) (he : 0 < e) (hmem : ∀ n < k, b + n * e ∈ B) : False := by
  classical
    have hinj : Function.Injective (fun n : ℕ => b + n * e) := by
      intro x y hxy
      have h2 : b + x * e = b + y * e := hxy
      have h3 : x * e = y * e := Nat.add_left_cancel h2
      exact Nat.eq_of_mul_eq_mul_right he h3
    have hsub : (((Finset.range k).image (fun n : ℕ => b + n * e) : Finset ℕ) : Set ℕ) ⊆ (B : Set ℕ) := by
      intro y hy
      rw [Finset.mem_coe, Finset.mem_image] at hy
      obtain ⟨n, hn, rfl⟩ := hy
      exact Finset.mem_coe.mpr (hmem n (Finset.mem_range.mp hn))
    have hAP : (((Finset.range k).image (fun n : ℕ => b + n * e) : Finset ℕ) : Set ℕ).IsAPOfLength k := by
      refine ⟨b, e, ?_, ?_⟩
      · first
          | (change Set.encard _ = _
             rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_range])
          | simp [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj]
      · ext y
        simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio, Set.mem_setOf_eq, smul_eq_mul]
        constructor
        · rintro ⟨n, hn, rfl⟩
          exact ⟨n, by exact_mod_cast hn, rfl⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨n, by exact_mod_cast hn, rfl⟩
    have hres := hfree _ hsub hAP
    first
      | exact hres
      | (have hk1 : k ≤ 1 := by exact_mod_cast hres
         omega)
      | (simp at hres; omega)

theorem OMA.cyclic_ap_lift_trivial (k M : ℕ) (hk : 3 ≤ k) (B : Finset ℕ) (hB : B ⊆ Finset.Icc 1 M) (hfree : (B : Set ℕ).IsAPOfLengthFree k) (a d : ZMod (4 * M + 1)) (h : ∀ i ∈ Finset.range k, a + i • d ∈ B.image (fun x : ℕ => (x : ZMod (4 * M + 1)))) : d = 0 := by
  classical
    have h' : ∀ i ∈ Finset.range k, ∃ x ∈ B, ((x : ℕ) : ZMod (4 * M + 1)) = a + i • d := by
      intro i hi
      obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp (h i hi)
      exact ⟨y, hy, hy'⟩
    choose! x hxB hx using h'
    have hxbZ : ∀ i, i < k → (1:ℤ) ≤ x i ∧ (x i : ℤ) ≤ M := by
      intro i hi
      have := Finset.mem_Icc.mp (hB (hxB i (Finset.mem_range.mpr hi)))
      exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    have hstep : ∀ i, i + 1 < k → (x (i+1) : ZMod (4*M+1)) - (x i : ZMod (4*M+1)) = d := by
      intro i hi
      rw [hx (i+1) (Finset.mem_range.mpr hi), hx i (Finset.mem_range.mpr (by omega)), succ_nsmul]
      abel
    have h0 : (x 1 : ZMod (4*M+1)) - (x 0 : ZMod (4*M+1)) = d := hstep 0 (by omega)
    have hdiff : ∀ i, i + 1 < k → (x (i+1) : ℤ) - x i = (x 1 : ℤ) - x 0 := by
      intro i hi
      have h1 := hstep i hi
      have hz : ((((x (i+1) : ℤ) - x i - ((x 1 : ℤ) - x 0) : ℤ)) : ZMod (4*M+1)) = 0 := by
        simp only [Int.cast_sub, Int.cast_natCast, h1, h0, sub_self]
      have hdvd : ((4*M+1 : ℕ) : ℤ) ∣ ((x (i+1) : ℤ) - x i - ((x 1 : ℤ) - x 0)) := by
        first
          | exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
          | exact (CharP.intCast_eq_zero_iff (ZMod (4*M+1)) (4*M+1) _).mp hz
      obtain ⟨c, hc⟩ := hdvd
      push_cast at hc
      have b1 := hxbZ (i+1) hi
      have b2 := hxbZ i (by omega)
      have b3 := hxbZ 1 (by omega)
      have b4 := hxbZ 0 (by omega)
      rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
      · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (show (0:ℤ) ≤ 4 * (M:ℤ) + 1 by positivity)
        linarith
      · subst hc0
        linarith
      · have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (show (0:ℤ) ≤ 4 * (M:ℤ) + 1 by positivity)
        linarith
    have hlin : ∀ i, i < k → (x i : ℤ) = x 0 + (i : ℤ) * ((x 1 : ℤ) - x 0) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have e1 := hdiff j hj
        have e2 := ih (by omega)
        push_cast
        linear_combination e1 + e2
    by_cases h10 : x 1 = x 0
    · rw [← h0, h10, sub_self]
    · exfalso
      rcases lt_or_gt_of_ne h10 with hlt | hlt
      · obtain ⟨e, he⟩ : ∃ e, x 0 = x 1 + e := ⟨x 0 - x 1, by omega⟩
        have hez : (x 0 : ℤ) = x 1 + e := by exact_mod_cast he
        apply OMA.ap_not_free_aux B k (by omega) hfree (x (k-1)) e (by omega)
        intro n hn
        have h1 := hlin (k-1) (by omega)
        have h2 := hlin (k-1-n) (by omega)
        have hc1 : ((k - 1 : ℕ) : ℤ) = (k:ℤ) - 1 := by omega
        have hc2 : ((k - 1 - n : ℕ) : ℤ) = (k:ℤ) - 1 - n := by omega
        rw [hc1] at h1
        rw [hc2] at h2
        have hEq : x (k-1) + n * e = x (k-1-n) := by
          have hZ : ((x (k-1) + n * e : ℕ) : ℤ) = (x (k-1-n) : ℤ) := by
            push_cast
            linear_combination h1 - h2 - (n:ℤ) * hez
          exact_mod_cast hZ
        rw [hEq]
        exact hxB _ (Finset.mem_range.mpr (by omega))
      · obtain ⟨e, he⟩ : ∃ e, x 1 = x 0 + e := ⟨x 1 - x 0, by omega⟩
        have hez : (x 1 : ℤ) = x 0 + e := by exact_mod_cast he
        apply OMA.ap_not_free_aux B k (by omega) hfree (x 0) e (by omega)
        intro n hn
        have hl := hlin n hn
        have hEq : x 0 + n * e = x n := by
          have hZ : ((x 0 + n * e : ℕ) : ℤ) = (x n : ℤ) := by
            push_cast
            linear_combination -hl - (n:ℤ) * hez
          exact_mod_cast hZ
        rw [hEq]
        exact hxB _ (Finset.mem_range.mpr hn)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R30_H2_R3_H2_R2_H2_R1.H2
  intro k M hk B hB hfree
  refine ⟨B.image (fun x : ℕ => (x : ZMod (4 * M + 1))), Finset.card_image_of_injOn (OMA.cast_injOn_Icc M B hB), ?_⟩
  have hBM : B.card ≤ M := by
    have := Finset.card_le_card hB
    simpa using this
  calc _ ≤ ((B.image (fun x : ℕ => (x : ZMod (4 * M + 1)))) ×ˢ ({0} : Finset (ZMod (4 * M + 1)))).card := by
        apply Finset.card_le_card
        intro p hp
        rw [Finset.mem_filter, Finset.mem_product] at hp
        obtain ⟨⟨h1, -⟩, h2⟩ := hp
        rw [Finset.mem_product, Finset.mem_singleton]
        exact ⟨h1, OMA.cyclic_ap_lift_trivial k M (by omega) B hB hfree p.1 p.2 h2⟩
    _ = B.card := by
        rw [Finset.card_product, Finset.card_singleton, mul_one,
          Finset.card_image_of_injOn (OMA.cast_injOn_Icc M B hB)]
    _ ≤ M := hBM
