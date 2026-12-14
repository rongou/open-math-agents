import OMAStatements.S_mo_357760

open OMA.S_mo_357760

namespace OMA.P_mo_357760

open Bornology Filter Topology

lemma bdd {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (q : Seminorm ℝ E) (hq : Continuous q) (s : Set E) (hs : IsVonNBounded ℝ s) :
    ∃ R : ℝ, ∀ x ∈ s, q x ≤ R := by
  have hV : {x : E | q x < 1} ∈ 𝓝 (0 : E) :=
    (isOpen_lt hq continuous_const).mem_nhds (by simp)
  obtain ⟨r, hr, h⟩ := (hs hV).exists_pos
  refine ⟨r, fun x hx => ?_⟩
  obtain ⟨v, hv, rfl⟩ := h r (by rw [Real.norm_of_nonneg hr.le]) hx
  rw [map_smul_eq_mul, Real.norm_of_nonneg hr.le]
  exact mul_le_of_le_one_right hr.le (le_of_lt hv)

end OMA.P_mo_357760

open OMA.P_mo_357760 Bornology Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_357760.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E F _ _ _ _ _ _ _ _ _ U f hc s hsU hs
    have hW := with_gaugeSeminormFamily (𝕜 := ℝ) (E := F)
    rw [hW.isVonNBounded_iff_seminorm_bounded]
    intro i
    obtain ⟨q, ω, hq, hω, hω0, hb⟩ := hc _ (hW.continuous_seminorm i)
    obtain ⟨R, hR⟩ := bdd q hq s hs
    refine ⟨ω R + 1, by linarith [hω0 R], ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    calc gaugeSeminormFamily ℝ F i (f x) ≤ ω (q x) := hb x (hsU hx)
      _ ≤ ω R := hω (hR x hx)
      _ < ω R + 1 := by linarith
  · intro E F _ _ _ _ _ U f hm p hp
    have hB : ∀ r : ℝ, BddAbove (insert (0 : ℝ)
        ((fun x => p (f x)) '' {x | x ∈ U ∧ ‖x‖ ≤ r})) := by
      intro r
      have hvb := hm {x | x ∈ U ∧ ‖x‖ ≤ r} (fun x hx => hx.1) (by
        rw [NormedSpace.isVonNBounded_iff]
        exact (Metric.isBounded_closedBall (x := (0 : E)) (r := r)).subset
          (fun x hx => by simpa using hx.2))
      obtain ⟨R, hR⟩ := bdd p hp _ hvb
      refine bddAbove_insert.mpr ⟨R, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hR _ ⟨x, hx, rfl⟩
    refine ⟨normSeminorm ℝ E,
      fun r => sSup (insert (0 : ℝ) ((fun x => p (f x)) '' {x | x ∈ U ∧ ‖x‖ ≤ r})),
      continuous_norm, ?_, ?_, ?_⟩
    · intro a b hab
      exact csSup_le_csSup (hB b) (Set.insert_nonempty _ _)
        (Set.insert_subset_insert (Set.image_mono (fun x hx => ⟨hx.1, hx.2.trans hab⟩)))
    · intro r
      exact le_csSup (hB r) (Set.mem_insert _ _)
    · intro x hx
      exact le_csSup (hB _) (Set.mem_insert_of_mem _ ⟨x, ⟨hx, le_rfl⟩, rfl⟩)
  · refine ⟨fun x => |x (⌊|x 0|⌋₊)|, ?_, ?_⟩
    · intro s _ hs
      have hc : ∀ i : ℕ, ∃ M : ℝ, ∀ x ∈ s, |x i| ≤ M := by
        intro i
        have h1 := hs.image (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ => ℝ) i)
        rw [NormedSpace.isVonNBounded_iff'] at h1
        obtain ⟨M, hM⟩ := h1
        exact ⟨M, fun x hx => hM _ ⟨x, hx, rfl⟩⟩
      choose M hM using hc
      rw [NormedSpace.isVonNBounded_iff']
      refine ⟨∑ k ∈ Finset.range (⌊M 0⌋₊ + 1), |M k|, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      rw [Real.norm_eq_abs, abs_abs]
      have hk : ⌊|x 0|⌋₊ ∈ Finset.range (⌊M 0⌋₊ + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hM 0 x hx)))
      calc |x ⌊|x 0|⌋₊| ≤ M ⌊|x 0|⌋₊ := hM _ x hx
        _ ≤ |M ⌊|x 0|⌋₊| := le_abs_self _
        _ ≤ _ := Finset.single_le_sum (f := fun k => |M k|) (fun i _ => abs_nonneg _) hk
    · intro h
      obtain ⟨q, ω, hq, hω, hω0, hb⟩ := h (normSeminorm ℝ ℝ) continuous_norm
      have hV : {x : ℕ → ℝ | q x < 1} ∈ 𝓝 (0 : ℕ → ℝ) :=
        (isOpen_lt hq continuous_const).mem_nhds (by simp)
      rw [nhds_pi, Filter.mem_pi] at hV
      obtain ⟨I, hI, t, ht, hsub⟩ := hV
      obtain ⟨N, hN⟩ := (hI.insert 0).exists_notMem
      have hN0 : N ≠ 0 := fun h => hN (h ▸ Set.mem_insert _ _)
      have hNI : N ∉ I := fun h => hN (Set.mem_insert_of_mem _ h)
      set e : ℕ → ℝ := Pi.single N (1 : ℝ) with he_def
      have hce : ∀ c : ℝ, c • e = Pi.single N c := by
        intro c
        ext i
        by_cases hi : i = N
        · subst hi; simp [e]
        · simp [e, hi]
      have hlt : ∀ c : ℝ, q (c • e) < 1 := by
        intro c
        rw [hce]
        apply hsub
        intro i hi
        have hiN : i ≠ N := fun h' => hNI (h' ▸ hi)
        simp only [Pi.single_apply, hiN, if_false]
        exact mem_of_mem_nhds (ht i)
      have hqe : q e = 0 := by
        by_contra hne
        have hpos : 0 < q e := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm hne)
        have h2 := hlt (2 / q e)
        rw [map_smul_eq_mul, Real.norm_of_nonneg (by positivity)] at h2
        rw [div_mul_cancel₀ _ hne] at h2
        linarith
      set R := q (Pi.single 0 (N : ℝ)) with hR
      set T : ℝ := ω R + 1 with hT
      have hTpos : 0 < T := by linarith [hω0 R]
      set x : ℕ → ℝ := Pi.single 0 (N : ℝ) + T • e with hx
      have hx0 : x 0 = N := by
        simp [x, e, Ne.symm hN0]
      have hxN : x N = T := by
        simp [x, e, hN0]
      have hqx : q x ≤ R := by
        calc q x ≤ q (Pi.single 0 (N : ℝ)) + q (T • e) := map_add_le_add _ _ _
          _ = R := by rw [map_smul_eq_mul, hqe, mul_zero, add_zero]
      have h3 := hb x trivial
      have hfx : (fun x : ℕ → ℝ => |x (⌊|x 0|⌋₊)|) x = T := by
        simp only
        rw [hx0, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N), Nat.floor_natCast, hxN,
          abs_of_pos hTpos]
      rw [hfx] at h3
      have h4 : (normSeminorm ℝ ℝ) T = T := by
        rw [coe_normSeminorm, Real.norm_of_nonneg hTpos.le]
      rw [h4] at h3
      have h5 := hω hqx
      linarith
