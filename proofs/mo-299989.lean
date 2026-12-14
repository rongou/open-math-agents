import OMAStatements.S_mo_299989

open OMA.S_mo_299989

private lemma antiNef_pos_all {n : ℕ} (M : IntersectionMatrix n) {z : Fin n → ℕ}
    (hz : IsAntiNef M z) : ∀ i, 1 ≤ z i := by
  obtain ⟨⟨i0, hi0⟩, hle⟩ := hz
  have hstep : ∀ a b : Fin n, (a ≠ b ∧ 0 < M.mat a b) → 0 < z a → 0 < z b := by
    intro a b ⟨hab, hpos⟩ hza
    by_contra hzb
    have hzb0 : z b = 0 := Nat.eq_zero_of_not_pos hzb
    have hsum := hle b
    have hge : M.mat b a * (z a : ℤ) ≤ ∑ i, M.mat b i * (z i : ℤ) := by
      have hterm : ∀ i : Fin n, i ≠ a → 0 ≤ M.mat b i * (z i : ℤ) := by
        intro i hia
        by_cases hbi : b = i
        · subst hbi; simp [hzb0]
        · exact mul_nonneg (M.nonneg_off_diag b i hbi) (Nat.cast_nonneg _)
      calc M.mat b a * (z a : ℤ)
          = ∑ i ∈ ({a} : Finset (Fin n)), M.mat b i * (z i : ℤ) := by simp
        _ ≤ ∑ i ∈ Finset.univ, M.mat b i * (z i : ℤ) := by
            apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            intro i _ hi
            exact hterm i (by simpa using hi)
    have hgt : 0 < M.mat b a * (z a : ℤ) := by
      rw [M.symm b a]
      exact mul_pos hpos (Nat.cast_pos.mpr hza)
    omega
  intro j
  have hreach := M.connected i0 j
  suffices 0 < z j by omega
  induction hreach with
  | refl => exact hi0
  | tail _ hrel ih => exact hstep _ _ hrel ih

private lemma antiNef_min {n : ℕ} (M : IntersectionMatrix n) {z w : Fin n → ℕ}
    (hz : IsAntiNef M z) (hw : IsAntiNef M w) :
    IsAntiNef M (fun i => min (z i) (w i)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i0, _⟩ := hz.1
    refine ⟨i0, ?_⟩
    have h1 := antiNef_pos_all M hz i0
    have h2 := antiNef_pos_all M hw i0
    exact lt_min (by omega) (by omega)
  · intro j
    by_cases h : z j ≤ w j
    · have hminj : min (z j) (w j) = z j := min_eq_left h
      calc ∑ i, M.mat j i * ((min (z i) (w i) : ℕ) : ℤ)
          ≤ ∑ i, M.mat j i * (z i : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hji : j = i
            · subst hji; rw [hminj]
            · exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (min_le_left _ _))
                (M.nonneg_off_diag j i hji)
        _ ≤ 0 := hz.2 j
    · have hminj : min (z j) (w j) = w j := min_eq_right (le_of_not_ge h)
      calc ∑ i, M.mat j i * ((min (z i) (w i) : ℕ) : ℤ)
          ≤ ∑ i, M.mat j i * (w i : ℤ) := by
            apply Finset.sum_le_sum
            intro i _
            by_cases hji : j = i
            · subst hji; rw [hminj]
            · exact mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (min_le_right _ _))
                (M.nonneg_off_diag j i hji)
        _ ≤ 0 := hw.2 j

private lemma exists_antiNef {n : ℕ} (hn : 0 < n) (M : IntersectionMatrix n) :
    ∃ z : Fin n → ℕ, IsAntiNef M z := by
  -- Define the linear map L(v)_i = ∑ j, (-M_{ij}) * v_j over ℚ
  let A : Matrix (Fin n) (Fin n) ℚ := fun i j => -(M.mat i j : ℚ)
  have hpos : ∀ v : Fin n → ℚ, v ≠ 0 → 0 < ∑ i, ∑ j, v i * A i j * v j := by
    intro v hv
    have h := M.neg_def v hv
    have heq : (∑ i, ∑ j, v i * A i j * v j) = -(∑ i, ∑ j, v i * (M.mat i j : ℚ) * v j) := by
      simp [A, Finset.sum_neg_distrib]
    linarith
  -- A.mulVecLin is injective, hence surjective on finite-dimensional ℚ^n
  have hinj : Function.Injective A.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hgt := hpos v hne
    have hzero : (∑ i, ∑ j, v i * A i j * v j) = 0 := by
      have : ∀ i, ∑ j, A i j * v j = 0 := fun i => congrFun hv i
      calc ∑ i, ∑ j, v i * A i j * v j
          = ∑ i, v i * ∑ j, A i j * v j := by
            congr 1; ext i; rw [Finset.mul_sum]; congr 1; ext j; ring
        _ = 0 := by simp [this]
    linarith
  have hsurj : Function.Surjective A.mulVecLin :=
    LinearMap.surjective_of_injective hinj
  obtain ⟨v, hv⟩ := hsurj (fun _ => (1 : ℚ))
  -- Show v ≥ 0 entrywise using v = v⁺ - v⁻
  have hv_nonneg : ∀ i, 0 ≤ v i := by
    let vp : Fin n → ℚ := fun i => max (v i) 0
    let vm : Fin n → ℚ := fun i => max (-v i) 0
    have hv_split : ∀ i, v i = vp i - vm i := by
      intro i
      simp only [vp, vm]
      rcases le_total (v i) 0 with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    have hvm_nonneg : ∀ i, 0 ≤ vm i := fun i => le_max_right _ _
    have hvp_nonneg : ∀ i, 0 ≤ vp i := fun i => le_max_right _ _
    have hcross : ∑ i, ∑ j, vm i * A i j * vp j ≤ 0 := by
      apply Finset.sum_nonpos
      intro i _
      apply Finset.sum_nonpos
      intro j _
      by_cases hij : i = j
      · subst hij
        have hmul0 : vm i * vp i = 0 := by
          simp only [vm, vp]
          rcases le_total (v i) 0 with h | h
          · rw [max_eq_right h]; ring
          · rw [max_eq_right (by linarith : -v i ≤ 0)]; ring
        have : vm i * A i i * vp i = (vm i * vp i) * A i i := by ring
        rw [this, hmul0, zero_mul]
      · have hA : A i j ≤ 0 := by
          simp only [A]
          have := M.nonneg_off_diag i j hij
          exact_mod_cast Int.neg_nonpos_of_nonneg this
        have h1 : 0 ≤ vm i * vp j := mul_nonneg (hvm_nonneg i) (hvp_nonneg j)
        have : vm i * A i j * vp j = (vm i * vp j) * A i j := by ring
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos h1 hA
    have hquad_le : ∑ i, ∑ j, vm i * A i j * vm j ≤ 0 := by
      have h1 : 0 ≤ ∑ i, vm i * (1 : ℚ) := Finset.sum_nonneg fun i _ => by
        simpa using hvm_nonneg i
      have h2 : ∑ i, vm i * (1 : ℚ) = ∑ i, ∑ j, vm i * A i j * v j := by
        congr 1; ext i
        have hvi : ∑ j, A i j * v j = 1 := congrFun hv i
        rw [← hvi, Finset.mul_sum]
        congr 1; ext j; ring
      have h3 : (∑ i, ∑ j, vm i * A i j * v j) =
          (∑ i, ∑ j, vm i * A i j * vp j) - (∑ i, ∑ j, vm i * A i j * vm j) := by
        rw [← Finset.sum_sub_distrib]
        congr 1; ext i
        rw [← Finset.sum_sub_distrib]
        congr 1; ext j
        rw [hv_split j]; ring
      linarith
    have hvm_zero : vm = 0 := by
      by_contra hne
      have := hpos vm hne
      linarith
    intro i
    have h0 : vm i = 0 := congrFun hvm_zero i
    have : -v i ≤ 0 := h0 ▸ le_max_left (-v i) 0
    linarith
  -- Clear denominators of v to get z : Fin n → ℕ
  let D : ℕ := ∏ i : Fin n, (v i).den
  have hD_pos : 0 < D := Finset.prod_pos fun i _ => (v i).pos
  have hD_dvd : ∀ i, (v i).den ∣ D := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
  let z : Fin n → ℕ := fun i => (v i).num.toNat * (D / (v i).den)
  have hz_cast : ∀ i, (z i : ℚ) = (D : ℚ) * v i := by
    intro i
    have hnum_nonneg : 0 ≤ (v i).num := Rat.num_nonneg.mpr (hv_nonneg i)
    have htoNat : ((v i).num.toNat : ℚ) = ((v i).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nonneg
    have hmul_den : ((D / (v i).den : ℕ) : ℚ) * ((v i).den : ℚ) = (D : ℚ) := by
      exact_mod_cast Nat.div_mul_cancel (hD_dvd i)
    have hv_eq : v i = ((v i).num : ℚ) / ((v i).den : ℚ) := (Rat.num_div_den (v i)).symm
    have hden_ne : ((v i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (v i).den_nz
    simp only [z, Nat.cast_mul, htoNat]
    conv_rhs => rw [hv_eq]
    field_simp [hden_ne]
    linear_combination ((v i).num : ℚ) * hmul_den
  refine ⟨z, ?_, ?_⟩
  · -- z is nonzero because A * v = 1 ≠ 0
    by_contra hall
    push Not at hall
    have hz0 : ∀ i, z i = 0 := fun i => Nat.eq_zero_of_le_zero (hall i)
    have hv0 : ∀ i, v i = 0 := by
      intro i
      have h1 := hz_cast i
      rw [hz0 i, Nat.cast_zero] at h1
      have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hD_pos)
      exact (mul_eq_zero.mp h1.symm).resolve_left hD_ne
    have h0 : ∑ j, A ⟨0, hn⟩ j * v j = 1 := congrFun hv ⟨0, hn⟩
    simp [hv0] at h0
  · intro j
    have hq : (∑ i, (M.mat j i : ℚ) * (z i : ℚ)) = -(D : ℚ) := by
      have h1 : ∑ i, A j i * v i = 1 := congrFun hv j
      calc ∑ i, (M.mat j i : ℚ) * (z i : ℚ)
          = ∑ i, (M.mat j i : ℚ) * ((D : ℚ) * v i) := by
            congr 1; ext i; rw [hz_cast i]
        _ = -(D : ℚ) * ∑ i, A j i * v i := by
            rw [Finset.mul_sum]; congr 1; ext i; simp only [A]; ring
        _ = -(D : ℚ) := by rw [h1, mul_one]
    have hq_le : (∑ i, (M.mat j i : ℚ) * (z i : ℚ)) ≤ 0 := by
      rw [hq]
      exact neg_nonpos.mpr (Nat.cast_nonneg D)
    exact_mod_cast hq_le

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_299989.main := by
  intro n hn M
  -- Minimize ∑ i, z i over all anti-nef cycles
  have hex : ∃ k : ℕ, ∃ z : Fin n → ℕ, IsAntiNef M z ∧ (∑ i, z i) = k := by
    obtain ⟨z, hz⟩ := exists_antiNef hn M
    exact ⟨∑ i, z i, z, hz, rfl⟩
  let k0 := Nat.find hex
  obtain ⟨z0, hz0, hsum0⟩ := Nat.find_spec hex
  have hmin : ∀ w : Fin n → ℕ, IsAntiNef M w → ∀ i, z0 i ≤ w i := by
    intro w hw i
    by_contra hlt
    push Not at hlt
    let u : Fin n → ℕ := fun j => min (z0 j) (w j)
    have hu : IsAntiNef M u := antiNef_min M hz0 hw
    have hsum_lt : ∑ j, u j < ∑ j, z0 j := by
      apply Finset.sum_lt_sum
      · intro j _; exact min_le_left _ _
      · exact ⟨i, Finset.mem_univ i, min_lt_of_right_lt hlt⟩
    have hle_k0 : k0 ≤ ∑ j, u j := Nat.find_min' hex ⟨u, hu, rfl⟩
    omega
  refine ⟨z0, ⟨hz0, antiNef_pos_all M hz0, hmin⟩, ?_⟩
  intro z' ⟨hz', _, hmin'⟩
  funext i
  exact le_antisymm (hmin' z0 hz0 i) (hmin z' hz' i)
