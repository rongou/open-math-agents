import OMAStatements.S_mo_300048

open OMA.S_mo_300048 (Space)

private theorem vertex_le {V : Type} {p : V → Space} {s : Finset V}
    {l : Space →ₗ[ℝ] ℝ} {b : ℝ} (heq : ∀ k ∈ s, l (p k) = b)
    (hlt : ∀ k ∉ s, l (p k) < b) (k : V) : l (p k) ≤ b := by
  by_cases hk : k ∈ s
  · exact (heq k hk).le
  · exact (hlt k hk).le

private theorem hull_le {V : Type} {p : V → Space} {l : Space →ₗ[ℝ] ℝ} {b : ℝ}
    (h : ∀ k, l (p k) ≤ b) {x : Space} (hx : x ∈ convexHull ℝ (Set.range p)) :
    l x ≤ b :=
  convexHull_min (by rintro _ ⟨k, rfl⟩; exact h k) (convex_halfSpace_le l.isLinear b) hx

theorem OMA.solution : type_of% @OMA.S_mo_300048.main := by
  intro V _ _ p _ F _ _ hsecond o ho hplane hcones i j
  constructor
  · rintro ⟨hij, s, hs, his, hjs⟩
    obtain ⟨u, hu, hsu⟩ := hsecond s hs i his j hjs hij
    have mem_both (k : V) : k ∈ s ∧ k ∈ u ↔ k = i ∨ k = j := by
      simpa only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] using
        Finset.ext_iff.mp hsu k
    obtain ⟨l, a, hlo, hls, hlt⟩ := hplane s hs
    obtain ⟨m, b, hmo, hmu, hmt⟩ := hplane u hu
    have sum_i : (l + m) (p i) = a + b := by
      rw [LinearMap.add_apply, hls i his, hmu i ((mem_both i).mpr (Or.inl rfl)).2]
    have sum_j : (l + m) (p j) = a + b := by
      rw [LinearMap.add_apply, hls j hjs, hmu j ((mem_both j).mpr (Or.inr rfl)).2]
    refine ⟨hij, l + m, a + b, ?_, sum_i, sum_j, ?_⟩
    · intro hzero
      have sum_o : (l + m) o < a + b := add_lt_add hlo hmo
      simp only [hzero, LinearMap.zero_apply] at sum_o sum_i
      exact sum_o.ne sum_i
    · intro k hki hkj
      rw [LinearMap.add_apply]
      by_cases hks : k ∈ s
      · have hku : k ∉ u := fun hku => ((mem_both k).mp ⟨hks, hku⟩).elim hki hkj
        exact add_lt_add_of_le_of_lt (hls k hks).le (hmt k hku)
      · exact add_lt_add_of_lt_of_le (hlt k hks) (vertex_le hmu hmt k)
  · rintro ⟨hij, l, a, hl, hli, hlj, hlt⟩
    have hle (k : V) : l (p k) ≤ a := by
      by_cases hki : k = i
      · simpa only [hki] using hli.le
      by_cases hkj : k = j
      · simpa only [hkj] using hlj.le
      · exact (hlt k hki hkj).le
    have hlo : l o < a := by
      have hopen : IsOpen (l '' interior (convexHull ℝ (Set.range p))) :=
        l.isOpenMap_of_finiteDimensional (LinearMap.surjective hl) _ isOpen_interior
      have hsub : l '' interior (convexHull ℝ (Set.range p)) ⊆ Set.Iic a := by
        rintro _ ⟨x, hx, rfl⟩
        exact hull_le hle (interior_subset hx)
      have hmem : l o ∈ interior (Set.Iic a) :=
        interior_maximal hsub hopen ⟨o, ho, rfl⟩
      simpa only [interior_Iic, Set.mem_Iio] using hmem
    let mid := midpoint ℝ (p i) (p j)
    have map_mid (f : Space →ₗ[ℝ] ℝ) : f mid + f mid = f (p i) + f (p j) := by
      simpa only [map_add] using congrArg f (midpoint_add_self (R := ℝ) (p i) (p j))
    have hlmid : l mid = a := by linarith [map_mid l]
    have hdir : mid - o ≠ 0 := by
      intro heq
      have h := congrArg l (sub_eq_zero.mp heq)
      linarith
    obtain ⟨s, hs, t, ht, hx⟩ := hcones (mid - o) hdir
    obtain ⟨m, b, hmo, hms, hmt⟩ := hplane s hs
    have hlx : l (o + t • (mid - o)) ≤ a :=
      hull_le hle (convexHull_mono (Set.image_subset_range p _) hx)
    have hmx : m (o + t • (mid - o)) = b :=
      convexHull_min (by rintro _ ⟨k, hk, rfl⟩; exact hms k hk)
        (convex_hyperplane m.isLinear b) hx
    have hmi := vertex_le hms hmt i
    have hmj := vertex_le hms hmt j
    have hmmid : m mid ≤ b := by linarith [map_mid m]
    -- The edge and triangle supporting planes give opposite bounds on the ray parameter.
    simp only [map_add, map_smul, map_sub, smul_eq_mul] at hlx hmx
    rw [hlmid] at hlx
    have hupper : t * (a - l o) ≤ 1 * (a - l o) := by linarith
    have hlower : 1 * (b - m o) ≤ t * (b - m o) := by
      have h := mul_le_mul_of_nonneg_left (sub_le_sub_right hmmid (m o)) ht.le
      linarith
    have ht_eq : t = 1 := le_antisymm
      ((mul_le_mul_iff_left₀ (sub_pos.mpr hlo)).mp hupper)
      ((mul_le_mul_iff_left₀ (sub_pos.mpr hmo)).mp hlower)
    rw [ht_eq] at hmx
    have hmi_eq : m (p i) = b := by linarith [map_mid m]
    have hmj_eq : m (p j) = b := by linarith [map_mid m]
    refine ⟨hij, s, hs, ?_, ?_⟩
    · by_contra hi
      exact (hmt i hi).ne hmi_eq
    · by_contra hj
      exact (hmt j hj).ne hmj_eq
