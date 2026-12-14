import OMAStatements.S_mo_30067

private noncomputable def h0Equiv (k : Type) [Field k] (d : ℤ) :
    LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k d) ≃ₗ[k] (Fin (d + 1).toNat → k) where
  toFun x i := x.1.1.1 (i : ℤ)
  map_add' x y := by
    ext i
    rfl
  map_smul' c x := by
    ext i
    rfl
  invFun v :=
    let f : ℤ →₀ k := ∑ i : Fin (d + 1).toNat, Finsupp.single (i : ℤ) (v i)
    have hf0 : f ∈ Finsupp.supported k k { i : ℤ | 0 ≤ i } := by
      rw [Finsupp.mem_supported]
      intro j hj
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
      by_contra hlt
      apply hj
      simp only [f, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      simp only [Set.mem_ofPred_eq] at hlt
      omega
    have hfd : f ∈ Finsupp.supported k k { i : ℤ | i ≤ d } := by
      rw [Finsupp.mem_supported]
      intro j hj
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
      by_contra hgt
      apply hj
      simp only [f, Finsupp.finsetSum_apply, Finsupp.single_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [if_neg]
      simp only [Set.mem_ofPred_eq] at hgt
      omega
    ⟨(⟨f, hf0⟩, ⟨f, hfd⟩), by
      change f - f = 0
      exact sub_self f⟩
  left_inv x := by
    rcases x with ⟨⟨⟨f, hf0⟩, ⟨g, hgd⟩⟩, hker⟩
    have hfg : f = g := sub_eq_zero.mp hker
    rw [Finsupp.mem_supported] at hf0 hgd
    have hstep : ∀ j : ℤ,
        (∑ i : Fin (d + 1).toNat, Finsupp.single (i : ℤ) (f (i : ℤ))) j = f j := by
      intro j
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
      by_cases hj0 : j < 0
      · have hfz : f j = 0 := by
          by_contra hne
          have hmem := hf0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
          simp only [Set.mem_ofPred_eq] at hmem
          omega
        rw [hfz]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [if_neg]
        omega
      · by_cases hjd : d < j
        · have hgz : g j = 0 := by
            by_contra hne
            have hmem := hgd (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
            simp only [Set.mem_ofPred_eq] at hmem
            omega
          rw [hfg, hgz]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [if_neg]
          omega
        · have hj_lt : j.toNat < (d + 1).toNat := by omega
          have hval : ((⟨j.toNat, hj_lt⟩ : Fin (d + 1).toNat) : ℤ) = j := by
            change (j.toNat : ℤ) = j
            omega
          rw [Finset.sum_eq_single ⟨j.toNat, hj_lt⟩]
          · rw [hval, if_pos rfl]
          · intro b _ hb
            rw [if_neg]
            intro hbj
            apply hb
            ext
            change (b : ℕ) = j.toNat
            omega
          · intro hmem
            exact absurd (Finset.mem_univ _) hmem
    ext j
    · exact hstep j
    · exact (hstep j).trans (congr_arg (fun u : ℤ →₀ k => u j) hfg)
  right_inv v := by
    ext i
    simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hbi
      apply hb
      ext
      omega
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

private noncomputable def h1Map (k : Type) [Field k] (d : ℤ) :
    (ℤ →₀ k) →ₗ[k] (Fin (-d - 1).toNat → k) where
  toFun h i := h (d + 1 + (i : ℤ))
  map_add' h₁ h₂ := by ext i; rfl
  map_smul' c h := by ext i; rfl

private lemma h1Map_ker (k : Type) [Field k] (d : ℤ) :
    LinearMap.ker (h1Map k d) = LinearMap.range (OMA.S_mo_30067.cechDiffP1 k d) := by
  ext h
  simp only [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hh
    let f : ℤ →₀ k := h.filter (0 ≤ ·)
    let g : ℤ →₀ k := -(h.filter (· < 0))
    have hf0 : f ∈ Finsupp.supported k k { i : ℤ | 0 ≤ i } := by
      rw [Finsupp.mem_supported]
      intro j hj
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
      by_contra hlt
      apply hj
      simp only [Set.mem_ofPred_eq] at hlt
      simp only [f, Finsupp.filter_apply, if_neg hlt]
    have hgd : g ∈ Finsupp.supported k k { i : ℤ | i ≤ d } := by
      rw [Finsupp.mem_supported]
      intro j hj
      rw [Finset.mem_coe, Finsupp.mem_support_iff] at hj
      by_contra hgt
      apply hj
      simp only [Set.mem_ofPred_eq] at hgt
      simp only [g, Finsupp.neg_apply, Finsupp.filter_apply]
      by_cases hj0 : j < 0
      · rw [if_pos hj0]
        have hidx : (j - d - 1).toNat < (-d - 1).toNat := by omega
        have h0 := congr_fun hh ⟨(j - d - 1).toNat, hidx⟩
        change h (d + 1 + ((j - d - 1).toNat : ℤ)) = 0 at h0
        have heq : d + 1 + ((j - d - 1).toNat : ℤ) = j := by omega
        rw [heq] at h0
        simp [h0]
      · simp [if_neg hj0]
    refine ⟨(⟨f, hf0⟩, ⟨g, hgd⟩), ?_⟩
    change f - g = h
    ext j
    simp only [f, g, sub_neg_eq_add, Finsupp.add_apply, Finsupp.filter_apply]
    by_cases hj0 : 0 ≤ j
    · rw [if_pos hj0, if_neg (not_lt.mpr hj0), add_zero]
    · rw [if_neg hj0, if_pos (lt_of_not_ge hj0), zero_add]
  · rintro ⟨⟨⟨f, hf0⟩, ⟨g, hgd⟩⟩, rfl⟩
    rw [Finsupp.mem_supported] at hf0 hgd
    ext i
    change (f - g) (d + 1 + (i : ℤ)) = 0
    have h1 : d + 1 + (i : ℤ) < 0 := by omega
    have h2 : d < d + 1 + (i : ℤ) := by omega
    have hfz : f (d + 1 + (i : ℤ)) = 0 := by
      by_contra hne
      have hmem := hf0 (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
      simp only [Set.mem_ofPred_eq] at hmem
      omega
    have hgz : g (d + 1 + (i : ℤ)) = 0 := by
      by_contra hne
      have hmem := hgd (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr hne))
      simp only [Set.mem_ofPred_eq] at hmem
      omega
    simp [hfz, hgz]

private lemma h1Map_surjective (k : Type) [Field k] (d : ℤ) :
    Function.Surjective (h1Map k d) := by
  intro v
  refine ⟨∑ i : Fin (-d - 1).toNat, Finsupp.single (d + 1 + (i : ℤ)) (v i), ?_⟩
  ext i
  change (∑ j : Fin (-d - 1).toNat, Finsupp.single (d + 1 + (j : ℤ)) (v j)) (d + 1 + (i : ℤ)) = v i
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro hbi
    apply hb
    ext
    omega
  · intro hmem
    exact absurd (Finset.mem_univ _) hmem

private noncomputable def h1Equiv (k : Type) [Field k] (d : ℤ) :
    ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k d)) ≃ₗ[k]
      (Fin (-d - 1).toNat → k) :=
  (Submodule.quotEquivOfEq _ _ (h1Map_ker k d).symm).trans
    (LinearMap.quotKerEquivOfSurjective (h1Map k d) (h1Map_surjective k d))

private lemma finrank_h0 (k : Type) [Field k] (d : ℤ) :
    Module.finrank k (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k d)) = (d + 1).toNat := by
  rw [(h0Equiv k d).finrank_eq, Module.finrank_fin_fun]

private lemma finrank_h1 (k : Type) [Field k] (d : ℤ) :
    Module.finrank k ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k d)) =
      (-d - 1).toNat := by
  rw [(h1Equiv k d).finrank_eq, Module.finrank_fin_fun]

theorem OMA.solution : type_of% @OMA.S_mo_30067.main := by
  intro k _ a b x y
  dsimp only
  have : Module.Finite k (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (x - a))) :=
    Module.Finite.equiv (h0Equiv k (x - a)).symm
  have : Module.Finite k ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (x - a))) :=
    Module.Finite.equiv (h1Equiv k (x - a)).symm
  have : Module.Finite k (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (y - b))) :=
    Module.Finite.equiv (h0Equiv k (y - b)).symm
  have : Module.Finite k ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (y - b))) :=
    Module.Finite.equiv (h1Equiv k (y - b)).symm
  have : Module.Free k (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (x - a))) :=
    Module.Free.of_equiv (h0Equiv k (x - a)).symm
  have : Module.Free k ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (x - a))) :=
    Module.Free.of_equiv (h1Equiv k (x - a)).symm
  have : Module.Free k (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (y - b))) :=
    Module.Free.of_equiv (h0Equiv k (y - b)).symm
  have : Module.Free k ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (y - b))) :=
    Module.Free.of_equiv (h1Equiv k (y - b)).symm
  have h00 : Module.finrank k (TensorProduct k
      (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (x - a)))
      (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (y - b)))) =
      (x - a + 1).toNat * (y - b + 1).toNat := by
    rw [Module.finrank_tensorProduct, finrank_h0, finrank_h0]
  have h01 : Module.finrank k (TensorProduct k
      (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (x - a)))
      ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (y - b))) ×
      TensorProduct k
      ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (x - a)))
      (LinearMap.ker (OMA.S_mo_30067.cechDiffP1 k (y - b)))) =
      (x - a + 1).toNat * (-(y - b) - 1).toNat + (-(x - a) - 1).toNat * (y - b + 1).toNat := by
    rw [Module.finrank_prod, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      finrank_h0, finrank_h1, finrank_h1, finrank_h0]
  have h11 : Module.finrank k (TensorProduct k
      ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (x - a)))
      ((ℤ →₀ k) ⧸ LinearMap.range (OMA.S_mo_30067.cechDiffP1 k (y - b)))) =
      (-(x - a) - 1).toNat * (-(y - b) - 1).toNat := by
    rw [Module.finrank_tensorProduct, finrank_h1, finrank_h1]
  refine ⟨h00, h01, h11, ?_⟩
  rw [h00, h01, h11]
  have hm : ((x - a + 1).toNat : ℤ) - ((-(x - a) - 1).toNat : ℤ) = x - a + 1 := by omega
  have hn : ((y - b + 1).toNat : ℤ) - ((-(y - b) - 1).toNat : ℤ) = y - b + 1 := by omega
  push_cast
  nlinarith
