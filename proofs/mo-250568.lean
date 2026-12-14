import OMAStatements.S_mo_250568

private lemma eval_eq_of_eventually_eq_cofinite {f g : ℂ → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ᶠ z in Filter.cofinite, f z = g z) (z₀ : ℂ) :
    f z₀ = g z₀ := by
  have hnhds : ∀ᶠ z in nhdsWithin z₀ {z₀}ᶜ, f z = g z := by
    rw [Filter.eventually_cofinite] at h
    have hmem : ({z | f z ≠ g z} \ {z₀})ᶜ ∈ nhdsWithin z₀ {z₀}ᶜ := by
      have hfin : ({z | f z ≠ g z} \ {z₀}).Finite := h.diff
      have hcl : IsClosed ({z | f z ≠ g z} \ {z₀}) := hfin.isClosed
      have hnotmem : z₀ ∉ ({z | f z ≠ g z} \ {z₀}) := fun hmem => hmem.2 rfl
      exact nhdsWithin_le_nhds (hcl.isOpen_compl.mem_nhds hnotmem)
    filter_upwards [hmem, self_mem_nhdsWithin] with z hz hne
    by_contra hne_fg
    exact hz ⟨hne_fg, hne⟩
  have htf : Filter.Tendsto f (nhdsWithin z₀ {z₀}ᶜ) (nhds (f z₀)) :=
    hf.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htg : Filter.Tendsto g (nhdsWithin z₀ {z₀}ᶜ) (nhds (g z₀)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have htf' : Filter.Tendsto f (nhdsWithin z₀ {z₀}ᶜ) (nhds (g z₀)) :=
    htg.congr' (hnhds.mono fun _ h => h.symm)
  exact tendsto_nhds_unique htf htf'

theorem OMA.solution : type_of% @OMA.S_mo_250568.main := by
  intro p q hq g hg hagree
  let d := EuclideanDomain.gcd p q
  have hd_dvd_p : d ∣ p := EuclideanDomain.gcd_dvd_left p q
  have hd_dvd_q : d ∣ q := EuclideanDomain.gcd_dvd_right p q
  rcases hd_dvd_p with ⟨p₁, hp₁⟩
  rcases hd_dvd_q with ⟨q₁, hq₁⟩
  have hd_ne : d ≠ 0 := by
    intro hd0
    rw [hd0, zero_mul] at hq₁
    exact hq hq₁
  have hq₁_ne : q₁ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hq₁
    exact hq hq₁
  have hmul : ∀ᶠ z in Filter.cofinite, g z * q₁.eval z = p₁.eval z := by
    have hfin : {z : ℂ | q.eval z = 0}.Finite := by
      have := q.roots.toFinset.finite_toSet
      refine this.subset ?_
      intro z hz
      simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq,
        Polynomial.IsRoot.def]
      exact hz
    rw [Filter.eventually_cofinite]
    refine hfin.subset ?_
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    by_contra hqz
    apply hz
    have hdz : d.eval z ≠ 0 := by
      intro h0
      apply hqz
      rw [hq₁, Polynomial.eval_mul, h0, zero_mul]
    have hq₁z : q₁.eval z ≠ 0 := by
      intro h0
      apply hqz
      rw [hq₁, Polynomial.eval_mul, h0, mul_zero]
    rw [hagree z hqz, hp₁, hq₁, Polynomial.eval_mul, Polynomial.eval_mul]
    field_simp [hdz, hq₁z]
  have hmul_all : ∀ z : ℂ, g z * q₁.eval z = p₁.eval z :=
    eval_eq_of_eventually_eq_cofinite (hg.mul q₁.continuous) p₁.continuous hmul
  have hq₁_deg : q₁.natDegree = 0 := by
    by_contra hdeg
    have hpos : 0 < q₁.degree := by
      rw [Polynomial.degree_eq_natDegree hq₁_ne]
      exact_mod_cast Nat.pos_of_ne_zero hdeg
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root q₁ (ne_of_gt hpos)
    rw [Polynomial.IsRoot.def] at hz₀
    have hp₁z₀ : p₁.eval z₀ = 0 := by
      have h := hmul_all z₀
      rw [hz₀, mul_zero] at h
      exact h.symm
    have hdvd_p₁ : Polynomial.X - Polynomial.C z₀ ∣ p₁ :=
      Polynomial.dvd_iff_isRoot.mpr hp₁z₀
    have hdvd_q₁ : Polynomial.X - Polynomial.C z₀ ∣ q₁ :=
      Polynomial.dvd_iff_isRoot.mpr hz₀
    have hdvd_d : d * (Polynomial.X - Polynomial.C z₀) ∣ d := by
      apply EuclideanDomain.dvd_gcd
      · rw [hp₁]
        exact mul_dvd_mul_left d hdvd_p₁
      · rw [hq₁]
        exact mul_dvd_mul_left d hdvd_q₁
    rcases hdvd_d with ⟨u, hu⟩
    have h1 : (Polynomial.X - Polynomial.C z₀) * u = 1 := by
      apply mul_left_cancel₀ hd_ne
      rw [mul_one, ← mul_assoc, ← hu]
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h1
      exact zero_ne_one h1
    have hdeg1 := congr_arg Polynomial.natDegree h1
    rw [Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero z₀) hu_ne,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_one] at hdeg1
    omega
  let c : ℂ := q₁.coeff 0
  have hq₁_eq : q₁ = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hq₁_deg
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hq₁_ne
    rw [hq₁_eq, h0, map_zero]
  refine ⟨Polynomial.C c⁻¹ * p₁, ?_, ?_⟩
  · rw [hp₁, hq₁, hq₁_eq]
    calc d * p₁ = d * p₁ * Polynomial.C (c * c⁻¹) := by
          rw [mul_inv_cancel₀ hc_ne, map_one, mul_one]
      _ = d * Polynomial.C c * (Polynomial.C c⁻¹ * p₁) := by
          rw [map_mul]; ring
  · intro z
    have h := hmul_all z
    rw [hq₁_eq, Polynomial.eval_C] at h
    rw [Polynomial.eval_mul, Polynomial.eval_C]
    calc g z = (g z * c) * c⁻¹ := by field_simp [hc_ne]
      _ = p₁.eval z * c⁻¹ := by rw [h]
      _ = c⁻¹ * p₁.eval z := mul_comm _ _
