import OMAStatements.S_mo_209502
open Polynomial

private lemma isPrimitiveRoot_sq_div_gcd {ζ : ℂ} {k : ℕ} (hk : 0 < k)
    (hζ : IsPrimitiveRoot ζ k) :
    IsPrimitiveRoot (ζ ^ 2) (k / Nat.gcd k 2) := by
  by_cases h2 : 2 ∣ k
  · have hgcd : Nat.gcd k 2 = 2 := Nat.gcd_eq_right h2
    rw [hgcd]
    obtain ⟨m, hm⟩ := h2
    have hm_eq : k / 2 = m := by omega
    rw [hm_eq]
    exact hζ.pow hk hm
  · have hcop : Nat.Coprime 2 k := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2
    have hgcd : Nat.gcd k 2 = 1 := hcop.symm.gcd_eq_one
    rw [hgcd, Nat.div_one]
    exact hζ.pow_of_coprime 2 hcop

private lemma totient_le_two_mul_div_gcd (k : ℕ) :
    (¬ (4 ∣ k) → k.totient = (k / Nat.gcd k 2).totient) ∧
    k.totient ≤ 2 * (k / Nat.gcd k 2).totient := by
  by_cases h2 : 2 ∣ k
  · have hgcd : Nat.gcd k 2 = 2 := Nat.gcd_eq_right h2
    rw [hgcd]
    obtain ⟨m, rfl⟩ := h2
    have hdiv : 2 * m / 2 = m := by omega
    rw [hdiv]
    have htot := Nat.totient_gcd_mul_totient_mul 2 m
    simp only [Nat.totient_two, one_mul] at htot
    by_cases hm2 : 2 ∣ m
    · have hg : Nat.gcd 2 m = 2 := Nat.gcd_eq_left hm2
      rw [hg, Nat.totient_two, one_mul] at htot
      constructor
      · intro h4
        exfalso
        apply h4
        obtain ⟨j, rfl⟩ := hm2
        exact ⟨j, by ring⟩
      · omega
    · have hcop : Nat.Coprime 2 m := Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr hm2
      rw [hcop.gcd_eq_one, Nat.totient_one, one_mul, mul_one] at htot
      constructor
      · intro _; exact htot
      · omega
  · have hcop : Nat.Coprime k 2 := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr h2).symm
    rw [hcop.gcd_eq_one, Nat.div_one]
    exact ⟨fun _ => rfl, by omega⟩

private lemma minpoly_natDegree_primitiveRoot {ξ : ℂ} {m : ℕ} (hm : 0 < m)
    (hξ : IsPrimitiveRoot ξ m) :
    (minpoly ℚ ξ).natDegree = m.totient := by
  have : NeZero m := ⟨hm.ne'⟩
  have hroot : (cyclotomic m ℚ).aeval ξ = 0 := by
    have h1 : (cyclotomic m ℂ).IsRoot ξ :=
      (isRoot_cyclotomic_iff).2 hξ
    simpa [aeval_def, eval₂_eq_eval_map] using h1
  have hirr : Irreducible (cyclotomic m ℚ) :=
    cyclotomic.irreducible_rat hm
  have hmon : (cyclotomic m ℚ).Monic := cyclotomic.monic m ℚ
  have hmin : minpoly ℚ ξ = cyclotomic m ℚ :=
    (minpoly.eq_of_irreducible_of_monic hirr hroot hmon).symm
  rw [hmin, natDegree_cyclotomic]

theorem OMA.solution : type_of% @OMA.S_mo_209502.main := by
  intro p hp k hk ζ hζ r hr hroot
  have hmain3 : 3 ≤ k →
      2 ≤ p.natDegree ∧ (k / Nat.gcd k 2).totient ≤ p.natDegree * (p.natDegree - 1) := by
    intro hk3
    let α : ℂ := ζ * (r : ℂ)
    let β : ℂ := star α
    have hζ_norm : ‖ζ‖ = 1 := by
      have hpow : ‖ζ‖ ^ k = 1 := by
        rw [← norm_pow, hζ.pow_eq_one, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) hk.ne').1 hpow
    have hζ_conj : star ζ = ζ⁻¹ := by
      have hmul : ζ * star ζ = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_norm]
        norm_num
      exact eq_inv_of_mul_eq_one_right hmul
    have hβ_eq : β = ζ⁻¹ * (r : ℂ) := by
      simp only [β, α, star_mul, Complex.star_def, Complex.conj_ofReal, hζ_conj]
      ring
    have hα_ne_β : α ≠ β := by
      intro heq
      rw [hβ_eq] at heq
      have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      have hζeq : ζ = ζ⁻¹ := mul_right_cancel₀ hrC heq
      have hsq : ζ ^ 2 = 1 := by
        calc ζ ^ 2 = ζ * ζ := sq ζ
          _ = ζ * ζ⁻¹ := by nth_rw 2 [hζeq]
          _ = 1 := mul_inv_cancel₀ (hζ.ne_zero hk.ne')
      have hdvd : k ∣ 2 := hζ.dvd_of_pow_eq_one 2 hsq
      have hle : k ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    have hroot_β : aeval β p = 0 := by
      have hconj : aeval (star α) p = star (aeval α p) := by
        simp [aeval_def, eval₂_eq_sum_range, star_sum, star_pow]
      rw [show β = star α from rfl, hconj, hroot, star_zero]
    have hd2 : 2 ≤ p.natDegree := by
      let pC : Polynomial ℂ := p.map (algebraMap ℤ ℂ)
      have hpC_mon : pC.Monic := hp.map (algebraMap ℤ ℂ)
      have hpC_ne : pC ≠ 0 := hpC_mon.ne_zero
      have hαC : α ∈ pC.roots := (mem_roots hpC_ne).2 (by
        rw [IsRoot, eval_map]
        simpa [aeval_def] using hroot)
      have hβC : β ∈ pC.roots := (mem_roots hpC_ne).2 (by
        rw [IsRoot, eval_map]
        simpa [aeval_def] using hroot_β)
      have hsub : ({α, β} : Finset ℂ).val ≤ pC.roots := by
        rw [Multiset.le_iff_subset (by simp [hα_ne_β])]
        intro x hx
        simp only [Finset.mem_val, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : 2 ≤ pC.roots.card := by
        have h1 := Multiset.card_le_card hsub
        have h2 : ({α, β} : Finset ℂ).val.card = 2 := by
          rw [Finset.card_val, Finset.card_pair hα_ne_β]
        exact h2 ▸ h1
      have hdeg : pC.natDegree = p.natDegree := hp.natDegree_map (algebraMap ℤ ℂ)
      exact hdeg ▸ hcard.trans (card_roots' pC)
    refine ⟨hd2, ?_⟩
    let K₁ := IntermediateField.adjoin ℚ ({α} : Set ℂ)
    let K₂ := IntermediateField.adjoin K₁ ({β} : Set ℂ)
    let pQ : Polynomial ℚ := p.map (algebraMap ℤ ℚ)
    have hpQ_mon : pQ.Monic := hp.map (algebraMap ℤ ℚ)
    have hpQ_root : aeval α pQ = 0 := by
      have hcomp : (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = algebraMap ℤ ℂ :=
        Subsingleton.elim _ _
      rw [aeval_def, eval₂_map, hcomp]
      exact hroot
    have hα_int : IsIntegral ℚ α := ⟨pQ, hpQ_mon, hpQ_root⟩
    have hα_min_dvd : minpoly ℚ α ∣ pQ := minpoly.dvd ℚ α hpQ_root
    have hfin₁ : Module.finrank ℚ K₁ ≤ p.natDegree := by
      rw [IntermediateField.adjoin.finrank hα_int]
      calc (minpoly ℚ α).natDegree ≤ pQ.natDegree :=
            natDegree_le_of_dvd hα_min_dvd hpQ_mon.ne_zero
        _ = p.natDegree := hp.natDegree_map (algebraMap ℤ ℚ)
    let α₁ : K₁ := ⟨α, IntermediateField.subset_adjoin ℚ ({α} : Set ℂ) rfl⟩
    let p₁ : Polynomial K₁ := p.map (algebraMap ℤ K₁)
    have hp₁_mon : p₁.Monic := hp.map (algebraMap ℤ K₁)
    have hp₁_deg : p₁.natDegree = p.natDegree := hp.natDegree_map (algebraMap ℤ K₁)
    have hα₁_root : p₁.IsRoot α₁ := by
      have hcoe : algebraMap K₁ ℂ (p₁.eval α₁) = 0 := by
        have hcomp : (algebraMap K₁ ℂ).comp (algebraMap ℤ K₁) = algebraMap ℤ ℂ :=
          Subsingleton.elim _ _
        rw [eval_map, hom_eval₂, hcomp]
        exact hroot
      exact (FaithfulSMul.algebraMap_eq_zero_iff K₁ ℂ).mp hcoe
    obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr hα₁_root
    have hq_ne : q ≠ 0 := by
      intro hq0
      rw [hq0, mul_zero] at hq
      exact hp₁_mon.ne_zero hq
    have hq_deg : q.natDegree = p.natDegree - 1 := by
      have hdeg := congrArg natDegree hq
      rw [hp₁_deg, natDegree_mul (X_sub_C_ne_zero α₁) hq_ne,
        natDegree_X_sub_C] at hdeg
      omega
    have hq_mon : q.Monic := by
      have hmon : ((X - C α₁) * q).Monic := hq ▸ hp₁_mon
      exact (monic_X_sub_C α₁).of_mul_monic_left hmon
    have hq_root_β : aeval β q = 0 := by
      have hprod : aeval β p₁ = 0 := by
        have hcomp : (algebraMap K₁ ℂ).comp (algebraMap ℤ K₁) = algebraMap ℤ ℂ :=
          Subsingleton.elim _ _
        rw [aeval_def, eval₂_map, hcomp]
        exact hroot_β
      rw [hq, map_mul, aeval_sub, aeval_X, aeval_C] at hprod
      have hsub_ne : β - (algebraMap K₁ ℂ) α₁ ≠ 0 := sub_ne_zero.mpr hα_ne_β.symm
      exact (mul_eq_zero.mp hprod).resolve_left hsub_ne
    have hβ_int : IsIntegral K₁ β := ⟨q, hq_mon, hq_root_β⟩
    have hβ_min_dvd : minpoly K₁ β ∣ q := minpoly.dvd K₁ β hq_root_β
    have hfin₂ : Module.finrank K₁ K₂ ≤ p.natDegree - 1 := by
      rw [IntermediateField.adjoin.finrank hβ_int, ← hq_deg]
      exact natDegree_le_of_dvd hβ_min_dvd hq_ne
    have : FiniteDimensional ℚ K₁ := IntermediateField.adjoin.finiteDimensional hα_int
    have : FiniteDimensional K₁ K₂ := IntermediateField.adjoin.finiteDimensional hβ_int
    have : FiniteDimensional ℚ K₂ := Module.Finite.trans K₁ K₂
    have hfin_tot : Module.finrank ℚ K₂ ≤ p.natDegree * (p.natDegree - 1) := by
      rw [← Module.finrank_mul_finrank ℚ K₁ K₂]
      exact Nat.mul_le_mul hfin₁ hfin₂
    have hα_K₂ : α ∈ K₂ := by
      change α ∈ (K₂ : Set ℂ)
      exact K₂.algebraMap_mem α₁
    have hβ_K₂ : β ∈ K₂ := IntermediateField.subset_adjoin K₁ ({β} : Set ℂ) rfl
    have hζ2_K₂ : ζ ^ 2 ∈ K₂ := by
      have hdiv : α / β = ζ ^ 2 := by
        dsimp only [α]
        rw [hβ_eq]
        have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
        have hζ0 : ζ ≠ 0 := hζ.ne_zero hk.ne'
        field_simp [hrC, hζ0]
      rw [← hdiv]
      exact div_mem hα_K₂ hβ_K₂
    let ξ : K₂ := ⟨ζ ^ 2, hζ2_K₂⟩
    have hm_pos : 0 < k / Nat.gcd k 2 :=
      Nat.div_pos (Nat.gcd_le_left 2 hk) (Nat.gcd_pos_of_pos_left 2 hk)
    have hξ_prim : IsPrimitiveRoot (ζ ^ 2) (k / Nat.gcd k 2) :=
      isPrimitiveRoot_sq_div_gcd hk hζ
    have hmin_eq : minpoly ℚ ξ = minpoly ℚ (ζ ^ 2) :=
      (minpoly.algHom_eq (K₂.val.restrictScalars ℚ) Subtype.coe_injective ξ).symm
    have hdeg_le : (minpoly ℚ (ζ ^ 2)).natDegree ≤ Module.finrank ℚ K₂ := by
      rw [← hmin_eq]
      exact minpoly.natDegree_le ξ
    rw [minpoly_natDegree_primitiveRoot hm_pos hξ_prim] at hdeg_le
    exact hdeg_le.trans hfin_tot
  refine ⟨hmain3, ?_, ?_⟩
  · intro hk3 h4
    have htot := (totient_le_two_mul_div_gcd k).1 h4
    rw [htot]
    exact (hmain3 hk3).2
  · by_cases hk3 : 3 ≤ k
    · have hmul := (totient_le_two_mul_div_gcd k).2.trans (Nat.mul_le_mul_left 2 (hmain3 hk3).2)
      rw [← Nat.mul_assoc] at hmul
      exact hmul.trans (le_max_right _ _)
    · interval_cases k <;> simp
