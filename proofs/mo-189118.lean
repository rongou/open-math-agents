import OMAStatements.S_mo_189118

open OMA.S_mo_189118

private lemma isIntegral_over_invariantSubalgebra
    {k G A : Type} [CommRing k] [CommRing A] [Algebra k A]
    [Group G] [Fintype G] [MulSemiringAction G A] [SMulCommClass G k A] :
    Algebra.IsIntegral (invariantSubalgebra k G A) A := by
  constructor
  intro a
  let P : Polynomial A := ∏ g : G, (Polynomial.X - Polynomial.C (g • a))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun g _ => Polynomial.monic_X_sub_C _)
  have hP_inv : ∀ g : G, ∀ n : ℕ, g • P.coeff n = P.coeff n := by
    intro g n
    have hmap : Polynomial.map (MulSemiringAction.toRingHom G A g) P = P := by
      simp only [P, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      refine Fintype.prod_equiv (Equiv.mulLeft g) _ _ fun h => ?_
      simp [MulSemiringAction.toRingHom_apply, mul_smul]
    have hcoeff := congr_arg (fun q => Polynomial.coeff q n) hmap
    simpa [Polynomial.coeff_map, MulSemiringAction.toRingHom_apply] using hcoeff
  let Q : Polynomial (invariantSubalgebra k G A) :=
    ∑ n ∈ Finset.range (P.natDegree + 1),
      Polynomial.monomial n ⟨P.coeff n, fun g => hP_inv g n⟩
  have hQ_map : Polynomial.map (algebraMap (invariantSubalgebra k G A) A) Q = P := by
    ext n
    simp only [Q, Polynomial.map_sum, Polynomial.map_monomial, Polynomial.finsetSum_coeff,
      Polynomial.coeff_monomial]
    by_cases hn : n < P.natDegree + 1
    · rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hbn; simp [hbn]
      · intro h; exact absurd (Finset.mem_range.mpr hn) h
    · rw [Finset.sum_eq_zero]
      · symm; exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · intro b hb
        have hbn : b ≠ n := by
          have := Finset.mem_range.mp hb
          omega
        simp [hbn]
  refine ⟨Q, ?_, ?_⟩
  · exact Polynomial.monic_of_injective Subtype.val_injective (by rw [hQ_map]; exact hP_monic)
  · rw [Polynomial.eval₂_eq_eval_map, hQ_map]
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero (Finset.mem_univ (1 : G)) (by simp)

private lemma exists_g_le_map
    {k G A : Type} [CommRing k] [CommRing A] [Algebra k A]
    [Group G] [Fintype G] [MulSemiringAction G A] [SMulCommClass G k A]
    (p q : PrimeSpectrum A)
    (hpq : PrimeSpectrum.comap (invariantSubalgebra k G A).val.toRingHom p =
      PrimeSpectrum.comap (invariantSubalgebra k G A).val.toRingHom q) :
    ∃ g : G, p.asIdeal ≤ Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal := by
  classical
  have hsub_union : (p.asIdeal : Set A) ⊆ ⋃ g ∈ (Finset.univ : Finset G),
      (Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal : Set A) := by
    intro x hx
    let y : A := ∏ g : G, g • x
    have hy_inv : y ∈ invariantSubalgebra k G A := by
      intro h
      change (MulSemiringAction.toRingHom G A h) (∏ g : G, g • x) = ∏ g : G, g • x
      rw [map_prod]
      refine Fintype.prod_equiv (Equiv.mulLeft h) _ _ fun g => ?_
      simp [MulSemiringAction.toRingHom_apply, mul_smul]
    have hy_p : y ∈ p.asIdeal := by
      have h1 : (1 : G) ∈ (Finset.univ : Finset G) := Finset.mem_univ 1
      change (∏ g : G, g • x) ∈ p.asIdeal
      rw [← Finset.mul_prod_erase Finset.univ (fun g : G => g • x) h1, one_smul]
      exact p.asIdeal.mul_mem_right _ hx
    have hy_q : y ∈ q.asIdeal := by
      have hmem : (⟨y, hy_inv⟩ : invariantSubalgebra k G A) ∈
          (PrimeSpectrum.comap (invariantSubalgebra k G A).val.toRingHom p).asIdeal := hy_p
      rw [hpq] at hmem
      exact hmem
    have hmem_prime : ∃ g ∈ (Finset.univ : Finset G), g • x ∈ q.asIdeal :=
      (q.isPrime.prod_mem_iff).mp hy_q
    rcases hmem_prime with ⟨g, _, hgx⟩
    refine Set.mem_iUnion₂.mpr ⟨g⁻¹, Finset.mem_univ _, ?_⟩
    have hx_eq : x = (MulSemiringAction.toRingHom G A g⁻¹) (g • x) := by
      simp [MulSemiringAction.toRingHom_apply]
    rw [hx_eq]
    exact Ideal.mem_map_of_mem _ hgx
  have hprime_map : ∀ g : G, (Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal).IsPrime :=
    fun g => Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv G A g)
  rcases (Ideal.subset_union_prime (s := (Finset.univ : Finset G)) (1 : G) (1 : G)
    (fun g _ _ _ => hprime_map g)).mp hsub_union with ⟨g, _, hle⟩
  exact ⟨g, hle⟩

theorem OMA.solution : type_of% @OMA.S_mo_189118.main := by
  classical
  intro k G A _ _ _ _ hfin _ _
  have : Fintype G := Fintype.ofFinite G
  have : Algebra.IsIntegral (invariantSubalgebra k G A) A :=
    isIntegral_over_invariantSubalgebra
  refine ⟨?_, ?_, ?_⟩
  · intro B _ _ f hf
    refine ⟨f.codRestrict (invariantSubalgebra k G A) (fun b g => hf b g), ?_, ?_⟩
    · ext b; rfl
    · intro f' hf'
      ext b
      exact AlgHom.congr_fun hf' b
  · intro P
    have hle : (⊥ : Ideal A).comap (algebraMap (invariantSubalgebra k G A) A) ≤ P.asIdeal := by
      intro x hx
      rw [Ideal.mem_comap, Ideal.mem_bot] at hx
      have hx0 : x = 0 := Subtype.ext hx
      rw [hx0]
      exact P.asIdeal.zero_mem
    rcases Ideal.exists_ideal_over_prime_of_isIntegral P.asIdeal ⊥ hle with ⟨Q, _, hQ_prime, hQ_over⟩
    refine ⟨⟨Q, hQ_prime⟩, ?_⟩
    exact PrimeSpectrum.ext hQ_over
  · intro p q
    constructor
    · intro hpq
      rcases exists_g_le_map p q hpq with ⟨g, hle1⟩
      rcases exists_g_le_map q p hpq.symm with ⟨h, hle2⟩
      refine ⟨g, le_antisymm hle1 ?_⟩
      have hmap_comp : ∀ (a b : G) (I : Ideal A),
          Ideal.map (MulSemiringAction.toRingHom G A a) (Ideal.map (MulSemiringAction.toRingHom G A b) I) =
            Ideal.map (MulSemiringAction.toRingHom G A (a * b)) I := by
        intro a b I
        rw [Ideal.map_map]
        congr 1
        ext x
        simp [MulSemiringAction.toRingHom_apply, mul_smul]
      have hgh : p.asIdeal ≤ Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal := by
        calc p.asIdeal ≤ Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal := hle1
          _ ≤ Ideal.map (MulSemiringAction.toRingHom G A g)
                (Ideal.map (MulSemiringAction.toRingHom G A h) p.asIdeal) := Ideal.map_mono hle2
          _ = Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal := hmap_comp g h p.asIdeal
      have hpow : ∀ n : ℕ, p.asIdeal ≤ Ideal.map (MulSemiringAction.toRingHom G A ((g * h) ^ n)) p.asIdeal := by
        intro n
        induction n with
        | zero =>
          simp only [pow_zero]
          have h1 : MulSemiringAction.toRingHom G A (1 : G) = RingHom.id A := by
            ext x; simp [MulSemiringAction.toRingHom_apply]
          rw [h1, Ideal.map_id]
        | succ n ih =>
          rw [pow_succ']
          calc p.asIdeal ≤ Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal := hgh
            _ ≤ Ideal.map (MulSemiringAction.toRingHom G A (g * h))
                  (Ideal.map (MulSemiringAction.toRingHom G A ((g * h) ^ n)) p.asIdeal) := Ideal.map_mono ih
            _ = Ideal.map (MulSemiringAction.toRingHom G A ((g * h) * (g * h) ^ n)) p.asIdeal :=
                hmap_comp (g * h) ((g * h) ^ n) p.asIdeal
      let n := orderOf (g * h)
      have hord : n > 0 := orderOf_pos (g * h)
      have hpow_pred : Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal ≤ p.asIdeal := by
        have h1 : Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal ≤
            Ideal.map (MulSemiringAction.toRingHom G A ((g * h) ^ n)) p.asIdeal := by
          calc Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal
              ≤ Ideal.map (MulSemiringAction.toRingHom G A (g * h))
                  (Ideal.map (MulSemiringAction.toRingHom G A ((g * h) ^ (n - 1))) p.asIdeal) :=
                Ideal.map_mono (hpow (n - 1))
            _ = Ideal.map (MulSemiringAction.toRingHom G A ((g * h) * (g * h) ^ (n - 1))) p.asIdeal :=
                hmap_comp (g * h) ((g * h) ^ (n - 1)) p.asIdeal
            _ = Ideal.map (MulSemiringAction.toRingHom G A ((g * h) ^ n)) p.asIdeal := by
                rw [← pow_succ', show n - 1 + 1 = n by omega]
        have hgn : (g * h) ^ n = 1 := pow_orderOf_eq_one (g * h)
        rw [hgn] at h1
        have hid : MulSemiringAction.toRingHom G A (1 : G) = RingHom.id A := by
          ext x; simp [MulSemiringAction.toRingHom_apply]
        rw [hid, Ideal.map_id] at h1
        exact h1
      calc Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal
          ≤ Ideal.map (MulSemiringAction.toRingHom G A g)
              (Ideal.map (MulSemiringAction.toRingHom G A h) p.asIdeal) := Ideal.map_mono hle2
        _ = Ideal.map (MulSemiringAction.toRingHom G A (g * h)) p.asIdeal := hmap_comp g h p.asIdeal
        _ ≤ p.asIdeal := hpow_pred
    · rintro ⟨g, hg⟩
      ext ⟨a, ha⟩
      change a ∈ p.asIdeal ↔ a ∈ q.asIdeal
      rw [hg]
      constructor
      · intro h
        have hle : Ideal.map (MulSemiringAction.toRingHom G A g) q.asIdeal ≤
            Ideal.comap (MulSemiringAction.toRingHom G A g⁻¹) q.asIdeal := by
          rw [Ideal.map_le_iff_le_comap]
          intro w hw
          simpa [Ideal.mem_comap, MulSemiringAction.toRingHom_apply] using hw
        have hmem := hle h
        rw [Ideal.mem_comap, MulSemiringAction.toRingHom_apply, ha g⁻¹] at hmem
        exact hmem
      · intro h
        have heq : (MulSemiringAction.toRingHom G A g) a = a := by
          simpa [MulSemiringAction.toRingHom_apply] using ha g
        rw [← heq]
        exact Ideal.mem_map_of_mem _ h
