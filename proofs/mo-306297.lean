import OMAStatements.S_mo_306297

open OMA.S_mo_306297
open NumberField NumberField.hermiteTheorem NumberField.InfinitePlace Module Ideal UniqueFactorizationMonoid
open scoped nonZeroDivisors Real NNReal

namespace OMA.P_mo_306297

variable (L : Type*) [Field L] [NumberField L]

noncomputable def divs (J : Ideal (𝓞 L)) : Finset (Ideal (𝓞 L)) := by
  classical
  exact (normalizedFactors J).powerset.toFinset.image Multiset.prod

lemma mem_divs (I J : Ideal (𝓞 L)) (hi : I ≠ 0) (hj : J ≠ 0)
    (h : I ∣ J) : I ∈ divs L J := by
  classical
  unfold divs
  apply Finset.mem_image.mpr
  refine ⟨normalizedFactors I, ?_, Ideal.prod_normalizedFactors_eq_self hi⟩
  rw [Multiset.mem_toFinset, Multiset.mem_powerset]
  exact (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors hi hj).mp h

lemma card_divs (J : Ideal (𝓞 L)) (hj : J ≠ 0) :
    (divs L J).card ≤ absNorm J := by
  classical
  calc
    (divs L J).card ≤ (normalizedFactors J).powerset.toFinset.card := Finset.card_image_le
    _ ≤ (normalizedFactors J).powerset.card := Multiset.toFinset_card_le _
    _ = 2 ^ (normalizedFactors J).card := Multiset.card_powerset _
    _ ≤ ((normalizedFactors J).map absNorm).prod := by
      rw [← Multiset.card_map (f := fun I : Ideal (𝓞 L) => absNorm I)]
      apply Multiset.pow_card_le_prod
      intro n hn
      obtain ⟨P, hp, rfl⟩ := Multiset.mem_map.mp hn
      have hP := UniqueFactorizationMonoid.irreducible_of_normalized_factor P hp
      have nz : absNorm P ≠ 0 := by
        intro h
        exact hP.ne_zero (absNorm_eq_zero_iff.mp h)
      have ne : absNorm P ≠ 1 := by
        intro h
        exact hP.not_isUnit (Ideal.isUnit_iff.mpr (absNorm_eq_one_iff.mp h))
      omega
    _ = absNorm J := by
      rw [← map_multiset_prod, Ideal.prod_normalizedFactors_eq_self hj]

lemma bound_mink (D : ℕ) (hD : |discr L| ≤ D) :
    (4 / Real.pi) ^ nrComplexPlaces L *
      ((Nat.factorial (finrank ℚ L) : ℝ) / (finrank ℚ L : ℝ) ^ (finrank ℚ L) *
      Real.sqrt |(discr L : ℝ)|) ≤ (boundOfDiscBdd D : ℝ) := by
  have hr := rank_le_rankOfDiscrBdd hD
  have hc : nrComplexPlaces L ≤ finrank ℚ L := by
    have := card_add_two_mul_card_eq_rank L
    omega
  have hp : (4 / Real.pi : ℝ) ≤ 2 := by
    apply (div_le_iff₀ Real.pi_pos).2
    linarith [Real.pi_gt_three]
  have hf : (Nat.factorial (finrank ℚ L) : ℝ) ≤ (finrank ℚ L : ℝ) ^ (finrank ℚ L) := by
    exact_mod_cast Nat.factorial_le_pow (finrank ℚ L)
  have hdiv : (Nat.factorial (finrank ℚ L) : ℝ) / (finrank ℚ L : ℝ) ^ (finrank ℚ L) ≤ 1 :=
    div_le_one_of_le₀ hf (by positivity)
  have hs : Real.sqrt |(discr L : ℝ)| ≤ Real.sqrt D := by
    apply Real.sqrt_le_sqrt
    exact_mod_cast hD
  have hpow : (4 / Real.pi) ^ nrComplexPlaces L ≤ (2 : ℝ) ^ rankOfDiscrBdd D := by
    calc
      _ ≤ (2 : ℝ) ^ nrComplexPlaces L := by gcongr
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (hc.trans hr)
  calc
    _ ≤ (2 : ℝ) ^ rankOfDiscrBdd D * (1 * Real.sqrt D) := by gcongr
    _ ≤ (boundOfDiscBdd D : ℝ) := by
      simp only [boundOfDiscBdd, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
        NNReal.coe_ofNat, NNReal.coe_natCast, Real.coe_sqrt, NNReal.coe_one, one_mul]
      nlinarith

lemma class_le (D : ℕ) (hD : |discr L| ≤ D) :
    Nat.card (ClassGroup (𝓞 L)) ≤ classBound D := by
  classical
  let B := max 1 ⌈(boundOfDiscBdd D : ℝ)⌉₊
  let r := rankOfDiscrBdd D
  have hB : 1 ≤ B := le_max_left _ _
  have hr : finrank ℤ (𝓞 L) ≤ r := by
    rw [RingOfIntegers.rank]
    exact rank_le_rankOfDiscrBdd hD
  let T : Finset (Ideal (𝓞 L)) :=
    (Finset.Icc 1 B).biUnion (fun m => divs L (span {(m : 𝓞 L)}))
  have hT : T.card ≤ B * B ^ r := by
    have h := Finset.card_biUnion_le_card_mul (Finset.Icc 1 B)
      (fun m => divs L (span {(m : 𝓞 L)})) (B ^ r) (by
        intro m hm
        obtain ⟨hm1, hmB⟩ := Finset.mem_Icc.mp hm
        have hn : (span {(m : 𝓞 L)} : Ideal (𝓞 L)) ≠ 0 := by
          simpa [Submodule.zero_eq_bot, span_singleton_eq_bot] using (show m ≠ 0 by omega)
        calc
          _ ≤ absNorm (span {(m : 𝓞 L)}) := card_divs L _ hn
          _ = m ^ finrank ℤ (𝓞 L) := absNorm_span_natCast _
          _ ≤ B ^ r := by gcongr)
    simpa [T] using h
  have ex (C : ClassGroup (𝓞 L)) : ∃ I : (Ideal (𝓞 L))⁰,
      ClassGroup.mk0 I = C ∧ (I : Ideal (𝓞 L)) ∈ T := by
    obtain ⟨I, hI, hnorm⟩ := exists_ideal_in_class_of_norm_le C
    refine ⟨I, hI, ?_⟩
    let m := absNorm (I : Ideal (𝓞 L))
    have hm1 : 1 ≤ m := absNorm_pos_of_nonZeroDivisors I
    have hmB : m ≤ B := by
      apply (Nat.cast_le (α := ℝ)).mp
      refine hnorm.trans ((bound_mink L D hD).trans ?_)
      exact (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈(boundOfDiscBdd D : ℝ)⌉₊ ≤ B from le_max_right _ _))
    apply Finset.mem_biUnion.mpr
    refine ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmB⟩, ?_⟩
    apply mem_divs L _ _ (nonZeroDivisors.coe_ne_zero I)
    · simpa [Submodule.zero_eq_bot, span_singleton_eq_bot] using (show m ≠ 0 by omega)
    · exact Ideal.dvd_iff_le.mpr (span_singleton_absNorm_le _)
  choose f hf hmem using ex
  let g : ClassGroup (𝓞 L) → T := fun C => ⟨f C, hmem C⟩
  have hg : Function.Injective g := by
    intro a b hab
    have he : f a = f b := Subtype.ext (congrArg (fun x : T => x.val) hab)
    rw [← hf a, ← hf b, he]
  calc
    _ ≤ Nat.card T := Nat.card_le_card_of_injective g hg
    _ = T.card := Nat.card_eq_finsetCard T
    _ ≤ B * B ^ r := hT
    _ = classBound D := by simp [classBound, B, r, pow_succ, mul_comm]

end OMA.P_mo_306297

open OMA.P_mo_306297

theorem OMA.solution : type_of% @OMA.S_mo_306297.main := by
  intro L _ _ S _ p n D _ hlow hhigh
  by_contra! hD
  have hD' : |discr L| ≤ (D : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hD
  have hc := class_le L D hD'
  have hq := Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective
    (s := (powMonoidHom (α := SClass L S) p).range))
  have hs := Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective
    (s := removedClasses L S))
  exact (not_lt_of_ge (hlow.trans (hq.trans (hs.trans hc)))) hhigh
