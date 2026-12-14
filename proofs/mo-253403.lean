import OMAStatements.S_mo_253403

namespace ArtinSchreierProof

open OMA.S_mo_253403
open Polynomial

private theorem primitiveRoots_nonempty_of_prime_degree
    {K U : Type} [Field K] [Field U] [Algebra K U] [FiniteDimensional K U]
    [IsAlgClosed U] [CharZero U] {p : ℕ} (hp : p.Prime)
    (hdegree : Module.finrank K U = p) : (primitiveRoots p K).Nonempty := by
  letI : NeZero (p : U) := ⟨Nat.cast_ne_zero.mpr hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot U p
  have hroot : aeval ζ (cyclotomic p K) = 0 := by
    rw [← eval_map_algebraMap, map_cyclotomic]
    exact IsRoot.def.mp (hζ.isRoot_cyclotomic hp.pos)
  have hsmall : (minpoly K ζ).natDegree < p := by
    have hle := natDegree_le_of_dvd (minpoly.dvd K ζ hroot) (cyclotomic_ne_zero p K)
    rw [natDegree_cyclotomic, Nat.totient_prime hp] at hle
    have hp_pos := hp.pos
    omega
  have hdvd : (minpoly K ζ).natDegree ∣ p := by
    rw [← hdegree]
    exact minpoly.degree_dvd (IsIntegral.of_finite K ζ)
  have hone := ((Nat.dvd_prime hp).mp hdvd).resolve_right (ne_of_lt hsmall)
  obtain ⟨z, hz⟩ := minpoly.natDegree_eq_one_iff.mp hone
  refine ⟨z, (mem_primitiveRoots hp.pos).mpr ?_⟩
  exact IsPrimitiveRoot.of_map_of_injective (f := algebraMap K U)
    (by rw [hz]; exact hζ) (algebraMap K U).injective

private theorem cyclic_prime_degree_impossible
    {K U : Type} [Field K] [Field U] [Algebra K U] [FiniteDimensional K U]
    [IsAlgClosed U] [CharZero U] [IsGalois K U] [IsCyclic (U ≃ₐ[K] U)]
    {p : ℕ} (hp : p.Prime) (hdegree : Module.finrank K U = p)
    (i : K) (hi : i ^ 2 = -1) : False := by
  have hroots : (primitiveRoots (Module.finrank K U) K).Nonempty := by
    rw [hdegree]
    exact primitiveRoots_nonempty_of_prime_degree hp hdegree
  obtain ⟨α, ⟨a, ha⟩, hα⟩ := exists_root_adjoin_eq_top_of_isCyclic K U hroots
  have hirred : Irreducible ((X : K[X]) ^ p - C a) := by
    simpa only [hdegree] using irreducible_X_pow_sub_C_of_root_adjoin_eq_top ha.symm hα
  have ha_pow : α ^ p = algebraMap K U a := by
    simpa only [hdegree] using ha.symm
  have hmin : minpoly K α = (X : K[X]) ^ p - C a := by
    refine (minpoly.eq_of_irreducible_of_monic hirred ?_
      (monic_X_pow_sub_C a hp.ne_zero)).symm
    rw [map_sub, aeval_X_pow, aeval_C, ha_pow, sub_self]
  have hint : IsIntegral K α := IsIntegral.of_finite K α
  have htop : Algebra.adjoin K ({α} : Set U) = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
      hα, IntermediateField.top_toSubalgebra]
  have hnorm : Algebra.norm K α = (-1 : K) ^ p * (-a) := by
    simpa only [PowerBasis.ofAdjoinEqTop_gen, PowerBasis.ofAdjoinEqTop_dim, hmin,
      natDegree_X_pow_sub_C, coeff_sub, coeff_X_pow, coeff_C_zero,
      if_neg (Ne.symm hp.ne_zero), zero_sub] using
      Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (PowerBasis.ofAdjoinEqTop hint htop)
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq α hp.pos
  have hβnorm : (Algebra.norm K β) ^ p = (-1 : K) ^ p * (-a) := by
    rw [← map_pow, hβ, hnorm]
  obtain ⟨d, hd⟩ : ∃ d : K, d ^ p = -1 := by
    by_cases htwo : p = 2
    · exact ⟨i, by simpa only [htwo] using hi⟩
    · exact ⟨-1, by simpa only [one_pow] using (hp.odd_of_ne_two htwo).neg_pow (1 : K)⟩
  have hsign : (-1 : K) ^ p * (-1) ^ p = 1 := by
    rw [← mul_pow]
    simp only [neg_mul_neg, one_mul, one_pow]
  have hpower : (d * -(Algebra.norm K β)) ^ p = a := by
    rw [mul_pow, hd, neg_pow (Algebra.norm K β) p, hβnorm,
      ← mul_assoc ((-1 : K) ^ p), hsign, one_mul, neg_one_mul, neg_neg]
  exact pow_ne_of_irreducible_X_pow_sub_C hirred (dvd_refl p) hp.ne_one _ hpower

private theorem stabilizer_subsingleton
    {U G : Type} [Field U] [IsAlgClosed U] [CharZero U]
    [Group G] [Finite G] [MulSemiringAction G U] [FaithfulSMul G U]
    (i : U) (hi : i ^ 2 = -1) : Subsingleton (MulAction.stabilizer G i) := by
  let S := MulAction.stabilizer G i
  change Subsingleton S
  have hcard : Nat.card S = 1 := by
    by_contra hcard
    obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hcard
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
    let H := Subgroup.zpowers g
    let K := FixedPoints.subfield H U
    letI : Fintype H := Fintype.ofFinite H
    have hdegree : Module.finrank K U = p := calc
      Module.finrank K U = Fintype.card H := FixedPoints.finrank_eq_card H U
      _ = Nat.card H := Nat.card_eq_fintype_card.symm
      _ = p := (Nat.card_zpowers g).trans hg
    letI : IsGalois K U := IsGalois.of_fixed_field U H
    letI : IsCyclic (U ≃ₐ[K] U) :=
      (FixedPoints.toAlgAutMulEquiv H U).isCyclic.mp (Subgroup.isCyclic_zpowers g)
    have hi_mem : i ∈ K := by
      change ∀ h : H, h • i = i
      intro h
      exact MulAction.mem_stabilizer_iff.mp (h : S).property
    let iK : K := ⟨i, hi_mem⟩
    have hiK : iK ^ 2 = -1 := by
      apply Subtype.ext
      change i ^ 2 = -1
      exact hi
    exact cyclic_prime_degree_impossible hp hdegree iK hiK
  exact (Nat.card_eq_one_iff_unique.mp hcard).1

theorem main_proof : ∀ (U : Type) [Field U] [IsAlgClosed U] [CharZero U]
    (G : Type) [Group G] [Finite G] [MulSemiringAction G U] [FaithfulSMul G U],
    Nat.card G ≤ 2 := by
  intro U _ _ _ G _ _ _ _
  classical
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : U) (n := 2) zero_lt_two
  let S := MulAction.stabilizer G i
  letI : Subsingleton S := stabilizer_subsingleton (G := G) i hi
  have hinj : Function.Injective (fun g : G => g • i) := by
    intro g h heq
    have heq' : g • i = h • i := heq
    have hmem : h⁻¹ * g ∈ S := by
      apply MulAction.mem_stabilizer_iff.mpr
      rw [mul_smul, heq', inv_smul_smul]
    have heq_one : (⟨h⁻¹ * g, hmem⟩ : S) = 1 := Subsingleton.elim _ _
    have hmul : h⁻¹ * g = 1 := congrArg (fun x : S => (x : G)) heq_one
    exact (inv_mul_eq_one.mp hmul).symm
  let s : Finset U := {i, -i}
  let f : G → ↥s := fun g => ⟨g • i, by
    have hsquare : (g • i) ^ 2 = i ^ 2 := by
      rw [← smul_pow', hi, smul_neg, smul_one]
    change g • i ∈ ({i, -i} : Finset U)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (sq_eq_sq_iff_eq_or_eq_neg.mp hsquare)⟩
  calc
    Nat.card G ≤ Nat.card ↥s :=
      Nat.card_le_card_of_injective f (fun _ _ h => hinj (congrArg Subtype.val h))
    _ = s.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ 2 := Finset.card_le_two

end ArtinSchreierProof

theorem OMA.solution : type_of% @OMA.S_mo_253403.main := ArtinSchreierProof.main_proof
