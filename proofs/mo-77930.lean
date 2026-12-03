import OMAStatements.S_mo_77930

-- Problem: mo-77930 (statement written in this run, statements/mo-77930.lean)
-- Credit: @julianibarz

open NumberField Polynomial

namespace OMA.MO77930
theorem quadratic_irreducible {K : Type} [Field K]
    {p : Ideal (𝓞 K)} (hp : p.IsPrime) {a : 𝓞 K}
    (ha : a ∈ p) (ha2 : a ∉ p ^ 2) :
    Irreducible (X ^ 2 - C (a : K)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_sub_C]
    norm_num
  intro x hx
  have hx2 : x ^ 2 = (a : K) := by
    simpa [Polynomial.IsRoot, sub_eq_zero] using hx
  have hxInt : IsIntegral ℤ x :=
    IsIntegral.of_pow two_pos (hx2 ▸ a.isIntegral_coe)
  let xInt : 𝓞 K := ⟨x, hxInt⟩
  have hxInt2 : xInt ^ 2 = a := RingOfIntegers.ext hx2
  have hxp : xInt ∈ p := hp.mem_of_pow_mem 2 (hxInt2.symm ▸ ha)
  exact ha2 (hxInt2 ▸ Ideal.pow_mem_pow hxp 2)


theorem quadratic_root_integer {K : Type} [Field K] {a : 𝓞 K}
    [Fact (Irreducible (X ^ 2 - C (a : K)))] :
    ∃ r : 𝓞 (AdjoinRoot (X ^ 2 - C (a : K))),
      r ^ 2 = algebraMap (𝓞 K) _ a := by
  let L := AdjoinRoot (X ^ 2 - C (a : K))
  let root : L := AdjoinRoot.root (X ^ 2 - C (a : K))
  have hroot : root ^ 2 = algebraMap K L (a : K) :=
    root_X_pow_sub_C_pow 2 (a : K)
  have hrootInt : IsIntegral ℤ root :=
    IsIntegral.of_pow two_pos (hroot ▸ a.isIntegral_coe.algebraMap)
  let r : 𝓞 L := ⟨root, hrootInt⟩
  refine ⟨r, RingOfIntegers.ext ?_⟩
  change algebraMap (𝓞 L) L (r ^ 2) =
    algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a)
  rw [map_pow, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L,
    IsScalarTower.algebraMap_apply (𝓞 K) K L]
  exact hroot

theorem span_sup_square_eq {R : Type} [CommRing R] [IsDedekindDomain R]
    {p : Ideal R} (hp : p.IsMaximal) {a : R}
    (ha : a ∈ p) (ha2 : a ∉ p ^ 2) :
    p = Ideal.span {a} ⊔ p ^ 2 := by
  obtain ⟨q, hq⟩ := Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem p).mpr ha)
  have htop : p ⊔ q = ⊤ := by
    by_contra h
    have hqle : q ≤ p := hp.eq_of_le h le_sup_left ▸ le_sup_right
    exact ha2 (by
      rw [pow_two]
      apply Ideal.mul_mono_right hqle
      rw [← hq]
      exact Ideal.mem_span_singleton_self a)
  calc
    p = p * ⊤ := (Ideal.mul_top p).symm
    _ = p * (p ⊔ q) := by rw [htop]
    _ = Ideal.span {a} ⊔ p ^ 2 := by rw [Ideal.mul_sup, ← hq, pow_two, sup_comm]

theorem square_mem_lies_over
    {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    {p : Ideal (𝓞 K)} (hp : p.IsMaximal) {a : 𝓞 K}
    (ha : a ∈ p) (ha2 : a ∉ p ^ 2)
    {r : 𝓞 L} (hr : r ^ 2 = algebraMap (𝓞 K) (𝓞 L) a) :
    ∃ P : Ideal (𝓞 L), P.IsPrime ∧ P.comap (algebraMap (𝓞 K) (𝓞 L)) = p ∧
      p.map (algebraMap (𝓞 K) (𝓞 L)) ≤ P ^ 2 := by
  have : p.IsMaximal := hp
  let f := algebraMap (𝓞 K) (𝓞 L)
  obtain ⟨P, hP, hOver⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) p
  have hcomap : P.comap f = p := hOver.over.symm
  have hle : p.map f ≤ P := Ideal.map_le_iff_le_comap.mpr hcomap.ge
  have hrP : r ∈ P := hP.isPrime.mem_of_pow_mem 2 (hr.symm ▸ (hle (Ideal.mem_map_of_mem f ha)))
  have hr2 : f a ∈ P ^ 2 := hr ▸ Ideal.pow_mem_pow hrP 2
  refine ⟨P, hP.isPrime, hcomap, ?_⟩
  rw [span_sup_square_eq hp ha ha2, Ideal.map_sup, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton]
  exact sup_le (Ideal.span_singleton_le_iff_mem _ |>.mpr hr2) (by
    rw [pow_two, pow_two]
    exact Ideal.mul_mono hle hle)

end OMA.MO77930

theorem OMA.solution : type_of% @OMA.S_mo_77930.main := by
  intro K _ _ p hp hp0
  have hpMax : p.IsMaximal := hp.isMaximal hp0
  obtain ⟨a, ha, ha2⟩ := SetLike.exists_of_lt (Ideal.pow_lt_self p hp0 hp.ne_top 2 le_rfl)
  have hirr : Irreducible (X ^ 2 - C (a : K)) := MO77930.quadratic_irreducible hp ha ha2
  have : Fact (Irreducible (X ^ 2 - C (a : K))) := ⟨hirr⟩
  let L := AdjoinRoot (X ^ 2 - C (a : K))
  have : Module.Finite K L := (AdjoinRoot.powerBasis hirr.ne_zero).finite
  have : NumberField L := NumberField.of_module_finite K L
  have hdegree : Module.finrank K L = 2 := by
    rw [(AdjoinRoot.powerBasis hirr.ne_zero).finrank, AdjoinRoot.powerBasis_dim]
    exact natDegree_X_pow_sub_C
  obtain ⟨r, hr⟩ := MO77930.quadratic_root_integer (a := a)
  exact ⟨L, inferInstance, inferInstance, inferInstance, hdegree,
    MO77930.square_mem_lies_over hpMax ha ha2 hr⟩
