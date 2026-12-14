import OMAStatements.S_mo_198298

/-!
A certificate that a non-unit generates the unit ideal uses finitely many coefficients.
Adjoin their values and the inverses of the nonzero coefficients of the generator, then
pass to a maximal residue field. The certificate and the generator's support both survive.

Bergman's Proposition 10 covers the binomial hypothesis. His Proposition 13 describes
the finite system of coefficient equations associated with a certificate.
See https://arxiv.org/abs/1905.12704.
-/

open scoped BigOperators

namespace OMA.R_mo_198298_R1

private theorem integersAreJacobson : IsJacobsonRing ℤ := by
  refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
  by_cases hP0 : P = ⊥
  · subst P
    apply le_antisymm _ (Ideal.le_jacobson)
    intro a ha
    rw [Ideal.mem_bot]
    by_contra hne
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (a.natAbs + 1)
    have : Fact p.Prime := ⟨hprime⟩
    have hle : (⊥ : Ideal ℤ).jacobson ≤ Ideal.span {(p : ℤ)} :=
      sInf_le ⟨bot_le, Int.ideal_span_isMaximal_of_prime p⟩
    have hdvd := Ideal.mem_span_singleton.mp (hle ha)
    have habs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdvd)
    have hpos : 0 < a.natAbs := Nat.pos_of_ne_zero (by simpa using hne)
    exact (Nat.not_le_of_gt hp) (Nat.le_of_dvd hpos habs)
  · have : P.IsMaximal := hP.isMaximal hP0
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem finiteFieldOfFiniteType (K : Type) [Field K] [Algebra.FiniteType ℤ K] :
    Finite K := by
  have : IsJacobsonRing ℤ := integersAreJacobson
  have : Module.Finite ℤ K := finite_of_finite_type_of_isJacobsonRing ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  have : CharP K p := hp
  have hp0 : p ≠ 0 := by
    intro e
    subst p
    have : CharZero K := CharP.charP_to_charZero K
    exact Int.not_isField
      (isField_of_isIntegral_of_isField (FaithfulSMul.algebraMap_injective ℤ K) (Field.toIsField K))
  have : NeZero p := ⟨hp0⟩
  let : Algebra (ZMod p) K := ZMod.algebra K p
  have : Module.Finite (ZMod p) K := Module.Finite.of_restrictScalars_finite ℤ (ZMod p) K
  exact Module.finite_of_finite (R := ZMod p)

private theorem exists_two_coeffs {k G : Type} [Field k] [Group G]
    (x : MonoidAlgebra k G) (hne : x ≠ 0) (hunit : ¬IsUnit x) :
    ∃ g h : G, g ≠ h ∧ x.coeff g ≠ 0 ∧ x.coeff h ≠ 0 := by
  classical
  have hcoeff : x.coeff ≠ 0 := fun e => hne (MonoidAlgebra.coeff_injective (e.trans (by simp)))
  obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.mpr hcoeff
  have hg0 := Finsupp.mem_support_iff.mp hg
  by_contra! hc
  apply hunit
  have hsingle : x = MonoidAlgebra.single g (x.coeff g) := by
    apply MonoidAlgebra.coeff_injective
    ext h
    by_cases hh : h = g
    · subst h
      simp
    · simp [hh, hc g h (Ne.symm hh) hg0]
  rw [hsingle]
  apply isUnit_iff_exists.mpr
  refine ⟨MonoidAlgebra.single g⁻¹ (x.coeff g)⁻¹, ?_, ?_⟩ <;>
    simp [MonoidAlgebra.single_mul_single, hg0, MonoidAlgebra.one_def]

private theorem lift_coeffs {k G : Type} [Field k] [Monoid G] (A : Subalgebra ℤ k)
    (x : MonoidAlgebra k G) (hx : ∀ g, x.coeff g ∈ A) :
    ∃ x' : MonoidAlgebra A G, MonoidAlgebra.mapRingHom G A.val.toRingHom x' = x := by
  classical
  let f (c : k) : A := if h : c ∈ A then ⟨c, h⟩ else 0
  have hf : f 0 = 0 := dif_pos A.zero_mem
  refine ⟨MonoidAlgebra.ofCoeff (Finsupp.mapRange f hf x.coeff), ?_⟩
  ext g
  simp [MonoidAlgebra.coeff_mapRingHom, f, hx g]

/-- A finite-field specialization preserves the certificate and the entire support. -/
private theorem specialize {k G : Type} [Field k] [Monoid G]
    (x : MonoidAlgebra k G)
    (n : ℕ) (y z : Fin n → MonoidAlgebra k G) (heq : ∑ i, y i * x * z i = 1) :
    ∃ (K : Type) (_ : Field K) (_ : Finite K)
      (x' : MonoidAlgebra K G) (y' z' : Fin n → MonoidAlgebra K G),
      x'.coeff.support = x.coeff.support ∧ ∑ i, y' i * x' * z' i = 1 := by
  classical
  let S : Set k := Set.range x.coeff ∪ (⋃ i, Set.range (y i).coeff) ∪
    (⋃ i, Set.range (z i).coeff) ∪ (fun a : k => a⁻¹) '' Set.range x.coeff
  have hS : S.Finite :=
    ((x.coeff.finite_range.union (Set.finite_iUnion fun i => (y i).coeff.finite_range)).union
      (Set.finite_iUnion fun i => (z i).coeff.finite_range)).union
      (x.coeff.finite_range.image _)
  let A := Algebra.adjoin ℤ S
  have : Algebra.FiniteType ℤ A := Algebra.FiniteType.adjoin_of_finite hS
  have hxA (u : G) : x.coeff u ∈ A :=
    Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ ⟨u, rfl⟩)))
  have hyA (i : Fin n) (u : G) : (y i).coeff u ∈ A :=
    Algebra.subset_adjoin (Set.mem_union_left _ (Set.mem_union_left _
      (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, u, rfl⟩))))
  have hzA (i : Fin n) (u : G) : (z i).coeff u ∈ A :=
    Algebra.subset_adjoin (Set.mem_union_left _
      (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, u, rfl⟩)))
  obtain ⟨a, ha⟩ := lift_coeffs A x hxA
  choose b hb using fun i => lift_coeffs A (y i) (hyA i)
  choose c hc using fun i => lift_coeffs A (z i) (hzA i)
  have hAeq : ∑ i, b i * a * c i = 1 := by
    apply MonoidAlgebra.map_injective (M := G) A.val.toRingHom.toAddMonoidHom Subtype.val_injective
    change MonoidAlgebra.mapRingHom G A.val.toRingHom _ =
      MonoidAlgebra.mapRingHom G A.val.toRingHom 1
    simpa only [map_sum, map_mul, map_one, ha, hb, hc] using heq
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have : m.IsMaximal := hm
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  let residueAlgebra : Algebra ℤ (A ⧸ m) := Ideal.Quotient.algebra ℤ
  have hft : @Algebra.FiniteType ℤ (A ⧸ m) _ _ residueAlgebra :=
    Algebra.FiniteType.quotient ℤ m
  have hagreement : residueAlgebra = Ring.toIntAlgebra (A ⧸ m) := Subsingleton.elim _ _
  have : Finite (A ⧸ m) := @finiteFieldOfFiniteType (A ⧸ m) _ (hagreement ▸ hft)
  let K := A ⧸ m
  let q : A →+* K := Ideal.Quotient.mk m
  let Q := MonoidAlgebra.mapRingHom G q
  have hval (u : G) : (a.coeff u : k) = x.coeff u := by
    have hv := congrArg (fun v => v.coeff u) ha
    rw [MonoidAlgebra.coeff_mapRingHom] at hv
    exact hv
  have hpreserve (u : G) (hu : x.coeff u ≠ 0) : (Q a).coeff u ≠ 0 := by
    have huS : (x.coeff u)⁻¹ ∈ S := Set.mem_union_right _ ⟨x.coeff u, ⟨u, rfl⟩, rfl⟩
    let invCoeff : A := ⟨(x.coeff u)⁻¹, Algebra.subset_adjoin huS⟩
    have hmul : a.coeff u * invCoeff = 1 := by
      apply Subtype.val_injective
      change (a.coeff u : k) * (x.coeff u)⁻¹ = 1
      rw [hval, mul_inv_cancel₀ hu]
    rw [MonoidAlgebra.coeff_mapRingHom]
    intro hzero
    have hq := congrArg q hmul
    rw [map_mul, hzero, zero_mul, map_one] at hq
    exact zero_ne_one hq
  refine ⟨A ⧸ m, inferInstance, inferInstance, Q a, fun i => Q (b i), fun i => Q (c i), ?_, ?_⟩
  · ext u
    simp only [Finsupp.mem_support_iff]
    refine ⟨fun hnu hu => hnu ?_, hpreserve u⟩
    have ha0 : a.coeff u = 0 := Subtype.val_injective ((hval u).trans hu)
    simp [Q, MonoidAlgebra.coeff_mapRingHom, ha0]
  · simpa only [map_sum, map_mul, map_one] using congrArg Q hAeq

/-- The binomial case over finite fields (Bergman, Proposition 10). -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (α : Type) (x : MonoidAlgebra K (FreeGroup α)),
    x.coeff.support.card = 2 →
      ∀ (n : ℕ) (y z : Fin n → MonoidAlgebra K (FreeGroup α)),
        ∑ i, y i * x * z i ≠ 1

/-- The resistance condition for support of size at least three over finite fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [Finite K] (α : Type) (x : MonoidAlgebra K (FreeGroup α)),
    3 ≤ x.coeff.support.card →
      ∀ (n : ℕ) (y z : Fin n → MonoidAlgebra K (FreeGroup α)),
        ∑ i, y i * x * z i ≠ 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_198298.main := by
  intro binomial larger k _ α x hx n y z heq
  have hx0 : x ≠ 0 := by
    intro e
    simp [e] at heq
  obtain ⟨g, h, hgh, hg, hh⟩ := exists_two_coeffs x hx0 hx
  have hcard : 1 < x.coeff.support.card := Finset.one_lt_card_iff.mpr
    ⟨g, h, Finsupp.mem_support_iff.mpr hg, Finsupp.mem_support_iff.mpr hh, hgh⟩
  obtain ⟨K, hK, hfin, a, b, c, hsupp, habc⟩ := specialize x n y z heq
  rw [← hsupp] at hcard
  by_cases htwo : a.coeff.support.card = 2
  · exact binomial K α a htwo n b c habc
  · exact larger K α a (by omega) n b c habc

end OMA.R_mo_198298_R1
