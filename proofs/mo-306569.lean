import OMAStatements.S_mo_306569

/- Crux. For every universe u, let k = ULift.{u} (ZMod 2),
q = t² + t + 1, A = k + q k[t], and m = q k[t] as an ideal of A.
For every x : Localization.AtPrime m, if x ≠ 0, then
2 ∣ (Ring.ord (Localization.AtPrime m) x).toNat. -/

open Submodule LinearMap

private theorem length_quotient_map {R M N : Type*} [Ring R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) (hf : Function.Injective f) (I : Submodule R M) :
    Module.length R (N ⧸ I.map f) =
      Module.length R (M ⧸ I) + Module.length R (N ⧸ f.range) := by
  have hle : I.map f ≤ f.range := by rw [range_eq_map]; exact Submodule.map_mono le_top
  let g := I.mapQ (I.map f) f (Submodule.le_comap_map f I)
  let h := Submodule.factor hle
  apply Module.length_eq_add_of_exact g h
  · rw [← LinearMap.ker_eq_bot, show g.ker = (comap f (I.map f)).map I.mkQ from ker_mapQ ..,
      Submodule.comap_map_eq_of_injective hf]
    exact Submodule.mkQ_map_self I
  · exact Submodule.factor_surjective hle
  · rw [LinearMap.exact_iff]
    simp [g, h, Submodule.factor, Submodule.ker_mapQ, Submodule.range_mapQ]

private theorem ord_eq_length_in_overring {A B : Type*}
    [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    (hinj : Function.Injective (algebraMap A B))
    (hfin : Module.length A (B ⧸ (Algebra.linearMap A B).range) ≠ ⊤)
    {x : A} (hx : x ≠ 0) :
    Ring.ord A x = Module.length A (B ⧸ (Ideal.span {algebraMap A B x} : Ideal B)) := by
  let f := Algebra.linearMap A B
  let g := LinearMap.mulLeft A (algebraMap A B x)
  let I : Ideal A := Ideal.span {x}
  have hg : Function.Injective g := by
    intro a b hab
    exact mul_left_cancel₀ (fun h => hx (hinj (h.trans (map_zero _).symm))) hab
  have hI : Submodule.map f (I : Submodule A A) = f.range.map g := by
    rw [← LinearMap.range_comp]
    ext b
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp ha
      exact ⟨c, by simp [f, g, mul_comm]⟩
    · rintro ⟨c, rfl⟩
      exact ⟨x * c, Ideal.mem_span_singleton.mpr (dvd_mul_right _ _), by simp [f, g]⟩
  have hB : g.range = (Ideal.span {algebraMap A B x} : Ideal B).restrictScalars A := by
    ext b
    change (∃ c, algebraMap A B x * c = b) ↔ b ∈ Ideal.span {algebraMap A B x}
    rw [Ideal.mem_span_singleton]
    exact exists_congr (fun _ => eq_comm)
  have h₁ := length_quotient_map f hinj (I : Submodule A A)
  have h₂ := length_quotient_map g hg f.range
  rw [hI] at h₁
  rw [h₂, hB, (Submodule.Quotient.restrictScalarsEquiv A _).length_eq] at h₁
  exact (ENat.add_left_injective_of_ne_top hfin) (by simpa [Ring.ord, I, add_comm] using h₁.symm)

private theorem ord_even_of_residue_degree_two {A B : Type*}
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B] [IsDomain B] [Algebra A B]
    [IsLocalHom (algebraMap A B)]
    (hinj : Function.Injective (algebraMap A B))
    (hfin : Module.length A (B ⧸ (Algebra.linearMap A B).range) ≠ ⊤)
    (hdeg : Module.length (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField B) = 2)
    {x : A} (hx : x ≠ 0) :
    2 ∣ (Ring.ord A x).toNat := by
  rw [ord_eq_length_in_overring hinj hfin hx, IsLocalRing.length_restrictScalars A B, hdeg,
    ENat.toNat_mul, mul_comm]
  exact dvd_mul_right _ _


open AlgebraicGeometry CategoryTheory TopologicalSpace Order
open OMA.S_mo_306569

universe u

private theorem ringOrderEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B) (x : A) : Ring.ord A x = Ring.ord B (e x) := by
  simp only [Ring.ord, Module.length_quotient]
  have h := Order.coheight_orderIso e.idealComapOrderIso.symm (Ideal.span {x})
  rw [RingEquiv.idealComapOrderIso_symm_apply, Ideal.map_span] at h
  simpa using h.symm

private theorem schemeOrdOfStalk {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (z : Y) (hz : coheight z = 1) {a : Y.presheaf.stalk z} (ha : a ≠ 0) :
    Y.ord (algebraMap (Y.presheaf.stalk z) Y.functionField a) z =
      ((Ring.ord (Y.presheaf.stalk z) a).toNat : ℤ) := by
  haveI : Ring.KrullDimLE 1 (Y.presheaf.stalk z) := krullDimLE_of_coheight_le hz.le
  rw [Scheme.ord_eq_iff hz ((map_ne_zero_iff (algebraMap _ _) (IsFractionRing.injective (Y.presheaf.stalk z) Y.functionField)).mpr ha)]
  change Ring.ordFrac (Y.presheaf.stalk z) (algebraMap _ _ a) = _
  have hND : a ∈ nonZeroDivisors (Y.presheaf.stalk z) :=
    mem_nonZeroDivisors_iff_ne_zero.mpr ha
  rw [Ring.ordFrac_eq_ord _ ha]
  exact Ring.ordMonoidWithZeroHom_eq_coe _ hND
    (ENat.natCast_toNat (Ring.ord_ne_top hND)).symm

private theorem schemeOrdDiv {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (z : Y) {a b : Y.functionField} (ha : a ≠ 0) (hb : b ≠ 0) :
    Y.ord (a / b) z = Y.ord a z - Y.ord b z := by
  have he := Y.ord_mul (x := z) (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ a hb] at he
  omega

private theorem schemeOrdEven {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (z : Y) (h : ∀ a : Y.presheaf.stalk z, a ≠ 0 →
      2 ∣ (Ring.ord (Y.presheaf.stalk z) a).toNat) (g : Y.functionField) (hg : g ≠ 0) :
    (2 : ℤ) ∣ Y.ord g z := by
  by_cases hz : coheight z = 1
  · obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (Y.presheaf.stalk z) g
    have ha : a ≠ 0 := by
      intro he
      simp [he] at hg
    have hb' := mem_nonZeroDivisors_iff_ne_zero.mp hb
    rw [schemeOrdDiv z ((map_ne_zero_iff (algebraMap _ _) (IsFractionRing.injective (Y.presheaf.stalk z) Y.functionField)).mpr ha) ((map_ne_zero_iff (algebraMap _ _) (IsFractionRing.injective (Y.presheaf.stalk z) Y.functionField)).mpr hb'),
      schemeOrdOfStalk z hz ha, schemeOrdOfStalk z hz hb']
    exact dvd_sub (by exact_mod_cast h _ ha) (by exact_mod_cast h _ hb')
  · rw [Scheme.ord_eq_zero_of_coheight_neq_one hz]; exact dvd_zero _

private theorem cycleCoeffEven {Y : Scheme.{u}} [IsIntegral Y]
    (hclosed : ∀ w : Y, w ≠ genericPoint Y → IsClosed ({w} : Set Y)) (z : Y)
    (h : ∀ a : Y.presheaf.stalk z, a ≠ 0 →
      2 ∣ (Ring.ord (Y.presheaf.stalk z) a).toNat)
    (c : AlgebraicCycle Y ℤ) (hc : c ∈ RationallyTrivial Y) : (2 : ℤ) ∣ c z := by
  let G : AddSubgroup (AlgebraicCycle Y ℤ) :=
    { carrier := {a | (2 : ℤ) ∣ a z}
      zero_mem' := by simp
      add_mem' := by intro a b ha hb; exact dvd_add ha hb
      neg_mem' := by intro a ha; exact dvd_neg.mpr ha }
  suffices RationallyTrivial Y ≤ G from this hc
  apply (AddSubgroup.closure_le G).2
  rintro a ⟨W, hW, hWN, i, hi, g, hg, hcoeff, hzero⟩
  change (2 : ℤ) ∣ a z
  by_cases hz : z ∈ Set.range i
  · obtain ⟨w, rfl⟩ := hz
    rw [hcoeff]
    by_cases hgeneric : i (genericPoint W) = genericPoint Y
    · haveI : Surjective i := ⟨fun y => by
        have hmem : genericPoint Y ∈ Set.range i := ⟨_, hgeneric⟩
        exact closure_minimal (Set.singleton_subset_iff.mpr hmem)
          i.isClosedEmbedding.isClosed_range (by rw [genericPoint_spec Y]; trivial)⟩
      haveI := isIso_of_isClosedImmersion_of_surjective i
      let e := (asIso (i.stalkMap w)).commRingCatIsoToRingEquiv
      apply schemeOrdEven w _ g hg
      intro a ha
      rw [ringOrderEquiv e.symm a]
      exact h _ ((map_ne_zero_iff e.symm e.symm.injective).mpr ha)
    · have hsingle : ∀ v : W, v = genericPoint W := by
        intro v
        apply i.isClosedEmbedding.injective
        have hs := (genericPoint_specializes v).map i.continuous
        have hv := hs.mem_closed (hclosed _ hgeneric) (Set.mem_singleton _)
        exact hv
      have hmax : IsMax w := fun v _ => by rw [hsingle v, hsingle w]
      rw [Scheme.ord_eq_zero_of_coheight_neq_one (by simp [hmax.coheight_eq_zero])]
      exact dvd_zero _
  · rw [hzero z hz]
    exact dvd_zero _
open Polynomial

noncomputable section

namespace Mo306569

private def k := ULift.{u} (ZMod 2)

local instance fieldK : Field k.{u} := inferInstanceAs (Field (ULift.{u} (ZMod 2)))
local instance : Finite k.{u} := inferInstanceAs (Finite (ULift.{u} (ZMod 2)))

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def quadratic (K : Type*) [Semiring K] : K[X] := X ^ 2 + X + 1

private theorem quadratic_monic (K : Type*) [Semiring K] [Nontrivial K] :
    (quadratic K).Monic := by
  unfold quadratic
  rw [add_assoc, ← C_1]
  refine (monic_X_pow 2).add_of_left ?_
  rw [degree_X_add_C, degree_X_pow]
  norm_num

private theorem quadratic_natDegree (K : Type*) [Semiring K] [Nontrivial K] :
    (quadratic K).natDegree = 2 := by
  unfold quadratic
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt]
  · simp
  · rw [← C_1, natDegree_X_add_C, natDegree_X_pow]
    decide

private theorem quadratic_irreducible : Irreducible (quadratic k.{u}) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · simp [quadratic_natDegree]
  · intro x hx
    simp only [Polynomial.IsRoot, quadratic, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one] at hx
    have h : ∀ x : ZMod 2, x ^ 2 + x + 1 ≠ 0 := by decide
    exact h (ULift.down (show ULift.{u} (ZMod 2) from x)) (congrArg ULift.down hx)

private abbrev L := AdjoinRoot (quadratic k.{u})

local instance : Fact (Irreducible (quadratic k.{u})) := ⟨quadratic_irreducible.{u}⟩

private def pinched (K : Type*) [Field K] : Subalgebra K K[X] :=
  (⊥ : Subalgebra K (AdjoinRoot (quadratic K))).comap (AdjoinRoot.mkₐ (quadratic K))

private theorem mem_pinched_iff {K : Type*} [Field K] {r : K[X]} :
    r ∈ pinched K ↔ ∃ c : K, ∃ s : K[X], r = C c + quadratic K * s := by
  change AdjoinRoot.mkₐ (quadratic K) r ∈ (⊥ : Subalgebra K _) ↔ _
  rw [Algebra.mem_bot]
  constructor
  · rintro ⟨c, hc⟩
    have h : AdjoinRoot.mk (quadratic K) (r - C c) = 0 := by
      change AdjoinRoot.mk (quadratic K) (C c) = AdjoinRoot.mk (quadratic K) r at hc
      rw [map_sub, hc, sub_self]
    obtain ⟨s, hs⟩ := AdjoinRoot.mk_eq_zero.mp h
    exact ⟨c, s, by linear_combination hs⟩
  · rintro ⟨c, s, rfl⟩
    exact ⟨c, by
      change AdjoinRoot.mk (quadratic K) (C c) = AdjoinRoot.mk (quadratic K) _
      rw [map_add, map_mul, AdjoinRoot.mk_eq_zero.mpr dvd_rfl, zero_mul, add_zero]⟩

private theorem mul_quadratic_mem_pinched {K : Type*} [Field K] (r : K[X]) :
    quadratic K * r ∈ pinched K :=
  mem_pinched_iff.mpr ⟨0, r, by simp⟩

private theorem pinched_eq_adjoin (K : Type*) [Field K] :
    pinched K = Algebra.adjoin K ({quadratic K, quadratic K * X} : Set K[X]) := by
  let S := Algebra.adjoin K ({quadratic K, quadratic K * X} : Set K[X])
  have hq : quadratic K ∈ S := Algebra.subset_adjoin (by simp)
  have hqX : quadratic K * X ∈ S := Algebra.subset_adjoin (by simp)
  have hmon : ∀ n : ℕ, quadratic K * X ^ n ∈ S := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simpa using hq
    | one => simpa using hqX
    | more n h₀ h₁ =>
      have he : quadratic K * X ^ (n + 2) =
          quadratic K * (quadratic K * X ^ n) -
            quadratic K * X ^ (n + 1) - quadratic K * X ^ n := by
        unfold quadratic
        ring
      rw [he]
      exact S.sub_mem (S.sub_mem (S.mul_mem hq h₀) h₁) h₀
  have hmul : ∀ r : K[X], quadratic K * r ∈ S := by
    intro r
    induction r using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add]; exact S.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, ← mul_left_comm]
      exact S.mul_mem (S.algebraMap_mem c) (hmon n)
  apply le_antisymm
  · intro r hr
    obtain ⟨c, s, rfl⟩ := mem_pinched_iff.mp hr
    exact S.add_mem (S.algebraMap_mem c) (hmul s)
  · apply Algebra.adjoin_le
    intro r hr
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simpa using mul_quadratic_mem_pinched (1 : K[X])
    · exact mul_quadratic_mem_pinched X

private instance (K : Type*) [Field K] : Algebra.FiniteType K (pinched K) := by
  classical
  apply (Subalgebra.fg_iff_finiteType (pinched K)).mp
  rw [pinched_eq_adjoin]
  refine ⟨{quadratic K, quadratic K * X}, ?_⟩
  congr 1
  simp

private instance (K : Type*) [Field K] : Nontrivial (AdjoinRoot (quadratic K)) := by
  refine AdjoinRoot.nontrivial (f := quadratic K) ?_
  intro h
  have hd : (quadratic K).degree = (2 : ℕ) := by
    rw [degree_eq_natDegree (quadratic_monic K).ne_zero, quadratic_natDegree]
  rw [hd] at h
  norm_num at h

private def constantMap (K : Type*) [Field K] : pinched K →ₐ[K] K :=
  (Algebra.botEquiv K (AdjoinRoot (quadratic K))).toAlgHom.comp
    (((AdjoinRoot.mkₐ (quadratic K)).comp (pinched K).val).codRestrict ⊥ fun r => r.2)

private theorem constantMap_eq {K : Type*} [Field K] (r : pinched K)
    (c : K) (t : K[X]) (hr : (r : K[X]) = C c + quadratic K * t) :
    constantMap K r = c := by
  apply (algebraMap K (AdjoinRoot (quadratic K))).injective
  have he : algebraMap K (AdjoinRoot (quadratic K)) (constantMap K r) =
      AdjoinRoot.mk (quadratic K) (r : K[X]) := by
    exact congrArg Subtype.val ((Algebra.botEquiv K (AdjoinRoot (quadratic K))).symm_apply_apply _)
  rw [he]
  rw [hr, map_add, map_mul, AdjoinRoot.mk_eq_zero.mpr dvd_rfl, zero_mul, add_zero]
  rfl

private def pinch (K : Type*) [Field K] : Ideal (pinched K) :=
  RingHom.ker (constantMap K).toRingHom

private instance pinchMaximal (K : Type*) [Field K] : (pinch K).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ (fun c => ⟨algebraMap K _ c, (constantMap K).commutes c⟩)

private theorem mem_pinch {K : Type*} [Field K] (r : pinched K) :
    r ∈ pinch K ↔ quadratic K ∣ (r : K[X]) := by
  obtain ⟨c, t, he⟩ := mem_pinched_iff.mp r.2
  change constantMap K r = 0 ↔ _
  rw [constantMap_eq r c t he]
  constructor
  · rintro rfl
    exact ⟨t, by simpa using he⟩
  · intro h
    apply (algebraMap K (AdjoinRoot (quadratic K))).injective
    rw [map_zero]
    have hh := AdjoinRoot.mk_eq_zero.mpr h
    rwa [he, map_add, map_mul, AdjoinRoot.mk_eq_zero.mpr dvd_rfl, zero_mul, add_zero] at hh


private abbrev primeQ : Ideal k.{u}[X] := Ideal.span {quadratic k.{u}}

private instance : primeQ.{u}.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible quadratic_irreducible.{u}

private theorem pinch_eq_comap : pinch k.{u} = primeQ.comap (pinched k.{u}).val.toRingHom := by
  ext r
  exact (mem_pinch r).trans Ideal.mem_span_singleton.symm

private abbrev R := Localization.AtPrime (pinch k.{u})
private abbrev S := Localization.AtPrime primeQ.{u}

private def normMap : R.{u} →+* S.{u} :=
  Localization.localRingHom (pinch k.{u}) primeQ.{u} (pinched k.{u}).val.toRingHom pinch_eq_comap.{u}

local instance : Algebra R.{u} S.{u} := normMap.toAlgebra

local instance : IsLocalHom (algebraMap R.{u} S.{u}) := by
  change IsLocalHom normMap.{u}
  unfold normMap
  infer_instance

private theorem normMap_injective : Function.Injective (algebraMap R.{u} S.{u}) := by
  change Function.Injective normMap.{u}
  intro x y h
  apply sub_eq_zero.mp
  generalize hz : x - y = z
  have hz' : normMap.{u} z = 0 := by rw [← hz, map_sub, h, sub_self]
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq (pinch k.{u}).primeCompl z
  rw [normMap, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz'
  obtain ⟨m, hm⟩ := hz'
  have hm' : (m : k.{u}[X]) ≠ 0 := fun he => m.2 (he.symm ▸ Ideal.zero_mem primeQ.{u})
  have ha : a = 0 := Subtype.ext ((mul_eq_zero.mp hm).resolve_left hm')
  subst a
  exact IsLocalization.mk'_zero b

private theorem maximalIdeal_le_range :
    ∀ s ∈ IsLocalRing.maximalIdeal S.{u}, s ∈ (Algebra.linearMap R.{u} S.{u}).range := by
  intro s hs
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq primeQ.primeCompl s
  have ha : quadratic k.{u} ∣ a := by
    apply Ideal.mem_span_singleton.mp
    exact (IsLocalization.AtPrime.mk'_mem_maximal_iff S.{u} primeQ.{u} a b).mp hs
  have hb : AdjoinRoot.mk (quadratic k.{u}) b.val ≠ 0 :=
    fun h => b.2 (Ideal.mem_span_singleton.mpr (AdjoinRoot.mk_eq_zero.mp h))
  obtain ⟨t, ht⟩ := AdjoinRoot.mk_surjective ((AdjoinRoot.mk (quadratic k.{u}) b.val)⁻¹)
  have ht' : AdjoinRoot.mk (quadratic k.{u}) (b.val * t) = 1 := by
    rw [map_mul, ht, mul_inv_cancel₀ hb]
  have hbt : b.val * t ∈ pinched k.{u} := by
    change AdjoinRoot.mkₐ (quadratic k.{u}) (b.val * t) ∈ (⊥ : Subalgebra k.{u} _)
    exact ht'.symm ▸ (Subalgebra.one_mem _)
  have hat : a * t ∈ pinched k.{u} := by
    obtain ⟨a', rfl⟩ := ha
    rw [mul_assoc]
    exact mul_quadratic_mem_pinched _
  have hb' : (⟨b.val * t, hbt⟩ : pinched k.{u}) ∈ (pinch k.{u}).primeCompl := by
    intro h
    have := AdjoinRoot.mk_eq_zero.mpr ((mem_pinch _).mp h)
    exact one_ne_zero (ht'.symm.trans this)
  refine ⟨IsLocalization.mk' R.{u} ⟨a * t, hat⟩ ⟨_, hb'⟩, ?_⟩
  change normMap.{u} _ = _
  rw [normMap, Localization.localRingHom_mk']
  apply IsLocalization.mk'_eq_of_eq
  change (b.val * t) * a = b.val * (a * t)
  ring


private def resEquiv (K A : Type*) [Field K] [CommRing A] [Algebra K A]
    (I : Ideal A) [I.IsMaximal] : (A ⧸ I) ≃ₐ[K] I.ResidueField :=
  AlgEquiv.ofBijective
    ((Algebra.ofId (A ⧸ I) I.ResidueField).restrictScalars K)
    I.bijective_algebraMap_quotient_residueField

private theorem quotientPinch_surj (K : Type*) [Field K] :
    Function.Surjective (algebraMap K (pinched K ⧸ pinch K)) := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨constantMap K x, ?_⟩
  change Ideal.Quotient.mk _ (algebraMap K _ (constantMap K x)) = Ideal.Quotient.mk _ x
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  change constantMap K (algebraMap K _ (constantMap K x) - x) = 0
  simp

private theorem surj_residueR : Function.Surjective (algebraMap k.{u} (pinch k.{u}).ResidueField) :=
  (resEquiv k.{u} (pinched k.{u}) (pinch k.{u})).surjective.comp (quotientPinch_surj k.{u})

private instance : IsScalarTower k.{u} (pinch k.{u}).ResidueField primeQ.ResidueField := by
  apply IsScalarTower.of_algebraMap_eq
  intro x
  let e := Ideal.ResidueField.mapₐ (pinch k.{u}) primeQ.{u} (pinched k.{u}).val pinch_eq_comap.{u}
  exact (e.commutes x).symm

private theorem residueDegree :
    Module.length (IsLocalRing.ResidueField R.{u}) (IsLocalRing.ResidueField S.{u}) = 2 := by
  change Module.length (pinch k.{u}).ResidueField primeQ.ResidueField = 2
  rw [← Module.length_eq_of_surjective surj_residueR.{u},
    (resEquiv k.{u} k.{u}[X] primeQ.{u}).toLinearEquiv.length_eq.symm]
  change Module.length k.{u} L.{u} = 2
  haveI : Module.Finite k.{u} L.{u} := (AdjoinRoot.powerBasis' (quadratic_monic k.{u})).finite
  rw [Module.length_eq_finrank]
  change (Module.finrank k.{u} (k.{u}[X] ⧸ primeQ.{u}) : ℕ∞) = 2
  rw [finrank_quotient_span_eq_natDegree, quadratic_natDegree]
  rfl

private theorem finiteLengthCokernel {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing B] [Algebra A B] [Finite (IsLocalRing.ResidueField B)]
    (h : ∀ s ∈ IsLocalRing.maximalIdeal B, s ∈ (Algebra.linearMap A B).range) :
    Module.length A (B ⧸ (Algebra.linearMap A B).range) ≠ ⊤ := by
  let I := (IsLocalRing.maximalIdeal B).restrictScalars A
  have hI : I ≤ (Algebra.linearMap A B).range := h
  let e := Submodule.Quotient.restrictScalarsEquiv A (IsLocalRing.maximalIdeal B)
  haveI : Finite (B ⧸ IsLocalRing.maximalIdeal B) :=
    inferInstanceAs (Finite (IsLocalRing.ResidueField B))
  haveI : Finite (B ⧸ I) := Finite.of_injective e e.injective
  haveI : Finite (B ⧸ (Algebra.linearMap A B).range) :=
    Finite.of_surjective _ (Submodule.factor_surjective hI)
  exact Module.length_ne_top_iff.mpr
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, isArtinian_of_finite⟩)

private instance : Finite (IsLocalRing.ResidueField S.{u}) := by
  haveI : Module.Finite k.{u} L.{u} := (AdjoinRoot.powerBasis' (quadratic_monic k.{u})).finite
  haveI : Finite (k.{u}[X] ⧸ primeQ.{u}) := by
    change Finite L.{u}
    exact Module.finite_of_finite k.{u}
  exact Finite.of_surjective _ (resEquiv k.{u} k.{u}[X] primeQ.{u}).surjective

set_option maxHeartbeats 500000 in
private theorem localOrderEven {x : R.{u}} (hx : x ≠ 0) : 2 ∣ (Ring.ord R.{u} x).toNat := by
  refine ord_even_of_residue_degree_two (A := R.{u}) (B := S.{u})
    normMap_injective.{u} ?_ residueDegree.{u} hx
  exact finiteLengthCokernel (A := R.{u}) (B := S.{u}) maximalIdeal_le_range.{u}

open scoped TensorProduct
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

private def coeffExtension (K E : Type*) [Field K] [Field E] [Algebra K E] :
    K[X] →ₐ[K] E[X] :=
  Polynomial.aeval X

private theorem coeffExtension_quadratic (K E : Type*) [Field K] [Field E] [Algebra K E] :
    coeffExtension K E (quadratic K) = quadratic E := by
  simp [coeffExtension, quadratic]

private def curveExtension (K E : Type*) [Field K] [Field E] [Algebra K E] :
    pinched K →ₐ[K] pinched E :=
  ((coeffExtension K E).comp (pinched K).val).codRestrict ((pinched E).restrictScalars K) fun r => by
    obtain ⟨c, t, ht⟩ := mem_pinched_iff.mp r.2
    change coeffExtension K E (r : K[X]) ∈ pinched E
    apply (mem_pinched_iff (K := E)).mpr
    refine ⟨algebraMap K E c, coeffExtension K E t, ?_⟩
    rw [ht, map_add, map_mul, coeffExtension_quadratic]
    simp [coeffExtension, IsScalarTower.algebraMap_apply K E E[X]]

private def polyBaseHom (K E : Type*) [Field K] [Field E] [Algebra K E] :
    (E ⊗[K] K[X]) →ₐ[E] E[X] :=
  AlgHom.liftEquiv K E _ _ (coeffExtension K E)

private theorem polyBase_injective (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Function.Injective (polyBaseHom K E) := by
  let g : E[X] →ₐ[E] E ⊗[K] K[X] := Polynomial.aeval (1 ⊗ₜ[K] (X : K[X]))
  have hg : g.comp (polyBaseHom K E) = AlgHom.id E _ := by
    apply Algebra.TensorProduct.ext_ring
    apply Polynomial.algHom_ext
    change g (polyBaseHom K E (1 ⊗ₜ[K] (X : K[X]))) = _
    simp [g, polyBaseHom, coeffExtension]
  exact Function.LeftInverse.injective (AlgHom.congr_fun hg)

private def curveBaseHom (K E : Type*) [Field K] [Field E] [Algebra K E] :
    (E ⊗[K] pinched K) →ₐ[E] pinched E :=
  AlgHom.liftEquiv K E _ _ (curveExtension K E)

private theorem curveBase_injective (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Function.Injective (curveBaseHom K E) := by
  let j : (E ⊗[K] pinched K) →ₗ[K] E ⊗[K] K[X] :=
    ((pinched K).val.toLinearMap).lTensor E
  have hj : Function.Injective j :=
    Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  have he : ∀ x, (curveBaseHom K E x : E[X]) = polyBaseHom K E (j x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [j, LinearMap.lTensor_tmul, polyBaseHom, curveBaseHom, AlgHom.liftEquiv_tmul]
      rw [Subalgebra.coe_smul]
      rfl
    | add a b ha hb => simp only [map_add, Subalgebra.coe_add, ha, hb]
  intro a b h
  apply hj (polyBase_injective K E _)
  rw [← he, ← he, h]

private theorem curveBase_surjective (K E : Type*) [Field K] [Field E] [Algebra K E] :
    Function.Surjective (curveBaseHom K E) := by
  let g := (pinched E).val.comp (curveBaseHom K E)
  have hle : pinched E ≤ g.range := by
    rw [pinched_eq_adjoin]
    apply Algebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · refine ⟨1 ⊗ₜ[K] ⟨quadratic K, by simpa using mul_quadratic_mem_pinched (1 : K[X])⟩, ?_⟩
      change (↑(curveBaseHom K E (1 ⊗ₜ[K] _)) : E[X]) = _
      rw [curveBaseHom, AlgHom.liftEquiv_tmul, one_smul]
      exact coeffExtension_quadratic K E
    · refine ⟨1 ⊗ₜ[K] ⟨quadratic K * X, mul_quadratic_mem_pinched X⟩, ?_⟩
      change (↑(curveBaseHom K E (1 ⊗ₜ[K] _)) : E[X]) = _
      rw [curveBaseHom, AlgHom.liftEquiv_tmul, one_smul]
      change coeffExtension K E (quadratic K * X) = _
      simp [coeffExtension_quadratic, show coeffExtension K E X = X by simp [coeffExtension]]
  intro r
  obtain ⟨x, hx⟩ := hle r.2
  exact ⟨x, Subtype.ext hx⟩

private def curveBaseEquiv (K E : Type*) [Field K] [Field E] [Algebra K E] :
    (E ⊗[K] pinched K) ≃ₐ[E] pinched E :=
  AlgEquiv.ofBijective _ ⟨curveBase_injective K E, curveBase_surjective K E⟩

private abbrev Y := Spec (CommRingCat.of (pinched k.{u}))
private abbrev X' := Spec (CommRingCat.of (pinched L.{u}))
private abbrev P := Spec (CommRingCat.of L.{u})
private abbrev y : Y.{u} ⟶ Spec (CommRingCat.of k.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap k.{u} (pinched k.{u})))
private abbrev f : X'.{u} ⟶ Y.{u} :=
  Spec.map (CommRingCat.ofHom (curveExtension k.{u} L.{u}).toRingHom)
private abbrev p : P.{u} ⟶ Spec (CommRingCat.of k.{u}) :=
  Spec.map (CommRingCat.ofHom (algebraMap k.{u} L.{u}))

private def productIso : X'.{u} ≅ pullback y.{u} p.{u} :=
  (Scheme.Spec.mapIso (curveBaseEquiv k.{u} L.{u}).toRingEquiv.toCommRingCatIso.op) ≪≫
    (pullbackSpecIso k.{u} L.{u} (pinched k.{u})).symm ≪≫ pullbackSymmetry p.{u} y.{u}

private theorem productIso_fst : productIso.hom ≫ pullback.fst y.{u} p.{u} = f.{u} := by
  simp only [productIso, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_fst,
    Iso.symm_hom, pullbackSpecIso_inv_snd]
  rw [show (Scheme.Spec.mapIso (curveBaseEquiv k.{u} L.{u}).toRingEquiv.toCommRingCatIso.op).hom =
    Spec.map (CommRingCat.ofHom (curveBaseEquiv k.{u} L.{u}).toRingEquiv.toRingHom) from rfl, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change curveBaseHom k.{u} L.{u} (1 ⊗ₜ[k.{u}] x) = _
  simp [curveBaseHom]

private theorem hasLocalProduct : OMA.S_mo_306569.HasLocalProduct f.{u} y.{u} p.{u} := by
  intro z
  refine ⟨⊤, by simp, ?_⟩
  let U : Y.Opens := ⊤
  haveI : IsIso U.ι := (Y.topIso).isIso_hom
  let m := pullback.map (U.ι ≫ y.{u}) p.{u} y.{u} p.{u} U.ι (𝟙 _) (𝟙 _) (by simp) (by simp)
  have hm : m ≫ pullback.fst y.{u} p.{u} = pullback.fst (U.ι ≫ y.{u}) p.{u} ≫ U.ι := by
    dsimp [m, pullback.map]
    rw [pullback.lift_fst]
  let e := asIso (pullback.fst f.{u} U.ι) ≪≫ productIso.{u} ≪≫ (asIso m).symm
  refine ⟨e, ?_⟩
  apply (cancel_mono U.ι).mp
  change (pullback.fst f.{u} U.ι ≫ productIso.hom ≫ inv m) ≫
    pullback.fst (U.ι ≫ y.{u}) p.{u} ≫ U.ι = pullback.snd f.{u} U.ι ≫ U.ι
  simp only [Category.assoc]
  rw [← hm, IsIso.inv_hom_id_assoc, productIso_fst.{u}, pullback.condition]

private def qIn (K : Type*) [Field K] : pinched K :=
  ⟨quadratic K, by simpa using mul_quadratic_mem_pinched (1 : K[X])⟩

private theorem pinch_radical_q {K : Type*} [Field K] :
    (Ideal.span {qIn K}).radical = pinch K := by
  apply le_antisymm
  · rw [Ideal.IsPrime.radical_le_iff inferInstance, Ideal.span_singleton_le_iff_mem]
    exact (mem_pinch _).mpr dvd_rfl
  · intro x hx
    obtain ⟨v, hv⟩ := (mem_pinch x).mp hx
    refine ⟨2, Ideal.mem_span_singleton.mpr ⟨⟨quadratic K * v ^ 2,
      mul_quadratic_mem_pinched _⟩, ?_⟩⟩
    apply Subtype.ext
    change (x : K[X]) ^ 2 = quadratic K * (quadratic K * v ^ 2)
    rw [hv]
    ring

private theorem unit_quotient_of_not_pinch {K : Type*} [Field K]
    (I : Ideal (pinched K)) (hI : I.radical = pinch K) (s : (pinch K).primeCompl) :
    IsUnit (Ideal.Quotient.mk I s.val) := by
  let v := algebraMap K (pinched K) (constantMap K s.val)
  have hs : constantMap K s.val ≠ 0 := s.2
  have hv : IsUnit (Ideal.Quotient.mk I v) :=
    ((isUnit_iff_ne_zero.mpr hs).map (algebraMap K (pinched K))).map (Ideal.Quotient.mk I)
  have hn : IsNilpotent (Ideal.Quotient.mk I (s.val - v)) := by
    have he : s.val - v ∈ pinch K := by
      change constantMap K (s.val - v) = 0
      simp [v]
    have he' : s.val - v ∈ I.radical := by rwa [hI]
    obtain ⟨n, hn⟩ := he'
    exact ⟨n, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hn⟩
  have hc : Commute (Ideal.Quotient.mk I (s.val - v)) (Ideal.Quotient.mk I v) :=
    by exact Commute.all (S := (pinched K) ⧸ I) _ _
  have hu := hn.isUnit_add_right_of_commute hv hc
  rw [← map_add, sub_add_cancel] at hu
  exact hu

private noncomputable def quotLocEquiv {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (I : Ideal A)
    (hU : ∀ s : M, IsUnit (Ideal.Quotient.mk I s.val)) :
    (A ⧸ I) ≃+* (B ⧸ I.map (algebraMap A B)) := by
  let J := I.map (algebraMap A B)
  let g : (A ⧸ I) →+* (B ⧸ J) := Ideal.quotientMap J (algebraMap A B) Ideal.le_comap_map
  have hg (x : A) : g (Ideal.Quotient.mk I x) = Ideal.Quotient.mk J (algebraMap A B x) := rfl
  refine RingEquiv.ofBijective g ⟨(injective_iff_map_eq_zero g).2 ?_, ?_⟩
  · intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [hg, Ideal.Quotient.eq_zero_iff_mem, IsLocalization.algebraMap_mem_map_algebraMap_iff M B]
      at ha
    obtain ⟨s, hs, hxa⟩ := ha
    exact ((hU ⟨s, hs⟩).mul_right_inj).mp (by
      rw [← map_mul, (Ideal.Quotient.eq_zero_iff_mem.mpr hxa), mul_zero])
  · intro b
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq M b
    obtain ⟨t, ht⟩ := (hU s).exists_right_inv
    refine ⟨Ideal.Quotient.mk I a * t, ?_⟩
    have hs : IsUnit (g (Ideal.Quotient.mk I s.val)) := (hU s).map g
    apply hs.mul_left_inj.mp
    rw [map_mul, mul_assoc, ← map_mul, mul_comm t, ht, map_one, mul_one, hg a, hg s,
      ← map_mul, IsLocalization.mk'_spec]

private theorem lengthRingEquiv {A B : Type*} [CommRing A] [CommRing B] (e : A ≃+* B) :
    Module.length A A = Module.length B B := by
  rw [Module.length, Module.length, WithBot.unbot_inj]
  exact (Order.krullDim_eq_of_orderIso e.idealComapOrderIso).symm

private theorem ordLoc_eq {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (M : Submonoid A) [IsLocalization M B] (x : A)
    (hU : ∀ s : M, IsUnit (Ideal.Quotient.mk (Ideal.span {x}) s.val)) :
    Ring.ord B (algebraMap A B x) = Ring.ord A x := by
  let I : Ideal A := Ideal.span {x}
  let J := I.map (algebraMap A B)
  have hJ : J = Ideal.span {algebraMap A B x} := by simp [J, I, Ideal.map_span]
  rw [Ring.ord, Ring.ord, ← hJ]
  rw [Module.length_eq_of_surjective (R := B ⧸ J) Ideal.Quotient.mk_surjective,
    Module.length_eq_of_surjective (R := A ⧸ I) Ideal.Quotient.mk_surjective]
  exact (lengthRingEquiv (quotLocEquiv M I hU)).symm

private theorem length_span_mul {A B : Type*} [CommRing A] [CommRing B] [IsDomain B] [Algebra A B]
    (x y : B) (hx : x ≠ 0) :
    Module.length A (B ⧸ (Ideal.span {x*y} : Ideal B)) =
      Module.length A (B ⧸ (Ideal.span {y} : Ideal B)) +
        Module.length A (B ⧸ (Ideal.span {x} : Ideal B)) := by
  let g := LinearMap.mulLeft A x
  let i (z : B) := (Ideal.span {z} : Ideal B).restrictScalars A
  have h := length_quotient_map g (fun _ _ => mul_left_cancel₀ hx) (i y)
  have hm (z : B) : z ∈ g.range ↔ z ∈ i x := by
    change (∃ c, x * c = z) ↔ z ∈ (Ideal.span {x} : Ideal B)
    rw [Ideal.mem_span_singleton]
    exact exists_congr (fun _ => eq_comm)
  have hI : (i y).map g = i (x*y) := by
    ext z
    change (∃ a, a ∈ (Ideal.span {y} : Ideal B) ∧ x * a = z) ↔ z ∈ Ideal.span {x*y}
    simp only [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨a, ⟨v, rfl⟩, rfl⟩
      exact ⟨v, mul_assoc _ _ _ |>.symm⟩
    · rintro ⟨v, rfl⟩
      exact ⟨y*v, dvd_mul_right _ _, mul_assoc _ _ _ |>.symm⟩
  rw [hI, SetLike.ext hm] at h
  change Module.length A (B ⧸ i (x*y)) = Module.length A (B ⧸ i y) +
    Module.length A (B ⧸ i x) at h
  rw [(Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {x*y} : Ideal B)).length_eq,
      (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {y} : Ideal B)).length_eq,
      (Submodule.Quotient.restrictScalarsEquiv A (Ideal.span {x} : Ideal B)).length_eq] at h
  exact h

private theorem length_linear_factor (K : Type*) [Field K] (c : K) :
    Module.length (pinched K) (K[X] ⧸ (Ideal.span {X - C c} : Ideal K[X])) = 1 := by
  let e := evalRingHom c
  let eA : pinched K →+* K := e.comp (pinched K).val.toRingHom
  letI : Algebra (pinched K) K := eA.toAlgebra
  let g : K[X] →ₗ[pinched K] K :=
    { toAddHom := e.toAddMonoidHom
      map_smul' := fun r x => by
        change e ((r : K[X]) * x) = eA r * e x
        exact e.map_mul _ _ }
  have hg : Function.Surjective g := fun x => ⟨C x, eval_C⟩
  have hA : Function.Surjective (algebraMap (pinched K) K) :=
    fun x => ⟨algebraMap K _ x, eval_C⟩
  have hk : g.ker = (Ideal.span {X - C c} : Ideal K[X]).restrictScalars (pinched K) := by
    ext x
    change eval c x = 0 ↔ x ∈ Ideal.span {X - C c}
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
    rfl
  rw [← (Submodule.Quotient.restrictScalarsEquiv (pinched K) _).length_eq, ← hk,
    (g.quotKerEquivOfSurjective hg).length_eq,
    Module.length_eq_of_surjective (R := K) hA, Module.length_eq_one]

private abbrev alpha : L.{u} := AdjoinRoot.root (quadratic k.{u})
private abbrev beta : L.{u} := -1 - alpha.{u}

private theorem quad_split : quadratic L.{u} = (X - C alpha.{u}) * (X - C beta.{u}) := by
  have h : alpha.{u} ^ 2 + alpha.{u} + 1 = 0 := by
    have h0 : (quadratic k.{u}).eval₂ (algebraMap k.{u} L.{u}) alpha.{u} = 0 := AdjoinRoot.eval₂_root _
    change (X ^ 2 + X + 1 : k.{u}[X]).eval₂ (algebraMap k.{u} L.{u}) alpha.{u} = 0 at h0
    rw [eval₂_add, eval₂_add, eval₂_pow, eval₂_X, eval₂_one] at h0
    exact h0
  have hC : C alpha.{u} ^ 2 + C alpha.{u} + 1 = (0 : L.{u}[X]) := by
    simpa only [map_add, map_pow, map_one, map_zero] using congrArg C h
  change X ^ 2 + X + 1 = (X - C alpha.{u}) * (X - C (-1 - alpha.{u}))
  rw [map_sub, map_neg, map_one]
  linear_combination hC

private def rIn : pinched L.{u} :=
  ⟨quadratic L.{u} * (X - C alpha.{u}), mul_quadratic_mem_pinched _⟩

private theorem qIn_ne_zero (K : Type*) [Field K] : qIn K ≠ 0 :=
  fun h => (quadratic_monic K).ne_zero (congrArg Subtype.val h)

private theorem rIn_ne_zero : rIn.{u} ≠ 0 := by
  intro h
  have hz : quadratic L.{u} * (X - C alpha.{u}) = 0 := congrArg Subtype.val h
  exact (mul_ne_zero (quadratic_monic L.{u}).ne_zero (X_sub_C_ne_zero alpha.{u})) hz

private theorem pinch_radical_r :
    (Ideal.span {rIn.{u}}).radical = pinch L.{u} := by
  apply le_antisymm
  · rw [Ideal.IsPrime.radical_le_iff inferInstance, Ideal.span_singleton_le_iff_mem]
    exact (mem_pinch _).mpr (dvd_mul_right _ _)
  · rw [← pinch_radical_q]
    have hle : Ideal.span {qIn L.{u}} ≤ (Ideal.span {rIn.{u}}).radical := by
      rw [Ideal.span_singleton_le_iff_mem]
      refine ⟨3, Ideal.mem_span_singleton.mpr ⟨⟨quadratic L.{u} * (X - C beta.{u}),
        mul_quadratic_mem_pinched _⟩, ?_⟩⟩
      apply Subtype.ext
      change quadratic L.{u} ^ 3 = (quadratic L.{u} * (X - C alpha.{u})) * (quadratic L.{u} * (X - C beta.{u}))
      nth_rw 1 [quad_split.{u}]
      rw [quad_split]
      ring
    exact (Ideal.radical_mono hle).trans_eq (Ideal.radical_idem _)

private theorem finiteLengthCokernel_global :
    Module.length (pinched L.{u}) (L.{u}[X] ⧸ (Algebra.linearMap (pinched L.{u}) L.{u}[X]).range) ≠ ⊤ := by
  let I : Ideal L.{u}[X] := Ideal.span {quadratic L.{u}}
  have hI : I.restrictScalars (pinched L.{u}) ≤ (Algebra.linearMap (pinched L.{u}) L.{u}[X]).range := by
    intro poly hp
    obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton.mp (show poly ∈ I from hp)
    exact ⟨⟨_, mul_quadratic_mem_pinched t⟩, rfl⟩
  haveI : Module.Finite k.{u} L.{u} := (AdjoinRoot.powerBasis' (quadratic_monic k.{u})).finite
  haveI : Finite L.{u} := Module.finite_of_finite k.{u}
  haveI : Module.Finite L.{u} (AdjoinRoot (quadratic L.{u})) :=
    (AdjoinRoot.powerBasis' (quadratic_monic L.{u})).finite
  haveI : Finite (AdjoinRoot (quadratic L.{u})) := Module.finite_of_finite L.{u}
  let e := Submodule.Quotient.restrictScalarsEquiv (pinched L.{u}) I
  haveI : Finite (L.{u}[X] ⧸ I) := inferInstanceAs (Finite (AdjoinRoot (quadratic L.{u})))
  haveI : Finite (L.{u}[X] ⧸ I.restrictScalars (pinched L.{u})) := Finite.of_injective e e.injective
  haveI : Finite (L.{u}[X] ⧸ (Algebra.linearMap (pinched L.{u}) L.{u}[X]).range) :=
    Finite.of_surjective _ (Submodule.factor_surjective hI)
  exact Module.length_ne_top_iff.mpr
    (isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, isArtinian_of_finite⟩)

private theorem order_q : Ring.ord (pinched L.{u}) (qIn L.{u}) = 2 := by
  rw [ord_eq_length_in_overring (A := pinched L.{u}) (B := L.{u}[X]) Subtype.val_injective
    finiteLengthCokernel_global.{u} (qIn_ne_zero L.{u})]
  change Module.length (pinched L.{u}) (L.{u}[X] ⧸ (Ideal.span {quadratic L.{u}} : Ideal L.{u}[X])) = 2
  rw [quad_split, length_span_mul _ _ (X_sub_C_ne_zero _), length_linear_factor,
    length_linear_factor]
  rfl

private theorem order_r : Ring.ord (pinched L.{u}) rIn.{u} = 3 := by
  rw [ord_eq_length_in_overring (A := pinched L.{u}) (B := L.{u}[X]) Subtype.val_injective
    finiteLengthCokernel_global.{u} rIn_ne_zero.{u}]
  rw [show algebraMap (pinched L.{u}) L.{u}[X] rIn.{u} = quadratic L.{u} * (X - C alpha.{u}) from rfl]
  have hq : Module.length (pinched L.{u}) (L.{u}[X] ⧸ (Ideal.span {quadratic L.{u}} : Ideal L.{u}[X])) = 2 := by
    rw [quad_split, length_span_mul _ _ (X_sub_C_ne_zero _), length_linear_factor,
      length_linear_factor]
    rfl
  rw [length_span_mul _ _ (quadratic_monic L.{u}).ne_zero, length_linear_factor, hq]
  rfl

private instance polynomialFinite (K : Type*) [Field K] : Module.Finite (pinched K) K[X] := by
  classical
  refine ⟨⟨{1, X}, ?_⟩⟩
  apply eq_top_iff.mpr
  intro r _
  have hq : quadratic K ≠ 1 := by
    intro he
    have hdeg := quadratic_natDegree K
    rw [he, natDegree_one] at hdeg
    omega
  have hd : (r %ₘ quadratic K).natDegree ≤ 1 := by
    have hh := natDegree_modByMonic_lt r (quadratic_monic K) hq
    rw [quadratic_natDegree] at hh
    omega
  obtain ⟨a, b, he⟩ := exists_eq_X_add_C_of_natDegree_le_one hd
  let S := Submodule.span (pinched K) (({1, X} : Finset K[X]) : Set K[X])
  have h1 : (1 : K[X]) ∈ S := Submodule.subset_span (by simp)
  have hX : (X : K[X]) ∈ S := Submodule.subset_span (by simp)
  have hA : (C a * X : K[X]) ∈ S := S.smul_mem (algebraMap K (pinched K) a) hX
  have hB : (C b : K[X]) ∈ S := by
    have hh := S.smul_mem (algebraMap K (pinched K) b) h1
    change C b * 1 ∈ S at hh
    rwa [mul_one] at hh
  have hQ : quadratic K * (r /ₘ quadratic K) ∈ S := by
    let q : pinched K := ⟨_, mul_quadratic_mem_pinched (r /ₘ quadratic K)⟩
    have hh := S.smul_mem q h1
    change (q : K[X]) * 1 ∈ S at hh
    simpa [q] using hh
  rw [← modByMonic_add_div r (quadratic K), he]
  exact S.add_mem (S.add_mem hA hB) hQ

private instance pinchedDimension (K : Type*) [Field K] : Ring.KrullDimLE 1 (pinched K) := by
  apply Ring.KrullDimLE.mk₁'
  intro I hI hIp
  have hker : RingHom.ker (algebraMap (pinched K) K[X]) = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective
  obtain ⟨J, hJ, hJI⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := K[X]) I
      (hker ▸ bot_le)
  have hJne : J ≠ ⊥ := by
    intro he
    subst J
    exact hI (hJI.symm.trans hker)
  haveI := hJ.isMaximal_of_ne_bot hJne
  rw [← hJI]
  exact Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := pinched K) J

private theorem closedOrGeneric (K : Type*) [Field K] (w : Spec (CommRingCat.of (pinched K)))
    (hw : w ≠ genericPoint (Spec (CommRingCat.of (pinched K)))) : IsClosed ({w} : Set _) := by
  rw [genericPoint_eq_bot_of_affine] at hw
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal w).mpr
  exact w.isPrime.isMaximal_of_ne_bot fun h => hw (PrimeSpectrum.ext h)

private instance pinchedRingNoetherian (K : Type*) [Field K] :
    IsNoetherianRing (pinched K) := Algebra.FiniteType.isNoetherianRing K _

private instance pinchedNoetherian (K : Type*) [Field K] :
    IsLocallyNoetherian (Spec (CommRingCat.of (pinched K))) := by
  apply isLocallyNoetherian_Spec.mpr
  exact Algebra.FiniteType.isNoetherianRing K _

private theorem coheightPinch (K : Type*) [Field K] :
    coheight (α := ↥(Spec (CommRingCat.of (pinched K)))) ⟨pinch K, inferInstance⟩ = 1 := by
  let z : Spec (CommRingCat.of (pinched K)) := ⟨pinch K, inferInstance⟩
  change coheight z = 1
  rw [← idealHeight_eq_coheight]
  have hn : z.asIdeal ≠ ⊥ := by
    intro e
    have hq : qIn K ∈ z.asIdeal := (mem_pinch _).mpr dvd_rfl
    rw [e, Ideal.mem_bot] at hq
    exact (quadratic_monic K).ne_zero (congrArg Subtype.val hq)
  have h := (Ideal.height_le_ringKrullDim_of_isPrime (I := z.asIdeal)).trans
    (Order.KrullDimLE.krullDim_le (α := PrimeSpectrum (pinched K)) (n := 1))
  exact le_antisymm (WithBot.coe_le_coe.mp h)
    (Order.one_le_iff_ne_zero.mpr (Ideal.height_eq_zero_iff_eq_bot.not.mpr hn))

private def globalToFunctionField (A : Type u) [CommRing A] [IsDomain A] :
    A →+* (Spec (CommRingCat.of A)).functionField :=
  by
    let T := Spec (CommRingCat.of A)
    haveI : Nonempty (⊤ : T.Opens) := ⟨⟨genericPoint T, trivial⟩⟩
    exact (T.germToFunctionField ⊤).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

private theorem globalToFunctionField_injective (A : Type u) [CommRing A] [IsDomain A] :
    Function.Injective (globalToFunctionField A) :=
  by
    let T := Spec (CommRingCat.of A)
    haveI : Nonempty (⊤ : T.Opens) := ⟨⟨genericPoint T, trivial⟩⟩
    exact (T.germToFunctionField_injective ⊤).comp
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of A)).inv).injective

private theorem schemeOrdOfGerm {T : Scheme.{u}} [IsIntegral T] [IsLocallyNoetherian T]
    (U : T.Opens) [Nonempty U] (x : T) (hxU : x ∈ U) (hx : coheight x = 1)
    (a : Γ(T, U)) (ha : a ≠ 0) :
    T.ord (T.germToFunctionField U a) x =
      ((Ring.ord (T.presheaf.stalk x) (T.presheaf.germ U x hxU a)).toNat : ℤ) := by
  rw [← T.algebraMap_germ_eq_germToFunctionField hxU]
  exact schemeOrdOfStalk x hx
    ((map_ne_zero_iff (T.presheaf.germ U x hxU).hom (germ_injective_of_isIntegral T x hxU)).mpr ha)

private theorem ringOrderOfIsoComp {R S T : CommRingCat.{u}}
    (e : S ≅ T) (f : R ⟶ S) (g : R ⟶ T) (h : f ≫ e.hom = g) (r : R) :
    Ring.ord S (f r) = Ring.ord T (g r) := by
  have he : e.commRingCatIsoToRingEquiv (f r) = g r := ConcreteCategory.congr_hom h r
  exact (ringOrderEquiv e.commRingCatIsoToRingEquiv (f r)).trans (congrArg (Ring.ord T) he)

private theorem affineStalkOrd (A : Type u) [CommRing A] (x : PrimeSpectrum A) (r : A) :
    let T := Spec (CommRingCat.of A)
    let x' : T := x
    Ring.ord (T.presheaf.stalk x') (T.presheaf.germ ⊤ x' trivial ((Scheme.ΓSpecIso (CommRingCat.of A)).inv r)) =
      Ring.ord (Localization.AtPrime x.asIdeal) (algebraMap A (Localization.AtPrime x.asIdeal) r) := by
  let C := CommRingCat.of A
  let T := Spec C
  let x' : T := x
  let B := CommRingCat.of (Localization.AtPrime x.asIdeal)
  let e : B ≅ T.presheaf.stalk x' := (Spec.stalkIso C x).symm
  let f : C ⟶ B := CommRingCat.ofHom (algebraMap A (Localization.AtPrime x.asIdeal))
  let g : C ⟶ T.presheaf.stalk x' := (Scheme.ΓSpecIso C).inv ≫ T.presheaf.germ ⊤ x' trivial
  have h : f ≫ e.hom = g := Spec.algebraMap_stalkIso_inv (R := C) x
  change Ring.ord (T.presheaf.stalk x') (T.presheaf.germ ⊤ x' trivial ((Scheme.ΓSpecIso C).inv r)) =
    Ring.ord B (algebraMap A (Localization.AtPrime x.asIdeal) r)
  have hf : f r = algebraMap A (Localization.AtPrime x.asIdeal) r :=
    CommRingCat.ofHom_apply (algebraMap A (Localization.AtPrime x.asIdeal)) r
  have hg : g r = T.presheaf.germ ⊤ x' trivial ((Scheme.ΓSpecIso C).inv r) :=
    CommRingCat.comp_apply (Scheme.ΓSpecIso C).inv (T.presheaf.germ ⊤ x' trivial) r
  exact (congrArg (Ring.ord (T.presheaf.stalk x')) hg).symm.trans
    ((ringOrderOfIsoComp e f g h r).symm.trans (congrArg (Ring.ord B) hf))

private theorem schemeOrdOfGlobal (A : Type u) [CommRing A] [IsDomain A] [IsNoetherianRing A]
    (x : PrimeSpectrum A) (hx : coheight (α := ↥(Spec (CommRingCat.of A))) x = 1) (r : A) (hr : r ≠ 0) :
    (Spec (CommRingCat.of A)).ord (globalToFunctionField A r) x =
      ((Ring.ord (Localization.AtPrime x.asIdeal)
        (algebraMap A (Localization.AtPrime x.asIdeal) r)).toNat : ℤ) := by
  let T := Spec (CommRingCat.of A)
  haveI : Nonempty (⊤ : T.Opens) := ⟨⟨genericPoint T, trivial⟩⟩
  let x' : T := x
  let e := Scheme.ΓSpecIso (CommRingCat.of A)
  letI : IsLocallyNoetherian T := (isLocallyNoetherian_Spec (R := CommRingCat.of A)).mpr inferInstance
  have ha : e.inv r ≠ 0 :=
    (map_ne_zero_iff e.inv.hom (ConcreteCategory.bijective_of_isIso e.inv).injective).mpr hr
  exact (schemeOrdOfGerm ⊤ x' trivial hx (e.inv r) ha).trans
    (congrArg (fun n : ℕ∞ => (n.toNat : ℤ)) (affineStalkOrd A x r))

private instance : Module.Finite k.{u} L.{u} := (AdjoinRoot.powerBasis' (quadratic_monic k.{u})).finite

private theorem varietySpec (K A : Type u) [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] :
    IsVarietyOver (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  have hft : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  exact ⟨inferInstance, inferInstance, hft, inferInstance⟩

private theorem varietyY : IsVarietyOver y.{u} := varietySpec k.{u} (pinched k.{u})

private theorem varietyX : IsVarietyOver (f.{u} ≫ y.{u}) := by
  have h : f.{u} ≫ y.{u} = Spec.map (CommRingCat.ofHom (algebraMap k.{u} (pinched L.{u}))) := by
    rw [← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (curveExtension k.{u} L.{u}).comp_algebraMap
  rw [h]
  letI : Algebra.FiniteType k.{u} (pinched L.{u}) := Algebra.FiniteType.trans (S := L.{u}) inferInstance inferInstance
  exact varietySpec k.{u} (pinched L.{u})

private theorem smoothP : Smooth p.{u} := by
  rw [HasRingHomProperty.Spec_iff (P := @Smooth)]
  change (algebraMap k.{u} L.{u}).Smooth
  apply RingHom.smooth_algebraMap.mpr
  exact ⟨Algebra.FormallySmooth.of_perfectField, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

private theorem properP : IsProper p.{u} := by
  haveI : IsFinite p.{u} := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  infer_instance

private def zPinch (K : Type*) [Field K] : Spec (CommRingCat.of (pinched K)) :=
  ⟨pinch K, inferInstance⟩

private theorem extension_q : curveExtension k.{u} L.{u} (qIn k.{u}) = qIn L.{u} :=
  Subtype.ext (coeffExtension_quadratic k.{u} L.{u})

private theorem extension_constant (r : pinched k.{u}) :
    constantMap L.{u} (curveExtension k.{u} L.{u} r) = algebraMap k.{u} L.{u} (constantMap k.{u} r) := by
  obtain ⟨c, t, ht⟩ := mem_pinched_iff.mp r.2
  rw [constantMap_eq r c t ht]
  apply constantMap_eq _ _ (coeffExtension k.{u} L.{u} t)
  change coeffExtension k.{u} L.{u} (r : k.{u}[X]) = _
  rw [ht, map_add, map_mul, coeffExtension_quadratic]
  simp [coeffExtension, IsScalarTower.algebraMap_apply k.{u} L.{u} L.{u}[X]]

private theorem mapsPinch : f.{u} (zPinch L.{u}) = zPinch k.{u} := by
  apply PrimeSpectrum.ext
  ext r
  change constantMap L.{u} (curveExtension k.{u} L.{u} r) = 0 ↔ constantMap k.{u} r = 0
  rw [extension_constant, map_eq_zero_iff _ (algebraMap k.{u} L.{u}).injective]

private theorem fiberPinch {x : X'.{u}} (hx : f.{u} x = zPinch k.{u}) : x = zPinch L.{u} := by
  have hq : qIn L.{u} ∈ x.asIdeal := by
    rw [← extension_q.{u}]
    change qIn k.{u} ∈ (f.{u} x).asIdeal
    rw [hx]
    exact (mem_pinch _).mpr dvd_rfl
  apply PrimeSpectrum.ext
  symm
  apply (pinchMaximal L.{u}).eq_of_le x.isPrime.ne_top
  rw [← pinch_radical_q, Ideal.IsPrime.radical_le_iff x.isPrime, Ideal.span_singleton_le_iff_mem]
  exact hq

private theorem genericFiberPinch :
    f.asFiber (zPinch L.{u}) ∈ genericPoints (f.fiber (f.{u} (zPinch L.{u}))) := by
  let e := f.fiberHomeo (f.{u} (zPinch L.{u}))
  have hone : ∀ w : f.fiber (f.{u} (zPinch L.{u})), w = f.asFiber (zPinch L.{u}) := by
    intro w
    have he : ∀ v : f.fiber (f.{u} (zPinch L.{u})), (e v : X'.{u}) = zPinch L.{u} := by
      intro v
      apply fiberPinch.{u}
      exact (e v).2.trans mapsPinch.{u}
    exact e.injective (Subtype.ext ((he w).trans (he _).symm))
  have hU : ({f.asFiber (zPinch L.{u})} : Set (f.fiber (f.{u} (zPinch L.{u})))) = Set.univ := by
    ext w
    simp [hone w]
  haveI : IrreducibleSpace (f.fiber (f.{u} (zPinch L.{u}))) :=
    (irreducibleSpace_def _).mpr (by
      change IsIrreducible (Set.univ : Set (f.fiber (f.{u} (zPinch L.{u}))))
      rw [← hU]
      exact isIrreducible_singleton)
  change closure {f.asFiber (zPinch L.{u})} ∈ irreducibleComponents _
  rw [irreducibleComponents_eq_singleton, hU, closure_univ]
  exact Set.mem_singleton _

private noncomputable def aCycle : AlgebraicCycle Y.{u} ℤ :=
  by classical exact Function.locallyFinsuppWithin.single (zPinch k.{u}) 1

private noncomputable def bCycle : AlgebraicCycle X'.{u} ℤ :=
  by classical exact Function.locallyFinsuppWithin.single (zPinch L.{u}) 1

private theorem pullbackCycles : IsSmoothCyclePullback f.{u} aCycle.{u} bCycle.{u} := by
  classical
  intro x
  by_cases hx : x = zPinch L.{u}
  · subst x
    simp [aCycle, bCycle, mapsPinch.{u}, genericFiberPinch.{u}]
  · have hfx : f.{u} x ≠ zPinch k.{u} := fun h => hx (fiberPinch.{u} h)
    simp [aCycle, bCycle, hx, hfx]

-- The two functions have orders three and two at the pinched point.
-- Both are units in the local rings at the other points.
private def pinchFunction : X'.functionField :=
  globalToFunctionField (pinched L.{u}) rIn.{u} / globalToFunctionField (pinched L.{u}) (qIn L.{u})

private theorem nonzeroGlobal (r : pinched L.{u}) (hr : r ≠ 0) :
    globalToFunctionField (pinched L.{u}) r ≠ 0 :=
  (map_ne_zero_iff (globalToFunctionField (pinched L.{u})) (globalToFunctionField_injective (pinched L.{u}))).mpr hr

private theorem bRational : bCycle.{u} ∈ RationallyTrivial X'.{u} := by
  classical
  have hr := nonzeroGlobal.{u} rIn.{u} rIn_ne_zero.{u}
  have hq := nonzeroGlobal.{u} (qIn L.{u}) (qIn_ne_zero L.{u})
  apply AddSubgroup.subset_closure
  refine ⟨X'.{u}, inferInstance, inferInstance, 𝟙 X'.{u}, inferInstance, pinchFunction.{u},
    div_ne_zero hr hq, ?_, ?_⟩
  · intro x
    change bCycle.{u} x = X'.ord pinchFunction.{u} x
    unfold pinchFunction
    rw [schemeOrdDiv x hr hq]
    by_cases h : x = zPinch L.{u}
    · subst x
      have hc : coheight (α := ↥X'.{u}) (zPinch L.{u}) = 1 := coheightPinch L.{u}
      rw [schemeOrdOfGlobal (pinched L.{u}) _ hc _ rIn_ne_zero.{u},
        schemeOrdOfGlobal (pinched L.{u}) _ hc _ (qIn_ne_zero L.{u})]
      change bCycle.{u} (zPinch L.{u}) =
        ((Ring.ord (Localization.AtPrime (pinch L.{u})) (algebraMap _ _ rIn.{u})).toNat : ℤ) -
        ((Ring.ord (Localization.AtPrime (pinch L.{u})) (algebraMap _ _ (qIn L.{u}))).toNat : ℤ)
      rw [ordLoc_eq (B := Localization.AtPrime (pinch L.{u})) (pinch L.{u}).primeCompl rIn.{u}
          (unit_quotient_of_not_pinch.{u} _ pinch_radical_r.{u}),
        ordLoc_eq (B := Localization.AtPrime (pinch L.{u})) (pinch L.{u}).primeCompl (qIn L.{u})
          (unit_quotient_of_not_pinch.{u} _ pinch_radical_q), order_r.{u}, order_q.{u}]
      simp [bCycle]
    · let v : PrimeSpectrum (pinched L.{u}) := x
      have hnr : rIn.{u} ∉ v.asIdeal := by
        intro hm
        apply h
        apply PrimeSpectrum.ext
        symm
        exact (pinchMaximal L.{u}).eq_of_le x.isPrime.ne_top (by
          rw [← pinch_radical_r.{u}, Ideal.IsPrime.radical_le_iff x.isPrime,
            Ideal.span_singleton_le_iff_mem]
          exact hm)
      have hnq : qIn L.{u} ∉ v.asIdeal := by
        intro hm
        apply h
        apply PrimeSpectrum.ext
        symm
        exact (pinchMaximal L.{u}).eq_of_le x.isPrime.ne_top (by
          rw [← pinch_radical_q, Ideal.IsPrime.radical_le_iff x.isPrime,
            Ideal.span_singleton_le_iff_mem]
          exact hm)
      by_cases hc : coheight (α := ↥X'.{u}) x = 1
      · rw [schemeOrdOfGlobal (pinched L.{u}) _ hc _ rIn_ne_zero.{u},
          schemeOrdOfGlobal (pinched L.{u}) _ hc _ (qIn_ne_zero L.{u})]
        rw [Ring.ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
          (⟨rIn.{u}, hnr⟩ : v.asIdeal.primeCompl)),
          Ring.ord_of_isUnit (IsLocalization.map_units (Localization.AtPrime v.asIdeal)
          (⟨qIn L.{u}, hnq⟩ : v.asIdeal.primeCompl))]
        simp [bCycle, h]
      · rw [Scheme.ord_eq_zero_of_coheight_neq_one (X := X'.{u}) (z := x) hc,
          Scheme.ord_eq_zero_of_coheight_neq_one (X := X'.{u}) (z := x) hc]
        simp [bCycle, h]
  · intro x hx
    exact (hx ⟨x, rfl⟩).elim

private theorem aNonrational : aCycle.{u} ∉ RationallyTrivial Y.{u} := by
  classical
  intro ha
  have hz := cycleCoeffEven (closedOrGeneric k.{u}) (zPinch k.{u}) (fun r hr => by
    let e := (Spec.stalkIso (CommRingCat.of (pinched k.{u})) (zPinch k.{u})).commRingCatIsoToRingEquiv
    rw [ringOrderEquiv e r]
    exact localOrderEven.{u} ((map_ne_zero_iff e e.injective).mpr hr)) aCycle.{u} ha
  norm_num [aCycle] at hz

end Mo306569

open Mo306569 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306569.main) := by
  intro h
  exact aNonrational
    (@h k fieldK X' Y P y f p varietyY varietyX smoothP properP
      hasLocalProduct aCycle bCycle pullbackCycles bRational)
