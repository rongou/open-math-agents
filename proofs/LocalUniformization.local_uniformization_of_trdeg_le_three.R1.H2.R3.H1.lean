import OMAReductions.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R3
import Mathlib

-- Adapted from reductions/LocalUniformization.local_uniformization_of_trdeg_le_three.R1.lean (upstream)

/-!
# Proof of `LocalUniformization.local_uniformization_of_trdeg_le_three.R1.H2.R3.H1`

For a valuation subring `𝒪` of a function field `F/k` over a perfect field `k` with
`Algebra.trdeg k F ≤ 1`:
- If `Algebra.trdeg k F = 0`, `F/k` is algebraic, so `𝒪 = ⊤` and any affine model works.
- If `Algebra.trdeg k F = 1`, `exists_isTranscendenceBasis_and_isSeparable_of_perfectField`
  gives a separating transcendence basis `{t₀}`. Setting `t = t₀` if `t₀ ∈ 𝒪` else `t₀⁻¹`,
  `A₁ = k[t]` is a PID (hence Dedekind domain) with `Frac(A₁) = k(t) = k(t₀)` and `F / k(t)`
  finite separable. Its integral closure `B = integralClosure A₁ F` is a Dedekind domain
  (hence `IsRegularRing B`), finite type over `k`, contained in `𝒪`, with `Frac(B) = F`.
-/

namespace LocalUniformizationR3H1

open IsLocalRing Polynomial

private lemma isFractionRing_of_adjoin_eq_top
    {k : Type*} {F : Type*} [Field k] [Field F] [Algebra k F]
    (A : Subalgebra k F)
    (hgen : IntermediateField.adjoin k (A : Set F) = ⊤) :
    IsFractionRing A F := by
  let S : IntermediateField k F :=
    { carrier := { x : F | ∃ (a b : A), b ≠ 0 ∧ (b : F) * x = (a : F) }
      mul_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * a₂, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        calc ((b₁ : F) * (b₂ : F)) * (x * y)
            = ((b₁ : F) * x) * ((b₂ : F) * y) := by ring
          _ = (a₁ : F) * (a₂ : F) := by rw [h₁, h₂]
      one_mem' := ⟨1, 1, one_ne_zero, by simp⟩
      add_mem' := by
        rintro x y ⟨a₁, b₁, hb₁, h₁⟩ ⟨a₂, b₂, hb₂, h₂⟩
        refine ⟨a₁ * b₂ + a₂ * b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
        push_cast
        calc ((b₁ : F) * (b₂ : F)) * (x + y)
            = ((b₁ : F) * x) * (b₂ : F) + ((b₂ : F) * y) * (b₁ : F) := by ring
          _ = (a₁ : F) * (b₂ : F) + (a₂ : F) * (b₁ : F) := by rw [h₁, h₂]
      zero_mem' := ⟨0, 1, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro x ⟨a, b, hb, h⟩
        by_cases hx : x = 0
        · subst hx
          exact ⟨0, 1, one_ne_zero, by simp⟩
        · have ha : a ≠ 0 := by
            intro ha0
            have hb0 : (b : F) ≠ 0 := fun h0 => hb (Subtype.ext h0)
            have hmul : (b : F) * x = 0 := by simpa [ha0] using h
            exact (mul_ne_zero hb0 hx) hmul
          refine ⟨b, a, ha, ?_⟩
          calc (a : F) * x⁻¹ = ((b : F) * x) * x⁻¹ := by rw [h]
            _ = (b : F) := by rw [mul_assoc, mul_inv_cancel₀ hx, mul_one]
      algebraMap_mem' := fun c => ⟨algebraMap k A c, 1, one_ne_zero, by simp⟩ }
  have hAS : (A : Set F) ⊆ (S : Set F) := fun x hx => ⟨⟨x, hx⟩, 1, one_ne_zero, by simp⟩
  have htop : S = ⊤ := top_le_iff.mp (hgen ▸ IntermediateField.adjoin_le_iff.mpr hAS)
  refine ⟨?_, ?_, ?_⟩
  · intro y
    have hy : (y : A) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
    have hyF : ((y : A) : F) ≠ 0 := fun h0 => hy (Subtype.ext h0)
    exact isUnit_iff_ne_zero.mpr hyF
  · intro x
    have hx : x ∈ S := by rw [htop]; trivial
    obtain ⟨a, b, hb, h⟩ := hx
    refine ⟨(a, ⟨b, mem_nonZeroDivisors_iff_ne_zero.mpr hb⟩), ?_⟩
    simpa [mul_comm] using h
  · intro x y hxy
    exact ⟨1, by simp [Subtype.ext (show (x : F) = (y : F) from hxy)]⟩

private lemma exists_affine_model_in_valuationSubring
    (k : Type*) (F : Type*) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪) :
    ∃ (A : Subalgebra k F), (∀ a : A, (a : F) ∈ 𝒪) ∧ Algebra.FiniteType k A ∧ IsFractionRing A F := by
  classical
  obtain ⟨s, hs⟩ := IntermediateField.fg_top k F
  let t : Finset F := s.image fun x => if x ∈ 𝒪 then x else x⁻¹
  have ht_in : ∀ x ∈ (t : Set F), x ∈ 𝒪 := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image] at hx
    obtain ⟨y, _, rfl⟩ := hx
    split_ifs with h
    · exact h
    · exact (𝒪.mem_or_inv_mem y).resolve_left h
  let A : Subalgebra k F := Algebra.adjoin k (t : Set F)
  have hA_in : ∀ a : A, (a : F) ∈ 𝒪 := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx; exact ht_in x hx
    · intro c; exact hk c
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  have hfin : Algebra.FiniteType k A := Algebra.FiniteType.adjoin_of_finite t.finite_toSet
  have htop : IntermediateField.adjoin k (A : Set F) = ⊤ := by
    rw [eq_top_iff, ← hs, IntermediateField.adjoin_le_iff]
    intro x hx
    by_cases hxo : x ∈ 𝒪
    · have hxt : x ∈ (t : Set F) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hx, if_pos hxo⟩
      exact IntermediateField.subset_adjoin k (A : Set F) (Algebra.subset_adjoin hxt)
    · have hxt : x⁻¹ ∈ (t : Set F) := by
        rw [Finset.mem_coe, Finset.mem_image]
        exact ⟨x, hx, if_neg hxo⟩
      simpa using (IntermediateField.adjoin k (A : Set F)).inv_mem
        (IntermediateField.subset_adjoin k (A : Set F) (Algebra.subset_adjoin hxt))
  exact ⟨A, hA_in, hfin, isFractionRing_of_adjoin_eq_top A htop⟩

lemma hasLocalUniformization_of_isAlgebraic
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (halg : Algebra.IsAlgebraic k F) :
    𝒪.HasLocalUniformization k := by
  let : Algebra k 𝒪 := ((algebraMap k F).codRestrict 𝒪 hk).toAlgebra
  have : IsScalarTower k 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  have htop : 𝒪 = ⊤ := by
    ext x
    simp only [ValuationSubring.mem_top, iff_true]
    have hint_k : IsIntegral k x := (halg.isAlgebraic x).isIntegral
    have hint_O : IsIntegral 𝒪 x := hint_k.tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪) hint_O
    exact hy ▸ y.2
  subst htop
  obtain ⟨A, _, hfin, hfrac⟩ := exists_affine_model_in_valuationSubring k F ⊤ hk
  exact LocalUniformization.hasLocalUniformization_top A

set_option maxHeartbeats 800000 in
lemma hasLocalUniformization_of_trdeg_eq_one_perfect
    (k F : Type) [Field k] [Field F] [Algebra k F] [Algebra.EssFiniteType k F] [PerfectField k]
    (𝒪 : ValuationSubring F) (hk : ∀ x : k, algebraMap k F x ∈ 𝒪)
    (htr : Algebra.trdeg k F = 1) :
    𝒪.HasLocalUniformization k := by
  classical
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hmk : Cardinal.mk s = 1 := by
    simpa [htr] using hs.cardinalMk_eq_trdeg
  obtain ⟨hsub, ⟨t₀⟩⟩ := Cardinal.eq_one_iff_unique.mp hmk
  have hs_eq : (s : Set F) = {t₀.1} := by
    ext x
    simp only [Finset.mem_coe, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact congrArg Subtype.val (hsub.elim ⟨x, hx⟩ t₀)
    · rintro rfl
      exact t₀.2
  have ht₀_indep : ¬ IsAlgebraic k t₀.1 := by
    intro halg
    have h1 := hs.1
    rw [algebraicIndependent_iff_injective_aeval] at h1
    have hev_left : ∀ q : k[X],
        MvPolynomial.aeval (fun _ : s => Polynomial.X (R := k))
          (Polynomial.aeval (R := k) (MvPolynomial.X (R := k) t₀) q) = q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, hq₁, hq₂]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, map_mul, map_pow, AlgHom.commutes, MvPolynomial.aeval_X,
          Polynomial.algebraMap_eq, Polynomial.C_mul_X_pow_eq_monomial]
    have hev_right : ∀ q : k[X],
        MvPolynomial.aeval ((↑) : s → F)
          (Polynomial.aeval (R := k) (MvPolynomial.X (R := k) t₀) q) =
          Polynomial.aeval t₀.1 q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add q₁ q₂ hq₁ hq₂ => rw [map_add, map_add, map_add, hq₁, hq₂]
      | monomial n a =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, map_mul, map_pow,
          AlgHom.commutes, MvPolynomial.aeval_X]
    obtain ⟨p, hp0, hp⟩ := halg
    let P : MvPolynomial s k :=
      Polynomial.aeval (R := k) (MvPolynomial.X (R := k) t₀) p
    have hP0 : P ≠ 0 := by
      intro h0
      have h0' := congrArg (MvPolynomial.aeval (fun _ : s => Polynomial.X (R := k))) h0
      rw [hev_left p, map_zero] at h0'
      exact hp0 h0'
    have hPev : MvPolynomial.aeval ((↑) : s → F) P = 0 := by
      rw [hev_right p]
      exact hp
    exact hP0 (h1 (by simpa using hPev))
  let t : F := if t₀.1 ∈ 𝒪 then t₀.1 else t₀.1⁻¹
  have ht_in : t ∈ 𝒪 := by
    dsimp only [t]
    split_ifs with h
    · exact h
    · exact (𝒪.mem_or_inv_mem t₀.1).resolve_left h
  have hK_eq : IntermediateField.adjoin k ({t} : Set F) =
      IntermediateField.adjoin k (s : Set F) := by
    rw [hs_eq]
    dsimp only [t]
    split_ifs
    · rfl
    · apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact (IntermediateField.adjoin k ({t₀.1} : Set F)).inv_mem
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀.1))
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        simpa using (IntermediateField.adjoin k ({t₀.1⁻¹} : Set F)).inv_mem
          (IntermediateField.subset_adjoin k _ (Set.mem_singleton t₀.1⁻¹))
  have ht_trans : ¬ IsAlgebraic k t := by
    intro halg
    have : Algebra.IsAlgebraic k (IntermediateField.adjoin k ({t} : Set F)) :=
      IntermediateField.isAlgebraic_adjoin_simple halg.isIntegral
    have ht₀_mem : t₀.1 ∈ IntermediateField.adjoin k ({t} : Set F) := by
      rw [hK_eq]
      exact IntermediateField.subset_adjoin k (s : Set F) (Finset.mem_coe.mpr t₀.2)
    have ht₀_alg : IsAlgebraic k (⟨t₀.1, ht₀_mem⟩ : IntermediateField.adjoin k ({t} : Set F)) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact ht₀_indep (ht₀_alg.algHom (IntermediateField.val _))
  let A₁ : Subalgebra k F := Algebra.adjoin k ({t} : Set F)
  let K : IntermediateField k F := IntermediateField.adjoin k ({t} : Set F)
  have haeval_inj : Function.Injective (Polynomial.aeval (R := k) t) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    exact ht_trans ⟨p, hp0, hp⟩
  have haeval_range : (Polynomial.aeval (R := k) t).range = A₁ := by
    ext x
    rw [AlgHom.mem_range]
    change (∃ p : k[X], Polynomial.aeval t p = x) ↔ x ∈ Algebra.adjoin k ({t} : Set F)
    rw [Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  let ePoly : k[X] ≃ₐ[k] A₁ :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := k) t) haeval_inj).trans
      (Subalgebra.equivOfEq _ _ haeval_range)
  have hPIR : IsPrincipalIdealRing A₁ :=
    IsPrincipalIdealRing.of_surjective ePoly.toRingHom ePoly.surjective
  have hDed₁ : IsDedekindDomain A₁ := inferInstance
  have hA₁_le_K : A₁ ≤ K.toSubalgebra := IntermediateField.algebra_adjoin_le_adjoin k {t}
  let : Algebra A₁ K := ((Subalgebra.inclusion hA₁_le_K).toRingHom).toAlgebra
  have : IsScalarTower A₁ K F := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower k A₁ K := IsScalarTower.of_algebraMap_eq' rfl
  have hfrac_A₁_K : IsFractionRing A₁ K := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy : (y : A₁) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      refine isUnit_iff_ne_zero.mpr fun h0 => hy ?_
      have h0F : ((y : A₁) : F) = 0 := congrArg Subtype.val h0
      exact Subtype.ext h0F
    · intro x
      have hx : (x : F) ∈ IntermediateField.adjoin k ({t} : Set F) := x.2
      rw [IntermediateField.mem_adjoin_simple_iff] at hx
      obtain ⟨p, q, hpq⟩ := hx
      by_cases hq0 : Polynomial.aeval t q = 0
      · rw [hq0, div_zero] at hpq
        refine ⟨(0, 1), ?_⟩
        apply Subtype.ext
        change (x : F) * 1 = 0
        rw [mul_one, ← hpq]
      · have hqA : Polynomial.aeval t q ∈ A₁ := by
          rw [← haeval_range]; exact ⟨q, rfl⟩
        have hpA : Polynomial.aeval t p ∈ A₁ := by
          rw [← haeval_range]; exact ⟨p, rfl⟩
        have hqne : (⟨Polynomial.aeval t q, hqA⟩ : A₁) ≠ 0 := fun h => hq0 (congrArg Subtype.val h)
        refine ⟨(⟨Polynomial.aeval t p, hpA⟩, ⟨⟨Polynomial.aeval t q, hqA⟩,
          mem_nonZeroDivisors_iff_ne_zero.mpr hqne⟩), ?_⟩
        apply Subtype.ext
        change (x : F) * Polynomial.aeval t q = Polynomial.aeval t p
        rw [hpq, div_mul_cancel₀ _ hq0]
    · intro x y hxy
      have hxyF : (x : F) = (y : F) := congrArg (fun z : K => (z : F)) hxy
      exact ⟨1, by simp [Subtype.ext hxyF]⟩
  have hK_alg_F : Algebra.IsAlgebraic K F := by
    have h1 := hs.isAlgebraic_field
    have hrange : Set.range ((↑) : s → F) = (s : Set F) := Subtype.range_coe
    rw [hrange, ← hK_eq] at h1
    exact h1
  have : Algebra.EssFiniteType K F := Algebra.EssFiniteType.of_comp k K F
  have hFinDim : FiniteDimensional K F := by
    obtain ⟨u, hu⟩ := IntermediateField.fg_top K F
    have hfin : FiniteDimensional K (IntermediateField.adjoin K (u : Set F)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
    rw [hu] at hfin
    exact Module.Finite.equiv IntermediateField.topEquiv.toLinearEquiv
  have : Algebra.IsSeparable K F := by
    rw [← hK_eq] at hsep
    exact hsep
  let B_sub : Subalgebra A₁ F := integralClosure A₁ F
  let B : Subalgebra k F := B_sub.restrictScalars k
  have hA₁_in_O : ∀ a : A₁, (a : F) ∈ 𝒪 := by
    rintro ⟨a, ha⟩
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
    · intro x hx
      have hxt : x = t := Set.mem_singleton_iff.mp hx
      subst hxt
      exact ht_in
    · intro c; exact hk c
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro x y _ _ hx hy; exact mul_mem hx hy
  let : Algebra A₁ 𝒪 := ((A₁.val.toRingHom).codRestrict 𝒪 hA₁_in_O).toAlgebra
  have : IsScalarTower A₁ 𝒪 F := IsScalarTower.of_algebraMap_eq' rfl
  have hB_in_O : ∀ b : B, (b : F) ∈ 𝒪 := by
    rintro ⟨b, hb⟩
    have hint_O : IsIntegral 𝒪 b := hb.tower_top
    obtain ⟨y, hy⟩ := (isIntegrallyClosed_iff F).mp (inferInstance : IsIntegrallyClosed 𝒪) hint_O
    exact hy ▸ y.2
  have hDed_Bsub : IsDedekindDomain B_sub := integralClosure.isDedekindDomain A₁ K F
  have hDed_B : IsDedekindDomain B := hDed_Bsub
  have hReg_B : IsRegularRing B := inferInstance
  have hModFin : Module.Finite A₁ B_sub := IsIntegralClosure.finite A₁ K F B_sub
  have hFT_k_B : Algebra.FiniteType k B := by
    obtain ⟨u, hu⟩ := Module.Finite.fg_top (R := A₁) (M := B_sub)
    let tB : B := ⟨t, algebraMap_mem B_sub ⟨t, Algebra.subset_adjoin (Set.mem_singleton t)⟩⟩
    let genB : Finset B := insert tB (u.image fun b => (⟨b.1, b.2⟩ : B))
    refine ⟨⟨genB, eq_top_iff.mpr fun b _ => ?_⟩⟩
    have hb_span : (⟨b.1, b.2⟩ : B_sub) ∈ Submodule.span A₁ (u : Set B_sub) := by
      rw [hu]; trivial
    have hA₁_sub : ∀ a : A₁, (⟨a.1, algebraMap_mem B_sub a⟩ : B) ∈
        Algebra.adjoin k (genB : Set B) := by
      rintro ⟨a, ha⟩
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
      · intro x hx
        have hxt : x = t := Set.mem_singleton_iff.mp hx
        subst hxt
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr (Finset.mem_insert_self tB _))
      · intro c; exact Subalgebra.algebraMap_mem _ c
      · intro x y _ _ hx hy; exact add_mem hx hy
      · intro x y _ _ hx hy; exact mul_mem hx hy
    have hspan_mem : ∀ x : B_sub, x ∈ Submodule.span A₁ (u : Set B_sub) →
        (⟨x.1, x.2⟩ : B) ∈ Algebra.adjoin k (genB : Set B) := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · intro y hy
        exact Algebra.subset_adjoin (Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨y, hy, rfl⟩)))
      · exact zero_mem _
      · intro y z _ _ hy hz; exact add_mem hy hz
      · intro a y _ hy
        have hmul : (⟨(a • y).1, (a • y).2⟩ : B) =
            (⟨a.1, algebraMap_mem B_sub a⟩ : B) * (⟨y.1, y.2⟩ : B) := rfl
        rw [hmul]
        exact mul_mem (hA₁_sub a) hy
    exact hspan_mem ⟨b.1, b.2⟩ hb_span
  have hFrac_Bsub : IsFractionRing B_sub F :=
    IsIntegralClosure.isFractionRing_of_finite_extension A₁ K F (integralClosure A₁ F)
  have hFrac_B : IsFractionRing B F := by
    refine ⟨?_, ?_, ?_⟩
    · intro y
      have hy : (y : B) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp y.2
      exact isUnit_iff_ne_zero.mpr fun h0 => hy (Subtype.ext h0)
    · intro x
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors B_sub) x
      have hb0 : (b : B_sub) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp b.2
      have hbB0 : (⟨b.1.1, b.1.2⟩ : B) ≠ 0 := fun h => hb0 (Subtype.ext (congrArg Subtype.val h))
      refine ⟨(⟨a.1, a.2⟩, ⟨⟨b.1.1, b.1.2⟩, mem_nonZeroDivisors_iff_ne_zero.mpr hbB0⟩), hab⟩
    · intro x y hxy
      exact ⟨1, by simp [Subtype.ext (show (x : F) = (y : F) from hxy)]⟩
  exact ValuationSubring.hasLocalUniformization_of_isRegularRing 𝒪 B hB_in_O

end LocalUniformizationR3H1

theorem OMA.solution :
    OMA.R_LocalUniformization_local_uniformization_of_trdeg_le_three_R1_H2_R3.H1 := by
  intro k F _ _ _ _ p _ _ _ 𝒪 hk htr
  rcases eq_or_lt_of_le htr with h1 | h0
  · exact LocalUniformizationR3H1.hasLocalUniformization_of_trdeg_eq_one_perfect k F 𝒪 hk h1
  · have htr0 : Algebra.trdeg k F = 0 := by
      have : Algebra.trdeg k F < 1 := h0
      exact Cardinal.lt_one_iff.mp this
    exact LocalUniformizationR3H1.hasLocalUniformization_of_isAlgebraic k F 𝒪 hk
      (trdeg_eq_zero_iff.mp htr0)
