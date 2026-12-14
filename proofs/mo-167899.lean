import OMAStatements.S_mo_167899
import Mathlib.Algebra.Category.ModuleCat.Ext.Basic
import Mathlib.RingTheory.Regular.Category
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.Regular.Flat
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Basis.VectorSpace

open CategoryTheory Abelian RingTheory.Sequence MvPolynomial
open scoped TensorProduct Pointwise
open Algebra.TensorProduct

namespace Mo167899

-- Use the long exact Ext sequence to pass to the quotient by a regular element.
lemma ext_regular_aux {R : Type} [CommRing R] (N M : ModuleCat.{0} R)
    (rs : List R) (h : IsWeaklyRegular M rs)
    (ha : ∀ r ∈ rs, r ∈ Module.annihilator R N) :
    (∀ i < rs.length, Subsingleton (Ext N M i)) ∧
    (Subsingleton (Ext N M rs.length) →
      Subsingleton (N ⟶ ModuleCat.of R (M ⧸ (Ideal.ofList rs • ⊤ : Submodule R M)))) := by
  induction rs generalizing M with
  | nil =>
    refine ⟨by simp, fun hz => ?_⟩
    have he : Ideal.ofList ([] : List R) • (⊤ : Submodule R M) = ⊥ := by simp
    let e := (Submodule.quotEquivOfEqBot _ he).toModuleIso
    have : Subsingleton (N ⟶ M) := Ext.homEquiv₀.subsingleton_congr.mp hz
    exact (Iso.homCongr (Iso.refl N) e.symm).subsingleton_congr.mp inferInstance
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isWeaklyRegular_cons_iff M r rs).mp h
    let Q := ModuleCat.of R (QuotSMulTop r M)
    let S := M.smulShortComplex r
    have hs : S.ShortExact := hr.smulShortComplex_shortExact
    obtain ⟨hlow, hlast⟩ := ih Q hrs (fun a ha' => ha a (List.mem_cons_of_mem _ ha'))
    have hz (i : ℕ) : (Ext.mk₀ S.f).postcomp N (add_zero i) = 0 := by
      apply AddCommGrpCat.ofHom_injective
      exact Ext.postcomp_smul_id_eq_zero_of_mem_annihilator (ha r List.mem_cons_self) i
    have hcomp (i : ℕ) (x : Ext N M i) : x.comp (Ext.mk₀ S.f) (add_zero i) = 0 := by
      change ((Ext.mk₀ S.f).postcomp N (add_zero i)) x = 0
      rw [hz]
      rfl
    have hvan : ∀ i < (r :: rs).length, Subsingleton (Ext N M i) := by
      intro i hi
      apply subsingleton_of_forall_eq 0
      intro x
      cases i with
      | zero =>
        have : Mono S.f := hs.mono_f
        apply Ext.postcomp_mk₀_injective_of_mono N S.f
        rw [hz]
        rfl
      | succ i =>
        obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₁ N hs x (hcomp _ x) rfl
        have hy0 : y = 0 := (hlow i (by simpa using hi)).elim _ _
        rw [hy0, Ext.zero_comp] at hy
        exact hy.symm
    refine ⟨hvan, fun hzlast => ?_⟩
    have hQ : Subsingleton (Ext N Q rs.length) := by
      have hM : Subsingleton (Ext N M rs.length) := hvan _ (by simp)
      apply subsingleton_of_forall_eq 0
      intro x
      have hx : x.comp hs.extClass rfl = 0 := hzlast.elim _ _
      obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₃ N hs x rfl hx
      have hy0 : y = 0 := hM.elim _ _
      rw [hy0, Ext.zero_comp] at hy
      exact hy.symm
    have := hlast hQ
    exact (Iso.homCongr (Iso.refl N)
      (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs).toModuleIso.symm).subsingleton_congr.mp inferInstance

lemma regular_obstructs {R : Type} [CommRing R] (rs : List R)
    (reg : IsRegular R rs) :
    ¬ HasInjectiveDimensionLT (ModuleCat.of R R) rs.length := by
  intro h
  let I := Ideal.ofList rs
  let N := ModuleCat.of R (R ⧸ I)
  have ann : ∀ r ∈ rs, r ∈ Module.annihilator R N := by
    intro r hr
    change r ∈ Module.annihilator R (R ⧸ I)
    rw [Ideal.annihilator_quotient]
    exact Ideal.subset_span hr
  have hz := HasInjectiveDimensionLT.subsingleton (ModuleCat.of R R) rs.length rs.length le_rfl N
  have hhom := (ext_regular_aux N (ModuleCat.of R R) rs reg.1 ann).2 hz
  have eqI : I • (⊤ : Submodule R R) = I := Ideal.mul_top I
  let e : ModuleCat.of R (R ⧸ (I • (⊤ : Submodule R R))) ≅ N :=
    (Submodule.quotEquivOfEq _ _ eqI).toModuleIso
  have : Subsingleton (N ⟶ N) := (Iso.homCongr (Iso.refl N) e).subsingleton_congr.mp hhom
  have hzN : Limits.IsZero N := (Limits.IsZero.iff_id_eq_zero N).mpr (Subsingleton.elim _ _)
  have hsub : Subsingleton (R ⧸ I) := ModuleCat.isZero_iff_subsingleton.mp hzN
  exact reg.2 (by rw [eqI]; exact (Submodule.Quotient.subsingleton_iff.mp hsub).symm)

lemma polynomial_variables {F : Type} [Field F] (l : List ℕ) (hl : l.Nodup) :
    IsWeaklyRegular (MvPolynomial ℕ F) (l.map (X (R := F))) := by
  classical
  rw [isWeaklyRegular_iff (MvPolynomial ℕ F) (l.map (X (R := F)))]
  intro j hj
  have hj' : j < l.length := by simpa only [List.length_map] using hj
  let i := l[j]
  let s : Set ℕ := {a | a ∈ l.take j}
  have hi : i ∉ s := by
    change l[j] ∉ l.take j
    intro he
    obtain ⟨m, hm, hh⟩ := List.getElem_of_mem he
    have hm' : m < j := lt_of_lt_of_le hm (by simp)
    have hidx : m = j := (List.getElem_inj hl).mp (by simpa using hh)
    omega
  let I : Ideal (MvPolynomial ℕ F) := Ideal.span (X '' s)
  have hI : Ideal.ofList ((l.map (X (R := F))).take j) •
      (⊤ : Submodule (MvPolynomial ℕ F) (MvPolynomial ℕ F)) = I := by
    rw [show ∀ J : Ideal (MvPolynomial ℕ F), J •
      (⊤ : Submodule (MvPolynomial ℕ F) (MvPolynomial ℕ F)) = J from fun J => Ideal.mul_top J]
    rw [← List.map_take]
    apply congrArg Ideal.span
    ext a
    exact List.mem_map
  have hreg : IsSMulRegular ((MvPolynomial ℕ F) ⧸ I) (X (R := F) i) := by
    intro a b hab
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmul : X i * (p - q) ∈ I := by
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      rw [mul_sub, map_sub, map_mul, map_mul]
      exact sub_eq_zero.mpr hab
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change X i * (p - q) ∈ Ideal.span (X '' s) at hmul
    change p - q ∈ Ideal.span (X '' s)
    rw [mem_ideal_span_X_image] at hmul ⊢
    intro d hd
    obtain ⟨v, hv, hne⟩ := hmul (Finsupp.single i 1 + d) (by
      rw [mem_support_iff, coeff_X_mul]
      exact mem_support_iff.mp hd)
    have hvi : v ≠ i := fun e => hi (e ▸ hv)
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hvi, zero_add] at hne
    exact ⟨v, hv, hne⟩
  rw [List.getElem_map]
  exact (congrArg (fun J : Ideal (MvPolynomial ℕ F) =>
    IsSMulRegular ((MvPolynomial ℕ F) ⧸ J) (X (R := F) i)) hI).mpr hreg

noncomputable def translation {F : Type} [Field F] (c : ℕ → F) :
    MvPolynomial ℕ F ≃ₐ[F] MvPolynomial ℕ F :=
  AlgEquiv.ofAlgHom (aeval fun i => X i - C (c i)) (aeval fun i => X i + C (c i))
    (by ext i; simp) (by ext i; simp)

-- Use a rational function field with infinitely many independent variables.
abbrev P := MvPolynomial ℕ ℚ
abbrev K := FractionRing P
abbrev B := K ⊗[ℚ] P
abbrev T := K ⊗[ℚ] K

noncomputable def intoTensor : B →ₐ[ℚ] T :=
  Algebra.TensorProduct.map (AlgHom.id ℚ K) (IsScalarTower.toAlgHom ℚ P K)

noncomputable def variableInField (i : ℕ) : K := algebraMap P K (X i)

noncomputable def difference (i : ℕ) : T :=
  (1 : K) ⊗ₜ[ℚ] variableInField i - variableInField i ⊗ₜ[ℚ] (1 : K)

lemma extend_regular (rs : List B) (h : IsWeaklyRegular B rs) :
    IsWeaklyRegular T (rs.map intoTensor) := by
  let : Algebra B T := intoTensor.toAlgebra
  have : IsScalarTower K B T := IsScalarTower.of_algebraMap_eq' (R := K) (S := B) (A := T) (by
    apply RingHom.ext
    intro x
    change (x ⊗ₜ[ℚ] (1 : K)) = intoTensor (x ⊗ₜ[ℚ] (1 : P))
    simp [intoTensor])
  have := IsLocalization.tensorProduct_tensorProduct_right ℚ K (nonZeroDivisors P) K
    (by
      apply RingHom.ext
      intro x
      change intoTensor ((1 : K) ⊗ₜ[ℚ] x) = (1 : K) ⊗ₜ[ℚ] algebraMap P K x
      simp [intoTensor])
  exact h.of_isLocalization T ((nonZeroDivisors P).map (includeRight (R := ℚ) (A := K)))

lemma difference_killed (i : ℕ) : lmul' (S := K) ℚ (difference i) = 0 := by
  simp [difference]

lemma act_tmul (a b x y : K) :
    OMA.S_mo_167899.envAction ℚ K K (a ⊗ₜ[ℚ] b) (x ⊗ₜ[ℚ] y) =
      (a ⊗ₜ[ℚ] b : T) * (x ⊗ₜ[ℚ] y) := by
  rw [tmul_mul_tmul]
  rfl

lemma act_eq_mul (a x : T) :
    OMA.S_mo_167899.envAction ℚ K K a x = a * x := by
  induction a using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => exact act_tmul a b x y
    | add x y hx hy => simp [hx, hy, mul_add]
  | add a b ha hb => simp [ha, hb, add_mul]

noncomputable def tensorIso :
    OMA.S_mo_167899.tensorEnvModule ℚ K K ≅ ModuleCat.of T T := by
  let e : OMA.S_mo_167899.tensorEnvModule ℚ K K ≃ₗ[T] ModuleCat.of T T :=
    { __ := AddEquiv.refl T
      map_smul' := fun a x => act_eq_mul a x }
  exact e.toModuleIso

lemma field_fin_dim : injectiveDimension (ModuleCat.of K K) < ⊤ := by
  have : Module.Injective K K := by
    constructor
    intro X Y _ _ _ _ f hf g
    obtain ⟨s, hs⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    refine ⟨g.comp s, fun x => ?_⟩
    exact congrArg g (LinearMap.congr_fun hs x)
  have : Injective (ModuleCat.of K K) := Module.injective_object_of_injective_module K K
  exact (injectiveDimension_lt_iff.mpr
    (injective_iff_hasInjectiveDimensionLT_one.mp inferInstance)).trans (WithBot.coe_lt_coe.mpr ENat.one_lt_top)

lemma map_regular_equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (rs : List R) (h : IsWeaklyRegular R rs) : IsWeaklyRegular S (rs.map e) :=
  (e.toAddEquiv.isWeaklyRegular_congr <| List.forall₂_map_right_iff.mpr <|
    List.forall₂_same.mpr (fun r _ x => e.map_mul r x)).mp h

-- Translate the right-hand variables by their counterparts in the left field.
lemma difference_regular (n : ℕ) : IsRegular T ((List.range n).map difference) := by
  let e : MvPolynomial ℕ K ≃ₐ[K] B :=
    (translation variableInField).trans (MvPolynomial.algebraTensorAlgEquiv ℚ K).symm
  have h0 := polynomial_variables (F := K) (List.range n) List.nodup_range
  have h1 := map_regular_equiv e.toRingEquiv _ h0
  have he (i : ℕ) : intoTensor (e (X i)) = difference i := by
    change intoTensor ((MvPolynomial.algebraTensorAlgEquiv ℚ K).symm
      (MvPolynomial.aeval (fun j => X j - C (variableInField j)) (X i))) = _
    rw [aeval_X, map_sub, MvPolynomial.algebraTensorAlgEquiv_symm_X, map_sub]
    have hc : (MvPolynomial.algebraTensorAlgEquiv (σ := ℕ) ℚ K).symm
        (C (variableInField i)) = variableInField i ⊗ₜ[ℚ] (1 : P) :=
      AlgEquiv.commutes (MvPolynomial.algebraTensorAlgEquiv ℚ K).symm _
    rw [hc]
    simp [intoTensor, difference, variableInField]
  refine ⟨?_, ?_⟩
  · have hmap : ((((List.range n).map (X (R := K))).map e.toRingEquiv).map intoTensor) =
        (List.range n).map difference := by
      simp only [List.map_map]
      congr 1
      funext i
      exact he i
    exact hmap ▸ extend_regular _ h1
  · have hker : Ideal.ofList ((List.range n).map difference) ≤ RingHom.ker
        (lmul' (S := K) ℚ).toRingHom := by
      apply Ideal.span_le.mpr
      intro x hx
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      exact difference_killed i
    intro ht
    have htop : (⊤ : Ideal T) = Ideal.ofList ((List.range n).map difference) := ht.trans (Ideal.mul_top _)
    exact RingHom.ker_ne_top _ (top_unique (htop ▸ hker))

end Mo167899

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_167899.main) := by
  intro h
  have ht := h ℚ Mo167899.K Mo167899.K Mo167899.field_fin_dim
  rw [injectiveDimension_eq_of_iso Mo167899.tensorIso] at ht
  obtain ⟨n, hn⟩ := (injectiveDimension_ne_top_iff _).mp ht.ne
  exact Mo167899.regular_obstructs _ (Mo167899.difference_regular (n + 1))
    (by simpa only [List.length_map, List.length_range] using hn)
