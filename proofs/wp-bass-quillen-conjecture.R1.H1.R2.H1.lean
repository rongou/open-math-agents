import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Regular.ProjectiveDimension
import Mathlib.RingTheory.Regular.Free
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.KrullDimension.Regular
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace OMA.AuslanderBuchsbaum

open IsLocalRing Ideal Module CategoryTheory Abelian
open scoped Pointwise TensorProduct

/-! ### Section 1: Regular local rings are integral domains -/

lemma maximalIdeal_ne_sq_of_ne_bot {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (h : maximalIdeal R ≠ ⊥) : ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
  intro hle
  apply h
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
    (IsNoetherian.noetherian _)
  · simpa [sq, smul_eq_mul] using hle
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

lemma exists_notMem_sq_and_notMem_primes {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : maximalIdeal R ≠ ⊥)
    {S : Set (Ideal R)} (hSfin : S.Finite)
    (hSprime : ∀ P ∈ S, P.IsPrime) (hSne : ∀ P ∈ S, P ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ S, x ∉ P := by
  by_contra! hall
  let S' : Set (Ideal R) := insert (maximalIdeal R ^ 2) S
  have hS'fin : S'.Finite := hSfin.insert _
  have hcov : ((maximalIdeal R : Set R) ⊆ ⋃ I ∈ S', (I : Set R)) := by
    intro x hx
    by_cases hx2 : x ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
    · obtain ⟨P, hPS, hxP⟩ := hall x hx hx2
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hPS) hxP
  have hsub := (Ideal.subset_union_prime_finite (f := id) hS'fin
    (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
    (fun I hI hne _ => hSprime I ((Set.mem_insert_iff.mp hI).resolve_left hne))).mp hcov
  obtain ⟨I, hIS', hle⟩ := hsub
  rcases Set.mem_insert_iff.mp hIS' with rfl | hIS
  · exact maximalIdeal_ne_sq_of_ne_bot h hle
  · have heq : I = maximalIdeal R :=
      le_antisymm (le_maximalIdeal (hSprime I hIS).ne_top) hle
    exact hSne I hIS heq

lemma toCotangent_ne_zero_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal R).toCotangent ⟨x, hx⟩ ≠ 0 := by
  intro h0
  rw [Ideal.toCotangent_eq_zero] at h0
  exact hx2 h0

lemma exists_ideal_compl_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ (n : ℕ) (y : Fin n → R),
      n + 1 = (maximalIdeal R).spanFinrank ∧
      (∀ i, y i ∈ maximalIdeal R) ∧
      Ideal.span {x} ⊔ Ideal.span (Set.range y) = maximalIdeal R ∧
      x ∉ Ideal.span (Set.range y) ⊔ maximalIdeal R ^ 2 := by
  classical
  let k := ResidueField R
  let v₀ : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
  have hv₀ : v₀ ≠ 0 := toCotangent_ne_zero_of_notMem_sq hx hx2
  let L : Submodule k (CotangentSpace R) := Submodule.span k {v₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  have : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite R (CotangentSpace R) :=
    Module.Finite.of_surjective (maximalIdeal R).toCotangent (Ideal.toCotangent_surjective _)
  have : Module.Finite k (CotangentSpace R) :=
    Module.Finite.of_restrictScalars_finite R k (CotangentSpace R)
  have hdimL : Module.finrank k L = 1 := finrank_span_singleton hv₀
  have hdimSum : Module.finrank k L + Module.finrank k W = Module.finrank k (CotangentSpace R) :=
    Submodule.finrank_add_eq_of_isCompl hW
  have hrank : (maximalIdeal R).spanFinrank = Module.finrank k (CotangentSpace R) :=
    IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg (IsNoetherian.noetherian _)
  let n := Module.finrank k W
  let bW : Basis (Fin n) k W := Module.finBasis k W
  have hsurj : Function.Surjective (maximalIdeal R).toCotangent := Ideal.toCotangent_surjective _
  choose ymem hy using fun i : Fin n => hsurj (bW i).1
  let y : Fin n → R := fun i => (ymem i).1
  refine ⟨n, y, by omega, fun i => (ymem i).2, ?_, ?_⟩
  · let J : Ideal R := Ideal.span {x} ⊔ Ideal.span (Set.range y)
    have hJle : J ≤ maximalIdeal R := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx) ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ymem i).2
    refine le_antisymm hJle ?_
    have hcot : maximalIdeal R ≤ J ⊔ maximalIdeal R • maximalIdeal R := by
      intro z hz
      have hmem : (maximalIdeal R).toCotangent ⟨z, hz⟩ ∈ L ⊔ W := by rw [hW.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, huL, w, hwW, huw⟩ := hmem
      rw [Submodule.mem_span_singleton] at huL
      obtain ⟨c, rfl⟩ := huL
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hwrep : w = ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • (bW i).1 := by
        have h : (⟨w, hwW⟩ : W) = ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • bW i :=
          (bW.sum_repr ⟨w, hwW⟩).symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val h
      choose coeff hcoeff using fun i : Fin n => Ideal.Quotient.mk_surjective (bW.repr ⟨w, hwW⟩ i)
      let t : R := r * x + ∑ i : Fin n, coeff i * y i
      have htJ : t ∈ J := by
        apply Ideal.add_mem
        · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ r (Ideal.subset_span rfl))
        · apply Ideal.mem_sup_right
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_left _ (coeff i) (Ideal.subset_span ⟨i, rfl⟩)
      have htm : t ∈ maximalIdeal R := hJle htJ
      have htcot : (maximalIdeal R).toCotangent ⟨t, htm⟩ = (maximalIdeal R).toCotangent ⟨z, hz⟩ := by
        rw [← huw, hwrep]
        have h1 : (⟨t, htm⟩ : maximalIdeal R) =
            r • (⟨x, hx⟩ : maximalIdeal R) + ∑ i : Fin n, coeff i • ymem i := by
          ext
          simp [t, y, smul_eq_mul]
        have hterm1 : (maximalIdeal R).toCotangent (r • (⟨x, hx⟩ : maximalIdeal R)) =
            (Ideal.Quotient.mk (maximalIdeal R) r) • v₀ := by
          rw [map_smul]
          rfl
        have hterm2 : ∑ i : Fin n, (maximalIdeal R).toCotangent (coeff i • ymem i) =
            ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • (bW i).1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, hy i, ← hcoeff i]
          rfl
        rw [h1, map_add, map_sum, hterm1, hterm2]
        rfl
      have hdiff : z - t ∈ maximalIdeal R ^ 2 := by
        have hsub0 : (maximalIdeal R).toCotangent (⟨z - t, Ideal.sub_mem _ hz htm⟩ : maximalIdeal R) = 0 := by
          have : (⟨z - t, Ideal.sub_mem _ hz htm⟩ : maximalIdeal R) = ⟨z, hz⟩ - ⟨t, htm⟩ := rfl
          rw [this, map_sub, htcot, sub_self]
        rwa [Ideal.toCotangent_eq_zero] at hsub0
      have hz_eq : z = t + (z - t) := by ring
      rw [hz_eq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left htJ)
        (Ideal.mem_sup_right (by simpa [sq, smul_eq_mul] using hdiff))
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) hcot
  · intro hxmem
    rw [Submodule.mem_sup] at hxmem
    obtain ⟨u, hu, s, hs, hxs⟩ := hxmem
    have hyle : Ideal.span (Set.range y) ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ymem i).2
    have hum : u ∈ maximalIdeal R := hyle hu
    have hsm : s ∈ maximalIdeal R := (Ideal.pow_le_self (by decide : 2 ≠ 0)) hs
    have hv₀_eq : v₀ = (maximalIdeal R).toCotangent ⟨u, hum⟩ := by
      have h1 : (⟨x, hx⟩ : maximalIdeal R) = ⟨u, hum⟩ + ⟨s, hsm⟩ := by ext; exact hxs.symm
      rw [show v₀ = (maximalIdeal R).toCotangent ⟨x, hx⟩ from rfl, h1, map_add,
        (Ideal.toCotangent_eq_zero (maximalIdeal R) ⟨s, hsm⟩).mpr hs, add_zero]
    have huW_gen : ∀ u', u' ∈ Ideal.span (Set.range y) →
        ∀ hu'm : u' ∈ maximalIdeal R, (maximalIdeal R).toCotangent ⟨u', hu'm⟩ ∈ W := by
      intro u' hu'
      induction hu' using Submodule.span_induction with
      | mem a ha =>
        intro ham
        obtain ⟨i, rfl⟩ := ha
        change (maximalIdeal R).toCotangent (ymem i) ∈ W
        rw [hy i]
        exact (bW i).2
      | zero =>
        intro _
        change (maximalIdeal R).toCotangent (0 : maximalIdeal R) ∈ W
        rw [map_zero]
        exact W.zero_mem
      | add a b ha hb iha ihb =>
        intro habm
        have ham : a ∈ maximalIdeal R := hyle ha
        have hbm : b ∈ maximalIdeal R := hyle hb
        have : (⟨a + b, habm⟩ : maximalIdeal R) = ⟨a, ham⟩ + ⟨b, hbm⟩ := rfl
        rw [this, map_add]
        exact W.add_mem (iha ham) (ihb hbm)
      | smul r a ha iha =>
        intro hram
        have ham : a ∈ maximalIdeal R := hyle ha
        have : (⟨r • a, hram⟩ : maximalIdeal R) = r • ⟨a, ham⟩ := rfl
        rw [this, map_smul]
        exact W.smul_mem (Ideal.Quotient.mk (maximalIdeal R) r) (iha ham)
    have hmemLW : v₀ ∈ L ⊓ W := ⟨Submodule.subset_span rfl, hv₀_eq ▸ huW_gen u hu hum⟩
    rw [hW.inf_eq_bot] at hmemLW
    exact hv₀ hmemLW

lemma isLocalRing_quotient_of_ne_top {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

lemma maximalIdeal_quotient_eq_map {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) :
    let _ := isLocalRing_quotient_of_ne_top hI
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  let _ := isLocalRing_quotient_of_ne_top hI
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm

lemma mk_mem_map_iff_mem_sup {R : Type*} [CommRing R] (I J : Ideal R) (r : R) :
    Ideal.Quotient.mk I r ∈ J.map (Ideal.Quotient.mk I) ↔ r ∈ J ⊔ I := by
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨a, ha, har⟩
    have hdiff : r - a ∈ I := (Ideal.Quotient.eq (I := I)).mp har.symm
    have : r = a + (r - a) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hdiff)
  · intro hr
    rw [Submodule.mem_sup] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    exact ⟨a, ha, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]⟩

lemma spanFinrank_maximalIdeal_quotient_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ := isLocalRing_quotient_of_ne_top hne
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ := isLocalRing_quotient_of_ne_top hne
  have hmap : maximalIdeal (R ⧸ Ideal.span {x}) = (maximalIdeal R).map (Ideal.Quotient.mk _) :=
    maximalIdeal_quotient_eq_map hne
  obtain ⟨n, y, hn, _, hspan, _⟩ := exists_ideal_compl_of_notMem_sq hx hx2
  have hle : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ n := by
    have heq : maximalIdeal (R ⧸ Ideal.span {x}) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i))) := by
      rw [hmap, ← hspan, Ideal.map_sup, Ideal.map_span, Ideal.map_span]
      have hx0 : Ideal.span (Ideal.Quotient.mk (Ideal.span {x}) '' {x}) = ⊥ := by
        rw [Set.image_singleton]
        have hmk0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [hmk0, Ideal.span_singleton_zero]
      rw [hx0, bot_sup_eq]
      congr 1
      ext z
      simp
    rw [heq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ (Set.univ : Set (Fin n)).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le Set.finite_univ
      _ = n := by simp
  have hge : (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hfg : (maximalIdeal (R ⧸ Ideal.span {x})).FG := IsNoetherian.noetherian _
    let s := (maximalIdeal (R ⧸ Ideal.span {x})).generators
    have hsfin : s.Finite := Submodule.FG.finite_generators hfg
    have hscard : s.ncard = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank :=
      Submodule.FG.generators_ncard hfg
    have hsspan : Ideal.span s = maximalIdeal (R ⧸ Ideal.span {x}) :=
      (maximalIdeal (R ⧸ Ideal.span {x})).span_generators
    choose lift hlift using fun z : R ⧸ Ideal.span {x} =>
      Ideal.Quotient.mk_surjective (I := Ideal.span {x}) z
    let t : Set R := insert x (lift '' s)
    have htspan : Ideal.span t = maximalIdeal R := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro r hr
        rcases Set.mem_insert_iff.mp hr with rfl | ⟨z, hz, rfl⟩
        · exact hx
        · have hz' : Ideal.Quotient.mk (Ideal.span {x}) (lift z) ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
            rw [hlift z, ← hsspan]
            exact Ideal.subset_span hz
          rw [hmap, mk_mem_map_iff_mem_sup] at hz'
          have hle' : maximalIdeal R ⊔ Ideal.span {x} = maximalIdeal R :=
            sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx)
          rwa [hle'] at hz'
      · intro r hr
        have hrm : Ideal.Quotient.mk (Ideal.span {x}) r ∈ Ideal.span s := by
          rw [hsspan, hmap]
          exact Ideal.mem_map_of_mem _ hr
        have hmap_t : Ideal.map (Ideal.Quotient.mk (Ideal.span {x})) (Ideal.span (lift '' s)) = Ideal.span s := by
          rw [Ideal.map_span, ← Set.image_comp]
          have : (Ideal.Quotient.mk (Ideal.span {x}) ∘ lift) '' s = s := by
            ext z
            simp [hlift]
          rw [this]
        rw [← hmap_t, mk_mem_map_iff_mem_sup] at hrm
        rw [show t = {x} ∪ (lift '' s) from rfl, Ideal.span_union, sup_comm]
        exact hrm
    calc (maximalIdeal R).spanFinrank
        = (Ideal.span t).spanFinrank := by rw [htspan]
      _ ≤ t.ncard := Submodule.spanFinrank_span_le_ncard_of_finite ((hsfin.image lift).insert x)
      _ ≤ (lift '' s).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ s.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le hsfin) 1
      _ = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by rw [hscard]
  omega

lemma isRegularLocalRing_quotient_span_singleton {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ := isLocalRing_quotient_of_ne_top hne
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ := isLocalRing_quotient_of_ne_top hne
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hsf := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
  have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdim : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx
    have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by
      ext z
      rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy.symm⟩⟩
    rwa [heq] at h1
  have hcast : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + (1 : ℕ) ≤
      ringKrullDim (R ⧸ Ideal.span {x}) + (1 : ℕ) := by
    calc ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + (1 : ℕ)
        = (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
          norm_cast
      _ = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by rw [hsf]
      _ = ringKrullDim R := hreg
      _ ≤ ringKrullDim (R ⧸ Ideal.span {x}) + (1 : ℕ) := by simpa using hdim
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp hcast

lemma isDomain_of_isPrime_bot {R : Type*} [CommRing R] (h : (⊥ : Ideal R).IsPrime) : IsDomain R := by
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 => h.ne_top
    (Ideal.eq_top_of_isUnit_mem ⊥ (by rw [← h01]; exact zero_mem _) isUnit_one)⟩⟩
  have hnz : NoZeroDivisors R := ⟨fun {a b} hab => by
    have hmem : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
    simpa only [Ideal.mem_bot] using h.mem_or_mem hmem⟩
  exact NoZeroDivisors.to_isDomain R

lemma isField_of_spanFinrank_maximalIdeal_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hd : (maximalIdeal R).spanFinrank = 0) : IsField R := by
  have hbot : maximalIdeal R = ⊥ := by
    have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    have hcard : (maximalIdeal R).generators.ncard = 0 := by
      rw [Submodule.FG.generators_ncard hfg, hd]
    have hemp : (maximalIdeal R).generators = ∅ :=
      (Set.ncard_eq_zero (Submodule.FG.finite_generators hfg)).mp hcard
    rw [← (maximalIdeal R).span_generators, hemp]
    exact Submodule.span_empty
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot

lemma isDomain_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R
  | 0, R, _, _, hd => by
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd).toField
    infer_instance
  | d + 1, R, _, _, hd => by
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      omega
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hmin_prime : ∀ P ∈ minimalPrimes R, P.IsPrime := fun P hP => hP.1.1
    have hmin_ne_max : ∀ P ∈ minimalPrimes R, P ≠ maximalIdeal R := by
      intro P hP hEq
      have hdim0 : ringKrullDim R ≤ 0 := by
        have hzero : Ring.KrullDimLE 0 R := by
          rw [Ring.krullDimLE_zero_iff_forall_minimalPrimes_isMaximal]
          intro Q hQ
          have hle : Q ≤ maximalIdeal R := le_maximalIdeal hQ.1.1.ne_top
          rw [← hEq] at hle
          have hQeq : Q = P := le_antisymm hle (hP.2 ⟨hQ.1.1, bot_le⟩ hle)
          rw [hQeq, hEq]
          exact maximalIdeal.isMaximal R
        exact hzero.krullDim_le
      have hreg : ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
        rw [← hd]
        exact IsRegularLocalRing.spanFinrank_maximalIdeal
      rw [← hreg] at hdim0
      have : d + 1 ≤ 0 := by exact_mod_cast hdim0
      omega
    obtain ⟨x, hx, hx2, hxnot⟩ :=
      exists_notMem_sq_and_notMem_primes hne_bot hmin_fin hmin_prime hmin_ne_max
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton hx hx2
    have hsf : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
      omega
    have hdomQ : IsDomain (R ⧸ Ideal.span {x}) :=
      isDomain_of_isRegularLocalRing_aux d (R ⧸ Ideal.span {x}) hsf
    have hprime_x : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hdomQ
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Ideal.span {x}) bot_le
    have : P.IsPrime := hPmin.1.1
    have hxP : x ∉ P := hxnot P hPmin
    have hPsmul : P ≤ Ideal.span {x} • P := by
      intro a ha
      have ha' : a ∈ Ideal.span {x} := hPle ha
      rw [Ideal.mem_span_singleton] at ha'
      obtain ⟨r, rfl⟩ := ha'
      have hr : r ∈ P := (hPmin.1.1.mem_or_mem ha).resolve_left hxP
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hr
    have hPbot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) P
        (IsNoetherian.noetherian P) hPsmul
        (((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx).trans
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))
    exact isDomain_of_isPrime_bot (hPbot ▸ hPmin.1.1)

lemma isDomain_of_isRegularLocalRing (R : Type) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl

lemma prime_of_notMem_maximalIdeal_sq {R : Type} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) : Prime x := by
  have : IsDomain R := isDomain_of_isRegularLocalRing R
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (zero_mem _)
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
  have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    isRegularLocalRing_quotient_span_singleton hx hx2
  have : IsDomain (R ⧸ Ideal.span {x}) := isDomain_of_isRegularLocalRing (R ⧸ Ideal.span {x})
  have hpr : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  exact (Ideal.span_singleton_prime hx0).mp hpr

/-! ### Section 2: Finite global dimension of regular local rings -/

lemma hasProjectiveDimensionLE_of_shortExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of R A) n]
    [HasProjectiveDimensionLE (ModuleCat.of R B) (n + 1)] :
    HasProjectiveDimensionLE (ModuleCat.of R C) (n + 1) := by
  have hcomp : g.comp f = 0 := by
    ext a
    change g (f a) = 0
    rw [← LinearMap.mem_ker, ← hex]
    exact ⟨a, rfl⟩
  let S : ShortComplex (ModuleCat.{0} R) := ModuleCat.shortComplexOfCompEqZero f g hcomp
  have hS : S.ShortExact := {
    exact := (ShortComplex.moduleCat_exact_iff S).mpr fun b hb => by
      change b ∈ LinearMap.ker g at hb
      rw [← hex] at hb
      exact hb
    mono_f := (ModuleCat.mono_iff_injective _).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hg
  }
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) inferInstance inferInstance

lemma hasProjectiveDimensionLE_restrictScalars_succ {R : Type} [CommRing R]
    {x : R} (hreg : IsSMulRegular R x) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module (R ⧸ Ideal.span {x}) M]
      [Module R M] [IsScalarTower R (R ⧸ Ideal.span {x}) M],
      HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) M) n →
      HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1)
  | 0, M, _, _, _, _, hM => by
    let Rbar := R ⧸ Ideal.span {x}
    have : Projective (ModuleCat.of Rbar M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective Rbar M := (IsProjective.iff_projective (R := Rbar) M).mpr inferInstance
    obtain ⟨f, hf⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination Rbar (fun m : M => m)) LinearMap.id
      (fun m => ⟨Finsupp.single m 1, by simp⟩)
    let ret : Retract (ModuleCat.of R M) (ModuleCat.of R (M →₀ Rbar)) := {
      i := ModuleCat.ofHom (f.restrictScalars R)
      r := ModuleCat.ofHom ((Finsupp.linearCombination Rbar (fun m : M => m)).restrictScalars R)
      retract := by
        ext m
        exact LinearMap.congr_fun hf m
    }
    let mulX : (M →₀ R) →ₗ[R] (M →₀ R) := x • LinearMap.id
    let proj : (M →₀ R) →ₗ[R] (M →₀ Rbar) :=
      Finsupp.mapRange.linearMap (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap
    have hmulX_inj : Function.Injective mulX := by
      intro u v huv
      ext m
      have hm : x * u m = x * v m := by
        have := congrArg (fun w => w m) huv
        simpa [mulX, smul_eq_mul] using this
      exact hreg hm
    have hproj_surj : Function.Surjective proj :=
      Finsupp.mapRange_surjective _ rfl Ideal.Quotient.mk_surjective
    have hrange_ker : LinearMap.range mulX = LinearMap.ker proj := by
      ext u
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨v, rfl⟩
        ext m
        change Ideal.Quotient.mk (Ideal.span {x}) (x * v m) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · intro hu
        have hmem : ∀ m, u m ∈ Ideal.span {x} := fun m => by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          exact congrArg (fun w => w m) hu
        choose v hv using fun m => Ideal.mem_span_singleton.mp (hmem m)
        refine ⟨Finsupp.onFinset u.support v (fun m hvm => ?_), ?_⟩
        · rw [Finsupp.mem_support_iff]
          intro hu0
          apply hvm
          apply hreg
          change x * v m = x * 0
          rw [mul_zero, ← hv m, hu0]
        · ext m
          change x * v m = u m
          exact (hv m).symm
    have : Projective (ModuleCat.of R (M →₀ R)) :=
      (IsProjective.iff_projective (R := R) (M →₀ R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 1 :=
      hasProjectiveDimensionLT_of_ge _ 1 2 (by decide)
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) 1 :=
      hasProjectiveDimensionLE_of_shortExact mulX proj hmulX_inj hproj_surj hrange_ker 0
    exact ret.hasProjectiveDimensionLT 2
  | n + 1, M, _, _, _, _, hM => by
    let Rbar := R ⧸ Ideal.span {x}
    let g : (M →₀ Rbar) →ₗ[Rbar] M := Finsupp.linearCombination Rbar (fun m : M => m)
    have hg : Function.Surjective g := fun m => ⟨Finsupp.single m 1, by simp [g]⟩
    let K := LinearMap.ker g
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
    have : Projective (ModuleCat.of Rbar (M →₀ Rbar)) :=
      (IsProjective.iff_projective (R := Rbar) (M →₀ Rbar)).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of Rbar K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    have hKR : HasProjectiveDimensionLE (ModuleCat.of R K) (n + 1) :=
      hasProjectiveDimensionLE_restrictScalars_succ hreg n K hK
    have hP0 : HasProjectiveDimensionLE (ModuleCat.of Rbar (M →₀ Rbar)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have hPR1 : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) 1 :=
      hasProjectiveDimensionLE_restrictScalars_succ hreg 0 (M →₀ Rbar) hP0
    have hPR : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) (n + 2) :=
      hasProjectiveDimensionLT_of_ge _ 2 (n + 3) (by omega)
    let fR : K →ₗ[R] (M →₀ Rbar) := K.subtype.restrictScalars R
    have hfR : Function.Injective fR := Subtype.val_injective
    have hexR : LinearMap.range fR = LinearMap.ker (g.restrictScalars R) := by
      ext v
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    exact hasProjectiveDimensionLE_of_shortExact (A := K) (B := M →₀ Rbar)
      fR (g.restrictScalars R) hfR hg hexR (n + 1)

lemma hasProjectiveDimensionLE_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        HasProjectiveDimensionLE (ModuleCat.of R M) d
  | 0, R, _, _, hd, M, _, _, _ => by
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd).toField
    have : Projective (ModuleCat.of R M) :=
      (IsProjective.iff_projective (R := R) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | d + 1, R, _, _, hd, M, _, _, _ => by
    have : IsDomain R := isDomain_of_isRegularLocalRing R
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      omega
    obtain ⟨x, hx, hx2, _⟩ := exists_notMem_sq_and_notMem_primes hne_bot Set.finite_empty
      (fun _ h => h.elim) (fun _ h => h.elim)
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    have hregR : IsSMulRegular R x := IsSMulRegular.of_right_eq_zero_of_smul fun {a} h =>
      (mul_eq_zero.mp h).resolve_left hx0
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton hx hx2
    have hsf : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
      omega
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    let N := LinearMap.ker g
    have : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    have hregN : IsSMulRegular N x := by
      intro a b hab
      ext i
      have hi : x * a.1 i = x * b.1 i := congrArg (fun v : N => v.1 i) hab
      exact hregR hi
    have : Module.Finite R (QuotSMulTop x N) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x N) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x N)
    have hQbar : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x N)) d :=
      hasProjectiveDimensionLE_of_isRegularLocalRing_aux d (R ⧸ Ideal.span {x}) hsf (QuotSMulTop x N)
    have hQR : HasProjectiveDimensionLE (ModuleCat.of R (QuotSMulTop x N)) (d + 1) :=
      hasProjectiveDimensionLE_restrictScalars_succ hregR d (QuotSMulTop x N) hQbar
    have hpdQ : projectiveDimension (ModuleCat.of R (QuotSMulTop x N)) ≤ (d + 1 : ℕ) :=
      (projectiveDimension_le_iff _ _).mpr hQR
    have hpdEq := ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular
      (ModuleCat.of R N) x hregN hx
    rw [hpdEq] at hpdQ
    have hpdN : projectiveDimension (ModuleCat.of R N) ≤ d := by
      rw [Nat.cast_add, Nat.cast_one] at hpdQ
      rw [← Nat.cast_one (R := WithBot ℕ∞)] at hpdQ
      exact ENat.WithBot.add_le_add_natCast_right_iff.mp hpdQ
    have hN : HasProjectiveDimensionLE (ModuleCat.of R N) d :=
      (projectiveDimension_le_iff _ _).mp hpdN
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) (d + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact N.subtype g Subtype.val_injective hg
      (by ext v; simp [N]) d

lemma hasProjectiveDimensionLE_of_isRegularLocalRing {R : Type} [CommRing R] [IsRegularLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) (maximalIdeal R).spanFinrank :=
  hasProjectiveDimensionLE_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl M

/-! ### Section 3: Finite free resolutions -/

inductive HasFiniteFreeRes (R : Type) [CommRing R] :
    (M : Type) → [AddCommGroup M] → [Module R M] → ℕ → Prop
  | zero {M : Type} [AddCommGroup M] [Module R M] {k : ℕ} (e : M ≃ₗ[R] (Fin k → R)) :
      HasFiniteFreeRes R M 0
  | succ {M K : Type} [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]
      {n k : ℕ} (f : K →ₗ[R] (Fin k → R)) (g : (Fin k → R) →ₗ[R] M)
      (hf : Function.Injective f) (hg : Function.Surjective g)
      (hex : LinearMap.range f = LinearMap.ker g)
      (hK : HasFiniteFreeRes R K n) :
      HasFiniteFreeRes R M (n + 1)

lemma HasFiniteFreeRes.of_linearEquiv {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (e : M ≃ₗ[R] N) (h : HasFiniteFreeRes R M n) :
    HasFiniteFreeRes R N n := by
  cases h with
  | zero e0 => exact .zero (e.symm.trans e0)
  | succ f g hf hg hex hK =>
    refine .succ f (e.toLinearMap.comp g) hf (e.surjective.comp hg) ?_ hK
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, hex]

lemma hasFiniteFreeRes_of_hasProjectiveDimensionLE {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n → HasFiniteFreeRes R M n
  | 0, M, _, _, _, hM => by
    have : Projective (ModuleCat.of R M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).mpr inferInstance
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
    let eqv := Fintype.equivFin (Module.Free.ChooseBasisIndex R M)
    let e : M ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R M)) → R) :=
      (b.equivFun).trans (LinearEquiv.funCongrLeft R R eqv.symm)
    exact .zero e
  | n + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker g
    have : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of R K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    exact .succ K.subtype g Subtype.val_injective hg (by ext v; simp [K])
      (hasFiniteFreeRes_of_hasProjectiveDimensionLE n K hK)

lemma HasFiniteFreeRes.hasProjectiveDimensionLE {R : Type} [CommRing R]
    {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFiniteFreeRes R M n) : HasProjectiveDimensionLE (ModuleCat.of R M) n := by
  induction h with
  | @zero M _ _ k e =>
    have : Module.Free R M := Module.Free.of_equiv e.symm
    have : Projective (ModuleCat.of R M) :=
      (IsProjective.iff_projective (R := R) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | @succ M K _ _ _ _ n k f g hf hg hex hK ih =>
    have := ih
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) (n + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (n + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact f g hf hg hex n

noncomputable def quotSMulTop_fin_equiv {R : Type} [CommRing R] (x : R) (k : ℕ) :
    QuotSMulTop x (Fin k → R) ≃ₗ[R ⧸ Ideal.span {x}] (Fin k → (R ⧸ Ideal.span {x})) := by
  let Rbar := R ⧸ Ideal.span {x}
  let φ : (Fin k → R) →ₗ[R] (Fin k → Rbar) :=
    LinearMap.compLeft (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap (Fin k)
  have hker : LinearMap.ker φ = x • (⊤ : Submodule R (Fin k → R)) := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and]
    constructor
    · intro hv
      have hmem : ∀ i, v i ∈ Ideal.span {x} := fun i => by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact congrFun hv i
      choose w hw using fun i => Ideal.mem_span_singleton.mp (hmem i)
      refine ⟨w, ?_⟩
      ext i
      exact (hw i).symm
    · rintro ⟨w, rfl⟩
      ext i
      change Ideal.Quotient.mk (Ideal.span {x}) (x * w i) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
  have hsurj : Function.Surjective φ := fun w => by
    choose v hv using fun i => Ideal.Quotient.mk_surjective (I := Ideal.span {x}) (w i)
    exact ⟨v, funext hv⟩
  let eR : QuotSMulTop x (Fin k → R) ≃ₗ[R] (Fin k → Rbar) :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hsurj)
  exact eR.extendScalarsOfSurjective (Ideal.Quotient.mk_surjective (I := Ideal.span {x}))

lemma HasFiniteFreeRes.quotSMulTop {R : Type} [CommRing R] {x : R} (hregR : IsSMulRegular R x)
    {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFiniteFreeRes R M n) (hregM : IsSMulRegular M x) :
    HasFiniteFreeRes (R ⧸ Ideal.span {x}) (QuotSMulTop x M) n := by
  let Rbar := R ⧸ Ideal.span {x}
  induction h with
  | @zero M _ _ k e =>
    let eQ : QuotSMulTop x M ≃ₗ[Rbar] QuotSMulTop x (Fin k → R) :=
      (QuotSMulTop.congr x e).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    exact .zero (eQ.trans (quotSMulTop_fin_equiv x k))
  | @succ M K _ _ _ _ n k f g hf hg hex hK ih =>
    have hregK : IsSMulRegular K x := by
      intro a b hab
      apply hf
      ext i
      have hi : x * (f a i) = x * (f b i) := by
        have := congrArg (fun v => v i) (congrArg f hab)
        simpa [map_smul, smul_eq_mul] using this
      exact hregR hi
    have hfmap : (x • (⊤ : Submodule R K)) ≤ (x • (⊤ : Submodule R (Fin k → R))).comap f := by
      rintro _ ⟨u, _, rfl⟩
      change f (x • u) ∈ x • (⊤ : Submodule R (Fin k → R))
      rw [map_smul]
      exact Submodule.smul_mem_pointwise_smul (f u) x ⊤ trivial
    have hgmap : (x • (⊤ : Submodule R (Fin k → R))) ≤ (x • (⊤ : Submodule R M)).comap g := by
      rintro _ ⟨w, _, rfl⟩
      change g (x • w) ∈ x • (⊤ : Submodule R M)
      rw [map_smul]
      exact Submodule.smul_mem_pointwise_smul (g w) x ⊤ trivial
    let fQ : QuotSMulTop x K →ₗ[Rbar] QuotSMulTop x (Fin k → R) :=
      (Submodule.mapQ (x • ⊤) (x • ⊤) f hfmap).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    let gQ : QuotSMulTop x (Fin k → R) →ₗ[Rbar] QuotSMulTop x M :=
      (Submodule.mapQ (x • ⊤) (x • ⊤) g hgmap).extendScalarsOfSurjective
        Ideal.Quotient.mk_surjective
    let eF := quotSMulTop_fin_equiv x k
    let f' : QuotSMulTop x K →ₗ[Rbar] (Fin k → Rbar) := eF.toLinearMap.comp fQ
    let g' : (Fin k → Rbar) →ₗ[Rbar] QuotSMulTop x M := gQ.comp eF.symm.toLinearMap
    have hfQ_inj : Function.Injective fQ := by
      rw [injective_iff_map_eq_zero]
      intro q hq
      obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R K)) q
      have hfu : f u ∈ x • (⊤ : Submodule R (Fin k → R)) :=
        (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R (Fin k → R)))).mp hq
      rw [Submodule.mem_smul_pointwise_iff_exists] at hfu
      obtain ⟨w, _, hw⟩ := hfu
      have hgw0 : g w = 0 := by
        apply hregM
        change x • g w = x • (0 : M)
        rw [smul_zero, ← map_smul, hw]
        have : f u ∈ LinearMap.ker g := hex ▸ ⟨u, rfl⟩
        exact this
      have hw_range : w ∈ LinearMap.range f := hex.symm ▸ hgw0
      obtain ⟨v, rfl⟩ := hw_range
      have huv : u = x • v := hf (by rw [← hw, map_smul])
      rw [huv]
      exact (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R K))).mpr
        (Submodule.smul_mem_pointwise_smul v x ⊤ trivial)
    have hgQ_surj : Function.Surjective gQ := fun q => by
      obtain ⟨m, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R M)) q
      obtain ⟨w, rfl⟩ := hg m
      exact ⟨Submodule.mkQ (x • (⊤ : Submodule R (Fin k → R))) w, rfl⟩
    have hrangeQ : LinearMap.range fQ = LinearMap.ker gQ := by
      ext q
      obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R (Fin k → R))) q
      constructor
      · rintro ⟨q', hq'⟩
        obtain ⟨u, rfl⟩ := Submodule.mkQ_surjective (x • (⊤ : Submodule R K)) q'
        have hdiff : f u - w ∈ x • (⊤ : Submodule R (Fin k → R)) :=
          (Submodule.Quotient.eq (x • (⊤ : Submodule R (Fin k → R)))).mp hq'
        rw [Submodule.mem_smul_pointwise_iff_exists] at hdiff
        obtain ⟨z, _, hz⟩ := hdiff
        have hgw : g w = x • (-g z) := by
          have h0 : g (f u) = 0 := by
            have : f u ∈ LinearMap.ker g := hex ▸ ⟨u, rfl⟩
            exact this
          have h1 : g (f u - w) = x • g z := by rw [← hz, map_smul]
          rw [map_sub, h0, zero_sub] at h1
          rw [smul_neg, ← h1, neg_neg]
        change Submodule.mkQ (x • (⊤ : Submodule R M)) (g w) = 0
        rw [hgw]
        exact (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R M))).mpr
          (Submodule.smul_mem_pointwise_smul (-g z) x ⊤ trivial)
      · intro hw
        have hgw : g w ∈ x • (⊤ : Submodule R M) :=
          (Submodule.Quotient.mk_eq_zero (x • (⊤ : Submodule R M))).mp hw
        rw [Submodule.mem_smul_pointwise_iff_exists] at hgw
        obtain ⟨m, _, hm⟩ := hgw
        obtain ⟨z, rfl⟩ := hg m
        have hker : w - x • z ∈ LinearMap.ker g := by
          change g (w - x • z) = 0
          rw [map_sub, map_smul, hm, sub_self]
        rw [← hex] at hker
        obtain ⟨u, hu⟩ := hker
        refine ⟨Submodule.mkQ (x • (⊤ : Submodule R K)) u, ?_⟩
        change Submodule.Quotient.mk (f u) = Submodule.Quotient.mk w
        rw [Submodule.Quotient.eq]
        have : f u - w = x • (-z) := by rw [hu]; module
        rw [this]
        exact Submodule.smul_mem_pointwise_smul (-z) x ⊤ trivial
    refine .succ f' g' (eF.injective.comp hfQ_inj) (hgQ_surj.comp eF.symm.surjective) ?_ (ih hregK)
    ext v
    simp only [f', g', LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨q, rfl⟩
      rw [eF.symm_apply_apply]
      have : fQ q ∈ LinearMap.ker gQ := hrangeQ ▸ ⟨q, rfl⟩
      exact this
    · intro hv
      have : eF.symm v ∈ LinearMap.range fQ := hrangeQ.symm ▸ hv
      obtain ⟨q, hq⟩ := this
      exact ⟨q, by rw [hq, eF.apply_symm_apply]⟩

noncomputable def localizedModule_fin_equiv {R : Type} [CommRing R] (T : Submonoid R) (k : ℕ) :
    LocalizedModule T (Fin k → R) ≃ₗ[Localization T] (Fin k → Localization T) := by
  let S := Localization T
  let f : (Fin k → R) →ₗ[R] (Fin k → S) := LinearMap.compLeft (Algebra.linearMap R S) (Fin k)
  have : IsLocalizedModule T f := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu'⟩ := IsLocalization.map_units S s
      refine ⟨fun v w h => funext fun i => ?_, fun w => ⟨fun i => (↑u⁻¹ : S) * w i, funext fun i => ?_⟩⟩
      · have hi : (algebraMap R S s) * v i = (algebraMap R S s) * w i := by
          simpa [Algebra.smul_def] using congrFun h i
        rw [← hu'] at hi
        exact u.isUnit.mul_left_cancel hi
      · simp only [Module.algebraMap_end_apply, Pi.smul_apply, Algebra.smul_def, ← hu',
          ← mul_assoc, Units.mul_inv, one_mul]
    · intro w
      have hex : ∀ i : Fin k, ∃ p : R × T, w i * algebraMap R S p.2 = algebraMap R S p.1 :=
        fun i => IsLocalization.surj T (w i)
      choose p hp using hex
      let prodS : T := ∏ i : Fin k, (p i).2
      let b : Fin k → R := fun i => (p i).1 * ∏ j ∈ Finset.univ.erase i, ((p j).2 : R)
      refine ⟨⟨b, prodS⟩, ?_⟩
      ext i
      simp only [Submonoid.smul_def, Pi.smul_apply, Algebra.smul_def, f, LinearMap.compLeft_apply]
      have hprod : (prodS : R) = ((p i).2 : R) * ∏ j ∈ Finset.univ.erase i, ((p j).2 : R) := by
        simpa [prodS] using
          (Finset.mul_prod_erase Finset.univ (fun j : Fin k => ((p j).2 : R)) (Finset.mem_univ i)).symm
      rw [hprod, map_mul, mul_assoc, mul_comm (algebraMap R S (∏ j ∈ Finset.univ.erase i, ((p j).2 : R))),
        ← mul_assoc, mul_comm (algebraMap R S ((p i).2 : R)), hp i]
      simp [b, map_mul]
    · intro v w hvw
      have h1 : ∀ i, ∃ c : T, (c : R) * v i = (c : R) * w i := fun i => by
        have hi : algebraMap R S (v i) = algebraMap R S (w i) := congrFun hvw i
        exact (IsLocalization.eq_iff_exists T S).mp hi
      choose c hc using h1
      refine ⟨∏ i : Fin k, c i, funext fun i => ?_⟩
      simp only [Submonoid.smul_def, Pi.smul_apply, smul_eq_mul]
      have hprod : ((∏ j : Fin k, c j : T) : R) =
          (c i : R) * ∏ j ∈ Finset.univ.erase i, (c j : R) := by
        simpa using
          (Finset.mul_prod_erase Finset.univ (fun j : Fin k => (c j : R)) (Finset.mem_univ i)).symm
      rw [hprod, mul_assoc, mul_comm (∏ j ∈ Finset.univ.erase i, (c j : R)), ← mul_assoc, hc i,
        mul_assoc, mul_comm (w i), ← mul_assoc]
  exact (IsLocalizedModule.iso T f).extendScalarsOfIsLocalization T S

lemma HasFiniteFreeRes.localize {R : Type} [CommRing R] (T : Submonoid R)
    {M : Type} [AddCommGroup M] [Module R M] {n : ℕ}
    (h : HasFiniteFreeRes R M n) :
    HasFiniteFreeRes (Localization T) (LocalizedModule T M) n := by
  let S := Localization T
  induction h with
  | @zero M _ _ k e =>
    let eL : LocalizedModule T M ≃ₗ[S] LocalizedModule T (Fin k → R) :=
      LinearEquiv.ofLinearMap (LocalizedModule.map T e.toLinearMap)
        (LocalizedModule.map T e.symm.toLinearMap)
        (by ext x; induction x using LocalizedModule.induction_on with
            | h v s =>
              change LocalizedModule.map T e.toLinearMap
                (LocalizedModule.map T e.symm.toLinearMap (LocalizedModule.mk v s)) = _
              rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
              exact congrArg (fun z => LocalizedModule.mk z s) (e.apply_symm_apply v))
        (by ext x; induction x using LocalizedModule.induction_on with
            | h m s =>
              change LocalizedModule.map T e.symm.toLinearMap
                (LocalizedModule.map T e.toLinearMap (LocalizedModule.mk m s)) = _
              rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
              exact congrArg (fun z => LocalizedModule.mk z s) (e.symm_apply_apply m))
    exact .zero (eL.trans (localizedModule_fin_equiv T k))
  | @succ M K _ _ _ _ n k f g hf hg hex hK ih =>
    let fS : LocalizedModule T K →ₗ[S] LocalizedModule T (Fin k → R) := LocalizedModule.map T f
    let gS : LocalizedModule T (Fin k → R) →ₗ[S] LocalizedModule T M := LocalizedModule.map T g
    let eF := localizedModule_fin_equiv T k
    let f' : LocalizedModule T K →ₗ[S] (Fin k → S) := eF.toLinearMap.comp fS
    let g' : (Fin k → S) →ₗ[S] LocalizedModule T M := gS.comp eF.symm.toLinearMap
    have hfS_inj : Function.Injective fS := LocalizedModule.map_injective T f hf
    have hgS_surj : Function.Surjective gS := LocalizedModule.map_surjective T g hg
    have hrangeS : LinearMap.range fS = LinearMap.ker gS := by
      ext x
      induction x using LocalizedModule.induction_on with
      | h w s =>
        constructor
        · rintro ⟨y, hy⟩
          induction y using LocalizedModule.induction_on with
          | h u t =>
            rw [LinearMap.mem_ker, ← hy]
            dsimp only [fS, gS]
            rw [LocalizedModule.map_mk, LocalizedModule.map_mk]
            have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
            rw [h0]
            exact LocalizedModule.zero_mk t
        · intro hx
          rw [LinearMap.mem_ker] at hx
          dsimp only [gS] at hx
          rw [LocalizedModule.map_mk, ← LocalizedModule.zero_mk (1 : T), LocalizedModule.mk_eq] at hx
          obtain ⟨c, hc⟩ := hx
          simp only [one_smul, smul_zero, Submonoid.smul_def] at hc
          have hker : (c : R) • w ∈ LinearMap.ker g := by
            change g ((c : R) • w) = 0
            rw [map_smul, hc]
          rw [← hex] at hker
          obtain ⟨u, hu⟩ := hker
          refine ⟨LocalizedModule.mk u (c * s), ?_⟩
          dsimp only [fS]
          rw [LocalizedModule.map_mk, hu, LocalizedModule.mk_eq]
          refine ⟨1, ?_⟩
          simp only [Submonoid.smul_def, Submonoid.coe_mul, one_smul]
          rw [← mul_smul, mul_comm]
    refine .succ f' g' (eF.injective.comp hfS_inj) (hgS_surj.comp eF.symm.surjective) ?_ ih
    ext v
    simp only [f', g', LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨y, rfl⟩
      rw [eF.symm_apply_apply]
      have : fS y ∈ LinearMap.ker gS := hrangeS ▸ ⟨y, rfl⟩
      exact this
    · intro hv
      have : eF.symm v ∈ LinearMap.range fS := hrangeS.symm ▸ hv
      obtain ⟨y, hy⟩ := this
      exact ⟨y, by rw [hy, eF.apply_symm_apply]⟩

/-! ### Section 4: Serre's theorem and localization of regular local rings -/

lemma exists_minimal_surjection {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ (k : ℕ) (g : (Fin k → A) →ₗ[A] M), Function.Surjective g ∧
      ∀ v ∈ LinearMap.ker g, ∀ i : Fin k, v i ∈ maximalIdeal A := by
  classical
  let kF := A ⧸ maximalIdeal A
  let : Field kF := Ideal.Quotient.field (maximalIdeal A)
  let V := M ⧸ (maximalIdeal A • (⊤ : Submodule A M))
  have : Module.Finite A V :=
    Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
  have : Module.Finite kF V := Module.Finite.of_restrictScalars_finite A kF V
  let k := Module.finrank kF V
  let b : Basis (Fin k) kF V := Module.finBasis kF V
  choose m hm using fun i : Fin k => Submodule.mkQ_surjective (maximalIdeal A • (⊤ : Submodule A M)) (b i)
  let g : (Fin k → A) →ₗ[A] M := Fintype.linearCombination A m
  have hg_surj : Function.Surjective g := by
    apply g.surjective_of_surjective_comp_mkQ (maximalIdeal A)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top])
    intro v
    have hv := b.sum_repr v
    choose c hc using fun i : Fin k => Ideal.Quotient.mk_surjective (I := maximalIdeal A) (b.repr v i)
    refine ⟨c, ?_⟩
    change Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M)) (∑ i : Fin k, c i • m i) = v
    rw [map_sum, ← hv]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, hm i, ← hc i]
    rfl
  refine ⟨k, g, hg_surj, ?_⟩
  intro v hv i
  have hsum : ∑ j : Fin k, (Ideal.Quotient.mk (maximalIdeal A) (v j)) • b j = 0 := by
    have h0 : Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M)) (g v) = 0 := by
      rw [LinearMap.mem_ker.mp hv, map_zero]
    change Submodule.mkQ (maximalIdeal A • (⊤ : Submodule A M)) (∑ j : Fin k, v j • m j) = 0 at h0
    rw [map_sum] at h0
    convert h0 using 1
    apply Finset.sum_congr rfl
    intro j _
    rw [map_smul, hm j]
    rfl
  have hcoeff := (Fintype.linearIndependent_iff.mp b.linearIndependent)
    (fun j => Ideal.Quotient.mk (maximalIdeal A) (v j)) hsum i
  exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

lemma hasProjectiveDimensionLE_zero_of_exists_annihilator
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {a : A} (ha0 : a ≠ 0) (ha : ∀ y ∈ maximalIdeal A, y * a = 0) :
    ∀ (r : ℕ) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M],
      HasProjectiveDimensionLE (ModuleCat.of A M) r →
      HasProjectiveDimensionLE (ModuleCat.of A M) 0
  | 0, _, _, _, _, hM => hM
  | r + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg_surj, hg_min⟩ := exists_minimal_surjection (A := A) M
    let K := LinearMap.ker g
    have : Module.Finite A K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg_surj
    have : Projective (ModuleCat.of A (Fin k → A)) :=
      (IsProjective.iff_projective (R := A) (Fin k → A)).mp inferInstance
    have hKr : HasProjectiveDimensionLE (ModuleCat.of A K) r :=
      (hS.hasProjectiveDimensionLT_X₃_iff r inferInstance).mp hM
    have hK0 : HasProjectiveDimensionLE (ModuleCat.of A K) 0 :=
      hasProjectiveDimensionLE_zero_of_exists_annihilator ha0 ha r K hKr
    have hKres : HasFiniteFreeRes A K 0 := hasFiniteFreeRes_of_hasProjectiveDimensionLE 0 K hK0
    cases hKres with
    | @zero _ _ _ d e =>
      have hd0 : d = 0 := by
        by_contra hd
        have hdpos : 0 < d := Nat.pos_of_ne_zero hd
        let idx : Fin d := ⟨0, hdpos⟩
        let u : K := e.symm (Pi.single idx 1)
        have hau : a • u = 0 := by
          apply Subtype.ext
          ext i
          change a * u.1 i = 0
          rw [mul_comm]
          exact ha (u.1 i) (hg_min u.1 u.2 i)
        have h1 : e (a • u) = 0 := by rw [hau, map_zero]
        rw [map_smul, LinearEquiv.apply_symm_apply] at h1
        have h0 := congrFun h1 idx
        simp [idx] at h0
        exact ha0 h0
      have hg_inj : Function.Injective g := by
        rw [injective_iff_map_eq_zero]
        intro v hv
        have hv0 : (⟨v, hv⟩ : K) = 0 := by
          apply e.injective
          ext j
          exact (hd0 ▸ j).elim0
        exact congrArg Subtype.val hv0
      have : Module.Free A M := Module.Free.of_equiv (LinearEquiv.ofBijective g ⟨hg_inj, hg_surj⟩)
      have : Projective (ModuleCat.of A M) :=
        (IsProjective.iff_projective (R := A) M).mp inferInstance
      exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance

lemma not_mem_associatedPrimes_maximalIdeal_of_pd
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (hm : maximalIdeal A ≠ ⊥) {r : ℕ}
    (hpd : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) r) :
    maximalIdeal A ∉ associatedPrimes A A := by
  intro hass
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hass
  obtain ⟨_, a, haeq⟩ := hass
  have ha0 : a ≠ 0 := by
    rintro rfl
    have htop : maximalIdeal A = ⊤ := by
      rw [haeq]
      ext x
      simp [Submodule.mem_colon_singleton]
    exact (maximalIdeal.isMaximal A).ne_top htop
  have ha : ∀ y ∈ maximalIdeal A, y * a = 0 := fun y hy => by
    rw [haeq, Submodule.mem_colon_singleton] at hy
    simpa [smul_eq_mul] using hy
  have : Module.Finite A (A ⧸ maximalIdeal A) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A (maximalIdeal A)).toLinearMap
      Ideal.Quotient.mk_surjective
  have hpd0 : HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) 0 :=
    hasProjectiveDimensionLE_zero_of_exists_annihilator ha0 ha r (A ⧸ maximalIdeal A) hpd
  have : Projective (ModuleCat.of A (A ⧸ maximalIdeal A)) :=
    (projective_iff_hasProjectiveDimensionLE_zero _).mpr hpd0
  have : Module.Projective A (A ⧸ maximalIdeal A) :=
    (IsProjective.iff_projective (R := A) (A ⧸ maximalIdeal A)).mpr inferInstance
  have : Module.Free A (A ⧸ maximalIdeal A) := Module.free_of_flat_of_isLocalRing
  have : Nontrivial (A ⧸ maximalIdeal A) :=
    Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
  have hann : Module.annihilator A (A ⧸ maximalIdeal A) = ⊥ :=
    Module.annihilator_eq_bot.mpr inferInstance
  apply hm
  rw [← le_bot_iff, ← hann]
  intro y hy
  rw [Module.mem_annihilator]
  intro q
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  change Ideal.Quotient.mk (maximalIdeal A) (y * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right r _ hy)

lemma retract_residueField_of_notMem_sq
    {A : Type} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {y : A} (hy : y ∈ maximalIdeal A) (hy2 : y ∉ maximalIdeal A ^ 2)
    [Module (A ⧸ Ideal.span {y}) (A ⧸ maximalIdeal A)]
    [IsScalarTower A (A ⧸ Ideal.span {y}) (A ⧸ maximalIdeal A)] :
    Nonempty (Retract
      (ModuleCat.of (A ⧸ Ideal.span {y}) (A ⧸ maximalIdeal A))
      (ModuleCat.of (A ⧸ Ideal.span {y}) (QuotSMulTop y (maximalIdeal A)))) := by
  let Abar := A ⧸ Ideal.span {y}
  obtain ⟨n, z, _, _, hspan, hynot⟩ := exists_ideal_compl_of_notMem_sq hy hy2
  let J : Ideal A := Ideal.span (Set.range z)
  have hsup : Ideal.span {y} ⊔ J = maximalIdeal A := hspan
  have hynotJ : y ∉ J := fun hyJ => hynot (Ideal.mem_sup_left hyJ)
  -- Inclusion i : A / m → QuotSMulTop y m, [r] ↦ [r * y]
  let mulY : A →ₗ[A] maximalIdeal A := {
    toFun := fun r => ⟨r * y, Ideal.mul_mem_left _ r hy⟩
    map_add' := fun a b => Subtype.ext (add_mul a b y)
    map_smul' := fun a b => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
  }
  let iA : A →ₗ[A] QuotSMulTop y (maximalIdeal A) :=
    (Submodule.mkQ (y • (⊤ : Submodule A (maximalIdeal A)))).comp mulY
  have hi_ker : maximalIdeal A ≤ LinearMap.ker iA := by
    intro r hr
    change Submodule.mkQ (y • (⊤ : Submodule A (maximalIdeal A))) ⟨r * y, _⟩ = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    have : (⟨r * y, Ideal.mul_mem_left _ r hy⟩ : maximalIdeal A) = y • ⟨r, hr⟩ := by
      ext; simp [smul_eq_mul, mul_comm]
    rw [this]
    exact Submodule.smul_mem_pointwise_smul (⟨r, hr⟩ : maximalIdeal A) y ⊤ trivial
  let iR : (A ⧸ maximalIdeal A) →ₗ[A] QuotSMulTop y (maximalIdeal A) :=
    Submodule.liftQ (maximalIdeal A) iA hi_ker
  -- Projection p : QuotSMulTop y m → A / m
  have hex_rep : ∀ w : maximalIdeal A, ∃ r : A, w.1 - r * y ∈ J := by
    intro w
    have hw : w.1 ∈ Ideal.span {y} ⊔ J := hsup.symm ▸ w.2
    rw [Submodule.mem_sup] at hw
    obtain ⟨u, hu, v, hv, huv⟩ := hw
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨r, rfl⟩ := hu
    have hsub : w.1 - r * y = v := by rw [← huv]; ring
    exact ⟨r, hsub.symm ▸ hv⟩
  have huniq : ∀ w : maximalIdeal A, ∀ r₁ r₂ : A,
      w.1 - r₁ * y ∈ J → w.1 - r₂ * y ∈ J → r₁ - r₂ ∈ maximalIdeal A := by
    intro w r₁ r₂ h1 h2
    have hdiff : (r₂ - r₁) * y ∈ J := by
      have : (r₂ - r₁) * y = (w.1 - r₁ * y) - (w.1 - r₂ * y) := by ring
      rw [this]
      exact Ideal.sub_mem _ h1 h2
    by_contra hnot
    have hnot' : r₂ - r₁ ∉ maximalIdeal A := by
      intro h
      apply hnot
      have : r₁ - r₂ = -(r₂ - r₁) := by ring
      rw [this]
      exact neg_mem h
    have hu : IsUnit (r₂ - r₁) := (IsLocalRing.notMem_maximalIdeal).mp hnot'
    obtain ⟨u, hu'⟩ := hu
    have : y ∈ J := by
      have hy_eq : y = (↑u⁻¹ : A) * ((r₂ - r₁) * y) := by
        rw [← mul_assoc, ← hu', Units.inv_mul, one_mul]
      rw [hy_eq]
      exact Ideal.mul_mem_left _ _ hdiff
    exact hynotJ this
  choose rep hrep using hex_rep
  let pA : maximalIdeal A →ₗ[A] (A ⧸ maximalIdeal A) := {
    toFun := fun w => Ideal.Quotient.mk (maximalIdeal A) (rep w)
    map_add' := fun w₁ w₂ => by
      rw [← map_add, Ideal.Quotient.eq]
      have h12 : (w₁ + w₂).1 - (rep w₁ + rep w₂) * y ∈ J := by
        have : (w₁ + w₂).1 - (rep w₁ + rep w₂) * y = (w₁.1 - rep w₁ * y) + (w₂.1 - rep w₂ * y) := by
          change (w₁.1 + w₂.1) - _ = _; ring
        rw [this]
        exact Ideal.add_mem _ (hrep w₁) (hrep w₂)
      exact huniq (w₁ + w₂) (rep (w₁ + w₂)) (rep w₁ + rep w₂) (hrep (w₁ + w₂)) h12
    map_smul' := fun c w => by
      change Ideal.Quotient.mk (maximalIdeal A) (rep (c • w)) =
        Ideal.Quotient.mk (maximalIdeal A) c * Ideal.Quotient.mk (maximalIdeal A) (rep w)
      rw [← map_mul, Ideal.Quotient.eq]
      have hcw : (c • w).1 - (c * rep w) * y ∈ J := by
        have : (c • w).1 - (c * rep w) * y = c * (w.1 - rep w * y) := by
          change c * w.1 - _ = _; ring
        rw [this]
        exact Ideal.mul_mem_left _ c (hrep w)
      exact huniq (c • w) (rep (c • w)) (c * rep w) (hrep (c • w)) hcw
  }
  have hp_ker : y • (⊤ : Submodule A (maximalIdeal A)) ≤ LinearMap.ker pA := by
    rintro _ ⟨w, _, rfl⟩
    change Ideal.Quotient.mk (maximalIdeal A) (rep (y • w)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have h0 : (y • w).1 - w.1 * y ∈ J := by
      change y * w.1 - w.1 * y ∈ J
      rw [mul_comm, sub_self]
      exact zero_mem _
    have hdiff := huniq (y • w) (rep (y • w)) w.1 (hrep (y • w)) h0
    have : rep (y • w) = (rep (y • w) - w.1) + w.1 := by ring
    rw [this]
    exact Ideal.add_mem _ hdiff w.2
  let pR : QuotSMulTop y (maximalIdeal A) →ₗ[A] (A ⧸ maximalIdeal A) :=
    Submodule.liftQ (y • (⊤ : Submodule A (maximalIdeal A))) pA hp_ker
  let iBar : (A ⧸ maximalIdeal A) →ₗ[Abar] QuotSMulTop y (maximalIdeal A) := {
    toFun := iR
    map_add' := iR.map_add
    map_smul' := fun c x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      change iR ((algebraMap A Abar a) • x) = (algebraMap A Abar a) • iR x
      rw [algebraMap_smul, algebraMap_smul, iR.map_smul]
  }
  let pBar : QuotSMulTop y (maximalIdeal A) →ₗ[Abar] (A ⧸ maximalIdeal A) := {
    toFun := pR
    map_add' := pR.map_add
    map_smul' := fun c x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective c
      change pR ((algebraMap A Abar a) • x) = (algebraMap A Abar a) • pR x
      rw [algebraMap_smul, algebraMap_smul, pR.map_smul]
  }
  refine ⟨{
    i := ModuleCat.ofHom iBar
    r := ModuleCat.ofHom pBar
    retract := by
      apply ModuleCat.hom_ext
      rw [ModuleCat.hom_comp, ModuleCat.hom_ofHom, ModuleCat.hom_ofHom, ModuleCat.hom_id]
      apply LinearMap.ext
      intro q
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
      rw [LinearMap.comp_apply, LinearMap.id_apply]
      change pR (iR (Ideal.Quotient.mk (maximalIdeal A) r)) = Ideal.Quotient.mk (maximalIdeal A) r
      rw [show iR (Ideal.Quotient.mk (maximalIdeal A) r) =
            Submodule.Quotient.mk (p := y • (⊤ : Submodule A (maximalIdeal A)))
              ⟨r * y, Ideal.mul_mem_left _ r hy⟩ from Submodule.liftQ_apply (maximalIdeal A) iA r]
      rw [show pR (Submodule.Quotient.mk (p := y • (⊤ : Submodule A (maximalIdeal A)))
            ⟨r * y, Ideal.mul_mem_left _ r hy⟩) =
            Ideal.Quotient.mk (maximalIdeal A) (rep ⟨r * y, Ideal.mul_mem_left _ r hy⟩)
          from Submodule.liftQ_apply (y • (⊤ : Submodule A (maximalIdeal A))) pA _]
      rw [Ideal.Quotient.eq]
      exact huniq ⟨r * y, Ideal.mul_mem_left _ r hy⟩ _ r (hrep _) (by simp)
  }⟩

lemma isRegularLocalRing_of_hasProjectiveDimensionLE_residueField_aux :
    ∀ (m : ℕ) (A : Type) [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      (maximalIdeal A).spanFinrank = m →
      (∃ r : ℕ, HasProjectiveDimensionLE (ModuleCat.of A (A ⧸ maximalIdeal A)) r) →
      IsRegularLocalRing A
  | 0, A, _, _, _, hm, _ => by
    let : Field A := (isField_of_spanFinrank_maximalIdeal_zero hm).toField
    infer_instance
  | m + 1, A, _, _, _, hm, ⟨r, hr⟩ => by
    have hm_ne_bot : maximalIdeal A ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal A).spanFinrank = 0 := by simp [hbot]
      omega
    have hnot_ass : maximalIdeal A ∉ associatedPrimes A A :=
      not_mem_associatedPrimes_maximalIdeal_of_pd hm_ne_bot hr
    have hass_fin : (associatedPrimes A A).Finite := associatedPrimes.finite A A
    have hass_prime : ∀ P ∈ associatedPrimes A A, P.IsPrime := fun P hP => hP.1
    have hass_ne : ∀ P ∈ associatedPrimes A A, P ≠ maximalIdeal A :=
      fun P hP hEq => hnot_ass (hEq ▸ hP)
    obtain ⟨y, hy, hy2, hynot⟩ :=
      exists_notMem_sq_and_notMem_primes hm_ne_bot hass_fin hass_prime hass_ne
    have hy_nzd : y ∈ nonZeroDivisors A := by
      have hcompl : y ∉ ⋃ P ∈ associatedPrimes A A, (P : Set A) := by
        simp only [Set.mem_iUnion, exists_prop, not_exists, not_and]
        exact hynot
      rw [biUnion_associatedPrimes_eq_compl_nonZeroDivisors A] at hcompl
      simpa using hcompl
    have hregA : IsSMulRegular A y :=
      Module.Flat.isSMulRegular_of_nonZeroDivisors hy_nzd
    have hregM : IsSMulRegular (maximalIdeal A) y := by
      intro a b hab
      apply Subtype.ext
      exact hregA (congrArg Subtype.val hab)
    -- Obtain HasProjectiveDimensionLE (maximalIdeal A) r
    have hpdM : HasProjectiveDimensionLE (ModuleCat.of A (maximalIdeal A)) r := by
      cases r with
      | zero =>
        exfalso
        have : Projective (ModuleCat.of A (A ⧸ maximalIdeal A)) :=
          (projective_iff_hasProjectiveDimensionLE_zero _).mpr hr
        have : Module.Projective A (A ⧸ maximalIdeal A) :=
          (IsProjective.iff_projective (R := A) (A ⧸ maximalIdeal A)).mpr inferInstance
        have : Module.Free A (A ⧸ maximalIdeal A) := Module.free_of_flat_of_isLocalRing
        have : Nontrivial (A ⧸ maximalIdeal A) :=
          Ideal.Quotient.nontrivial_iff.mpr (maximalIdeal.isMaximal A).ne_top
        have hann : Module.annihilator A (A ⧸ maximalIdeal A) = ⊥ :=
          Module.annihilator_eq_bot.mpr inferInstance
        apply hm_ne_bot
        rw [← le_bot_iff, ← hann]
        intro z hz
        rw [Module.mem_annihilator]
        intro q
        obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right s _ hz)
      | succ r' =>
        let g : A →ₗ[A] (A ⧸ maximalIdeal A) := (Ideal.Quotient.mkₐ A (maximalIdeal A)).toLinearMap
        have hg : Function.Surjective g := Ideal.Quotient.mk_surjective
        let S := g.shortComplexKer
        have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
        have : Projective (ModuleCat.of A A) :=
          (IsProjective.iff_projective (R := A) A).mp inferInstance
        have hker : HasProjectiveDimensionLE (ModuleCat.of A (LinearMap.ker g)) r' :=
          (hS.hasProjectiveDimensionLT_X₃_iff r' inferInstance).mp hr
        have hkeq : LinearMap.ker g = maximalIdeal A := Ideal.mk_ker
        have e : (LinearMap.ker g) ≃ₗ[A] maximalIdeal A := LinearEquiv.ofEq _ _ hkeq
        have hM' : HasProjectiveDimensionLE (ModuleCat.of A (maximalIdeal A)) r' :=
          ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
            (M := ModuleCat.of A (LinearMap.ker g))
            (N := ModuleCat.of A (maximalIdeal A)) e r'
        exact hasProjectiveDimensionLT_of_ge _ (r' + 1) (r' + 2) (Nat.le_succ _)
    have : Module.Finite A (maximalIdeal A) :=
      Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
    have hresM : HasFiniteFreeRes A (maximalIdeal A) r :=
      hasFiniteFreeRes_of_hasProjectiveDimensionLE r (maximalIdeal A) hpdM
    have hresQ : HasFiniteFreeRes (A ⧸ Ideal.span {y}) (QuotSMulTop y (maximalIdeal A)) r :=
      hresM.quotSMulTop hregA hregM
    have hpdQ : HasProjectiveDimensionLE
        (ModuleCat.of (A ⧸ Ideal.span {y}) (QuotSMulTop y (maximalIdeal A))) r :=
      hresQ.hasProjectiveDimensionLE
    have hne : Ideal.span {y} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal A).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hy))
    let Abar := A ⧸ Ideal.span {y}
    let _ : IsLocalRing Abar := isLocalRing_quotient_of_ne_top hne
    have hyle : Ideal.span {y} ≤ maximalIdeal A :=
      (Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hy
    let : Algebra Abar (A ⧸ maximalIdeal A) := (Ideal.Quotient.factor hyle).toAlgebra
    have : IsScalarTower A Abar (A ⧸ maximalIdeal A) := by
      refine IsScalarTower.of_algebraMap_eq fun r => ?_
      change Ideal.Quotient.mk (maximalIdeal A) r =
        Ideal.Quotient.factor hyle (Ideal.Quotient.mk (Ideal.span {y}) r)
      rw [Ideal.Quotient.factor_mk]
    obtain ⟨ret⟩ := retract_residueField_of_notMem_sq hy hy2
    have hpdRes : HasProjectiveDimensionLE (ModuleCat.of Abar (A ⧸ maximalIdeal A)) r :=
      ret.hasProjectiveDimensionLT (r + 1)
    -- A / m ≃ₗ[Abar] Abar / maximalIdeal Abar
    have hmap : maximalIdeal Abar = (maximalIdeal A).map (Ideal.Quotient.mk (Ideal.span {y})) :=
      maximalIdeal_quotient_eq_map hne
    let φA : A →ₗ[A] (Abar ⧸ maximalIdeal Abar) :=
      (Ideal.Quotient.mkₐ Abar (maximalIdeal Abar)).toLinearMap.restrictScalars A
        |>.comp (Ideal.Quotient.mkₐ A (Ideal.span {y})).toLinearMap
    have hkerφ : LinearMap.ker φA = maximalIdeal A := by
      ext z
      change Ideal.Quotient.mk (maximalIdeal Abar) (Ideal.Quotient.mk (Ideal.span {y}) z) = 0 ↔ _
      rw [Ideal.Quotient.eq_zero_iff_mem, hmap, mk_mem_map_iff_mem_sup,
        sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem (maximalIdeal A)).mpr hy)]
    have hsurjφ : Function.Surjective φA :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    let eRes : (A ⧸ maximalIdeal A) ≃ₗ[Abar] (Abar ⧸ maximalIdeal Abar) :=
      ((Submodule.quotEquivOfEq _ _ hkerφ.symm).trans
        (φA.quotKerEquivOfSurjective hsurjφ)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective
    have hpdResBar : HasProjectiveDimensionLE (ModuleCat.of Abar (Abar ⧸ maximalIdeal Abar)) r :=
      ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
        (M := ModuleCat.of Abar (A ⧸ maximalIdeal A))
        (N := ModuleCat.of Abar (Abar ⧸ maximalIdeal Abar)) eRes r
    have hsf : (maximalIdeal Abar).spanFinrank = m := by
      have h1 : (maximalIdeal Abar).spanFinrank + 1 = (maximalIdeal A).spanFinrank :=
        spanFinrank_maximalIdeal_quotient_span_singleton hy hy2
      omega
    have hregBar : IsRegularLocalRing Abar :=
      isRegularLocalRing_of_hasProjectiveDimensionLE_residueField_aux m Abar hsf ⟨r, hpdResBar⟩
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    have hdimEq := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hregA hy
    rw [← hdimEq, ← hregBar.spanFinrank_maximalIdeal, hm, hsf]
    norm_cast

noncomputable def localized_quotient_prime_equiv {R : Type} [CommRing R] (Q : Ideal R) [Q.IsPrime] :
    LocalizedModule Q.primeCompl (R ⧸ Q) ≃ₗ[Localization.AtPrime Q]
      (Localization.AtPrime Q ⧸ maximalIdeal (Localization.AtPrime Q)) := by
  let A := Localization.AtPrime Q
  let mA := maximalIdeal A
  have hmA : mA = Q.map (algebraMap R A) := (Localization.AtPrime.map_eq_maximalIdeal (I := Q)).symm
  let fR : R →ₗ[R] (A ⧸ mA) :=
    (Ideal.Quotient.mkₐ A mA).toLinearMap.restrictScalars R |>.comp (Algebra.linearMap R A)
  have hQle : Q ≤ LinearMap.ker fR := by
    intro r hr
    change Ideal.Quotient.mk mA (algebraMap R A r) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, hmA]
    exact Ideal.mem_map_of_mem _ hr
  let φ : (R ⧸ Q) →ₗ[R] (A ⧸ mA) := Submodule.liftQ Q fR hQle
  have : IsLocalizedModule Q.primeCompl φ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units A s
      refine ⟨fun x y hxy => ?_, fun y => ⟨(↑u⁻¹ : A) • y, ?_⟩⟩
      · have h1 : (u : A) • x = (u : A) • y := by simpa [hu, Algebra.smul_def] using hxy
        have h2 := congrArg ((↑u⁻¹ : A) • ·) h1
        simpa [smul_smul] using h2
      · rw [Module.algebraMap_end_apply, ← algebraMap_smul A (s : R), ← hu, smul_smul,
          Units.mul_inv, one_smul]
    · intro y
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨⟨r, s⟩, hrs⟩ := IsLocalization.surj Q.primeCompl a
      refine ⟨⟨Ideal.Quotient.mk Q r, s⟩, ?_⟩
      simp only [Submonoid.smul_def, ← algebraMap_smul A (s : R)]
      change Ideal.Quotient.mk mA (algebraMap R A s * a) = Ideal.Quotient.mk mA (algebraMap R A r)
      rw [mul_comm, hrs]
    · intro x y hxy
      obtain ⟨r₁, rfl⟩ := Ideal.Quotient.mk_surjective x
      obtain ⟨r₂, rfl⟩ := Ideal.Quotient.mk_surjective y
      have hmem : algebraMap R A (r₁ - r₂) ∈ Q.map (algebraMap R A) := by
        rw [← hmA, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, sub_eq_zero]
        exact hxy
      rw [IsLocalization.mem_map_algebraMap_iff Q.primeCompl A] at hmem
      obtain ⟨⟨⟨q, hq⟩, s⟩, hqs⟩ := hmem
      have hdiff : algebraMap R A ((s : R) * (r₁ - r₂)) = algebraMap R A q := by
        rw [map_mul, mul_comm, hqs]
      obtain ⟨t, ht⟩ := (IsLocalization.eq_iff_exists Q.primeCompl A).mp hdiff
      refine ⟨t * s, ?_⟩
      change Ideal.Quotient.mk Q (((t * s : Q.primeCompl) : R) * r₁) =
        Ideal.Quotient.mk Q (((t * s : Q.primeCompl) : R) * r₂)
      rw [Ideal.Quotient.eq]
      have : ((t * s : Q.primeCompl) : R) * r₁ - ((t * s : Q.primeCompl) : R) * r₂ = (t : R) * q := by
        have hmul : (t : R) * ((s : R) * (r₁ - r₂)) = (t : R) * q := ht
        calc ((t * s : Q.primeCompl) : R) * r₁ - ((t * s : Q.primeCompl) : R) * r₂
            = (t : R) * ((s : R) * (r₁ - r₂)) := by simp [Submonoid.coe_mul]; ring
          _ = (t : R) * q := hmul
      rw [this]
      exact Ideal.mul_mem_left _ _ hq
  exact (IsLocalizedModule.iso Q.primeCompl φ).extendScalarsOfIsLocalization Q.primeCompl A

lemma isRegularLocalRing_localization_atPrime {R : Type} [CommRing R] [IsRegularLocalRing R]
    (Q : Ideal R) [Q.IsPrime] : IsRegularLocalRing (Localization.AtPrime Q) := by
  let A := Localization.AtPrime Q
  have : Module.Finite R (R ⧸ Q) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R Q).toLinearMap Ideal.Quotient.mk_surjective
  have hpd := hasProjectiveDimensionLE_of_isRegularLocalRing (R := R) (R ⧸ Q)
  have hres := hasFiniteFreeRes_of_hasProjectiveDimensionLE (maximalIdeal R).spanFinrank (R ⧸ Q) hpd
  have hresA : HasFiniteFreeRes A (LocalizedModule Q.primeCompl (R ⧸ Q)) (maximalIdeal R).spanFinrank :=
    hres.localize Q.primeCompl
  have hresRes : HasFiniteFreeRes A (A ⧸ maximalIdeal A) (maximalIdeal R).spanFinrank :=
    hresA.of_linearEquiv (localized_quotient_prime_equiv Q)
  exact isRegularLocalRing_of_hasProjectiveDimensionLE_residueField_aux
    (maximalIdeal A).spanFinrank A rfl ⟨(maximalIdeal R).spanFinrank, hresRes.hasProjectiveDimensionLE⟩

/-! ### Section 5: Stably free ideals are principal & Auslander–Buchsbaum UFD -/

noncomputable def localized_ideal_equiv {R : Type} [CommRing R] (T : Submonoid R) (I : Ideal R) :
    LocalizedModule T I ≃ₗ[Localization T] Ideal.map (algebraMap R (Localization T)) I := by
  let S := Localization T
  let J := Ideal.map (algebraMap R S) I
  let ψ : I →ₗ[R] J := {
    toFun := fun x => ⟨algebraMap R S x.1, Ideal.mem_map_of_mem _ x.2⟩
    map_add' := fun a b => by ext; exact map_add _ _ _
    map_smul' := fun r a => by ext; simp [Algebra.smul_def]
  }
  have : IsLocalizedModule T ψ := by
    refine ⟨?_, ?_, ?_⟩
    · intro s
      rw [Module.End.isUnit_iff]
      obtain ⟨u, hu⟩ := IsLocalization.map_units S s
      refine ⟨fun x y hxy => Subtype.ext ?_, fun y => ?_⟩
      · have h1 : (u : S) * x.1 = (u : S) * y.1 := by
          simpa [hu, Algebra.smul_def] using congrArg Subtype.val hxy
        exact u.isUnit.mul_left_cancel h1
      · refine ⟨⟨(↑u⁻¹ : S) * y.1, Ideal.mul_mem_left J _ y.2⟩, Subtype.ext ?_⟩
        rw [Module.algebraMap_end_apply, Submodule.coe_smul_of_tower, Algebra.smul_def, ← hu,
          ← mul_assoc, Units.mul_inv, one_mul]
    · intro y
      have hy := y.2
      rw [IsLocalization.mem_map_algebraMap_iff T S] at hy
      obtain ⟨⟨x, s⟩, hxs⟩ := hy
      refine ⟨⟨x, s⟩, Subtype.ext ?_⟩
      rw [Submonoid.smul_def, Submodule.coe_smul_of_tower, Algebra.smul_def]
      change algebraMap R S s * y.1 = algebraMap R S x.1
      rw [mul_comm, hxs]
    · intro x y hxy
      have h1 : algebraMap R S x.1 = algebraMap R S y.1 := congrArg Subtype.val hxy
      obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists T S).mp h1
      exact ⟨c, Subtype.ext hc⟩
  exact (IsLocalizedModule.iso T ψ).extendScalarsOfIsLocalization T S

lemma stably_free_of_projective_of_hasFiniteFreeRes {S : Type} [CommRing S]
    {n : ℕ} {P : Type} [AddCommGroup P] [Module S P]
    (hP : Module.Projective S P) (hres : HasFiniteFreeRes S P n) :
    ∃ a b : ℕ, Nonempty ((P × (Fin a → S)) ≃ₗ[S] (Fin b → S)) := by
  revert hP
  induction hres with
  | @zero P _ _ k e =>
    intro _
    let e0 : (P × (Fin 0 → S)) ≃ₗ[S] P := {
      toFun := Prod.fst
      invFun := fun p => (p, fun i => i.elim0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, f⟩ => Prod.ext rfl (funext fun i => i.elim0)
      right_inv := fun _ => rfl
    }
    exact ⟨0, k, ⟨e0.trans e⟩⟩
  | @succ P K _ _ _ _ n k f g hf hg hex hK ih =>
    intro hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
    have hgs : ∀ p : P, g (s p) = p := fun p => LinearMap.congr_fun hs p
    -- Split 0 → K → (Fin k → S) → P → 0 into (Fin k → S) ≃ₗ[S] P × K
    have hsplit : ∀ v : Fin k → S, v - s (g v) ∈ LinearMap.range f := fun v => by
      rw [hex, LinearMap.mem_ker, map_sub, hgs (g v), sub_self]
    choose retK hretK using hsplit
    let eSplit : (P × K) ≃ₗ[S] (Fin k → S) := {
      toFun := fun x => s x.1 + f x.2
      invFun := fun v => (g v, retK v)
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul]
      left_inv := fun ⟨p, u⟩ => by
        apply Prod.ext
        · have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
          simp [map_add, hgs p, h0]
        · apply hf
          rw [hretK]
          have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
          simp [map_add, hgs p, h0]
      right_inv := fun v => by
        change s (g v) + f (retK v) = v
        rw [hretK]
        abel
    }
    have hprojK : Module.Projective S K := by
      have : Module.Projective S (P × K) := Module.Projective.of_equiv eSplit.symm
      exact Module.Projective.of_split (LinearMap.inr S P K) (LinearMap.snd S P K)
        (by ext x; rfl)
    obtain ⟨a, b, ⟨eK⟩⟩ := ih hprojK
    refine ⟨b, k + a, ⟨?_⟩⟩
    have e1 : (P × (Fin b → S)) ≃ₗ[S] (P × (K × (Fin a → S))) :=
      LinearEquiv.prodCongr (LinearEquiv.refl S P) eK.symm
    have e2 : (P × (K × (Fin a → S))) ≃ₗ[S] ((P × K) × (Fin a → S)) :=
      LinearEquiv.prodAssoc S P K (Fin a → S) |>.symm
    have e3 : ((P × K) × (Fin a → S)) ≃ₗ[S] ((Fin k → S) × (Fin a → S)) :=
      LinearEquiv.prodCongr eSplit (LinearEquiv.refl S (Fin a → S))
    have e4 : ((Fin k → S) × (Fin a → S)) ≃ₗ[S] (Fin (k + a) → S) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin a) S S).symm.trans
        (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm)
    exact e1.trans (e2.trans (e3.trans e4))

lemma fin_rank_le_of_injective {S : Type} [CommRing S] [IsDomain S] {m n : ℕ}
    (f : (Fin m → S) →ₗ[S] (Fin n → S)) (hf : Function.Injective f) : m ≤ n := by
  let K := FractionRing S
  have hinjK : Function.Injective (f.baseChange K) := by
    have : Module.Flat S K := IsLocalization.flat K (nonZeroDivisors S)
    exact Module.Flat.lTensor_preserves_injective_linearMap f hf
  have hle := LinearMap.finrank_le_finrank_of_injective hinjK
  have h1 : Module.finrank K (K ⊗[S] (Fin m → S)) = m := by
    let b := (Pi.basisFun S (Fin m)).baseChange K
    simp [Module.finrank_eq_card_basis b]
  have h2 : Module.finrank K (K ⊗[S] (Fin n → S)) = n := by
    let b := (Pi.basisFun S (Fin n)).baseChange K
    simp [Module.finrank_eq_card_basis b]
  omega

lemma isPrincipal_of_stably_free_ideal {S : Type} [CommRing S] [IsDomain S]
    {p : Ideal S} (hp : p ≠ ⊥) {a b : ℕ}
    (e : (p × (Fin a → S)) ≃ₗ[S] (Fin b → S)) : p.IsPrincipal := by
  obtain ⟨p₀, hp₀, hp₀ne⟩ := p.ne_bot_iff.mp hp
  let eFin : (S × (Fin a → S)) ≃ₗ[S] (Fin (1 + a) → S) :=
    (LinearEquiv.prodCongr (LinearEquiv.funUnique (Fin 1) S S).symm (LinearEquiv.refl S _)).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin 1) (Fin a) S S).symm.trans
        (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm))
  let ι : (p × (Fin a → S)) →ₗ[S] (S × (Fin a → S)) :=
    LinearMap.prodMap p.subtype LinearMap.id
  have hι_inj : Function.Injective ι := fun x y hxy =>
    Prod.ext (Subtype.ext (by simpa [ι] using congrArg Prod.fst hxy))
      (by simpa [ι] using congrArg Prod.snd hxy)
  have hba : b ≤ 1 + a :=
    fin_rank_le_of_injective ((eFin.toLinearMap.comp ι).comp e.symm.toLinearMap)
      (eFin.injective.comp (hι_inj.comp e.symm.injective))
  let μ₀_left : S →ₗ[S] p := {
    toFun := fun s => ⟨s * p₀, Ideal.mul_mem_left p s hp₀⟩
    map_add' := fun s₁ s₂ => Subtype.ext (add_mul s₁ s₂ p₀)
    map_smul' := fun r s => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
  }
  let μ₀ : (S × (Fin a → S)) →ₗ[S] (p × (Fin a → S)) :=
    LinearMap.prodMap μ₀_left LinearMap.id
  have hμ₀_inj : Function.Injective μ₀ := fun x y hxy =>
    Prod.ext
      (mul_right_cancel₀ hp₀ne (by simpa [μ₀, μ₀_left] using congrArg (fun z : p × (Fin a → S) => z.1.1) hxy))
      (by simpa [μ₀] using congrArg Prod.snd hxy)
  have hab : 1 + a ≤ b :=
    fin_rank_le_of_injective ((e.toLinearMap.comp μ₀).comp eFin.symm.toLinearMap)
      (e.injective.comp (hμ₀_inj.comp eFin.symm.injective))
  have hb_eq : b = 1 + a := le_antisymm hba hab
  let e' : (p × (Fin a → S)) ≃ₗ[S] (S × (Fin a → S)) :=
    e.trans ((LinearEquiv.funCongrLeft S S (finCongr hb_eq.symm)).trans eFin.symm)
  let A : Module.End S (S × (Fin a → S)) := ι.comp e'.symm.toLinearMap
  let d : S := LinearMap.det A
  -- Show d ∈ p via matrix determinant expansion
  have hd_mem : d ∈ p := by
    let bBase : Basis (Unit ⊕ Fin a) S (S × (Fin a → S)) :=
      (Basis.singleton Unit S).prod (Pi.basisFun S (Fin a))
    let M : Matrix (Unit ⊕ Fin a) (Unit ⊕ Fin a) S := LinearMap.toMatrix bBase bBase A
    have hd_eq : d = M.det := (LinearMap.det_toMatrix bBase A).symm
    rw [hd_eq, Matrix.det_apply']
    apply Ideal.sum_mem
    intro σ _
    apply Ideal.mul_mem_left
    let i₀ : Unit ⊕ Fin a := σ.symm (Sum.inl ())
    have hmem0 : M (σ i₀) i₀ ∈ p := by
      have hσ : σ i₀ = Sum.inl () := σ.apply_symm_apply (Sum.inl ())
      rw [hσ]
      change (LinearMap.toMatrix bBase bBase A) (Sum.inl ()) i₀ ∈ p
      rw [LinearMap.toMatrix_apply]
      have hrepr : bBase.repr (A (bBase i₀)) (Sum.inl ()) = (A (bBase i₀)).1 := by
        simp [bBase]
      rw [hrepr]
      exact (e'.symm (bBase i₀)).1.2
    rw [← Finset.mul_prod_erase Finset.univ (fun i : Unit ⊕ Fin a => M (σ i) i)
      (Finset.mem_univ i₀)]
    exact Ideal.mul_mem_right _ _ hmem0
  -- Show ∀ y ∈ p, d ∣ y
  have hd_dvd : ∀ y ∈ p, d ∣ y := by
    intro y hy
    let μy_left : S →ₗ[S] p := {
      toFun := fun s => ⟨y * s, Ideal.mul_mem_right s p hy⟩
      map_add' := fun s₁ s₂ => Subtype.ext (mul_add y s₁ s₂)
      map_smul' := fun r s => Subtype.ext (by simp [smul_eq_mul]; ring)
    }
    let μy : (S × (Fin a → S)) →ₗ[S] (p × (Fin a → S)) :=
      LinearMap.prodMap μy_left LinearMap.id
    let B : Module.End S (S × (Fin a → S)) := e'.toLinearMap.comp μy
    have hAB : A.comp B = LinearMap.prodMap (LinearMap.mulLeft S y) LinearMap.id := by
      ext ⟨s, v⟩ <;> simp [A, B, ι, μy, μy_left]
    have hdet : LinearMap.det A * LinearMap.det B = y := by
      rw [← LinearMap.det_comp, hAB, LinearMap.det_prodMap, LinearMap.det_mulLeft, LinearMap.det_id,
        mul_one]
    exact ⟨LinearMap.det B, hdet.symm⟩
  refine ⟨d, le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem p).mpr hd_mem)⟩
  intro y hy
  exact Ideal.mem_span_singleton.mpr (hd_dvd y hy)

lemma uniqueFactorizationMonoid_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank ≤ d → UniqueFactorizationMonoid R
  | 0, R, _, _, hd => by
    have hd0 : (maximalIdeal R).spanFinrank = 0 := Nat.le_zero.mp hd
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd0).toField
    infer_instance
  | d + 1, R, _, _, hd => by
    by_cases h0 : (maximalIdeal R).spanFinrank = 0
    · let : Field R := (isField_of_spanFinrank_maximalIdeal_zero h0).toField
      infer_instance
    have : IsDomain R := isDomain_of_isRegularLocalRing R
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      exact h0 this
    obtain ⟨x, hx, hx2, _⟩ := exists_notMem_sq_and_notMem_primes hne_bot Set.finite_empty
      (fun _ h => h.elim) (fun _ h => h.elim)
    have hx_prime : Prime x := prime_of_notMem_maximalIdeal_sq hx hx2
    rw [UniqueFactorizationMonoid.iff_localizationAway_of_prime hx_prime]
    let S := Localization.Away x
    have : IsDomain S := IsLocalization.Away.isDomain S hx_prime.ne_zero
    have : IsNoetherianRing S := IsLocalization.isNoetherianRing (Submonoid.powers x) S inferInstance
    rw [UniqueFactorizationMonoid.iff_forall_isPrincipal_of_height_eq_one]
    intro p hp hp_ht
    have hp_ne_bot : p ≠ ⊥ := p.ne_bot_of_height_eq_one hp_ht
    -- Step 1: p is flat (hence projective) over S by checking at all maximal ideals q of S
    have hflat_p : Module.Flat S p := by
      apply flat_of_localized_maximal
      intro q hq
      let Sq := Localization.AtPrime q
      let Q : Ideal R := q.comap (algebraMap R S)
      have : Q.IsPrime := Ideal.IsPrime.comap (algebraMap R S)
      have hxQ : x ∉ Q := by
        intro hxmem
        have hunit : IsUnit (algebraMap R S x) := IsLocalization.Away.algebraMap_isUnit x
        exact hq.ne_top (Ideal.eq_top_of_isUnit_mem q hxmem hunit)
      have hQlt : Q < maximalIdeal R :=
        lt_of_le_of_ne (le_maximalIdeal (inferInstance : Q.IsPrime).ne_top)
          (fun hEq => hxQ (hEq ▸ hx))
      have hQht : Q.height < (maximalIdeal R).height :=
        Ideal.height_strict_mono_of_isPrime_of_isPrime hQlt
      have : IsRegularLocalRing (Localization.AtPrime Q) :=
        isRegularLocalRing_localization_atPrime Q
      have hdimQ : ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) =
          (Q.height : WithBot ℕ∞) := by
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim,
          ← IsLocalization.height_under Q.primeCompl, IsLocalization.AtPrime.under_maximalIdeal _ Q]
      have hdimR : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) =
          ((maximalIdeal R).height : WithBot ℕ∞) := by
        rw [IsRegularLocalRing.spanFinrank_maximalIdeal, ← maximalIdeal_height_eq_ringKrullDim]
      have hsfQ_lt : (maximalIdeal (Localization.AtPrime Q)).spanFinrank < (maximalIdeal R).spanFinrank := by
        have hlt : ((maximalIdeal (Localization.AtPrime Q)).spanFinrank : WithBot ℕ∞) <
            ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by
          rw [hdimQ, hdimR]
          exact WithBot.coe_lt_coe.mpr hQht
        exact_mod_cast hlt
      have hUFD_Q : UniqueFactorizationMonoid (Localization.AtPrime Q) :=
        uniqueFactorizationMonoid_of_isRegularLocalRing_aux d (Localization.AtPrime Q) (by omega)
      let eIso : Localization.AtPrime Q ≃ₐ[R] Sq :=
        IsLocalization.localizationLocalizationAtPrimeIsoLocalization (M := Submonoid.powers x) q
      have hUFD_Sq : UniqueFactorizationMonoid Sq :=
        eIso.toRingEquiv.toMulEquiv.uniqueFactorizationMonoid hUFD_Q
      have : IsDomain Sq := IsLocalization.isDomain_localization q.primeCompl_le_nonZeroDivisors
      let pq : Ideal Sq := p.map (algebraMap S Sq)
      have hpq_princ : pq.IsPrincipal := by
        by_cases hpq_le : p ≤ q
        · have hdisj : Disjoint (q.primeCompl : Set S) (p : Set S) := by
            rw [Set.disjoint_left]
            intro a ha hap
            exact ha (hpq_le hap)
          have : pq.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl Sq p hp hdisj
          have hht_pq : pq.height = 1 := by
            rw [← IsLocalization.height_under q.primeCompl,
              IsLocalization.under_map_of_isPrime_disjoint q.primeCompl Sq hp hdisj, hp_ht]
          exact UniqueFactorizationMonoid.isPrincipal_of_height_eq_one hht_pq
        · have htop : pq = ⊤ := by
            obtain ⟨a, hap, haq⟩ := SetLike.not_le_iff_exists.mp hpq_le
            have hu : IsUnit (algebraMap S Sq a) :=
              IsLocalization.map_units (M := q.primeCompl) Sq ⟨a, haq⟩
            exact Ideal.eq_top_of_isUnit_mem pq (Ideal.mem_map_of_mem _ hap) hu
          exact ⟨1, by rw [htop]; exact Ideal.span_singleton_one.symm⟩
      have hpq_ne_bot : pq ≠ ⊥ := by
        have hinj : Function.Injective (algebraMap S Sq) :=
          IsLocalization.injective Sq q.primeCompl_le_nonZeroDivisors
        intro hbot
        apply hp_ne_bot
        exact (Ideal.map_eq_bot_iff_of_injective hinj).mp hbot
      obtain ⟨g, hg⟩ := hpq_princ
      have hg0 : g ≠ 0 := fun h => hpq_ne_bot (by simp [hg, h])
      let mulG : Sq →ₗ[Sq] pq := {
        toFun := fun s => ⟨s * g, by rw [hg, Ideal.mem_span_singleton]; exact ⟨s, mul_comm s g⟩⟩
        map_add' := fun a b => Subtype.ext (add_mul a b g)
        map_smul' := fun r a => Subtype.ext (by simp [smul_eq_mul, mul_assoc])
      }
      let eFree : Sq ≃ₗ[Sq] pq := LinearEquiv.ofBijective mulG
        ⟨fun a b hab => mul_right_cancel₀ hg0 (congrArg Subtype.val hab),
         fun ⟨y, hy⟩ => by
           rw [hg, Ideal.mem_span_singleton] at hy
           obtain ⟨s, rfl⟩ := hy
           exact ⟨s, Subtype.ext (mul_comm s g)⟩⟩
      have : Module.Free Sq pq := Module.Free.of_equiv eFree
      have : Module.Free Sq (LocalizedModule q.primeCompl p) :=
        Module.Free.of_equiv (localized_ideal_equiv q.primeCompl p).symm
      have : Module.Flat Sq (LocalizedModule q.primeCompl p) := inferInstance
      have : Module.Flat S Sq := IsLocalization.flat Sq q.primeCompl
      exact Module.Flat.trans S Sq (LocalizedModule q.primeCompl p)
    have : Module.Finite S p := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian p)
    have : Module.FinitePresentation S p := Module.finitePresentation_of_finite S p
    have hproj_p : Module.Projective S p := Module.Flat.projective_of_finitePresentation
    -- Step 2: p has a finite free resolution over S (by localizing p.under R from R)
    let P : Ideal R := p.under R
    have : Module.Finite R P := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian P)
    have hpdP := hasProjectiveDimensionLE_of_isRegularLocalRing (R := R) P
    have hresP := hasFiniteFreeRes_of_hasProjectiveDimensionLE (maximalIdeal R).spanFinrank P hpdP
    have hresLoc : HasFiniteFreeRes S (LocalizedModule (Submonoid.powers x) P)
        (maximalIdeal R).spanFinrank :=
      hresP.localize (Submonoid.powers x)
    have hmapP : Ideal.map (algebraMap R S) P = p :=
      IsLocalization.map_under (Submonoid.powers x) S p
    let eP : LocalizedModule (Submonoid.powers x) P ≃ₗ[S] p :=
      (localized_ideal_equiv (Submonoid.powers x) P).trans (LinearEquiv.ofEq _ _ hmapP)
    have hres_p : HasFiniteFreeRes S p (maximalIdeal R).spanFinrank :=
      hresLoc.of_linearEquiv eP
    -- Step 3: Projective + finite free resolution => stably free => principal!
    obtain ⟨a, b, ⟨eSF⟩⟩ := stably_free_of_projective_of_hasFiniteFreeRes hproj_p hres_p
    exact isPrincipal_of_stably_free_ideal hp_ne_bot eSF

lemma uniqueFactorizationMonoid_of_isRegularLocalRing (R : Type) [CommRing R]
    [IsRegularLocalRing R] : UniqueFactorizationMonoid R :=
  uniqueFactorizationMonoid_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R le_rfl

end OMA.AuslanderBuchsbaum

theorem OMA.solution : OMA.R_wp_bass_quillen_conjecture_R1_H1_R2.H1 := by
  intro R _ _
  exact ⟨OMA.AuslanderBuchsbaum.isDomain_of_isRegularLocalRing R,
    OMA.AuslanderBuchsbaum.uniqueFactorizationMonoid_of_isRegularLocalRing R⟩
