import OMAStatements.S_mo_330654
import Mathlib.Data.Matrix.Composition
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Trace.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Order.Preorder.Finite

open OMA.S_mo_330654
open scoped BigOperators
open Module

namespace OMA.P_mo_330654

lemma extend_mult {G : Type} [Group G] [Fintype G]
    (K L : Type) [Field K] [Field L] [Algebra K L] (χ : G → K) :
    RealizableMult χ ⊆ RealizableMult (algebraMap K L ∘ χ) := by
  rintro k ⟨hk, d, ρ, hρ⟩
  refine ⟨hk, d, ((algebraMap K L).mapMatrix).toMonoidHom.comp ρ, ?_⟩
  have h := congrArg (algebraMap K L) hρ
  change (∑ g : G, ((ρ g).map (algebraMap K L)).trace * algebraMap K L (χ g⁻¹)) = _
  simpa only [map_sum, map_mul, map_natCast, AddMonoidHom.map_trace] using h

lemma restrict_mult {G : Type} [Group G] [Fintype G]
    (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (χ : G → K) {k : ℕ} (hk : k ∈ RealizableMult (algebraMap K L ∘ χ)) :
    finrank K L * k ∈ RealizableMult χ := by
  classical
  obtain ⟨hk, d, ρ, hρ⟩ := hk
  let n := finrank K L
  let b := Module.finBasis K L
  let e := finProdFinEquiv (m := d) (n := n)
  let φ : Matrix (Fin d) (Fin d) L →+* Matrix (Fin (d*n)) (Fin (d*n)) K :=
    (Matrix.reindexRingEquiv K e).toRingHom.comp
      ((Matrix.compRingEquiv (Fin d) (Fin n) K).toRingHom.comp
        (Algebra.leftMulMatrix b).toRingHom.mapMatrix)
  refine ⟨Nat.mul_pos finrank_pos hk, d*n, φ.toMonoidHom.comp ρ, ?_⟩
  have htrace (M : Matrix (Fin d) (Fin d) L) :
      (φ M).trace = Algebra.trace K L M.trace := by
    change (∑ i : Fin (d*n), (Algebra.leftMulMatrix b (M (e.symm i).1 (e.symm i).1))
        (e.symm i).2 (e.symm i).2) = Algebra.trace K L (∑ i : Fin d, M i i)
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, map_sum]
    exact Finset.sum_congr rfl fun i _ => (Algebra.trace_eq_matrix_trace b (M i i)).symm
  have h := congrArg (Algebra.trace K L) hρ
  simp only [map_sum, Function.comp_apply, LinearMap.map_mul_algebraMap, Algebra.algebraMap_self,
    RingHom.id_apply, ← htrace] at h
  rw [← map_natCast (algebraMap K L) (k * Fintype.card G), Algebra.trace_algebraMap] at h
  simp only [Nat.cast_mul, nsmul_eq_mul] at h
  change (∑ g : G, (φ (ρ g)).trace * χ g⁻¹) = _
  simpa only [Nat.cast_mul, mul_comm, mul_left_comm, mul_assoc] using h

lemma index_prime {A : Type} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) (hd : p ∣ Nat.card A) :
    ∃ H : Subgroup A, H.index = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hd
  let f : A →* A := powMonoidHom p
  have hproper : f.range ≠ ⊤ := by
    intro he
    have hi := Finite.injective_iff_surjective.mpr (MonoidHom.range_eq_top.mp he)
    have hh : f x = f 1 := by
      change x ^ p = 1 ^ p
      rw [← hx, pow_orderOf_eq_one, one_pow]
    exact hp.ne_one (hx.symm.trans (orderOf_eq_one_iff.mpr (hi hh)))
  letI : Finite (Subgroup A) := Finite.of_injective (fun H : Subgroup A => (H : Set A)) SetLike.coe_injective
  let S : Set (Subgroup A) := {H | f.range ≤ H ∧ H ≠ ⊤}
  obtain ⟨H, hH⟩ := S.toFinite.exists_maximal ⟨f.range, le_rfl, hproper⟩
  have hmem : f.range ≤ H ∧ H ≠ ⊤ := hH.1
  letI : Nontrivial (A ⧸ H) := by
    obtain ⟨x, hx⟩ : ∃ x : A, x ∉ H := by
      by_contra! hn
      exact hmem.2 (top_unique fun x _ => hn x)
    exact ⟨⟨(x : A ⧸ H), 1, fun h => hx ((QuotientGroup.eq_one_iff x).mp h)⟩⟩
  letI : IsSimpleGroup (A ⧸ H) := by
    refine ⟨fun B _ => ?_⟩
    let J := B.comap (QuotientGroup.mk' H)
    have hle : H ≤ J := QuotientGroup.le_comap_mk' H B
    have hJ : J = H ∨ J = ⊤ := by
      by_cases ht : J = ⊤
      · exact Or.inr ht
      · exact Or.inl (le_antisymm (hH.2 ⟨hmem.1.trans hle, ht⟩ hle) hle)
    rcases hJ with hJ | hJ
    · left
      have h := congrArg (Subgroup.map (QuotientGroup.mk' H)) hJ
      simpa [J, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H)] using h
    · right
      have h := congrArg (Subgroup.map (QuotientGroup.mk' H)) hJ
      simpa [J, Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H),
        Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective H)] using h
  have hq := IsSimpleGroup.prime_card (α := A ⧸ H)
  letI : Fact (Nat.card (A ⧸ H)).Prime := ⟨hq⟩
  obtain ⟨y, hy⟩ := exists_prime_orderOf_dvd_card' (G := A ⧸ H) _ dvd_rfl
  obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective H y
  have hpow : (QuotientGroup.mk' H z) ^ p = 1 := by
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr (hmem.1 ⟨z, rfl⟩)
  refine ⟨H, ?_⟩
  rw [Subgroup.index_eq_card]
  exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hy ▸ orderOf_dvd_iff_pow_eq_one.mpr hpow)

lemma realize (K L : Type) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (hc : ∀ σ τ : L ≃ₐ[K] L, σ * τ = τ * σ)
    (m : IntermediateField K L → ℕ) (hm : ∀ E, 0 < m E) (ht : m ⊤ = 1)
    (hmono : ∀ E F, E ≤ F → m F ∣ m E)
    (hdeg : ∀ E F, E ≤ F → m E * finrank K E ∣ finrank K F * m F)
    (r : ℕ) (hr : r ∣ m ⊥) : ∃ E, m E = r := by
  classical
  letI : CommGroup (L ≃ₐ[K] L) := { (inferInstance : Group (L ≃ₐ[K] L)) with mul_comm := hc }
  letI : Finite (Subgroup (L ≃ₐ[K] L)) := Finite.of_injective (fun H : Subgroup (L ≃ₐ[K] L) => (H : Set (L ≃ₐ[K] L))) SetLike.coe_injective
  letI : Finite (IntermediateField K L) := Finite.of_equiv _ IsGalois.intermediateFieldEquivSubgroup.symm.toEquiv
  let S : Set (IntermediateField K L) := {E | r ∣ m E}
  obtain ⟨E, hE⟩ := S.toFinite.exists_maximal ⟨⊥, hr⟩
  obtain ⟨a, ha⟩ : r ∣ m E := hE.1
  by_cases h1 : a = 1
  · exact ⟨E, by simpa [h1] using ha⟩
  obtain ⟨p, hp, u, hu⟩ := Nat.exists_prime_and_dvd h1
  let H := E.fixingSubgroup
  have hd : m E ∣ Nat.card H := by
    have h := hdeg E ⊤ le_top
    rw [ht, mul_one, IntermediateField.finrank_top', ← Module.finrank_mul_finrank K E L,
      ← IsGalois.card_fixingSubgroup_eq_finrank E] at h
    exact (Nat.mul_dvd_mul_iff_right (finrank_pos (R := K) (M := E))).mp
      (by simpa only [mul_comm] using h)
  have hpd : p ∣ Nat.card H := dvd_trans (show p ∣ m E by refine ⟨r*u, ?_⟩; rw [ha, hu]; ac_rfl) hd
  obtain ⟨J, hJ⟩ := index_prime hp hpd
  let H' : Subgroup (L ≃ₐ[K] L) := J.map H.subtype
  let F := IntermediateField.fixedField H'
  have hle : E ≤ F := (IntermediateField.le_iff_le _ _).mpr (by
    rintro z ⟨y, hy, rfl⟩; exact y.property)
  have hcard : p * Nat.card H' = Nat.card H := by
    rw [Subgroup.card_map_of_injective H.subtype_injective, ← hJ]
    exact J.index_mul_card
  have hrank : finrank K F = p * finrank K E := by
    have hE' := Module.finrank_mul_finrank K E L
    have hF' := Module.finrank_mul_finrank K F L
    rw [← IsGalois.card_fixingSubgroup_eq_finrank E, ← hcard] at hE'
    rw [IntermediateField.finrank_fixedField_eq_card] at hF'
    exact Nat.eq_of_mul_eq_mul_left (Finite.card_pos (α := H')) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using hF'.trans hE'.symm)
  have h := hdeg E F hle
  rw [hrank] at h
  have h' : m E ∣ p * m F := (Nat.mul_dvd_mul_iff_right (finrank_pos (R := K) (M := E))).mp
    (by simpa only [mul_assoc, mul_comm, mul_left_comm] using h)
  obtain ⟨v, hv⟩ := hmono E F hle
  have hvp : v ∣ p := by
    rw [hv, mul_comm (m F) v] at h'
    exact (Nat.mul_dvd_mul_iff_right (hm F)).mp h'
  have hrF : r ∣ m F := by
    rcases (Nat.dvd_prime hp).mp hvp with hv1 | hvp
    · rw [hv1, mul_one] at hv
      exact hv ▸ (show r ∣ m E from hE.1)
    · rw [hvp] at hv
      rw [hu] at ha
      have he : m F = r * u := Nat.eq_of_mul_eq_mul_right hp.pos (by simpa [mul_comm, mul_left_comm, mul_assoc] using hv.symm.trans ha)
      exact he ▸ dvd_mul_right r u
  have heq := le_antisymm (hE.2 hrF hle) hle
  rw [heq] at hrank
  have hbad : 1 * finrank K E = p * finrank K E := by simpa only [one_mul] using hrank
  have := Nat.eq_of_mul_eq_mul_right (finrank_pos (R := K) (M := E)) hbad
  exact False.elim (hp.ne_one this.symm)

end OMA.P_mo_330654

theorem OMA.solution : type_of% @OMA.S_mo_330654.main := by
  constructor
  · intro G _ _ K L _ _ _ _ χ
    refine ⟨OMA.P_mo_330654.extend_mult K L χ, fun _ h => OMA.P_mo_330654.restrict_mult K L χ h, ?_⟩
    intro m₁ m₂ h₁ h₂ hp₁ hp₂
    constructor
    · exact ((h₂ _).mp (OMA.P_mo_330654.extend_mult K L χ ((h₁ _).mpr ⟨hp₁, dvd_rfl⟩))).2
    · exact ((h₁ _).mp (OMA.P_mo_330654.restrict_mult K L χ ((h₂ _).mpr ⟨hp₂, dvd_rfl⟩))).2
  · exact OMA.P_mo_330654.realize
