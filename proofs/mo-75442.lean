import OMAStatements.S_mo_75442
import Mathlib

namespace OMA.B75442

open AlgebraicGeometry CategoryTheory Opposite

abbrev RR : CommRingCat.{0} := CommRingCat.of (DualNumber ℚ)

abbrev ee : RR ⟶ RR :=
  CommRingCat.ofHom ((algebraMap ℚ (DualNumber ℚ)).comp (TrivSqZeroExt.fstHom ℚ ℚ ℚ).toRingHom)

theorem eps_zero {K : Type} [CommRing K] [IsReduced K] (φ : DualNumber ℚ →+* K) :
    φ DualNumber.eps = 0 := by
  apply IsReduced.eq_zero
  exact ⟨2, by rw [pow_two, ← map_mul, DualNumber.eps_mul_eps, map_zero]⟩

theorem maps_eq {K : CommRingCat.{0}} [IsReduced K] (f g : Spec K ⟶ Spec RR) : f = g := by
  rw [← Spec.map_preimage f, ← Spec.map_preimage g]
  congr 1
  apply CommRingCat.hom_ext
  apply DualNumber.ringHom_ext
  · exact RingHom.ext_rat _ _
  · simp [eps_zero]

theorem nis_le_proet : OMA.S_mo_75442.nisnevichTopology ≤ Scheme.proetaleTopology :=
  le_trans (Precoverage.toGrothendieck_mono fun X S hS => hS.1) Scheme.etaleTopology_le_proetaleTopology

end OMA.B75442

open AlgebraicGeometry CategoryTheory Opposite OMA.B75442 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_75442.main) := by
  intro h
  have hsh := Presieve.isSheaf_of_le _ nis_le_proet
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj (Spec RR)))
  have hinj := h (yoneda.obj (Spec RR)) hsh (Spec RR)
  have heq : (𝟙 (Spec RR)) = Spec.map ee := by
    apply hinj
    funext x
    exact maps_eq _ _
  have hid : ee = 𝟙 RR := Spec.map_injective (by rw [← heq, Spec.map_id])
  have h2 := congrArg (fun φ => TrivSqZeroExt.snd (φ.hom DualNumber.eps)) hid
  simp [ee] at h2

