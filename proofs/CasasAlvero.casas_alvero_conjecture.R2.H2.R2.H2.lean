import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R2
import Mathlib

/-! Specialization of a Casas–Alvero polynomial to a normalized root configuration
in a residue field. -/

open Polynomial CasasAlvero

namespace CasasAlveroSpecialization

private lemma exists_valuationSubring_charP {L : Type*} [Field L] [CharZero L] {p : ℕ}
    (hp : p.Prime) : ∃ V : ValuationSubring L, CharP (IsLocalRing.ResidueField V) p := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom L
  let A := f.range
  let e : ℤ ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let g : A →+* ZMod p := (Int.castRingHom (ZMod p)).comp e.symm.toRingHom
  have hpker : (p : A) ∈ RingHom.ker g := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker g)
    (RingHom.ker_ne_top g)
  refine ⟨V, (CharP.charP_iff_prime_eq_zero hp).2 ?_⟩
  rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff,
    ← V.coe_mem_nonunits_iff]
  exact hV ⟨(p : A), hpker, by simp⟩

private lemma taylor_linear_factor {A : Type*} [CommRing A] (x y : A) :
    taylor x (X - C y) = X + C (x - y) := by
  rw [taylor_apply, sub_comp, X_comp, C_comp, map_sub, add_sub_assoc]

/-- Translating the product at a point in the changed coordinates scales each Taylor
coefficient by the corresponding power of the scale factor. -/
private lemma taylor_affine_product {A L : Type*} [CommRing A] [Field L]
    (f : A →+* L) (s : Multiset A) (a c : L) (x : A) :
    taylor (f x * c + a) (s.map (fun y => X - C (f y * c + a))).prod =
      ((taylor x (s.map (X - C ·)).prod).map f).scaleRoots c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, taylor_mul, Polynomial.map_mul,
      mul_scaleRoots_of_noZeroDivisors, ← ih, taylor_linear_factor, Polynomial.map_add,
      map_X, map_C, X_add_C_scaleRoots]
    rw [map_sub f, show f x * c + a - (f y * c + a) = (f x - f y) * c by ring]

end CasasAlveroSpecialization

open CasasAlveroSpecialization in
theorem OMA.solution : OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R2.H2 := by
  classical
  intro L _ _ _ P hP hpos hca hnot p hp
  have hsplits : P.Splits := IsAlgClosed.splits P
  have hcard : P.roots.card = P.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hprod : P = (P.roots.map (X - C ·)).prod := by
    simpa only [Multiset.map_id'] using hsplits.eq_prod_roots_of_monic hP
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero (s := P.roots) (by
    intro h
    rw [h, Multiset.card_zero] at hcard
    omega)
  obtain ⟨V, hchar⟩ := exists_valuationSubring_charP (L := L) hp
  -- As in `CasasAlvero.casas_alvero.prime_power`, use a root difference of maximal
  -- valuation to make the normalized roots integral.
  obtain ⟨b, hb, hmax⟩ := P.roots.toFinset.exists_max_image (fun r => V.valuation (r - a))
    ⟨a, Multiset.mem_toFinset.mpr ha⟩
  let c := b - a
  have hintegral (r : {r // r ∈ P.roots}) : ∃ u : V, (u : L) * c = (r : L) - a :=
    (V.valuation_le_iff _ _).mp (hmax r.1 (Multiset.mem_toFinset.mpr r.2))
  have hc : c ≠ 0 := by
    intro hzero
    have hall (r : L) (hr : r ∈ P.roots) : r = a := by
      obtain ⟨u, hu⟩ := hintegral ⟨r, hr⟩
      rw [hzero, mul_zero] at hu
      exact sub_eq_zero.mp hu.symm
    have hrep := Multiset.eq_replicate_card.mpr hall
    refine hnot ⟨a, hprod.trans ?_⟩
    rw [hrep, Multiset.map_replicate, Multiset.prod_replicate, hcard]
  let normalize (r : {r // r ∈ P.roots}) : V := (hintegral r).choose
  have hnormalize (r : {r // r ∈ P.roots}) : (normalize r : L) * c + a = r := by
    rw [(hintegral r).choose_spec, sub_add_cancel]
  let rootsV := P.roots.attach.map normalize
  have hrecover : (rootsV.map fun y => X - C (V.subtype y * c + a)).prod = P := by
    simp only [rootsV, Multiset.map_map]
    calc
      _ = (P.roots.attach.map fun r : {r // r ∈ P.roots} => X - C r.1).prod := by
        apply congrArg Multiset.prod
        exact Multiset.map_congr rfl fun r _ => congrArg (fun z => X - C z) (hnormalize r)
      _ = P := by rw [Multiset.attach_map_val' P.roots (X - C ·), ← hprod]
  let T : V[X] := (rootsV.map (X - C ·)).prod
  let π := IsLocalRing.residue V
  let Q := T.map π
  have hT : T.Monic := monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have hdeg : Q.natDegree = P.natDegree := by
    change (T.map π).natDegree = P.natDegree
    rw [hT.natDegree_map]
    change (rootsV.map (X - C ·)).prod.natDegree = P.natDegree
    rw [natDegree_multiset_prod_X_sub_C_eq_card]
    simp only [rootsV, Multiset.card_map, Multiset.card_attach, hcard]
  have hcoeff (x : V) (i : ℕ) (hz : (P.taylor ((x : L) * c + a)).coeff i = 0) :
      (Q.taylor (π x)).coeff i = 0 := by
    have he := taylor_affine_product V.subtype rootsV a c x
    rw [hrecover] at he
    change P.taylor ((x : L) * c + a) = ((T.taylor x).map V.subtype).scaleRoots c at he
    have h := congrArg (fun f : L[X] => f.coeff i) he
    rw [hz, coeff_scaleRoots, coeff_map] at h
    have hzero : (T.taylor x).coeff i = 0 := by
      apply V.subtype_injective
      rw [map_zero]
      exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hc)
    change ((T.map π).taylor (π x)).coeff i = 0
    rw [← map_taylor, coeff_map, hzero, map_zero]
  refine ⟨IsLocalRing.ResidueField V, inferInstance, hchar, Q, hT.map π, hdeg, ?_, ?_, ?_⟩
  · rw [IsRoot.def, ← taylor_coeff_zero]
    simpa only [map_zero] using hcoeff 0 0 (by
      simpa [taylor_coeff_zero, IsRoot.def] using (mem_roots hP.ne_zero).mp ha)
  · rw [IsRoot.def, ← taylor_coeff_zero]
    simpa only [map_one] using hcoeff 1 0 (by
      simpa [taylor_coeff_zero, c, IsRoot.def] using
        (mem_roots hP.ne_zero).mp (Multiset.mem_toFinset.mp hb))
  · intro i hi
    rw [hdeg] at hi
    obtain ⟨r, hr, hri⟩ := hca i hi
    let r' : {r // r ∈ P.roots} := ⟨r, (mem_roots hP.ne_zero).mpr hr⟩
    refine ⟨π (normalize r'), ?_, ?_⟩
    · rw [IsRoot.def, ← taylor_coeff_zero]
      exact hcoeff (normalize r') 0 (by rw [hnormalize r', taylor_coeff_zero]; exact hr)
    · rw [IsRoot.def, ← taylor_coeff]
      exact hcoeff (normalize r') i (by rw [hnormalize r', taylor_coeff]; exact hri)
