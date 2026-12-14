import OMAStatements.S_mo_331483
import Mathlib
open scoped TensorProduct
open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_331483.main := by
  intro k A _ _ _ _ I hdim
  dsimp only
  constructor
  · let g := Ideal.Quotient.mk I
    have hc := PrimeSpectrum.isClosed_range_comap_of_surjective _ g Ideal.Quotient.mk_surjective
    have hr := PrimeSpectrum.closure_range_comap g
    have hk : RingHom.ker g = I := Ideal.mk_ker
    rw [hc.closure_eq, hk] at hr
    exact ⟨hr, hc⟩
  let J := I.map (Algebra.TensorProduct.includeRight (R := k) (A := AlgebraicClosure k)).toRingHom
  change IrreducibleSpace (PrimeSpectrum (_ ⧸ J)) ↔ J.radical.IsPrime
  rw [← PrimeSpectrum.isIrreducible_zeroLocus_iff]
  let f := Ideal.Quotient.mk J
  have hi := PrimeSpectrum.comap_isInducing_of_surjective _ f Ideal.Quotient.mk_surjective
  have hc := PrimeSpectrum.isClosed_range_comap_of_surjective _ f Ideal.Quotient.mk_surjective
  have hr := PrimeSpectrum.closure_range_comap f
  rw [hc.closure_eq] at hr
  have he : Topology.IsEmbedding (PrimeSpectrum.comap f) := ⟨hi, PrimeSpectrum.comap_injective_of_surjective f Ideal.Quotient.mk_surjective⟩
  have e := he.toHomeomorph
  have hk : RingHom.ker f = J := Ideal.mk_ker
  rw [hk] at hr
  rw [← hr]
  have h₁ : IrreducibleSpace (PrimeSpectrum (_ ⧸ J)) ↔ IrreducibleSpace (Set.range (PrimeSpectrum.comap f)) := by exact e.irreducibleSpace_iff
  apply h₁.trans
  constructor <;> intro h <;> solve_by_elim (maxDepth := 4) [isIrreducible_iff_irreducibleSpace.mp, isIrreducible_iff_irreducibleSpace.mpr]
