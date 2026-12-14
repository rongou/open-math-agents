import OMAStatements.S_mo_446643
import Mathlib
open AlgebraicGeometry

theorem OMA.solution : type_of% @OMA.S_mo_446643.main := by
  intro R _ _ _ ι X f _
  constructor
  · intro h
    exact h _
  · rintro ⟨i, x, hx⟩ y
    refine ⟨i, ?_⟩
    have ho : IsOpen (Set.range (f i).base) := (f i).isOpenMap.isOpen_range
    have hs : y ⤳ IsLocalRing.closedPoint R := by
      have h : y ≤ IsLocalRing.closedPoint R := IsLocalRing.le_maximalIdeal y.isPrime.ne_top
      apply specializes_iff_mem_closure.mpr
      rw [PrimeSpectrum.closure_singleton]
      aesop
    exact hs.mem_open ho ⟨x, hx⟩
