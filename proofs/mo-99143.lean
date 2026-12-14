import OMAStatements.S_mo_99143
import Mathlib.RingTheory.Support
import Mathlib.RingTheory.Spectrum.Prime.Topology

theorem OMA.solution : type_of% @OMA.S_mo_99143.main := by
  constructor
  · intro R M _ _ _ p q hpq hp
    rw [Module.mem_support_iff_exists_annihilator] at hp ⊢
    rcases hp with ⟨m, hm⟩
    exact ⟨m, hm.trans hpq⟩
  · intro R M _ _ _ _
    refine ⟨Module.support_eq_zeroLocus, ?_⟩
    rw [Module.support_eq_zeroLocus]
    exact PrimeSpectrum.isClosed_zeroLocus _
