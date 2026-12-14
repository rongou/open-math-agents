import OMAStatements.S_mo_383363
import Mathlib

/-- Disproof: a preimage of the series with x^n-coefficient T^(-n) would be a Laurent polynomial with nonzero coefficient at every degree -n, contradicting finite support. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383363.main) := by
  rintro ⟨k, _, _, hsurj⟩
  obtain ⟨f, hf⟩ := hsurj (PowerSeries.mk fun n => LaurentPolynomial.T (-(n : ℤ)))
  have hne : ∀ n : ℕ, f.coeff (-(n : ℤ)) ≠ 0 := by
    intro n h0
    have h1 := congrArg (fun p => (PowerSeries.coeff n p).coeff (-(n : ℤ))) hf
    simp [OMA.S_mo_383363.canonicalMap, h0] at h1
  have hmem : ∀ n : ℕ, (-(n : ℤ)) ∈ f.coeff.support :=
    fun n => Finsupp.mem_support_iff.2 (hne n)
  exact (Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (-(n : ℤ)))
    (fun a b h => by simpa using h) hmem) f.coeff.support.finite_toSet
