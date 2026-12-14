import FormalConjectures.ErdosProblems.«939»

/-! The five distinct prime powers below have gcd one and sum to `6 ^ 8`. -/

theorem OMA.solution : type_of% @Erdos939.erdos_939.variants.seven := by
  refine ⟨{2 ^ 10, 2 ^ 11, 2 ^ 12, 5 ^ 7, 3 ^ 13}, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
