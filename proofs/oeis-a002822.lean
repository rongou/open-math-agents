import OMAStatements.S_oeis_a002822

-- Jason Kimberley's counterexample (OEIS A263282) is j = 63.
-- The numbers 2267 and 2269 are prime, whereas 377 = 13 * 29.
-- First Lean disproof by @JamesSlash (#13811).
-- Expand both membership predicates into the positivity and primality conditions.
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a002822.main) :=
  (by change ¬ (_ → _ ∧ _ → _ ∧ _); norm_num) ∘ (· 63)
