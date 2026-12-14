import OMAStatements.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

/-!
# Fröberg conjecture: reduction R2 (complete-intersection case vs. the overdetermined case)

Credit: @bigdegenenergy

* H1 (provable now, classical): the complete-intersection range `r ≤ n`. Take the forms
  `fᵢ = xᵢ ^ dᵢ`. They form a regular sequence, so the Hilbert series of `R/I` is
  `∏ᵢ (1 - t^{dᵢ}) / (1 - t)ⁿ`. A monomial basis of `R/I` is `{x^a : aᵢ < dᵢ for i < r}`, and
  counting these monomials in degree `j` gives `coeffE` by inclusion-exclusion. When `r < n`
  every coefficient is positive. When `r = n` the coefficients are positive up to degree
  `∑ (dᵢ - 1)` and zero after it. Either way the truncation `[·]₊` changes nothing.
* H2 (open, the real content of Fröberg's conjecture): the overdetermined range `n < r`.
* The two combine by a case split on `r ≤ n`.
-/

namespace OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2

/-- H1: complete-intersection case `r ≤ n` (monomial forms `xᵢ^{dᵢ}` attain the expected series). -/
def H1 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ), 1 ≤ n → (∀ i, 1 ≤ d i) → r ≤ n →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.hilbertFn f j =
        OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.expected n d j

/-- H2: the open overdetermined case `n < r`. -/
def H2 : Prop :=
  ∀ (n r : ℕ) (d : Fin r → ℕ), 1 ≤ n → (∀ i, 1 ≤ d i) → n < r →
    ∃ f : Fin r → MvPolynomial (Fin n) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.hilbertFn f j =
        OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.expected n d j

theorem main : H1 → H2 →
    type_of% @OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms.main := by
  intro h1 h2 n r d hn hd
  rcases Nat.lt_or_ge n r with h | h
  · exact h2 n r d hn hd h
  · exact h1 n r d hn hd h

end OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R2
