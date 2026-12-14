import OMAReductions.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1

-- Reduction wp-froberg-conjecture-on-the-hilbert-functions-of-a-set-of-forms.R1.H1.R1
-- Splits the low-variable Froberg-Anick step (2 <= n <= 3, 1 <= r) into n = 2 (Froberg 1985)
-- and n = 3 (Anick 1986).

/-!
Variable-count split of `OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1.H1`
(`2 ≤ n ≤ 3` and `1 ≤ r`) into its two independent classical theorems:
* `H1`: Bivariate Froberg theorem (`n = 2`, Ralf Froberg, 1985, Math. Scand. 56: 117-144),
  specializing `(j + 2 - 1).choose (2 - 1)` to `j + 1`.
* `H2`: Trivariate Anick theorem (`n = 3`, David J. Anick, 1986, Duke Math. J. 53: 79-114),
  specializing `(j + 3 - 1).choose (3 - 1)` to `(j + 2).choose 2`.
-/

open MvPolynomial OMA.S_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms

namespace OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1

/-- Bivariate Froberg theorem (`n = 2` and `1 ≤ r`): Ralf Froberg (1985). -/
def H1 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ),
    1 ≤ r →
    (∀ i, 1 ≤ d i) →
    (∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin 2) ℂ j) = j + 1) →
    expected 2 d 0 = 1 →
    ∃ f : Fin r → MvPolynomial (Fin 2) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected 2 d j

/-- Trivariate Anick theorem (`n = 3` and `1 ≤ r`): David J. Anick (1986). -/
def H2 : Prop :=
  ∀ (r : ℕ) (d : Fin r → ℕ),
    1 ≤ r →
    (∀ i, 1 ≤ d i) →
    (∀ j : ℕ, Module.finrank ℂ (homogeneousSubmodule (Fin 3) ℂ j) = (j + 2).choose 2) →
    expected 3 d 0 = 1 →
    ∃ f : Fin r → MvPolynomial (Fin 3) ℂ, (∀ i, (f i).IsHomogeneous (d i)) ∧
      ∀ j : ℕ, hilbertFn f j = expected 3 d j

theorem main : H1 → H2 →
    OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1.H1 := by
  intro h1 h2 n r d hn2 hn3 hr hd hdim hexp0
  rcases (by omega : n = 2 ∨ n = 3) with rfl | rfl
  · refine h1 r d hr hd (fun j => ?_) hexp0
    have hj : j + 2 - 1 = j + 1 := by omega
    simpa [hj, Nat.choose_one_right] using hdim j
  · refine h2 r d hr hd (fun j => ?_) hexp0
    have hj : j + 3 - 1 = j + 2 := by omega
    simpa [hj] using hdim j

end OMA.R_wp_froberg_conjecture_on_the_hilbert_functions_of_a_set_of_forms_R1_H1_R1
