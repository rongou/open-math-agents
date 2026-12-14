import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1
import Mathlib

/-!
Split the range `19 ≤ a ≤ 29` for the compositeness of `lucas (2 ^ a)` into the four exponents
with a known explicit prime factor `q` (a = 19, 22, 23, 28) and the seven remaining exponents
(a = 20, 21, 24, 25, 26, 27, 29) for which no factor is currently known.
H1 is a finite list of divisibility and size facts; a later proof should establish each
`q ∣ lucas (2 ^ a)` via the iteration `x ↦ x * x - 2` reduced mod `q`, never by expanding
`lucas (2 ^ a)` in full.
Source: https://oeis.org/A005479
-/
namespace OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a005479

/-- Explicit proper factors of `lucas (2 ^ a)` for `a = 19, 22, 23, 28`. -/
def H1 : Prop :=
  (16074670081 ∣ lucas (2 ^ 19) ∧ 16074670081 < lucas (2 ^ 19)) ∧
  (1811939329 ∣ lucas (2 ^ 22) ∧ 1811939329 < lucas (2 ^ 22)) ∧
  (167772161 ∣ lucas (2 ^ 23) ∧ 167772161 < lucas (2 ^ 23)) ∧
  (3758096383 ∣ lucas (2 ^ 28) ∧ 3758096383 < lucas (2 ^ 28))

/-- The open exponents in `19 ≤ a ≤ 29`: no factor of `lucas (2 ^ a)` is known. -/
def H2 : Prop :=
  ∀ a : ℕ, (a = 20 ∨ a = 21 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 29) →
    ¬ (lucas (2 ^ a)).Prime

private lemma not_prime_of_proper_dvd {n d : ℕ} (hd1 : 1 < d) (hdn : d < n) (hdvd : d ∣ n) :
    ¬ n.Prime := by
  intro hn
  rcases hn.eq_one_or_self_of_dvd d hdvd with h1 | hself <;> omega

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a005479_R1_H2_R1_H2_R1.H2
  unfold H1 at h1
  unfold H2 at h2
  obtain ⟨⟨d19, l19⟩, ⟨d22, l22⟩, ⟨d23, l23⟩, ⟨d28, l28⟩⟩ := h1
  intro a ha19 ha29
  by_cases e19 : a = 19
  · subst e19
    exact not_prime_of_proper_dvd (by norm_num) l19 d19
  by_cases e22 : a = 22
  · subst e22
    exact not_prime_of_proper_dvd (by norm_num) l22 d22
  by_cases e23 : a = 23
  · subst e23
    exact not_prime_of_proper_dvd (by norm_num) l23 d23
  by_cases e28 : a = 28
  · subst e28
    exact not_prime_of_proper_dvd (by norm_num) l28 d28
  exact h2 a (by omega)

end OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1
