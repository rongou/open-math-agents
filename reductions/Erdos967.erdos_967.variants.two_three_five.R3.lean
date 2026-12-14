import FormalConjectures.ErdosProblems.«967»

-- Reduction Erdos967.erdos_967.variants.two_three_five.R3
-- Credit: @muhuuh
/-
A cubic test for the three summands in the Erdős–Ingham problem.

The dimension strategy appears in the discussion of Erdős 967
(https://www.erdosproblems.com/forum/thread/967#post-7834) and in @LordMike's R1.
See also the general rank conditions in finite.R2 by @FaizalAzman and
finite.R3 by @Zauberio. Here we retain only polynomial relations of degree at
most three on one pair, and the pair can vary with the real parameter.

A possible source for H1 is the six-input case of OpenAI's Schanuel theorem
(https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean).
H1 remains a separate step.
-/

namespace OMA.R_Erdos967_erdos_967_variants_two_three_five_R3

open Erdos967 MvPolynomial
open scoped ComplexConjugate

/-- At each nonzero time at least one pair has no rational relation of degree ≤ 3. -/
def H1 : Prop :=
  ∀ t : ℝ, t ≠ 0 →
    let free := fun x y : ℂ => ∀ P : MvPolynomial Bool ℚ, P.totalDegree ≤ 3 →
      aeval (fun b : Bool => if b then x else y) P = 0 → P = 0
    free (summand t 2) (summand t 3) ∨ free (summand t 2) (summand t 5) ∨
      free (summand t 3) (summand t 5)

/-- Eliminating the last of three numbers on circles of reciprocal integral
radii gives a nonzero polynomial of total degree at most three. -/
def H2 : Prop :=
  ∀ (x y z : ℂ) (q r p : ℕ), q ≠ 0 → r ≠ 0 → p ≠ 0 →
    (q : ℂ)^2 * (x * conj x) = 1 → (r : ℂ)^2 * (y * conj y) = 1 →
    (p : ℂ)^2 * (z * conj z) = 1 → 1 + x + y + z = 0 →
    ∃ P : MvPolynomial Bool ℚ, P ≠ 0 ∧ P.totalDegree ≤ 3 ∧
      aeval (fun b : Bool => if b then x else y) P = 0

lemma paired (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (n : ℂ)^2 * (summand t n * conj (summand t n)) = 1 := by
  have ha : (n : ℂ).arg ≠ Real.pi := by
    rw [Complex.natCast_arg]
    exact Real.pi_pos.ne
  have nz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  unfold summand
  have hc := Complex.cpow_conj (n : ℂ) (1 + t * Complex.I : ℂ) ha
  rw [map_natCast] at hc
  rw [map_div₀, map_one, ← hc, div_mul_div_comm, one_mul, ← Complex.cpow_add _ _ nz, one_div]
  have e : (1 + t * Complex.I : ℂ) + conj (1 + t * Complex.I : ℂ) = 2 := by
    simp only [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [e, show (2 : ℂ) = ((2 : ℕ) : ℂ) from by norm_num, Complex.cpow_natCast]
  exact mul_inv_cancel₀ (pow_ne_zero _ nz)

theorem main : H1 → H2 → type_of% @Erdos967.erdos_967.variants.two_three_five := by
  intro hfree eliminate t
  by_cases ht : t = 0
  · subst t
    norm_num [summand, Complex.cpow_one]
  have h2 := paired t (by decide : (2 : ℕ) ≠ 0)
  have h3 := paired t (by decide : (3 : ℕ) ≠ 0)
  have h5 := paired t (by decide : (5 : ℕ) ≠ 0)
  intro h
  norm_num [Finset.sum_insert, Finset.sum_singleton] at h
  rcases hfree t ht with h23 | h25 | h35
  · obtain ⟨P, hn, hd, he⟩ :=
      eliminate _ _ _ 2 3 5 (by decide) (by decide) (by decide) h2 h3 h5 (by linear_combination h)
    exact hn (h23 P hd he)
  · obtain ⟨P, hn, hd, he⟩ :=
      eliminate _ _ _ 2 5 3 (by decide) (by decide) (by decide) h2 h5 h3 (by linear_combination h)
    exact hn (h25 P hd he)
  · obtain ⟨P, hn, hd, he⟩ :=
      eliminate _ _ _ 3 5 2 (by decide) (by decide) (by decide) h3 h5 h2 (by linear_combination h)
    exact hn (h35 P hd he)

end OMA.R_Erdos967_erdos_967_variants_two_three_five_R3
