import Mathlib

/-!
# Weight polynomials under adjacent parity reflection

Chenliang Huang, Evgeny Mukhin, Benoît Vicedo and Charles Young,
*The solutions of gl(M|N) Bethe ansatz equation and rational pseudodifferential
operators*, Lemma 6.1, using equations (2.1) and (4.4).
https://arxiv.org/abs/1809.01279

Equal parities leave all weight polynomials unchanged. For opposite parities,
the adjacent polynomials swap. The new left entry is multiplied by the
squarefree part of the original product, and the new right entry is divided
by it. The division is expressed as a cross-multiplied polynomial identity.
-/

open scoped BigOperators
open Polynomial

namespace OMA.S_arxiv_1809_01279

def shift (p q : ℕ) : ℕ := if p + q = 0 then 0 else 1

noncomputable def weightPolynomial {n : ℕ} (z : Fin n → ℂ) (m : Fin n → ℕ) :
    ℂ[X] :=
  ∏ k, (X - C (z k)) ^ m k

def reflectedWeights {n d : ℕ} (s : Fin d → Bool) (i j : Fin d)
    (w : Fin d → Fin n → ℕ) (a : Fin d) (k : Fin n) : ℕ :=
  if s i = s j then w a k
  else if a = i then w j k + shift (w i k) (w j k)
  else if a = j then w i k - shift (w i k) (w j k)
  else w a k

theorem main :
    ∀ {n d : ℕ} (z : Fin n → ℂ), Function.Injective z →
    ∀ (s : Fin d → Bool) (i j : Fin d), j.val = i.val + 1 →
    ∀ (w : Fin d → Fin n → ℕ),
    (s i ≠ s j → ∀ k, w i k = 0 → w j k = 0) →
    let T := fun a => weightPolynomial z (w a)
    let T' := fun a => weightPolynomial z (reflectedWeights s i j w a)
    let π := weightPolynomial z (fun k => shift (w i k) (w j k))
    (s i = s j → T' = T) ∧
    (s i ≠ s j → T' i = T j * π ∧ T' j * π = T i ∧
      ∀ a, a ≠ i → a ≠ j → T' a = T a) := by
  sorry

end OMA.S_arxiv_1809_01279
