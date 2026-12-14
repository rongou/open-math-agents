import Mathlib.Data.Set.Finite.Basic

/-!
# Failure of `Hom(lim C_i, X) = colim Hom(C_i, X)` over a non-quasi-compact base

Source: https://mathoverflow.net/questions/231796

Credit: @yhay81

The question asks for an example where a projective system `{C_i}` of finite étale objects
over a non-Noetherian (in particular, non-quasi-compact) base `S` has limit `C = lim C_i`
such that the canonical map `colim Hom_S(C_i, X) → Hom_S(C, X)` fails to be bijective
for a finite étale `X → S`.

Following the counterexample over the non-quasi-compact discrete base `S = ℕ` (modelling
`∐_{n ∈ ℕ} Spec(k)` with trivial 2-sheeted cover `X = ℕ × Bool → ℕ`): for each finite
subset `J : Finset ℕ`, let `C J := {p : ℕ × Bool // p.1 ∉ J → p.2 = false}` over `ℕ`
(whose fiber over `n ∈ J` has size 2 and over `n ∉ J` has size 1), with transition maps
`π_{J', J} : C J' → C J` for `J ⊆ J'` sending `(n, b)` to `(n, if n ∈ J then b else false)`.
We prove that:
1. The projective limit `LimC` of `{C J}_{J : Finset ℕ}` over `ℕ` is canonically
   equivalent over `ℕ` to `X = ℕ × Bool` (so `id_X` yields a morphism `e : LimC → X` over `ℕ`).
2. There is NO `J : Finset ℕ` and NO map `f : C J → ℕ × Bool` over `ℕ` such that
   `f (proj J x) = e x` for all `x : LimC`; hence `colim_J Hom_ℕ(C J, X) → Hom_ℕ(LimC, X)`
   is not surjective.
-/

namespace OMA.S_mo_231796

/-- The object `C_J` over `ℕ`, with 2-element fibers over `J` and 1-element fibers outside `J`. -/
def C (J : Finset ℕ) : Type :=
  {p : ℕ × Bool // p.1 ∉ J → p.2 = false}

/-- The structure projection `C_J → ℕ`. -/
def baseProj (J : Finset ℕ) (x : C J) : ℕ :=
  x.1.1

/-- Transition map `C_{J'} → C_J` for `J ⊆ J'`, collapsing fibers outside `J` to `false`. -/
def transition {J J' : Finset ℕ} (_h : J ⊆ J') (x : C J') : C J :=
  ⟨(x.1.1, if x.1.1 ∈ J then x.1.2 else false), fun hn => by simp [hn]⟩

/-- The projective limit `lim_{J : Finset ℕ} C_J` as compatible families. -/
def LimC : Type :=
  {s : ∀ J : Finset ℕ, C J // ∀ {J J' : Finset ℕ} (h : J ⊆ J'), transition h (s J') = s J}

/-- The canonical projection `LimC → C_J`. -/
def limProj (J : Finset ℕ) (x : LimC) : C J :=
  x.1 J

theorem main :
    ∃ e : LimC ≃ ℕ × Bool,
      (∀ (J : Finset ℕ) (x : LimC), baseProj J (limProj J x) = (e x).1) ∧
      ¬ ∃ (J : Finset ℕ) (f : C J → ℕ × Bool),
        (∀ y : C J, (f y).1 = baseProj J y) ∧
        (∀ x : LimC, f (limProj J x) = e x) := by
  sorry

end OMA.S_mo_231796
