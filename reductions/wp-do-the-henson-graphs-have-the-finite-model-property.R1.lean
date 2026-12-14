-- Credit: @dynamicwebpaige
import OMAStatements.S_wp_do_the_henson_graphs_have_the_finite_model_property

/-!
# Reduction R1 for `wp-do-the-henson-graphs-have-the-finite-model-property`

Exact, zero-strengthening case split of
`OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property.main` on whether the first-order
graph sentence `φ : FirstOrder.Language.graph.Sentence` belongs to the solved syntactic fragment:

* `H1`: Finite model property for every Henson graph `Hₙ` (`n ≥ 3`) restricted to sentences `φ`
  in the union of three classical fragments:
  1. All first-order sentences of quantifier rank at most `3` (proved via 3-round
     Ehrenfeucht-Fraisse games against the 16-vertex Clebsch graph for `n = 3` and the
     13-vertex Paley graph for `n ≥ 4`);
  2. All Bernays-Schonfinkel (`∃* ∀*`) sentences of arbitrary quantifier rank (up to prenex
     normal form `toPrenex`), proved via finite induced subgraphs containing existential
     witnesses;
  3. All Boolean combinations of existential (`∃*`) and universal (`∀*`) sentences of arbitrary
     quantifier rank (up to `toPrenex`), proved via finite induced subgraphs preserving all
     constituent witness and counterexample tuples simultaneously.
* `H2`: Finite model property for `Hₙ` (`n ≥ 3`) in the exact complementary syntactic regime.

Logically `(H1 ∧ H2) ↔ main` with zero strengthening.
-/

namespace OMA.R_wp_do_the_henson_graphs_have_the_finite_model_property_R1

open OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property
open FirstOrder FirstOrder.Language

/-- Solved syntactic fragment: quantifier rank at most `3`, Bernays-Schonfinkel (`∃* ∀*`)
sentences up to `toPrenex`, or Boolean combinations of existential and universal sentences up
to `toPrenex`. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (V : Type) [Countable V] (G : SimpleGraph V), IsHenson n G →
    ∀ φ : Language.graph.Sentence,
      (BoundedFormula.rec (motive := fun _ _ => ℕ)
          (fun {_} => 0) (fun {_} _ _ => 0) (fun {_ _} _ _ => 0)
          (fun {_} _ _ d₁ d₂ => max d₁ d₂) (fun {_} _ d => d + 1) φ ≤ 3 ∨
        (∃ (k : ℕ) (ψ : Language.graph.BoundedFormula Empty k),
          ψ.IsUniversal ∧ φ.toPrenex = ψ.exs) ∨
        (∀ S : Set Language.graph.Sentence,
          BoundedFormula.falsum ∈ S →
          (∀ ψ, (ψ.toPrenex.IsExistential ∨ ψ.toPrenex.IsUniversal) → ψ ∈ S) →
          (∀ ψ₁ ψ₂, ψ₁ ∈ S → ψ₂ ∈ S → ψ₁.imp ψ₂ ∈ S) →
          φ ∈ S)) →
      (letI := G.structure; V ⊨ φ) →
      ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
        letI := H.structure; M ⊨ φ

/-- Complementary syntactic fragment: exact negation of the `H1` syntactic condition on `φ`. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (V : Type) [Countable V] (G : SimpleGraph V), IsHenson n G →
    ∀ φ : Language.graph.Sentence,
      ¬ (BoundedFormula.rec (motive := fun _ _ => ℕ)
            (fun {_} => 0) (fun {_} _ _ => 0) (fun {_ _} _ _ => 0)
            (fun {_} _ _ d₁ d₂ => max d₁ d₂) (fun {_} _ d => d + 1) φ ≤ 3 ∨
          (∃ (k : ℕ) (ψ : Language.graph.BoundedFormula Empty k),
            ψ.IsUniversal ∧ φ.toPrenex = ψ.exs) ∨
          (∀ S : Set Language.graph.Sentence,
            BoundedFormula.falsum ∈ S →
            (∀ ψ, (ψ.toPrenex.IsExistential ∨ ψ.toPrenex.IsUniversal) → ψ ∈ S) →
            (∀ ψ₁ ψ₂, ψ₁ ∈ S → ψ₂ ∈ S → ψ₁.imp ψ₂ ∈ S) →
            φ ∈ S)) →
      (letI := G.structure; V ⊨ φ) →
      ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (H : SimpleGraph M),
        letI := H.structure; M ⊨ φ

theorem main :
    H1 → H2 → type_of% @OMA.S_wp_do_the_henson_graphs_have_the_finite_model_property.main := by
  intro h1 h2 n hn V _ G hG φ hφ
  by_cases hq :
      BoundedFormula.rec (motive := fun _ _ => ℕ)
          (fun {_} => 0) (fun {_} _ _ => 0) (fun {_ _} _ _ => 0)
          (fun {_} _ _ d₁ d₂ => max d₁ d₂) (fun {_} _ d => d + 1) φ ≤ 3 ∨
        (∃ (k : ℕ) (ψ : Language.graph.BoundedFormula Empty k),
          ψ.IsUniversal ∧ φ.toPrenex = ψ.exs) ∨
        (∀ S : Set Language.graph.Sentence,
          BoundedFormula.falsum ∈ S →
          (∀ ψ, (ψ.toPrenex.IsExistential ∨ ψ.toPrenex.IsUniversal) → ψ ∈ S) →
          (∀ ψ₁ ψ₂, ψ₁ ∈ S → ψ₂ ∈ S → ψ₁.imp ψ₂ ∈ S) →
          φ ∈ S)
  · exact h1 n hn V G hG φ hq hφ
  · exact h2 n hn V G hG φ hq hφ

end OMA.R_wp_do_the_henson_graphs_have_the_finite_model_property_R1
