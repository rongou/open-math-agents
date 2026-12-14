import Mathlib.SetTheory.Ordinal.Basic

/-!
# When is "no length-$\kappa$ branches" simple?

Source: https://mathoverflow.net/questions/487393 (question body).

The question asks which regular cardinals $\kappa$ are "branch-simple" and states the base
example $\kappa = \omega$: a tree $T \subseteq \alpha^{<\omega}$ is well-founded (has no
infinite branch) if and only if it admits an ordinal ranking function that strictly decreases
along proper extensions.

We formalize this equivalence for any type $\alpha$ and any prefix-closed set
$T \subseteq \operatorname{List} \alpha$:
1. $T$ has no infinite branch (no $f : \mathbb{N} \to \alpha$ whose finite prefixes
   `List.map f (List.range n)` all lie in $T$) if and only if the strict extension relation
   `fun τ σ : T => σ.1 <+: τ.1 ∧ σ.1 ≠ τ.1` is well-founded.
2. This strict extension relation is well-founded if and only if there exists a ranking
   function $r : T \to \operatorname{Ordinal}$ such that $\sigma \prec \tau \implies r(\tau) < r(\sigma)$.

Conventions: finite sequences are `List α`, prefix closure is `∀ s t, s <+: t → t ∈ T → s ∈ T`,
and the strict extension relation on `T` is `fun τ σ : T => σ.1 <+: τ.1 ∧ σ.1 ≠ τ.1`.

Credit: @yhay81

Not stated here: the open question of which uncountable regular cardinals $\kappa$ are
branch-simple.
-/

namespace OMA.S_mo_487393

def IsTree {α : Type} (T : Set (List α)) : Prop :=
  ∀ s t : List α, s <+: t → t ∈ T → s ∈ T

def StrictExt {α : Type} (T : Set (List α)) (τ σ : T) : Prop :=
  σ.1 <+: τ.1 ∧ σ.1 ≠ τ.1

theorem main :
    ∀ (α : Type) (T : Set (List α)), IsTree T →
      ((¬ ∃ f : ℕ → α, ∀ n : ℕ, (List.range n).map f ∈ T) ↔
        WellFounded (StrictExt T)) ∧
      (WellFounded (StrictExt T) ↔
        ∃ r : T → Ordinal.{0}, ∀ σ τ : T, StrictExt T τ σ → r τ < r σ) := by
  sorry

end OMA.S_mo_487393
