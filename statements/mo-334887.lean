import Mathlib
/-! # Infinite fold tensor product of universal enveloping algebra
https://mathoverflow.net/questions/334887

We use the restricted unital product characterized by commuting families.
-/
namespace OMA.S_mo_334887
universe u
abbrev U (k L : Type u) [Field k] [LieRing L] [LieAlgebra k L] := UniversalEnvelopingAlgebra k L

def CommFamily {k A B : Type u} [Field k] [Ring A] [Semiring B] [Algebra k A] [Algebra k B]
    (f : ℕ → A →ₐ[k] B) : Prop := ∀ i j, i ≠ j → ∀ x y, Commute (f i x) (f j y)

def universal {k A T : Type u} [Field k] [Ring A] [Ring T] [Algebra k A] [Algebra k T]
    (f : ℕ → A →ₐ[k] T) : Prop := CommFamily f ∧ ∀ (B : Type u) [Semiring B] [Algebra k B]
    (g : ℕ → A →ₐ[k] B), CommFamily g → ∃! h : T →ₐ[k] B, ∀ i, h.comp (f i) = g i

noncomputable def piece {D k A T : Type u} [AddCommMonoid D] [Field k] [Ring A] [Ring T]
    [Algebra k A] [Algebra k T] (V : D → Submodule k A) (f : ℕ → A →ₐ[k] T) (d : D) : Submodule k T :=
  Submodule.span k {z | ∃ w : List (ℕ × Σ e, V e), (w.map (fun p => p.2.1)).sum = d ∧
    (w.map (fun p => f p.1 p.2.2.val)).prod = z}

theorem main : ∀ (k L D : Type u) [Field k] [LieRing L] [LieAlgebra k L] [AddCommMonoid D] [DecidableEq D]
    (V : D → Submodule k (U k L)) [GradedAlgebra V],
    ∃ (T : Type u) (_ : Ring T) (_ : Algebra k T) (f : ℕ → U k L →ₐ[k] T),
      universal f ∧ Nonempty (GradedAlgebra (piece V f)) := by sorry
end OMA.S_mo_334887
