import Mathlib.Order.PiLex
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Tactic.Linarith

/-!
# Permutation-invariant normal forms for finite vector configurations
Source: https://mathoverflow.net/questions/204074
Credit: @ruben-deev

The input consists of n vectors in real dimension d, based at the origin.
For proper = true use rotations only; for proper = false allow reflections,
as in the Gram matrix convention discussed in the source. Vector indices
are permuted simultaneously. The output is a real configuration in the
same orbit, with vector coordinates read in vector-major lexicographic order.
-/
namespace OMA.S_mo_204074
open Matrix

abbrev Config (n d : ℕ) := Fin n → Fin d → ℝ

def Admissible {d : ℕ} (proper : Bool) (Q : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Q ∈ Matrix.orthogonalGroup (Fin d) ℝ ∧ (proper = true → Q.det = 1)

def Equivalent {n d : ℕ} (proper : Bool) (A B : Config n d) : Prop :=
  ∃ (Q : Matrix (Fin d) (Fin d) ℝ) (p : Equiv.Perm (Fin n)),
    Admissible proper Q ∧ ∀ i, B i = Q *ᵥ A (p i)

def coordinates {n d : ℕ} (A : Config n d) (k : Fin (n*d)) : ℝ :=
  A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def Earlier {n d : ℕ} (A B : Config n d) : Prop :=
  toLex (coordinates A) < toLex (coordinates B)

theorem main : ∀ (n d : ℕ) (proper : Bool),
    ∃ N : Config n d → Config n d,
      (∀ A, Equivalent proper A (N A)) ∧
      (∀ A B, Equivalent proper A B → ¬ Earlier B (N A)) ∧
      (∀ A B, N A = N B ↔ Equivalent proper A B) ∧
      (∀ A, N (N A) = N A) := by
  sorry

end OMA.S_mo_204074
