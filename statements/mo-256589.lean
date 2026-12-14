import Mathlib

/-!
# Parabolic Subgroups: dimension of double coset $PwN$?

Source: https://mathoverflow.net/questions/256589
Credit: @pankajarm

What is stated: the asker's guess that G is the (disjoint) union of the double cosets P w N,
w in W, already fails for G = GL_3 over any field F, with A_0 the diagonal torus, W realised by
the permutation matrices and P the standard maximal parabolic of block type (2,1) with unipotent
radical N. Concretely there is an invertible 3x3 matrix g over F that lies in no set P w N.
Reading choices: P is the group of invertible matrices whose last row is (0, 0, *); N is the group
of matrices 1 + a E_02 + b E_12 (rows and columns indexed from 0); the Weyl group elements are
represented by the permutation matrices of Equiv.Perm (Fin 3). The guess is about all quasisplit
G and all fields, so one counterexample family refutes it.
Asks left out: the actual dimension formula for P w N in general.
How it is settled: refuted; g has last row (1, 1, 1), and every element of P w N has last row
a multiple of a row of an element of N, so one of its first two entries is 0.
-/

namespace OMA.S_mo_256589

/-- The standard maximal parabolic of block type (2,1) in GL_3. -/
def parabolic (F : Type*) [Field F] : Set (Matrix (Fin 3) (Fin 3) F) :=
  {p | p 2 0 = 0 ∧ p 2 1 = 0 ∧ IsUnit p.det}

/-- Its unipotent radical. -/
def unipRad (F : Type*) [Field F] : Set (Matrix (Fin 3) (Fin 3) F) :=
  {n | ∃ a b : F, n = 1 + Matrix.single 0 2 a + Matrix.single 1 2 b}

theorem main : ∀ (F : Type*) [Field F], ∃ g : Matrix (Fin 3) (Fin 3) F, IsUnit g.det ∧
    ∀ σ : Equiv.Perm (Fin 3), ∀ p ∈ parabolic F, ∀ n ∈ unipRad F,
      g ≠ p * σ.permMatrix F * n := by sorry

end OMA.S_mo_256589
