import Mathlib

/-! # Maximal elementary abelian p-subgroups of finite groups of Lie type
Source: https://mathoverflow.net/questions/220233

In a faithful matrix realization over the finite field `F`, rational points are
obtained by comapping along entrywise inclusion into `k`. A closed subgroup
of GL defined over `F` is described by polynomial equations over `F` inside GL.
In fact neither simplicity, maximality, nor the exponent condition is needed.
-/
namespace OMA.S_mo_220233
open Matrix

theorem main : ∀ {F k n : Type*} [Field F] [Finite F] [Field k] [IsAlgClosed k]
    [Fintype n] [DecidableEq n] (ι : F →+* k) (G : Subgroup (GL n k))
    (A : Subgroup (GL n F)), A ≤ G.comap (GeneralLinearGroup.map ι) →
    (∀ x ∈ A, ∀ y ∈ A, Commute x y) →
    ∃ H : Subgroup (GL n k), H ≤ G ∧ (∀ x ∈ H, ∀ y ∈ H, Commute x y) ∧
      H.comap (GeneralLinearGroup.map ι) = A ∧
      ∃ E : Set (MvPolynomial (n × n) F), ∀ x : GL n k,
        x ∈ H ↔ ∀ P ∈ E, MvPolynomial.eval₂ ι
          (fun ij : n × n => (x : Matrix n n k) ij.1 ij.2) P = 0 := by sorry
end OMA.S_mo_220233
