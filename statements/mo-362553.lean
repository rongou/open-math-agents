import Mathlib.Algebra.Group.End
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Linear action of `GL(n, ℤ)` on the `n`-torus `ℝ^n / ℤ^n`

Source: https://mathoverflow.net/questions/362553 (comment on the question clarifying the
semidirect product `GL_3(ℤ) ⋊ T^3`).
Credit: @yhay81

A comment on the question states that `T^3` is the group `ℝ^3 / ℤ^3` and that the action
of `GL_3(ℤ)` on `T^3` descends from the linear action of `GL_3(ℤ)` on `ℝ^3`. Here we state
this for any dimension `n : ℕ`: the linear action of `GL(n, ℤ)` on `ℝ^n` descends to a
group homomorphism `GL(n, ℤ) →* AddAut (ℝ^n / ℤ^n)` by continuous group automorphisms.

Not stated here: the main question's computation of the mapping class groups of
`T^2 × [0, 1]` and `T^2 × S^1` (Waldhausen's theorem and Ivanov's homotopy-type results for
diffeomorphism groups).
-/

namespace OMA.S_mo_362553

/-- The standard integer lattice `ℤ^n` inside `ℝ^n`. -/
def intLattice (n : ℕ) : AddSubgroup (Fin n → ℝ) where
  carrier := {x | ∀ i, ∃ k : ℤ, x i = k}
  add_mem' := by
    intro a b ha hb i
    obtain ⟨ka, hka⟩ := ha i
    obtain ⟨kb, hkb⟩ := hb i
    exact ⟨ka + kb, by simp [hka, hkb]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  neg_mem' := by
    intro a ha i
    obtain ⟨ka, hka⟩ := ha i
    exact ⟨-ka, by simp [hka]⟩

/-- The `n`-torus `ℝ^n / ℤ^n` as a quotient additive topological group. -/
abbrev Torus (n : ℕ) : Type := (Fin n → ℝ) ⧸ intLattice n

/-- The linear action of an integer matrix `A ∈ GL(n, ℤ)` on `ℝ^n`. -/
def linearAction {n : ℕ} (A : Matrix.GeneralLinearGroup (Fin n) ℤ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  (A.val.map (Int.cast : ℤ → ℝ)).mulVec x

theorem main : ∀ (n : ℕ),
    ∃ φ : Matrix.GeneralLinearGroup (Fin n) ℤ → (Torus n ≃+ Torus n),
      φ 1 = AddEquiv.refl (Torus n) ∧
      (∀ A B, φ (A * B) = (φ B).trans (φ A)) ∧
      (∀ A x, φ A (QuotientAddGroup.mk x) = QuotientAddGroup.mk (linearAction A x)) ∧
      (∀ A, Continuous (φ A)) := by
  sorry

end OMA.S_mo_362553
