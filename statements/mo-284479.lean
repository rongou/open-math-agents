import Mathlib

/-!
# Generalizing a theorem of Kostant to arbitrary parabolics (proper non-Borel parabolics in type A)

Source: https://mathoverflow.net/questions/284479 (Andy Sanders, 26 October 2017)
Credit: @sobrien032

> Is there a generalization of this theorem to parabolic subgroups/subalgebras other than the Borel?
> If there is not a generalization, is it because no such result can be true?

Scope: narrower than the question. main states the pointwise bijectivity required by the direct product-slice analogue for all proper non-Borel parabolics in adjoint type A, with the domain from the asker's comments. Other Lie types and other forms of generalization are outside this statement.

`main` states that each such `P` admits a complex affine subspace `S ⊆ V` making conjugation from `P × S` onto `V` bijective on complex points.
An isomorphism of varieties must induce this bijection, so the formulation tests
the direct analogue in this family. The query about literature is omitted because
it does not assert a mathematical proposition. The domain and the product map come
from the comments and the Borel example, respectively.

Conventions:
* The ambient Lie algebra is the trace-zero complex matrices, with adjoint group
  `PGL` as in the center-free reading of the Borel example. The negative roots in
  that example are indexed by the simple roots, as specified in the question.
  Each flag parabolic is conjugate to the upper block triangular parabolic of its ordered block sizes.
  At least two blocks are required for a proper parabolic, and at least one block
  of size greater than one is required to exclude the Borel. Every block size is positive.
* Following Sanders's final clarification, `V` is the sum of the parabolic Lie
  algebra and the unique Zariski-open orbit of the block diagonal Levi in degree
  minus one. Degree minus one consists of the first block subdiagonal. In
  `chainRepresentative`, each adjacent map sends the basis vector at a given position
  to the vector at the same position in the next block if it exists, and to zero
  otherwise. Every consecutive composite has rank equal to the least block size
  it crosses, including both endpoint blocks. These are the maximal possible ranks.
  The locus attaining them is open, and the ranks of consecutive composites
  determine the interval decomposition of a chain of vector spaces, hence the orbit.
  The use of block diagonal GL representatives gives the same orbit as the Levi
  in PGL, since scalars act trivially.
* `Set.BijOn` expresses that conjugation maps every point of the product into `V`,
  is injective there, and reaches every point of `V`.
-/

namespace OMA.S_mo_284479

open scoped MatrixGroups

/-- A basis index records its block and its position within that block. -/
abbrev BlockIndex {k : ℕ} (d : Fin k → ℕ) := (b : Fin k) × Fin (d b)

abbrev BlockMatrix {k : ℕ} (d : Fin k → ℕ) := Matrix (BlockIndex d) (BlockIndex d) ℂ

/-- Block upper triangularity for the flag of initial block sums. -/
def UpperBlocks {k : ℕ} {d : Fin k → ℕ} (x : BlockMatrix d) : Prop :=
  ∀ i j : BlockIndex d, j.1 < i.1 → x i j = 0

/-- The points of the parabolic in the adjoint group. -/
def ParabolicPoints {k : ℕ} (d : Fin k → ℕ) : Set (PGL(BlockIndex d, ℂ)) :=
  {g | ∃ a : GL (BlockIndex d) ℂ, Matrix.ProjGenLinGroup.mk a = g ∧
    UpperBlocks (d := d) a.val}

/-- Matrix conjugation using an invertible representative. -/
def matrixConjugation {k : ℕ} {d : Fin k → ℕ}
    (a : GL (BlockIndex d) ℂ) (x : BlockMatrix d) : BlockMatrix d :=
  a.val * x * a⁻¹.val

/-- Conjugation in the adjoint group is independent of the matrix representative. -/
def adjoint {k : ℕ} {d : Fin k → ℕ}
    (g : PGL(BlockIndex d, ℂ)) (x : BlockMatrix d) : BlockMatrix d :=
  Quotient.lift (fun a : GL (BlockIndex d) ℂ => matrixConjugation a x) (fun a b hab => by
    have h : Matrix.ProjGenLinGroup.mk a = Matrix.ProjGenLinGroup.mk b := Quotient.sound hab
    obtain ⟨u, hu⟩ := Matrix.ProjGenLinGroup.mk_eq_mk_iff.mp h
    let s := Matrix.GeneralLinearGroup.scalar (BlockIndex d) u
    change a * s = b at hu
    rw [← hu]
    have hs : s.val * x = x * s.val := by
      exact Matrix.scalar_comm (u : ℂ) (fun z => mul_comm (u : ℂ) z) x
    simp only [matrixConjugation, mul_inv_rev, Units.val_mul, mul_assoc]
    rw [← mul_assoc s.val x, hs, mul_assoc, ← mul_assoc s.val (s⁻¹).val,
      Units.mul_inv, one_mul]) g

/-- Degree minus one matrix with the largest possible ranks of consecutive composites. -/
def chainRepresentative {k : ℕ} (d : Fin k → ℕ) : BlockMatrix d :=
  Matrix.of fun i j =>
    if j.1.val + 1 = i.1.val ∧ i.2.val = j.2.val then 1 else 0

/-- The domain from the question's comments, using the open Levi orbit in degree minus one. -/
def Domain {k : ℕ} (d : Fin k → ℕ) : Set (BlockMatrix d) :=
  {x | ∃ p : BlockMatrix d, p.trace = 0 ∧ UpperBlocks p ∧
    ∃ a : GL (BlockIndex d) ℂ, (∀ i j : BlockIndex d, i.1 ≠ j.1 → a.val i j = 0) ∧
      x = p + matrixConjugation a (chainRepresentative d)}

/-- The affirmative direct product-slice claim on complex points for proper non-Borel type A parabolics. -/
theorem main : ∀ (k : ℕ) (d : Fin k → ℕ), 2 ≤ k → (∀ b, 0 < d b) →
    (∃ b, 2 ≤ d b) →
    ∃ S : AffineSubspace ℂ (BlockMatrix d), (S : Set (BlockMatrix d)) ⊆ Domain d ∧
      Set.BijOn (fun q : PGL(BlockIndex d, ℂ) × BlockMatrix d => adjoint q.1 q.2)
        (ParabolicPoints d ×ˢ (S : Set (BlockMatrix d))) (Domain d) := by
  sorry

end OMA.S_mo_284479
