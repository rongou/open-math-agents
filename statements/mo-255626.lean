import Mathlib.CategoryTheory.Triangulated.Pretriangulated
import Mathlib.Data.Set.Finite.Basic
import Mathlib.RingTheory.Finiteness.Defs

/-! # Homological obstruction to finiteness of Eilenberg–MacLane spectra
Source: https://mathoverflow.net/questions/255626

The question asks whether an Eilenberg–MacLane spectrum `HA` (for a nontrivial
finite abelian group `A`) can be built as a finite colimit from the sphere
spectrum `S⁰`. As explained in the comments, the answer is no: every finite
spectrum (in the closure of `S⁰` under shifts, isomorphisms, and cofibers /
distinguished triangles) has finite-dimensional total mod-`p` homology
`∑_n dim H_n(X; 𝔽_p) < ∞` (by Mayer–Vietoris / the long exact sequence in
homology), whereas `H_*(HA; 𝔽_p)` is infinite-dimensional.

We formalize this homological obstruction in any pretriangulated category `C`
equipped with a graded `k`-linear homological functor `H : GradedHomology C k`
(with `k` a field, e.g. `𝔽_p`): defining `FiniteClosure S` inductively as the
smallest class containing `0` and `S` and closed under shifts, isomorphisms,
and cofibers of distinguished triangles, we prove that if `S` has finite total
homology (`Set.Finite { n : ℤ | Nontrivial (H.obj S n) }` and each `H.obj S n`
is finite-dimensional), then so does every `X` in `FiniteClosure S`; hence no
object `E` with infinite total homology (such as `HA`) lies in `FiniteClosure S`.

Credit: @yhay81
-/

namespace OMA.S_mo_255626

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

/-- A graded `k`-linear homological functor on a pretriangulated category `C`,
sending distinguished triangles to exact sequences in homology and shifts to
degree shifts. -/
structure GradedHomology (C k : Type) [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Field k] where
  obj : C → ℤ → Type
  addCommGroup : ∀ X n, AddCommGroup (obj X n)
  module : ∀ X n, @Module k (obj X n) _ (addCommGroup X n).toAddCommMonoid
  zero_subsingleton : ∀ n, Subsingleton (obj 0 n)
  iso_equiv : ∀ {X Y : C}, (X ≅ Y) → ∀ n : ℤ,
    letI := addCommGroup X n
    letI := addCommGroup Y n
    letI := module X n
    letI := module Y n
    obj X n ≃ₗ[k] obj Y n
  shift_equiv : ∀ (X : C) (m n : ℤ),
    letI := addCommGroup (X⟦m⟧) n
    letI := addCommGroup X (n - m)
    letI := module (X⟦m⟧) n
    letI := module X (n - m)
    obj (X⟦m⟧) n ≃ₗ[k] obj X (n - m)
  triangle_exact : ∀ (T : Triangle C), T ∈ distTriang C → ∀ n : ℤ,
    letI := addCommGroup T.obj₂ n
    letI := addCommGroup T.obj₃ n
    letI := addCommGroup T.obj₁ (n - 1)
    letI := module T.obj₂ n
    letI := module T.obj₃ n
    letI := module T.obj₁ (n - 1)
    ∃ (f : obj T.obj₂ n →ₗ[k] obj T.obj₃ n) (g : obj T.obj₃ n →ₗ[k] obj T.obj₁ (n - 1)),
      LinearMap.ker g = LinearMap.range f

/-- The finite-colimit (triangulated) closure of a generator `S : C` under `0`,
shifts, isomorphisms, and cofibers of distinguished triangles. -/
inductive FiniteClosure {C : Type} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (S : C) : C → Prop
  | zero : FiniteClosure S 0
  | gen : FiniteClosure S S
  | iso {X Y : C} : Nonempty (X ≅ Y) → FiniteClosure S X → FiniteClosure S Y
  | shift {X : C} (m : ℤ) : FiniteClosure S X → FiniteClosure S (X⟦m⟧)
  | cofiber (T : Triangle C) : T ∈ distTriang C →
      FiniteClosure S T.obj₁ → FiniteClosure S T.obj₂ → FiniteClosure S T.obj₃

/-- Finite-dimensional total graded homology: finitely many nonzero degrees, each
finite-dimensional over `k`. -/
def HasFiniteTotalHomology {C k : Type} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Field k]
    (H : GradedHomology C k) (X : C) : Prop :=
  Set.Finite { n : ℤ | Nontrivial (H.obj X n) } ∧
    ∀ n : ℤ,
      letI := H.addCommGroup X n
      letI := H.module X n
      Module.Finite k (H.obj X n)

theorem main :
    ∀ (C k : Type) [Category C] [HasZeroObject C] [HasShift C ℤ]
      [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Field k]
      (H : GradedHomology C k) (S E : C),
      HasFiniteTotalHomology H S →
      ¬ HasFiniteTotalHomology H E →
      ¬ FiniteClosure S E := by
  sorry

end OMA.S_mo_255626
