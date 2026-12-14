import Mathlib

/-!
# Topological Brauer group and sheaf of smooth functions

Source https://mathoverflow.net/questions/343536, asked by Moutand Mohammed.

For a smooth manifold, does extending scalars from the sheaf of smooth
complex-valued functions to the sheaf of continuous complex-valued functions
give an isomorphism of Brauer groups?

The opening sentence uses a smooth manifold. We use the usual finite-dimensional,
Hausdorff, second-countable smooth manifold without boundary. The sentence about
replacing the sheaf of functions specifies the change of regularity, with the
complex scalars taken from the opening sentence. We read the topological sheaf
there as the sheaf of continuous functions, as in David Roberts's comparison
of continuous and smooth bundles.

The opening sentence describes classes of Azumaya algebras. We present these
algebras by gluing positive-size matrix algebras on open sets, using the local
matrix description underlying the projective-bundle comment. The ranks may
vary across components. A size index `n` means rank `n + 1`. Each open cover
can be indexed by points by choosing
a trivializing neighborhood of each point. Evaluating the gluing maps on
each fixed vector or matrix tests their regularity in finite-dimensional
coordinates. Brauer equivalence is isomorphism
after tensoring each algebra with the endomorphism algebra of a positive-rank
vector bundle. The canonical comparison map preserves the tensor product, so
its bijectivity expresses the requested group isomorphism. On local matrix data
the map retains each gluing function with its continuous regularity.

As numerical controls, exact arithmetic on matrix units checked that swapping
the tensor factors identifies the two stabilizations on a point for ranks one
through three. For three rank-two charts with shear changes of basis, we also
checked the cocycle identity and compatibility of the stabilized comparison
with the changes of chart, at coordinates −2, 0 and 1/2.

Resolution https://mathoverflow.net/questions/343536#comment858842_343536
-/

namespace OMA.S_mo_343536

open TopologicalSpace
open scoped Manifold ContDiff Matrix.Norms.Elementwise

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Model d) X]

def Regular {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (smooth : Prop) (U : Opens X) (f : U → Y) : Prop :=
  Continuous f ∧ (smooth → ContMDiff (𝓘(ℝ, Model d)) (𝓘(ℝ, Y)) ∞ f)

structure LocalCocycle (smooth : Prop) (Fiber : ℕ → Type)
    [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
    (Iso : ℕ → ℕ → Type) [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)] where
  patch : X → Opens X
  mem_patch : ∀ i, i ∈ patch i
  sizeIndex : X → ℕ
  transition : ∀ i j, (patch i ⊓ patch j : Opens X) → Iso (sizeIndex i) (sizeIndex j)
  regular : ∀ i j v, Regular (d := d) smooth _ (fun p => transition i j p v)
  cocycle : ∀ (i j k x : X) (hi : x ∈ patch i) (hj : x ∈ patch j)
      (hk : x ∈ patch k) (v : Fiber (sizeIndex i)),
    transition j k ⟨x, hj, hk⟩ (transition i j ⟨x, hi, hj⟩ v) =
      transition i k ⟨x, hi, hk⟩ v

abbrev FiberVector (n : ℕ) := Fin (n + 1) → ℂ
abbrev FiberMatrix (n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ

abbrev VectorData (X : Type*) [TopologicalSpace X] {d : ℕ} [ChartedSpace (Model d) X]
    (smooth : Prop) :=
  LocalCocycle (d := d) (X := X) smooth FiberVector (fun m n => FiberVector m ≃ₗ[ℂ] FiberVector n)

abbrev AzumayaData (X : Type*) [TopologicalSpace X] {d : ℕ} [ChartedSpace (Model d) X]
    (smooth : Prop) :=
  LocalCocycle (d := d) (X := X) smooth FiberMatrix (fun m n => FiberMatrix m ≃ₐ[ℂ] FiberMatrix n)

def LocalCocycle.forget {smooth : Prop} {Fiber : ℕ → Type}
    [∀ n, NormedAddCommGroup (Fiber n)] [∀ n, NormedSpace ℝ (Fiber n)]
    {Iso : ℕ → ℕ → Type} [∀ m n, EquivLike (Iso m n) (Fiber m) (Fiber n)]
    (A : LocalCocycle (d := d) (X := X) smooth Fiber Iso) : LocalCocycle (d := d) (X := X) False Fiber Iso :=
  { A with regular := fun i j v => ⟨(A.regular i j v).1, False.elim⟩ }

noncomputable def endomorphismTransition {m n : ℕ} (e : FiberVector m ≃ₗ[ℂ] FiberVector n) :
    FiberMatrix m ≃ₐ[ℂ] FiberMatrix n :=
  Matrix.toLinAlgEquiv'.trans ((e.conjAlgEquiv ℂ).trans Matrix.toLinAlgEquiv'.symm)

abbrev ProductMatrix (m n : ℕ) :=
  Matrix (Fin (m + 1) × Fin (n + 1)) (Fin (m + 1) × Fin (n + 1)) ℂ

noncomputable def tensorTransition {m n p q : ℕ}
    (e : FiberMatrix m ≃ₐ[ℂ] FiberMatrix p) (f : FiberMatrix n ≃ₐ[ℂ] FiberMatrix q) :
    ProductMatrix m n ≃ₐ[ℂ] ProductMatrix p q :=
  (Matrix.kroneckerAlgEquiv (Fin (m + 1)) (Fin (n + 1)) ℂ).symm.trans
    ((Algebra.TensorProduct.congr e f).trans
      (Matrix.kroneckerAlgEquiv (Fin (p + 1)) (Fin (q + 1)) ℂ))

def BrauerEquivalent {smooth : Prop} (A B : AzumayaData X (d := d) smooth) : Prop :=
  ∃ E F : VectorData X (d := d) smooth,
    let U : X → Opens X := fun i => (A.patch i ⊓ E.patch i) ⊓ (B.patch i ⊓ F.patch i)
    ∃ e : ∀ i, U i → (ProductMatrix (A.sizeIndex i) (E.sizeIndex i) ≃ₐ[ℂ]
                       ProductMatrix (B.sizeIndex i) (F.sizeIndex i)),
      (∀ i v, Regular (d := d) smooth (U i) (fun p => e i p v)) ∧
      ∀ (i j x : X) (hi : x ∈ U i) (hj : x ∈ U j) (v : ProductMatrix (A.sizeIndex i) (E.sizeIndex i)),
        let a := A.transition i j ⟨x, hi.1.1, hj.1.1⟩
        let b := B.transition i j ⟨x, hi.2.1, hj.2.1⟩
        let g := endomorphismTransition (E.transition i j ⟨x, hi.1.2, hj.1.2⟩)
        let h := endomorphismTransition (F.transition i j ⟨x, hi.2.2, hj.2.2⟩)
        e j ⟨x, hj⟩ (tensorTransition a g v) = tensorTransition b h (e i ⟨x, hi⟩ v)

def BrauerGroup (X : Type*) [TopologicalSpace X] {d : ℕ} [ChartedSpace (Model d) X]
    (smooth : Prop) :=
  Quot (BrauerEquivalent (d := d) (X := X) (smooth := smooth))

noncomputable def extendScalars : BrauerGroup X (d := d) True → BrauerGroup X (d := d) False :=
  Quot.map LocalCocycle.forget (by
    intro A B h
    obtain ⟨E, F, e, hreg, hcompat⟩ := h
    exact ⟨E.forget, F.forget, e, fun i v => ⟨(hreg i v).1, False.elim⟩, hcompat⟩)

theorem main :
    ∀ (d : ℕ) (X : Type*) [TopologicalSpace X] [T2Space X]
      [SecondCountableTopology X] [ChartedSpace (Model d) X]
      [IsManifold (𝓘(ℝ, Model d)) ∞ X],
      Function.Bijective (extendScalars (d := d) (X := X)) := by
  sorry

end OMA.S_mo_343536
