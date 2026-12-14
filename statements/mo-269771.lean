import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.NNReal.Defs
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Topology.Instances.Matrix

/-!
# Hilbert spaces over the semi-field $\mathbb R_+$

Source: https://mathoverflow.net/questions/269771 (asked by André Henriques)
Credit: @raineyjanella22-jpg

The source's final definition: a *Hilbert space over $\mathbb R_+$* is a complex Hilbert space $H$
together with self-dual cones $P_n \subset H \otimes M_n(\mathbb C)$, one for every $n \in \mathbb N$,
such that for every completely positive map $f : M_n(\mathbb C) \to M_m(\mathbb C)$ the map
$\mathrm{id}_H \otimes f$ sends $P_n$ to $P_m$. A cone $P$ is self-dual when
$P = \{\xi \mid \langle \xi, \eta \rangle \in \mathbb R_+ \ \forall \eta \in P\}$.

The precise open question is the author's added paragraph: for $(H, (P_n))$ and $(K, (Q_n))$, let
$R_n \subset H \otimes K \otimes M_n(\mathbb C)$ be the closed $\mathbb R_+$-linear span of the vectors
$(1_{H \otimes K} \otimes f)(\xi \otimes \eta)$ for $\xi \in P_m$, $\eta \in Q_l$ and
$f : M_{ml}(\mathbb C) \to M_n(\mathbb C)$ completely positive. The author writes that he does not
know how to prove that the cones $R_n$ are self-dual and would love to see a proof. `main` states
that every $R_n$ is self-dual. (The earlier informal question, whether some reasonable tensor
product exists, is not a precise statement; this candidate is the author's concrete proposal.)

Encoding choices (none of them changes the question):
* $E \otimes M_n(\mathbb C)$ is realised as `Matrix (Fin n) (Fin n) E`, the vector
  $\sum_{a,b} \xi_{ab} \otimes e_{ab}$ being the matrix $(\xi_{ab})$, with inner product
  $\sum_{a,b} \langle \xi_{ab}, \eta_{ab} \rangle$: the Hilbert tensor product with the
  Hilbert-Schmidt inner product $\langle x, y \rangle = \mathrm{tr}(x^* y)$ on $M_n(\mathbb C)$.
  Rescaling it (normalised trace) does not change which cones are self-dual.
* $z \in \mathbb R_+$ means `z.im = 0 ∧ 0 ≤ z.re`. This is invariant under conjugation, so it does
  not matter in which argument the inner product is linear.
* $f$ is completely positive when $\mathrm{id}_{M_k} \otimes f$ is positive for every $k$, with
  $M_k(M_n(\mathbb C))$ realised as block matrices indexed by `Fin k × Fin n` and positivity
  meaning `Matrix.PosSemidef`.
* $\mathrm{id}_E \otimes f$ sends $(\xi_{ab})$ to the matrix with entries
  $\sum_{a,b} f(e_{ab})_{cd} \, \xi_{ab}$.
* The Hilbert tensor product $H \mathbin{\hat\otimes} K$ is not constructed. Instead `main` holds for
  every complex Hilbert space $L$ with a bilinear map $\tau : H \times K \to L$ such that
  $\langle \tau(h,k), \tau(h',k') \rangle = \langle h, h' \rangle \langle k, k' \rangle$ and the span of
  the image of $\tau$ is dense. Such a pair always exists, and $h \otimes k \mapsto \tau(h,k)$ extends
  to a unitary $H \mathbin{\hat\otimes} K \cong L$. Applied entrywise, that unitary commutes with every
  $\mathrm{id} \otimes f$ and preserves inner products, so it carries the cones $R_n$ onto each other.
* $M_m(\mathbb C) \otimes M_l(\mathbb C) \cong M_{ml}(\mathbb C)$ by the Kronecker identification
  $e_{ab} \otimes e_{cd} \mapsto e_{(a,c),(b,d)}$, reindexed along `finProdFinEquiv`. Any other
  identification differs by a permutation automorphism of $M_{ml}(\mathbb C)$. That automorphism and
  its inverse are completely positive, so $R_n$ does not depend on the choice.
* The closed $\mathbb R_+$-linear span is the closure of `Submodule.span ℝ≥0` (finite combinations with
  nonnegative coefficients). The topology on a finite matrix space over $L$ is the norm topology.
* `n` ranges over all of `ℕ`. For `n = 0` the space is zero and its only self-dual cone is `{0}`, so
  this adds no condition.
-/

namespace OMA.S_mo_269771

open scoped ComplexOrder NNReal

/-- `z ∈ ℝ_+`: the complex number `z` is real and nonnegative. -/
def IsNonnegReal (z : ℂ) : Prop := z.im = 0 ∧ 0 ≤ z.re

section Matrices

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The inner product of `E ⊗ M_n(ℂ)`, realised as `n × n` matrices with entries in `E`
(Hilbert-Schmidt inner product on `M_n(ℂ)`). -/
def matInner {n : ℕ} (ξ η : Matrix (Fin n) (Fin n) E) : ℂ :=
  ∑ a, ∑ b, inner ℂ (ξ a b) (η a b)

/-- A self-dual cone `C ⊆ E ⊗ M_n(ℂ)`: `C = {ξ | ∀ η ∈ C, ⟨ξ, η⟩ ∈ ℝ_+}`. -/
def IsSelfDual {n : ℕ} (C : Set (Matrix (Fin n) (Fin n) E)) : Prop :=
  C = {ξ | ∀ η ∈ C, IsNonnegReal (matInner ξ η)}

/-- The map `id_E ⊗ f : E ⊗ M_n(ℂ) → E ⊗ M_m(ℂ)`. -/
def ampl {n m : ℕ} (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ)
    (ξ : Matrix (Fin n) (Fin n) E) : Matrix (Fin m) (Fin m) E :=
  Matrix.of fun c d => ∑ a, ∑ b, f (Matrix.single a b 1) c d • ξ a b

end Matrices

/-- `f : M_n(ℂ) → M_m(ℂ)` is completely positive: for every `k`, the map `id_{M_k} ⊗ f`
sends positive semidefinite block matrices in `M_k(M_n(ℂ))` to positive semidefinite ones. -/
def IsCompletelyPositive {n m : ℕ}
    (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ) : Prop :=
  ∀ (k : ℕ) (X : Matrix (Fin k × Fin n) (Fin k × Fin n) ℂ), X.PosSemidef →
    (Matrix.of fun p q : Fin k × Fin m =>
      f (Matrix.of fun a b => X (p.1, a) (q.1, b)) p.2 q.2).PosSemidef

/-- A Hilbert space over `ℝ_+` (the source's final definition): self-dual cones
`P_n ⊆ H ⊗ M_n(ℂ)` for all `n`, with `id_H ⊗ f` mapping `P_n` into `P_m` for every completely
positive `f : M_n(ℂ) → M_m(ℂ)`. -/
structure HilbertSpaceOverRPlus (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] where
  /-- The cone `P_n ⊆ H ⊗ M_n(ℂ)`. -/
  cone : (n : ℕ) → Set (Matrix (Fin n) (Fin n) H)
  isSelfDual : ∀ n, IsSelfDual (cone n)
  mapsTo : ∀ (n m : ℕ) (f : Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin m) (Fin m) ℂ),
    IsCompletelyPositive f → Set.MapsTo (ampl f) (cone n) (cone m)

section Tensor

variable {H K L : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [NormedAddCommGroup L] [InnerProductSpace ℂ L]

/-- `τ (h, k)` plays the role of `h ⊗ k`: `L` is (unitarily) the Hilbert tensor product `H ⊗̂ K`. -/
structure IsHilbertTensorProduct (τ : H →ₗ[ℂ] K →ₗ[ℂ] L) : Prop where
  inner_tmul : ∀ (h h' : H) (k k' : K),
    inner ℂ (τ h k) (τ h' k') = inner ℂ h h' * inner ℂ k k'
  dense_span : Dense (Submodule.span ℂ (Set.range fun p : H × K => τ p.1 p.2) : Set L)

/-- `ξ ⊗ η ∈ (H ⊗ K) ⊗ M_{ml}(ℂ)` for `ξ ∈ H ⊗ M_m(ℂ)` and `η ∈ K ⊗ M_l(ℂ)`, using
`M_m(ℂ) ⊗ M_l(ℂ) ≅ M_{ml}(ℂ)` (Kronecker, reindexed by `finProdFinEquiv`). -/
def tmulMat (τ : H →ₗ[ℂ] K →ₗ[ℂ] L) {m l : ℕ} (ξ : Matrix (Fin m) (Fin m) H)
    (η : Matrix (Fin l) (Fin l) K) : Matrix (Fin (m * l)) (Fin (m * l)) L :=
  Matrix.of fun p q =>
    τ (ξ (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm q).1)
      (η (finProdFinEquiv.symm p).2 (finProdFinEquiv.symm q).2)

/-- The candidate cone `R_n ⊆ (H ⊗ K) ⊗ M_n(ℂ)`: the closed `ℝ_+`-linear span of the vectors
`(1 ⊗ f)(ξ ⊗ η)` with `ξ ∈ P_m`, `η ∈ Q_l` and `f : M_{ml}(ℂ) → M_n(ℂ)` completely positive. -/
def tensorCone (P : HilbertSpaceOverRPlus H) (Q : HilbertSpaceOverRPlus K)
    (τ : H →ₗ[ℂ] K →ₗ[ℂ] L) (n : ℕ) : Set (Matrix (Fin n) (Fin n) L) :=
  closure (Submodule.span ℝ≥0
    {x | ∃ (m l : ℕ) (ξ : Matrix (Fin m) (Fin m) H) (η : Matrix (Fin l) (Fin l) K)
      (f : Matrix (Fin (m * l)) (Fin (m * l)) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
      ξ ∈ P.cone m ∧ η ∈ Q.cone l ∧ IsCompletelyPositive f ∧ x = ampl f (tmulMat τ ξ η)} :
    Set (Matrix (Fin n) (Fin n) L))

end Tensor

universe u v w

/-- The author's candidate tensor product works: for Hilbert spaces `(H, P)` and `(K, Q)` over
`ℝ_+`, every cone `R_n ⊆ (H ⊗̂ K) ⊗ M_n(ℂ)` is self-dual. -/
theorem main :
    ∀ (H : Type u) (K : Type v) (L : Type w)
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
      (P : HilbertSpaceOverRPlus H) (Q : HilbertSpaceOverRPlus K) (τ : H →ₗ[ℂ] K →ₗ[ℂ] L),
      IsHilbertTensorProduct τ → ∀ n : ℕ, IsSelfDual (tensorCone P Q τ n) := by
  sorry

end OMA.S_mo_269771
