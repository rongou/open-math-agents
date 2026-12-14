import Mathlib

/-!
# On Symplectic Packing Problems in Higher Dimensions

Source: https://arxiv.org/abs/2312.13224
Credit: @myonlinecode1988

Conjecture A of K. Siegel and Y. Yao (Section 1.1), stated there as a conjecture of the authors:

  For n ≥ 3 and R_1, ..., R_k, R ∈ ℝ_{>0} for some k ∈ ℤ_{≥1}, there exists a symplectic
  embedding ⊔_{i=1}^k B^{2n}(R_i) ↪ int(B^{2n}(R)) if and only if the following hold:
  * (volume obstruction) R_1^n + ... + R_k^n < R^n,
  * (two ball obstruction) R_i + R_j < R for all 1 ≤ i < j ≤ k.

Conventions, as in the paper: B^{2n}(R) = {z ∈ ℂ^n : π Σ |z_i|^2 ≤ R} is the CLOSED ball of
area R, int denotes its interior, and ℂ^n carries the standard symplectic form
ω_std = Σ dx_i ∧ dy_i, i.e. ω(u, v) = Σ_i Im(conj(u_i) * v_i).

Formalization of a symplectic embedding of the disjoint union of the closed balls: for each
ball B_i an open neighbourhood U_i of B_i and a smooth (C^∞) map φ_i, injective on U_i, whose
derivative preserves ω_std at every point of U_i (a symplectic embedding of U_i, which is the
standard meaning of a smooth embedding of a compact domain), such that the images φ_i(B_i) lie
in int(B^{2n}(R)) and are pairwise disjoint. (Since the B_i are compact and the images are
disjoint compact subsets of an open set, the U_i can be shrunk so that the whole maps have
disjoint images inside int(B^{2n}(R)); so this is the usual notion.)
The family R_1, ..., R_k is indexed by Fin k with k ≥ 1.
-/

namespace OMA.S_arxiv_2312_13224

open Complex

/-- The standard symplectic form ω_std = Σ dx_i ∧ dy_i on ℂ^n, evaluated on two vectors. -/
noncomputable def omegaStd {n : ℕ} (u v : Fin n → ℂ) : ℝ :=
  ∑ i, ((starRingEnd ℂ) (u i) * v i).im

/-- The closed ball B^{2n}(R) of area R: π Σ |z_i|^2 ≤ R. -/
def closedBallArea (n : ℕ) (R : ℝ) : Set (Fin n → ℂ) :=
  {z | Real.pi * ∑ i, ‖z i‖ ^ 2 ≤ R}

/-- A symplectic embedding of a neighbourhood of `S` into `ℂ^n`: there is an open set `U ⊇ S`
on which `φ` is smooth, injective, and has derivative preserving `ω_std` everywhere. -/
def IsSymplecticEmbeddingOn {n : ℕ} (φ : (Fin n → ℂ) → (Fin n → ℂ))
    (S : Set (Fin n → ℂ)) : Prop :=
  ∃ U : Set (Fin n → ℂ), IsOpen U ∧ S ⊆ U ∧
    ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ U ∧ Set.InjOn φ U ∧
    ∀ z ∈ U, ∀ u v : Fin n → ℂ, omegaStd (fderiv ℝ φ z u) (fderiv ℝ φ z v) = omegaStd u v

/-- There is a symplectic embedding ⊔_{i} B^{2n}(r_i) ↪ int(B^{2n}(R)). -/
def BallPackingExists (n k : ℕ) (r : Fin k → ℝ) (R : ℝ) : Prop :=
  ∃ φ : Fin k → (Fin n → ℂ) → (Fin n → ℂ),
    (∀ i, IsSymplecticEmbeddingOn (φ i) (closedBallArea n (r i))) ∧
    (∀ i, φ i '' closedBallArea n (r i) ⊆ interior (closedBallArea n R)) ∧
    (∀ i j, i ≠ j → Disjoint (φ i '' closedBallArea n (r i)) (φ j '' closedBallArea n (r j)))

/-- Conjecture A (Siegel–Yao): for n ≥ 3 the ball packing problem in B^{2n}(R) is governed
exactly by the volume obstruction and Gromov's two ball obstruction. -/
theorem main :
    ∀ n : ℕ, 3 ≤ n → ∀ k : ℕ, 1 ≤ k → ∀ r : Fin k → ℝ, ∀ R : ℝ,
      (∀ i, 0 < r i) → 0 < R →
      (BallPackingExists n k r R ↔
        ((∑ i, r i ^ n) < R ^ n ∧ ∀ i j : Fin k, i < j → r i + r j < R)) := by
  sorry

end OMA.S_arxiv_2312_13224
