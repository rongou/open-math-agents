import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Finsupp.Single
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.FinCases

/-!
# Statement of MathOverflow 252279: Quantum Schur-Weyl duality for quantum affine algebras of other types

We formalize the core algebraic and representation-theoretic content of quantum
Schur-Weyl duality in Type A and its structural contrast with orthogonal/symplectic
types (types B, C, D):
1. Construction of the Iwahori-Hecke algebra `HeckeAlg q m` as a `RingQuot` of
   `FreeAlgebra ℚ (Fin (m - 1))` by the quadratic, braid, and far-commutativity relations.
2. Construction of Jimbo's `R`-matrix operators `jimboCheckR q m n i` on the concrete
   tensor space `TensorSpace m n := (Fin m → Fin n) →₀ ℚ` and the induced `ℚ`-algebra
   representation `HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n)`.
3. Chari-Pressley Baxterization: `baxterR R u := u • R - (R - (q - q⁻¹) • 1)` satisfies
   the spectral Yang-Baxter equation for any Hecke representation `R₁, R₂`.
4. Concrete `U_q(sl_2)` commutant on `(Fin 2 → Fin 2) →₀ ℚ` (Type A) and the
   orthogonal contraction `orthoE` on `(Fin 2 → Fin 3) →₀ ℚ` (Type B₁/SO₃):
   `orthoE^2 = 3 • orthoE`, `orthoE` commutes with the `O_3`-invariant swap and
   is linearly independent from `{1, swap}`, explaining why types B, C, D require
   BMW/Brauer contraction generators beyond the Hecke algebra.
-/

namespace OMA.S_mo_252279

section HeckeAndTensor

/-- Defining relations of the Iwahori-Hecke algebra `H_q(S_m)` over `ℚ`. -/
inductive HeckeRel (q : ℚ) (m : ℕ) :
    FreeAlgebra ℚ (Fin (m - 1)) → FreeAlgebra ℚ (Fin (m - 1)) → Prop
  | quad (i : Fin (m - 1)) :
      HeckeRel q m
        (FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ i)
        ((q - q⁻¹) • FreeAlgebra.ι ℚ i + 1)
  | braid (i j : Fin (m - 1)) (hij : i.1 + 1 = j.1) :
      HeckeRel q m
        (FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ j * FreeAlgebra.ι ℚ i)
        (FreeAlgebra.ι ℚ j * FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ j)
  | comm (i j : Fin (m - 1)) (hij : i.1 + 1 < j.1) :
      HeckeRel q m
        (FreeAlgebra.ι ℚ i * FreeAlgebra.ι ℚ j)
        (FreeAlgebra.ι ℚ j * FreeAlgebra.ι ℚ i)

/-- The Iwahori-Hecke algebra `H_q(S_m)` over `ℚ`. -/
abbrev HeckeAlg (q : ℚ) (m : ℕ) : Type :=
  RingQuot (HeckeRel q m)

/-- Canonical generators `T_i` of `HeckeAlg q m`. -/
def heckeGen (q : ℚ) (m : ℕ) (i : Fin (m - 1)) : HeckeAlg q m :=
  RingQuot.mkAlgHom ℚ (HeckeRel q m) (FreeAlgebra.ι ℚ i)

/-- Concrete `m`-fold tensor power `(ℚ^n)^{⊗ m}` with basis `Fin m → Fin n`. -/
abbrev TensorSpace (m n : ℕ) : Type := (Fin m → Fin n) →₀ ℚ

/-- Swap coordinates `i` and `i + 1` in a multi-index `a : Fin m → Fin n`. -/
def swapIdx {m n : ℕ} (i : Fin (m - 1)) (a : Fin m → Fin n) : Fin m → Fin n :=
  a ∘ Equiv.swap ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩

/-- Jimbo's `R`-matrix operator `Ř_i` acting on slots `(i, i + 1)` of `TensorSpace m n`. -/
noncomputable def jimboCheckR (q : ℚ) (m n : ℕ) (i : Fin (m - 1)) :
    Module.End ℚ (TensorSpace m n) :=
  Finsupp.lsum ℚ fun a =>
    LinearMap.smulRight LinearMap.id
      (let i0 : Fin m := ⟨i.1, by omega⟩
       let i1 : Fin m := ⟨i.1 + 1, by omega⟩
       if a i0 = a i1 then
         Finsupp.single a q
       else if a i0 < a i1 then
         Finsupp.single (swapIdx i a) 1 + Finsupp.single a (q - q⁻¹)
       else
         Finsupp.single (swapIdx i a) 1)

/-- Baxterized spectral `R`-matrix `Ř(u) = u • R - (R - (q - q⁻¹) • 1)`. -/
def baxterR {A : Type} [Ring A] [Algebra ℚ A] (q : ℚ) (R : A) (u : ℚ) : A :=
  u • R - (R - (q - q⁻¹) • (1 : A))

end HeckeAndTensor

section TypeAConcreteAndTypeBContrast

/-- Two-element tuple `Fin 2 → α`. -/
def pair2 {α : Type} (x y : α) : Fin 2 → α
  | 0 => x
  | 1 => y

/-- Raising operator `E` action on `(ℚ^2)^{⊗ 2}` (`E` in `U_q(sl_2)`). -/
noncomputable def uqsl2DeltaE (q : ℚ) : Module.End ℚ (TensorSpace 2 2) :=
  Finsupp.lsum ℚ fun a =>
    LinearMap.smulRight LinearMap.id
      (let t0 := if a 0 = 1 then Finsupp.single (pair2 0 (a 1)) 1 else 0
       let t1 := if a 1 = 1 then Finsupp.single (pair2 (a 0) 0) (if a 0 = 0 then q else q⁻¹) else 0
       t0 + t1)

/-- Lowering operator `F` action on `(ℚ^2)^{⊗ 2}` (`F` in `U_q(sl_2)`). -/
noncomputable def uqsl2DeltaF (q : ℚ) : Module.End ℚ (TensorSpace 2 2) :=
  Finsupp.lsum ℚ fun a =>
    LinearMap.smulRight LinearMap.id
      (let t0 := if a 0 = 0 then Finsupp.single (pair2 1 (a 1)) (if a 1 = 0 then q⁻¹ else q) else 0
       let t1 := if a 1 = 0 then Finsupp.single (pair2 (a 0) 1) 1 else 0
       t0 + t1)

/-- Orthogonal contraction operator `E` on `(ℚ^3)^{⊗ 2}` for the bilinear form
`ω(e_i, e_j) = δ_{i, j}`: `E(e_i ⊗ e_j) = δ_{i, j} ∑_k e_k ⊗ e_k`. -/
noncomputable def orthoE : Module.End ℚ (TensorSpace 2 3) :=
  Finsupp.lsum ℚ fun a =>
    LinearMap.smulRight LinearMap.id
      (if a 0 = a 1 then
        Finsupp.single (pair2 (0 : Fin 3) 0) 1 + Finsupp.single (pair2 (1 : Fin 3) 1) 1 + Finsupp.single (pair2 (2 : Fin 3) 2) 1
      else 0)

/-- Swap operator `P` on `(ℚ^3)^{⊗ 2}`: `P(e_i ⊗ e_j) = e_j ⊗ e_i`. -/
noncomputable def swap3 : Module.End ℚ (TensorSpace 2 3) :=
  Finsupp.lsum ℚ fun a =>
    LinearMap.smulRight LinearMap.id (Finsupp.single (pair2 (a 1) (a 0)) 1)

end TypeAConcreteAndTypeBContrast

/-- Main theorem for MathOverflow 252279:
1. Type A Quantum Schur-Weyl action: for any `q ≠ 0`, `m`, `n`, there is a `ℚ`-algebra
   homomorphism `Φ : HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n)` sending
   `heckeGen q m i` to `jimboCheckR q m n i`.
2. Chari-Pressley Baxterization: in any `ℚ`-algebra `A`, if `R₁, R₂` satisfy the Hecke
   quadratic and braid relations, then `baxterR q R₁`, `baxterR q R₂` satisfy the
   spectral Yang-Baxter equation
   `baxterR q R₁ u * baxterR q R₂ (u * v) * baxterR q R₁ v =
    baxterR q R₂ v * baxterR q R₁ (u * v) * baxterR q R₂ u`.
3. Concrete `U_q(sl_2)` commutant on `(ℚ^2)^{⊗ 2}`: `jimboCheckR q 2 2 0` commutes with
   both `uqsl2DeltaE q` and `uqsl2DeltaF q` for all `q ≠ 0`.
4. Type B/C/D Brauer/BMW contrast on `(ℚ^3)^{⊗ 2}`: `orthoE^2 = 3 • orthoE`,
   `orthoE * swap3 = orthoE`, `swap3 * orthoE = orthoE`, and `{1, swap3, orthoE}` are
   `ℚ`-linearly independent in `Module.End ℚ (TensorSpace 2 3)`. -/
theorem main :
    (∀ (q : ℚ) (_hq : q ≠ 0) (m n : ℕ),
      ∃ Φ : HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n),
        ∀ i : Fin (m - 1), Φ (heckeGen q m i) = jimboCheckR q m n i) ∧
    (∀ (A : Type) [Ring A] [Algebra ℚ A] (q : ℚ) (R₁ R₂ : A),
      R₁ ^ 2 = (q - q⁻¹) • R₁ + 1 →
      R₂ ^ 2 = (q - q⁻¹) • R₂ + 1 →
      R₁ * R₂ * R₁ = R₂ * R₁ * R₂ →
      ∀ u v : ℚ,
        baxterR q R₁ u * baxterR q R₂ (u * v) * baxterR q R₁ v =
        baxterR q R₂ v * baxterR q R₁ (u * v) * baxterR q R₂ u) ∧
    (∀ (q : ℚ) (_hq : q ≠ 0),
      jimboCheckR q 2 2 0 * uqsl2DeltaE q = uqsl2DeltaE q * jimboCheckR q 2 2 0 ∧
      jimboCheckR q 2 2 0 * uqsl2DeltaF q = uqsl2DeltaF q * jimboCheckR q 2 2 0) ∧
    (orthoE * orthoE = (3 : ℚ) • orthoE ∧
      orthoE * swap3 = orthoE ∧
      swap3 * orthoE = orthoE ∧
      ∀ a b c : ℚ,
        a • (1 : Module.End ℚ (TensorSpace 2 3)) + b • swap3 + c • orthoE = 0 →
        a = 0 ∧ b = 0 ∧ c = 0) := by
  sorry

end OMA.S_mo_252279
