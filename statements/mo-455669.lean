import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Data.Matrix.Basic

namespace OMA.S_mo_455669

open scoped TensorProduct

section Algebras

variable (k : Type*) [Field k] (q : k)

inductive SLq2Rel : FreeAlgebra k (Fin 4) → FreeAlgebra k (Fin 4) → Prop
  | ba : SLq2Rel (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      (q • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1))
  | ca : SLq2Rel (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0)
      (q • (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 2))
  | db : SLq2Rel (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 1)
      (q • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 3))
  | dc : SLq2Rel (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 2)
      (q • (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 3))
  | cb : SLq2Rel (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1)
      (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2)
  | ad_da : SLq2Rel (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 3 - FreeAlgebra.ι k 3 * FreeAlgebra.ι k 0)
      ((q⁻¹ - q) • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2))
  | det_q : SLq2Rel (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 3 -
      q⁻¹ • (FreeAlgebra.ι k 1 * FreeAlgebra.ι k 2)) 1

abbrev SLq2 := RingQuot (SLq2Rel k q)

def slqA : SLq2 k q := RingQuot.mkAlgHom k (SLq2Rel k q) (FreeAlgebra.ι k 0)
def slqB : SLq2 k q := RingQuot.mkAlgHom k (SLq2Rel k q) (FreeAlgebra.ι k 1)
def slqC : SLq2 k q := RingQuot.mkAlgHom k (SLq2Rel k q) (FreeAlgebra.ι k 2)
def slqD : SLq2 k q := RingQuot.mkAlgHom k (SLq2Rel k q) (FreeAlgebra.ι k 3)

inductive UqSL2Rel : FreeAlgebra k (Fin 4) → FreeAlgebra k (Fin 4) → Prop
  | kk_inv : UqSL2Rel (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 3) 1
  | k_inv_k : UqSL2Rel (FreeAlgebra.ι k 3 * FreeAlgebra.ι k 2) 1
  | kek : UqSL2Rel (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 0 * FreeAlgebra.ι k 3)
      (q ^ 2 • FreeAlgebra.ι k 0)
  | kfk : UqSL2Rel (FreeAlgebra.ι k 2 * FreeAlgebra.ι k 1 * FreeAlgebra.ι k 3)
      ((q ^ 2)⁻¹ • FreeAlgebra.ι k 1)
  | ef : UqSL2Rel (FreeAlgebra.ι k 0 * FreeAlgebra.ι k 1 - FreeAlgebra.ι k 1 * FreeAlgebra.ι k 0)
      ((q - q⁻¹)⁻¹ • (FreeAlgebra.ι k 2 - FreeAlgebra.ι k 3))

abbrev UqSL2 := RingQuot (UqSL2Rel k q)

def uqE : UqSL2 k q := RingQuot.mkAlgHom k (UqSL2Rel k q) (FreeAlgebra.ι k 0)
def uqF : UqSL2 k q := RingQuot.mkAlgHom k (UqSL2Rel k q) (FreeAlgebra.ι k 1)
def uqK : UqSL2 k q := RingQuot.mkAlgHom k (UqSL2Rel k q) (FreeAlgebra.ι k 2)
def uqKi : UqSL2 k q := RingQuot.mkAlgHom k (UqSL2Rel k q) (FreeAlgebra.ι k 3)

noncomputable def convOf
    (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q)
    (f g : SLq2 k q →ₗ[k] k) : SLq2 k q →ₗ[k] k :=
  (LinearMap.mul' k k).comp ((TensorProduct.map f g).comp Δ.toLinearMap)

def jimboR : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) k :=
  fun i j =>
    if i = j then
      if i.1 = i.2 then q else 1
    else if i = (1, 0) ∧ j = (0, 1) then q - q⁻¹
    else 0

def jimboR12 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k :=
  fun i j => if i.2.2 = j.2.2 then jimboR k q (i.1, i.2.1) (j.1, j.2.1) else 0

def jimboR13 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k :=
  fun i j => if i.2.1 = j.2.1 then jimboR k q (i.1, i.2.2) (j.1, j.2.2) else 0

def jimboR23 : Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) k :=
  fun i j => if i.1 = j.1 then jimboR k q (i.2.1, i.2.2) (j.2.1, j.2.2) else 0

end Algebras

theorem main :
    ∀ {k : Type*} [Field k] (q : k), q ≠ 0 → q ^ 2 ≠ 1 →
      (jimboR12 k q * jimboR13 k q * jimboR23 k q =
        jimboR23 k q * jimboR13 k q * jimboR12 k q) ∧
      (∃ (Δ : SLq2 k q →ₐ[k] SLq2 k q ⊗[k] SLq2 k q) (ε : SLq2 k q →ₐ[k] k),
        Δ (slqA k q) = slqA k q ⊗ₜ slqA k q + slqB k q ⊗ₜ slqC k q ∧
        Δ (slqB k q) = slqA k q ⊗ₜ slqB k q + slqB k q ⊗ₜ slqD k q ∧
        Δ (slqC k q) = slqC k q ⊗ₜ slqA k q + slqD k q ⊗ₜ slqC k q ∧
        Δ (slqD k q) = slqC k q ⊗ₜ slqB k q + slqD k q ⊗ₜ slqD k q ∧
        ε (slqA k q) = 1 ∧ ε (slqB k q) = 0 ∧ ε (slqC k q) = 0 ∧ ε (slqD k q) = 1 ∧
        (∀ f g h : SLq2 k q →ₗ[k] k,
          convOf k q Δ (convOf k q Δ f g) h = convOf k q Δ f (convOf k q Δ g h)) ∧
        (∀ f : SLq2 k q →ₗ[k] k,
          convOf k q Δ ε.toLinearMap f = f ∧ convOf k q Δ f ε.toLinearMap = f) ∧
        (∃ pairing : UqSL2 k q →ₗ[k] (SLq2 k q →ₗ[k] k),
          pairing 1 = ε.toLinearMap ∧
          (∀ u v : UqSL2 k q, pairing (u * v) = convOf k q Δ (pairing u) (pairing v)) ∧
          pairing (uqK k q) (slqA k q) = q ∧ pairing (uqK k q) (slqB k q) = 0 ∧
          pairing (uqK k q) (slqC k q) = 0 ∧ pairing (uqK k q) (slqD k q) = q⁻¹ ∧
          pairing (uqKi k q) (slqA k q) = q⁻¹ ∧ pairing (uqKi k q) (slqB k q) = 0 ∧
          pairing (uqKi k q) (slqC k q) = 0 ∧ pairing (uqKi k q) (slqD k q) = q ∧
          pairing (uqE k q) (slqA k q) = 0 ∧ pairing (uqE k q) (slqB k q) = 1 ∧
          pairing (uqE k q) (slqC k q) = 0 ∧ pairing (uqE k q) (slqD k q) = 0 ∧
          pairing (uqF k q) (slqA k q) = 0 ∧ pairing (uqF k q) (slqB k q) = 0 ∧
          pairing (uqF k q) (slqC k q) = 1 ∧ pairing (uqF k q) (slqD k q) = 0 ∧
          pairing (uqE k q) ≠ 0 ∧ pairing (uqF k q) ≠ 0 ∧
          pairing (uqK k q) ≠ pairing (uqKi k q))) := by
  sorry

end OMA.S_mo_455669
