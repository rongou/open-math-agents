import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace OMA.S_mo_34260

section QuantumSL2

variable (k : Type*) [Field k] (q : k)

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

def qInt (m : ℤ) : k :=
  (q ^ m - q ^ (-m)) * (q - q⁻¹)⁻¹

end QuantumSL2

section QuantumExterior

variable (k : Type*) [Field k]

abbrev QExt (n : ℕ) := (Fin n → Fin 4) → k

def qDeg1 : Fin 4 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2

def qDeg {n : ℕ} (s : Fin n → Fin 4) : ℕ :=
  ∑ i : Fin n, qDeg1 (s i)

def qWeight1 (q : k) : Fin 4 → k
  | 0 => q⁻¹
  | 1 => 1
  | 2 => 1
  | 3 => q

def qWeight {n : ℕ} (q : k) (s : Fin n → Fin 4) : k :=
  ∏ i : Fin n, qWeight1 k q (s i)

def qExtDeg (n p : ℕ) : Submodule k (QExt k n) where
  carrier := {v | ∀ s, qDeg s ≠ p → v s = 0}
  add_mem' := fun {u v} hu hv s hs => by simp [hu s hs, hv s hs]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c {v} hv s hs => by simp [hv s hs]

def qLefschetzK (n : ℕ) (q : k) : Module.End k (QExt k n) where
  toFun v s := qWeight k q s * v s
  map_add' u v := by ext s; simp [mul_add]
  map_smul' c v := by ext s; simp [mul_left_comm]

def qLefschetzKi (n : ℕ) (q : k) : Module.End k (QExt k n) where
  toFun v s := qWeight k q⁻¹ s * v s
  map_add' u v := by ext s; simp [mul_add]
  map_smul' c v := by ext s; simp [mul_left_comm]

def qLefschetzL (n : ℕ) (q : k) : Module.End k (QExt k n) where
  toFun v s :=
    ∑ i : Fin n,
      if s i = 3 then
        (∏ j ∈ Finset.univ.filter (i < ·), qWeight1 k q (s j)) * v (Function.update s i 0)
      else 0
  map_add' u v := by
    ext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c v := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

def qLefschetzLam (n : ℕ) (q : k) : Module.End k (QExt k n) where
  toFun v s :=
    ∑ i : Fin n,
      if s i = 0 then
        (∏ j ∈ Finset.univ.filter (· < i), qWeight1 k q⁻¹ (s j)) * v (Function.update s i 3)
      else 0
  map_add' u v := by
    ext s
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  map_smul' c v := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring

def qPrimitive (n : ℕ) (q : k) (p : ℕ) : Submodule k (QExt k n) :=
  qExtDeg k n p ⊓ LinearMap.ker (qLefschetzLam k n q)

def sympSiteAction (n : ℕ) (i : Fin n) (g : Matrix (Fin 2) (Fin 2) k) :
    Module.End k (QExt k n) where
  toFun v s :=
    match s i with
    | 0 => v s
    | 1 => g 0 0 * v (Function.update s i 1) + g 0 1 * v (Function.update s i 2)
    | 2 => g 1 0 * v (Function.update s i 1) + g 1 1 * v (Function.update s i 2)
    | 3 => v s
  map_add' u v := by
    ext s
    simp only [Pi.add_apply]
    split <;> ring
  map_smul' c v := by
    ext s
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

end QuantumExterior

theorem main :
    ∀ {k : Type*} [Field k] (n : ℕ) (q : k),
      q ≠ 0 → q ^ 2 ≠ 1 → (∀ m : ℕ, 1 ≤ m → m ≤ n → q ^ (2 * m) ≠ 1) →
      (∃ ρ : UqSL2 k q →ₐ[k] Module.End k (QExt k n),
        ρ (uqE k q) = qLefschetzL k n q ∧
        ρ (uqF k q) = qLefschetzLam k n q ∧
        ρ (uqK k q) = qLefschetzK k n q ∧
        ρ (uqKi k q) = qLefschetzKi k n q) ∧
      (∀ p v, v ∈ qExtDeg k n p → qLefschetzL k n q v ∈ qExtDeg k n (p + 2)) ∧
      (∀ p v, v ∈ qExtDeg k n (p + 2) → qLefschetzLam k n q v ∈ qExtDeg k n p) ∧
      (∀ p v, v ∈ qExtDeg k n p →
        qLefschetzK k n q v = q ^ ((p : ℤ) - (n : ℤ)) • v) ∧
      (∀ p ≤ n, ∀ x ∈ qPrimitive k n q p,
        (∀ r : ℕ, 1 ≤ r →
          qLefschetzLam k n q ((qLefschetzL k n q ^ r) x) =
            (qInt k q r * qInt k q ((n : ℤ) - p - r + 1)) •
              (qLefschetzL k n q ^ (r - 1)) x) ∧
        (qLefschetzL k n q ^ (n - p + 1)) x = 0) ∧
      (∀ p ≤ n,
        (∀ v ∈ qExtDeg k n p, (qLefschetzL k n q ^ (n - p)) v = 0 → v = 0) ∧
        (∀ w ∈ qExtDeg k n (2 * n - p),
          ∃ v ∈ qExtDeg k n p, (qLefschetzL k n q ^ (n - p)) v = w)) ∧
      (∀ p ≤ 2 * n, ∀ v ∈ qExtDeg k n p,
        ∃! x : Fin (p / 2 + 1) → QExt k n,
          (∀ r : Fin (p / 2 + 1),
            (r.1 < p - n → x r = 0) ∧
            (p - n ≤ r.1 → x r ∈ qPrimitive k n q (p - 2 * r.1))) ∧
          v = ∑ r : Fin (p / 2 + 1), (qLefschetzL k n q ^ r.1) (x r)) ∧
      (∀ (i : Fin n) (g : Matrix (Fin 2) (Fin 2) k),
        sympSiteAction k n i g * qLefschetzL k n q =
          qLefschetzL k n q * sympSiteAction k n i g ∧
        sympSiteAction k n i g * qLefschetzLam k n q =
          qLefschetzLam k n q * sympSiteAction k n i g ∧
        sympSiteAction k n i g * qLefschetzK k n q =
          qLefschetzK k n q * sympSiteAction k n i g ∧
        sympSiteAction k n i g * qLefschetzKi k n q =
          qLefschetzKi k n q * sympSiteAction k n i g) ∧
      (1 ≤ n →
        qLefschetzL k n q ≠ 0 ∧
        qLefschetzLam k n q ≠ 0 ∧
        qLefschetzK k n q ≠ qLefschetzKi k n q) := by
  sorry

end OMA.S_mo_34260
