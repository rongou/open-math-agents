import Mathlib

/-!
# Irreducible representations of the algebraic infinite tensor product

Source: https://mathoverflow.net/questions/142413

The algebraic direct limit of the complex matrix algebras uses the embeddings
A ↦ A ⊗ I. Its unital algebraically irreducible representations are the
simple left modules over this complex algebra.

They are described by sequences of proper idempotent matrices, one at each
finite stage. The fixed points of right multiplication by an idempotent give
the relations at that stage. Compatibility and a finite-stage generation
test characterize the sequences. A change of cyclic vector gives the
isomorphism test, also expressed entirely in finite-stage matrix operations.
-/

namespace OMA.S_mo_142413

open scoped Kronecker

noncomputable section

abbrev Words (N n : ℕ) := Fin n → Fin N

abbrev Stage (N n : ℕ) := Matrix (Words N n) (Words N n) ℂ

def wordEquiv (N n : ℕ) : Words N n × Fin N ≃ Words N (n + 1) :=
  (Equiv.prodComm _ _).trans (Fin.snocEquiv (fun _ => Fin N))

/-- The embedding given by tensoring on the right with the identity. -/
def step (N n : ℕ) : Stage N n →ₐ[ℂ] Stage N (n + 1) :=
  (Matrix.reindexAlgEquiv ℂ ℂ (wordEquiv N n)).toAlgHom.comp
    { toFun := fun A => A ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ)
      map_zero' := Matrix.zero_kronecker _
      map_one' := Matrix.one_kronecker_one
      map_add' := fun A B => Matrix.add_kronecker A B _
      map_mul' := fun A B => by simpa only [one_mul] using
        (Matrix.mul_kronecker_mul A B (1 : Matrix (Fin N) (Fin N) ℂ)
          (1 : Matrix (Fin N) (Fin N) ℂ))
      commutes' := fun r => by
        change (algebraMap ℂ (Stage N n) r) ⊗ₖ (1 : Matrix (Fin N) (Fin N) ℂ) = _
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.smul_kronecker, Matrix.one_kronecker_one] }

def stageMap (N i j : ℕ) (h : i ≤ j) : Stage N i →ₐ[ℂ] Stage N j :=
  Nat.leRecOn h (fun {k} f => (step N k).comp f) (AlgHom.id ℂ (Stage N i))

instance (N : ℕ) : DirectedSystem (Stage N) (fun i j h => stageMap N i j h) where
  map_self := by
    intro i x
    rw [stageMap, Nat.leRecOn_self]
    rfl
  map_map := by
    intro k j i hij hjk x
    induction k, hjk using Nat.le_induction with
    | base => simp only [stageMap, Nat.leRecOn_self, AlgHom.id_apply]
    | succ k h ih =>
      have stepMap {a : ℕ} (hak : a ≤ k) :
          stageMap N a (k + 1) (Nat.le_succ_of_le hak) =
            (step N k).comp (stageMap N a k hak) := Nat.leRecOn_succ hak _
      rw [stepMap h, stepMap (hij.trans h)]
      exact congrArg (step N k) ih

abbrev Limit (N : ℕ) := DirectLimit (Stage N) (stageMap N)

def incl (N n : ℕ) : Stage N n →ₐ[ℂ] Limit N :=
  DirectLimit.Algebra.of (Stage N) (stageMap N) n

/-- All the conditions on a sequence use matrices from finite stages. -/
structure Code (N : ℕ) where
  projector : ∀ n, Stage N n
  idempotent : ∀ n, projector n * projector n = projector n
  proper : ∀ n, projector n ≠ 1
  compatible : ∀ i j (h : i ≤ j) (X : Stage N i),
    stageMap N i j h X * projector j = stageMap N i j h X ↔ X * projector i = X
  generates : ∀ (i : ℕ) (X : Stage N i), X * projector i ≠ X →
    ∃ (j : ℕ) (h : i ≤ j) (Y : Stage N j),
      (Y * stageMap N i j h X - 1) * projector j = Y * stageMap N i j h X - 1

/-- The left ideal consisting of the elements fixed at their finite stage. -/
def relations {N : ℕ} (P : Code N) : Ideal (Limit N) where
  carrier := {a | ∃ (i : ℕ) (X : Stage N i), incl N i X = a ∧ X * P.projector i = X}
  zero_mem' := ⟨0, 0, map_zero _, zero_mul _⟩
  add_mem' := by
    rintro _ _ ⟨i, X, rfl, hX⟩ ⟨j, Y, rfl, hY⟩
    let k := max i j
    let f := stageMap N i k (le_max_left i j)
    let g := stageMap N j k (le_max_right i j)
    refine ⟨k, f X + g Y, ?_, ?_⟩
    · rw [map_add]
      exact congrArg₂ (· + ·) (DirectLimit.Algebra.of_f _ _) (DirectLimit.Algebra.of_f _ _)
    · rw [add_mul, (P.compatible _ _ _ _).2 hX, (P.compatible _ _ _ _).2 hY]
  smul_mem' := by
    rintro a _ ⟨i, X, rfl, hX⟩
    obtain ⟨j, Y, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) a
    let k := max i j
    let f := stageMap N i k (le_max_left i j)
    let g := stageMap N j k (le_max_right i j)
    refine ⟨k, g Y * f X, ?_, ?_⟩
    · rw [map_mul]
      exact congrArg₂ (· * ·) (DirectLimit.Algebra.of_f _ _) (DirectLimit.Algebra.of_f _ _)
    · rw [mul_assoc, (P.compatible _ _ _ _).2 hX]

abbrev Representation {N : ℕ} (P : Code N) := Limit N ⧸ relations P

/-- Two codes are equivalent exactly when a finite-stage change of generator
identifies their relations. -/
def SameRepresentation {N : ℕ} (P Q : Code N) : Prop :=
  ∃ (j : ℕ) (B : Stage N j), B * Q.projector j ≠ B ∧
    ∀ (i : ℕ) (X : Stage N i),
      let k := max i j
      let Z := stageMap N i k (le_max_left i j) X * stageMap N j k (le_max_right i j) B
      X * P.projector i = X ↔ Z * Q.projector k = Z

universe u

theorem main :
    ∀ (N : ℕ) [NeZero N],
    (∀ (M : Type u) [AddCommGroup M] [Module (Limit N) M],
      IsSimpleModule (Limit N) M ↔
        ∃ P : Code N, Nonempty (M ≃ₗ[Limit N] Representation P)) ∧
    (∀ P Q : Code N,
      Nonempty (Representation P ≃ₗ[Limit N] Representation Q) ↔ SameRepresentation P Q) := by sorry

end

end OMA.S_mo_142413
