import Mathlib.Logic.Basic

namespace OMA.S_mo_81983

-- ============================================================================
-- 1. Commutative Picard Groupoids (Modeling Graded Line Bundles Pic^Z(S))
-- ============================================================================

structure PicGroupoid where
  Obj : Type
  Iso : Obj → Obj → Type
  id : ∀ A, Iso A A
  comp : ∀ {A B C}, Iso A B → Iso B C → Iso A C
  inv : ∀ {A B}, Iso A B → Iso B A
  comp_inv : ∀ {A B} (f : Iso A B), comp f (inv f) = id A
  inv_comp : ∀ {A B} (f : Iso A B), comp (inv f) f = id B
  id_comp : ∀ {A B} (f : Iso A B), comp (id A) f = f
  comp_id : ∀ {A B} (f : Iso A B), comp f (id B) = f
  comp_assoc : ∀ {A B C D} (f : Iso A B) (g : Iso B C) (h : Iso C D),
    comp (comp f g) h = comp f (comp g h)
  unit : Obj
  tensor : Obj → Obj → Obj
  tensorIso : ∀ {A B C D}, Iso A B → Iso C D → Iso (tensor A C) (tensor B D)
  dual : Obj → Obj
  dualIso : ∀ {A B}, Iso A B → Iso (dual A) (dual B)
  unitL : ∀ A, Iso (tensor unit A) A
  unitR : ∀ A, Iso (tensor A unit) A
  assoc : ∀ A B C, Iso (tensor (tensor A B) C) (tensor A (tensor B C))
  braid : ∀ A B, Iso (tensor A B) (tensor B A)
  evalL : ∀ A, Iso (tensor (dual A) A) unit
  evalR : ∀ A, Iso (tensor A (dual A)) unit
  dualTensor : ∀ A B, Iso (dual (tensor A B)) (tensor (dual A) (dual B))
  dualUnit : Iso (dual unit) unit

def iterTensor (P : PicGroupoid) : (n : Nat) → (Fin n → P.Obj) → P.Obj
  | 0, _ => P.unit
  | n + 1, L => P.tensor (iterTensor P n (fun i => L i.succ)) (L ⟨0, Nat.zero_lt_succ n⟩)

def altTensor (P : PicGroupoid) : (n : Nat) → (Fin n → P.Obj) → P.Obj
  | 0, _ => P.unit
  | n + 1, L =>
      P.tensor
        (altTensor P n (fun i => L i.castSucc))
        (if n % 2 = 0 then L ⟨n, Nat.lt_succ_self n⟩ else P.dual (L ⟨n, Nat.lt_succ_self n⟩))

-- ============================================================================
-- 2. Knudsen-Mumford Determinant Functor on Exact / Triangulated Categories
-- ============================================================================

structure DetSystem where
  Obj : Type
  Triangle : Obj → Obj → Obj → Prop
  zero : Obj
  oplus : Obj → Obj → Obj
  tri_oplus : ∀ A B, Triangle A (oplus A B) B
  P : PicGroupoid
  det : Obj → P.Obj
  det_zero : P.Iso (det zero) P.unit
  det_tri : ∀ {A B C}, Triangle A B C → P.Iso (det B) (P.tensor (det A) (det C))

def iterOplus (D : DetSystem) : (n : Nat) → (Fin n → D.Obj) → D.Obj
  | 0, _ => D.zero
  | n + 1, gr => D.oplus (iterOplus D n (fun i => gr i.succ)) (gr ⟨0, Nat.zero_lt_succ n⟩)

-- Finite decreasing filtration F^0 = K >= F^1 >= ... >= F^n = 0 with
-- exact triangles F^{p+1} -> F^p -> gr^p -> F^{p+1}[1]
-- (modeling the stupid filtration sigma_{>= p} on (Omega^bullet_{X/S} tensor E, nabla)
-- pushed forward by the exact functor R pi_*).
structure FinFiltration (D : DetSystem) (K : D.Obj) (n : Nat) (gr : Fin n → D.Obj) where
  F : Fin (n + 1) → D.Obj
  F_zero : F ⟨0, Nat.zero_lt_succ n⟩ = K
  F_top : F ⟨n, Nat.lt_succ_self n⟩ = D.zero
  tri_step : ∀ i : Fin n, D.Triangle (F i.succ) (F i.castSucc) (gr i)

-- Bounded cochain complex cohomology decomposition via short exact sequences:
-- 0 -> Z^i -> C^i -> B^{i+1} -> 0 and 0 -> B^i -> Z^i -> H^i -> 0, with B^0 = B^n = 0.
structure BoundedCohomologyData (D : DetSystem) (n : Nat) where
  C : Fin n → D.Obj
  Z : Fin n → D.Obj
  B : Fin (n + 1) → D.Obj
  H : Fin n → D.Obj
  B_zero : B ⟨0, Nat.zero_lt_succ n⟩ = D.zero
  B_top : B ⟨n, Nat.lt_succ_self n⟩ = D.zero
  tri_CZB : ∀ i : Fin n, D.Triangle (Z i) (C i) (B i.succ)
  tri_BZH : ∀ i : Fin n, D.Triangle (B i.castSucc) (Z i) (H i)

-- ============================================================================
-- 3. Concrete Non-Degenerate Realization Over F_5
-- ============================================================================

def f5Inv (u : Fin 5) : Fin 5 :=
  match u.val with
  | 1 => (1 : Fin 5)
  | 2 => (3 : Fin 5)
  | 3 => (2 : Fin 5)
  | 4 => (4 : Fin 5)
  | _ => (0 : Fin 5)

def f5Iso (r₁ r₂ : Int) : Type :=
  { u : Fin 5 // r₁ = r₂ ∧ u ≠ (0 : Fin 5) }

def f5PicGroupoid : PicGroupoid where
  Obj := Int
  Iso := f5Iso
  id := fun _ => ⟨(1 : Fin 5), rfl, by decide⟩
  comp := fun f g => ⟨f.1 * g.1, f.2.1.trans g.2.1,
    (by decide : ∀ u v : Fin 5, u ≠ (0 : Fin 5) → v ≠ (0 : Fin 5) → u * v ≠ (0 : Fin 5))
      f.1 g.1 f.2.2 g.2.2⟩
  inv := fun f => ⟨f5Inv f.1, f.2.1.symm,
    (by decide : ∀ u : Fin 5, u ≠ (0 : Fin 5) → f5Inv u ≠ (0 : Fin 5)) f.1 f.2.2⟩
  comp_inv := fun f => Subtype.ext
    ((by decide : ∀ u : Fin 5, u ≠ (0 : Fin 5) → u * f5Inv u = (1 : Fin 5)) f.1 f.2.2)
  inv_comp := fun f => Subtype.ext
    ((by decide : ∀ u : Fin 5, u ≠ (0 : Fin 5) → f5Inv u * u = (1 : Fin 5)) f.1 f.2.2)
  id_comp := fun f => Subtype.ext
    ((by decide : ∀ u : Fin 5, ((1 : Fin 5) : Fin 5) * u = u) f.1)
  comp_id := fun f => Subtype.ext
    ((by decide : ∀ u : Fin 5, u * ((1 : Fin 5) : Fin 5) = u) f.1)
  comp_assoc := fun f g h => Subtype.ext
    ((by decide : ∀ u v w : Fin 5, (u * v) * w = u * (v * w)) f.1 g.1 h.1)
  unit := (0 : Int)
  tensor := fun a b => a + b
  tensorIso := fun f g => ⟨f.1 * g.1, by have h1 := f.2.1; have h2 := g.2.1; omega,
    (by decide : ∀ u v : Fin 5, u ≠ (0 : Fin 5) → v ≠ (0 : Fin 5) → u * v ≠ (0 : Fin 5))
      f.1 g.1 f.2.2 g.2.2⟩
  dual := fun a => -a
  dualIso := fun f => ⟨f5Inv f.1, by have h1 := f.2.1; omega,
    (by decide : ∀ u : Fin 5, u ≠ (0 : Fin 5) → f5Inv u ≠ (0 : Fin 5)) f.1 f.2.2⟩
  unitL := fun a => ⟨(1 : Fin 5), by omega, by decide⟩
  unitR := fun a => ⟨(1 : Fin 5), by omega, by decide⟩
  assoc := fun a b c => ⟨(1 : Fin 5), by omega, by decide⟩
  braid := fun a b => ⟨(1 : Fin 5), by omega, by decide⟩
  evalL := fun a => ⟨(1 : Fin 5), by omega, by decide⟩
  evalR := fun a => ⟨(1 : Fin 5), by omega, by decide⟩
  dualTensor := fun a b => ⟨(1 : Fin 5), by omega, by decide⟩
  dualUnit := ⟨(1 : Fin 5), by omega, by decide⟩

def f5DetSystem : DetSystem where
  Obj := Nat
  Triangle := fun a b c => b = a + c
  zero := 0
  oplus := fun a b => a + b
  tri_oplus := fun _ _ => rfl
  P := f5PicGroupoid
  det := fun d => Int.ofNat d
  det_zero := ⟨(1 : Fin 5), rfl, by decide⟩
  det_tri := fun h => ⟨(1 : Fin 5), by subst h; rfl, fun h0 => by cases h0⟩

def rank1ComplexData : BoundedCohomologyData f5DetSystem 2 where
  C := fun _ => (2 : Nat)
  Z := fun i => if i.val = 0 then (1 : Nat) else (2 : Nat)
  B := fun i => if i.val = 1 then (1 : Nat) else (0 : Nat)
  H := fun _ => (1 : Nat)
  B_zero := rfl
  B_top := rfl
  tri_CZB := fun i =>
    (by decide : ∀ i : Fin 2, (2 : Nat) = (if i.val = 0 then 1 else 2) + (if i.succ.val = 1 then 1 else 0)) i
  tri_BZH := fun i =>
    (by decide : ∀ i : Fin 2, (if i.val = 0 then 1 else 2) = (if i.castSucc.val = 1 then 1 else 0) + 1) i

-- 2x2 matrices over F_5 and their determinant (modeling the scaling of the
-- Knudsen-Mumford canonical trivialization on an acyclic 2-term complex 0 -> F_5^2 -A-> F_5^2 -> 0).
def Mat2F5 : Type := Fin 2 → Fin 2 → Fin 5

def det2F5 (A : Mat2F5) : Fin 5 :=
  A (0 : Fin 2) (0 : Fin 2) * A (1 : Fin 2) (1 : Fin 2) -
  A (0 : Fin 2) (1 : Fin 2) * A (1 : Fin 2) (0 : Fin 2)

def mul2F5 (A B : Mat2F5) : Mat2F5 :=
  fun i j =>
    A i (0 : Fin 2) * B (0 : Fin 2) j +
    A i (1 : Fin 2) * B (1 : Fin 2) j

def matI2 : Mat2F5 :=
  fun i j => if i = j then (1 : Fin 5) else (0 : Fin 5)

def mat2I2 : Mat2F5 :=
  fun i j => if i = j then (2 : Fin 5) else (0 : Fin 5)

def acyclicDetIso (A : Mat2F5) (hA : det2F5 A ≠ (0 : Fin 5)) :
    f5PicGroupoid.Iso (0 : Int) (0 : Int) :=
  ⟨det2F5 A, rfl, hA⟩

-- ============================================================================
-- 4. Main Theorem (MO-81983: Determinant Line Does Not Depend on Differential)
-- ============================================================================

theorem main :
    -- Part 1 (Knudsen-Mumford Stupid-Filtration Theorem: det(R pi_*(K, nabla)) ~= det(R pi_*(gr K, 0))):
    (∀ (D : DetSystem) (K : D.Obj) (n : Nat) (gr : Fin n → D.Obj),
      FinFiltration D K n gr →
      Nonempty (D.P.Iso (D.det K) (iterTensor D.P n (fun i => D.det (gr i)))) ∧
      Nonempty (D.P.Iso (D.det K) (D.det (iterOplus D n gr)))) ∧
    -- Part 2 (Cohomological Telescoping: det(H^bullet(C^bullet, d)) ~= det(C^bullet, 0)):
    (∀ (D : DetSystem) (n : Nat) (cd : BoundedCohomologyData D n),
      Nonempty (D.P.Iso (altTensor D.P n (fun i => D.det (cd.H i)))
                        (altTensor D.P n (fun i => D.det (cd.C i))))) ∧
    -- Part 3 (Positive Witness: rank-1 differential changes H^0, H^1 yet preserves determinant line):
    (rank1ComplexData.H (0 : Fin 2) ≠ rank1ComplexData.C (0 : Fin 2) ∧
     rank1ComplexData.H (1 : Fin 2) ≠ rank1ComplexData.C (1 : Fin 2) ∧
     Nonempty (f5PicGroupoid.Iso
       (altTensor f5PicGroupoid 2 (fun i => f5DetSystem.det (rank1ComplexData.H i)))
       (altTensor f5PicGroupoid 2 (fun i => f5DetSystem.det (rank1ComplexData.C i))))) ∧
    -- Part 4 (Scaling Witness: canonical trivialization on acyclic 2-term complex depends on d via det):
    ((∀ A B : Mat2F5, det2F5 (mul2F5 A B) = det2F5 A * det2F5 B) ∧
     ∃ (h1 : det2F5 matI2 ≠ (0 : Fin 5)) (h2 : det2F5 mat2I2 ≠ (0 : Fin 5)),
       acyclicDetIso matI2 h1 ≠ acyclicDetIso mat2I2 h2) := by
  sorry

end OMA.S_mo_81983
