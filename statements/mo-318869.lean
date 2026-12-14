import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

namespace OMA.S_mo_318869

/-- Abstract group structure used for fundamental groups of fiber bundles. -/
structure Grp where
  Carrier : Type
  mul : Carrier → Carrier → Carrier
  one : Carrier
  inv : Carrier → Carrier
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul_cancel : ∀ a, mul (inv a) a = one
  mul_inv_cancel : ∀ a, mul a (inv a) = one

/-- Subgroup predicate closed under identity, multiplication, and inverses. -/
structure Subgrp (G : Grp) where
  mem : G.Carrier → Prop
  one_mem : mem G.one
  mul_mem : ∀ {a b}, mem a → mem b → mem (G.mul a b)
  inv_mem : ∀ {a}, mem a → mem (G.inv a)

/-- A subgroup has finite right index d ≥ 1 via a complete right transversal. -/
def HasFiniteIndex (G : Grp) (H : Subgrp G) (d : ℕ) : Prop :=
  0 < d ∧ ∃ t : Fin d → G.Carrier,
    ∀ g : G.Carrier, ∃! i : Fin d, H.mem (G.mul g (G.inv (t i)))

/-- Natural-number power in a group. -/
def powNat (G : Grp) (g : G.Carrier) : ℕ → G.Carrier
  | 0 => G.one
  | n + 1 => G.mul (powNat G g n) g

/-- Integer power in a group. -/
def zpow (G : Grp) (g : G.Carrier) : ℤ → G.Carrier
  | Int.ofNat n => powNat G g n
  | Int.negSucc n => G.inv (powNat G g (n + 1))

/-- Group commutator [a, b] = a b a⁻¹ b⁻¹. -/
def comm (G : Grp) (a b : G.Carrier) : G.Carrier :=
  G.mul (G.mul a b) (G.mul (G.inv a) (G.inv b))

/-- Product of commutators associated to a list of pairs. -/
def commProd (G : Grp) : List (G.Carrier × G.Carrier) → G.Carrier
  | [] => G.one
  | (a, b) :: rest => G.mul (comm G a b) (commProd G rest)

/-- Centrality of an element in a group. -/
def IsCentral (G : Grp) (z : G.Carrier) : Prop :=
  ∀ g : G.Carrier, G.mul z g = G.mul g z

/-- Abelianity of a subgroup. -/
def IsAbelianSubgrp (G : Grp) (H : Subgrp G) : Prop :=
  ∀ a b : G.Carrier, H.mem a → H.mem b → G.mul a b = G.mul b a

/-- Gromoll-Wolf / Lawson-Yau virtual center-splitting condition:
    some finite-index subgroup H admits a homomorphism to ℤ nontrivial on H ∩ ⟨z⟩. -/
def HasVirtuallySplitCenter (G : Grp) (z : G.Carrier) : Prop :=
  ∃ (d : ℕ) (H : Subgrp G), HasFiniteIndex G H d ∧
    ∃ (k : ℕ) (φ : G.Carrier → ℤ),
      0 < k ∧ H.mem (powNat G z k) ∧
      (∀ a b : G.Carrier, H.mem a → H.mem b → φ (G.mul a b) = φ a + φ b) ∧
      φ (powNat G z k) ≠ 0

/-- Algebraic Riemannian curvature space on ℝⁿ with inner product and curvature tensor. -/
structure CurvatureSpace (n : ℕ) where
  ip : (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  ip_symm : ∀ u v, ip u v = ip v u
  ip_add_left : ∀ u₁ u₂ v, ip (fun i => u₁ i + u₂ i) v = ip u₁ v + ip u₂ v
  ip_smul_left : ∀ c u v, ip (fun i => c * u i) v = c * ip u v
  ip_nonneg : ∀ u, 0 ≤ ip u u
  ip_eq_zero : ∀ u, ip u u = 0 → u = 0
  R : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ) → ℝ
  R_nonpos : ∀ u v, R u v v u ≤ 0

/-- Direct-sum splitting of a vector in ℝ^(n₁ + n₂) into its first and second blocks. -/
def fstVec {n₁ n₂ : ℕ} (u : Fin (n₁ + n₂) → ℝ) : Fin n₁ → ℝ :=
  fun i => u ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right n₁ n₂)⟩

def sndVec {n₁ n₂ : ℕ} (u : Fin (n₁ + n₂) → ℝ) : Fin n₂ → ℝ :=
  fun j => u ⟨n₁ + j.val, Nat.add_lt_add_left j.isLt n₁⟩

/-- Riemannian product inner product and curvature tensor on ℝ^(n₁ + n₂). -/
def prodIP {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v : Fin (n₁ + n₂) → ℝ) : ℝ :=
  C₁.ip (fstVec u) (fstVec v) + C₂.ip (sndVec u) (sndVec v)

def prodR {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v w z : Fin (n₁ + n₂) → ℝ) : ℝ :=
  C₁.R (fstVec u) (fstVec v) (fstVec w) (fstVec z) +
  C₂.R (sndVec u) (sndVec v) (sndVec w) (sndVec z)

/-- Sectional curvature K(u, v) = R(u, v, v, u) / (‖u‖²‖v‖² - ⟨u, v⟩²) on the product space. -/
noncomputable def prodSecCurv {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
    (u v : Fin (n₁ + n₂) → ℝ) : ℝ :=
  prodR C₁ C₂ u v v u /
    (prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2)

/-- Explicit central extension Γ_{g, e} modeling the circle bundle of Euler number e
    over a genus-g surface (for g = 1, the Heisenberg / Nil 3-manifold group over T²). -/
def surfaceCircleGrp (g : ℕ) (hg : 0 < g) (e : ℤ) : Grp where
  Carrier := (Fin g → ℤ × ℤ) × ℤ
  mul := fun x y =>
    (fun i => ((x.1 i).1 + (y.1 i).1, (x.1 i).2 + (y.1 i).2),
     x.2 + y.2 + e * (x.1 ⟨0, hg⟩).1 * (y.1 ⟨0, hg⟩).2)
  one := (fun _ => (0, 0), 0)
  inv := fun x =>
    (fun i => (-(x.1 i).1, -(x.1 i).2),
     -x.2 + e * (x.1 ⟨0, hg⟩).1 * (x.1 ⟨0, hg⟩).2)
  mul_assoc := fun a b c => by
    apply Prod.ext
    · funext i; apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring
  one_mul := fun a => by
    apply Prod.ext
    · funext i; apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring
  mul_one := fun a => by
    apply Prod.ext
    · funext i; apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring
  inv_mul_cancel := fun a => by
    apply Prod.ext
    · funext i; apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring
  mul_inv_cancel := fun a => by
    apply Prod.ext
    · funext i; apply Prod.ext <;> dsimp only <;> ring
    · dsimp only; ring

/-- Central fiber generator z = (0, 1) of surfaceCircleGrp g hg e. -/
def fiberGen (g : ℕ) : (Fin g → ℤ × ℤ) × ℤ :=
  (fun _ => (0, 0), 1)

/-- 2x2 integer matrix with determinant 1 (monodromy of a T²-bundle over S¹). -/
structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det_eq : a * d - b * c = 1

def SL2Z.one : SL2Z := ⟨1, 0, 0, 1, by ring⟩

def SL2Z.negOne : SL2Z := ⟨-1, 0, 0, -1, by ring⟩

/-- Arnold's hyperbolic (Anosov) cat map [[2, 1], [1, 1]] ∈ SL₂(ℤ). -/
def catMap : SL2Z := ⟨2, 1, 1, 1, by ring⟩

def SL2Z.mul (A B : SL2Z) : SL2Z where
  a := A.a * B.a + A.b * B.c
  b := A.a * B.b + A.b * B.d
  c := A.c * B.a + A.d * B.c
  d := A.c * B.b + A.d * B.d
  det_eq := by
    have hA := A.det_eq
    have hB := B.det_eq
    calc (A.a * B.a + A.b * B.c) * (A.c * B.b + A.d * B.d) -
          (A.a * B.b + A.b * B.d) * (A.c * B.a + A.d * B.c)
        = (A.a * A.d - A.b * A.c) * (B.a * B.d - B.b * B.c) := by ring
      _ = 1 * 1 := by rw [hA, hB]
      _ = 1 := by ring

def SL2Z.inv (A : SL2Z) : SL2Z where
  a := A.d
  b := -A.b
  c := -A.c
  d := A.a
  det_eq := by
    have hA := A.det_eq
    calc A.d * A.a - (-A.b) * (-A.c) = A.a * A.d - A.b * A.c := by ring
      _ = 1 := hA

def SL2Z.powNat (A : SL2Z) : ℕ → SL2Z
  | 0 => SL2Z.one
  | n + 1 => SL2Z.mul (SL2Z.powNat A n) A

def SL2Z.zpow (A : SL2Z) : ℤ → SL2Z
  | Int.ofNat n => SL2Z.powNat A n
  | Int.negSucc n => SL2Z.inv (SL2Z.powNat A (n + 1))

def SL2Z.act (A : SL2Z) (v : ℤ × ℤ) : ℤ × ℤ :=
  (A.a * v.1 + A.b * v.2, A.c * v.1 + A.d * v.2)

/-- Fundamental group ℤ² ⋊_A ℤ of the torus bundle M_A over S¹ with monodromy A ∈ SL₂(ℤ). -/
def torusBundleCarrier : Type := (ℤ × ℤ) × ℤ

def torusBundleMul (A : SL2Z) (x y : torusBundleCarrier) : torusBundleCarrier :=
  let v := SL2Z.act (SL2Z.zpow A x.2) y.1
  ((x.1.1 + v.1, x.1.2 + v.2), x.2 + y.2)

def torusBundleInv (A : SL2Z) (x : torusBundleCarrier) : torusBundleCarrier :=
  let v := SL2Z.act (SL2Z.zpow A (-x.2)) (-x.1.1, -x.1.2)
  (v, -x.2)

/-- Main theorem answering MO 318869 completely:
    (1) Product Riemannian manifolds of non-positive curvature (e.g. Σ_g × S¹) have
        non-positive sectional curvature K_prod(u, v) ≤ 0 on every non-degenerate 2-plane.
    (2) Universal transfer obstruction: in any group G where a central element z satisfies
        z^e ∈ [G, G] with e ≠ 0, no finite-index subgroup splits off ⟨z^k⟩, violating the
        Gromoll-Wolf / Lawson-Yau center-splitting criterion for closed K ≤ 0 manifolds.
    (3) Circle bundles over surfaces (g ≥ 1, Euler number e): the fiber generator z is
        central of infinite order, z^e is a product of g commutators, and Γ_{g,e} admits a
        virtually split center if and only if e = 0.
    (4) Torus bundles over S¹ (T²-fiber, S¹-base): for Arnold's hyperbolic monodromy
        catMap = [[2, 1], [1, 1]], the Sol 3-manifold group ℤ² ⋊_{catMap} ℤ is 2-step
        solvable yet NOT virtually abelian (violating the Gromoll-Wolf / Lawson-Yau
        solvable subgroup theorem for closed K ≤ 0 manifolds), whereas for periodic
        monodromies SL2Z.one and SL2Z.negOne it IS virtually abelian. -/
theorem main :
    -- Part 1: Product of non-positively curved spaces has K_prod ≤ 0 on all non-degenerate 2-planes
    (∀ {n₁ n₂ : ℕ} (C₁ : CurvatureSpace n₁) (C₂ : CurvatureSpace n₂)
        (u v : Fin (n₁ + n₂) → ℝ),
        (∀ c : ℝ, u ≠ fun i => c * v i) → v ≠ 0 →
        0 < prodIP C₁ C₂ u u * prodIP C₁ C₂ v v - prodIP C₁ C₂ u v ^ 2 ∧
        prodSecCurv C₁ C₂ u v ≤ 0) ∧
    -- Part 2: Universal transfer obstruction for central extensions with z^e ∈ [G, G], e ≠ 0
    (∀ (G : Grp) (z : G.Carrier) (e : ℤ) (pairs : List (G.Carrier × G.Carrier)),
        IsCentral G z → e ≠ 0 → commProd G pairs = zpow G z e →
        ¬ HasVirtuallySplitCenter G z) ∧
    -- Part 3: Circle bundles over surfaces (g ≥ 1, Euler number e): exact dichotomy e = 0
    (∀ (g : ℕ) (hg : 0 < g) (e : ℤ),
        IsCentral (surfaceCircleGrp g hg e) (fiberGen g) ∧
        (∀ k : ℤ, k ≠ 0 → zpow (surfaceCircleGrp g hg e) (fiberGen g) k ≠ (surfaceCircleGrp g hg e).one) ∧
        (∃ pairs : List ((surfaceCircleGrp g hg e).Carrier × (surfaceCircleGrp g hg e).Carrier),
          pairs.length = g ∧
          commProd (surfaceCircleGrp g hg e) pairs = zpow (surfaceCircleGrp g hg e) (fiberGen g) e) ∧
        (HasVirtuallySplitCenter (surfaceCircleGrp g hg e) (fiberGen g) ↔ e = 0)) ∧
    -- Part 4: Torus bundles over S¹: Sol 3-manifold (catMap) is 2-step solvable, NOT virtually abelian,
    -- while trivial/half-turn monodromies (SL2Z.one, SL2Z.negOne) ARE virtually abelian
    (∀ A : SL2Z, ∃ (G : Grp) (toG : torusBundleCarrier → G.Carrier) (ofG : G.Carrier → torusBundleCarrier),
        (∀ x, ofG (toG x) = x) ∧
        (∀ y, toG (ofG y) = y) ∧
        (∀ x y, toG (torusBundleMul A x y) = G.mul (toG x) (toG y)) ∧
        (∀ x, toG (torusBundleInv A x) = G.inv (toG x)) ∧
        (A = catMap →
          (∀ a b c d : G.Carrier, comm G (comm G a b) (comm G c d) = G.one) ∧
          (∀ (n : ℕ) (H : Subgrp G), HasFiniteIndex G H n → ¬ IsAbelianSubgrp G H)) ∧
        ((A = SL2Z.one ∨ A = SL2Z.negOne) →
          ∃ (n : ℕ) (H : Subgrp G), HasFiniteIndex G H n ∧ IsAbelianSubgrp G H)) := by
  sorry

end OMA.S_mo_318869
