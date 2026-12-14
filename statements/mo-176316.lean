import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# MathOverflow 176316: What's the big deal about M₁₃?

We formalize Conway's $M_{13}$ puzzle on the finite projective plane
$\mathrm{PG}(2, 3) = \mathbb{P}^2(\mathbb{F}_3)$ from first-principles linear algebra
over $\mathbb{F}_3 = \mathrm{ZMod}\, 3$.

A point of $\mathrm{PG}(2, 3)$ is represented canonically by a nonzero vector
$v \in \mathbb{F}_3^3$ whose first nonzero coordinate is $1$; lines are dual
canonical vectors $w \in \mathbb{F}_3^3$ with incidence $v \cdot w = 0$.
For any two distinct points $p_0 \neq p$, the unique line through $p_0$ and $p$
contains two remaining points $q = [p_0 + p]$ and $r = [p_0 - p]$, and Conway's
elementary $M_{13}$ move $\mu(p_0, p) \in \mathrm{Sym}(\mathrm{PG}(2, 3))$ is the
product of disjoint transpositions $(p_0\; p)(q\; r)$.

The main theorem establishes:
1. **Projective plane axioms for $\mathrm{PG}(2, 3)$**: $13$ points, $4$ points
   per line, $4$ lines per point, unique join of distinct points, and unique
   intersection of distinct lines.
2. **Structure of Conway moves**: Each $\mu(p_0, p)$ ($p_0 \neq p$) is an
   involution swapping $p_0 \leftrightarrow p$, preserving the line through
   $p_0$ and $p$ without fixing any of its $4$ points, fixing all $9$ off-line
   points, and is an even permutation ($\mathrm{sign} = 1$) in $A_{13}$.
3. **Collinear Klein four-group law**: For any three distinct collinear points
   $p_0, p, q$, $\mu(p, q) \circ \mu(p_0, p) = \mu(p_0, q)$.
4. **Groupoid loop parity & stabilizer**: Any closed walk of moves starting and
   ending at hole $p_0$ fixes $p_0$ and induces an even permutation ($\mathrm{sign} = 1$).
5. **$\mathrm{PGL}_3(\mathbb{F}_3)$-equivariance**: Invertible $3 \times 3$ matrices
   over $\mathbb{F}_3$ act bijectively on $\mathrm{PG}(2, 3)$ and conjugate
   Conway moves via $\sigma(\mu(p_0, p)(x)) = \mu(\sigma(p_0), \sigma(p))(\sigma(x))$.
-/

namespace OMA.S_mo_176316

/-- Normalization predicate for canonical projective representatives in `𝔽₃³ \ {0}`:
the first nonzero coordinate equals `1`. -/
def isNormalized (v : Fin 3 → ZMod 3) : Prop :=
  v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)

instance (v : Fin 3 → ZMod 3) : Decidable (isNormalized v) :=
  inferInstanceAs (Decidable (v 0 = 1 ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 1)))

/-- A point of the finite projective plane `PG(2, 3) = ℙ²(𝔽₃)`. -/
structure PG23Point where
  vec : Fin 3 → ZMod 3
  norm : isNormalized vec
  deriving DecidableEq

/-- Normalize a vector `v ∈ 𝔽₃³` by scaling by the inverse of its first nonzero entry. -/
def normalizeVec (v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3 :=
  if v 0 ≠ 0 then fun i => v 0 * v i
  else if v 1 ≠ 0 then fun i => v 1 * v i
  else if v 2 ≠ 0 then fun i => v 2 * v i
  else 0

/-- Projective normalization of a nonzero vector `v ∈ 𝔽₃³` as a `PG23Point`. -/
def mkPoint (v : Fin 3 → ZMod 3) (hv : v ≠ 0) : PG23Point where
  vec := normalizeVec v
  norm := by
    have inv_self : ∀ x : ZMod 3, x ≠ 0 → x * x = 1 := by decide
    by_cases h0 : v 0 = 0
    · by_cases h1 : v 1 = 0
      · have h2 : v 2 ≠ 0 := by
          intro h2
          apply hv
          ext i
          fin_cases i <;> simp [h0, h1, h2]
        right; right
        simp [normalizeVec, h0, h1, h2, inv_self _ h2]
      · right; left
        simp [normalizeVec, h0, h1, inv_self _ h1]
    · left
      simp [normalizeVec, h0, inv_self _ h0]

/-- Incidence between a point and a dual line vector in `PG(2, 3)`: `p.vec ⬝ᵥ l.vec = 0`. -/
def incident (p l : PG23Point) : Prop :=
  (∑ k : Fin 3, p.vec k * l.vec k) = 0

instance (p l : PG23Point) : Decidable (incident p l) :=
  inferInstanceAs (Decidable ((∑ k : Fin 3, p.vec k * l.vec k) = 0))

/-- Cross product in `𝔽₃³`. -/
def cross3 (u v : Fin 3 → ZMod 3) : Fin 3 → ZMod 3
  | 0 => u 1 * v 2 - u 2 * v 1
  | 1 => u 2 * v 0 - u 0 * v 2
  | 2 => u 0 * v 1 - u 1 * v 0

/-- The unique projective line through two points `p ≠ q` (returns `p` if `p = q`). -/
def lineThrough (p q : PG23Point) : PG23Point :=
  if h : cross3 p.vec q.vec ≠ 0 then mkPoint (cross3 p.vec q.vec) h else p

/-- Conway's $M_{13}$ elementary move $\mu(p_0, p) \in \mathrm{Sym}(\mathrm{PG}(2, 3))$:
when $p_0 \neq p$, swaps $p_0 \leftrightarrow p$ and swaps the other two points
$[p_0 + p]$ and $[p_0 - p]$ on the line through $p_0$ and $p$. -/
def conwayMove (p₀ p : PG23Point) : Equiv.Perm PG23Point :=
  if _ : p₀ ≠ p then
    let q : PG23Point :=
      if hq : p₀.vec + p.vec ≠ 0 then mkPoint (p₀.vec + p.vec) hq else p₀
    let r : PG23Point :=
      if hr : p₀.vec - p.vec ≠ 0 then mkPoint (p₀.vec - p.vec) hr else p
    Equiv.swap p₀ p * Equiv.swap q r
  else 1

/-- Composition of a sequence of Conway moves along a walk of holes `w : List PG23Point`
starting at `p₀`. -/
def walkPerm (p₀ : PG23Point) : List PG23Point → Equiv.Perm PG23Point
  | [] => 1
  | p₁ :: rest => walkPerm p₁ rest * conwayMove p₀ p₁

/-- `Fintype` instance on `PG23Point` via equivalence with `{ v // isNormalized v }`. -/
instance : Fintype PG23Point :=
  Fintype.ofEquiv { v : Fin 3 → ZMod 3 // isNormalized v }
    { toFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      invFun := fun ⟨v, hv⟩ => ⟨v, hv⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

/-- Projective action of a `3 × 3` matrix over `𝔽₃` on `PG(2, 3)`. -/
def projActFun (M : Matrix (Fin 3) (Fin 3) (ZMod 3)) (p : PG23Point) : PG23Point :=
  if h : M.mulVec p.vec ≠ 0 then mkPoint (M.mulVec p.vec) h else p

/-- Fundamental structural properties of `PG(2, 3)` and Conway's $M_{13}$ groupoid. -/
theorem main :
    (Fintype.card PG23Point = 13) ∧
    (∀ l : PG23Point, (Finset.univ.filter (fun p : PG23Point => incident p l)).card = 4) ∧
    (∀ p : PG23Point, (Finset.univ.filter (fun l : PG23Point => incident p l)).card = 4) ∧
    (∀ p q : PG23Point, p ≠ q →
      incident p (lineThrough p q) ∧ incident q (lineThrough p q) ∧
      ∀ l : PG23Point, incident p l → incident q l → l = lineThrough p q) ∧
    (∀ l₁ l₂ : PG23Point, l₁ ≠ l₂ →
      ∃! p : PG23Point, incident p l₁ ∧ incident p l₂) ∧
    (∀ p₀ p : PG23Point, p₀ ≠ p →
      conwayMove p₀ p ^ 2 = 1 ∧
      conwayMove p₀ p = conwayMove p p₀ ∧
      conwayMove p₀ p p₀ = p ∧
      conwayMove p₀ p p = p₀ ∧
      Equiv.Perm.sign (conwayMove p₀ p) = 1 ∧
      (∀ x : PG23Point, incident x (lineThrough p₀ p) → conwayMove p₀ p x ≠ x) ∧
      (∀ x : PG23Point, ¬ incident x (lineThrough p₀ p) → conwayMove p₀ p x = x)) ∧
    (∀ l p₀ p q : PG23Point,
      p₀ ≠ p → p₀ ≠ q → p ≠ q →
      incident p₀ l → incident p l → incident q l →
      conwayMove p q * conwayMove p₀ p = conwayMove p₀ q) ∧
    (∀ (p₀ : PG23Point) (w : List PG23Point),
      w ≠ [] → w.getLast? = some p₀ →
      walkPerm p₀ w p₀ = p₀ ∧ Equiv.Perm.sign (walkPerm p₀ w) = 1) ∧
    (∀ (M : Matrix (Fin 3) (Fin 3) (ZMod 3)), IsUnit M.det →
      Function.Bijective (projActFun M) ∧
      ∀ p₀ p x : PG23Point,
        projActFun M (conwayMove p₀ p x) =
          conwayMove (projActFun M p₀) (projActFun M p) (projActFun M x)) := by
  sorry

end OMA.S_mo_176316
