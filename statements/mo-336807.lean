import Mathlib.Init

/-!
# MathOverflow 336807: Group-Theoretical Analogue of Temperley–Lieb–Jones Subfactor Planar Algebras

Let `G` be a finite group and `H ≤ G` a core-free subgroup of index `n` (so `G` acts
faithfully and transitively on the `n`-element coset space `G/H ≅ Fin n`, with `H` as
the stabilizer of `0`). By Jones's permutation-group / spin-model construction, the
`k`-box space of the group-subgroup subfactor planar algebra `P(H ⊂ G)` is canonically
realized as the algebra of `G`-invariant `k`-tensors on `(Fin n)^k`, equipped with
pointwise unit/addition/multiplication, delta (cup/cap) tensors, and planar wire
contractions (tangle composition).

We formalize and resolve the three group-theoretical questions of MathOverflow 336807:
1. **Extended Question**: For two core-free index-`n` inclusions `I₁, I₂`, a unital
   planar-algebra embedding `P(I₁) ↪_u P(I₂)` (preserving all `k`-box spaces, unit,
   ring operations, delta tensors, and planar wire contractions) exists **if and only if**
   the permutation image of `I₂` is conjugate in `S_n` to a subgroup of the permutation
   image of `I₁`.
2. **Question 1 (`PS_n` universality & converse)**: For `PS_n = P(S_{n-1} ⊂ S_n)` and
   every core-free index-`n` inclusion `I`, there is **always** a unital planar-algebra
   embedding `PS_n ↪_u P(I)`; conversely, `P(I) ↪_u PS_n` holds **if and only if** the
   permutation action of `I` is surjective onto `S_n`.
3. **Alternating Question (`PA_n` & strict separation)**: For `PA_n = P(A_{n-1} ⊂ A_n)`,
   a unital planar-algebra embedding `PA_n ↪_u P(I)` exists **if and only if** every
   element of `I` acts as an even permutation on `G/H` (i.e. `G ↪ A_n`). Moreover, for
   every `n ≥ 2`, `PA_n` does not unital-embed into `PS_n` (strict separation
   `PS_n ⊊ PA_n`), and for `n ≥ 3`, `A_n` acts transitively on `Fin n`.
-/

namespace OMA.S_mo_336807

/-- A permutation (bijection) of `Fin n`. -/
structure Perm (n : Nat) where
  /-- Forward map `Fin n → Fin n`. -/
  toFun : Fin n → Fin n
  /-- Inverse map `Fin n → Fin n`. -/
  invFun : Fin n → Fin n
  /-- Left inverse identity. -/
  left_inv : ∀ x : Fin n, invFun (toFun x) = x
  /-- Right inverse identity. -/
  right_inv : ∀ x : Fin n, toFun (invFun x) = x

/-- Identity permutation on `Fin n`. -/
def idPerm (n : Nat) : Perm n where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Composition of permutations `(σ ∘ τ)(x) = σ(τ(x))`. -/
def mulPerm {n : Nat} (σ τ : Perm n) : Perm n where
  toFun := fun x => σ.toFun (τ.toFun x)
  invFun := fun x => τ.invFun (σ.invFun x)
  left_inv := fun x => by rw [σ.left_inv, τ.left_inv]
  right_inv := fun x => by rw [τ.right_inv, σ.right_inv]

/-- Inverse permutation `σ⁻¹`. -/
def invPerm {n : Nat} (σ : Perm n) : Perm n where
  toFun := σ.invFun
  invFun := σ.toFun
  left_inv := σ.right_inv
  right_inv := σ.left_inv

/-- Conjugation `β⁻¹ ∘ σ ∘ β` in `S_n`. -/
def conjPerm {n : Nat} (β σ : Perm n) : Perm n :=
  mulPerm (invPerm β) (mulPerm σ β)

/-- XOR of `f i` for `i < m` (`m ≤ n`). -/
def xorNat (f : Nat → Bool) : Nat → Bool
  | 0 => false
  | m + 1 => xor (xorNat f m) (f m)

/-- Parity of inversions of `σ : Perm n` (`false` = even, `true` = odd). -/
def permSign {n : Nat} (σ : Perm n) : Bool :=
  xorNat (fun i =>
    xorNat (fun j =>
      if h : i < j ∧ j < n then
        decide ((σ.toFun ⟨j, h.2⟩).val < (σ.toFun ⟨i, Nat.lt_trans h.1 h.2⟩).val)
      else
        false) n) n

/-- A core-free group-subgroup inclusion `H ⊂ G` of index `n`, represented via the
    faithful transitive left-multiplication action of `G` on the `n`-element coset
    space `G/H ≅ Fin n` (with `H = Stab_G(0)`). -/
structure CoreFreeInclusion (n : Nat) where
  /-- Underlying type of the group `G`. -/
  Carrier : Type
  /-- Identity element of `G`. -/
  one : Carrier
  /-- Group multiplication. -/
  mul : Carrier → Carrier → Carrier
  /-- Group inverse. -/
  inv : Carrier → Carrier
  /-- Permutation action `φ : G → S_n` on `G/H ≅ Fin n`. -/
  act : Carrier → Perm n
  /-- `φ(1) = id`. -/
  act_one : act one = idPerm n
  /-- `φ(g₁ g₂) = φ(g₁) ∘ φ(g₂)`. -/
  act_mul : ∀ g₁ g₂ : Carrier, act (mul g₁ g₂) = mulPerm (act g₁) (act g₂)
  /-- `φ(g⁻¹) = φ(g)⁻¹`. -/
  act_inv : ∀ g : Carrier, act (inv g) = invPerm (act g)
  /-- Core-freeness of `H = Stab_G(0)`: the action on `G/H` is faithful. -/
  faithful : ∀ g₁ g₂ : Carrier, act g₁ = act g₂ → g₁ = g₂

/-- Transitivity of the permutation action on `Fin n` (meaning `Fin n` is a single
    `G`-orbit `G/H`). -/
def IsTransitive {n : Nat} (I : CoreFreeInclusion n) : Prop :=
  ∀ x y : Fin n, ∃ g : I.Carrier, (I.act g).toFun x = y

/-- A `k`-box tensor on `Fin n` is a `Z`-valued function on `k`-tuples `(Fin k → Fin n)`. -/
abbrev BoxTensor (n k : Nat) := (Fin k → Fin n) → Int

/-- `I`-invariance of a `k`-box tensor (membership in the `k`-box space `P_k(I)` of
    the group-subgroup subfactor planar algebra). -/
def IsInvariantBox {n k : Nat} (I : CoreFreeInclusion n) (f : BoxTensor n k) : Prop :=
  ∀ (g : I.Carrier) (t : Fin k → Fin n), f (fun r => (I.act g).toFun (t r)) = f t

/-- Unit `k`-box tensor (constant `1`). -/
def unitBox (n k : Nat) : BoxTensor n k := fun _ => 1

/-- Pointwise addition of `k`-box tensors. -/
def addBox {n k : Nat} (f g : BoxTensor n k) : BoxTensor n k := fun t => f t + g t

/-- Pointwise multiplication of `k`-box tensors. -/
def mulBox {n k : Nat} (f g : BoxTensor n k) : BoxTensor n k := fun t => f t * g t

/-- Delta (cup/cap) `k`-box tensor enforcing equality of strands `r₁` and `r₂`. -/
def deltaBox {n k : Nat} (r₁ r₂ : Fin k) : BoxTensor n k :=
  fun t => if t r₁ = t r₂ then 1 else 0

/-- Sum of `h i` for `i < m` (`m ≤ n`). -/
def sumFinAux {n : Nat} (h : Fin n → Int) : (m : Nat) → m ≤ n → Int
  | 0, _ => 0
  | m + 1, hm => sumFinAux h m (Nat.le_of_succ_le hm) + h ⟨m, hm⟩

/-- Sum over all `x : Fin n`. -/
def sumFin {n : Nat} (h : Fin n → Int) : Int :=
  sumFinAux h n (Nat.le_refl n)

/-- Planar wire contraction (composition of two `2`-boxes along an internal strand):
    `(f *ₚ g)(x, y) = ∑_{z : Fin n} f(x, z) · g(z, y)`. -/
def contractBox2 {n : Nat} (f g : BoxTensor n 2) : BoxTensor n 2 :=
  fun t => sumFin (fun z =>
    f (fun r => if r.val = 0 then t ⟨0, by decide⟩ else z) *
    g (fun r => if r.val = 0 then z else t ⟨1, by decide⟩))

/-- Pushforward of a `k`-box tensor along a coset bijection `β : Perm n`. -/
def transportBox {n k : Nat} (β : Perm n) (f : BoxTensor n k) : BoxTensor n k :=
  fun t => f (fun r => β.invFun (t r))

/-- A unital planar-algebra embedding `P(I₁) ↪_u P(I₂)` induced by a coset bijection
    `β : Perm n`, mapping every `I₁`-invariant `k`-box tensor into an `I₂`-invariant
    `k`-box tensor for all `k ≥ 0` while preserving unit, addition, multiplication,
    delta (cup/cap) tensors, and planar wire contractions. -/
def HasUnitalPlanarEmbedding {n : Nat} (I₁ I₂ : CoreFreeInclusion n) : Prop :=
  ∃ β : Perm n,
    (∀ (k : Nat) (f : BoxTensor n k),
      IsInvariantBox I₁ f → IsInvariantBox I₂ (transportBox β f)) ∧
    (∀ (k : Nat) (f g : BoxTensor n k),
      transportBox β f = transportBox β g → f = g) ∧
    (∀ k : Nat, transportBox β (unitBox n k) = unitBox n k) ∧
    (∀ (k : Nat) (f g : BoxTensor n k),
      transportBox β (addBox f g) = addBox (transportBox β f) (transportBox β g)) ∧
    (∀ (k : Nat) (f g : BoxTensor n k),
      transportBox β (mulBox f g) = mulBox (transportBox β f) (transportBox β g)) ∧
    (∀ (k : Nat) (r₁ r₂ : Fin k),
      transportBox β (deltaBox r₁ r₂) = deltaBox r₁ r₂) ∧
    (∀ (f g : BoxTensor n 2),
      transportBox β (contractBox2 f g) =
        contractBox2 (transportBox β f) (transportBox β g))

/-- The canonical full symmetric inclusion `S_{n-1} ⊂ S_n` (`PS_n`). -/
def symInclusion (n : Nat) : CoreFreeInclusion n where
  Carrier := Perm n
  one := idPerm n
  mul := mulPerm
  inv := invPerm
  act := id
  act_one := rfl
  act_mul := fun _ _ => rfl
  act_inv := fun _ => rfl
  faithful := fun _ _ h => h

/-- Subtype of even permutations `A_n = {σ ∈ S_n | permSign σ = false}`. -/
abbrev AltPerm (n : Nat) := { σ : Perm n // permSign σ = false }

/-- Existence of the canonical alternating inclusion `A_{n-1} ⊂ A_n` (`PA_n`)
    with carrier `AltPerm n` and action `Subtype.val`. -/
def IsAltInclusion {n : Nat} (A : CoreFreeInclusion n) : Prop :=
  ∃ (hCar : A.Carrier = AltPerm n),
    ∀ g : A.Carrier, (A.act g) = (cast hCar g).val

/-- Main theorem for MathOverflow 336807:
    For every index `n : Nat`:
    1. **Extended Question**: For any two core-free inclusions `I₁, I₂ : CoreFreeInclusion n`,
       `HasUnitalPlanarEmbedding I₁ I₂` holds **if and only if** there exists `β : Perm n`
       such that `β⁻¹ · φ₂(G₂) · β ⊆ φ₁(G₁)` in `S_n`.
    2. **Question 1 (`PS_n` universality & converse)**:
       - `symInclusion n` is transitive, and for every `I : CoreFreeInclusion n`,
         `HasUnitalPlanarEmbedding (symInclusion n) I` always holds.
       - Conversely, `HasUnitalPlanarEmbedding I (symInclusion n)` holds **if and only if**
         `I.act` is surjective onto `Perm n`.
    3. **Alternating Question (`PA_n` characterization & strict separation)**:
       - There exists a canonical alternating inclusion `A : CoreFreeInclusion n`
         satisfying `IsAltInclusion A` (which is transitive for `n ≥ 3`).
       - For every `I : CoreFreeInclusion n`, `HasUnitalPlanarEmbedding A I` holds
         **if and only if** every element of `I` acts as an even permutation
         (`∀ g : I.Carrier, permSign (I.act g) = false`).
       - For every `n ≥ 2`, `¬ HasUnitalPlanarEmbedding A (symInclusion n)`
         (strict separation `PS_n ⊊ PA_n`). -/
theorem main :
    ∀ n : Nat,
      (∀ I₁ I₂ : CoreFreeInclusion n,
        HasUnitalPlanarEmbedding I₁ I₂ ↔
          ∃ β : Perm n, ∀ g₂ : I₂.Carrier, ∃ g₁ : I₁.Carrier,
            conjPerm β (I₂.act g₂) = I₁.act g₁) ∧
      IsTransitive (symInclusion n) ∧
      (∀ I : CoreFreeInclusion n,
        HasUnitalPlanarEmbedding (symInclusion n) I ∧
        (HasUnitalPlanarEmbedding I (symInclusion n) ↔
          ∀ σ : Perm n, ∃ g : I.Carrier, I.act g = σ)) ∧
      (∃ A : CoreFreeInclusion n,
        IsAltInclusion A ∧
        (3 ≤ n → IsTransitive A) ∧
        (∀ I : CoreFreeInclusion n,
          HasUnitalPlanarEmbedding A I ↔
            ∀ g : I.Carrier, permSign (I.act g) = false) ∧
        (2 ≤ n → ¬ HasUnitalPlanarEmbedding A (symInclusion n))) := by
  sorry

end OMA.S_mo_336807
