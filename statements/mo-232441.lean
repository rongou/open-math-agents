import Mathlib.Tactic.Ring

/-!
# Bertini Connectedness and Linear Systems Not Composite with a Pencil (mo-232441)

Let `X` be a normal projective variety over an algebraically closed field `k`, and let `|D|`
be a base-point-free linear system of effective Cartier divisors on `X` determining a morphism
`f : X → P^n_k` with `dim f(X) ≥ 2` (i.e., `|D|` is not composite with a pencil).
We prove that every divisor `δ ∈ |D|` has connected support, resolving the Stein-factorization
tactic (Hartshorne, Exercise III.11.3): one does NOT push forward Cartier divisors along `f'`,
but instead pulls back the hyperplane `H ⊂ P^n_k` along the finite morphism `g : X' → P^n_k`
so that `Supp(δ) = f^{-1}(H) = (f')^{-1}(g^{-1}(H))` is a saturated preimage of the support of
an effective ample divisor on `X'`.

We formalize the complete solution in four parts:

1. **Connectedness Lifting and Necessity of Saturation (`Part1`)**:
   - For any surjective, continuous, closed map `f' : X → X'` with connected fibers, the
     full preimage `(f')^{-1}(Y')` of every connected subset `Y' ⊆ X'` is connected.
   - Saturation is essential: there exists a surjective, continuous, closed map `f' : X → X'`
     with connected fibers and a subset `Z ⊆ X` whose image `f'(Z)` is connected while `Z`
     itself is disconnected.
   - For any factorization `f = g ∘ f'`, every preimage `f^{-1}(H)` is automatically saturated
     as `(f')^{-1}(g^{-1}(H))`, and `f'(f^{-1}(H)) = g^{-1}(H)` when `f'` is surjective.

2. **Stein Factorization Proof of Connectedness for `dim f(X) ≥ 2` (`Part2`)**:
   - Given a Stein factorization `X --f'--> X' --g--> P^n` (with `f'` surjective, continuous,
     closed, connected-fibered, and `g` finite) and the Hartshorne connectedness theorem for
     supports of effective ample divisors on normal projective varieties of dimension `≥ 2`,
     every divisor `δ = f^* H ∈ |D|` has connected support `f^{-1}(H)`.

3. **Sharpness When `|D|` Is Composite with a Pencil (`Part3`)**:
   - Conversely, under any surjective continuous map `f' : X → X'`, the preimage of any
     disconnected subset `Y' ⊆ X'` is disconnected.
   - In any `T_1` space `X'`, every finite subset of cardinality `≥ 2` (such as a general
     hyperplane section `g^{-1}(H)` of a curve `X'` under a degree `d ≥ 2` morphism) is
     disconnected, and hence its preimage `(f')^{-1}(g^{-1}(H))` is disconnected.

4. **General Stability of Connectedness Under Composition and Surjective Continuous Images (`Part4`)**:
   - Surjective continuous images of connected sets are connected.
   - Connected-fibered surjective closed continuous maps are closed under composition, so
     iterated Stein-type factorizations preserve connectedness of saturated preimages.
-/

namespace OMA.S_mo_232441

/-! ## General Topological Spaces and Connectedness -/

structure TopSpace where
  Carrier : Type
  IsClosed : (Carrier → Prop) → Prop
  closed_empty : IsClosed (fun _ => False)
  closed_univ : IsClosed (fun _ => True)
  closed_union : ∀ A B, IsClosed A → IsClosed B → IsClosed (fun x => A x ∨ B x)
  closed_sInter : ∀ F : (Carrier → Prop) → Prop,
    (∀ A, F A → IsClosed A) → IsClosed (fun x => ∀ A, F A → A x)

def IsContinuous {X Y : TopSpace} (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ C : Y.Carrier → Prop, Y.IsClosed C → X.IsClosed (fun x => C (f x))

def IsClosedMap {X Y : TopSpace} (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ C : X.Carrier → Prop, X.IsClosed C → Y.IsClosed (fun y => ∃ x, C x ∧ f x = y)

def IsSurjective {α β : Type} (f : α → β) : Prop :=
  ∀ y : β, ∃ x : α, f x = y

def IsConnected (X : TopSpace) (S : X.Carrier → Prop) : Prop :=
  ∀ C₁ C₂ : X.Carrier → Prop,
    X.IsClosed C₁ → X.IsClosed C₂ →
    (∀ x, S x → C₁ x ∨ C₂ x) →
    (∀ x, S x → ¬ (C₁ x ∧ C₂ x)) →
    (∃ x, S x ∧ C₁ x) →
    (∃ x, S x ∧ C₂ x) →
    False

def HasConnectedFibers {X Y : TopSpace} (f : X.Carrier → Y.Carrier) : Prop :=
  ∀ y : Y.Carrier, IsConnected X (fun x => f x = y)

def IsT1 (X : TopSpace) : Prop :=
  ∀ x : X.Carrier, X.IsClosed (fun z => z = x)

def preimage {α β : Type} (f : α → β) (S : β → Prop) : α → Prop :=
  fun x => S (f x)

def image {α β : Type} (f : α → β) (S : α → Prop) : β → Prop :=
  fun y => ∃ x, S x ∧ f x = y

def listSet {α : Type} (l : List α) : α → Prop :=
  fun x => x ∈ l

/-! ## Stein Factorization of a Base-Point-Free Linear System -/

structure SteinData where
  X : TopSpace
  X' : TopSpace
  P : TopSpace
  f' : X.Carrier → X'.Carrier
  g : X'.Carrier → P.Carrier
  dimImage : Nat
  dimX' : Nat
  f'_cont : IsContinuous f'
  f'_closed : IsClosedMap f'
  f'_surj : IsSurjective f'
  f'_conn_fibers : HasConnectedFibers f'
  g_cont : IsContinuous g
  dim_eq : dimX' = dimImage
  IsHyperplane : (P.Carrier → Prop) → Prop
  IsAmpleSupport : (X'.Carrier → Prop) → Prop
  pullback_ample : ∀ H, IsHyperplane H → IsAmpleSupport (preimage g H)
  ample_connected : 2 ≤ dimX' → ∀ Y', IsAmpleSupport Y' → IsConnected X' Y'

/-! ## Part 1: Connectedness Lifting and Necessity of Saturation -/

def Part1 : Prop :=
  (∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier),
    IsClosedMap f → IsSurjective f → HasConnectedFibers f →
    ∀ S : Y.Carrier → Prop, IsConnected Y S → IsConnected X (preimage f S)) ∧
  (∃ (X Y : TopSpace) (f : X.Carrier → Y.Carrier) (Z : X.Carrier → Prop),
    IsContinuous f ∧ IsClosedMap f ∧ IsSurjective f ∧ HasConnectedFibers f ∧
    IsConnected Y (image f Z) ∧ ¬ IsConnected X Z) ∧
  (∀ {α β γ : Type} (f' : α → β) (g : β → γ) (H : γ → Prop),
    preimage (fun x => g (f' x)) H = preimage f' (preimage g H) ∧
    (IsSurjective f' → ∀ y : β, image f' (preimage (fun x => g (f' x)) H) y ↔ preimage g H y))

/-! ## Part 2: Stein Factorization Connectedness for `dim f(X) ≥ 2` -/

def Part2 : Prop :=
  ∀ (D : SteinData),
    2 ≤ D.dimImage →
    ∀ H : D.P.Carrier → Prop,
      D.IsHyperplane H →
      IsConnected D.X (preimage (fun x => D.g (D.f' x)) H)

/-! ## Part 3: Sharpness When Composite with a Pencil (`dim f(X) = 1`) -/

def Part3 : Prop :=
  (∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier),
    IsContinuous f → IsSurjective f →
    ∀ S : Y.Carrier → Prop, ¬ IsConnected Y S → ¬ IsConnected X (preimage f S)) ∧
  (∀ (Y : TopSpace), IsT1 Y →
    ∀ (l : List Y.Carrier) (y₁ y₂ : Y.Carrier),
      y₁ ∈ l → y₂ ∈ l → y₁ ≠ y₂ → ¬ IsConnected Y (listSet l)) ∧
  (∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier),
    IsContinuous f → IsSurjective f → IsT1 Y →
    ∀ (l : List Y.Carrier) (y₁ y₂ : Y.Carrier),
      y₁ ∈ l → y₂ ∈ l → y₁ ≠ y₂ → ¬ IsConnected X (preimage f (listSet l)))

/-! ## Part 4: Stability Under Continuous Images and Composition -/

def Part4 : Prop :=
  (∀ (X Y : TopSpace) (f : X.Carrier → Y.Carrier),
    IsContinuous f → ∀ S : X.Carrier → Prop, IsConnected X S → IsConnected Y (image f S)) ∧
  (∀ (X Y Z : TopSpace) (f : X.Carrier → Y.Carrier) (g : Y.Carrier → Z.Carrier),
    IsContinuous f → IsClosedMap f → IsSurjective f → HasConnectedFibers f →
    IsContinuous g → IsClosedMap g → IsSurjective g → HasConnectedFibers g →
    IsContinuous (fun x => g (f x)) ∧
    IsClosedMap (fun x => g (f x)) ∧
    IsSurjective (fun x => g (f x)) ∧
    HasConnectedFibers (fun x => g (f x)))

theorem main : Part1 ∧ Part2 ∧ Part3 ∧ Part4 := by
  sorry

end OMA.S_mo_232441
