import Mathlib

/-!
# The last face on the derived linearity generators
https://mathoverflow.net/questions/382415
Borisov, Katzarkov and Sheshmani, arXiv:1908.03021v2, section 3.2.

Work over an arbitrary commutative ring of local functions. P is the entire
prefix tensor product starting with V_j. The last two factors A and B have
positive weights r and s. X, Y and Z denote W_i, W_(i+r) and W_(i+r+s).
All formulas are on the generators before imposing the inclusion.
-/

namespace OMA.S_mo_382415
noncomputable section
open scoped TensorProduct

variable {R : Type} [CommRing R]
variable {P A B C X Y Z : Type}
  [AddCommGroup P] [Module R P] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
  [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Z] [Module R Z]

/-- Transpose the action in its module argument, retaining the algebra input. -/
def capMap (u : A →ₗ[R] X →ₗ[R] Y) :
    A ⊗[R] Module.Dual R Y →ₗ[R] Module.Dual R X :=
  TensorProduct.lift
    { toFun := fun a => (u a).dualMap
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp }

/-- Unsigned last face, with the prefix left intact. -/
def face (P : Type) [AddCommGroup P] [Module R P] (u : A →ₗ[R] X →ₗ[R] Y) :
    (P ⊗[R] A) ⊗[R] Module.Dual R Y →ₗ[R] P ⊗[R] Module.Dual R X :=
  (TensorProduct.map LinearMap.id (capMap u)).comp
    (TensorProduct.assoc R P A (Module.Dual R Y)).toLinearMap

/-- The other route first multiplies the last two algebra factors. -/
def merge (P Z : Type) [AddCommGroup P] [Module R P] [AddCommGroup Z] [Module R Z]
    (mul : A →ₗ[R] B →ₗ[R] C) :
    ((P ⊗[R] A) ⊗[R] B) ⊗[R] Module.Dual R Z →ₗ[R]
    (P ⊗[R] C) ⊗[R] Module.Dual R Z :=
  TensorProduct.map ((TensorProduct.map LinearMap.id (TensorProduct.lift mul)).comp
    (TensorProduct.assoc R P A B).toLinearMap) LinearMap.id

/-- Evaluate a generator against a candidate morphism. -/
def pairing (f : P →ₗ[R] X) : P ⊗[R] Module.Dual R X →ₗ[R] R :=
  TensorProduct.lift (LinearMap.flip (LinearMap.id : Module.Dual R X →ₗ[R] X →ₗ[R] R) ∘ₗ f)

/-- Weight matching for a summand of C, including the empty word. -/
def fits (p q j : ℕ) (word : List ℕ) (i : ℕ) : Prop :=
  p ≤ j ∧ i ≤ q ∧ (∀ t ∈ word, 0 < t) ∧ j + word.sum = i

/-- Each degree of the section ring of a point is a copy of the ground
field. Multiplication by the degree-r monomial with coefficient a acts
by scalar multiplication by a in every admissible degree. -/
def act : ℂ →ₗ[ℂ] ℂ →ₗ[ℂ] ℂ := LinearMap.mul ℂ ℂ

/-!
Q2 asks for the definition of δW and why it is a differential. Its Remark
proposes dualizing a formula with a fixed subtraction term. Page 15
asserts the differential property for the sum. Here is the signed calculation
for adjoining W to an arbitrary dg bar module, allowing higher source actions.

In this calculation take P to be the whole source bar module (including
coefficients), A the positive algebra and X the whole target. Work before
restricting to matching weights. J is parity, E a appends a suspended letter,
S splits off the last letter with sign (-1)^n on total parity n. Thus on a
word with even coefficient and length m+1 the last face has sign (-1)^(m+1).
D is the source bar differential. In D(E a x) the terms are the differential
of the prefix, the final internal multiplication, and a higher source action
consuming all letters (hence in ker S). No strictness of the source is needed.
The square formula below keeps D² visible even before using the source
A-infinity relations. All operators are linear over the ground ring.
-/

/-- Append the product of the split letter and the new letter. -/
def joinLast (E : A →ₗ[R] P →ₗ[R] P) (m : A →ₗ[R] A →ₗ[R] A) (a : A) :
    P ⊗[R] A →ₗ[R] P :=
  TensorProduct.lift (E.comp (m.flip a)).flip

/-- Signed target term on the entire bar module. -/
def lastTerm (S : P →ₗ[R] P ⊗[R] A) (u : A →ₗ[R] X →ₗ[R] X) :
    Module.End R (P ⊗[R] Module.Dual R X) :=
  (face P u).comp (TensorProduct.map S LinearMap.id)

/-- Add the source and target terms. -/
def total (D : Module.End R P) (S : P →ₗ[R] P ⊗[R] A) (u : A →ₗ[R] X →ₗ[R] X) :
    Module.End R (P ⊗[R] Module.Dual R X) :=
  TensorProduct.map D LinearMap.id + lastTerm S u

/-- The first two clauses correct the weights and identify the transpose by
evaluation. The third identifies the square with the competing multiplication
face, which enters the bar identity with opposite sign. The fourth realizes
a nonzero square in every window of width at least two, using the two
degree-one monomials on a point. The fifth computes the signed total square.
Finally, at fixed inputs x and a, c denotes
the proposed subtraction term, independent of the morphism f. -/
theorem main :
    (∀ (p q j i r : ℕ) (word : List ℕ), 0 < r → i + r ≤ q →
      (fits p q j (word ++ [r]) (i+r) ↔ fits p q j word i) ∧
      ¬ (fits p q j (word ++ [r]) i ∧ fits p q j word (i+r))) ∧
    (∀ (u : A →ₗ[R] X →ₗ[R] Y) (f : P →ₗ[R] X),
      ∃ g : P ⊗[R] A →ₗ[R] Y,
        (∀ x a, g (x ⊗ₜ[R] a) = u a (f x)) ∧
        (pairing f).comp (face P u) = pairing g ∧
        (∀ x a (l : Module.Dual R Y),
          face P u ((x ⊗ₜ[R] a) ⊗ₜ[R] l) = x ⊗ₜ[R] (l.comp (u a)))) ∧
    (∀ (mul : A →ₗ[R] B →ₗ[R] C) (u : A →ₗ[R] X →ₗ[R] Y)
       (v : B →ₗ[R] Y →ₗ[R] Z) (w : C →ₗ[R] X →ₗ[R] Z),
       (∀ a b x, v b (u a x) = w (mul a b) x) →
       (face P u).comp (face (P ⊗[R] A) v) = (face P w).comp (merge P Z mul)) ∧
    ((∀ p q : ℕ, p + 2 ≤ q →
        fits p q p [1,1] (p+2) ∧ fits p q p [1] (p+1) ∧ fits p q p [] p) ∧
      (∀ a b x, act b (act a x) = act (act a b) x) ∧
      (face ℂ act).comp (face (ℂ ⊗[ℂ] ℂ) act) ≠ 0) ∧
    (∀ (E : A →ₗ[R] P →ₗ[R] P) (m : A →ₗ[R] A →ₗ[R] A)
       (u : A →ₗ[R] X →ₗ[R] X) (D J : Module.End R P) (S : P →ₗ[R] P ⊗[R] A),
       (∀ a b x, u b (u a x) = u (m a b) x) →
       (∀ x, D (J x) = -J (D x)) →
       (∀ x, S (J x) = -(TensorProduct.map J LinearMap.id) (S x)) →
       (∀ a x, S (E a x) = -(J x ⊗ₜ[R] a)) →
       (∀ x, S x = 0 → S (D x) = 0) →
       (∀ a x, ∃ h, S h = 0 ∧ D (E a x) = E a (D x) + joinLast E m a (S x) + h) →
       (∀ x, J (J x) = x) →
       (∀ a x (l : Module.Dual R X),
         lastTerm S u (E a x ⊗ₜ[R] l) = -(J x ⊗ₜ[R] l.comp (u a))) ∧
       (total D S u).comp (total D S u) =
         TensorProduct.map (D.comp D) (LinearMap.id : Module.End R (Module.Dual R X)) ∧
       (D.comp D = 0 → (total D S u).comp (total D S u) = 0)) ∧
    (∀ (u : A →ₗ[R] X →ₗ[R] Y) (x : P) (a : A) (c : Y),
      (∃ L : (P →ₗ[R] X) →ₗ[R] Y, ∀ f, L f = u a (f x) - c) ↔ c = 0) := by sorry

end
end OMA.S_mo_382415
