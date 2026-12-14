import Mathlib.Data.Set.Basic

/-!
# Provability Logic (GL), Löb Frames, and Contractive Fixed Points (mo-325702)

We formalize the semantic and order-theoretic foundations underlying the
fixed-point and geometric/contraction interpretation of Gödel–Löb provability
logic (GL):

1. Kripke frame semantics for basic unimodal formulas and the Löb axiom
   `□(□p → p) → □p`.
2. Segerberg's correspondence theorem: a Kripke frame `(W, R)` validates the
   Löb axiom if and only if `R` is transitive and conversely well-founded
   (`WellFounded (fun u v => R v u)`), which is also equivalent to the
   scatteredness condition (every nonempty subset has an `R`-maximal element,
   and there is no infinite `R`-ascending chain).
3. Contractive (modalized) semantic operators on conversely well-founded frames:
   any operator `T : (W → Prop) → (W → Prop)` whose value at `w` depends only on
   its argument at `R`-successors of `w` admits a unique fixed point `P*`
   (the semantic counterpart of the De Jongh–Sambin fixed point theorem and the
   Banach contraction principle).
4. Concrete instantiation on the operator `P ↦ ¬ □ P` from the problem statement:
   it is modalized on every frame, hence has a unique fixed point on every Löb
   frame, which is false at every `R`-maximal (dead-end) world.
-/

namespace OMA.S_mo_325702

/-- Formulas of the basic unimodal language. -/
inductive Formula : Type
  | atom : ℕ → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | box : Formula → Formula

/-- A Kripke frame `(W, R)`. -/
structure KripkeFrame where
  W : Type
  R : W → W → Prop

/-- Truth of a modal formula at a world `w` in a Kripke model `(F, V)`. -/
def Forces (F : KripkeFrame) (V : ℕ → F.W → Prop) : F.W → Formula → Prop
  | w, .atom n => V n w
  | _, .bot => False
  | w, .imp φ ψ => Forces F V w φ → Forces F V w ψ
  | w, .box φ => ∀ u, F.R w u → Forces F V u φ

/-- Frame validity of a formula on a Kripke frame `F`. -/
def ValidOnFrame (F : KripkeFrame) (φ : Formula) : Prop :=
  ∀ (V : ℕ → F.W → Prop) (w : F.W), Forces F V w φ

/-- The Löb axiom `□(□p₀ → p₀) → □p₀`. -/
def lobAxiom : Formula :=
  .imp (.box (.imp (.box (.atom 0)) (.atom 0))) (.box (.atom 0))

/-- Converse well-foundedness of a frame: `R` has no infinite ascending chains. -/
def ConverselyWellFounded (F : KripkeFrame) : Prop :=
  WellFounded (fun u v : F.W => F.R v u)

/-- Transitivity of a Kripke frame. -/
def TransitiveFrame (F : KripkeFrame) : Prop :=
  ∀ x y z : F.W, F.R x y → F.R y z → F.R x z

/-- Modalized (contractive) semantic operator: `T P w` depends only on `P` at
strict `R`-successors of `w`. -/
def IsModalized (F : KripkeFrame) (T : (F.W → Prop) → (F.W → Prop)) : Prop :=
  ∀ (P Q : F.W → Prop) (w : F.W),
    (∀ u, F.R w u → (P u ↔ Q u)) → (T P w ↔ T Q w)

/-- The semantic operator `P ↦ ¬ □ P` (equivalently `◇ ¬ P`). -/
def negBoxOp (F : KripkeFrame) (P : F.W → Prop) (w : F.W) : Prop :=
  ¬ ∀ u, F.R w u → P u

theorem main :
    (∀ F : KripkeFrame,
      ValidOnFrame F lobAxiom ↔ (TransitiveFrame F ∧ ConverselyWellFounded F)) ∧
    (∀ F : KripkeFrame,
      ConverselyWellFounded F →
        (∀ S : Set F.W, S.Nonempty → ∃ m ∈ S, ∀ u, F.R m u → u ∉ S) ∧
        (¬ ∃ f : ℕ → F.W, ∀ n, F.R (f n) (f (n + 1)))) ∧
    (∀ (F : KripkeFrame) (T : (F.W → Prop) → (F.W → Prop)),
      ConverselyWellFounded F → IsModalized F T →
        ∃ P : F.W → Prop,
          (∀ w, T P w ↔ P w) ∧
          ∀ Q : F.W → Prop, (∀ w, T Q w ↔ Q w) → ∀ w, Q w ↔ P w) ∧
    (∀ F : KripkeFrame,
      IsModalized F (negBoxOp F) ∧
      (ValidOnFrame F lobAxiom →
        ∃ P : F.W → Prop,
          (∀ w, negBoxOp F P w ↔ P w) ∧
          (∀ Q : F.W → Prop, (∀ w, negBoxOp F Q w ↔ Q w) → ∀ w, Q w ↔ P w) ∧
          (∀ w, (∀ u, ¬ F.R w u) → ¬ P w))) := by
  sorry

end OMA.S_mo_325702
