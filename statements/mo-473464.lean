import Mathlib.Data.Set.Lattice

/-!
# Sums and Complete Lattice Structure of Strongly Kripke Complete Modal Logics (mo-473464)

We formalize normal unimodal logics, their arbitrary sums `logicSum ℒ` (the least
normal modal logic containing `⋃₀ ℒ`), Kripke frame semantics, and strong Kripke
completeness:

1. Normal modal logics are closed under arbitrary intersections, and `logicSum ℒ`
   is the least normal modal logic containing every `L ∈ ℒ`.
2. For every Kripke frame `F`, its frame logic `FrameLogic F` is a normal modal
   logic, and `F` is a frame of `logicSum ℒ` iff `F` is a frame of every `L ∈ ℒ`.
3. Soundness: any set of formulas satisfied at a point in a model on a frame of a
   normal modal logic `L` is `L`-consistent.
4. Closure of strongly Kripke complete normal modal logics under finite
   intersections (`Set.univ` and binary `L₁ ∩ L₂`).
5. Complete-lattice criterion: any class `C` of normal modal logics closed under
   `logicSum` has least upper bounds and greatest lower bounds inside `C` for
   every subfamily `S ⊆ C`.
-/

namespace OMA.S_mo_473464

/-- Formulas of the basic unimodal language over countably many propositional variables. -/
inductive Formula : Type
  | atom : ℕ → Formula
  | bot : Formula
  | imp : Formula → Formula → Formula
  | box : Formula → Formula

/-- Uniform substitution of formulas for propositional variables. -/
def Formula.subst (σ : ℕ → Formula) : Formula → Formula
  | .atom n => σ n
  | .bot => .bot
  | .imp φ ψ => .imp (φ.subst σ) (ψ.subst σ)
  | .box φ => .box (φ.subst σ)

/-- Implication chain `[φ₁, ..., φₖ] ↦ (φ₁ → ... → φₖ → ψ)`. -/
def listImp : List Formula → Formula → Formula
  | [], ψ => ψ
  | φ :: Δ, ψ => .imp φ (listImp Δ ψ)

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

/-- The modal logic of all formulas valid on a Kripke frame `F`. -/
def FrameLogic (F : KripkeFrame) : Set Formula :=
  { φ | ValidOnFrame F φ }

/-- A frame `F` is a frame of a logic `L` if every formula in `L` is valid on `F`. -/
def IsFrameOf (L : Set Formula) (F : KripkeFrame) : Prop :=
  ∀ φ ∈ L, ValidOnFrame F φ

/-- Predicate for a normal unimodal logic (closed under classical tautology schemas,
axiom K, modus ponens, necessitation, and uniform substitution). -/
def IsNormalModalLogic (L : Set Formula) : Prop :=
  (∀ φ ψ, Formula.imp φ (Formula.imp ψ φ) ∈ L) ∧
  (∀ φ ψ χ, Formula.imp (Formula.imp φ (Formula.imp ψ χ))
    (Formula.imp (Formula.imp φ ψ) (Formula.imp φ χ)) ∈ L) ∧
  (∀ φ, Formula.imp (Formula.imp (Formula.imp φ .bot) .bot) φ ∈ L) ∧
  (∀ φ ψ, Formula.imp (Formula.box (Formula.imp φ ψ))
    (Formula.imp (Formula.box φ) (Formula.box ψ)) ∈ L) ∧
  (∀ φ ψ, φ ∈ L → Formula.imp φ ψ ∈ L → ψ ∈ L) ∧
  (∀ φ, φ ∈ L → Formula.box φ ∈ L) ∧
  (∀ φ σ, φ ∈ L → φ.subst σ ∈ L)

/-- The sum `⨁ ℒ`: the least normal modal logic containing `⋃₀ ℒ`. -/
def logicSum (ℒ : Set (Set Formula)) : Set Formula :=
  { φ | ∀ K : Set Formula, IsNormalModalLogic K → (∀ L ∈ ℒ, L ⊆ K) → φ ∈ K }

/-- Syntactic derivability `Γ ⊢_L φ` via a finite subset of `Γ`. -/
def Derives (L Γ : Set Formula) (φ : Formula) : Prop :=
  ∃ Δ : List Formula, (∀ ψ ∈ Δ, ψ ∈ Γ) ∧ listImp Δ φ ∈ L

/-- `L`-consistency of a set of formulas `Γ`. -/
def Consistent (L Γ : Set Formula) : Prop :=
  ¬ Derives L Γ .bot

/-- Strong Kripke completeness of a normal modal logic `L`. -/
def StronglyKripkeComplete (L : Set Formula) : Prop :=
  IsNormalModalLogic L ∧
  ∀ Γ : Set Formula, Consistent L Γ →
    ∃ (F : KripkeFrame) (V : ℕ → F.W → Prop) (w : F.W),
      IsFrameOf L F ∧ ∀ φ ∈ Γ, Forces F V w φ

theorem main :
    (∀ ℒ : Set (Set Formula),
      ((∀ L ∈ ℒ, IsNormalModalLogic L) → IsNormalModalLogic (⋂₀ ℒ)) ∧
      IsNormalModalLogic (logicSum ℒ) ∧
      (∀ L ∈ ℒ, L ⊆ logicSum ℒ) ∧
      (∀ K : Set Formula, IsNormalModalLogic K → (∀ L ∈ ℒ, L ⊆ K) → logicSum ℒ ⊆ K)) ∧
    (∀ F : KripkeFrame,
      IsNormalModalLogic (FrameLogic F) ∧
      ∀ ℒ : Set (Set Formula), IsFrameOf (logicSum ℒ) F ↔ ∀ L ∈ ℒ, IsFrameOf L F) ∧
    (∀ (L Γ : Set Formula) (F : KripkeFrame) (V : ℕ → F.W → Prop) (w : F.W),
      IsNormalModalLogic L → IsFrameOf L F → (∀ φ ∈ Γ, Forces F V w φ) →
      Consistent L Γ) ∧
    (StronglyKripkeComplete Set.univ ∧
      ∀ L₁ L₂ : Set Formula,
        StronglyKripkeComplete L₁ → StronglyKripkeComplete L₂ →
        StronglyKripkeComplete (L₁ ∩ L₂)) ∧
    (∀ C : Set (Set Formula),
      (∀ L ∈ C, IsNormalModalLogic L) →
      (∀ S : Set (Set Formula), S ⊆ C → logicSum S ∈ C) →
      ∀ S : Set (Set Formula), S ⊆ C →
        (∃ supL ∈ C, (∀ L ∈ S, L ⊆ supL) ∧ (∀ K ∈ C, (∀ L ∈ S, L ⊆ K) → supL ⊆ K)) ∧
        (∃ infL ∈ C, (∀ L ∈ S, infL ⊆ L) ∧ (∀ K ∈ C, (∀ L ∈ S, K ⊆ L) → K ⊆ infL))) := by
  sorry

end OMA.S_mo_473464
