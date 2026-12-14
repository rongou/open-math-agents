import Mathlib.Logic.Basic

/-!
# Self-Referential Quinean Proof of Löb's Theorem (MO-435287)

Following Andrew Critch's question (MathOverflow 435287), we formalize the exact
possibilities and obstructions for a self-referential Quinean proof of Löb's Theorem:

1. **Syntactic impossibility of literal self-inclusion**: Under any monotone Gödel coding
   of formulas and proof lists (`MonotoneCoding`, witnessed concretely by `stdCoding`),
   no finite proof sequence `p` can contain the self-referential line
   `Prf(code(C), code(p))` as a member.
2. **Failure of the unguarded Henkin-style Quinean template in K4**: In the Hilbert-style
   provability logic `K4` (propositional tautologies + Modus Ponens + Hilbert–Bernays–Löb
   rules D1 Necessitation, D2 Distribution, D3 Positive Introspection), even adding the
   unguarded Quinean premises `H ↔ □H`, `H → □C`, and `□C → C` as global axioms (closed
   under Necessitation) does not derive `C` or `H`, witnessed by Kripke soundness on
   transitive frames and a reflexive countermodel.
3. **Constructive sufficiency of the guarded Quinean template and equivalence with Löb's
   fixed point**: In `K4` with global axioms `Γ`, from `□C → C` and a guarded Quinean
   fixed point `Q ↔ (□Q → □C)` we constructively derive `Q`, `□C`, and `C` (Critch's
   4-step template) without assuming Löb's axiom; moreover `Q` is provably equivalent to
   the standard Löb fixed point `Ψ ↔ (□Ψ → C)`.
4. **GL soundness, strict separation `K4 ⊊ GL`, and Henkin's theorem in GL**: Every
   theorem of `GL` (`K4` + Löb's axiom) is valid on all conversely well-founded transitive
   Kripke frames; Löb's axiom is unprovable in `K4`; and in `GL` any Henkin sentence
   `H ↔ □H` is provable, making the unguarded template succeed precisely once Löb's axiom
   is already available.
-/

namespace OMA.S_mo_435287

/-- Object-level formulas of an arithmetical provability language with an explicit
    proof-code predicate `prf c n` (`n` codes a proof of the formula coded by `c`). -/
inductive ArithFormula : Type where
  | atom : Nat → ArithFormula
  | bot : ArithFormula
  | imp : ArithFormula → ArithFormula → ArithFormula
  | prf : Nat → Nat → ArithFormula
  | box : ArithFormula → ArithFormula
  deriving DecidableEq

/-- A monotone Gödel-style coding of formulas and finite proof sequences. -/
structure MonotoneCoding : Type where
  codeFormula : ArithFormula → Nat
  codeProof : List ArithFormula → Nat
  prf_gt_arg : ∀ c n : Nat, n < codeFormula (ArithFormula.prf c n)
  proof_gt_mem : ∀ (p : List ArithFormula) (φ : ArithFormula),
    φ ∈ p → codeFormula φ < codeProof p

/-- Propositional modal formulas for provability logic (`K4` and `GL`). -/
inductive ModalFormula : Type where
  | atom : Nat → ModalFormula
  | bot : ModalFormula
  | imp : ModalFormula → ModalFormula → ModalFormula
  | box : ModalFormula → ModalFormula
  deriving DecidableEq

/-- Negation `¬φ := φ → ⊥`. -/
def mNot (φ : ModalFormula) : ModalFormula :=
  ModalFormula.imp φ ModalFormula.bot

/-- Biconditional `φ ↔ ψ := ¬((φ → ψ) → ¬(ψ → φ))`. -/
def mIff (φ ψ : ModalFormula) : ModalFormula :=
  mNot (ModalFormula.imp (ModalFormula.imp φ ψ) (mNot (ModalFormula.imp ψ φ)))

/-- Hilbert-style provability logic `K4` extended with a set of global axioms `Γ`
    (closed under Modus Ponens and Necessitation D1). -/
inductive ProvK4With (Γ : ModalFormula → Prop) : ModalFormula → Prop where
  | ax_global {φ} : Γ φ → ProvK4With Γ φ
  | ax_k (φ ψ) : ProvK4With Γ (ModalFormula.imp φ (ModalFormula.imp ψ φ))
  | ax_s (φ ψ χ) :
      ProvK4With Γ
        (ModalFormula.imp
          (ModalFormula.imp φ (ModalFormula.imp ψ χ))
          (ModalFormula.imp (ModalFormula.imp φ ψ) (ModalFormula.imp φ χ)))
  | ax_efq (φ) : ProvK4With Γ (ModalFormula.imp (mNot (mNot φ)) φ)
  | ax_dist (φ ψ) :
      ProvK4With Γ
        (ModalFormula.imp
          (ModalFormula.box (ModalFormula.imp φ ψ))
          (ModalFormula.imp (ModalFormula.box φ) (ModalFormula.box ψ)))
  | ax_four (φ) :
      ProvK4With Γ (ModalFormula.imp (ModalFormula.box φ) (ModalFormula.box (ModalFormula.box φ)))
  | mp {φ ψ} : ProvK4With Γ (ModalFormula.imp φ ψ) → ProvK4With Γ φ → ProvK4With Γ ψ
  | nec {φ} : ProvK4With Γ φ → ProvK4With Γ (ModalFormula.box φ)

/-- Pure Hilbert-style `K4` (no extra global axioms). -/
def ProvK4 (φ : ModalFormula) : Prop :=
  ProvK4With (fun _ => False) φ

/-- Hilbert-style Gödel–Löb provability logic `GL` extended with global axioms `Γ`. -/
inductive ProvGLWith (Γ : ModalFormula → Prop) : ModalFormula → Prop where
  | ax_global {φ} : Γ φ → ProvGLWith Γ φ
  | ax_k (φ ψ) : ProvGLWith Γ (ModalFormula.imp φ (ModalFormula.imp ψ φ))
  | ax_s (φ ψ χ) :
      ProvGLWith Γ
        (ModalFormula.imp
          (ModalFormula.imp φ (ModalFormula.imp ψ χ))
          (ModalFormula.imp (ModalFormula.imp φ ψ) (ModalFormula.imp φ χ)))
  | ax_efq (φ) : ProvGLWith Γ (ModalFormula.imp (mNot (mNot φ)) φ)
  | ax_dist (φ ψ) :
      ProvGLWith Γ
        (ModalFormula.imp
          (ModalFormula.box (ModalFormula.imp φ ψ))
          (ModalFormula.imp (ModalFormula.box φ) (ModalFormula.box ψ)))
  | ax_four (φ) :
      ProvGLWith Γ (ModalFormula.imp (ModalFormula.box φ) (ModalFormula.box (ModalFormula.box φ)))
  | ax_lob (φ) :
      ProvGLWith Γ
        (ModalFormula.imp
          (ModalFormula.box (ModalFormula.imp (ModalFormula.box φ) φ))
          (ModalFormula.box φ))
  | mp {φ ψ} : ProvGLWith Γ (ModalFormula.imp φ ψ) → ProvGLWith Γ φ → ProvGLWith Γ ψ
  | nec {φ} : ProvGLWith Γ φ → ProvGLWith Γ (ModalFormula.box φ)

/-- Pure Hilbert-style `GL` (no extra global axioms). -/
def ProvGL (φ : ModalFormula) : Prop :=
  ProvGLWith (fun _ => False) φ

/-- The three unguarded Critch–Henkin global axioms for atoms `h` and `c`:
    `H ↔ □H`, `H → □C`, and `□C → C`. -/
def CritchUnguardedAxioms (h c : Nat) (φ : ModalFormula) : Prop :=
  φ = mIff (ModalFormula.atom h) (ModalFormula.box (ModalFormula.atom h)) ∨
  φ = ModalFormula.imp (ModalFormula.atom h) (ModalFormula.box (ModalFormula.atom c)) ∨
  φ = ModalFormula.imp (ModalFormula.box (ModalFormula.atom c)) (ModalFormula.atom c)

/-- A Kripke frame `(W, R)`. -/
structure KripkeFrame : Type 1 where
  W : Type
  R : W → W → Prop

/-- Transitivity of a Kripke frame. -/
def KripkeFrame.IsTransitive (F : KripkeFrame) : Prop :=
  ∀ x y z : F.W, F.R x y → F.R y z → F.R x z

/-- Converse well-foundedness (Noetherianity) of a Kripke frame: no infinite ascending
    `R`-chains, equivalently every world is accessible for the converse relation `fun y x => F.R x y`. -/
def KripkeFrame.IsConvWellFounded (F : KripkeFrame) : Prop :=
  WellFounded (fun y x : F.W => F.R x y)

/-- Boolean Kripke forcing relation `M, w ⊨ φ` using decidable propositional valuation. -/
def forces (F : KripkeFrame) (V : Nat → F.W → Prop) : F.W → ModalFormula → Prop
  | w, ModalFormula.atom n => V n w
  | _, ModalFormula.bot => False
  | w, ModalFormula.imp φ ψ => forces F V w φ → forces F V w ψ
  | w, ModalFormula.box φ => ∀ u : F.W, F.R w u → forces F V u φ

/-- A valuation `V` on `F` is classical (every atom has decidable truth at every world). -/
def IsClassicalVal (F : KripkeFrame) (V : Nat → F.W → Prop) : Prop :=
  ∀ (n : Nat) (w : F.W), V n w ∨ ¬V n w

/-- Validity of a modal formula on a Kripke frame across all classical valuations. -/
def ValidOnFrame (F : KripkeFrame) (φ : ModalFormula) : Prop :=
  ∀ (V : Nat → F.W → Prop), IsClassicalVal F V → ∀ w : F.W, forces F V w φ

/-- Main theorem (MO-435287): Self-referential Quinean proofs of Löb's Theorem. -/
theorem main :
    -- Part 1: Syntactic impossibility of literal self-containing proofs under monotone codings
    (Nonempty MonotoneCoding ∧
     ∀ (M : MonotoneCoding) (C : ArithFormula) (p : List ArithFormula),
       ArithFormula.prf (M.codeFormula C) (M.codeProof p) ∉ p) ∧
    -- Part 2: K4 soundness and failure of the unguarded Henkin-style Quinean template in K4
    ((∀ (F : KripkeFrame) (φ : ModalFormula),
        F.IsTransitive → ProvK4 φ → ValidOnFrame F φ) ∧
     (∀ (h c : Nat),
        ¬ProvK4With (CritchUnguardedAxioms h c) (ModalFormula.atom c) ∧
        ¬ProvK4With (CritchUnguardedAxioms h c) (ModalFormula.atom h))) ∧
    -- Part 3: Constructive sufficiency of the guarded Quinean template and equivalence with Löb's fixed point
    (∀ (Γ : ModalFormula → Prop) (C : ModalFormula),
      ProvK4With Γ (ModalFormula.imp (ModalFormula.box C) C) →
      (∀ (Ψ : ModalFormula),
        ProvK4With Γ (ModalFormula.imp Ψ (ModalFormula.imp (ModalFormula.box Ψ) C)) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Ψ) C) Ψ) →
        ProvK4With Γ Ψ ∧ ProvK4With Γ C) ∧
      (∀ (Q : ModalFormula),
        ProvK4With Γ (ModalFormula.imp Q (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C))) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)) Q) →
        ProvK4With Γ Q ∧ ProvK4With Γ (ModalFormula.box C) ∧ ProvK4With Γ C) ∧
      (∀ (Ψ Q : ModalFormula),
        ProvK4With Γ (ModalFormula.imp Ψ (ModalFormula.imp (ModalFormula.box Ψ) C)) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Ψ) C) Ψ) →
        ProvK4With Γ (ModalFormula.imp Q (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C))) →
        ProvK4With Γ (ModalFormula.imp (ModalFormula.imp (ModalFormula.box Q) (ModalFormula.box C)) Q) →
        ProvK4With Γ (mIff Ψ Q))) ∧
    -- Part 4: GL soundness, strict separation K4 ⊊ GL, and Henkin's theorem in GL
    ((∀ (F : KripkeFrame) (φ : ModalFormula),
        F.IsTransitive → F.IsConvWellFounded → ProvGL φ → ValidOnFrame F φ) ∧
     (∀ (p : Nat),
        ProvGL (ModalFormula.imp
          (ModalFormula.box (ModalFormula.imp (ModalFormula.box (ModalFormula.atom p)) (ModalFormula.atom p)))
          (ModalFormula.box (ModalFormula.atom p))) ∧
        ¬ProvK4 (ModalFormula.imp
          (ModalFormula.box (ModalFormula.imp (ModalFormula.box (ModalFormula.atom p)) (ModalFormula.atom p)))
          (ModalFormula.box (ModalFormula.atom p)))) ∧
     (∀ (Γ : ModalFormula → Prop) (H C : ModalFormula),
        ProvGLWith Γ (ModalFormula.imp (ModalFormula.box H) H) →
        ProvGLWith Γ H ∧
        (ProvGLWith Γ (ModalFormula.imp H (ModalFormula.box C)) →
         ProvGLWith Γ (ModalFormula.imp (ModalFormula.box C) C) →
         ProvGLWith Γ C))) := by
  sorry

end OMA.S_mo_435287
