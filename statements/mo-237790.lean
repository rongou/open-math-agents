import Mathlib.Logic.Basic

/-!
# MathOverflow 237790: Weakest Axiom Systems for Löb's Derivability Conditions

We formalize the proof-theoretic structure of Löb's derivability conditions (`D1`–`D3`),
their sufficiency for Löb's theorem and Gödel's second incompleteness theorem under
diagonalization, the exact minimality and irredundancy of the modal system `K4`, and the
strictly descending hierarchy of consistent provability systems `GL + □ⁿ⊥`:

1. **Löb's Theorem and Gödel's Second Incompleteness Theorem**: in any classical Hilbert
   system satisfying Löb's derivability conditions (`D1` necessitation, `D2` distribution `K`,
   `D3` provable `Σ₁`-completeness `4`), any diagonal fixed point of `□p → ψ` yields Löb's
   rule (`⊢ □ψ → ψ ⇒ ⊢ ψ`), and any Gödel sentence `γ ↔ ¬□γ` refutes provable consistency
   (`⊢ ¬□⊥ ⇒ ⊢ ⊥`).
2. **Exact Weakest Modal System (`K4`) and Strict Irredundancy of `D1`, `D2`, `D3`, and `GL`**:
   - `K4` is the unique weakest classical axiom system closed under `D1`, `D2`, `D3`.
   - `D3` (`4`) is strictly independent of `D1 + D2` (`K`), separated by a 3-world non-transitive
     Kripke frame.
   - `D2` (`K`) is strictly independent of `D1 + D3`, separated by a 2-world neighborhood model.
   - `D1` (necessitation) is strictly independent of `D2 + D3`, separated by a non-normal model.
   - Löb's axiom `GL` and the refutation of `¬□⊥` are strictly independent of `D1 + D2 + D3`
     alone (without diagonalization), separated by a 1-world reflexive transitive frame.
3. **Consistency of `GL` and Infinite Strictly Descending Chain of Consistent Systems**:
   the bounded-depth provability systems `GL_n = GL + □ⁿ⊥` (`n ≥ 1`) are all consistent and
   satisfy `D1`–`D3` and Löb's axiom, forming an infinite strictly descending chain
   `GL₁ ⊋ GL₂ ⊋ GL₃ ⊋ ⋯ ⊋ GL` witnessed by finite irreflexive transitive Kripke frames.
-/

namespace OMA.S_mo_237790

/-- Propositional modal formulas for provability logic (`⊥`, atoms, implication, `□`). -/
inductive Form where
  | bot : Form
  | atom : Nat → Form
  | imp : Form → Form → Form
  | box : Form → Form
  deriving DecidableEq

/-- Iterated provability operator `□ⁿ φ`. -/
def boxIter : Nat → Form → Form
  | 0, φ => φ
  | n + 1, φ => Form.box (boxIter n φ)

/-- Hilbert-style classical modal proof system with optional necessitation (`D1`) and axiom set `ax`. -/
inductive Prov (nec : Bool) (ax : Form → Prop) : Form → Prop where
  | ax_rule {φ} : ax φ → Prov nec ax φ
  | pl1 {φ ψ} : Prov nec ax (Form.imp φ (Form.imp ψ φ))
  | pl2 {φ ψ χ} :
      Prov nec ax
        (Form.imp (Form.imp φ (Form.imp ψ χ))
          (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))
  | pl3 {φ} : Prov nec ax (Form.imp (Form.imp (Form.imp φ Form.bot) Form.bot) φ)
  | mp {φ ψ} : Prov nec ax (Form.imp φ ψ) → Prov nec ax φ → Prov nec ax ψ
  | nec_rule {φ} : nec = true → Prov nec ax φ → Prov nec ax (Form.box φ)

/-- Distribution axiom schema `K` (`D2`: `□(φ → ψ) → (□φ → □ψ)`). -/
def isAxiomK (φ : Form) : Prop :=
  ∃ a b, φ = Form.imp (Form.box (Form.imp a b)) (Form.imp (Form.box a) (Form.box b))

/-- Transitivity / provable `Σ₁`-completeness schema `4` (`D3`: `□φ → □□φ`). -/
def isAxiom4 (φ : Form) : Prop :=
  ∃ a, φ = Form.imp (Form.box a) (Form.box (Form.box a))

/-- Löb's axiom schema `GL` (`□(□φ → φ) → □φ`). -/
def isAxiomGL (φ : Form) : Prop :=
  ∃ a, φ = Form.imp (Form.box (Form.imp (Form.box a) a)) (Form.box a)

/-- Axioms of `K4` (`D2` and `D3`). -/
def axK4 (φ : Form) : Prop := isAxiomK φ ∨ isAxiom4 φ

/-- Axioms of Gödel–Löb provability logic `GL` (`K`, `4`, and Löb's schema). -/
def axGL (φ : Form) : Prop := isAxiomK φ ∨ isAxiom4 φ ∨ isAxiomGL φ

/-- Axioms of the bounded-depth extension `GL_n = GL + □ⁿ⊥`. -/
def axGLn (n : Nat) (φ : Form) : Prop := axGL φ ∨ φ = boxIter n Form.bot

/-- Abstract closure predicate for a classical provability relation satisfying Löb's
derivability conditions `D1`, `D2`, and `D3`. -/
def satisfiesLobDerivability (T : Form → Prop) : Prop :=
  (∀ φ ψ, T (Form.imp φ (Form.imp ψ φ))) ∧
  (∀ φ ψ χ, T (Form.imp (Form.imp φ (Form.imp ψ χ))
    (Form.imp (Form.imp φ ψ) (Form.imp φ χ)))) ∧
  (∀ φ, T (Form.imp (Form.imp (Form.imp φ Form.bot) Form.bot) φ)) ∧
  (∀ φ ψ, T (Form.imp φ ψ) → T φ → T ψ) ∧
  (∀ φ, T φ → T (Form.box φ)) ∧
  (∀ φ ψ, T (Form.imp (Form.box (Form.imp φ ψ)) (Form.imp (Form.box φ) (Form.box ψ)))) ∧
  (∀ φ, T (Form.imp (Form.box φ) (Form.box (Form.box φ))))

theorem main :
    -- (1a) Löb's theorem from D1-D3 + diagonal fixed point φ ↔ (□φ → ψ)
    (∀ (T : Form → Prop), satisfiesLobDerivability T →
      ∀ φ ψ : Form,
        T (Form.imp φ (Form.imp (Form.box φ) ψ)) →
        T (Form.imp (Form.imp (Form.box φ) ψ) φ) →
        T (Form.imp (Form.box ψ) ψ) →
        T ψ) ∧
    -- (1b) Gödel's second incompleteness theorem from D1-D3 + Gödel sentence γ ↔ ¬□γ
    (∀ (T : Form → Prop), satisfiesLobDerivability T →
      ∀ γ : Form,
        T (Form.imp γ (Form.imp (Form.box γ) Form.bot)) →
        T (Form.imp (Form.imp (Form.box γ) Form.bot) γ) →
        T (Form.imp (Form.box Form.bot) Form.bot) →
        T Form.bot) ∧
    -- (2a) K4 is the exact weakest classical system satisfying D1, D2, and D3
    (satisfiesLobDerivability (Prov true axK4) ∧
      ∀ (T : Form → Prop), satisfiesLobDerivability T →
        ∀ φ, Prov true axK4 φ → T φ) ∧
    -- (2b) Strict irredundancy of D3 (4), D2 (K), D1 (Nec), and GL / diagonalization
    (¬ Prov true isAxiomK (Form.imp (Form.box (Form.atom 0)) (Form.box (Form.box (Form.atom 0))))) ∧
    (¬ Prov true isAxiom4
      (Form.imp (Form.box (Form.imp (Form.atom 0) (Form.atom 1)))
        (Form.imp (Form.box (Form.atom 0)) (Form.box (Form.atom 1))))) ∧
    (¬ Prov false axK4 (Form.box (Form.imp Form.bot Form.bot))) ∧
    (¬ Prov true axK4
      (Form.imp (Form.box (Form.imp (Form.box (Form.atom 0)) (Form.atom 0)))
        (Form.box (Form.atom 0)))) ∧
    (¬ Prov true axK4 (Form.imp (Form.imp (Form.box Form.bot) Form.bot) Form.bot)) ∧
    -- (3) Consistency of GL and infinite strictly descending chain GL₁ ⊋ GL₂ ⊋ ⋯ ⊋ GL
    (satisfiesLobDerivability (Prov true axGL) ∧
      ¬ Prov true axGL Form.bot ∧
      (∀ n : Nat,
        satisfiesLobDerivability (Prov true (axGLn (n + 1))) ∧
        ¬ Prov true (axGLn (n + 1)) Form.bot ∧
        (∀ φ, Prov true axGL φ → Prov true (axGLn (n + 1)) φ) ∧
        (∀ φ, Prov true (axGLn (n + 1)) φ → Prov true (axGLn n) φ) ∧
        Prov true (axGLn n) (boxIter n Form.bot) ∧
        ¬ Prov true (axGLn (n + 1)) (boxIter n Form.bot) ∧
        ¬ Prov true axGL (boxIter n Form.bot))) := by
  sorry

end OMA.S_mo_237790
