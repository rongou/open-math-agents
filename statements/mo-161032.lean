import Mathlib.Init

/-! # Frame correspondences and Barcan formulas for quantified temporal logic
Source: https://mathoverflow.net/questions/161032
Credit: @yhay81

The question considers quantified temporal logics over constant-domain Kripke
frames `(T, R)` with the temporal operators `G` ("always in the future"),
`F` ("sometimes in the future"), `H` ("always in the past"), and
`P` ("sometimes in the past"), together with:
- the Barcan and Converse-Barcan schemas for both `G` and `H`,
- the seriality schemas `G α → F α` and `H α → P α`,
- the transitivity schemas `G α → GG α` and `H α → HH α`,
- the Church–Rosser / confluence schemas `FG α → GF α` and `PH α → HP α`.

We formalize the exact constant-domain validity of the Barcan and
Converse-Barcan schemas for `G` and `H`, together with the exact
first-order Kripke frame correspondences (bi-implications) for all six
temporal axiom schemas on arbitrary frames `(T, R)`.
-/

namespace OMA.S_mo_161032

/-- Future necessity `G φ`: `φ` holds at every future world. -/
def G {T : Type*} (R : T → T → Prop) (φ : T → Prop) (t : T) : Prop :=
  ∀ s : T, R t s → φ s

/-- Future possibility `F φ`: `φ` holds at some future world. -/
def F {T : Type*} (R : T → T → Prop) (φ : T → Prop) (t : T) : Prop :=
  ∃ s : T, R t s ∧ φ s

/-- Past necessity `H φ`: `φ` holds at every past world. -/
def H {T : Type*} (R : T → T → Prop) (φ : T → Prop) (t : T) : Prop :=
  ∀ s : T, R s t → φ s

/-- Past possibility `P φ`: `φ` holds at some past world. -/
def P {T : Type*} (R : T → T → Prop) (φ : T → Prop) (t : T) : Prop :=
  ∃ s : T, R s t ∧ φ s

theorem main :
    ∀ {T D : Type*} (R : T → T → Prop),
      (∀ (α : T → D → Prop) (t : T),
        ((∀ x : D, G R (fun s => α s x) t) ↔ G R (fun s => ∀ x : D, α s x) t) ∧
        ((∀ x : D, H R (fun s => α s x) t) ↔ H R (fun s => ∀ x : D, α s x) t)) ∧
      ((∀ (φ : T → Prop) (t : T), G R φ t → F R φ t) ↔ ∀ t : T, ∃ s : T, R t s) ∧
      ((∀ (φ : T → Prop) (t : T), H R φ t → P R φ t) ↔ ∀ t : T, ∃ s : T, R s t) ∧
      ((∀ (φ : T → Prop) (t : T), G R φ t → G R (G R φ) t) ↔
        ∀ t₁ t₂ t₃ : T, R t₁ t₂ → R t₂ t₃ → R t₁ t₃) ∧
      ((∀ (φ : T → Prop) (t : T), H R φ t → H R (H R φ) t) ↔
        ∀ t₁ t₂ t₃ : T, R t₁ t₂ → R t₂ t₃ → R t₁ t₃) ∧
      ((∀ (φ : T → Prop) (t : T), F R (G R φ) t → G R (F R φ) t) ↔
        ∀ t t₁ t₂ : T, R t t₁ → R t t₂ → ∃ t₃ : T, R t₁ t₃ ∧ R t₂ t₃) ∧
      ((∀ (φ : T → Prop) (t : T), P R (H R φ) t → H R (P R φ) t) ↔
        ∀ t t₁ t₂ : T, R t₁ t → R t₂ t → ∃ t₃ : T, R t₃ t₁ ∧ R t₃ t₂) := by
  sorry

end OMA.S_mo_161032
