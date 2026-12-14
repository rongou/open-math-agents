import Mathlib.Algebra.Group.Defs

/-!
# Higher direct images `R^i f_* O(kE)` of the exceptional divisor of a smooth blowup

Formalization of `mo-201842`: let `f : Bl_Z(X) → X` be the blowup of a smooth
variety `X` along a smooth center `Z` of codimension `c ≥ 2`, with exceptional
divisor `E ≅ ℙ(N_{Z/X}) → Z` (fibers `ℙ^{c-1}` and `O_E(E) ≅ O_E(-1)`).
What are the higher direct images `R^i f_* O(kE)` for all `k ∈ ℤ` and `i ∈ ℕ`,
and in particular for `k = ±1`?

From only three first-principles inputs—(a) the long exact sequence in direct
images induced by `0 → O((m-1)E) → O(mE) → O_E(-m) → 0`, (b) the base case
`R^i f_* O = 0` (`i ≥ 1`) and surjectivity `R^0 f_* O(-nE) ↠ R^0 p_* O_E(n)`
for `n ≥ 0`, and (c) Serre cohomology vanishing on the `ℙ^{c-1}`-bundle
`p : E → Z`—we derive constructively:

1. **Non-negative twists (`k ≥ 0`)**: `R^0 f_* O(kE) ≅ R^0 f_* O ≅ O_X` for all
   `k ≥ 0`, and `R^i f_* O(kE) = 0` for all `i ≥ 1` whenever `0 ≤ k ≤ c - 1`.
   In particular, since `c ≥ 2`, for `k = +1` we obtain `Rf_* O(E) ≅ O_X`.
2. **Non-positive twists (`k = -n ≤ 0`)**: `R^i f_* O(-nE) = 0` for all `i ≥ 1`
   and `n ≥ 0`, together with the exact ideal-filtration sequence
   `0 → R^0 f_* O(-(n+1)E) → R^0 f_* O(-nE) ↠ R^0 p_* O_E(n) → 0`.
   In particular, for `k = -1`, `R^i f_* O(-E) = 0` (`i ≥ 1`) and
   `0 → R^0 f_* O(-E) → R^0 f_* O ↠ R^0 p_* O_E → 0` identifies
   `Rf_* O(-E) ≅ I_Z`.
3. **Global vanishing outside degree `c - 1` and threshold `k ≥ c`**:
   for every `k ∈ ℤ` and every `i ≥ 1` with `i ≠ c - 1`, `R^i f_* O(kE) = 0`;
   for every `m ≥ c`, there is an exact filtration step
   `0 → R^{c-1} f_* O((m-1)E) → R^{c-1} f_* O(mE) → R^{c-1} p_* O_E(-m) → 0`;
   and at the first threshold `k = c`, `R^{c-1} f_* O(cE) ≅ R^{c-1} p_* O_E(-c)`.
-/

namespace OMA.S_mo_201842

/-- An additive group homomorphism. -/
def IsAddHom {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop :=
  ∀ x y : A, f (x + y) = f x + f y

/-- Exactness `ker g = im f` at the middle term `B`. -/
def IsExactAt {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B) (g : B → C) : Prop :=
  ∀ b : B, g b = 0 ↔ ∃ a : A, f a = b

/-- Vanishing of an abelian group (`A = 0`). -/
def IsSubsingletonGroup (A : Type) [AddCommGroup A] : Prop :=
  ∀ x : A, x = 0

/-- Bijective additive group homomorphism (group isomorphism). -/
def IsGroupIso {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A → B) : Prop :=
  IsAddHom f ∧ (∀ a1 a2 : A, f a1 = f a2 → a1 = a2) ∧ (∀ b : B, ∃ a : A, f a = b)

/-- Short exact sequence `0 → A → B → C → 0`. -/
def IsShortExact {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A → B) (g : B → C) : Prop :=
  IsAddHom f ∧ IsAddHom g ∧
  (∀ a1 a2 : A, f a1 = f a2 → a1 = a2) ∧
  IsExactAt f g ∧
  (∀ c : C, ∃ b : B, g b = c)

/-- Long exact sequence of higher direct images associated to
`0 → O((m-1)E) → O(mE) → O_E(-m) → 0`, where `H m i = R^i f_* O(mE)` and
`E m i = R^i p_* O_E(-m)`. -/
def IsBlowupLES (H E : Int → Nat → Type)
    [∀ m i, AddCommGroup (H m i)] [∀ m i, AddCommGroup (E m i)]
    (α : ∀ m i, H (m - 1) i → H m i)
    (β : ∀ m i, H m i → E m i)
    (δ : ∀ m i, E m i → H (m - 1) (i + 1)) : Prop :=
  (∀ m i, IsAddHom (α m i)) ∧
  (∀ m i, IsAddHom (β m i)) ∧
  (∀ m i, IsAddHom (δ m i)) ∧
  (∀ m (a1 a2 : H (m - 1) 0), α m 0 a1 = α m 0 a2 → a1 = a2) ∧
  (∀ m i, IsExactAt (α m i) (β m i)) ∧
  (∀ m i, IsExactAt (β m i) (δ m i)) ∧
  (∀ m i, IsExactAt (δ m i) (α m (i + 1)))

/-- Serre cohomology vanishing for the `ℙ^{c-1}`-bundle `p : E → Z`, where
`E m i = R^i p_* O_E(-m)`. -/
def IsProjectiveFiberVanishing (c : Nat) (E : Int → Nat → Type)
    [∀ m i, AddCommGroup (E m i)] : Prop :=
  (∀ m : Int, 1 ≤ m → IsSubsingletonGroup (E m 0)) ∧
  (∀ (m : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (E m i)) ∧
  (∀ m : Int, m < (c : Int) → IsSubsingletonGroup (E m (c - 1)))

theorem main :
    ∀ (c : Nat) (H E : Int → Nat → Type)
      [∀ m i, AddCommGroup (H m i)] [∀ m i, AddCommGroup (E m i)]
      (α : ∀ m i, H (m - 1) i → H m i)
      (β : ∀ m i, H m i → E m i)
      (δ : ∀ m i, E m i → H (m - 1) (i + 1)),
      2 ≤ c →
      IsBlowupLES H E α β δ →
      IsProjectiveFiberVanishing c E →
      (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 0 i)) →
      (∀ (m : Int) (e : E m 0), m ≤ 0 → ∃ x : H m 0, β m 0 x = e) →
      -- 1. For every k ≥ 0, R^0 f_* O(kE) ≅ R^0 f_* O (via iterated α).
      (∀ n : Nat, ∃ φ : H 0 0 → H (n : Int) 0, IsGroupIso φ) ∧
      -- 2. For every k ≤ c - 1 (including all k ≤ 0 and k = +1) and every i ≥ 1, R^i f_* O(kE) = 0.
      (∀ (k : Int) (i : Nat), k ≤ ((c - 1 : Nat) : Int) → 1 ≤ i → IsSubsingletonGroup (H k i)) ∧
      -- 3. Global vanishing outside degree c - 1: for all k ∈ ℤ and i ≥ 1 with i ≠ c - 1, R^i f_* O(kE) = 0.
      (∀ (k : Int) (i : Nat), 1 ≤ i → i ≠ c - 1 → IsSubsingletonGroup (H k i)) ∧
      -- 4. Special cases k = +1 and k = -1, plus the full negative ideal-filtration sequence.
      (IsGroupIso (α 1 0) ∧
       (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H 1 i)) ∧
       IsShortExact (α 0 0) (β 0 0) ∧
       (∀ i : Nat, 1 ≤ i → IsSubsingletonGroup (H (-1) i)) ∧
       (∀ m : Int, m ≤ 0 → IsShortExact (α m 0) (β m 0))) ∧
      -- 5. Positive threshold k ≥ c: exact filtration step at degree c - 1 and
      -- first non-vanishing isomorphism R^{c-1} f_* O(cE) ≅ R^{c-1} p_* O_E(-c).
      ((∀ m : Int, (c : Int) ≤ m → IsShortExact (α m (c - 1)) (β m (c - 1))) ∧
       IsGroupIso (β (c : Int) (c - 1))) := by
  sorry

end OMA.S_mo_201842
