import OMAReductions.R_oeis_a401905_R1

/-!
This splits minimality in A401905 into the two binary deficit tests and a
separation lemma. The tests and separation argument come from Alper
Ferudun's notes on A400972, Sections 7 and 8:
https://oeis.org/A400972/a400972.txt

We use fusion induction to exclude the interval. The separation lemma with
the lower deficit set to zero handles the case when both inputs exceed 2.
-/

namespace OMA.R_oeis_a401905_R1_H2_R1

open OMA.S_oeis_a401905

/-- The binary deficit restrictions up to 5/2. Bit positions are positive and
strictly increasing. The upper rule starts at the second bit and follows the
capacity indices. A missing bit terminates the chain without a length bound. -/
def H1 : Prop :=
  let binaryPositions (positions : List ℕ) : Prop :=
    positions.Pairwise (· < ·) ∧ ∀ e ∈ positions, 0 < e
  let binaryValue (positions : List ℕ) : ℚ :=
    (positions.map fun e => 1 / (2 : ℚ) ^ e).sum
  let lowerDeficit (x : ℚ) : Prop :=
    x = 0 ∨ 0 < x ∧ x < 1 / 2 ∧ ∃ p rest,
      binaryPositions (p :: rest) ∧ binaryValue (p :: rest) = x ∧
        (p :: rest).length ≤ p + 2
  let upperDeficit (x : ℚ) : Prop :=
    x = 0 ∨ 0 < x ∧ x ≤ 1 / 2 ∧ ∃ p rest,
      let positions := p :: rest
      let capacity : Option ℕ :=
        Nat.rec (some 2) (fun i previous => do
          let index ← previous
          let position ← positions[index - 1]?
          pure (position + 3 + 2 * i - p)) p
      binaryPositions positions ∧ binaryValue positions = x ∧
        ∀ j, capacity = some j → positions.length ≤ j + 1
  (∀ a : ℚ, Fusible a → 3 / 2 < a → a ≤ 2 → lowerDeficit (2 - a)) ∧
    (∀ b : ℚ, Fusible b → 2 ≤ b → b ≤ 5 / 2 → upperDeficit (5 / 2 - b))

/-- Two deficits passing the same tests cannot sum to a value just under 1/2. -/
def H2 : Prop :=
  let binaryPositions (positions : List ℕ) : Prop :=
    positions.Pairwise (· < ·) ∧ ∀ e ∈ positions, 0 < e
  let binaryValue (positions : List ℕ) : ℚ :=
    (positions.map fun e => 1 / (2 : ℚ) ^ e).sum
  let lowerDeficit (x : ℚ) : Prop :=
    x = 0 ∨ 0 < x ∧ x < 1 / 2 ∧ ∃ p rest,
      binaryPositions (p :: rest) ∧ binaryValue (p :: rest) = x ∧
        (p :: rest).length ≤ p + 2
  let upperDeficit (x : ℚ) : Prop :=
    x = 0 ∨ 0 < x ∧ x ≤ 1 / 2 ∧ ∃ p rest,
      let positions := p :: rest
      let capacity : Option ℕ :=
        Nat.rec (some 2) (fun i previous => do
          let index ← previous
          let position ← positions[index - 1]?
          pure (position + 3 + 2 * i - p)) p
      binaryPositions positions ∧ binaryValue positions = x ∧
        ∀ j, capacity = some j → positions.length ≤ j + 1
  ∀ A u : ℚ, lowerDeficit A → upperDeficit u →
    1 / 2 - 1 / 2 ^ 50 < A + u → A + u < 1 / 2 → False

private theorem smallerInputBound {a b δ : ℚ} (h : a ≤ b)
    (hc : (a + b + 1) / 2 < 5 / 2 + δ) : a < 2 + δ := by
  linarith

private theorem upperDeficitBound {a δ : ℚ} (hδ : 0 < δ) (ha : a < 2 + δ) :
    1 / 2 - 2 * δ < 0 + (5 / 2 - a) := by
  linarith

theorem main : H1 → H2 → OMA.R_oeis_a401905_R1.H2 := by
  rintro ⟨hLower, hUpper⟩ hSeparation
  let gap : ℚ := 1 / 2 ^ 51
  let bound : ℚ := 5 / 2 + gap
  let allowed : Set ℚ := {x | Fusible x ∧ (5 / 2 < x → bound ≤ x)}
  have hgap : 0 < gap := by norm_num [gap]
  have hdouble : (1 / 2 ^ 50 : ℚ) = 2 * gap := by norm_num [gap]
  have hzero : (0 : ℚ) ∈ allowed := by
    refine ⟨fun _ hz _ => hz, ?_⟩
    norm_num
  have ordered {a b : ℚ} (ha : a ∈ allowed) (hb : b ∈ allowed)
      (hle : a ≤ b) (hab : |a - b| < 1) : (a + b + 1) / 2 ∈ allowed := by
    have hleft : -1 < a - b := (abs_lt.mp hab).1
    let c : ℚ := (a + b + 1) / 2
    change Fusible c ∧ (5 / 2 < c → bound ≤ c)
    have ha' : Fusible a := ha.1
    have hb' : Fusible b := hb.1
    refine ⟨fun S hz hf => hf a (ha' S hz hf) b (hb' S hz hf) hab, ?_⟩
    intro hc
    by_contra! hcb
    have hc' : c < 5 / 2 + gap := hcb
    have hbc : b < c := by dsimp [c]; linarith
    have hbmax : b ≤ 5 / 2 := by
      by_contra! h
      exact (not_le_of_gt (hbc.trans hcb)) (hb.2 h)
    have hamin : 3 / 2 < a := by dsimp [c] at hc; linarith
    have hamax : a < 2 + gap := smallerInputBound hle hc'
    by_cases ha2 : a ≤ 2
    · have hb2 : 2 ≤ b := by dsimp [c] at hc; linarith
      refine hSeparation (2 - a) (5 / 2 - b) (hLower a ha' hamin ha2)
        (hUpper b hb' hb2 hbmax) ?_ ?_
      · dsimp [c] at hc'
        rw [hdouble]
        linarith
      · dsimp [c] at hc
        linarith
    · have ha2' : 2 < a := lt_of_not_ge ha2
      refine hSeparation 0 (5 / 2 - a) (Or.inl rfl)
        (hUpper a ha' ha2'.le (hle.trans hbmax)) ?_ ?_
      · rw [hdouble]
        exact upperDeficitBound hgap hamax
      · linarith
  have hclosed : ∀ a ∈ allowed, ∀ b ∈ allowed, |a - b| < 1 →
      (a + b + 1) / 2 ∈ allowed := by
    intro a ha b hb hab
    rcases le_total a b with h | h
    · exact ordered ha hb h hab
    · rw [add_comm a b]
      exact ordered hb ha h (by rwa [abs_sub_comm])
  intro x hx
  change Fusible x ∧ 5 / 2 < x at hx
  exact (hx.1 allowed hzero hclosed).2 hx.2

end OMA.R_oeis_a401905_R1_H2_R1