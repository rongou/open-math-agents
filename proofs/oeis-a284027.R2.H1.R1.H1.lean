import OMAReductions.R_oeis_a284027_R2_H1_R1

-- Step oeis-a284027.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a284027.R2.H1.R1
-- Credit: @MatEE404
-- H1 := the cell (2, 1) of Rule 782 is on at generation 25.
-- Proof: the state after t steps equals its background value outside the square [-t, t]^2. A window
-- evaluator (list of rows plus background) is proved equal to cell 782 by induction on t, and the
-- kernel evaluates the window at generation 25.

namespace OMA.A284027Window

open OMA.S_oeis_a284027

/-- The local rule of Wolfram code 782 on the von Neumann neighbourhood. -/
def rule (c n1 n2 n3 n4 : Bool) : Bool :=
  Nat.testBit 782 (c.toNat + 2 * (n1.toNat + n2.toNat + n3.toNat + n4.toNat))

/-- Read a state stored as the square `[-r, r] × [-r, r]` plus a background value `b`. -/
def get (g : List (List Bool)) (r : ℕ) (b : Bool) (i j : ℤ) : Bool :=
  if -(r : ℤ) ≤ i ∧ i ≤ r ∧ -(r : ℤ) ≤ j ∧ j ≤ r then
    (g.getD (i + r).toNat []).getD (j + r).toNat b
  else b

/-- One step of the automaton, producing the square of radius `r + 1`. -/
def step (g : List (List Bool)) (r : ℕ) (b : Bool) : List (List Bool) :=
  (List.range (2 * r + 3)).map fun (a : ℕ) => (List.range (2 * r + 3)).map fun (c : ℕ) =>
    rule (get g r b ((a : ℤ) - ((r : ℤ) + 1)) ((c : ℤ) - ((r : ℤ) + 1)))
      (get g r b ((a : ℤ) - ((r : ℤ) + 1) + 1) ((c : ℤ) - ((r : ℤ) + 1)))
      (get g r b ((a : ℤ) - ((r : ℤ) + 1) - 1) ((c : ℤ) - ((r : ℤ) + 1)))
      (get g r b ((a : ℤ) - ((r : ℤ) + 1)) ((c : ℤ) - ((r : ℤ) + 1) + 1))
      (get g r b ((a : ℤ) - ((r : ℤ) + 1)) ((c : ℤ) - ((r : ℤ) + 1) - 1))

/-- The state after `t` steps: the square of radius `t` and the background value. -/
def state : ℕ → List (List Bool) × Bool
  | 0 => ([[true]], false)
  | t + 1 => (step (state t).1 t (state t).2,
      rule (state t).2 (state t).2 (state t).2 (state t).2 (state t).2)

theorem getD_map_range {α : Type} (f : ℕ → α) (n k : ℕ) (d : α) (hk : k < n) :
    ((List.range n).map f).getD k d = f k := by
  rw [List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem get_out {g : List (List Bool)} {r : ℕ} {b : Bool} {i j : ℤ}
    (h : ¬ (-(r : ℤ) ≤ i ∧ i ≤ r ∧ -(r : ℤ) ≤ j ∧ j ≤ r)) : get g r b i j = b := by
  unfold get
  rw [if_neg h]

theorem get_in {g : List (List Bool)} {r : ℕ} {b : Bool} {i j : ℤ}
    (h : -(r : ℤ) ≤ i ∧ i ≤ r ∧ -(r : ℤ) ≤ j ∧ j ≤ r) :
    get g r b i j = (g.getD (i + r).toNat []).getD (j + r).toNat b := by
  unfold get
  rw [if_pos h]

theorem getD_getD_step (g : List (List Bool)) (r : ℕ) (b d : Bool) (a c : ℕ)
    (ha : a < 2 * r + 3) (hc : c < 2 * r + 3) :
    ((step g r b).getD a []).getD c d =
      rule (get g r b ((a : ℤ) - ((r : ℤ) + 1)) ((c : ℤ) - ((r : ℤ) + 1)))
        (get g r b ((a : ℤ) - ((r : ℤ) + 1) + 1) ((c : ℤ) - ((r : ℤ) + 1)))
        (get g r b ((a : ℤ) - ((r : ℤ) + 1) - 1) ((c : ℤ) - ((r : ℤ) + 1)))
        (get g r b ((a : ℤ) - ((r : ℤ) + 1)) ((c : ℤ) - ((r : ℤ) + 1) + 1))
        (get g r b ((a : ℤ) - ((r : ℤ) + 1)) ((c : ℤ) - ((r : ℤ) + 1) - 1)) := by
  unfold step
  rw [getD_map_range _ _ _ _ ha, getD_map_range _ _ _ _ hc]

theorem cell_succ (t : ℕ) (i j : ℤ) :
    cell 782 (t + 1) i j = rule (cell 782 t i j) (cell 782 t (i + 1) j) (cell 782 t (i - 1) j)
      (cell 782 t i (j + 1)) (cell 782 t i (j - 1)) := rfl

theorem key : ∀ t : ℕ, ∀ i j : ℤ, cell 782 t i j = get (state t).1 t (state t).2 i j := by
  intro t
  induction t with
  | zero =>
    intro i j
    show decide (i = 0 ∧ j = 0) = get [[true]] 0 false i j
    by_cases h : (-((0 : ℕ) : ℤ) ≤ i ∧ i ≤ ((0 : ℕ) : ℤ) ∧ -((0 : ℕ) : ℤ) ≤ j ∧ j ≤ ((0 : ℕ) : ℤ))
    · have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi
      subst hj
      decide
    · rw [get_out h]
      have : ¬ (i = 0 ∧ j = 0) := by omega
      simp [this]
  | succ t ih =>
    intro i j
    rw [cell_succ, ih, ih, ih, ih, ih]
    show _ = get (step (state t).1 t (state t).2) (t + 1)
      (rule (state t).2 (state t).2 (state t).2 (state t).2 (state t).2) i j
    generalize (state t).1 = g
    generalize (state t).2 = b
    by_cases h : (-((t + 1 : ℕ) : ℤ) ≤ i ∧ i ≤ ((t + 1 : ℕ) : ℤ) ∧
        -((t + 1 : ℕ) : ℤ) ≤ j ∧ j ≤ ((t + 1 : ℕ) : ℤ))
    · obtain ⟨a, rfl⟩ : ∃ a : ℕ, i = (a : ℤ) - ((t : ℤ) + 1) :=
        ⟨(i + ((t : ℤ) + 1)).toNat, by omega⟩
      obtain ⟨c, rfl⟩ : ∃ c : ℕ, j = (c : ℤ) - ((t : ℤ) + 1) :=
        ⟨(j + ((t : ℤ) + 1)).toNat, by omega⟩
      have ha : a < 2 * t + 3 := by omega
      have hc : c < 2 * t + 3 := by omega
      have e1 : ((a : ℤ) - ((t : ℤ) + 1) + ((t + 1 : ℕ) : ℤ)).toNat = a := by omega
      have e2 : ((c : ℤ) - ((t : ℤ) + 1) + ((t + 1 : ℕ) : ℤ)).toNat = c := by omega
      rw [get_in h, e1, e2, getD_getD_step _ _ _ _ _ _ ha hc]
    · have h0 : ¬ (-(t : ℤ) ≤ i ∧ i ≤ t ∧ -(t : ℤ) ≤ j ∧ j ≤ t) := by omega
      have h1 : ¬ (-(t : ℤ) ≤ i + 1 ∧ i + 1 ≤ t ∧ -(t : ℤ) ≤ j ∧ j ≤ t) := by omega
      have h2 : ¬ (-(t : ℤ) ≤ i - 1 ∧ i - 1 ≤ t ∧ -(t : ℤ) ≤ j ∧ j ≤ t) := by omega
      have h3 : ¬ (-(t : ℤ) ≤ i ∧ i ≤ t ∧ -(t : ℤ) ≤ j + 1 ∧ j + 1 ≤ t) := by omega
      have h4 : ¬ (-(t : ℤ) ≤ i ∧ i ≤ t ∧ -(t : ℤ) ≤ j - 1 ∧ j - 1 ≤ t) := by omega
      rw [get_out h, get_out h0, get_out h1, get_out h2, get_out h3, get_out h4]

end OMA.A284027Window

theorem OMA.solution : OMA.R_oeis_a284027_R2_H1_R1.H1 := by
  unfold OMA.R_oeis_a284027_R2_H1_R1.H1
  rw [OMA.A284027Window.key]
  decide +kernel
