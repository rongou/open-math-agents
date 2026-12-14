import Mathlib.Data.Fintype.Card

/-!
# Aperiodic SFTs vs. Substitution Subshifts (MO 452473)

We formalize the exact structural separation between 1D subshifts of finite type (SFTs),
minimal constant-length substitution subshifts, and 2D strongly aperiodic constant-length
substitution subshifts asked in MathOverflow 452473:

1. **1D SFT Periodicity Theorem (De Bruijn / Pigeonhole obstruction)**: Every nonempty
   1-dimensional SFT `X ⊆ α^ℤ` of window length `L ≥ 1` over a finite alphabet `α` contains
   a periodic configuration of period `1 ≤ p ≤ |α|^(L - 1)`. Consequently, no nonempty 1D
   SFT is aperiodic, so no 1D substitution subshift can equal an aperiodic SFT.
2. **Thue-Morse Constant-Length Substitution Subshift (resolving the 1D minimality question)**:
   The primitive constant-length-2 Thue-Morse substitution `0 ↦ 01`, `1 ↦ 10` defines a
   nonempty, shift-invariant, **minimal** (uniformly recurrent) 1D subshift `X_TM ⊆ Bool^ℤ`
   in which every configuration is overlap-free, hence **completely aperiodic** (refuting the
   claim that every 1D minimal subshift contains a periodic sequence). Combining (1) and (2),
   `X_TM` is not a 1D SFT for any window length `L ≥ 1`.
3. **2D Constant-Length Substitution Subshift**: The 2D constant-shape `2 × 2` product
   Thue-Morse substitution subshift `X_TM² ⊆ (Bool × Bool)^(ℤ × ℤ)` is nonempty and
   **strongly aperiodic** (no configuration admits any nonzero period vector `(p, q) ∈ ℤ²`).
-/

namespace OMA.S_mo_452473

/-- A 1D subshift of finite type (SFT) of window length `L` defined by an allowed set of
length-`L` words. -/
def IsSFT1D {α : Type*} (L : ℕ) (allowed : Set (Fin L → α)) (X : Set (ℤ → α)) : Prop :=
  X = { x : ℤ → α | ∀ n : ℤ, (fun i : Fin L => x (n + i.val)) ∈ allowed }

/-- A 1D configuration `x : ℤ → α` is periodic if it admits a positive period `p > 0`. -/
def IsPeriodic1D {α : Type*} (x : ℤ → α) : Prop :=
  ∃ p : ℕ, 0 < p ∧ ∀ n : ℤ, x (n + p) = x n

/-- A 1D configuration `x : ℤ → α` is overlap-free if it contains no factor of the form `c u c u c`
(i.e. no `m ∈ ℤ`, `p > 0` with `x (m + i) = x (m + p + i)` for all `0 ≤ i ≤ p`). -/
def IsOverlapFree {α : Type*} (x : ℤ → α) : Prop :=
  ∀ (m : ℤ) (p : ℕ), 0 < p → ∃ i : ℕ, i ≤ p ∧ x (m + i) ≠ x (m + p + i)

/-- The Thue-Morse sequence `t : ℕ → Bool` defined by binary parity (`t(2n) = t(n)`,
`t(2n+1) = !t(n)`). -/
def thueMorse : ℕ → Bool
  | 0 => false
  | n + 1 =>
    if (n + 1) % 2 = 0 then thueMorse ((n + 1) / 2)
    else !thueMorse ((n + 1) / 2)

/-- The constant-length-2 Thue-Morse substitution `false ↦ (false, true)`, `true ↦ (true, false)`. -/
def thueMorseSubst (b : Bool) : Fin 2 → Bool :=
  fun i => if i.val = 0 then b else !b

/-- The 1D Thue-Morse substitution subshift: bi-infinite sequences whose finite factors all
occur in the Thue-Morse word. -/
def thueMorseSubshift : Set (ℤ → Bool) :=
  { x : ℤ → Bool | ∀ (m : ℤ) (len : ℕ), ∃ k : ℕ, ∀ i : Fin len, x (m + i.val) = thueMorse (k + i.val) }

/-- The 2D constant-shape `2 × 2` product Thue-Morse substitution subshift on `ℤ × ℤ`. -/
def thueMorseSubshift2D : Set (ℤ × ℤ → Bool × Bool) :=
  { x : ℤ × ℤ → Bool × Bool |
    ∃ u ∈ thueMorseSubshift, ∃ v ∈ thueMorseSubshift, ∀ m n : ℤ, x (m, n) = (u m, v n) }

/-- Main theorem for MO 452473:
1. Every nonempty 1D SFT of window length `L ≥ 1` over a finite alphabet contains a periodic
   point of period `1 ≤ p ≤ |α|^(L - 1)`.
2. The Thue-Morse substitution generates `thueMorse` and its subshift `thueMorseSubshift` is
   nonempty, shift-invariant, uniformly recurrent (minimal), overlap-free (aperiodic), and
   therefore not a 1D SFT of any window length `L ≥ 1`.
3. The 2D constant-shape `2 × 2` product Thue-Morse subshift `thueMorseSubshift2D` is nonempty
   and strongly aperiodic (admits no nonzero period vector `(p, q) ∈ ℤ²`). -/
theorem main :
    (∀ (α : Type) [Fintype α] (L : ℕ) (_hL : 1 ≤ L)
      (allowed : Set (Fin L → α)) (X : Set (ℤ → α)),
      IsSFT1D L allowed X → X.Nonempty →
      ∃ y ∈ X, ∃ p : ℕ, 1 ≤ p ∧ p ≤ Fintype.card α ^ (L - 1) ∧
        ∀ n : ℤ, y (n + p) = y n) ∧
    ((∀ n : ℕ, thueMorse (2 * n) = thueMorseSubst (thueMorse n) 0 ∧
        thueMorse (2 * n + 1) = thueMorseSubst (thueMorse n) 1) ∧
      thueMorseSubshift.Nonempty ∧
      (∀ x ∈ thueMorseSubshift, ∀ s : ℤ, (fun n => x (n + s)) ∈ thueMorseSubshift) ∧
      (∀ (k₀ len : ℕ), ∃ B : ℕ, ∀ x ∈ thueMorseSubshift, ∀ m : ℤ,
        ∃ j : ℕ, j < B ∧ ∀ i : Fin len, x (m + j + i.val) = thueMorse (k₀ + i.val)) ∧
      (∀ x ∈ thueMorseSubshift, IsOverlapFree x ∧ ¬ IsPeriodic1D x) ∧
      (∀ (L : ℕ) (_hL : 1 ≤ L) (allowed : Set (Fin L → Bool)),
        ¬ IsSFT1D L allowed thueMorseSubshift)) ∧
    (thueMorseSubshift2D.Nonempty ∧
      ∀ x ∈ thueMorseSubshift2D, ∀ (p q : ℤ), (p ≠ 0 ∨ q ≠ 0) →
        ∃ m n : ℤ, x (m + p, n + q) ≠ x (m, n)) := by
  sorry

end OMA.S_mo_452473
