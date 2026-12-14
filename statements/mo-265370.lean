import Mathlib

/-!
# The Grundy function of the binary matrix coin-turning game

Source: Gro-Tsen, https://mathoverflow.net/questions/265370 (CC BY-SA 3.0).
Credit: @saphitv

Bit i*n+j records the coin in row i and column j. The source's bottommost,
then rightmost, changed coin is therefore the highest changed bit. Write the
nim-value of each one-head board on its square. The proposed algorithm computes
these labels in order and takes their bitwise XOR on the occupied squares.
This specializes the standard coin-turning decomposition to the rank restriction.
-/

namespace OMA.S_mo_265370

def board (n mask : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  fun i j => if mask.testBit (i.val * n + j.val) then 1 else 0

/-- A binary matrix of rank d has exactly 2^d distinct output vectors. -/
def allowed (n r mask : ℕ) : Bool :=
  decide ((Finset.univ.image (board n mask).mulVec).card ≤ 2^r)

/-- The least nonnegative integer absent from a finite set of options. -/
def mex (s : Finset ℕ) : ℕ := Nat.find (Infinite.exists_notMem_finset s)

/-- The label list is stored highest bit first. -/
def xorValue : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a :: tail, x =>
    if x < 2^tail.length then xorValue tail x
    else a ^^^ xorValue tail (x - 2^tail.length)

/-- Only a one-head board needs a new mex calculation. Every smaller option
uses labels already computed for earlier squares. -/
def labels (n r : ℕ) : ℕ → List ℕ
  | 0 => []
  | k+1 =>
    let prev := labels n r k
    let targets := (Finset.range (2^k)).filter (fun y => allowed n r (2^k ^^^ y))
    mex (targets.image (xorValue prev)) :: prev

/-- The two defining conditions for a Grundy value: a move cannot keep it
unchanged, and every smaller nonnegative value is reachable in one move. -/
def IsGrundy (n r : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ x < 2^(n*n),
    (∀ y < x, (board n (x ^^^ y)).rank ≤ r → g y ≠ g x) ∧
    (∀ v < g x, ∃ y < x, (board n (x ^^^ y)).rank ≤ r ∧ g y = v)

theorem main : ∀ n r : ℕ, 1 ≤ r →
    IsGrundy n r (xorValue (labels n r (n*n))) := by
  sorry

end OMA.S_mo_265370
