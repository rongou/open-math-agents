import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Perm.Basic

/-!
# Cyclic sorting with free rotations and the shortest-route rule

Source: https://mathoverflow.net/questions/290208. Credit: @davidNbreslauer.
A word in the full cycle and the swap of positions 0 and 1 has cost equal to
its number of swaps. Full rotations are free. For each possible rotation of
the target, use the shorter of the two possible routes for each label. At an
antipodal tie keep its ordinary signed difference on the numbered line, as in
the question. Count pairs that cannot traverse the prescribed routes without
crossing. The minimum of these scores is conjectured to be the optimum cost.

For i<j lift both routes to the integer line starting at i and j. The pair
must cross when the final separation is outside the open interval (0,n).
For n≥3, if both separations are inside, a collision-free interleaving exists:
unit steps change the gap by one, and if both signs remain one can choose an
inward step. If just one sign remains the terminal gap bounds that monotone
segment. This expresses the source's verbal definition and corrects the
one-step indexing slip in its displayed interleaving. For n≤2 the minimum
vanishes because every permutation is a rotation. The fixed-target method of
Jerrum (Theoret. Comput. Sci. 36 (1985), 265–289) also allows longer routes.
-/

namespace OMA.S_mo_290208
open Finset

inductive Move | rotate | swap deriving DecidableEq

def step {n : ℕ} (m : Move) (i : Fin (n+1)) : Fin (n+1) :=
  match m with
  | .rotate => ⟨(i.val+1)%(n+1), Nat.mod_lt _ (Nat.succ_pos _)⟩
  | .swap => Equiv.swap 0 (1 : Fin (n+1)) i

def cost (w : List Move) : ℕ := w.count .swap

def realizes {n : ℕ} (w : List Move) (π : Equiv.Perm (Fin (n+1))) : Prop :=
  ∀ i, w.foldl (fun x m => step m x) i = π i

def shortEnd {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (s i : Fin (n+1)) : ℤ :=
  let N : ℤ := n+1
  let y : ℤ := ((π i).val + s.val) % (n+1)
  let d := y-(i.val : ℤ)
  if N < 2*d then y-N else if 2*d < -N then y+N else y

def score {n : ℕ} (π : Equiv.Perm (Fin (n+1))) (s : Fin (n+1)) : ℕ :=
  ∑ i : Fin (n+1), ∑ j : Fin (n+1),
    if i < j ∧ (shortEnd π s j - shortEnd π s i ≤ 0 ∨
       (n:ℤ)+1 ≤ shortEnd π s j - shortEnd π s i) then 1 else 0

def proposed {n : ℕ} (π : Equiv.Perm (Fin (n+1))) : ℕ :=
  (univ : Finset (Fin (n+1))).inf' univ_nonempty (score π)

theorem main : ∀ (n : ℕ) (π : Equiv.Perm (Fin (n+1))),
    IsLeast {k : ℕ | ∃ w : List Move, realizes w π ∧ cost w = k} (proposed π) := by
  sorry

end OMA.S_mo_290208
