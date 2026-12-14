import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-!
# Intersections, greedy chunks and the order of a set design

Source: https://mathoverflow.net/questions/212296, Xi Wu, CC BY-SA.
Credit: @davidNbreslauer.

Earlier sets are cut into maximal consecutive chunks whose union meets the
target set in at most the design threshold.  At every nonempty design prefix
the next single set is legal.  The minimum-one fallback in cut makes the
operation total on arbitrary lists.

For every positive a=b+1, one (a+1,a)-design of size m=2^a on 2a+1
points has two orders.  One gives at most a chunks at every position.
In the other, position t (starting from zero) needs at least t/2 chunks,
and the uniform mean is at least m/4.  The design axioms below are explicit.
The mean inequality is written with its denominators cleared.
-/

namespace OMA.S_mo_212296
variable {α : Type*} [DecidableEq α]

def Legal (T : Finset α) (a : ℕ) (L : List (Finset α)) : Prop :=
  ((L.toFinset.biUnion id) ∩ T).card ≤ a

instance (T : Finset α) (a : ℕ) (L : List (Finset α)) : Decidable (Legal T a L) :=
  inferInstanceAs (Decidable (_ ≤ _))


def cut (T : Finset α) (a : ℕ) (L : List (Finset α)) : ℕ :=
  max 1 (Nat.findGreatest (fun k => Legal T a (L.take k)) L.length)


def greedy (T : Finset α) (a : ℕ) (L : List (Finset α)) : List (List (Finset α)) :=
  match L with
  | [] => []
  | x::xs =>
    let n := cut T a (x::xs)
    (x::xs).take n :: greedy T a ((x::xs).drop n)
termination_by L.length
decreasing_by simp only [List.length_drop, List.length_cons]; have ht : 0 < cut T a (x::xs) := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _); omega


abbrev Point (b : ℕ) := Option (Fin b × Bool)

end OMA.S_mo_212296

namespace OMA.S_mo_212296

theorem main :
    ∀ b : ℕ, ∃ D : Finset (Finset (Point (b+1))),
  ∃ good bad : List (Finset (Point (b+1))),
    Fintype.card (Point (b+1)) = 2*(b+1)+1 ∧ D.card = 2^(b+1) ∧
    good.Nodup ∧ bad.Nodup ∧ good.toFinset = D ∧ bad.toFinset = D ∧
    (∀ T ∈ D, T.card = b+2) ∧
    (∀ T ∈ D, ∀ S ∈ D, S ≠ T → (S ∩ T).card ≤ b+1) ∧
    (∀ T ∈ D, ∃ P R, good = P ++ T :: R ∧ (greedy T (b+1) P).length ≤ b+1) ∧
    (∀ t : Fin bad.length, t.val ≤ 2*(greedy bad[t.val] (b+1) (bad.take t.val)).length) ∧
    bad.length^2 ≤ 4*(∑ t : Fin bad.length, (greedy bad[t.val] (b+1) (bad.take t.val)).length) := by
  sorry

end OMA.S_mo_212296
