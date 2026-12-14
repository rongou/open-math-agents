import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Max

/-!
# Enumerating certain solutions to XAX = B

Source: https://mathoverflow.net/questions/127913
Credit: @max-x-x

This formalizes the broad enumeration question. Labels are one-based and
only the stated implication from even labels to odd labels is imposed.
The right hand side ranges over one image choice per cycle of AB,
including each fixed point as its own cycle. It extends those choices
by powers of AB, tests commutation with AB and the square condition on
the representatives, then tests the required conditions on A⁻¹C.
This gives an exact count for arbitrary A and B, including any specified
specialization for which the displayed transpositions define A and AB.
-/

namespace OMA.S_mo_127913

open Equiv Function Finset
open scoped Function

/-- The labels in the source are 1 through n. -/
def EvenToOdd {n : ℕ} (f : Fin n → Fin n) : Prop :=
  ∀ x, (x.val + 1) % 2 = 0 → ((f x).val + 1) % 2 = 1

instance {n : ℕ} (f : Fin n → Fin n) : Decidable (EvenToOdd f) := by
  unfold EvenToOdd
  infer_instance

/-- A single orbit, including the identity on one label. -/
def FullCycle {n : ℕ} (f : Fin n → Fin n) : Prop :=
  0 < n ∧ ∀ x y, ∃ j : Fin n, f^[j.val] x = y

instance {n : ℕ} (f : Fin n → Fin n) : Decidable (FullCycle f) := by
  unfold FullCycle
  infer_instance

def orbit {n : ℕ} (D : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  univ.filter (D.SameCycle x)

def representative {n : ℕ} (D : Perm (Fin n)) (x : Fin n) : Fin n :=
  (orbit D x).min' ⟨x, mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩⟩

def Representatives {n : ℕ} (D : Perm (Fin n)) :=
  {r : Fin n // representative D r = r}

instance {n : ℕ} (D : Perm (Fin n)) : DecidableEq (Representatives D) := by
  unfold Representatives
  infer_instance

instance {n : ℕ} (D : Perm (Fin n)) : Fintype (Representatives D) := by
  unfold Representatives
  infer_instance

def chosenRep {n : ℕ} (D : Perm (Fin n)) (x : Fin n) : Representatives D := by
  refine ⟨representative D x, ?_⟩
  have hx : (orbit D x).Nonempty :=
    ⟨x, mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩⟩
  have h : D.SameCycle x (representative D x) :=
    (mem_filter.mp (min'_mem (orbit D x) hx)).2
  have hs : orbit D (representative D x) = orbit D x := by
    ext y
    simp only [orbit, mem_filter, mem_univ, true_and]
    exact ⟨h.trans, h.symm.trans⟩
  let s : {s : Finset (Fin n) // s.Nonempty} := ⟨orbit D (representative D x), ⟨representative D x,
    mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩⟩⟩
  let t : {s : Finset (Fin n) // s.Nonempty} := ⟨orbit D x, hx⟩
  have hst : s = t := Subtype.ext hs
  exact congrArg (fun u : {s : Finset (Fin n) // s.Nonempty} => u.val.min' u.property) hst

def exponents {n : ℕ} (D : Perm (Fin n)) (x : Fin n) : Finset (Fin n) :=
  univ.filter fun j => (D ^ j.val) (representative D x) = x

def exponent {n : ℕ} (D : Perm (Fin n)) (x : Fin n) : Fin n :=
  (exponents D x).min' (by
    have hx : (orbit D x).Nonempty :=
      ⟨x, mem_filter.mpr ⟨mem_univ _, Perm.SameCycle.rfl⟩⟩
    have h : D.SameCycle (representative D x) x :=
      (mem_filter.mp (min'_mem (orbit D x) hx)).2.symm
    by_cases hr : representative D x ∈ D.support
    · obtain ⟨j, hj, he⟩ := h.exists_pow_eq_of_mem_support hr
      have hn : (D.cycleOf (representative D x)).support.card ≤ n := by
        simpa using card_le_univ (D.cycleOf (representative D x)).support
      exact ⟨⟨j, hj.trans_le hn⟩, mem_filter.mpr ⟨mem_univ _, he⟩⟩
    · have hrx : representative D x = x :=
        h.eq_of_left (by simpa [IsFixedPt, Perm.mem_support] using hr)
      let j : Fin n := ⟨0, Nat.zero_lt_of_lt x.isLt⟩
      exact ⟨j, mem_filter.mpr ⟨mem_univ _, by simp [j, hrx]⟩⟩)

def extend {n : ℕ} (D : Perm (Fin n)) (g : Representatives D → Fin n)
    (x : Fin n) : Fin n :=
  (D ^ (exponent D x).val) (g (chosenRep D x))

def Accepted {n : ℕ} (A B : Perm (Fin n)) (g : Representatives (A * B) → Fin n) : Prop :=
  let D := A * B
  let C := extend D g
  let X := fun x => A.symm (C x)
  Function.Commute C D ∧
    (∀ r : Representatives D, C (C r.val) = D r.val) ∧ EvenToOdd X ∧ FullCycle X

instance {n : ℕ} (A B : Perm (Fin n)) (g : Representatives (A * B) → Fin n) :
    Decidable (Accepted A B g) := by
  unfold Accepted Function.Commute Function.Semiconj
  infer_instance

def Solutions {n : ℕ} (A B : Perm (Fin n)) (X : Perm (Fin n)) : Prop :=
  X * A * X = B ∧ EvenToOdd X ∧ FullCycle X

instance {n : ℕ} (A B X : Perm (Fin n)) : Decidable (Solutions A B X) := by
  unfold Solutions
  infer_instance

theorem main : ∀ {n : ℕ} (A B : Perm (Fin n)),
    ((univ : Finset (Perm (Fin n))).filter (Solutions A B)).card =
      ((univ : Finset (Representatives (A * B) → Fin n)).filter (Accepted A B)).card := by
  sorry

end OMA.S_mo_127913
