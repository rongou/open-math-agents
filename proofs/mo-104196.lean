import OMAStatements.S_mo_104196
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.Fintype.Pi

/-! The diagonal algebra and Tom Goodwillie's scalar-plus-even algebra
from https://mathoverflow.net/questions/104196. We check their centralizers
by enumerating matrices over `ZMod 4`. -/

open OMA.S_mo_104196
open scoped Matrix

def diagonalGenerators : Finset Mat := {!![1, 0; 0, 0]}
def evenGenerators : Finset Mat := {!![0, 0; 0, 2], !![0, 2; 0, 0]}

def CommutesWith (s : Finset Mat) (x : Mat) : Prop :=
  ∀ y ∈ s, x * y = y * x

instance (s : Finset Mat) : DecidablePred (CommutesWith s) :=
  fun _ => Finset.decidableDforallFinset

abbrev centralizer (s : Finset Mat) := Subalgebra.centralizer (ZMod 4) (s : Set Mat)

theorem mem_centralizer (s : Finset Mat) (x : Mat) :
    x ∈ centralizer s ↔ CommutesWith s x := by
  simp [Subalgebra.mem_centralizer_iff, CommutesWith, eq_comm]

theorem maximal (s : Finset Mat) (hs : ∀ x ∈ s, CommutesWith s x)
    (hc : ∀ x y : {x // CommutesWith s x}, x.val * y.val = y.val * x.val) :
    MaxCommutative (centralizer s) := by
  refine ⟨fun x hx y hy => hc ⟨x,(mem_centralizer s x).mp hx⟩ ⟨y,(mem_centralizer s y).mp hy⟩, fun B hB hcomm => le_antisymm ?_ hB⟩
  exact fun x hx => (mem_centralizer s x).mpr fun y hy => hcomm x hx y (hB ((mem_centralizer s y).mpr (hs y hy)))

theorem card_centralizer (s : Finset Mat) :
    Nat.card (centralizer s) = Fintype.card {x // CommutesWith s x} := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight (mem_centralizer s)), Nat.card_eq_fintype_card]

set_option maxRecDepth 4096 in
theorem OMA.solution : type_of% @OMA.S_mo_104196.main := by
  refine ⟨centralizer diagonalGenerators, centralizer evenGenerators, ?_, ?_, ?_, ?_⟩
  · exact maximal diagonalGenerators (by decide +kernel) (by decide +kernel)
  · exact maximal evenGenerators (by decide +kernel) (by decide +kernel)
  · rw [card_centralizer]
    decide +kernel
  · rw [card_centralizer]
    decide +kernel
