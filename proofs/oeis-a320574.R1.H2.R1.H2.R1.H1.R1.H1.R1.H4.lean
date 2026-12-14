import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

-- Credit: @mathceo

noncomputable section
/-! Arithmetic underlying the exact H2 interval test. This file only imports
`Init` so that the numerical work can be checked before loading the board library. -/

namespace H2ExactCore

structure State where
  squares : Nat
  reached : Nat
  collisions : Nat
deriving DecidableEq

def step (s : State) (a : Nat) : State :=
  let sq := s.squares ||| (1 <<< (a*a))
  let row := sq <<< (a*a)
  ⟨sq,s.reached ||| row,s.collisions ||| (s.reached &&& row)⟩

def scan : Nat → State
  | 0 => ⟨0,0,0⟩
  | k+1 => step (scan k) (k+1)

def advance (start : Nat) (s : State) : Nat → State
  | 0 => s
  | k+1 => step (advance start s k) (start+k+1)

theorem advance_scan (start width : Nat) :
    advance start (scan start) width = scan (start+width) := by
  induction width with
  | zero => rfl
  | succ w ih => exact congrArg (fun z => step z (start+w+1)) ih

def pattern (L : Nat) : Nat := ((1 <<< (16*L))-1)/65535

def read (Q M P g k : Nat) : Nat :=
  let u := min k (g-1)
  let keep := Q ^^^ (Q &&& (M >>> (g^2)))
  let a := keep % (1 <<< (u^2+1))
  (a &&& P)%65535 + ((a >>> 1) &&& P)%65535 +
    ((a >>> 4) &&& P)%65535 + ((a >>> 9) &&& P)%65535

def row (X Y h : Nat) (readPrefix : Nat → Nat → Nat) (g f : Nat) : Bool :=
  if f=0 then true else (List.range ((X-1)/h+1)).all fun j =>
    let old := 2*((Y-g+1)/2)
    decide (f≤((readPrefix g (j*h)-old) + (readPrefix g (X-(j+1)*h)-old))-3)

def check (X Y h Q M P : Nat) (floor : Nat → Nat) : Bool :=
  (List.range X).all (fun g => row X Y h (read Q M P) g (floor g)) &&
    decide (3*Y < ((List.range X).map floor).sum)

end H2ExactCore
end

noncomputable section
namespace H2SwapIntervalCore

def floor (X : Nat) (rows : Array Nat) (g : Nat) : Nat :=
  rows.getD (X - 1 - g) 0

/-- The bit masks count unique positive representations with both legs below Y. -/
def valid (X Y width : Nat) (rows : Array Nat) : Bool :=
  let K := Y - 1
  let state := H2ExactCore.scan K
  let pattern := H2ExactCore.pattern (K * K / 16 + 1)
  H2ExactCore.check X Y width state.squares state.collisions pattern (floor X rows)

end H2SwapIntervalCore
end

noncomputable section
namespace H2SwapBounds85
def rows : Array Nat := #[38,30,23,23,40,13,18,13,15,18,3,0,7,0,12,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 85 85 1 rows = true := by decide +kernel
end H2SwapBounds85
end

noncomputable section
namespace H2SwapBounds86
def rows : Array Nat := #[38,38,24,23,19,37,9,19,9,14,13,3,0,7,0,12]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 86 86 1 rows = true := by decide +kernel
end H2SwapBounds86
end

noncomputable section
namespace H2SwapBounds87
def rows : Array Nat := #[33,37,35,25,18,19,34,7,15,9,10,13,0,0,4,0,9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 87 87 1 rows = true := by decide +kernel
end H2SwapBounds87
end

noncomputable section
namespace H2SwapBounds88
def rows : Array Nat := #[35,33,33,34,19,19,16,35,4,14,6,11,10,0,0,4,0,10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 88 88 1 rows = true := by decide +kernel
end H2SwapBounds88
end

noncomputable section
namespace H2SwapBounds89
def rows : Array Nat := #[32,33,28,34,31,15,13,17,26,5,11,5,8,10,0,0,1,0,6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 89 89 1 rows = true := by decide +kernel
end H2SwapBounds89
end

noncomputable section
namespace H2SwapBounds90
def rows : Array Nat := #[29,31,30,25,31,32,12,14,12,27,0,12,2,7,7,0,0,2,0,7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 90 90 1 rows = true := by decide +kernel
end H2SwapBounds90
end

noncomputable section
namespace H2SwapBounds91
def rows : Array Nat := #[48,30,27,31,19,31,28,12,10,13,21,0,7,3,5,7,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 91 91 1 rows = true := by decide +kernel
end H2SwapBounds91
end

noncomputable section
namespace H2SwapBounds92
def rows : Array Nat := #[32,49,22,28,27,18,26,29,7,11,10,22,0,7,0,5,4,0,0,0,0,4]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 92 92 1 rows = true := by decide +kernel
end H2SwapBounds92
end

noncomputable section
namespace H2SwapBounds93
def rows : Array Nat := #[33,31,46,22,18,27,15,26,26,5,6,10,19,0,3,0,1,5,0,0,0,0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 93 93 1 rows = true := by decide +kernel
end H2SwapBounds93
end

noncomputable section
namespace H2SwapBounds94
def rows : Array Nat := #[36,34,27,47,19,18,18,15,23,27,0,6,6,19,0,3,0,2,2,0,0,0,0,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 94 94 1 rows = true := by decide +kernel
end H2SwapBounds94
end

noncomputable section
namespace H2SwapBounds95
def rows : Array Nat := #[37,37,30,28,43,18,15,19,6,24,23,0,2,6,16,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 95 95 1 rows = true := by decide +kernel
end H2SwapBounds95
end

noncomputable section
namespace H2SwapBounds96
def rows : Array Nat := #[48,38,33,29,24,43,13,15,14,6,18,24,0,2,3,16,0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 96 96 1 rows = true := by decide +kernel
end H2SwapBounds96
end

noncomputable section
namespace H2SwapBounds97
def rows : Array Nat := #[41,49,32,34,25,23,40,12,12,13,3,19,19,0,0,3,13]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 97 97 1 rows = true := by decide +kernel
end H2SwapBounds97
end

noncomputable section
namespace H2SwapBounds98
def rows : Array Nat := #[34,41,41,33,29,22,19,41,7,12,7,3,14,19,0,0,0,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 98 98 1 rows = true := by decide +kernel
end H2SwapBounds98
end

noncomputable section
namespace H2SwapBounds99
def rows : Array Nat := #[39,26,36,37,27,23,19,14,35,3,9,3,0,10,15,0,0,0,10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 99 100 1 rows = true := by decide +kernel
end H2SwapBounds99
end

noncomputable section
namespace H2SwapBounds101
def rows : Array Nat := #[43,33,34,21,31,29,22,20,14,6,31,0,5,0,0,7,10,0,0,0,7]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 101 102 1 rows = true := by decide +kernel
end H2SwapBounds101
end

noncomputable section
namespace H2SwapBounds103
def rows : Array Nat := #[39,29,41,35,27,22,27,30,18,17,11,7,27,0,1,1,0,7,7,0,0,0,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 103 103 1 rows = true := by decide +kernel
end H2SwapBounds103
end

noncomputable section
namespace H2SwapBounds104
def rows : Array Nat := #[38,40,25,40,31,28,13,28,24,19,14,10,4,27,0,2,0,0,4,8,0,0,0,6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 104 104 1 rows = true := by decide +kernel
end H2SwapBounds104
end

noncomputable section
namespace H2SwapBounds105
def rows : Array Nat := #[41,36,37,25,35,32,25,11,20,25,14,15,7,5,23,0,0,0,0,4,5,0,0,0,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 105 105 1 rows = true := by decide +kernel
end H2SwapBounds105
end

noncomputable section
namespace H2SwapBounds106
def rows : Array Nat := #[46,33,30,31,17,29,26,20,8,17,21,7,11,3,1,20,0,0,0,0,1,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 106 107 1 rows = true := by decide +kernel
end H2SwapBounds106
end

noncomputable section
namespace H2SwapBounds108
def rows : Array Nat := #[35,36,42,34,24,29,14,31,24,19,1,18,18,7,7,4,0,21,0,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 108 108 1 rows = true := by decide +kernel
end H2SwapBounds108
end

noncomputable section
namespace H2SwapBounds109
def rows : Array Nat := #[48,29,31,39,31,20,22,7,24,17,13,0,13,14,3,2,0,0,18]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 109 110 1 rows = true := by decide +kernel
end H2SwapBounds109
end

noncomputable section
namespace H2SwapBounds111
def rows : Array Nat := #[54,36,45,26,25,32,28,17,18,4,19,11,7,0,10,11,0,0,0,0,15]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 111 112 1 rows = true := by decide +kernel
end H2SwapBounds111
end

noncomputable section
namespace H2SwapBounds113
def rows : Array Nat := #[47,41,51,32,41,19,20,30,23,10,15,1,16,8,3,0,7,8,0,0,0,0,11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 113 114 1 rows = true := by decide +kernel
end H2SwapBounds113
end

noncomputable section
namespace H2SwapBounds115
def rows : Array Nat := #[39,29,45,32,45,25,39,17,12,25,21,7,9,0,14,5,1,0,4,5,0,0,0,0,9]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 115 116 1 rows = true := by decide +kernel
end H2SwapBounds115
end

noncomputable section
namespace H2SwapBounds117
def rows : Array Nat := #[44,44,35,26,40,26,42,18,33,12,9,22,18,2,6,0,10,1,0,0,1,1,0,0,0,0,6]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 117 118 1 rows = true := by decide +kernel
end H2SwapBounds117
end

noncomputable section
namespace H2SwapBounds119
def rows : Array Nat := #[45,43,38,40,31,21,33,24,39,13,29,8,3,19,13,0,3,0,8,0,0,0,0,0,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 119 120 1 rows = true := by decide +kernel
end H2SwapBounds119
end

noncomputable section
namespace H2SwapBounds121
def rows : Array Nat := #[58,34,31,40,29,35,20,18,20,18,27,8,20,5,0,17,5,0,0,0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 121 123 1 rows = true := by decide +kernel
end H2SwapBounds121
end

noncomputable section
namespace H2SwapBounds124
def rows : Array Nat := #[38,38,35,54,29,27,23,20,23,18,8,18,9,23,1,18,0,0,10,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 124 126 1 rows = true := by decide +kernel
end H2SwapBounds124
end

noncomputable section
namespace H2SwapBounds127
def rows : Array Nat := #[49,43,41,32,29,29,46,24,18,19,13,21,5,4,10,5,16,0,11,0,0,8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 127 129 1 rows = true := by decide +kernel
end H2SwapBounds127
end

noncomputable section
namespace H2SwapBounds130
def rows : Array Nat := #[47,42,30,41,31,35,24,21,16,44,16,12,11,9,15,3,0,7,0,11,0,8,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 130 132 1 rows = true := by decide +kernel
end H2SwapBounds130
end

noncomputable section
namespace H2SwapBounds133
def rows : Array Nat := #[48,37,49,42,27,25,31,29,26,17,9,12,34,12,3,7,2,11,0,0,0,0,4,0,1,0,0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 133 135 1 rows = true := by decide +kernel
end H2SwapBounds133
end

noncomputable section
namespace H2SwapBounds136
def rows : Array Nat := #[64,39,39,38,29,41,30,19,14,23,16,15,10,4,5,27,5,0,0,0,5]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 136 139 1 rows = true := by decide +kernel
end H2SwapBounds136
end

noncomputable section
namespace H2SwapBounds140
def rows : Array Nat := #[36,42,35,38,55,30,30,29,13,33,22,9,9,15,9,6,3,0,0,21]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 140 143 1 rows = true := by decide +kernel
end H2SwapBounds140
end

noncomputable section
namespace H2SwapBounds144
def rows : Array Nat := #[36,38,39,55,28,34,23,25,46,20,17,22,4,26,11,2,0,8,4,0,0,0,0,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 144 147 1 rows = true := by decide +kernel
end H2SwapBounds144
end

noncomputable section
namespace H2SwapBounds148
def rows : Array Nat := #[55,43,53,40,28,31,29,45,15,23,17,14,38,13,7,12,0,19,3,0,0,1,0,0,0,0,0,8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 148 151 1 rows = true := by decide +kernel
end H2SwapBounds148
end

noncomputable section
namespace H2SwapBounds152
def rows : Array Nat := #[35,64,34,39,39,24,38,33,15,21,15,37,0,16,4,6,25,4,0,5,0,13,0,0,0,0,0,0,0,0,0,2]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 152 156 1 rows = true := by decide +kernel
end H2SwapBounds152
end

noncomputable section
namespace H2SwapBounds157
def rows : Array Nat := #[52,55,46,38,40,27,49,26,25,33,14,30,17,5,5,5,26,0,6,0,0,20,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 157 161 1 rows = true := by decide +kernel
end H2SwapBounds157
end

noncomputable section
namespace H2SwapBounds162
def rows : Array Nat := #[47,69,40,42,22,42,40,36,24,32,7,38,12,18,17,5,17,9,0,0,0,21,0,1,0,0,10]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 162 166 1 rows = true := by decide +kernel
end H2SwapBounds162
end

noncomputable section
namespace H2SwapBounds167
def rows : Array Nat := #[41,74,39,32,35,32,54,29,27,15,30,27,19,18,18,1,27,1,6,10,0,9,0,0,0,0,11,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 167 171 1 rows = true := by decide +kernel
end H2SwapBounds167
end

noncomputable section
namespace H2SwapBounds172
def rows : Array Nat := #[61,60,40,59,39,24,54,22,15,26,19,35,13,14,0,18,15,8,5,6,0,18,0,0,0,0,2,0,0,0,0,3]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 172 177 1 rows = true := by decide +kernel
end H2SwapBounds172
end

noncomputable section
namespace H2SwapBounds178
def rows : Array Nat := #[52,53,56,55,29,34,43,47,23,45,22,13,41,10,2,14,6,23,0,3,0,7,6,0,0,0,0,8]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 178 183 1 rows = true := by decide +kernel
end H2SwapBounds178
end

noncomputable section
namespace H2SwapBounds184
def rows : Array Nat := #[49,55,39,66,29,31,31,32,38,34,13,19,19,37,7,32,0,0,25,0,0,4,0,14]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 184 190 1 rows = true := by decide +kernel
end H2SwapBounds184
end

noncomputable section
namespace H2SwapBounds191
def rows : Array Nat := #[71,47,51,38,46,45,29,23,33,19,49,13,10,10,17,21,16,0,4,5,21,0,18,0,0,12,0,0,0,0,1]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 191 198 1 rows = true := by decide +kernel
end H2SwapBounds191
end

noncomputable section
namespace H2SwapBounds199
def rows : Array Nat := #[85,62,73,78,59,43,60,43,72,46,53,35,41,47,29,24,32,18,47,13,7,9,16,20,15,0,3,3,19,0,18,0,0,11]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem checked : H2SwapIntervalCore.valid 199 200 1 rows = true := by decide +kernel
end H2SwapBounds199
end

noncomputable section
namespace H2RadixCount
open Finset

/-- Place the exponents in S in separate radix lanes of s bits. -/
def pack (s : ℕ) (S : Finset ℕ) := ∑ d ∈ S, 2^(s*d)

/-- Since every radix power equals one modulo radix minus one, a bounded
finite cardinality is recovered by a single remainder. -/
theorem pack_mod (s : ℕ) (S : Finset ℕ) (base : 1<2^s) (few : S.card<2^s-1) :
    pack s S % (2^s-1)=S.card := by
  let q := 2^s-1
  have unit : Nat.ModEq q (2^s) 1 := by
    change 2^s%q=1%q
    have eq : 2^s=q+1 := by dsimp [q]; omega
    conv_lhs => rw [eq]
    simp
  have modulus (T : Finset ℕ) : Nat.ModEq q (pack s T) T.card := by
    induction T using Finset.induction_on with
    | empty => simp [pack,Nat.ModEq]
    | @insert a T ha ih =>
      rw [pack,sum_insert ha,card_insert_of_notMem ha,pow_mul, Nat.add_comm T.card]
      have one : Nat.ModEq q ((2^s)^a) 1 := by simpa using unit.pow a
      exact one.add ih
  have done : pack s S%q=S.card%q := modulus S
  exact done.trans (Nat.mod_eq_of_lt few)

private theorem pack_bounded (s : ℕ) (sp : 0< s) (k : ℕ) :
    ∀ (S : Finset ℕ), (∀ d∈S, d< k) →
    pack s S<2^(s*k) ∧
      ∀ i : ℕ, (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  induction k with
  | zero =>
    intro S h
    have E : S=∅ := eq_empty_iff_forall_notMem.mpr (fun d hd => by have := h d hd; omega)
    simp [E,pack]
  | succ k ih =>
    intro S h
    have grow : s*k+1≤ s*(k+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    have bound := Nat.pow_le_pow_right (by decide : 0<2) grow
    by_cases has : k∈S
    · let T := S.erase k
      have small : ∀ d∈T, d< k := by
        intro d hd
        obtain ⟨ne,old⟩ := mem_erase.mp hd
        have := h d old
        omega
      obtain ⟨below,bits⟩ := ih T small
      have eq : pack s S=pack s T+2^(s*k) := by
        have e : insert k T=S := insert_erase has
        conv_lhs => rw [← e,pack,sum_insert (notMem_erase _ _),Nat.add_comm]
        rfl
      refine ⟨?_,?_⟩
      · rw [eq]
        rw [pow_succ] at bound
        omega
      · intro i
        rw [eq,← Nat.or_two_pow_eq_add_of_lt below,Nat.testBit_or,Bool.or_eq_true,
          Nat.testBit_two_pow,bits,decide_eq_true_eq]
        constructor
        · rintro (⟨d,hd,e⟩|e)
          · exact ⟨d,(mem_erase.mp hd).2,e⟩
          · exact ⟨k,has,e⟩
        · rintro ⟨d,hd,e⟩
          by_cases same : d=k
          · exact Or.inr (same ▸ e)
          · exact Or.inl ⟨d,mem_erase.mpr ⟨same,hd⟩,e⟩
    · obtain ⟨lo,bits⟩ := ih S (fun d hd => by
        have := h d hd
        have ne : d≠k := by rintro rfl; exact has hd
        omega)
      exact ⟨lo.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega)),bits⟩

theorem pack_bits (s : ℕ) (sp : 0< s) (S : Finset ℕ) (i : ℕ) :
    (pack s S).testBit i=true ↔ ∃ d∈S, s*d=i := by
  exact (pack_bounded s sp (S.sup id+1) S (fun d hd =>
    Nat.lt_succ_of_le (le_sup (f := id) hd))).2 i

/-- An arbitrary independently computed integer with exactly these
occupied bit positions has the same single-remainder cardinality. -/
theorem read_count {s m : ℕ} (sp : 0< s) (S : Finset ℕ)
    (support : ∀ i, m.testBit i=true ↔ ∃ d∈S, s*d=i) (few : S.card<2^s-1) :
    m%(2^s-1)=S.card := by
  have eq : m=pack s S := Nat.eq_of_testBit_eq (fun i => Bool.eq_iff_iff.mpr
    ((support i).trans (pack_bits s sp S i).symm))
  exact eq ▸ pack_mod s S (by omega) few

end H2RadixCount
end

noncomputable section
namespace OMAHalfTurnPrice

open Finset OMA.S_oeis_a320574

abbrev Edge (n : ℕ) := Fin n × Fin n

def edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

def gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

def label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
  ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

def colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

/-- The extra copy of an antipodal edge pays for its singleton half-turn orbit. -/
def rowFee {n : ℕ} (w : ℕ → ℕ) (e : Edge n) : ℕ :=
  if e.1.val + e.2.val + 1 = n then 2 * w (gap e.1 e.2) else w (gap e.1 e.2)

def rowBudget (n : ℕ) (w : ℕ → ℕ) := ∑ e : Edge n, rowFee w e

private def cost {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) (e : Edge n) :=
  rowFee w e + rowFee w (p e.1, p e.2)

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have a := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at a
  simpa only [Fin.rev_rev] using a.symm

private theorem opposite {n : ℕ} (i j : Fin n) :
    i.val + j.val + 1 = n ↔ j = i.rev := by
  rw [Fin.ext_iff, Fin.val_rev]
  have := i.isLt
  omega

private theorem gap_rev {n : ℕ} (i j : Fin n) : gap j.rev i.rev = gap i j := by
  unfold gap
  rw [Fin.val_rev, Fin.val_rev]
  have := i.isLt
  have := j.isLt
  omega

private theorem fee_swap {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j,i) = rowFee w (i,j) := by simp [rowFee, gap, Nat.add_comm]

private theorem fee_rev {n : ℕ} (w : ℕ → ℕ) (i j : Fin n) :
    rowFee w (j.rev,i.rev) = rowFee w (i,j) := by
  simp only [rowFee, gap_rev, opposite, Fin.rev_rev]
  by_cases h : j = i.rev <;> simp [h, eq_comm]

private theorem label_rev {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i j : Fin n) :
    label p (j.rev,i.rev) = label p (i,j) := by
  have rev (a : Fin n) : ((a.rev : ℕ) : ℤ) = (n : ℤ) - 1 - a := by
    have := a.isLt
    rw [Fin.val_rev]
    omega
  simp only [label, commutes h, rev]
  ring

private theorem oriented_budget {n : ℕ} (p : Equiv.Perm (Fin n)) (w : ℕ → ℕ) :
    (∑ e ∈ edges n, cost p w e) ≤ rowBudget n w := by
  let E := edges n
  let R := E.image Prod.swap
  have dis : Disjoint E R := by
    rw [Finset.disjoint_left]
    intro e he hr
    obtain ⟨⟨i,j⟩, h, rfl⟩ := mem_image.mp hr
    exact (mem_filter.mp he).2.not_gt (mem_filter.mp h).2
  have same : (∑ e ∈ R, cost p w e) = ∑ e ∈ E, cost p w e := by
    rw [show R = E.image Prod.swap from rfl, sum_image (fun _ _ _ _ eq => Prod.swap_injective eq)]
    apply sum_congr rfl
    rintro ⟨i,j⟩ _
    simp only [cost, Prod.swap, fee_swap w j i, fee_swap w (p j) (p i)]
  have le : (∑ e ∈ E ∪ R, cost p w e) ≤ ∑ e : Edge n, cost p w e :=
    sum_le_sum_of_subset (subset_univ _)
  rw [sum_union dis, same] at le
  have perm := (p.prodCongr p).sum_comp (rowFee w)
  change (∑ e : Edge n, rowFee w (p e.1,p e.2)) = rowBudget n w at perm
  simp only [cost, sum_add_distrib, perm] at le
  change (∑ e ∈ E, (rowFee w e + rowFee w (p e.1,p e.2))) ≤ rowBudget n w
  rw [sum_add_distrib]
  change _ ≤ (∑ e : Edge n, rowFee w e) + rowBudget n w at le
  unfold rowBudget at *
  omega

/-- Sum of the prices of distinct distances in the actual OMA board.
The kernel checks the budget uniformly in the board size and all weights. -/
theorem price_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ) (price : ℤ → ℕ)
    (valid : ∀ i j : Fin n, i < j →
      price (label p (i,j)) ≤ w (gap i j) + w (gap (p i) (p j))) :
    2 * (∑ d ∈ colors p, price d) ≤ rowBudget n w := by
  have paid (d : ℤ) (hd : d ∈ colors p) :
      2 * price d ≤ ∑ e ∈ (edges n).filter (fun e => label p e = d), cost p w e := by
    obtain ⟨⟨i,j⟩, he, rfl⟩ := mem_image.mp hd
    have ij : i < j := (mem_filter.mp he).2
    let S := (edges n).filter (fun e => label p e = label p (i,j))
    have mem : (i,j) ∈ S := mem_filter.mpr ⟨he,rfl⟩
    have lower := valid i j ij
    by_cases anti : j = i.rev
    · change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      have c : cost p w (i,j) = 2*w (gap i j) + 2*w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,commutes h,if_true]
      exact (by omega : 2 * price (label p (i,j)) ≤ cost p w (i,j)) |>.trans
        (single_le_sum (f := cost p w) (fun a _ => Nat.zero_le _) mem)
    · have mirror : (j.rev,i.rev) ∈ S := mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_univ _,Fin.rev_lt_rev.mpr ij⟩,label_rev h i j⟩
      have ne : (i,j) ≠ (j.rev,i.rev) := fun eq => anti (congrArg Prod.snd eq)
      have sub : {(i,j),(j.rev,i.rev)} ⊆ S := by
        intro e he'
        rcases mem_insert.mp he' with rfl | tail
        · exact mem
        · simp only [mem_singleton] at tail
          exact tail ▸ mirror
      have two := sum_le_sum_of_subset (f := cost p w) sub
      rw [sum_insert (by simpa using ne), sum_singleton] at two
      have mc : cost p w (j.rev,i.rev) = cost p w (i,j) := by
        simp only [cost,commutes h,fee_rev]
      rw [mc] at two
      have pn : p j ≠ (p i).rev := fun eq => anti (p.injective (eq.trans (commutes h i).symm))
      have c : cost p w (i,j) = w (gap i j) + w (gap (p i) (p j)) := by
        simp only [cost,rowFee,opposite,anti,pn,if_false]
      rw [c] at two
      change 2 * price (label p (i,j)) ≤ ∑ e ∈ S, cost p w e
      omega
  have bound := sum_le_sum paid
  rw [sum_fiberwise_of_maps_to (s := edges n) (t := colors p)
    (fun e he => mem_image_of_mem (label p) he) (cost p w)] at bound
  simpa only [two_mul, sum_add_distrib] using bound.trans (oriented_budget p w)

theorem label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
    label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
      rw [e]
  simp only [label, Nat.cast_add, Nat.cast_pow, sq]

/-- A finite certificate consists of a penalty on length labels. Every pair of
gaps must pay the threshold from its two weights and its label penalty. Only
the sum of the penalties enters the board-independent upper bound. -/
theorem certificate_bound {n : ℕ} (p : Equiv.Perm (Fin n))
    (h : Fin.revPerm * p * Fin.revPerm = p) (w : ℕ → ℕ)
    (T : ℕ) (penalty : ℤ → ℕ) (bins : Finset ℤ)
    (supported : ∀ d, d ∉ bins → penalty d = 0)
    (valid : ∀ a b : Fin n, 0 < a.val → 0 < b.val →
      T ≤ w a.val + w b.val + penalty ((a.val^2+b.val^2 : ℕ) : ℤ)) :
    2 * (numD n p * T) ≤ rowBudget n w + 2 * ∑ d ∈ bins, penalty d := by
  let price (d : ℤ) := T - penalty d
  have positive (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ve : a.val ≠ b.val := fun eq => ne (Fin.ext eq)
    unfold gap
    omega
  have bound := price_bound p h w price (by
    intro i j ij
    have x := positive i j ij.ne
    have y := positive (p i) (p j) (p.injective.ne ij.ne)
    have cap := valid ⟨_,x.2⟩ ⟨_,y.2⟩ x.1 y.1
    dsimp only at cap
    simp only [price,label_eq]
    omega)
  let ds := colors p
  have cap : ds.card * T ≤ (∑ d ∈ ds, price d) + ∑ d ∈ ds, penalty d := by
    rw [← sum_add_distrib]
    have each (d : ℤ) (_ : d ∈ ds) : T ≤ price d + penalty d := by dsimp [price]; omega
    simpa only [sum_const,smul_eq_mul] using sum_le_sum each
  have ext : (∑ d ∈ ds, penalty d) ≤ ∑ d ∈ bins, penalty d := by
    calc
      _ = ∑ d ∈ ds ∩ bins, penalty d := by
        symm
        exact sum_subset inter_subset_left (by
          intro d hd hn
          exact supported d (fun hb => hn (mem_inter.mpr ⟨hd,hb⟩)))
      _ ≤ _ := sum_le_sum_of_subset inter_subset_right
  change 2 * (ds.card * T) ≤ _
  change 2 * (∑ d ∈ ds, price d) ≤ _ at bound
  omega


end OMAHalfTurnPrice
end

noncomputable section
namespace H1Exceptional

def gap {n : Nat} (u v : Fin n) : Nat :=
  (u.val - v.val) + (v.val - u.val)

def Fits (N a j c L S : Nat) : Prop :=
  L + a + c = N ∧ S + j + c = N

theorem recover {N a j c L S : Nat} (h : Fits N a j c L S) :
    j = a + L - S ∧ c = N - L - a := by
  obtain ⟨hl, hs⟩ := h
  constructor <;> omega

theorem orient {N a j c : Nat} (p : Fin (N+1) → Fin (N+1))
    (hp : ∀ i, p (p i) = i) (aj : a < j)
    (r s : Fin (N+1)) (mr : p r ≠ r) (ms : p s ≠ s)
    (old : Fits N a j c (gap r s) (gap (p r) (p s)) ∨
           Fits N a j c (gap (p r) (p s)) (gap r s)) :
    ∃ u v : Fin (N+1), p u ≠ u ∧ p v ≠ v ∧ u.val < v.val ∧
      u.val + (N - v.val) = a + c ∧
      Fits N a j c (gap u v) (gap (p u) (p v)) := by
  obtain ⟨u, v, mu, mv, h⟩ : ∃ u v, p u ≠ u ∧ p v ≠ v ∧
      Fits N a j c (gap u v) (gap (p u) (p v)) := by
    rcases old with h | h
    · exact ⟨r, s, mr, ms, h⟩
    · exact ⟨p r, p s, by simpa only [hp] using Ne.symm mr,
        by simpa only [hp] using Ne.symm ms, by simpa only [hp] using h⟩
  have hl := h.1
  have hs := h.2
  have pos : 0 < gap u v := by omega
  unfold gap at pos hl
  have bu := u.isLt
  have bv := v.isLt
  by_cases z : u.val < v.val
  · exact ⟨u, v, mu, mv, z, by omega, h⟩
  · exact ⟨v, u, mv, mu, by omega, by omega,
      by simpa only [gap, Nat.add_comm] using h⟩

end H1Exceptional
end

noncomputable section
namespace H1LongRows
open H1Exceptional Finset

def colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
  gap (p ⟨i.val, by have := i.isLt; omega⟩)
      (p ⟨i.val+g, by have := i.isLt; omega⟩)

theorem in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
    (hg : gap r s = g) :
    gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
  have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
      gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have eq : u.val + g = v.val := by unfold gap at h; omega
    let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
    refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
    unfold colLeg
    congr 2
    exact Fin.ext eq
  by_cases order : r.val ≤ s.val
  · exact sorted r s order hg
  · simpa only [gap, Nat.add_comm] using
      sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

/-- Each old protected length can be charged to one of the n-g actual
row pairs of gap g, even when its original witness had column gap g. -/
theorem old_capacity {n g : ℕ} (p : Fin n → Fin n) (inv : ∀ i, p (p i) = i)
    (B : Finset ℕ)
    (protectedLeg : ∀ b ∈ B, ∀ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2 →
      (gap u v = g ∧ gap (p u) (p v) = b) ∨
      (gap u v = b ∧ gap (p u) (p v) = g))
    (old : ∀ b ∈ B, ∃ u v : Fin n,
      gap u v ^ 2 + gap (p u) (p v) ^ 2 = g^2 + b^2) :
    B.card ≤ n-g := by
  classical
  have sub : B ⊆ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    intro b hb
    obtain ⟨u,v,eq⟩ := old b hb
    rcases protectedLeg b hb u v eq with ⟨h,k⟩ | ⟨h,k⟩
    · simpa only [k] using in_row_image p u v h
    · simpa only [inv, h] using in_row_image p (p u) (p v) k
  simpa using (card_le_card sub).trans card_image_le


/-- A half-turn identifies the row pair starting at i with the one
starting at n-g-1-i. This also applies to columns of the inverse board. -/
theorem halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
    (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
      (p u).val + (p v).val + 1 = n) :
    ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
  classical
  let m := (n-g+1)/2
  let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
  have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
      (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
    intro b hb
    obtain ⟨i, _, rfl⟩ := mem_image.mp hb
    by_cases h : i.val < m
    · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
    · have hi := i.isLt
      let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
      refine mem_image.mpr ⟨j,mem_univ _,?_⟩
      have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
      let u : Fin n := ⟨i.val, by omega⟩
      let v : Fin n := ⟨i.val+g, by omega⟩
      let x : Fin n := ⟨(first j).val, by omega⟩
      let y : Fin n := ⟨(first j).val+g, by omega⟩
      have ux := turn u y (by dsimp [u,y]; omega)
      have vx := turn v x (by dsimp [v,x]; omega)
      change gap (p x) (p y) = gap (p u) (p v)
      unfold gap
      omega
  simpa [m] using (card_le_card sub).trans card_image_le

end H1LongRows
end

noncomputable section
namespace H2LongRows

open Finset OMAHalfTurnPrice

private theorem commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
    (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
  have eq := DFunLike.congr_fun h i.rev
  change (p i.rev.rev).rev = p i.rev at eq
  simpa only [Fin.rev_rev] using eq.symm

private theorem turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
    (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
  have hi := i.isLt
  have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
  rw [same,h,Fin.val_rev]
  have := (p i).isLt
  omega

/-- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
theorem old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
    (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
    (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
      gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
      (gap i j = g ∧ gap (p i) (p j) = b) ∨
      (gap i j = b ∧ gap (p i) (p j) = g)) :
    (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
  let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (H1LongRows.colLeg f g)
  have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
    apply p.injective
    rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
  have rowbound := H1LongRows.halfturn_row_capacity (g := g) p (turns p (commutes turn))
  have colbound := H1LongRows.halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
  have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
    intro b hb
    obtain ⟨inB,old⟩ := mem_filter.mp hb
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
    rw [label_eq] at eq
    have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
    rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
    · apply mem_union_left
      rw [← y]
      exact H1LongRows.in_row_image p i j x
    · apply mem_union_right
      rw [← x]
      have found := H1LongRows.in_row_image p.symm (p i) (p j) y
      change H1Exceptional.gap i j ∈ (univ : Finset (Fin (n-g))).image
        (H1LongRows.colLeg p.symm g)
      simpa only [Equiv.symm_apply_apply] using found
  have le := (card_le_card sub).trans (card_union_le _ _)
  change (rows p).card ≤ _ at rowbound
  change (rows p.symm).card ≤ _ at colbound
  omega

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq


def legal {n : ℕ} (x y : Fin n) : Prop :=
  x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

theorem legal_of_exclusions {n : ℕ} {x y : Fin n}
    (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
    legal x y := by
  refine ⟨xy,?_⟩
  rintro i (rfl | rfl)
  · exact fun h => h.elim hx (Ne.symm apart)
  · rintro (eq | eq)
    · apply apart
      simpa only [Fin.rev_rev] using congrArg Fin.rev eq
    · exact hy eq

def view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
  ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

/-- The visible value from the rook moved into row x to an unchanged anchor i
really belongs to the OMA color set of the exchanged board. -/
theorem visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
    (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
  let q := p * Equiv.swap x y
  have hit : label q (x,i) = view p x y i := by
    simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne ix iy]
  rcases lt_or_gt_of_ne ix with lt | gt
  · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
    have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
    exact swap.trans hit
  · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

/-- Interface for long-row interval certificates. Each incidence consists of
one surviving anchor and an absent squared length. Distinctness is needed
only among the anchors counted for the same trial. The conclusion is the
average-gain hypothesis in the submitted second half-turn reduction. -/
theorem interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
    (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
    (allowed : ∀ i ∈ anchors, good i ⊆ trials)
    (ok : ∀ y ∈ trials, legal x y)
    (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
    (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
      y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
    (surplus : 3*trials.card < ∑ i ∈ anchors, (good i).card) :
    ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
  refine ⟨x,trials,ok,surplus.trans_le ?_⟩
  apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
  intro i hi y hy
  obtain ⟨ix,iy,absent⟩ := survive i hi y hy
  exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

end H2LongRows
end

noncomputable section
namespace H2PrimeLegs

private theorem split_prime {p : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

private theorem squares_zero {x y : ℤ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  have hy : y^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  simpa using And.intro hx hy

private theorem positive_reps {a b c d m : ℤ}
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=m) (C : c^2+d^2=m)
    (divisor : m ∣ a*d-b*c ∨ m ∣ a*d+b*c) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ad := mul_pos ha hd
  have bc := mul_pos hb hc
  have dot_le : a*d+b*c ≤ m := by nlinarith only [A,C,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hm : 0< m := by omega
  rcases divisor with hu | hv
  · have zero := Int.eq_zero_of_abs_lt_dvd hu (abs_lt.mpr (by constructor <;> omega))
    have det : (a*c+b*d)^2 + (a*d-b*c)^2 = m*m := by
      calc _ = (a^2+b^2)*(c^2+d^2) := by ring
           _ = _ := by rw [A,C]
    rw [zero] at det
    have prod : (a*c+b*d-m)*(a*c+b*d+m)=0 := by nlinarith only [det]
    have dot : a*c+b*d=m := by
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · have := mul_pos ha hc
        have := mul_pos hb hd
        omega
    have z := squares_zero (x := a-c) (y := b-d) (by nlinarith only [A,C,dot])
    exact Or.inl (by omega)
  · have dot : a*d+b*c=m := by
      by_contra ne
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (lt_of_le_of_ne dot_le ne) hv
      omega
    have z := squares_zero (x := a-d) (y := b-c) (by nlinarith only [A,C,dot])
    exact Or.inr (by omega)

private theorem product_identity {a b c d m : ℤ} (A : a^2+b^2=m) (C : c^2+d^2=m) :
    (a*d-b*c)*(a*d+b*c)=m*(d^2-b^2) := by
  calc _ = (a^2+b^2)*d^2 - b^2*(c^2+d^2) := by ring
       _ = _ := by rw [A,C]; ring

/-- A prime norm has at most one unordered pair of positive legs. -/
theorem prime {a b c d p : ℕ} (hp : Nat.Prime p)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=p) (C : c^2+d^2=p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast C
  have split := split_prime hp ⟨_,product_identity A' C'⟩
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C' split
  exact_mod_cast eq

private theorem even_factors {a b c d m : ℤ} (A : a^2+b^2=2*m) (C : c^2+d^2=2*m) :
    (a*d-b*c)%2=0 ∧ (a*d+b*c)%2=0 := by
  have square (x : ℤ) : x^2%2 = x%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]
  have eqA : (a%2+b%2)%2=0 := by
    rw [← square a,← square b,← Int.add_emod,A]; omega
  have eqC : (c%2+d%2)%2=0 := by
    rw [← square c,← square d,← Int.add_emod,C]; omega
  rw [Int.sub_emod, Int.add_emod (a*d), Int.mul_emod a, Int.mul_emod b]
  have bb : b%2 = a%2 := by omega
  have dd : d%2 = c%2 := by omega
  rw [bb, dd]
  rcases Int.emod_two_eq_zero_or_one a with aa | aa <;>
    rcases Int.emod_two_eq_zero_or_one c with cc | cc <;> simp [aa,cc]

private theorem double_divides {p : ℕ} (odd : p%2=1) {x : ℤ}
    (hx : x%2=0) (div : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
  obtain ⟨k,rfl⟩ := div
  have odd' : (p:ℤ)%2=1 := by exact_mod_cast odd
  rw [Int.mul_emod,odd',one_mul,Int.emod_emod] at hx
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨l,by rw [hl]; ring⟩

/-- The odd prime factor in a twice-prime norm also forces uniqueness.
The determinant and the companion sum are even, so divisibility by p
lifts to divisibility by the complete norm. -/
theorem twice_prime {a b c d p : ℕ} (hp : Nat.Prime p) (odd : p%2=1)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=2*p) (C : c^2+d^2=2*p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=2*p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=2*p := by exact_mod_cast C
  have prod := product_identity A' C'
  have split := split_prime hp (u := (a:ℤ)*d-b*c) (v := (a:ℤ)*d+b*c)
    ⟨2*((d:ℤ)^2-b^2),by rw [prod]; ring⟩
  have even := even_factors A' C'
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C'
    (split.imp (double_divides odd even.1) (double_divides odd even.2))
  exact_mod_cast eq


private theorem mod_four_cases (z : ℕ) : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega

/-- Certificate obligation for a surviving entry of the odd-divisor sieve.
Excluding odd prime factors up to sqrt(2*g^2) suffices; no primality test
on the norm itself is assumed. -/
theorem sieve {g b a c : ℕ} (godd : g%2=1) (bp : 0< b) (bg : b< g)
    (survives : ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (ap : 0< a) (cp : 0< c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  let m := g^2+b^2
  have gp : 0< g := by omega
  have gm : 2 ≤ g := by omega
  have big : 4< m := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self gm, Nat.mul_self_le_mul_self bp]
  have lim : m ≤ 2*g^2 := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self bg.le]
  have primeCore (u : ℕ) (hu : 1< u) (odd : u%2=1) (dv : u∣m) (ub : u≤ m) :
      Nat.Prime u := by
    by_contra composite
    have qp := Nat.minFac_prime (by omega : u≠1)
    have qd := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by
      intro two
      rw [two] at qd
      have := Nat.mod_eq_zero_of_dvd qd
      omega
    exact survives u.minFac qp ne ((Nat.minFac_sq_le_self (by omega) composite).trans
      (ub.trans lim)) (dvd_trans qd dv)
  by_cases even : m%2=0
  · have g4 : g^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases g with h | h | h | h <;> simp [h] <;> omega
    have b4 : b^2%4=0 ∨ b^2%4=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases b with h | h | h | h <;> simp [h]
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

end H2PrimeLegs
end

noncomputable section
namespace H2IntervalCertificate

open Finset OMAHalfTurnPrice H2LongRows

def cols {n : ℕ} (c : Fin n) (B : Finset ℕ) :=
  univ.filter (fun j : Fin n => gap j c ∈ B)

def leftCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => b ≤ c.val)).card
def rightCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => c.val+b < n)).card

private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
  omega

theorem count_columns {n : ℕ} (c : Fin n) (B : Finset ℕ) (pos : ∀ b ∈ B, 0 < b) :
    leftCount c B + rightCount c B ≤ (cols c B).card := by
  let L := (cols c B).filter (fun j => j < c)
  let R := (cols c B).filter (fun j => c < j)
  have left : leftCount c B ≤ L.card := by
    let f (b : ℕ) : Fin n := ⟨c.val-b, by have := c.isLt; omega⟩
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by unfold gap f; simp only; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show (f b).val < c.val by dsimp [f]; omega)⟩
    · intro a ha b hb e
      have := (mem_filter.mp ha).2
      have := (mem_filter.mp hb).2
      have eq := congrArg Fin.val e
      dsimp [f] at eq
      omega
  have right : rightCount c B ≤ R.card := by
    let f (b : ℕ) : Fin n := if h : c.val+b< n then ⟨c.val+b,h⟩ else c
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨inB,bc⟩ := mem_filter.mp hb
      have hp := pos b inB
      have e : gap (f b) c = b := by simp only [f,dif_pos bc,gap]; omega
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
        (show c.val < (f b).val by simp only [f,dif_pos bc]; omega)⟩
    · intro a ha b hb e
      have eq := congrArg Fin.val e
      simp only [f,dif_pos (mem_filter.mp ha).2,dif_pos (mem_filter.mp hb).2] at eq
      omega
  have dis : Disjoint L R := by
    rw [disjoint_left]
    intro j l r
    exact (mem_filter.mp l).2.not_gt (mem_filter.mp r).2
  have sub : L ∪ R ⊆ cols c B := union_subset (filter_subset _ _) (filter_subset _ _)
  have u := card_le_card sub
  rw [card_union_of_disjoint dis] at u
  omega

private theorem view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
    view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
  have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
    by_cases ab : a.val ≤ b.val
    · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
      rw [e]; ring
    · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
      rw [e]
  simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
    Nat.cast_add,Nat.cast_pow]

abbrev Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
  ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
    a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

/-- Every input apart from the quantified board is finite arithmetic independent
of the permutation. Hence one certificate at a size applies to all half-turn
placements of that size. -/
theorem certified {n : ℕ} [NeZero n] (hn : 3 < n)
    (G : Finset (Fin n)) (B : Fin n → Finset ℕ) (floor : Fin n → ℕ)
    (short : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g.val)
    (unique : ∀ g ∈ G, Protected g (B g))
    (lower : ∀ g ∈ G, ∀ c : Fin n, floor g ≤
      ((leftCount c (B g) - 2*((n-g.val+1)/2)) + (rightCount c (B g) - 2*((n-g.val+1)/2))) - 3)
    (surplus : 3*n < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  classical
  let middle : Fin n := ⟨(n-1)/2,by omega⟩
  let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
  let trials := (univ : Finset (Fin n)) \ bad
  let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
  let F (g : Fin n) := B g \ old g
  let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
  have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
    have va := a.isLt
    have vb := b.isLt
    have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
    unfold gap; omega
  have cap (g : Fin n) (hg : g ∈ G) : (old g).card ≤ 2*((n-g.val+1)/2) := by
    apply old_lengths p turn
    intro b hb i j ij e
    have u := boundGap i j ij.ne
    have v := boundGap (p i) (p j) (p.injective.ne ij.ne)
    exact unique g hg b hb _ _ u.1 u.2 v.1 v.2 e
  have legalTrials (y : Fin n) (hy : y ∈ trials) : legal 0 y := by
    have h := (mem_sdiff.mp hy).2
    simp only [bad,mem_insert,mem_singleton,not_or] at h
    apply legal_of_exclusions _ _ (Ne.symm h.1) h.2.1
    · intro eq
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev,Fin.val_zero] at e; omega
    · intro eq
      apply h.2.2
      apply Fin.ext
      have e := congrArg Fin.val eq
      simp only [Fin.val_rev] at e
      have := y.isLt
      dsimp [middle]; omega
  have facts (g y : Fin n) (hy : y ∈ good g) :
      gap (p y) (p g) ∈ F g := by
    obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
    subst y
    simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
  have counts (g : Fin n) (hg : g ∈ G) : floor g ≤ (good g).card := by
    have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
    have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
    change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
    change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
    have C := count_columns (p g) (F g) (fun b hb => (short g hg b (mem_sdiff.mp hb).1).1)
    have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
    have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
    have inter : (((cols (p g) (F g)).image p.symm) ∩ bad).card ≤ bad.card :=
      card_le_card inter_subset_right
    have bsize : bad.card ≤ 3 :=
      (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
    have f := lower g hg (p g)
    have o := cap g hg
    change floor g ≤ (((cols (p g) (F g)).image p.symm) \ bad).card
    omega
  apply interval_trials p 0 G trials good
  · intro g _ y hy
    exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
  · exact legalTrials
  · intro g hg y hy
    obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
    have small := short g hg _ hb
    refine ⟨?_,?_,?_⟩
    · intro eq; subst g; simp at small
    · intro eq; subst y; simp [gap] at small
    · rw [view_zero]
      exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
  · intro y _ g hg t ht gy ty e
    have gb := (mem_sdiff.mp (facts g y gy)).1
    have tb := (mem_sdiff.mp (facts t y ty)).1
    have gs := short g hg _ gb
    have ts := short t ht _ tb
    rw [view_zero,view_zero] at e
    have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
      exact_mod_cast e.symm
    rcases unique g hg _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
    · exact Fin.ext h.1.symm
    · omega
  · have tc : trials.card ≤ n := (card_le_card (subset_univ trials)).trans (by simp)
    exact (Nat.mul_le_mul_left 3 tc).trans_lt (surplus.trans_le (sum_le_sum counts))


/-- A single table works across an interval. Unique representations are
checked only in the box below Y. The two prefix counts use an X-column
subinterval containing the anchor, and the budget uses the upper endpoint. -/
theorem interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (unique : ∀ g ∈ G, ∀ b ∈ B g, ∀ a c : ℕ, 0 < a → a < Y → 0 < c → c < Y →
      a^2+c^2=g^2+b^2 → (a=g ∧ c=b) ∨ (a=b ∧ c=g))
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  let S := univ.filter (fun g : Fin n => g.val ∈ G)
  have total : (∑ g ∈ S, floor g.val) = ∑ g ∈ G, floor g := by
    apply sum_bij (fun g _ => g.val)
    · exact fun _ hg => (mem_filter.mp hg).2
    · exact fun _ _ _ _ eq => Fin.ext eq
    · intro b hb
      let g : Fin n := ⟨b,lt_of_lt_of_le (gsmall b hb) lo⟩
      exact ⟨g,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
    · intro _ _; rfl
  apply certified (lt_of_lt_of_le start lo) S (fun g => B g.val) (fun g => floor g.val)
      (fun g hg => legs g.val (mem_filter.mp hg).2) _ _ _ p turn
  · intro g hg b hb a c ap an cp cn eq
    exact unique g.val (mem_filter.mp hg).2 b hb a c ap (an.trans_le hi) cp (cn.trans_le hi) eq
  · intro g hg c
    let k := min c.val (X-1)
    have hx : k < X := by dsimp [k]; omega
    have L : ((B g.val).filter (fun b => b ≤ k)).card ≤ leftCount c (B g.val) := by
      apply card_le_card
      intro b hb
      exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.trans (min_le_left _ _)⟩
    have R : ((B g.val).filter (fun b => b ≤ X-1-k)).card ≤ rightCount c (B g.val) := by
      apply card_le_card
      intro b hb
      obtain ⟨inB,bt⟩ := mem_filter.mp hb
      refine mem_filter.mpr ⟨inB,?_⟩
      have := c.isLt
      dsimp [k] at bt; omega
    have floorBound := lower g.val (mem_filter.mp hg).2 k hx
    omega
  · rw [total]
    exact (Nat.mul_le_mul_left 3 hi).trans_lt surplus


/-- Odd-divisor sieving certifies the uniqueness premise independently of the
upper coordinate bound. The remaining interval inputs are integer counts. -/
theorem sieved_interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
    (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
    (gsmall : ∀ g ∈ G, g < X) (odd : ∀ g ∈ G, g%2=1)
    (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
    (sieved : ∀ g ∈ G, ∀ b ∈ B g, ∀ q : ℕ, Nat.Prime q → q≠2 →
      q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
      (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
       + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
    (surplus : 3*Y < ∑ g ∈ G, floor g)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply interval start lo hi G B floor gsmall legs _ lower surplus p turn
  intro g hg b hb a c ap _ cp _ eq
  obtain ⟨bp,bg⟩ := legs g hg b hb
  exact H2PrimeLegs.sieve (odd g hg) bp bg (sieved g hg b hb) ap cp eq


/-- The conservative floor used in the 201–1,000,000 interval certificate
fits the half-turn floor even when rounding adds one old length per side. -/
theorem old_floor_le {L R mid both q excluded : ℕ}
    (oneSide : mid ≤ max L R) (twoSides : both ≤ L+R) (reserve : 4 ≤ excluded) :
    max (mid-q) (both-2*q) - (excluded+1) ≤
      ((L-2*((q+1)/2)) + (R-2*((q+1)/2))) - 3 := by
  omega

end H2IntervalCertificate
end

noncomputable section
/-! Replay an interval table using upper-triangular rows of squared norms.
A bit in the collision mask marks equal norms arising from different
larger legs. Numerical witnesses are independent of the permutation. -/
namespace H2IntervalReplay
open Finset OMAHalfTurnPrice H2LongRows

structure State where
  squares : ℕ
  reached : ℕ
  collisions : ℕ
deriving DecidableEq

def step (s : State) (a : ℕ) : State :=
  let sq := s.squares ||| (1 <<< (a*a))
  let row := sq <<< (a*a)
  ⟨sq,s.reached ||| row,s.collisions ||| (s.reached &&& row)⟩

def scan : ℕ → State
  | 0 => ⟨0,0,0⟩
  | k+1 => step (scan k) (k+1)

private theorem square_hit {b k : ℕ} (bp : 0< b) (bk : b≤ k) :
    (scan k).squares.testBit (b*b) := by
  induction k with
  | zero => omega
  | succ k ih =>
    simp only [scan,step,Nat.testBit_or,Bool.or_eq_true]
    by_cases e : b=k+1
    · subst b
      right
      simp [Nat.one_shiftLeft]
    · exact Or.inl (ih (by omega))

private theorem current_row {a b : ℕ} (bp : 0< b) (ba : b≤ a) :
    ((scan a).squares <<< (a*a)).testBit (a^2+b^2) := by
  rw [Nat.testBit_shiftLeft,pow_two,pow_two]
  simp [square_hit bp ba]

private theorem reached_hit {a b k : ℕ} (bp : 0< b) (ba : b≤ a) (ak : a≤ k) :
    (scan k).reached.testBit (a^2+b^2) := by
  induction k with
  | zero => omega
  | succ k ih =>
    change ((scan k).reached ||| ((scan (k+1)).squares <<< ((k+1)*(k+1)))).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    by_cases e : a=k+1
    · subst a; exact Or.inr (current_row bp ba)
    · exact Or.inl (ih (by omega))

private theorem collision_persists {k j d : ℕ} (hi : k≤ j)
    (h : (scan k).collisions.testBit d) : (scan j).collisions.testBit d := by
  induction j with
  | zero =>
    cases k with
    | zero => exact h
    | succ k => omega
  | succ j ih =>
    by_cases e : k=j+1
    · simpa [← e] using h
    · simp only [scan,step,Nat.testBit_or,Bool.or_eq_true]
      exact Or.inl (ih (by omega))

private theorem collision_hit {a b g c k : ℕ} (bp : 0< b) (ba : b≤ a)
    (cp : 0< c) (cg : c≤ g) (ag : a< g) (gk : g≤ k) (eq : a^2+b^2=g^2+c^2) :
    (scan k).collisions.testBit (g^2+c^2) := by
  apply collision_persists gk
  cases g with
  | zero => omega
  | succ g =>
    change ((scan g).collisions ||| ((scan g).reached &&&
      ((scan (g+1)).squares <<< ((g+1)*(g+1))))).testBit _ = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    right
    rw [Nat.testBit_and,Bool.and_eq_true]
    exact ⟨eq ▸ reached_hit bp ba (by omega : a≤ g), current_row cp cg⟩

private theorem unique_ordered {k g b a c : ℕ} (bp : 0< b) (bg : b≤ g) (gk : g≤ k)
    (cp : 0< c) (ca : c≤ a) (ak : a≤ k) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan k).collisions.testBit (g^2+b^2)=false) : a=g ∧ c=b := by
  have same : a=g := by
    rcases lt_trichotomy a g with lt | e | gt
    · have h := collision_hit cp ca bp bg lt gk eq
      simp [clean] at h
    · exact e
    · have h := collision_hit bp bg cp ca gt ak eq.symm
      simp [eq,clean] at h
  subst a
  have sq : c^2=b^2 := Nat.add_left_cancel eq
  exact ⟨rfl,by nlinarith only [sq, Nat.zero_le c, Nat.zero_le b]⟩

theorem clean_unique {Y g b a c : ℕ} (bp : 0< b) (bg : b< g) (gy : g< Y)
    (ap : 0< a) (ay : a< Y) (cp : 0< c) (cy : c< Y) (eq : a^2+c^2=g^2+b^2)
    (clean : (scan (Y-1)).collisions.testBit (g^2+b^2)=false) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  rcases le_total c a with h | h
  · exact Or.inl (unique_ordered bp bg.le (by omega) cp h (by omega) eq clean)
  · obtain ⟨r,s⟩ := unique_ordered bp bg.le (by omega) ap h (by omega)
      ((Nat.add_comm _ _).trans eq) clean
    exact Or.inr ⟨s,r⟩

def bit (m k : ℕ) : Bool := decide ((m >>> k)%2=1)

private theorem bit_eq (m k : ℕ) : bit m k = m.testBit k := by
  rw [bit,← Nat.testBit_zero,Nat.testBit_shiftRight,Nat.add_zero]

def prefixCount (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => prefixCount m k + (bit m k).toNat

def lengths (X m : ℕ) := (range X).filter (fun b => bit m b)

private theorem prefix_card (m k : ℕ) : (lengths k m).card = prefixCount m k := by
  induction k with
  | zero => simp [lengths,prefixCount]
  | succ k ih =>
    rw [lengths,range_add_one,filter_insert]
    by_cases h : bit m k = true
    · rw [if_pos h,card_insert_of_notMem (fun e => Nat.lt_irrefl k
        (mem_range.mp (mem_filter.mp e).1))]
      simp [prefixCount,h,← ih,lengths]
    · simp [h,prefixCount,← ih,lengths]

private theorem cut_prefix {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := by
  rw [← prefix_card]
  congr 1
  ext b
  simp only [lengths,mem_filter,mem_range]
  constructor
  · rintro ⟨⟨_,bit⟩,le⟩; exact ⟨by omega,bit⟩
  · rintro ⟨lt,bit⟩; exact ⟨⟨by omega,bit⟩,by omega⟩

theorem lengths_le_card {X k : ℕ} (m : ℕ) (hk : k< X) :
    ((lengths X m).filter (fun b => b≤ k)).card = prefixCount m (k+1) := cut_prefix m hk

private theorem prefix_mono (m : ℕ) {a b : ℕ} (h : a≤ b) : prefixCount m a ≤ prefixCount m b := by
  rw [← prefix_card,← prefix_card]
  apply card_le_card
  exact filter_subset_filter _ (range_mono h)

def rowOK (X Y width M m f g : ℕ) : Bool :=
  if m=0 then decide (f=0) else
  ((List.range X).all (fun b => !(bit m b) ||
     (decide (0< b ∧ b< g) && !(bit M (g^2+b^2))))) &&
  ((List.range ((X-1)/width+1)).all (fun j =>
    let q := 2*((Y-g+1)/2)
    decide (f ≤ ((prefixCount m (j*width+1)-q) + (prefixCount m (X-(j+1)*width+1)-q))-3)))

def verify (X Y width M : ℕ) (mask floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => rowOK X Y width M (mask g) (floor g) g) &&
  decide (3*Y < ((List.range X).map floor).sum)

private theorem range_sum (f : ℕ → ℕ) (X : ℕ) :
    ((List.range X).map f).sum = ∑ g ∈ range X, f g := by
  induction X with
  | zero => simp
  | succ X ih => simp [List.range_succ,sum_range_succ,ih]

/-- The mask and the floor array are literal certificate inputs. The width
checks consecutive blocks of anchor columns by monotonicity at both ends. -/
theorem replay_up_to {X Y n width M K : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width_pos : 0< width) (cap : Y-1≤ K) (exactMask : (scan K).collisions=M)
    (mask floor : ℕ → ℕ) (checked : verify X Y width M mask floor = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  simp only [verify,Bool.and_eq_true] at checked
  obtain ⟨rows,large⟩ := checked
  have intervals (g : ℕ) (hg : g∈range X) := List.all_eq_true.mp rows g
    (List.mem_range.mpr (mem_range.mp hg))
  have data (g : ℕ) (hg : g∈range X) (b : ℕ) (hb : b∈lengths X (mask g)) :
      (0< b ∧ b< g) ∧ (scan (Y-1)).collisions.testBit (g^2+b^2)=false := by
    obtain ⟨bx,hit⟩ := mem_filter.mp hb
    have r := intervals g hg
    by_cases empty : mask g=0
    · simp [empty,bit_eq] at hit
    · simp only [rowOK,if_neg empty,Bool.and_eq_true] at r
      have q := List.all_eq_true.mp r.1 b (List.mem_range.mpr (mem_range.mp bx))
      simp only [hit,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq,
        Bool.not_eq_true'] at q
      have h : (0< b ∧ b< g) ∧ (scan K).collisions.testBit (g^2+b^2)=false := by
        simpa only [exactMask,bit_eq] using q
      refine ⟨h.1,?_⟩
      cases v : (scan (Y-1)).collisions.testBit (g^2+b^2) with
      | false => rfl
      | true =>
        have e := collision_persists cap v
        simp [h.2] at e
  apply H2IntervalCertificate.interval start lo hi (range X)
    (fun g => lengths X (mask g)) floor (fun _ hg => mem_range.mp hg)
    (fun g hg b hb => (data g hg b hb).1)
  · intro g hg b hb a c ap ay cp cy eq
    have d := data g hg b hb
    exact clean_unique d.1.1 d.1.2 ((mem_range.mp hg).trans_le (lo.trans hi)) ap ay cp cy eq d.2
  · intro g hg k hk
    have r := intervals g hg
    by_cases empty : mask g=0
    · simp only [rowOK,if_pos empty,decide_eq_true_eq] at r
      simp [r]
    · simp only [rowOK,if_neg empty,Bool.and_eq_true] at r
      let j := k/width
      have jle : j≤(X-1)/width := Nat.div_le_div_right (by omega : k≤ X-1)
      have q := List.all_eq_true.mp r.2 j (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq] at q
      have l1 : j*width≤ k := Nat.div_mul_le_self _ _
      have modw := Nat.mod_lt k width_pos
      have kd : k%width+j*width=k := by simpa [j,Nat.mul_comm] using Nat.mod_add_div k width
      have l2 : X-(j+1)*width+1≤ X-1-k+1 := by rw [Nat.add_mul,one_mul]; omega
      have leftBound := prefix_mono (mask g) (Nat.succ_le_succ l1)
      have rightBound := prefix_mono (mask g) l2
      rw [cut_prefix _ hk,cut_prefix _ (by omega)]
      exact q.trans (Nat.sub_le_sub_right (Nat.add_le_add (Nat.sub_le_sub_right leftBound _)
        (Nat.sub_le_sub_right rightBound _)) _)
  · have sum := of_decide_eq_true large
    simpa [range_sum] using sum
  · exact turn

theorem replay {X Y n width M : ℕ} [NeZero n] (start : 3< X) (lo : X≤ n) (hi : n≤ Y)
    (width_pos : 0< width) (exactMask : (scan (Y-1)).collisions=M)
    (mask floor : ℕ → ℕ) (checked : verify X Y width M mask floor = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card :=
  replay_up_to start lo hi width_pos le_rfl exactMask mask floor checked p turn

end H2IntervalReplay
end

noncomputable section
namespace H2RadixRows
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2RadixCount

def scaledStep (s : ℕ) (v : State) (a : ℕ) : State :=
  let atBit := s*(a*a)
  let sq := v.squares ||| (1 <<< atBit)
  let row := sq <<< atBit
  ⟨sq,v.reached ||| row,v.collisions ||| (v.reached &&& row)⟩

def scaled (s : ℕ) : ℕ → State
  | 0 => ⟨0,0,0⟩
  | k+1 => scaledStep s (scaled s k) (k+1)

private abbrev Represents (s x y : ℕ) := ∀ d, x.testBit (s*d)=y.testBit d

private theorem rep_or {s X x Y y : ℕ} (a : Represents s X x) (b : Represents s Y y) :
    Represents s (X ||| Y) (x ||| y) := by intro d; simp only [Nat.testBit_or,a,b]

private theorem rep_and {s X x Y y : ℕ} (a : Represents s X x) (b : Represents s Y y) :
    Represents s (X &&& Y) (x &&& y) := by intro d; simp only [Nat.testBit_and,a,b]

private theorem rep_one {s : ℕ} (sp : 0< s) (k : ℕ) :
    Represents s (1 <<< (s*k)) (1 <<< k) := by
  intro d
  simp [Nat.one_shiftLeft,Nat.testBit_two_pow,Nat.ne_of_gt sp]

private theorem rep_shift {s X x : ℕ} (sp : 0< s) (a : Represents s X x) (k : ℕ) :
    Represents s (X <<< (s*k)) (x <<< k) := by
  intro d
  rw [Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,← Nat.mul_sub]
  simp only [Nat.mul_le_mul_left_iff sp,a]

theorem represents {s : ℕ} (sp : 0< s) (k : ℕ) :
    Represents s (scaled s k).squares (scan k).squares ∧
    Represents s (scaled s k).reached (scan k).reached ∧
    Represents s (scaled s k).collisions (scan k).collisions := by
  induction k with
  | zero => exact ⟨fun _ => by simp [scaled,scan],fun _ => by simp [scaled,scan],
      fun _ => by simp [scaled,scan]⟩
  | succ k ih =>
    have sq := rep_or ih.1 (rep_one sp ((k+1)*(k+1)))
    have row := rep_shift sp sq ((k+1)*(k+1))
    exact ⟨sq,rep_or ih.2.1 row,rep_or ih.2.2 (rep_and ih.2.1 row)⟩

private theorem square_support (s k i : ℕ) :
    (scaled s k).squares.testBit i=true ↔ ∃ b : ℕ, 0< b ∧ b≤ k ∧ s*b^2=i := by
  induction k with
  | zero => simp [scaled]
  | succ k ih =>
    simp only [scaled,scaledStep,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,
      Nat.testBit_two_pow,decide_eq_true_eq,ih]
    constructor
    · rintro (⟨b,bp,bk,eq⟩ | eq)
      · exact ⟨b,bp,by omega,eq⟩
      · exact ⟨k+1,by omega,le_rfl,by simpa [pow_two] using eq⟩
    · rintro ⟨b,bp,bk,eq⟩
      by_cases h : b=k+1
      · exact Or.inr (by simpa [h,pow_two] using eq)
      · exact Or.inl ⟨b,bp,by omega,eq⟩

def legs (s M g : ℕ) : Finset ℕ :=
  (range g).filter fun b => 0< b ∧ M.testBit (s*(g^2+b^2))=false

def cleared (Q M offset : ℕ) : ℕ := Q ^^^ (Q &&& (M >>> offset))

private theorem cleared_bit (Q M off i : ℕ) :
    (cleared Q M off).testBit i=(Q.testBit i && !(M.testBit (off+i))) := by
  rw [cleared,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight]
  cases Q.testBit i <;> cases M.testBit (off+i) <;> rfl

/-- The low radix lanes give the number of protected short legs through
column depth k using only a bit cut and a remainder. -/
def readPrefix (s Q M g k : ℕ) : ℕ :=
  let u := min k (g-1)
  let low := cleared Q M (s*g^2) % (1 <<< (s*(u^2+1)))
  low % ((1 <<< s)-1)

theorem cut_support {s K g k M : ℕ} (sp : 0< s) (gk : g≤ K+1) (i : ℕ) :
    (cleared (scaled s K).squares M (s*g^2) % 2^(s*((min k (g-1))^2+1))).testBit i=true ↔
    ∃ d∈((legs s M g).filter (fun b => b≤ k)).image (fun b => b^2), s*d=i := by
  let u := min k (g-1)
  rw [Nat.testBit_mod_two_pow,cleared_bit]
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',square_support]
  constructor
  · rintro ⟨window,⟨b,bp,bK,eq⟩,no⟩
    subst i
    have bsmall : b^2< u^2+1 := (Nat.mul_lt_mul_left sp).mp window
    have bu : b≤ u := by nlinarith only [bsmall, Nat.zero_le b, Nat.zero_le u]
    have bg : b< g := by have := bu.trans (min_le_right k (g-1)); omega
    have clean : M.testBit (s*(g^2+b^2))=false := by simpa only [Nat.mul_add] using no
    exact ⟨b^2,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_range.mpr bg,bp,clean⟩,bu.trans (min_le_left _ _)⟩,rfl⟩,rfl⟩
  · rintro ⟨_,hd,rfl⟩
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    obtain ⟨good,bk⟩ := mem_filter.mp hb
    obtain ⟨bg,positive,clean⟩ := mem_filter.mp good
    have bsmall := mem_range.mp bg
    have bound : b≤ u := le_min bk (by omega)
    have w : b^2< u^2+1 := Nat.lt_succ_of_le (Nat.pow_le_pow_left bound 2)
    exact ⟨Nat.mul_lt_mul_of_pos_left w sp,⟨b,positive,by omega,rfl⟩,
      by simpa only [← Nat.mul_add] using clean⟩

theorem prefix_card {s K g k M : ℕ} (sp : 0< s) (gk : g≤ K+1) (few : g<2^s-1) :
    readPrefix s (scaled s K).squares M g k =
      ((legs s M g).filter (fun b => b≤ k)).card := by
  let B := (legs s M g).filter (fun b => b≤ k)
  let S := B.image (fun b => b^2)
  have card : S.card=B.card := card_image_of_injective _ (fun a b e => by
    change a^2=b^2 at e; nlinarith only [e,Nat.zero_le a,Nat.zero_le b])
  have small : S.card<2^s-1 := by
    rw [card]
    have sub : B ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card sub).trans_lt (by simpa using few : (range g).card<2^s-1)
  change _=B.card
  rw [← card]
  unfold readPrefix
  simp only [Nat.one_shiftLeft]
  exact read_count sp S (cut_support sp gk) small

/-- One row uses the smaller of both prefix counts throughout each block
of columns. A zero floor requires no arithmetic for that row. -/
def rowUsing (X Y h : ℕ) (read : ℕ → ℕ → ℕ) (g f : ℕ) : Bool :=
  if f=0 then true else (List.range ((X-1)/h+1)).all fun j =>
    let old := 2*((Y-g+1)/2)
    decide (f≤((read g (j*h)-old) + (read g (X-(j+1)*h)-old))-3)

def checkUsing (X Y h : ℕ) (read : ℕ → ℕ → ℕ) (floor : ℕ → ℕ) : Bool :=
  (List.range X).all (fun g => rowUsing X Y h read g (floor g)) &&
    decide (3*Y < ((List.range X).map floor).sum)

def check (X Y h s Q M : ℕ) (floor : ℕ → ℕ) : Bool :=
  checkUsing X Y h (readPrefix s Q M) floor

private theorem range_sum (f : ℕ → ℕ) (X : ℕ) :
    ((List.range X).map f).sum = ∑ g ∈ range X, f g := by
  induction X with
  | zero => simp
  | succ X ih => simp [List.range_succ,sum_range_succ,ih]

theorem replay_using {X Y n h s M K : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K)
    (sp : 0< s) (hp : 0< h) (collisions : (scaled s K).collisions=M)
    (read : ℕ → ℕ → ℕ) (rank : ∀ g< X, ∀ k, read g k=((legs s M g).filter (fun b => b≤ k)).card)
    (floor : ℕ → ℕ) (checked : checkUsing X Y h read floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  simp only [checkUsing,Bool.and_eq_true] at checked
  apply H2IntervalCertificate.interval start lo hi (range X) (legs s M) floor
    (fun _ hg => mem_range.mp hg) _ _ _ _ p turn
  · intro g _ b hb
    exact ⟨(mem_filter.mp hb).2.1,mem_range.mp (mem_filter.mp hb).1⟩
  · intro g hg b hb a c ap ay cp cy eq
    obtain ⟨bg,bp,clean⟩ := mem_filter.mp hb
    have gy := mem_range.mp hg
    have repr := (represents sp K).2.2 (g^2+b^2)
    rw [collisions] at repr
    exact clean_unique bp (mem_range.mp bg) (Y := K+1) (by omega)
      ap (by omega) cp (by omega) eq (repr.symm.trans clean)
  · intro g hg k hk
    have gx := mem_range.mp hg
    have row := List.all_eq_true.mp checked.1 g (List.mem_range.mpr gx)
    by_cases zero : floor g=0
    · simp [zero]
    simp only [rowUsing,if_neg zero] at row
    let j := k/h
    have jle : j≤(X-1)/h := Nat.div_le_div_right (by omega : k≤ X-1)
    have proof := List.all_eq_true.mp row j (List.mem_range.mpr (by omega))
    simp only [decide_eq_true_eq,rank g gx] at proof
    have le1 : j*h≤ k := Nat.div_mul_le_self _ _
    have modh := Nat.mod_lt k hp
    have kd : k%h+j*h=k := by simpa [j,Nat.mul_comm] using Nat.mod_add_div k h
    have le2 : X-(j+1)*h≤ X-1-k := by rw [Nat.add_mul,one_mul]; omega
    have mono {a b : ℕ} (z : a≤ b) :
        ((legs s M g).filter (fun i => i≤ a)).card ≤
          ((legs s M g).filter (fun i => i≤ b)).card := by
      exact card_le_card (fun i hi => mem_filter.mpr
        ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans z⟩)
    exact proof.trans (Nat.sub_le_sub_right (Nat.add_le_add (Nat.sub_le_sub_right (mono le1) _)
      (Nat.sub_le_sub_right (mono le2) _)) _)
  · have e := of_decide_eq_true checked.2
    simpa [range_sum] using e

theorem replay {X Y n h s Q M K : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K)
    (sp : 0< s) (base : X<2^s-1) (hp : 0< h)
    (squares : (scaled s K).squares=Q) (collisions : (scaled s K).collisions=M)
    (floor : ℕ → ℕ) (checked : check X Y h s Q M floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply replay_using start lo hi cap sp hp collisions (readPrefix s Q M) _ floor checked p turn
  intro g gx k
  rw [← squares]
  exact prefix_card sp (by omega) (by omega)

end H2RadixRows
end

noncomputable section
namespace H2SquareResidues
open Finset H2RadixCount

/-- The repeating low-bit mask, represented as a geometric series. -/
def pattern (L : ℕ) : ℕ := ((1 <<< (16*L))-1)/65535

private theorem pattern_eq (L : ℕ) : pattern L=pack 16 (range L) := by
  have mul (k : ℕ) : pack 16 (range k)*65535=2^(16*k)-1 := by
    induction k with
    | zero => simp [pack]
    | succ k ih =>
      have step : pack 16 (range (k+1))=pack 16 (range k)+2^(16*k) := by
        simp [pack,sum_range_succ]
      rw [step,Nat.add_mul,ih,show 16*(k+1)=16*k+16 by omega,pow_add]
      have pos : 0<2^(16*k) := Nat.two_pow_pos _
      norm_num
      omega
  rw [pattern,Nat.one_shiftLeft,←mul L,Nat.mul_div_cancel _ (by decide)]

def classWord (A L r : ℕ) := (A >>> r) &&& pattern L

theorem class_count_fiber {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L)
    (few : (S.filter fun i => i%16=r).card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card := by
  let C := S.filter fun i => i%16=r
  let D := C.image (fun i => i/16)
  have card : D.card=C.card := by
    apply card_image_of_injOn
    intro a ha b hb eq
    have aa : a%16=r := (mem_filter.mp ha).2
    have bb : b%16=r := (mem_filter.mp hb).2
    change a/16=b/16 at eq
    omega
  change _=C.card
  rw [←card]
  have cap : D.card < 2^16-1 := by
    rw [card]
    exact few
  apply read_count (s := 16) (by decide) D _ cap
  intro i
  rw [classWord,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true,pattern_eq,
    pack_bits 16 (by decide),bits]
  constructor
  · rintro ⟨hit,⟨j,hj,e⟩⟩
    refine ⟨(r+i)/16,mem_image.mpr ⟨r+i,mem_filter.mpr ⟨hit,by omega⟩,rfl⟩,by omega⟩
  · rintro ⟨j,hj,eq⟩
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hj
    obtain ⟨ins,modulus⟩ := mem_filter.mp hd
    have small := bound d ins
    have e : r+i=d := by omega
    exact ⟨e ▸ ins,⟨d/16,mem_range.mpr (by omega),eq⟩⟩

theorem class_count {A L : ℕ} (S : Finset ℕ) (r : ℕ) (hr : r<16)
    (bits : ∀ i, A.testBit i=true ↔ i∈S) (bound : ∀ i∈S, i<16*L) (few : S.card<65535) :
    classWord A L r%65535=(S.filter fun i => i%16=r).card :=
  class_count_fiber S r hr bits bound ((card_le_card (filter_subset _ _)).trans_lt few)

theorem square_residue (b : ℕ) :
    b^2%16=0 ∨ b^2%16=1 ∨ b^2%16=4 ∨ b^2%16=9 := by
  have table : ∀ t : Fin 16, t.val*t.val%16=0 ∨ t.val*t.val%16=1 ∨
      t.val*t.val%16=4 ∨ t.val*t.val%16=9 := by decide +kernel
  rw [pow_two,Nat.mul_mod]
  exact table ⟨b%16,Nat.mod_lt _ (by decide)⟩

private theorem partition (S : Finset ℕ)
    (cover : ∀ i∈S, i%16=0 ∨ i%16=1 ∨ i%16=4 ∨ i%16=9) :
    (S.filter (fun i => i%16=0)).card + (S.filter (fun i => i%16=1)).card +
    (S.filter (fun i => i%16=4)).card + (S.filter (fun i => i%16=9)).card=S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have tail := ih (fun i hi => cover i (mem_insert_of_mem hi))
    have notin (r : ℕ) : a∉S.filter (fun i => i%16=r) := fun e => ha (mem_filter.mp e).1
    rcases cover a (mem_insert_self _ _) with h|h|h|h <;>
      simp [filter_insert,h,ha,notin] <;> omega

def four (A L : ℕ) : ℕ :=
  classWord A L 0%65535 + classWord A L 1%65535 +
  classWord A L 4%65535 + classWord A L 9%65535

theorem four_count {A L : ℕ} (S : Finset ℕ) (bits : ∀ i, A.testBit i=true ↔ i∈S)
    (bound : ∀ i∈S, i<16*L) (few : S.card<65535)
    (sq : ∀ i∈S, ∃ b : ℕ, b^2=i) : four A L=S.card := by
  unfold four
  rw [class_count S 0 (by decide) bits bound few,class_count S 1 (by decide) bits bound few,
    class_count S 4 (by decide) bits bound few,class_count S 9 (by decide) bits bound few]
  apply partition
  intro i hi
  obtain ⟨b,rfl⟩ := sq i hi
  exact square_residue b

end H2SquareResidues
end

noncomputable section
namespace H2SquareInterval
open Finset OMAHalfTurnPrice H2LongRows H2IntervalReplay H2RadixRows H2SquareResidues

private theorem scaled_one (K : ℕ) : scaled 1 K=scan K := by
  induction K with
  | zero => rfl
  | succ K ih => simp [scaled,scaledStep,scan,step,ih]

/-- Four residues suffice because every occupied position is a square.
P is the periodic mask with bit positions divisible by sixteen. -/
def read (Q M P g k : ℕ) : ℕ :=
  let u := min k (g-1)
  let a := cleared Q M (g^2) % (1 <<< (u^2+1))
  (a &&& P)%65535 + ((a >>> 1) &&& P)%65535 +
    ((a >>> 4) &&& P)%65535 + ((a >>> 9) &&& P)%65535

theorem read_card {K L g M k : ℕ} (gk : g≤ K+1) (bound : K^2<16*L) (few : g<65535) :
    read (scan K).squares M (pattern L) g k = ((legs 1 M g).filter (fun b => b≤ k)).card := by
  let B := (legs 1 M g).filter (fun b => b≤ k)
  let S := B.image (fun b => b^2)
  let a := cleared (scan K).squares M (g^2) % (1 <<< ((min k (g-1))^2+1))
  have card : S.card=B.card := card_image_of_injective _ (fun a b e => by
    change a^2=b^2 at e; nlinarith only [e,Nat.zero_le a,Nat.zero_le b])
  have low : S.card<65535 := by
    rw [card]
    have sub : B ⊆ range g := (filter_subset _ _).trans (filter_subset _ _)
    exact (card_le_card sub).trans_lt (by simpa using few : (range g).card<65535)
  have supp (i : ℕ) : a.testBit i=true ↔ i∈S := by
    have e := cut_support (s:=1) (M:=M) (k:=k) (by decide) gk i
    simpa only [a,S,B,scaled_one,Nat.one_mul,Nat.one_shiftLeft,exists_eq_right] using e
  have radius (d : ℕ) (hd : d∈S) : d<16*L := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hd
    have bg := mem_range.mp (mem_filter.mp (mem_filter.mp hb).1).1
    exact (Nat.pow_le_pow_left (by omega : b≤ K) 2).trans_lt bound
  have sq (d : ℕ) (hd : d∈S) : ∃ b : ℕ, b^2=d := by
    obtain ⟨b,_,rfl⟩ := mem_image.mp hd
    exact ⟨b,rfl⟩
  have h := (four_count S supp radius low sq).trans card
  simpa only [four,classWord,Nat.shiftRight_zero,a,B,read] using h

def check (X Y h Q M P : ℕ) (floor : ℕ→ℕ) : Bool :=
  checkUsing X Y h (read Q M P) floor

theorem replay {X Y n h Q M P K L : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K) (small : X≤65535)
    (hp : 0< h) (bound : K^2<16*L) (period : pattern L=P)
    (squares : (scan K).squares=Q) (collisions : (scan K).collisions=M)
    (floor : ℕ→ℕ) (checked : check X Y h Q M P floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card := by
  apply replay_using start lo hi cap (s:=1) (by decide) hp (by simpa [scaled_one] using collisions)
    (read Q M P) _ floor checked p turn
  intro g gx k
  rw [← squares,← period]
  exact read_card (by omega) bound (by omega)

end H2SquareInterval
end

noncomputable section
namespace H2ExactBridge
open Finset OMAHalfTurnPrice H2LongRows

private def convert (s : H2ExactCore.State) : H2IntervalReplay.State :=
  ⟨s.squares,s.reached,s.collisions⟩

private theorem scan_eq (k : ℕ) : convert (H2ExactCore.scan k) = H2IntervalReplay.scan k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change H2IntervalReplay.step (convert (H2ExactCore.scan k)) (k+1) =
      H2IntervalReplay.step (H2IntervalReplay.scan k) (k+1)
    rw [ih]

/-- Transfer a kernel-checked arithmetic table to the original board theorem. -/
theorem replay {X Y n h Q M P K L : ℕ} [NeZero n]
    (start : 3< X) (lo : X≤ n) (hi : n≤ Y) (cap : Y-1≤ K) (small : X≤65535)
    (hp : 0< h) (bound : K^2<16*L) (period : H2ExactCore.pattern L=P)
    (squares : (H2ExactCore.scan K).squares=Q) (collisions : (H2ExactCore.scan K).collisions=M)
    (floor : ℕ→ℕ) (checked : H2ExactCore.check X Y h Q M P floor=true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ S : Finset (Fin n), (∀ y ∈ S, legal x y) ∧
      3*S.card < ∑ y ∈ S, (colors (p * Equiv.swap x y) \ colors p).card :=
  H2SquareInterval.replay start lo hi cap small hp bound period
    ((congrArg H2IntervalReplay.State.squares (scan_eq K)).symm.trans squares)
    ((congrArg H2IntervalReplay.State.collisions (scan_eq K)).symm.trans collisions)
    floor checked p turn

end H2ExactBridge
end

noncomputable section
namespace H2SwapIntervalBridge
open Finset OMAHalfTurnPrice H2LongRows

theorem trials {X Y n width : ℕ} [NeZero n] (rows : Array ℕ) (start : 3 < X)
    (small : X ≤ 65535) (pos : 0 < width) (lo : X ≤ n) (hi : n ≤ Y)
    (checked : H2SwapIntervalCore.valid X Y width rows = true)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3 * s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  let K := Y - 1
  let L := K * K / 16 + 1
  have bound : K^2 < 16 * L := by
    dsimp [L]
    rw [sq]
    omega
  exact H2ExactBridge.replay (K := K) (L := L) start lo hi (by rfl) small pos bound
    rfl rfl rfl (H2SwapIntervalCore.floor X rows) checked p turn

end H2SwapIntervalBridge
end

noncomputable section
namespace H2Swap85To200
open Finset OMAHalfTurnPrice H2LongRows
theorem trials {n : ℕ} [NeZero n] (lo : 85 ≤ n) (hi : n ≤ 200)
    (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
    ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
      3 * s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
  by_cases cut110 : n ≤ 110
  ·
    by_cases cut95 : n ≤ 95
    ·
      by_cases cut89 : n ≤ 89
      ·
        by_cases cut86 : n ≤ 86
        ·
          by_cases cut85 : n ≤ 85
          ·
            exact H2SwapIntervalBridge.trials (X := 85) (Y := 85)
              H2SwapBounds85.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds85.checked p turn
          ·
            exact H2SwapIntervalBridge.trials (X := 86) (Y := 86)
              H2SwapBounds86.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds86.checked p turn
        ·
          by_cases cut87 : n ≤ 87
          ·
            exact H2SwapIntervalBridge.trials (X := 87) (Y := 87)
              H2SwapBounds87.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds87.checked p turn
          ·
            by_cases cut88 : n ≤ 88
            ·
              exact H2SwapIntervalBridge.trials (X := 88) (Y := 88)
                H2SwapBounds88.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds88.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 89) (Y := 89)
                H2SwapBounds89.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds89.checked p turn
      ·
        by_cases cut92 : n ≤ 92
        ·
          by_cases cut90 : n ≤ 90
          ·
            exact H2SwapIntervalBridge.trials (X := 90) (Y := 90)
              H2SwapBounds90.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds90.checked p turn
          ·
            by_cases cut91 : n ≤ 91
            ·
              exact H2SwapIntervalBridge.trials (X := 91) (Y := 91)
                H2SwapBounds91.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds91.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 92) (Y := 92)
                H2SwapBounds92.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds92.checked p turn
        ·
          by_cases cut93 : n ≤ 93
          ·
            exact H2SwapIntervalBridge.trials (X := 93) (Y := 93)
              H2SwapBounds93.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds93.checked p turn
          ·
            by_cases cut94 : n ≤ 94
            ·
              exact H2SwapIntervalBridge.trials (X := 94) (Y := 94)
                H2SwapBounds94.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds94.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 95) (Y := 95)
                H2SwapBounds95.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds95.checked p turn
    ·
      by_cases cut102 : n ≤ 102
      ·
        by_cases cut97 : n ≤ 97
        ·
          by_cases cut96 : n ≤ 96
          ·
            exact H2SwapIntervalBridge.trials (X := 96) (Y := 96)
              H2SwapBounds96.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds96.checked p turn
          ·
            exact H2SwapIntervalBridge.trials (X := 97) (Y := 97)
              H2SwapBounds97.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds97.checked p turn
        ·
          by_cases cut98 : n ≤ 98
          ·
            exact H2SwapIntervalBridge.trials (X := 98) (Y := 98)
              H2SwapBounds98.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds98.checked p turn
          ·
            by_cases cut100 : n ≤ 100
            ·
              exact H2SwapIntervalBridge.trials (X := 99) (Y := 100)
                H2SwapBounds99.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds99.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 101) (Y := 102)
                H2SwapBounds101.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds101.checked p turn
      ·
        by_cases cut105 : n ≤ 105
        ·
          by_cases cut103 : n ≤ 103
          ·
            exact H2SwapIntervalBridge.trials (X := 103) (Y := 103)
              H2SwapBounds103.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds103.checked p turn
          ·
            by_cases cut104 : n ≤ 104
            ·
              exact H2SwapIntervalBridge.trials (X := 104) (Y := 104)
                H2SwapBounds104.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds104.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 105) (Y := 105)
                H2SwapBounds105.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds105.checked p turn
        ·
          by_cases cut107 : n ≤ 107
          ·
            exact H2SwapIntervalBridge.trials (X := 106) (Y := 107)
              H2SwapBounds106.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds106.checked p turn
          ·
            by_cases cut108 : n ≤ 108
            ·
              exact H2SwapIntervalBridge.trials (X := 108) (Y := 108)
                H2SwapBounds108.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds108.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 109) (Y := 110)
                H2SwapBounds109.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds109.checked p turn
  ·
    by_cases cut139 : n ≤ 139
    ·
      by_cases cut120 : n ≤ 120
      ·
        by_cases cut114 : n ≤ 114
        ·
          by_cases cut112 : n ≤ 112
          ·
            exact H2SwapIntervalBridge.trials (X := 111) (Y := 112)
              H2SwapBounds111.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds111.checked p turn
          ·
            exact H2SwapIntervalBridge.trials (X := 113) (Y := 114)
              H2SwapBounds113.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds113.checked p turn
        ·
          by_cases cut116 : n ≤ 116
          ·
            exact H2SwapIntervalBridge.trials (X := 115) (Y := 116)
              H2SwapBounds115.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds115.checked p turn
          ·
            by_cases cut118 : n ≤ 118
            ·
              exact H2SwapIntervalBridge.trials (X := 117) (Y := 118)
                H2SwapBounds117.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds117.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 119) (Y := 120)
                H2SwapBounds119.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds119.checked p turn
      ·
        by_cases cut129 : n ≤ 129
        ·
          by_cases cut123 : n ≤ 123
          ·
            exact H2SwapIntervalBridge.trials (X := 121) (Y := 123)
              H2SwapBounds121.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds121.checked p turn
          ·
            by_cases cut126 : n ≤ 126
            ·
              exact H2SwapIntervalBridge.trials (X := 124) (Y := 126)
                H2SwapBounds124.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds124.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 127) (Y := 129)
                H2SwapBounds127.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds127.checked p turn
        ·
          by_cases cut132 : n ≤ 132
          ·
            exact H2SwapIntervalBridge.trials (X := 130) (Y := 132)
              H2SwapBounds130.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds130.checked p turn
          ·
            by_cases cut135 : n ≤ 135
            ·
              exact H2SwapIntervalBridge.trials (X := 133) (Y := 135)
                H2SwapBounds133.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds133.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 136) (Y := 139)
                H2SwapBounds136.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds136.checked p turn
    ·
      by_cases cut166 : n ≤ 166
      ·
        by_cases cut151 : n ≤ 151
        ·
          by_cases cut143 : n ≤ 143
          ·
            exact H2SwapIntervalBridge.trials (X := 140) (Y := 143)
              H2SwapBounds140.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds140.checked p turn
          ·
            by_cases cut147 : n ≤ 147
            ·
              exact H2SwapIntervalBridge.trials (X := 144) (Y := 147)
                H2SwapBounds144.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds144.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 148) (Y := 151)
                H2SwapBounds148.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds148.checked p turn
        ·
          by_cases cut156 : n ≤ 156
          ·
            exact H2SwapIntervalBridge.trials (X := 152) (Y := 156)
              H2SwapBounds152.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds152.checked p turn
          ·
            by_cases cut161 : n ≤ 161
            ·
              exact H2SwapIntervalBridge.trials (X := 157) (Y := 161)
                H2SwapBounds157.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds157.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 162) (Y := 166)
                H2SwapBounds162.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds162.checked p turn
      ·
        by_cases cut183 : n ≤ 183
        ·
          by_cases cut171 : n ≤ 171
          ·
            exact H2SwapIntervalBridge.trials (X := 167) (Y := 171)
              H2SwapBounds167.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds167.checked p turn
          ·
            by_cases cut177 : n ≤ 177
            ·
              exact H2SwapIntervalBridge.trials (X := 172) (Y := 177)
                H2SwapBounds172.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds172.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 178) (Y := 183)
                H2SwapBounds178.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds178.checked p turn
        ·
          by_cases cut190 : n ≤ 190
          ·
            exact H2SwapIntervalBridge.trials (X := 184) (Y := 190)
              H2SwapBounds184.rows (by decide) (by decide) (by decide) (by omega) (by omega)
              H2SwapBounds184.checked p turn
          ·
            by_cases cut198 : n ≤ 198
            ·
              exact H2SwapIntervalBridge.trials (X := 191) (Y := 198)
                H2SwapBounds191.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds191.checked p turn
            ·
              exact H2SwapIntervalBridge.trials (X := 199) (Y := 200)
                H2SwapBounds199.rows (by decide) (by decide) (by decide) (by omega) (by omega)
                H2SwapBounds199.checked p turn
end H2Swap85To200
end

noncomputable section
/- Finite incidence argument for the half-turn problem.
   Geometry is an explicit input: this file does not assert the four-gain conjecture. -/
namespace H2Counting

open Finset

variable {X A C : Type*} [LinearOrder A] [DecidableEq C]

def pairs (a : Finset A) := (a ×ˢ a).filter (fun p => p.1 < p.2)

def ties (a : Finset A) (f : A → C) :=
  (pairs a).filter (fun p => f p.1 = f p.2)

theorem distinct_plus_ties (a : Finset A) (f : A → C) :
    a.card ≤ (a.image f).card + (ties a f).card := by
  induction a using Finset.induction_on with
  | empty => simp
  | @insert x a hx ih =>
    have mono : ties a f ⊆ ties (insert x a) f := by
      intro p h
      simp only [ties, pairs, mem_filter, mem_product, mem_insert] at *
      exact ⟨⟨⟨Or.inr h.1.1.1, Or.inr h.1.1.2⟩, h.1.2⟩, h.2⟩
    rw [card_insert_of_notMem hx, image_insert]
    by_cases ex : f x ∈ a.image f
    · rw [insert_eq_of_mem ex]
      obtain ⟨y, hy, eq⟩ := mem_image.mp ex
      have hxy : x ≠ y := fun e => hx (e.symm ▸ hy)
      have strict : ties a f ⊂ ties (insert x a) f := by
        refine ⟨mono, ?_⟩
        intro sub
        rcases lt_or_gt_of_ne hxy with lt | gt
        · have h := sub (show (x,y) ∈ ties (insert x a) f by simp [ties, pairs, lt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
        · have h := sub (show (y,x) ∈ ties (insert x a) f by simp [ties, pairs, gt, hy, eq])
          exact hx (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).2
      have := card_lt_card strict
      omega
    · rw [card_insert_of_notMem ex]
      have := card_le_card mono
      omega

private theorem count_by_columns {Y : Type*} (s : Finset X) (t : Finset Y)
    (p : X → Y → Prop) [DecidableRel' : ∀ x y, Decidable (p x y)]
    (b : ℕ) (cap : ∀ y ∈ t, (s.filter (fun x => p x y)).card ≤ b) :
    ∑ x ∈ s, (t.filter (p x)).card ≤ t.card * b := by
  calc
    _ = ∑ x ∈ s, ∑ y ∈ t, if p x y then 1 else 0 := by simp
    _ = ∑ y ∈ t, (s.filter (fun x => p x y)).card := by rw [sum_comm]; simp
    _ ≤ ∑ _y ∈ t, b := sum_le_sum cap
    _ = _ := by simp

/-- At a candidate cell x, f x gives the color of each anchor.
    A fixed anchor sees any one old color at most B times. A fixed pair
    of anchors ties at most L times. The budget forces four fresh colors. -/
theorem exists_four (s : Finset X) (a : Finset A) (old : Finset C)
    (f : X → A → C) (B L : ℕ)
    (circle : ∀ i ∈ a, ∀ c ∈ old, (s.filter (fun x => f x i = c)).card ≤ B)
    (line : ∀ p ∈ pairs a, (s.filter (fun x => f x p.1 = f x p.2)).card ≤ L)
    (budget : 3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card) :
    ∃ x ∈ s, 4 ≤ (a.image (f x) \ old).card := by
  have oldCap (i : A) (hi : i ∈ a) :
      (s.filter (fun x => f x i ∈ old)).card ≤ old.card * B := by
    rw [← sum_card_fiberwise_eq_card_filter s old (fun x => f x i)]
    exact (sum_le_sum (circle i hi)).trans (by simp)
  have totalOld := count_by_columns s a (fun x i => f x i ∈ old) (old.card * B) oldCap
  have totalTies : ∑ x ∈ s, (ties a (f x)).card ≤ a.card.choose 2 * L := by
    have h := count_by_columns s (pairs a) (fun x p => f x p.1 = f x p.2) L line
    rw [show (pairs a).card = a.card.choose 2 from card_product_filter_lt] at h
    exact h
  by_contra! bad
  have one (x : X) (hx : x ∈ s) :
      a.card ≤ 3 + (a.filter (fun i => f x i ∈ old)).card + (ties a (f x)).card := by
    have hsub : a.image (f x) ∩ old ⊆ (a.filter (fun i => f x i ∈ old)).image (f x) := by
      intro c hc
      obtain ⟨hmem, hold⟩ := mem_inter.mp hc
      obtain ⟨i, hi, eq⟩ := mem_image.mp hmem
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi, eq.symm ▸ hold⟩, eq⟩
    have hm := (card_le_card hsub).trans card_image_le
    have he := card_sdiff_add_card_inter (a.image (f x)) old
    have hd := distinct_plus_ties a (f x)
    have hb := bad x hx
    omega
  have tot := sum_le_sum one
  rw [sum_const, smul_eq_mul, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul,
    Nat.mul_comm s.card a.card, Nat.mul_comm s.card 3] at tot
  omega

end H2Counting
end

noncomputable section
namespace H2Bridge

open Finset H2Counting

def colors {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset ℤ :=
  (univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => ((p.1 : ℤ) - p.2)^2 + ((σ p.1 : ℤ) - σ p.2)^2)

def view {n : ℕ} (σ : Equiv.Perm (Fin n)) (p : Fin n × Fin n) (i : Fin n) : ℤ :=
  ((p.1 : ℤ) - i)^2 + ((σ p.2 : ℤ) - σ i)^2

/-- Two different anchors can tie at most once in each candidate row. -/
theorem bisector_unique {n : ℕ} (σ : Equiv.Perm (Fin n)) {x y z i j : Fin n}
    (hne : i ≠ j) (h : view σ (x,y) i = view σ (x,y) j)
    (h' : view σ (x,z) i = view σ (x,z) j) : y = z := by
  dsimp only [view] at h h'
  have eq : ((σ y : ℤ) - σ z) * ((σ i : ℤ) - σ j) = 0 := by
    nlinarith only [h, h']
  rcases mul_eq_zero.mp eq with e | e
  · apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)
  · apply False.elim
    apply hne
    apply σ.injective
    apply Fin.ext
    exact_mod_cast (sub_eq_zero.mp e)

theorem bisector_bound {n : ℕ} (σ : Equiv.Perm (Fin n))
    (s : Finset (Fin n × Fin n)) {i j : Fin n} (hne : i ≠ j) :
    (s.filter (fun p => view σ p i = view σ p j)).card ≤ (s.image Prod.fst).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro p hp
    exact mem_image_of_mem _ (mem_filter.mp hp).1
  · rintro ⟨x,y⟩ hp ⟨x',z⟩ hq he
    change x = x' at he
    subst x'
    exact Prod.ext rfl (bisector_unique σ hne (mem_filter.mp hp).2 (mem_filter.mp hq).2)

/-- The hypotheses still to be instantiated by the geometry. A cell (x,σ y)
    is encoded by (x,y). Only old colors seen from the candidate cells matter. -/
def certificate {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ (s : Finset (Fin n × Fin n)) (a : Finset (Fin n)) (old : Finset ℤ) (B L : ℕ),
    (∀ p ∈ s, p.1 ≠ p.2 ∧
      (∀ i : Fin n, (i = p.1 ∨ i = p.2) → ¬ (i.rev = p.1 ∨ i.rev = p.2))) ∧
    (∀ p ∈ s, ∀ i ∈ a, i ≠ p.1 ∧ i ≠ p.2) ∧
    (∀ p ∈ s, ∀ i ∈ a, view σ p i ∈ colors σ → view σ p i ∈ old) ∧
    (∀ i ∈ a, ∀ c ∈ old, (s.filter (fun p => view σ p i = c)).card ≤ B) ∧
    (s.image Prod.fst).card ≤ L ∧
    3 * s.card + a.card * (old.card * B) + a.card.choose 2 * L < a.card * s.card

theorem visible {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y i : Fin n)
    (hx : i ≠ x) (hy : i ≠ y) :
    view σ (x,y) i ∈ colors (σ * Equiv.swap x y) := by
  have e : (σ * Equiv.swap x y) i = σ i := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]
  have ex : (σ * Equiv.swap x y) x = σ y := by
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  apply mem_image.mpr
  rcases lt_or_gt_of_ne hx with h | h
  · refine ⟨(i,x), by simp [h], ?_⟩
    dsimp only [view]
    rw [e, ex]
    ring
  · refine ⟨(x,i), by simp [h], ?_⟩
    dsimp only [view]
    rw [ex, e]

theorem certified_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (h : certificate σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      4 ≤ (colors (σ * Equiv.swap x y) \ colors σ).card := by
  obtain ⟨s, a, old, B, L, good, fixed, cover, circle, line, budget⟩ := h
  have tiesCap (ij : Fin n × Fin n) (hij : ij ∈ pairs a) :
      (s.filter (fun p => view σ p ij.1 = view σ p ij.2)).card ≤ L :=
    (bisector_bound σ s (mem_filter.mp hij).2.ne).trans line
  obtain ⟨⟨x,y⟩, hv, gain⟩ := exists_four s a old (view σ) B L circle tiesCap budget
  refine ⟨x, y, (good _ hv).1, (good _ hv).2, gain.trans (card_le_card ?_)⟩
  intro c hc
  obtain ⟨hm, hn⟩ := mem_sdiff.mp hc
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hm
  obtain ⟨hx, hy⟩ := fixed _ hv i hi
  exact mem_sdiff.mpr ⟨visible σ x y i hx hy, fun hold => hn (cover _ hv i hi hold)⟩

/-- This is an implication, not an unconditional proof of the target. -/
theorem to_submitted_step
    (geometry : ∀ n : ℕ, 6 ≤ n → ∀ σ : Equiv.Perm (Fin n),
      Fin.revPerm * σ * Fin.revPerm = σ → certificate σ) :
    OMA.R_oeis_a320574_R1_H2_R1.H2 := by
  intro n hn σ hσ
  exact certified_swap σ (geometry n hn σ hσ)

end H2Bridge
end

namespace H2SwapTailCore
open Finset

/-- The strong row-exchange property on a specified board. -/
abbrev Swap {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∃ x y : Fin n, x ≠ y ∧
    (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
    4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card

/-- A surplus over the row-exchange trials gives four new colors on this board. -/
theorem of_average {n : ℕ} (σ : Equiv.Perm (Fin n))
    (trials : ∃ x : Fin n, ∃ s : Finset (Fin n),
      (∀ y ∈ s, H2LongRows.legal x y) ∧
      3 * s.card < ∑ y ∈ s, (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card) :
    Swap σ := by
  classical
  obtain ⟨x, s, legal, more⟩ := trials
  have hit : ∃ y ∈ s, 4 ≤ (H2Bridge.colors (σ * Equiv.swap x y) \ H2Bridge.colors σ).card := by
    by_contra! fail
    have bounded := sum_le_sum (s := s) (g := fun _ => 3)
      (fun y hy => Nat.le_of_lt_succ (fail y hy))
    simp only [sum_const, smul_eq_mul] at bounded
    omega
  obtain ⟨y, hy, gain⟩ := hit
  exact ⟨x, y, (legal y hy).1, (legal y hy).2, gain⟩


end H2SwapTailCore

theorem OMA.solution : OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H1_R1_H1_R1.H4 := by
  intro n par lo hi σ turn
  letI : NeZero n := ⟨by omega⟩
  exact H2SwapTailCore.of_average σ (H2Swap85To200.trials lo hi σ turn)
