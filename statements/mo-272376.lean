import Mathlib

/-! # Lower and upper bounds for number of ideals
Source: https://mathoverflow.net/questions/272376

We prove `2^(r^(s-1)) ≤ b(r,s,q) ≤ q^(N²)`, where
`N = ∑ d ∈ Ico 2 s, r^d`, for every finite field and every s ≥ 3.
The lower bound counts coordinate subspaces of the top homogeneous component.

We represent `J²/Jˢ` in its word basis. Two-sided ideals of the ambient
truncated free algebra contained in this space are precisely linear subspaces
stable under prepending and appending each generator. The two shift operators
below implement these operations on coefficients, with truncation at degree s.
-/
namespace OMA.S_mo_272376
abbrev Word (r s : ℕ) := Σ d : ↑(Finset.Ico 2 s), (Fin d.val → Fin r)

def leftShift {K : Type} [Zero K] {r s : ℕ} (a : Fin r)
    (f : Word r s → K) (w : Word r s) : K :=
  if h : 3 ≤ w.1.val then
    if w.2 ⟨0, by have := (Finset.mem_Ico.mp w.1.property).1; omega⟩ = a then
      f ⟨⟨w.1.val - 1, Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_Ico.mp w.1.property).2; omega⟩⟩,
        fun i => w.2 ⟨i.val + 1, by have := i.isLt; dsimp at this; omega⟩⟩ else 0 else 0

def rightShift {K : Type} [Zero K] {r s : ℕ} (a : Fin r)
    (f : Word r s → K) (w : Word r s) : K :=
  if h : 3 ≤ w.1.val then
    if w.2 ⟨w.1.val - 1, by omega⟩ = a then
      f ⟨⟨w.1.val - 1, Finset.mem_Ico.mpr ⟨by omega, by have := (Finset.mem_Ico.mp w.1.property).2; omega⟩⟩,
        fun i => w.2 ⟨i.val, by have := i.isLt; dsimp at this; omega⟩⟩ else 0 else 0

def Ideals (K : Type) [Field K] (r s : ℕ) :=
  { U : Submodule K (Word r s → K) //
    ∀ (a : Fin r) (f : Word r s → K), f ∈ U →
      leftShift a f ∈ U ∧ rightShift a f ∈ U }

theorem main : ∀ (K : Type) [Field K] [Finite K] (r s : ℕ), 3 ≤ s →
    2 ^ (r ^ (s - 1)) ≤ Nat.card (Ideals K r s) ∧
    Nat.card (Ideals K r s) ≤
      (Nat.card K) ^ ((∑ d ∈ Finset.Ico 2 s, r ^ d) ^ 2) := by sorry
end OMA.S_mo_272376
