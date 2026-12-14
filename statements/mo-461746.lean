import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Complexification isomorphism `sl_n(ℂ) ≅ su(n) ⊗_ℝ ℂ`

Source: https://mathoverflow.net/questions/461746 (question body stating that
`sl_n(ℂ)` is isomorphic to `su(n) ⊗_ℝ ℂ`).
Credit: @yhay81

For every `n : ℕ`, let `su n` be the real Lie algebra of skew-Hermitian traceless `n × n`
complex matrices (`Aᴴ = -A ∧ A.trace = 0`) and `sl n` be the complex Lie algebra of traceless
`n × n` complex matrices (`M.trace = 0`). We prove:
1. `su n` is closed under the commutator bracket `[X, Y] = X * Y - Y * X`.
2. Every `M ∈ sl n` decomposes uniquely as `M = A + Complex.I • B` with `A, B ∈ su n`
   (i.e. the map `(A, B) ↦ A + I • B` is a bijection `su n × su n → sl n`), with explicit
   components `A = (1 / 2 : ℂ) • (M - Mᴴ)` and `B = (-(Complex.I / 2)) • (M + Mᴴ)`.
3. This bijection preserves the complexified Lie bracket:
   `[A₁ + I • B₁, A₂ + I • B₂] = ([A₁, A₂] - [B₁, B₂]) + I • ([A₁, B₂] + [B₁, A₂])`.

Not stated here: the characteristic-`p` Lie algebra cohomology `H*(sl_n(k); k)` and its
exterior algebra threshold in `p`.
-/

namespace OMA.S_mo_461746

open Matrix

/-- The real Lie algebra `su(n)` of skew-Hermitian traceless `n × n` complex matrices. -/
abbrev su (n : ℕ) := {A : Matrix (Fin n) (Fin n) ℂ // Aᴴ = -A ∧ A.trace = 0}

/-- The complex Lie algebra `sl_n(ℂ)` of traceless `n × n` complex matrices. -/
abbrev sl (n : ℕ) := {M : Matrix (Fin n) (Fin n) ℂ // M.trace = 0}

/-- The matrix commutator Lie bracket `[X, Y] = X * Y - Y * X`. -/
def lieBracket {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  X * Y - Y * X

/-- The complexification map `su(n) × su(n) → sl_n(ℂ)`, `(A, B) ↦ A + I • B`. -/
def complexify (n : ℕ) (p : su n × su n) : sl n :=
  ⟨p.1.1 + Complex.I • p.2.1, by
    rw [Matrix.trace_add, Matrix.trace_smul, p.1.2.2, p.2.2.2, smul_zero, add_zero]⟩

theorem main :
    ∀ n : ℕ,
      (∀ A B : su n,
        (lieBracket A.1 B.1)ᴴ = -lieBracket A.1 B.1 ∧ (lieBracket A.1 B.1).trace = 0) ∧
      Function.Bijective (complexify n) ∧
      (∀ p q : su n × su n,
        lieBracket (complexify n p).1 (complexify n q).1 =
          (lieBracket p.1.1 q.1.1 - lieBracket p.2.1 q.2.1) +
            Complex.I • (lieBracket p.1.1 q.2.1 + lieBracket p.2.1 q.1.1)) := by
  sorry

end OMA.S_mo_461746
