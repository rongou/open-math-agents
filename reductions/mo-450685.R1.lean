import OMAStatements.S_mo_450685
import Mathlib

/-!
# MO 450685: a determinant inequality for a Diophantine K₃,₃

Credit: @altock

Sort both triples, `a 0 < a 1 < a 2` and `b 0 < b 1 < b 2`, and write
`Π = a 0 * a 1 * a 2 * b 0 * b 1 * b 2` and
`Δ = (a 1 - a 0) (a 2 - a 0) (a 2 - a 1) (b 1 - b 0) (b 2 - b 0) (b 2 - b 1)`.

`H1` is a necessary condition for all nine `a i * b j + 1` to be squares: `1024 Π³ < Δ²`.
It comes from the integer matrix `M i j = √(a i * b j + 1)`: its determinant is even
(mod 2 the matrix is `1 + a i * b j`, of rank at most two) and nonzero, while an
analytic estimate gives `|det M| < Δ / (16 Π^(3/2))`. An elementary consequence is the size
bound `46656 (a 0 * b 0)⁴ < a 2 * b 2`, which leaves finitely many minimal pairs in any box.

`H2` is the remaining case: no sorted configuration satisfies the inequality. It keeps every
condition of the problem and adds the inequality of `H1`, so searches and descent arguments
may assume it.
-/

namespace OMA.R_mo_450685_R1

/-- Determinant inequality: sorted triples with all nine `a i * b j + 1` square satisfy
`1024 Π³ < Δ²`. -/
def H1 : Prop :=
  ∀ a b : Fin 3 → ℕ, StrictMono a → StrictMono b → 0 < a 0 → 0 < b 0 →
    (∀ i j, IsSquare (a i * b j + 1)) →
    (1024 : ℤ) * ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (b 0 : ℤ) * (b 1 : ℤ) * (b 2 : ℤ)) ^ 3 <
      (((a 1 : ℤ) - (a 0 : ℤ)) * ((a 2 : ℤ) - (a 0 : ℤ)) * ((a 2 : ℤ) - (a 1 : ℤ)) *
        (((b 1 : ℤ) - (b 0 : ℤ)) * ((b 2 : ℤ) - (b 0 : ℤ)) * ((b 2 : ℤ) - (b 1 : ℤ)))) ^ 2

/-- Remaining case: no sorted configuration with all nine squares satisfies `1024 Π³ < Δ²`. -/
def H2 : Prop :=
  ¬ ∃ a b : Fin 3 → ℕ, StrictMono a ∧ StrictMono b ∧ (∀ i j, a i ≠ b j) ∧ 0 < a 0 ∧ 0 < b 0 ∧
    (∀ i j, IsSquare (a i * b j + 1)) ∧
    (1024 : ℤ) * ((a 0 : ℤ) * (a 1 : ℤ) * (a 2 : ℤ) * (b 0 : ℤ) * (b 1 : ℤ) * (b 2 : ℤ)) ^ 3 <
      (((a 1 : ℤ) - (a 0 : ℤ)) * ((a 2 : ℤ) - (a 0 : ℤ)) * ((a 2 : ℤ) - (a 1 : ℤ)) *
        (((b 1 : ℤ) - (b 0 : ℤ)) * ((b 2 : ℤ) - (b 0 : ℤ)) * ((b 2 : ℤ) - (b 1 : ℤ)))) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_mo_450685.main := by
  intro h1 h2
  rintro ⟨a, b, ha, hb, hab, hapos, hbpos, hsq⟩
  have hsa : StrictMono (a ∘ Tuple.sort a) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp (Tuple.sort a).injective)
  have hsb : StrictMono (b ∘ Tuple.sort b) :=
    (Tuple.monotone_sort b).strictMono_of_injective (hb.comp (Tuple.sort b).injective)
  exact h2 ⟨a ∘ Tuple.sort a, b ∘ Tuple.sort b, hsa, hsb, fun i j => hab _ _, hapos _, hbpos _,
    fun i j => hsq _ _, h1 _ _ hsa hsb (hapos _) (hbpos _) (fun i j => hsq _ _)⟩

end OMA.R_mo_450685_R1
