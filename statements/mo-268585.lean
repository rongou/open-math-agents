import Mathlib.Data.Int.Basic

/-!
# Gelfand-Tsetlin Basis vs. Semistandard Young Tableau Basis in Schur Modules (MathOverflow 268585)

For a partition `λ = (λ₁ ≥ λ₂ ≥ ... ≥ λₙ)` of length `n`, two canonical combinatorial families
index bases of the irreducible `GLₙ`-representation `L_λ ≅ 𝕊^λ V`:
1. **Gelfand-Tsetlin (GT) patterns** `(a_{k,j})_{0 ≤ j ≤ k < n}` satisfying `a_{n-1,j} = λ_j`
   and the interlacing inequalities `a_{k+1,j} ≥ a_{k,j} ≥ a_{k+1,j+1}`.
2. **Semistandard Young Tableaux (SSYTs)** of shape `λ` with entries in `{1, ..., n}`,
   weakly increasing along rows and strictly increasing down columns.

We formalize:
1. The standard **weight-preserving bijection** `GTPattern n lam ≃ SSYT n lam` for arbitrary
   `n ≥ 1` and arbitrary partition `lam` (with explicit inverse maps and weight preservation).
2. The **explicit discrepancy in `GL₃` for `λ = (2, 1, 0)`** on the 2-dimensional `(1, 1, 1)`
   weight space of `𝕊^{(2,1)} ℚ³ = (⋀² ℚ³ ⊗ ℚ³) / Garnir`:
   - The two SSYT basis vectors `v_{T₁}, v_{T₂}` and the `GL₂` Casimir action `E₁₂ E₂₁`
     (via the Garnir relation `(e₁ ∧ e₂) ⊗ e₃ - (e₁ ∧ e₃) ⊗ e₂ + (e₂ ∧ e₃) ⊗ e₁ = 0`).
   - The unique `GL₂`-eigenvector (GT) basis `(g₁, g₂)` with eigenvalues `2` and `0` is
     triangular (`g₁ = 2 v_{T₁} - v_{T₂}`, `g₂ = v_{T₂}`) and orthogonal under the
     `U(3)`-invariant form `⟨v_{T₁}, v_{T₁}⟩ = 2`, `⟨v_{T₂}, v_{T₂}⟩ = 2`, `⟨v_{T₁}, v_{T₂}⟩ = 1`,
     whereas `(v_{T₁}, v_{T₂})` is neither orthogonal nor a `GL₂`-eigenbasis.
-/

namespace OMA.S_mo_268585

/-- A partition of length `n`: a weakly decreasing sequence `lam 0 ≥ lam 1 ≥ ... ≥ lam (n - 1)`. -/
structure Partition (n : Nat) where
  part : Nat → Nat
  antitone : ∀ i j : Nat, i ≤ j → j < n → part j ≤ part i
  zero_outside : ∀ i : Nat, n ≤ i → part i = 0

/-- A Gelfand-Tsetlin pattern of shape `lam` for `GLₙ`. -/
structure GTPattern (n : Nat) (lam : Partition n) where
  val : Nat → Nat → Nat
  top_eq : ∀ j : Nat, j < n → val (n - 1) j = lam.part j
  interlace_left : ∀ k j : Nat, k + 1 < n → j ≤ k → val k j ≤ val (k + 1) j
  interlace_right : ∀ k j : Nat, k + 1 < n → j ≤ k → val (k + 1) (j + 1) ≤ val k j
  zero_outside : ∀ k j : Nat, n ≤ k ∨ k < j → val k j = 0

/-- A semistandard Young tableau of shape `lam` with entries in `{1, ..., n}`. -/
structure SSYT (n : Nat) (lam : Partition n) where
  entry : Nat → Nat → Nat
  in_range : ∀ r c : Nat, r < n → c < lam.part r → 1 ≤ entry r c ∧ entry r c ≤ n
  zero_outside : ∀ r c : Nat, n ≤ r ∨ lam.part r ≤ c → entry r c = 0
  row_weak : ∀ r c : Nat, r < n → c + 1 < lam.part r → entry r c ≤ entry r (c + 1)
  col_strict : ∀ r c : Nat, r + 1 < n → c < lam.part (r + 1) → entry r c < entry (r + 1) c

/-- Sum of `f 0 + f 1 + ... + f k`. -/
def sumNat : Nat → (Nat → Nat) → Nat
  | 0, f => f 0
  | m + 1, f => sumNat m f + f (m + 1)

/-- Count of `x < bound` satisfying predicate `p x`. -/
def countBelow (bound : Nat) (p : Nat → Bool) : Nat :=
  match bound with
  | 0 => 0
  | b + 1 => countBelow b p + (if p b then 1 else 0)

/-- The `i`-th weight coordinate of a Gelfand-Tsetlin pattern (`0 ≤ i < n`). -/
def gtWeight {n : Nat} {lam : Partition n} (G : GTPattern n lam) (i : Nat) : Nat :=
  if i = 0 then G.val 0 0
  else sumNat i (G.val i) - sumNat (i - 1) (G.val (i - 1))

/-- The `i`-th weight coordinate of an SSYT (`0 ≤ i < n`): number of occurrences of `i + 1`. -/
def ssytWeight {n : Nat} {lam : Partition n} (T : SSYT n lam) (i : Nat) : Nat :=
  match n with
  | 0 => 0
  | m + 1 =>
    sumNat m (fun r => countBelow (lam.part r) (fun c => decide (T.entry r c = i + 1)))

/-- Forward map from GT patterns to SSYTs: cell `(r, c)` receives `r + 1 + #{k ∈ [r, n) : G.val k r ≤ c}`. -/
def gtToSsytEntry {n : Nat} {lam : Partition n} (G : GTPattern n lam) (r c : Nat) : Nat :=
  if r < n ∧ c < lam.part r then
    r + 1 + countBelow n (fun k => decide (r ≤ k ∧ G.val k r ≤ c))
  else 0

/-- Inverse map from SSYTs to GT patterns: `a_{k,j} = #{c < lam_j : T_{j,c} ≤ k + 1}`. -/
def ssytToGtVal {n : Nat} {lam : Partition n} (T : SSYT n lam) (k j : Nat) : Nat :=
  if k < n ∧ j ≤ k then
    countBelow (lam.part j) (fun c => decide (T.entry j c ≤ k + 1))
  else 0

/-- Elements of the 2D `(1, 1, 1)` weight space `W` of `𝕊^{(2,1)} ℚ³` in the SSYT basis `(v_{T₁}, v_{T₂})`. -/
structure Weight111Vec where
  c1 : Int
  c2 : Int
  deriving DecidableEq

/-- Scalar multiplication on `W`. -/
def Weight111Vec.smul (a : Int) (v : Weight111Vec) : Weight111Vec :=
  ⟨a * v.c1, a * v.c2⟩

/-- Action of the `GL₂` operator `E₁₂ E₂₁` on `W` modulo the Garnir relation. -/
def gl2CasimirAction (v : Weight111Vec) : Weight111Vec :=
  ⟨2 * v.c1, -v.c1⟩

/-- The `U(3)`-invariant Shapovalov inner product on `W`, where `G = [[2, 1], [1, 2]]`. -/
def shapovalovDot (u v : Weight111Vec) : Int :=
  2 * u.c1 * v.c1 + u.c1 * v.c2 + u.c2 * v.c1 + 2 * u.c2 * v.c2

/-- First SSYT basis vector `v_{T₁}` corresponding to `[[1, 2], [3]]`. -/
def ssytVec1 : Weight111Vec := ⟨1, 0⟩

/-- Second SSYT basis vector `v_{T₂}` corresponding to `[[1, 3], [2]]`. -/
def ssytVec2 : Weight111Vec := ⟨0, 1⟩

/-- First Gelfand-Tsetlin basis vector `g₁ = 2 v_{T₁} - v_{T₂}` (`GL₂`-irrep `V_{(2,0)}`). -/
def gtVec1 : Weight111Vec := ⟨2, -1⟩

/-- Second Gelfand-Tsetlin basis vector `g₂ = v_{T₂}` (`GL₂`-irrep `V_{(1,1)}`). -/
def gtVec2 : Weight111Vec := ⟨0, 1⟩

theorem main :
    (∀ (n : Nat) (_hn : 1 ≤ n) (lam : Partition n),
      ∃ (toSSYT : GTPattern n lam → SSYT n lam) (toGT : SSYT n lam → GTPattern n lam),
        (∀ G r c, (toSSYT G).entry r c = gtToSsytEntry G r c) ∧
        (∀ T k j, (toGT T).val k j = ssytToGtVal T k j) ∧
        (∀ G, toGT (toSSYT G) = G) ∧
        (∀ T, toSSYT (toGT T) = T) ∧
        (∀ G i, i < n → ssytWeight (toSSYT G) i = gtWeight G i)) ∧
    (gl2CasimirAction gtVec1 = Weight111Vec.smul 2 gtVec1 ∧
      gl2CasimirAction gtVec2 = Weight111Vec.smul 0 gtVec2 ∧
      shapovalovDot gtVec1 gtVec2 = 0 ∧
      shapovalovDot ssytVec1 ssytVec2 ≠ 0 ∧
      (∀ c : Int, gl2CasimirAction ssytVec1 ≠ Weight111Vec.smul c ssytVec1)) := by
  sorry

end OMA.S_mo_268585
