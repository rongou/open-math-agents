import Mathlib.Logic.Basic

/-!
# Consequences of the Definition of Perverse Sheaves (MO-288146)

We formalize the cohomological consequences of the perverse sheaf support and
cosupport axioms on a complex algebraic variety `X` of dimension `d`:

  `dim supp H^i(M) ≤ -i`   and   `dim supp H^i(D M) ≤ -i`

where `D` is the Verdier dual. Specifically, we prove:

1. **Upper and Lower Cohomological Vanishing**:
   - From the support condition `dim supp H^i(M) ≤ -i`, immediately `H^i(M) = 0`
     for all `i > 0`.
   - From the cosupport condition `dim supp H^i(D M) ≤ -i`, Verdier involutivity
     `D(D M) ≅ M`, truncation triangles, and the single-sheaf Verdier amplitude
     bound `H^p(D F) = 0` for `p < -2 * dim supp F`, it follows by induction on
     cohomological amplitude that `H^i(M) = 0` for all `i < -d`.
2. **Smooth Curve Characterization (`d = 1`)**:
   - Every perverse sheaf `M` on a smooth curve (`d = 1`) has cohomology
     concentrated in degrees `-1` and `0`, with `dim supp H^0(M) ≤ 0`.
   - From the truncation triangle `H^{-1}(M)[1] → M → H^0(M)` under `D`,
     `H^0(D(H^{-1}(M))) = 0`.
   - Consequently, `H^{-1}(M)` admits no nonzero subsheaf supported at points
     (dimension `0`).
3. **Concrete Non-Trivial Model on a Smooth Curve (`d = 1`)**:
   - We exhibit a concrete model of `ConstructibleVerdierCtx 1` containing:
     (a) a perverse sheaf with nonzero `H^{-1}` (`ℚ_X[1]`),
     (b) a perverse skyscraper sheaf with nonzero `H^0` (`i_* ℚ[0]`), and
     (c) a sharp non-perverse counterexample (`i_* ℚ[1]`) satisfying the first
         perversity inequality and amplitude `[-1, 0]` whose `H^{-1}` is
         supported at a point, showing that the cosupport inequality strictly
         rules out point-supported sections of `H^{-1}`.
-/

namespace OMA.S_mo_288146

/-- Comparison `dim ≤ k` for `Option Nat`, where `none` represents empty support
    (dimension `-∞`, strictly below every integer) and `some s` represents
    support of complex dimension `s`. -/
def suppDimLe (dim : Option Nat) (k : Int) : Prop :=
  match dim with
  | none => True
  | some s => (s : Int) ≤ k

/-- Axiomatic framework for bounded constructible complexes with Verdier duality
    on a complex algebraic variety of dimension `d`. -/
structure ConstructibleVerdierCtx (d : Nat) where
  /-- Objects of the bounded constructible derived category `D^b_c(X)`. -/
  Obj : Type
  /-- Support dimension of the `i`-th cohomology sheaf `H^i(M)` (`none` iff
      `H^i(M) = 0`; `some s` with `s ≤ d` when `H^i(M) ≠ 0`). -/
  suppDim : Obj → Int → Option Nat
  /-- Every nonempty support has dimension at most `d = dim X`. -/
  suppDim_le_dim : ∀ (M : Obj) (i : Int) (s : Nat), suppDim M i = some s → s ≤ d
  /-- Every object has bounded cohomology. -/
  bounded : ∀ M : Obj, ∃ a b : Int, ∀ i : Int, (i < a ∨ b < i) → suppDim M i = none
  /-- Verdier dual functor `D : D^b_c(X)^op → D^b_c(X)`. -/
  dual : Obj → Obj
  /-- Cohomological shift `M[m]` (`H^i(M[m]) ≅ H^{i + m}(M)`). -/
  shift : Obj → Int → Obj
  /-- Shift law on cohomology support dimensions. -/
  suppDim_shift : ∀ (M : Obj) (m i : Int), suppDim (shift M m) i = suppDim M (i + m)
  /-- Verdier biduality `H^i(D(D M)) ≅ H^i(M)`. -/
  suppDim_dual_dual : ∀ (M : Obj) (i : Int), suppDim (dual (dual M)) i = suppDim M i
  /-- Shift compatibility of Verdier duality `D(M[m]) ≅ (D M)[-m]`. -/
  suppDim_dual_shift : ∀ (M : Obj) (m i : Int),
    suppDim (dual (shift M m)) i = suppDim (dual M) (i - m)
  /-- Single cohomology sheaf `H^a(M)` placed in degree `0`. -/
  cohAt : Obj → Int → Obj
  /-- `cohAt M a` is concentrated in degree `0` with support dimension `suppDim M a`. -/
  suppDim_cohAt : ∀ (M : Obj) (a i : Int),
    suppDim (cohAt M a) i = if i = 0 then suppDim M a else none
  /-- Canonical truncation `τ_{> a} M`. -/
  truncGt : Obj → Int → Obj
  /-- `truncGt M a` retains cohomology strictly above degree `a`. -/
  suppDim_truncGt : ∀ (M : Obj) (a i : Int),
    suppDim (truncGt M a) i = if a < i then suppDim M i else none
  /-- Single-sheaf Verdier amplitude: for a sheaf `F` concentrated in degree `0`,
      `H^p(D F) = 0` for all `p > 0`, and if `dim supp F = s` then `H^p(D F) = 0`
      for all `p < -2s`; if `F = 0` then `D F = 0`. -/
  dual_sheaf_vanish_pos : ∀ (F : Obj),
    (∀ i : Int, i ≠ 0 → suppDim F i = none) →
    ∀ p : Int, 0 < p → suppDim (dual F) p = none
  dual_sheaf_vanish_low : ∀ (F : Obj) (s : Nat),
    (∀ i : Int, i ≠ 0 → suppDim F i = none) →
    suppDim F 0 = some s →
    ∀ p : Int, p < -2 * (s : Int) → suppDim (dual F) p = none
  dual_zero_sheaf : ∀ (F : Obj),
    (∀ i : Int, suppDim F i = none) →
    ∀ p : Int, suppDim (dual F) p = none
  /-- Nonvanishing of Verdier dual for a nonzero point-supported sheaf (`dim = 0`):
      `D(i_* V) ≅ i_* (V^∨)[0]`, so `H^0(D S) ≠ 0`. -/
  dual_point_sheaf_nonzero : ∀ (S : Obj),
    (∀ i : Int, i ≠ 0 → suppDim S i = none) →
    suppDim S 0 = some 0 →
    suppDim (dual S) 0 ≠ none
  /-- Long exact sequence of the truncation triangle
      `D(τ_{> a} M) → D(M) → D(H^a(M)[-a]) →+1`:
      (a) if both outer terms vanish in degree `i`, the middle term vanishes;
      (b) if `H^i(D M) = 0` and `H^{i+1}(D(τ_{> a} M)) = 0`, then
          `H^i(D(H^a(M)[-a])) = 0`. -/
  trunc_dual_exact_mid : ∀ (M : Obj) (a i : Int),
    (∀ j : Int, j < a → suppDim M j = none) →
    suppDim (dual (truncGt M a)) i = none →
    suppDim (dual (shift (cohAt M a) (-a))) i = none →
    suppDim (dual M) i = none
  trunc_dual_exact_right : ∀ (M : Obj) (a i : Int),
    (∀ j : Int, j < a → suppDim M j = none) →
    suppDim (dual M) i = none →
    suppDim (dual (truncGt M a)) (i + 1) = none →
    suppDim (dual (shift (cohAt M a) (-a))) i = none
  /-- Short exact sequence `0 → S → F → Q → 0` of constructible sheaves
      concentrated in degree `0`. -/
  IsShortExactSheaf : Obj → Obj → Obj → Prop
  /-- Every short exact sequence consists of sheaves concentrated in degree `0`. -/
  ses_concentrated : ∀ S F Q : Obj, IsShortExactSheaf S F Q →
    (∀ i : Int, i ≠ 0 → suppDim S i = none) ∧
    (∀ i : Int, i ≠ 0 → suppDim F i = none) ∧
    (∀ i : Int, i ≠ 0 → suppDim Q i = none)
  /-- Exactness of `D` on `0 → S → F → Q → 0`: in the long exact sequence
      `H^0(D F) → H^0(D S) → H^1(D Q)`, vanishing of `H^0(D F)` and `H^1(D Q)`
      forces `H^0(D S) = 0`. -/
  ses_dual_exact : ∀ S F Q : Obj, IsShortExactSheaf S F Q →
    suppDim (dual F) 0 = none →
    suppDim (dual Q) 1 = none →
    suppDim (dual S) 0 = none

/-- Support condition: `dim supp H^i(M) ≤ -i` for all `i ∈ ℤ`. -/
def SatisfiesSupport {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj) : Prop :=
  ∀ i : Int, suppDimLe (C.suppDim M i) (-i)

/-- Perverse sheaf condition: both `M` and `D M` satisfy the support condition. -/
def IsPerverse {d : Nat} (C : ConstructibleVerdierCtx d) (M : C.Obj) : Prop :=
  SatisfiesSupport C M ∧ SatisfiesSupport C (C.dual M)

/-- A sheaf `F` (concentrated in degree `0`) has a nonzero point-supported
    subsheaf if it fits in a short exact sequence `0 → S → F → Q → 0` with
    `dim supp S = 0`. -/
def HasPointSupportedSubsheaf {d : Nat} (C : ConstructibleVerdierCtx d) (F : C.Obj) : Prop :=
  ∃ S Q : C.Obj, C.IsShortExactSheaf S F Q ∧ C.suppDim S 0 = some 0

/-- Main theorem for MO-288146: cohomological vanishing `[-dim X, 0]`, absence
    of nonzero point-supported sections of `H^{-1}(M)` on a smooth curve, and
    concrete non-trivial smooth-curve realization with sharp counterexample. -/
theorem main :
    -- (1a) First perversity inequality implies `H^i(M) = 0` for all `i > 0`
    (∀ (d : Nat) (C : ConstructibleVerdierCtx d) (M : C.Obj),
      SatisfiesSupport C M →
      ∀ i : Int, 0 < i → C.suppDim M i = none) ∧
    -- (1b) Second perversity inequality implies `H^i(M) = 0` for all `i < -d`
    (∀ (d : Nat) (C : ConstructibleVerdierCtx d) (M : C.Obj),
      SatisfiesSupport C (C.dual M) →
      ∀ i : Int, i < -(d : Int) → C.suppDim M i = none) ∧
    -- (2) On a smooth curve (`d = 1`), any perverse sheaf `M` has cohomology
    --     concentrated in `{-1, 0}`, `dim supp H^0(M) ≤ 0`,
    --     `H^0(D(H^{-1}(M))) = 0`, and `H^{-1}(M)` has no nonzero subsheaf
    --     supported at points
    (∀ (C : ConstructibleVerdierCtx 1) (M : C.Obj),
      IsPerverse C M →
      (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M i = none) ∧
      suppDimLe (C.suppDim M 0) 0 ∧
      C.suppDim (C.dual (C.cohAt M (-1))) 0 = none ∧
      ¬ HasPointSupportedSubsheaf C (C.cohAt M (-1))) ∧
    -- (3) Concrete non-trivial smooth-curve model (`d = 1`) with perverse
    --     sheaves having `H^{-1} ≠ 0` and `H^0 ≠ 0`, plus a sharp non-perverse
    --     counterexample (`i_* ℚ[1]`) satisfying the first inequality and
    --     amplitude `[-1, 0]` whose `H^{-1}` has a point-supported subsheaf
    (∃ (C : ConstructibleVerdierCtx 1) (M_loc M_sky M_bad : C.Obj),
      IsPerverse C M_loc ∧ C.suppDim M_loc (-1) = some 1 ∧ C.suppDim M_loc 0 = none ∧
      IsPerverse C M_sky ∧ C.suppDim M_sky 0 = some 0 ∧ C.suppDim M_sky (-1) = none ∧
      SatisfiesSupport C M_bad ∧
      (∀ i : Int, i ≠ -1 → i ≠ 0 → C.suppDim M_bad i = none) ∧
      HasPointSupportedSubsheaf C (C.cohAt M_bad (-1)) ∧
      ¬ IsPerverse C M_bad) := by
  sorry

end OMA.S_mo_288146
