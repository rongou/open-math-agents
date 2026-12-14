import Mathlib.Tactic.Ring

namespace OMA.S_mo_249626

/-!
# Non-Rationality of Minimal del Pezzo Surfaces of Degree 1 and 2 (`mo-249626`)

Let `S` be a minimal del Pezzo surface of degree `d = K_S^2 ∈ {1, 2, 3}` over a field `k`
with `Pic(S) = ℤ[-K_S]`. Any birational map `S ⇢ ℙ²_k` (or to a conic bundle) pulls back
the linear system of lines (or fibers) to a mobile system `H ⊂ |-n K_S|` (`n ≥ 1`) with
base points of degrees `d_j ≥ 1` and multiplicities `ν_j ≥ 0` satisfying the self-intersection
and canonical adjunction equations.

We formalize:
1. **Noether–Fano Inequality & Maximal Singularity Degree Bound** (general `d ≥ 1`):
   Every solution to the `ℙ²` equations (`d n² - ∑ d_j ν_j² = 1`, `d n - ∑ d_j ν_j = 3`)
   or the conic-bundle equations (`d n² - ∑ d_j ν_j² = 0`, `d n - ∑ d_j ν_j = 2`) has a
   maximal singularity `(d_j, ν_j)` with `ν_j > n` and `d_j < d`.
2. **Degree 1 Unconditional Non-Rationality & Birational Rigidity (`d = 1`)**:
   No solution exists to either the `ℙ²` equations or the conic-bundle equations.
3. **Degree 2 Bertini Untwisting & Non-Rationality Descent (`d = 2`)**:
   Uniqueness of the maximal singularity (`d_j = 1`), exact Bertini involution
   `(3n - 2ν, 4n - 3ν)` preserving `2n² - ν²` and `2n - ν` while strictly decreasing `n`,
   and full infinite-descent non-rationality for Bertini-closed mobile families.
4. **Degree 3 Geiser & Bertini Untwisting (Manin's Theorem, `d = 3`)**:
   Every maximal singularity has degree `1` or `2`, with exact Geiser `(2n - ν, 3n - 2ν)`
   and Bertini `(5n - 4ν, 6n - 5ν)` involutions strictly decreasing `n`, plus full descent.
5. **Sharpness at `d = 4, 5` & Concrete del Pezzo Picard Lattice `ℤ^{1, r}`**:
   Explicit solutions to the Noether–Fano equations at `d = 4, 5`, and concrete
   intersection pairing on `ℤ^{1, r}` (`r = 6, 7, 8`) with `K_r² = 9 - r` and isometric
   blow-down `e_7^⊥ ≃ ℤ^{1, 6}` from degree 2 to degree 3.
-/

/-- Weighted sum `∑ d_j ν_j` of blowup center degrees times multiplicities. -/
def sumLinear (cs : List (ℕ × ℕ)) : ℕ :=
  (cs.map (fun p => p.1 * p.2)).sum

/-- Weighted sum `∑ d_j ν_j²` of blowup center degrees times squared multiplicities. -/
def sumQuad (cs : List (ℕ × ℕ)) : ℕ :=
  (cs.map (fun p => p.1 * p.2 ^ 2)).sum

/-- All blowup centers have positive residue-field degree `d_j ≥ 1`. -/
def validCenters (cs : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ cs, 1 ≤ p.1

/-- Noether–Fano intersection equations for a birational map `S ⇢ ℙ²_k` from a
rank-1 del Pezzo surface of degree `d`. -/
def satisfiesP2 (d n : ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  1 ≤ n ∧ validCenters cs ∧
  sumQuad cs + 1 = d * n ^ 2 ∧
  sumLinear cs + 3 = d * n

/-- Noether–Fano intersection equations for a birational map `S ⇢ C` to a conic bundle
from a rank-1 del Pezzo surface of degree `d`. -/
def satisfiesConic (d n : ℕ) (cs : List (ℕ × ℕ)) : Prop :=
  1 ≤ n ∧ validCenters cs ∧
  sumQuad cs = d * n ^ 2 ∧
  sumLinear cs + 2 = d * n

/-- Bertini involution on `(n, ν)` at a degree-1 point on a degree-2 del Pezzo surface. -/
def bertini2 (n ν : ℤ) : ℤ × ℤ :=
  (3 * n - 2 * ν, 4 * n - 3 * ν)

/-- Geiser involution on `(n, ν)` at a degree-1 point on a degree-3 cubic surface. -/
def geiser3 (n ν : ℤ) : ℤ × ℤ :=
  (2 * n - ν, 3 * n - 2 * ν)

/-- Bertini involution on `(n, ν)` at a degree-2 point on a degree-3 cubic surface. -/
def bertini3 (n ν : ℤ) : ℤ × ℤ :=
  (5 * n - 4 * ν, 6 * n - 5 * ν)

/-- Replace the first occurrence of `(d₀, ν₀)` in `cs` by `(d₀, ν₁)` (used for untwisting). -/
def replaceFirst (d₀ ν₀ ν₁ : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | p :: ps => if p = (d₀, ν₀) then (d₀, ν₁) :: ps else p :: replaceFirst d₀ ν₀ ν₁ ps

/-- Minkowski intersection pairing on the del Pezzo Picard lattice `ℤ^{1, r}`:
`(h, e) · (h', e') = h * h' - ∑_i e_i * e'_i`. -/
def dpPair {r : ℕ} (v w : ℤ × (Fin r → ℤ)) : ℤ :=
  v.1 * w.1 - (List.finRange r).foldl (fun acc i => acc + v.2 i * w.2 i) 0

/-- Canonical class `K_r = (-3, 1, ..., 1)` in `ℤ^{1, r}`. -/
def dpCanonical (r : ℕ) : ℤ × (Fin r → ℤ) :=
  (-3, fun _ => 1)

/-- Exceptional `(-1)`-curve `e_k` in `ℤ^{1, r}`. -/
def dpExceptional {r : ℕ} (k : Fin r) : ℤ × (Fin r → ℤ) :=
  (0, fun i => if i = k then 1 else 0)

/-- Blow-down map `ℤ^{1, 6} → ℤ^{1, 7}` embedding the cubic surface lattice as `e_6^⊥`. -/
def dpBlowUp67 (v : ℤ × (Fin 6 → ℤ)) : ℤ × (Fin 7 → ℤ) :=
  (v.1, fun i => if h : i.val < 6 then v.2 ⟨i.val, h⟩ else 0)

/-- Main theorem establishing the Noether–Fano inequality, unconditional degree-1
non-rationality, degree-2 Bertini untwisting and descent, degree-3 Geiser/Bertini
untwisting and descent, sharpness at degrees 4 and 5, and concrete del Pezzo lattice
blow-down geometry. -/
theorem main :
    -- Part 1: Noether–Fano inequality & maximal singularity degree bound (general d ≥ 1)
    ((∀ d n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 d n cs →
        ∃ p ∈ cs, n < p.2 ∧ p.1 < d) ∧
      (∀ d n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesConic d n cs →
        ∃ p ∈ cs, n < p.2 ∧ p.1 < d)) ∧
    -- Part 2: Degree 1 unconditional non-rationality (neither ℙ² nor conic bundle)
    ((∀ n : ℕ, ∀ cs : List (ℕ × ℕ), ¬ satisfiesP2 1 n cs) ∧
      (∀ n : ℕ, ∀ cs : List (ℕ × ℕ), ¬ satisfiesConic 1 n cs)) ∧
    -- Part 3: Degree 2 uniqueness, Bertini involution, and infinite-descent non-rationality
    ((∀ n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 2 n cs →
        ∀ p ∈ cs, n < p.2 → p.1 = 1) ∧
      (∀ n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 2 n cs →
        (cs.filter (fun p => decide (n < p.2))).length = 1) ∧
      (∀ n ν : ℤ,
        bertini2 (bertini2 n ν).1 (bertini2 n ν).2 = (n, ν) ∧
        2 * (bertini2 n ν).1 ^ 2 - (bertini2 n ν).2 ^ 2 = 2 * n ^ 2 - ν ^ 2 ∧
        2 * (bertini2 n ν).1 - (bertini2 n ν).2 = 2 * n - ν) ∧
      (∀ (isMobile : ℕ → List (ℕ × ℕ) → Prop),
        (∀ n cs, isMobile n cs → satisfiesP2 2 n cs →
          ∀ ν, (1, ν) ∈ cs → n < ν →
            3 * ν ≤ 4 * n ∧
            isMobile (3 * n - 2 * ν) (replaceFirst 1 ν (4 * n - 3 * ν) cs)) →
        ∀ n cs, isMobile n cs → ¬ satisfiesP2 2 n cs)) ∧
    -- Part 4: Degree 3 Geiser & Bertini involutions and infinite-descent non-rationality (Manin)
    ((∀ n : ℕ, ∀ cs : List (ℕ × ℕ), satisfiesP2 3 n cs →
        ∀ p ∈ cs, n < p.2 → p.1 = 1 ∨ p.1 = 2) ∧
      (∀ n ν : ℤ,
        geiser3 (geiser3 n ν).1 (geiser3 n ν).2 = (n, ν) ∧
        3 * (geiser3 n ν).1 ^ 2 - (geiser3 n ν).2 ^ 2 = 3 * n ^ 2 - ν ^ 2 ∧
        3 * (geiser3 n ν).1 - (geiser3 n ν).2 = 3 * n - ν) ∧
      (∀ n ν : ℤ,
        bertini3 (bertini3 n ν).1 (bertini3 n ν).2 = (n, ν) ∧
        3 * (bertini3 n ν).1 ^ 2 - 2 * (bertini3 n ν).2 ^ 2 = 3 * n ^ 2 - 2 * ν ^ 2 ∧
        3 * (bertini3 n ν).1 - 2 * (bertini3 n ν).2 = 3 * n - 2 * ν) ∧
      (∀ (isMobile : ℕ → List (ℕ × ℕ) → Prop),
        (∀ n cs, isMobile n cs → satisfiesP2 3 n cs →
          (∀ ν, (1, ν) ∈ cs → n < ν →
            2 * ν ≤ 3 * n ∧
            isMobile (2 * n - ν) (replaceFirst 1 ν (3 * n - 2 * ν) cs)) ∧
          (∀ ν, (2, ν) ∈ cs → n < ν →
            5 * ν ≤ 6 * n ∧
            isMobile (5 * n - 4 * ν) (replaceFirst 2 ν (6 * n - 5 * ν) cs))) →
        ∀ n cs, isMobile n cs → ¬ satisfiesP2 3 n cs)) ∧
    -- Part 5: Sharpness at d = 4, 5 and concrete del Pezzo Picard lattice ℤ^{1, r}
    (satisfiesP2 5 1 [(1, 2)] ∧
      satisfiesP2 4 3 [(1, 5), (1, 3), (1, 1)] ∧
      dpPair (dpCanonical 6) (dpCanonical 6) = 3 ∧
      dpPair (dpCanonical 7) (dpCanonical 7) = 2 ∧
      dpPair (dpCanonical 8) (dpCanonical 8) = 1 ∧
      (∀ r : ℕ, ∀ k : Fin r,
        dpPair (dpExceptional k) (dpExceptional k) = -1 ∧
        dpPair (dpCanonical r) (dpExceptional k) = -1) ∧
      (∀ v w : ℤ × (Fin 6 → ℤ),
        dpPair (dpBlowUp67 v) (dpBlowUp67 w) = dpPair v w ∧
        dpPair (dpBlowUp67 v) (dpExceptional ⟨6, by omega⟩) = 0) ∧
      dpBlowUp67 (dpCanonical 6) =
        ((dpCanonical 7).1, fun i => (dpCanonical 7).2 i - (dpExceptional ⟨6, by omega⟩).2 i)) := by
  sorry

end OMA.S_mo_249626
