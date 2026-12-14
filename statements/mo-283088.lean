import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Ring

namespace OMA.S_mo_283088

open Polynomial

/-- Kodaira classification of singular fibers of a minimal elliptic surface `π : X → P¹`
with a section: multiplicative fibers `I m` (for `m ≥ 1`, encoded via `m + 1` so every
constructor is valid) and the seven additive types `II`, `III`, `IV`, `I* m` (`m ≥ 0`),
`IV*`, `III*`, `II*`. -/
inductive KodairaFiber where
  | I (mPred : ℕ)
  | II
  | III
  | IV
  | IStar (m : ℕ)
  | IVStar
  | IIIStar
  | IIStar
  deriving DecidableEq

/-- Topological Euler number `e(F)` of a Kodaira singular fiber `F`. -/
def eulerNum : KodairaFiber → ℕ
  | .I mPred => mPred + 1
  | .II => 2
  | .III => 3
  | .IV => 4
  | .IStar m => m + 6
  | .IVStar => 8
  | .IIIStar => 9
  | .IIStar => 10

/-- Number of irreducible components `m(F)` of a Kodaira singular fiber `F`. -/
def numComponents : KodairaFiber → ℕ
  | .I mPred => mPred + 1
  | .II => 1
  | .III => 2
  | .IV => 3
  | .IStar m => m + 5
  | .IVStar => 7
  | .IIIStar => 8
  | .IIStar => 9

/-- Local monodromy matrix `T_F ∈ SL₂(ℤ)` (stored as `((a, b), (c, d))`) on `H¹(E, ℤ) ≅ ℤ²`
around a Kodaira singular fiber `F`. -/
def monodromyMatrix : KodairaFiber → (ℤ × ℤ) × (ℤ × ℤ)
  | .I mPred => ((1, (mPred + 1 : ℤ)), (0, 1))
  | .II => ((1, 1), (-1, 0))
  | .III => ((0, 1), (-1, 0))
  | .IV => ((0, 1), (-1, -1))
  | .IStar m => ((-1, -(m : ℤ)), (0, -1))
  | .IVStar => ((-1, -1), (1, 0))
  | .IIIStar => ((0, -1), (1, 0))
  | .IIStar => ((0, -1), (1, 1))

/-- Determinant `a d - b c` of a `2 × 2` integer matrix. -/
def matDet (M : (ℤ × ℤ) × (ℤ × ℤ)) : ℤ :=
  M.1.1 * M.2.2 - M.1.2 * M.2.1

/-- Action of a `2 × 2` integer matrix on `ℤ²`. -/
def matMulVec (M : (ℤ × ℤ) × (ℤ × ℤ)) (v : ℤ × ℤ) : ℤ × ℤ :=
  (M.1.1 * v.1 + M.1.2 * v.2, M.2.1 * v.1 + M.2.2 * v.2)

/-- Rank of the local monodromy-invariant lattice `ker(T_F - I) ⊂ H¹(E, ℤ)`:
`1` for multiplicative fibers `I_m` (`m ≥ 1`) and `0` for additive fibers. -/
def invariantRank : KodairaFiber → ℕ
  | .I _ => 1
  | _ => 0

/-- Additive indicator: `1` for additive fibers and `0` for multiplicative fibers `I_m`. -/
def additiveCount (fibers : List KodairaFiber) : ℕ :=
  fibers.foldr (fun F acc => (1 - invariantRank F) + acc) 0

/-- Sum of topological Euler numbers `∑_{F ∈ Σ} e(F)` across the singular fibers. -/
def totalFiberEuler (fibers : List KodairaFiber) : ℕ :=
  fibers.foldr (fun F acc => eulerNum F + acc) 0

noncomputable section

/-- Hirzebruch `χ_y`-polynomial under the sign convention
`χ_y(X) = ∑_{p,q} (-1)^{p+q} h^{p,q}(X) y^p ∈ ℤ[y]`:
`χ_y(pt) = 1`, `χ_y(P¹) = 1 + y`, `χ_y(P²) = 1 + y + y²`, `χ_y(E) = 0`. -/
def chiY_pt : Polynomial ℤ := 1
def chiY_P1 : Polynomial ℤ := 1 + X
def chiY_P2 : Polynomial ℤ := 1 + X + X ^ 2
def chiY_ellipticCurve : Polynomial ℤ := 0

/-- Compactly supported `χ_y`-polynomial of the open base `U = P¹ \ Σ` with `k = |Σ|` punctures. -/
def chiYc_puncturedP1 (k : ℕ) : Polynomial ℤ :=
  chiY_P1 - C (k : ℤ) * chiY_pt

/-- Compactly supported `χ_y`-polynomial of a Kodaira singular fiber `F`, computed by excision
from its irreducible rational components (`m` copies of `P¹` glued at `m` nodes for `I_m`,
or a tree of `m` rational curves glued at `m - 1` points for additive fibers). -/
def chiY_fiber (F : KodairaFiber) : Polynomial ℤ :=
  match F with
  | .I mPred => C ((mPred + 1 : ℕ) : ℤ) * chiY_P1 - C ((mPred + 1 : ℕ) : ℤ) * chiY_pt
  | _ => C ((numComponents F : ℕ) : ℤ) * chiY_P1 - C ((numComponents F - 1 : ℕ) : ℤ) * chiY_pt

/-- Naive (trivial-monodromy) stratification formula
`χ_y^{naive}(X) = χ_{y,c}(P¹ \ Σ) · χ_y(E) + ∑_{F ∈ Σ} χ_y(F)`. -/
def chiY_naive (fibers : List KodairaFiber) : Polynomial ℤ :=
  chiYc_puncturedP1 fibers.length * chiY_ellipticCurve +
    fibers.foldr (fun F acc => chiY_fiber F + acc) 0

/-- Holomorphic Euler characteristic `χ(P¹, O_{P¹}(d)) = d + 1`. -/
def chiO_P1 (d : ℤ) : ℤ := d + 1

/-- `χ_y`-polynomial of the intermediate-extension Hodge module `j_{!*} V` on `P¹` for the
weight-1 polarized VHS `V = R¹(π|_U)_* ℚ` with Hodge bundle `L = O_{P¹}(n)` and singular
fibers `fibers`:
- `Gr_F^0 DR(j_{!*} V) = O_{P¹}(-n)[0]` contributes `χ(O_{P¹}(-n)) = 1 - n`;
- `Gr_F^2 DR(j_{!*} V) = O_{P¹}(n - 2)[-1]` contributes `-χ(O_{P¹}(n - 2)) = 1 - n`;
- `Gr_F^1 DR(j_{!*} V)` is fixed by the topological Euler characteristic
  `χ(P¹, j_{!*} V) = 2 χ_c(U) + ∑_{F ∈ Σ} rk ker(T_F - I)`. -/
def chiY_IC_VHS (n : ℕ) (fibers : List KodairaFiber) : Polynomial ℤ :=
  let gr0 : ℤ := chiO_P1 (-(n : ℤ))
  let gr2 : ℤ := -chiO_P1 ((n : ℤ) - 2)
  let invSum : ℕ := fibers.foldr (fun F acc => invariantRank F + acc) 0
  let chiTop : ℤ := 2 * (2 - (fibers.length : ℤ)) + (invSum : ℤ)
  let gr1 : ℤ := chiTop - gr0 - gr2
  C gr0 + C gr1 * X + C gr2 * X ^ 2

/-- Leray / Saito MHM decomposition of `χ_y(X)` for an elliptic surface `π : X → P¹` with
a section, Hodge bundle `O_{P¹}(n)`, and Kodaira singular fibers `fibers`:
- `R⁰ π_* ℚ = ℚ_{P¹}` contributes `χ_y(P¹)`,
- `R¹ π_* ℚ = j_{!*} V[-1]` contributes `-χ_y(P¹, j_{!*} V)`,
- `R² π_* ℚ = ℚ_{P¹}(-1)[-2] ⊕ ⨁_F ℚ(-1)^{m(F)-1}[-2]` contributes
  `y · χ_y(P¹) + ∑_F (m(F) - 1) y`. -/
def chiY_leray (n : ℕ) (fibers : List KodairaFiber) : Polynomial ℤ :=
  let r0 := chiY_P1
  let r1 := -chiY_IC_VHS n fibers
  let extraVert : ℕ := fibers.foldr (fun F acc => (numComponents F - 1) + acc) 0
  let r2 := X * chiY_P1 + C (extraVert : ℤ) * X
  r0 + r1 + r2

/-- Compactly supported `χ_y`-polynomial `χ_{y,c}(U, V)` of the weight-1 VHS `V` on
`U = P¹ \ Σ`, obtained by excision `0 → j_! V → j_{!*} V → ⨁_{F ∈ Σ} ker(T_F - I) → 0`. -/
def chiYc_VHS (n : ℕ) (fibers : List KodairaFiber) : Polynomial ℤ :=
  let invSum : ℕ := fibers.foldr (fun F acc => invariantRank F + acc) 0
  chiY_IC_VHS n fibers - C (invSum : ℤ) * chiY_pt

/-- Compactly supported `χ_y`-polynomial `χ_{y,c}(π⁻¹(U))` of the smooth locus `π⁻¹(U) → U`
from the Leray pushforward `ℚ_U ⊕ V[-1] ⊕ ℚ_U(-1)[-2]`. -/
def chiYc_smoothLocus (n : ℕ) (fibers : List KodairaFiber) : Polynomial ℤ :=
  chiYc_puncturedP1 fibers.length * (1 + X) - chiYc_VHS n fibers

/-- Effect of blowing up `k` smooth points on a smooth complex surface: each blow-up replaces
a point by `P¹`, adding `χ_y(P¹) - χ_y(pt) = y`. -/
def chiY_blowup (P : Polynomial ℤ) (k : ℕ) : Polynomial ℤ :=
  P + C (k : ℤ) * (chiY_P1 - chiY_pt)

end

/-- Exact resolution of the Hirzebruch `χ_y`-genus stratification for an elliptically fibered
K3 surface (and general minimal elliptic surfaces `π : X → P¹` with a section and Hodge bundle
degree `n ≥ 1`, `mo-283088`):
1. **Kodaira Monodromy & Invariants**: Every Kodaira monodromy matrix `T_F` lies in `SL₂(ℤ)`;
   its fixed lattice `ker(T_F - I) ⊂ ℤ²` is rank 1 (`v.2 = 0`) iff `F = I_m` (`m ≥ 1`) and
   trivial (`v = 0`) for all seven additive types; and `e(F) - m(F) + rk ker(T_F - I) = 1`.
2. **Saito–Leray Decomposition & Fiber Independence**: Whenever `∑_{F ∈ Σ} e(F) = 12 n`, the
   Leray/MHM formula evaluates identically to `χ_y(X) = n + 10 n y + n y²`, independent of the
   singular fiber configuration, satisfying `χ_0(X) = n` (Todd genus), `χ_1(X) = 12 n`
   (Euler characteristic / Noether), `χ_{-1}(X) = -8 n` (Hirzebruch signature), and
   Serre-duality palindromicity `coeff_k = coeff_{2-k}`.
3. **Corrected Stratification & Monodromy Hodge Defect**: The smooth locus `π⁻¹(U)` contributes
   `χ_{y,c}(π⁻¹(U)) = (1 - y) (n (1 - y) - A)` (not `0`), where `A` is the number of additive
   fibers. This defect vanishes at `y = 1` (explaining why naive stratification works for the
   Euler characteristic), restores `χ_y(X) = χ_{y,c}(π⁻¹(U)) + ∑_F χ_y(F)`, and shows that
   `χ_y^{naive}(X) ≠ χ_y(X)` for every `n ≥ 1`.
4. **K3 Surface (24 `I₁` fibers) & Half-K3 Rational Elliptic Surface (12 `I₁` fibers)**:
   For `n = 2` with 24 nodal `I₁` fibers, `χ_y^{naive} = 24 y`, the monodromy defect is
   `2 (1 - y)²`, and `χ_y(K3) = 2 (1 - y)² + 24 y = 2 + 20 y + 2 y²`. For `n = 1` with 12
   nodal `I₁` fibers (the blow-up of `P²` at 9 base points of a cubic pencil),
   `χ_y(Y) = (1 - y)² + 12 y = 1 + 10 y + y² = χ_y(Bl_9 P²)` and `χ_y(K3) = 2 χ_y(Y)`.
5. **Blowing Up Nodes Does Not Fix the Naive Formula**: Blowing up `k` smooth points (such as
   the 24 nodes) adds `k y` to `χ_y` and leaves the quadratic term `n y² ≠ 0` unchanged, so
   it cannot match the degree-`≤ 1` naive fiber sum. -/
theorem main :
    -- 1. Kodaira monodromy matrices in SL_2(Z), fixed lattices, and fiber invariants
    (∀ F : KodairaFiber,
      matDet (monodromyMatrix F) = 1 ∧
      (match F with
        | .I _ => ∀ v : ℤ × ℤ, matMulVec (monodromyMatrix F) v = v ↔ v.2 = 0
        | _ => ∀ v : ℤ × ℤ, matMulVec (monodromyMatrix F) v = v ↔ v = (0, 0)) ∧
      (eulerNum F : ℤ) - (numComponents F : ℤ) + (invariantRank F : ℤ) = 1 ∧
      eval 1 (chiY_fiber F) = (eulerNum F : ℤ)) ∧
    -- 2. Saito-Leray formula, specializations (Todd, Euler, signature), and palindromicity
    (∀ (n : ℕ) (fibers : List KodairaFiber), totalFiberEuler fibers = 12 * n →
      chiY_leray n fibers = C (n : ℤ) + C (10 * (n : ℤ)) * X + C (n : ℤ) * X ^ 2 ∧
      eval 0 (chiY_leray n fibers) = (n : ℤ) ∧
      eval 1 (chiY_leray n fibers) = 12 * (n : ℤ) ∧
      eval (-1) (chiY_leray n fibers) = -8 * (n : ℤ) ∧
      (∀ k : ℕ, k ≤ 2 → (chiY_leray n fibers).coeff k = (chiY_leray n fibers).coeff (2 - k))) ∧
    -- 3. Corrected stratification, monodromy Hodge defect, and failure of naive formula
    (∀ (n : ℕ) (fibers : List KodairaFiber), totalFiberEuler fibers = 12 * n →
      let A := additiveCount fibers
      chiYc_smoothLocus n fibers =
        (1 - X) * (C (n : ℤ) * (1 - X) - C (A : ℤ)) ∧
      eval 1 (chiYc_smoothLocus n fibers) = 0 ∧
      chiY_leray n fibers = chiYc_smoothLocus n fibers + chiY_naive fibers ∧
      (n ≥ 1 → chiY_naive fibers ≠ chiY_leray n fibers)) ∧
    -- 4. Elliptic K3 (24 I_1 fibers) and half-K3 rational elliptic surface (12 I_1 fibers)
    (let fK3 := List.replicate 24 (KodairaFiber.I 0)
     let fHalf := List.replicate 12 (KodairaFiber.I 0)
     totalFiberEuler fK3 = 24 ∧
     chiY_naive fK3 = C 24 * X ∧
     chiYc_smoothLocus 2 fK3 = C 2 * (1 - X) ^ 2 ∧
     chiY_leray 2 fK3 = C 2 + C 20 * X + C 2 * X ^ 2 ∧
     totalFiberEuler fHalf = 12 ∧
     chiY_leray 1 fHalf = chiY_blowup chiY_P2 9 ∧
     chiY_leray 2 fK3 = C 2 * chiY_leray 1 fHalf) ∧
    -- 5. Blowing up k smooth points (e.g. the 24 nodes) cannot make naive = true
    (∀ (n k : ℕ) (fibers : List KodairaFiber),
      totalFiberEuler fibers = 12 * n → n ≥ 1 →
      chiY_blowup (chiY_leray n fibers) k =
        C (n : ℤ) + C (10 * (n : ℤ) + (k : ℤ)) * X + C (n : ℤ) * X ^ 2 ∧
      chiY_naive fibers ≠ chiY_blowup (chiY_leray n fibers) k) := by
  sorry

end OMA.S_mo_283088
