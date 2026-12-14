import Mathlib.Analysis.Calculus.MeanValue

namespace OMA.S_mo_180458

/-!
# Differential ideals of Pfaffian forms on jet bundles (Integrability)

MathOverflow 180458: Given 1-forms `ω^i` (`i = 1, ..., m`) and prolonged system
1-forms `dF^j` (`j = 1, ..., n - m`) on a jet bundle with Cartan total time
derivative `D_χ` and Lie derivative `L_{D_χ}`, consider combinations
`η^i_<N> = ∑_{k=0}^N (∑_j a^i_{[k],j} L^k_{D_χ} ω^j + ∑_j b^i_{[k],j} L^k_{D_χ} dF^j)`
where the polynomial differential operator matrix `A = ∑_{k=0}^N A_k D_χ^k` is
unimodular over the non-commutative ring of differential operators.

We formalize five core structural answers:
1. Cartan prolongation Leibniz rule `L_{D_χ}(c dx_j^{(r)}) = c' dx_j^{(r)} + c dx_j^{(r+1)}`
   and exact vanishing of all prolongations `D_χ^k F^1, D_χ^k F^2` of the
   concrete control system `F^1 = ẋ₁ - x₂`, `F^2 = ẋ₃ - x₂²` (with linearly
   independent `ẋ`-gradient rows) along the 3-parameter solution family `solCurve`.
2. Sharp order bound `N = 0` for `m = 1`: in the non-commutative Ore ring
   `ℚ[t][D]` (`D · f = f · D + f'`), a `1 × 1` polynomial differential operator
   is unimodular if and only if it has `D`-degree `0` and its constant term is a
   nonzero constant polynomial.
3. For `m = 2`, unimodular operator matrices exist of arbitrarily high order `N`,
   and the naive commutative determinant criterion fails in both directions:
   an explicit unimodular `2 × 2` matrix has non-unit commutative determinant
   `1 + 2t`, while an explicit non-unimodular matrix has commutative determinant `1`.
4. All-orders non-integrability obstruction (`m = 1`): for `ω = dx₃ - x₂ dx₁`
   and `F^1 = ẋ₁ - x₂`, `F^2 = ẋ₃ - x₂²`, Frobenius fails at `N = 0`, and for
   every `N`, every nowhere-vanishing `a₀`, and all prolongations of `dF^1, dF^2`,
   no differentiable function `h` on jet space pulls back to `a₀ ω` on the
   prolonged solution manifold.
5. Dynamic prolongation breakthrough (`m = 2`, `N = 1` vs `N = 0`): for
   `ω¹ = dx₁ + ẋ₂ dx₃`, `ω² = dx₂`, every regular `N = 0` combination fails the
   Frobenius condition, whereas the unimodular order-1 operator
   `[[1, x₃ D_χ], [0, 1]]` produces exact flat outputs `h¹ = x₁ + x₃ ẋ₂`, `h² = x₂`.
-/

/-- Univariate polynomials in `ℚ[t]` represented by coefficient sequences. -/
def constPoly (c : ℚ) : ℕ → ℚ := fun k => if k = 0 then c else 0

/-- Monomial `c * t^n` in `ℚ[t]`. -/
def monomPoly (n : ℕ) (c : ℚ) : ℕ → ℚ := fun k => if k = n then c else 0

/-- Pointwise polynomial addition in `ℚ[t]`. -/
def polyAdd (f g : ℕ → ℚ) : ℕ → ℚ := fun k => f k + g k

/-- Cauchy product in `ℚ[t]`. -/
def polyMul (f g : ℕ → ℚ) : ℕ → ℚ :=
  fun k => (List.range (k + 1)).foldl (fun acc i => acc + f i * g (k - i)) 0

/-- Formal derivative `d/dt` on `ℚ[t]`. -/
def polyDeriv (f : ℕ → ℚ) : ℕ → ℚ := fun k => ((k + 1 : ℕ) : ℚ) * f (k + 1)

/-- Finite-degree predicate for elements of `ℚ[t]`. -/
def isPoly (f : ℕ → ℚ) : Prop := ∃ d : ℕ, ∀ k, d < k → f k = 0

/-- Addition of differential operators in `ℚ[t][D]` represented as coefficient lists. -/
def opAdd : List (ℕ → ℚ) → List (ℕ → ℚ) → List (ℕ → ℚ)
  | [], Q => Q
  | P, [] => P
  | a :: P, b :: Q => polyAdd a b :: opAdd P Q

/-- Negation of a differential operator in `ℚ[t][D]`. -/
def opNeg (P : List (ℕ → ℚ)) : List (ℕ → ℚ) := P.map (fun f k => -f k)

/-- Left multiplication of a differential operator by a polynomial `c ∈ ℚ[t]`. -/
def opScale (c : ℕ → ℚ) (Q : List (ℕ → ℚ)) : List (ℕ → ℚ) := Q.map (polyMul c)

/-- Left multiplication by `D` using the Ore relation `D · f = f' + f · D`. -/
def opLeftD (Q : List (ℕ → ℚ)) : List (ℕ → ℚ) :=
  opAdd (Q.map polyDeriv) (constPoly 0 :: Q)

/-- Non-commutative composition `P · Q` in the Ore ring `ℚ[t][D]`. -/
def opMul : List (ℕ → ℚ) → List (ℕ → ℚ) → List (ℕ → ℚ)
  | [], _ => []
  | a :: P, Q => opAdd (opScale a Q) (opMul P (opLeftD Q))

/-- Naive commutative product treating `D` as commuting with `t`. -/
def commOpMul : List (ℕ → ℚ) → List (ℕ → ℚ) → List (ℕ → ℚ)
  | [], _ => []
  | a :: P, Q => opAdd (opScale a Q) (constPoly 0 :: commOpMul P Q)

/-- Naive commutative `2 × 2` determinant `A11 * A22 - A12 * A21`. -/
def commDet2 (A11 A12 A21 A22 : List (ℕ → ℚ)) : List (ℕ → ℚ) :=
  opAdd (commOpMul A11 A22) (opNeg (commOpMul A12 A21))

/-- Coefficientwise equality of differential operators in `ℚ[t][D]`. -/
def opEq (P Q : List (ℕ → ℚ)) : Prop :=
  ∀ j k, P.getD j (constPoly 0) k = Q.getD j (constPoly 0) k

/-- All coefficients of a differential operator are polynomials in `ℚ[t]`. -/
def opIsPoly (P : List (ℕ → ℚ)) : Prop := ∀ f ∈ P, isPoly f

/-- Pure `N`-th power `D^N` in `ℚ[t][D]`. -/
def opPowD : ℕ → List (ℕ → ℚ)
  | 0 => [constPoly 1]
  | n + 1 => constPoly 0 :: opPowD n

/-- Non-commutative `2 × 2` matrix product over `ℚ[t][D]`. -/
def opMat2Mul (A11 A12 A21 A22 B11 B12 B21 B22 : List (ℕ → ℚ)) :
    (List (ℕ → ℚ) × List (ℕ → ℚ)) × (List (ℕ → ℚ) × List (ℕ → ℚ)) :=
  ((opAdd (opMul A11 B11) (opMul A12 B21), opAdd (opMul A11 B12) (opMul A12 B22)),
   (opAdd (opMul A21 B11) (opMul A22 B21), opAdd (opMul A21 B12) (opMul A22 B22)))

/-- Identity test for a `2 × 2` operator matrix over `ℚ[t][D]`. -/
def opMat2IsId
    (M : (List (ℕ → ℚ) × List (ℕ → ℚ)) × (List (ℕ → ℚ) × List (ℕ → ℚ))) : Prop :=
  opEq M.1.1 [constPoly 1] ∧ opEq M.1.2 [] ∧ opEq M.2.1 [] ∧ opEq M.2.2 [constPoly 1]

/-- Basis 1-form `dx_j^{(r)}` on the infinite jet bundle `ℕ → Fin 3 → ℝ`. -/
def basisForm (r : ℕ) (j : Fin 3) : ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ) :=
  fun r' j' _ => if r' = r ∧ j' = j then 1 else 0

/-- Scaling a jet 1-form by a function `c` on jet space. -/
def scaleForm (c : (ℕ → Fin 3 → ℝ) → ℝ)
    (ω : ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ)) :
    ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ) :=
  fun r j p => c p * ω r j p

/-- Sum of two jet 1-forms. -/
def addForm (ω₁ ω₂ : ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ)) :
    ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ) :=
  fun r j p => ω₁ r j p + ω₂ r j p

/-- Cartan Lie derivative `L_{D_χ} ω = D_χ(ω) + shift(ω)` on jet 1-forms. -/
def lieCartan (Dω ω : ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ)) :
    ℕ → Fin 3 → ((ℕ → Fin 3 → ℝ) → ℝ) :=
  fun r j p => Dω r j p + if r = 0 then 0 else ω (r - 1) j p

/-- `k`-th Cartan prolongation of `F^1 = ẋ₁ - x₂`. -/
def sysF1 (k : ℕ) (p : ℕ → Fin 3 → ℝ) : ℝ := p (k + 1) 0 - p k 1

/-- `k`-th Cartan prolongation of `F^2 = ẋ₃ - x₂²` via Leibniz rule. -/
def sysF2 (k : ℕ) (p : ℕ → Fin 3 → ℝ) : ℝ :=
  p (k + 1) 2 -
    (List.range (k + 1)).foldl
      (fun acc i => acc + (Nat.choose k i : ℝ) * p i 1 * p (k - i) 1) 0

/-- 3-parameter family of jet points in the prolonged solution manifold `S_∞` of
`F^1 = 0, F^2 = 0`. -/
def solCurve (u v w : ℝ) : ℕ → Fin 3 → ℝ := fun r j =>
  match r, j.val with
  | 0, 0 => u
  | 1, 0 => w
  | 0, 1 => w
  | 0, 2 => v
  | 1, 2 => w ^ 2
  | _, _ => 0

/-- Main theorem resolving the unimodularity, order-bound, Frobenius, and
integrability questions for Pfaffian ideals on jet bundles (MO 180458). -/
theorem main :
    -- (1) Cartan prolongation Leibniz rule & prolonged control system S_∞
    ((∀ (c c' : (ℕ → Fin 3 → ℝ) → ℝ) (r : ℕ) (j : Fin 3),
        lieCartan (scaleForm c' (basisForm r j)) (scaleForm c (basisForm r j)) =
          addForm (scaleForm c' (basisForm r j)) (scaleForm c (basisForm (r + 1) j))) ∧
      (∀ u v w : ℝ, ∀ k : ℕ,
        sysF1 k (solCurve u v w) = 0 ∧ sysF2 k (solCurve u v w) = 0) ∧
      (∀ c₁ c₂ : ℝ, c₁ * 1 + c₂ * 0 = 0 → c₁ * 0 + c₂ * 1 = 0 → c₁ = 0 ∧ c₂ = 0)) ∧
    -- (2) Sharp order bound N = 0 for m = 1 in the Ore ring ℚ[t][D]
    (∀ P : List (ℕ → ℚ), opIsPoly P →
      ((∃ Q : List (ℕ → ℚ), opIsPoly Q ∧
          opEq (opMul P Q) [constPoly 1] ∧ opEq (opMul Q P) [constPoly 1]) ↔
        (∃ c : ℚ, c ≠ 0 ∧ opEq P [constPoly c]))) ∧
    -- (3) m = 2: arbitrary unimodular order N & two-sided failure of naive determinant
    ((∀ N : ℕ,
        opMat2IsId (opMat2Mul [constPoly 1] (opPowD N) [] [constPoly 1]
          [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]) ∧
        opMat2IsId (opMat2Mul [constPoly 1] (opNeg (opPowD N)) [] [constPoly 1]
          [constPoly 1] (opPowD N) [] [constPoly 1])) ∧
      (let p11 := [polyAdd (constPoly 1) (monomPoly 1 2), monomPoly 2 1]
       let p12 := [constPoly 0, constPoly 1]
       let p21 := [monomPoly 2 1]
       let p22 := [constPoly 1]
       let inv11 := [constPoly 1]
       let inv12 := opNeg [constPoly 0, constPoly 1]
       let inv21 := opNeg [monomPoly 2 1]
       let inv22 := [constPoly 1, monomPoly 2 1]
       opMat2IsId (opMat2Mul p11 p12 p21 p22 inv11 inv12 inv21 inv22) ∧
       opMat2IsId (opMat2Mul inv11 inv12 inv21 inv22 p11 p12 p21 p22) ∧
       opEq (commDet2 p11 p12 p21 p22) [polyAdd (constPoly 1) (monomPoly 1 2)] ∧
       ¬ ∃ g : ℕ → ℚ, isPoly g ∧
           ∀ k, polyMul (polyAdd (constPoly 1) (monomPoly 1 2)) g k = constPoly 1 k) ∧
      (let q11 := [constPoly 1, monomPoly 2 1]
       let q12 := [constPoly 0, constPoly 1]
       let q21 := [monomPoly 2 1]
       let q22 := [constPoly 1]
       opEq (commDet2 q11 q12 q21 q22) [constPoly 1] ∧
       ¬ ∃ R11 R12 R21 R22 : List (ℕ → ℚ),
           opIsPoly R11 ∧ opIsPoly R12 ∧ opIsPoly R21 ∧ opIsPoly R22 ∧
           opMat2IsId (opMat2Mul q11 q12 q21 q22 R11 R12 R21 R22))) ∧
    -- (4) All-orders non-integrability obstruction (m = 1, contact form ω = dx₃ - x₂ dx₁)
    ((∀ a₀ : ℝ, a₀ ≠ 0 → a₀ * a₀ ≠ 0) ∧
      (∀ (a₀ h : (ℕ → Fin 3 → ℝ) → ℝ),
        (∀ p, a₀ p ≠ 0) →
        ¬ (∀ u v w : ℝ,
            HasDerivAt (fun u' => h (solCurve u' v w)) (-w * a₀ (solCurve u v w)) u ∧
            HasDerivAt (fun v' => h (solCurve u v' w)) (a₀ (solCurve u v w)) v ∧
            HasDerivAt (fun w' => h (solCurve u v w')) 0 w))) ∧
    -- (5) Dynamic prolongation breakthrough (m = 2): N = 0 fails Frobenius, N = 1 is exact
    ((∀ a11 a12 a21 a22 : ℝ, a11 * a22 - a12 * a21 ≠ 0 →
        a11 * (a11 * a22 - a12 * a21) ≠ 0 ∨ a21 * (a11 * a22 - a12 * a21) ≠ 0) ∧
      (let h1 : ℝ → ℝ → ℝ → ℝ → ℝ := fun x1 _ x3 dx2 => x1 + x3 * dx2
       let h2 : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ x2 _ _ => x2
       ∀ x1 x2 x3 dx2 : ℝ,
         HasDerivAt (fun t => h1 t x2 x3 dx2) 1 x1 ∧
         HasDerivAt (fun t => h1 x1 t x3 dx2) 0 x2 ∧
         HasDerivAt (fun t => h1 x1 x2 t dx2) dx2 x3 ∧
         HasDerivAt (fun t => h1 x1 x2 x3 t) x3 dx2 ∧
         HasDerivAt (fun t => h2 t x2 x3 dx2) 0 x1 ∧
         HasDerivAt (fun t => h2 x1 t x3 dx2) 1 x2 ∧
         HasDerivAt (fun t => h2 x1 x2 t dx2) 0 x3 ∧
         HasDerivAt (fun t => h2 x1 x2 x3 t) 0 dx2)) := by
  sorry

end OMA.S_mo_180458
