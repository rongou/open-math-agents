import Mathlib.Init

/-!
# Blow up of terminal singularity and canonical singularity (MO-476122)

Consider the hypersurface singularity `X_n = V(f_n) ⊂ 𝔸^{n+1}` defined by
`f_n(x_0, x_1, ..., x_n) = x_0^2 + x_1^4 + ... + x_n^4 = 0` (Miles Reid, *Canonical 3-folds*,
for `n = 3`, and general `n ≥ 4`). We formalize the negative answer to Question 1 (the point
blowup `Bl_0(X_n)` of a canonical or terminal singularity need not be canonical or terminal;
in fact it can fail to be normal) together with the explicit smooth normalization chart for
Question 2:

1. **Universal weighted-blowup discrepancy criterion**: For every positive weight vector
   `w = (w_0, w_1, ..., w_n) ∈ ℤ_{>0}^{n+1}`, the hypersurface discrepancy
   `a(w, X_n) = w_0 + ∑_{i=1}^n w_i - 1 - min(2 w_0, 4 w_1, ..., 4 w_n)` satisfies:
   - for `n = 3`: `a(w, X_3) ≥ 0`, with exact minimum `0` attained at `w = (2, 1, 1, 1)`
     (canonical, not terminal);
   - for all `n ≥ 4`: `a(w, X_n) ≥ 1`, with exact value `n - 3` at `w = (2, 1, ..., 1)`
     (terminal).
2. **Isolated singularity and point blowup strict transform**: Over `ℤ`, the origin is the
   unique singular point of `X_n`; in the `x_1`-chart of `Bl_0(𝔸^{n+1})`,
   `f_n(y_0 y_1, y_1, y_2 y_1, ..., y_n y_1) = y_1^2 · g_n(y_0, y_1, ..., y_n)` where
   `g_n = y_0^2 + y_1^2 (1 + y_2^4 + ... + y_n^4)`, and `g_n` together with all of its
   partial derivatives vanishes identically along the codimension-1 locus
   `{y_0 = 0, y_1 = 0} ≅ 𝔸^{n-1}`.
3. **Explicit non-normality of the blowup chart**: In the formal power series ring
   `Series2 = ℤ[[y_0, y_1]]`, the element `t = y_0 / y_1` satisfies the monic integral
   equation `t^2 + c = 0` modulo `g_c = y_0^2 + c y_1^2` (for `c = 1 + ∑_{j=2}^n y_j^4`),
   yet `y_0 ∉ (y_1, g_c)` in `ℤ[[y_0, y_1]]` (so `Bl_0(X_n)` is not normal, and hence
   neither canonical nor terminal).
4. **Explicit smooth normalization chart (Question 2)**: Adjoining `t = y_0 / y_1` produces
   `X̃_n' = V(t^2 + 1 + y_2^4 + ... + y_n^4) → X_n'`, which is everywhere smooth, pulls back
   the maximal ideal `(x_0, x_1, ..., x_n)` to the principal ideal `(y_1)`, and satisfies
   `g_n(t y_1, y_1, y_2, ..., y_n) = y_1^2 · g̃_n(t, y_1, y_2, ..., y_n)`.
-/

namespace OMA.S_mo_476122

/-! ### Part 1: Weighted-blowup discrepancy for `X_n = V(x_0^2 + x_1^4 + ... + x_n^4)` -/

/-- Sum of `n` natural-number weights `w : Fin n → Nat`. -/
def vecSumNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | n + 1, w => w ⟨0, Nat.zero_lt_succ n⟩ + vecSumNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Minimum of `n + 1` natural-number weights `w : Fin (n + 1) → Nat`. -/
def vecMinNat : (n : Nat) → (Fin (n + 1) → Nat) → Nat
  | 0, w => w ⟨0, Nat.zero_lt_succ 0⟩
  | n + 1, w =>
    min (w ⟨0, Nat.zero_lt_succ (n + 1)⟩)
      (vecMinNat n (fun i => w ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩))

/-- Weighted multiplicity of `f_{n+1} = x_0^2 + x_1^4 + ... + x_{n+1}^4` under `(w0, w)`. -/
def hypersurfaceWeightMult (n : Nat) (w0 : Nat) (w : Fin (n + 1) → Nat) : Nat :=
  min (2 * w0) (4 * vecMinNat n w)

/-- Weighted-blowup discrepancy `a(E_w, X_{n+1}) = w_0 + ∑ w_i - 1 - w(f_{n+1})`. -/
def weightedDiscrepancy (n : Nat) (w0 : Nat) (w : Fin (n + 1) → Nat) : Int :=
  (w0 + vecSumNat (n + 1) w : Int) - 1 - (hypersurfaceWeightMult n w0 w : Int)

/-! ### Part 2: Defining equations, Jacobian, and point blowup strict transform -/

/-- Sum of `n` integer values `v : Fin n → Int`. -/
def vecSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, v => v ⟨0, Nat.zero_lt_succ n⟩ + vecSumInt n (fun i => v ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Fourth power of an integer. -/
def pow4 (a : Int) : Int :=
  a * a * a * a

/-- Third power of an integer. -/
def pow3 (a : Int) : Int :=
  a * a * a

/-- Hypersurface equation `f_n(x_0, x_1, ..., x_n) = x_0^2 + ∑_{i=1}^n x_i^4`. -/
def fEval (n : Nat) (x0 : Int) (x : Fin n → Int) : Int :=
  x0 * x0 + vecSumInt n (fun i => pow4 (x i))

/-- Partial derivative `∂f_n / ∂x_0 = 2 x_0`. -/
def df0 (x0 : Int) : Int :=
  2 * x0

/-- Partial derivative `∂f_n / ∂x_i = 4 x_i^3`. -/
def dfi {n : Nat} (x : Fin n → Int) (i : Fin n) : Int :=
  4 * pow3 (x i)

/-- Prepending a leading coordinate to a `Fin m → Int` vector. -/
def consVec {m : Nat} (a : Int) (v : Fin m → Int) : Fin (m + 1) → Int :=
  fun i => if h : i.val = 0 then a else v ⟨i.val - 1, by omega⟩

/-- Point blowup `x_1`-chart map `(y_0, y_1, y_2, ..., y_{m+1}) ↦ (y_0 y_1, y_1, y_2 y_1, ...)`. -/
def blowupXRest {m : Nat} (y1 : Int) (yRest : Fin m → Int) : Fin (m + 1) → Int :=
  consVec y1 (fun j => yRest j * y1)

/-- Strict transform `g_{m+1}(y_0, y_1, y_rest) = y_0^2 + y_1^2 (1 + ∑ y_j^4)` in the `x_1`-chart. -/
def gEval (m : Nat) (y0 y1 : Int) (yRest : Fin m → Int) : Int :=
  y0 * y0 + y1 * y1 * (1 + vecSumInt m (fun j => pow4 (yRest j)))

/-- Partial derivative `∂g / ∂y_0 = 2 y_0`. -/
def dg0 (y0 : Int) : Int :=
  2 * y0

/-- Partial derivative `∂g / ∂y_1 = 2 y_1 (1 + ∑ y_j^4)`. -/
def dg1 (m : Nat) (y1 : Int) (yRest : Fin m → Int) : Int :=
  2 * y1 * (1 + vecSumInt m (fun j => pow4 (yRest j)))

/-- Partial derivative `∂g / ∂y_{j+2} = 4 y_1^2 y_{j+2}^3`. -/
def dgRest {m : Nat} (y1 : Int) (yRest : Fin m → Int) (j : Fin m) : Int :=
  4 * (y1 * y1) * pow3 (yRest j)

/-! ### Part 3: Formal power series ring `ℤ[[y_0, y_1]]` and non-normality -/

/-- Elements of `ℤ[[y_0, y_1]]` represented by their `(i, j)` coefficient of `y_0^i y_1^j`. -/
abbrev Series2 : Type := Nat → Nat → Int

/-- Finite sum `∑_{k=0}^n f(k)`. -/
def sumFin : Nat → (Nat → Int) → Int
  | 0, f => f 0
  | n + 1, f => sumFin n f + f (n + 1)

def Series2.add (a b : Series2) : Series2 :=
  fun i j => a i j + b i j

/-- Cauchy product in `ℤ[[y_0, y_1]]`. -/
def Series2.mul (a b : Series2) : Series2 :=
  fun i j => sumFin i (fun p => sumFin j (fun q => a p q * b (i - p) (j - q)))

/-- Coordinate generator `y_0 ∈ ℤ[[y_0, y_1]]`. -/
def Series2.y0 : Series2 :=
  fun i j => if i = 1 ∧ j = 0 then 1 else 0

/-- Coordinate generator `y_1 ∈ ℤ[[y_0, y_1]]`. -/
def Series2.y1 : Series2 :=
  fun i j => if i = 0 ∧ j = 1 then 1 else 0

/-- Constant `c ∈ ℤ[[y_0, y_1]]`. -/
def Series2.const (c : Int) : Series2 :=
  fun i j => if i = 0 ∧ j = 0 then c else 0

/-- Blowup chart equation `g_c = y_0^2 + c y_1^2 ∈ ℤ[[y_0, y_1]]`. -/
def Series2.blowupEq (c : Int) : Series2 :=
  Series2.add
    (Series2.mul Series2.y0 Series2.y0)
    (Series2.mul (Series2.const c) (Series2.mul Series2.y1 Series2.y1))

/-! ### Part 4: Explicit smooth normalization chart `X̃_n'` -/

/-- Defining equation `g̃(t, y_1, y_rest) = t^2 + 1 + ∑ y_j^4` of the normalization chart. -/
def gNormEval (m : Nat) (t : Int) (yRest : Fin m → Int) : Int :=
  t * t + 1 + vecSumInt m (fun j => pow4 (yRest j))

/-- Partial derivative `∂g̃ / ∂t = 2 t`. -/
def dgNormT (t : Int) : Int :=
  2 * t

/-- Partial derivative `∂g̃ / ∂y_{j+2} = 4 y_{j+2}^3`. -/
def dgNormRest {m : Nat} (yRest : Fin m → Int) (j : Fin m) : Int :=
  4 * pow3 (yRest j)

/-! ### Main Theorem -/

/-- Main theorem for MO-476122:
1. For `X_3 = V(x_0^2 + x_1^4 + x_2^4 + x_3^4)`, every positive weight vector has
   `weightedDiscrepancy ≥ 0`, with `0` achieved at `(2, 1, 1, 1)` (canonical, not terminal);
   for every `n ≥ 4`, every positive weight vector on `X_n` has `weightedDiscrepancy ≥ 1`,
   with value `n - 3` at `(2, 1, ..., 1)` (terminal).
2. Over `ℤ`, the origin is the unique singular point of `X_n`; in the `x_1`-chart of
   `Bl_0(X_n)`, `f_{m+1} ∘ π = y_1^2 · g_{m+1}` and `g_{m+1}` together with all of its
   partial derivatives vanishes along the entire codimension-1 locus `{y_0 = 0, y_1 = 0}`.
3. In `ℤ[[y_0, y_1]]`, for every `c : Int`, `y_0^2 + c y_1^2 = Series2.blowupEq c` (so
   `t = y_0 / y_1` satisfies the monic integral equation `t^2 + c = 0`), yet there exist
   no `q r : Series2` with `Series2.y0 = Series2.add (Series2.mul Series2.y1 q)
   (Series2.mul (Series2.blowupEq c) r)` — proving `Bl_0(X_n)` is non-normal (hence
   neither canonical nor terminal).
4. The normalization chart `X̃_{m+1}' = V(t^2 + 1 + ∑ y_j^4)` satisfies
   `gEval m (t * y_1) y_1 yRest = y_1^2 · gNormEval m t yRest`, pulls back every maximal
   ideal coordinate `x_k` to a multiple of `y_1`, and is everywhere smooth over `ℤ`. -/
theorem main :
    -- Part 1: Canonical (n = 3) and terminal (n ≥ 4) weighted-blowup discrepancies
    (∀ (w0 : Nat) (w : Fin 3 → Nat),
      1 ≤ w0 → (∀ i : Fin 3, 1 ≤ w i) → 0 ≤ weightedDiscrepancy 2 w0 w) ∧
    weightedDiscrepancy 2 2 (fun _ => 1) = 0 ∧
    (∀ (n : Nat), 3 ≤ n → ∀ (w0 : Nat) (w : Fin (n + 1) → Nat),
      1 ≤ w0 → (∀ i : Fin (n + 1), 1 ≤ w i) → 1 ≤ weightedDiscrepancy n w0 w) ∧
    (∀ (n : Nat), weightedDiscrepancy n 2 (fun _ => 1) = (n : Int) - 2) ∧
    -- Part 2: Isolated singularity at 0 and codimension-1 singular locus of Bl_0(X_n)
    (∀ (n : Nat) (x0 : Int) (x : Fin n → Int),
      (fEval n x0 x = 0 ∧ df0 x0 = 0 ∧ ∀ i : Fin n, dfi x i = 0) ↔
      (x0 = 0 ∧ ∀ i : Fin n, x i = 0)) ∧
    (∀ (m : Nat) (y0 y1 : Int) (yRest : Fin m → Int),
      fEval (m + 1) (y0 * y1) (blowupXRest y1 yRest) =
        y1 * y1 * gEval m y0 y1 yRest) ∧
    (∀ (m : Nat) (yRest : Fin m → Int),
      gEval m 0 0 yRest = 0 ∧
      dg0 0 = 0 ∧
      dg1 m 0 yRest = 0 ∧
      ∀ j : Fin m, dgRest 0 yRest j = 0) ∧
    -- Part 3: Explicit non-normality of Bl_0(X_n) in ℤ[[y_0, y_1]]
    (∀ (c : Int) (q r : Series2),
      Series2.y0 ≠
        Series2.add (Series2.mul Series2.y1 q) (Series2.mul (Series2.blowupEq c) r)) ∧
    -- Part 4: Explicit smooth normalization chart with invertible maximal-ideal pullback
    (∀ (m : Nat) (t y1 : Int) (yRest : Fin m → Int),
      gEval m (t * y1) y1 yRest = y1 * y1 * gNormEval m t yRest) ∧
    (∀ (m : Nat) (t y1 : Int) (yRest : Fin m → Int),
      (∃ a0 : Int, (t * y1) * y1 = a0 * y1) ∧
      ∀ i : Fin (m + 1), ∃ ai : Int, blowupXRest y1 yRest i = ai * y1) ∧
    (∀ (m : Nat) (t : Int) (yRest : Fin m → Int),
      ¬ (gNormEval m t yRest = 0 ∧ dgNormT t = 0 ∧ ∀ j : Fin m, dgNormRest yRest j = 0)) := by
  sorry

end OMA.S_mo_476122
