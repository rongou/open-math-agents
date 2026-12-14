import Mathlib.Algebra.Ring.Defs

/-!
# MathOverflow 348303: Restriction to the maximal torus

We formalize the core mathematical content of MathOverflow 348303:
1. Based Grothendieck rings with dimension homomorphisms do not determine
   finite groups: `D_4` and `Q_8` (of order `8`) have identical character
   rings, basis dimensions, and multiplication tables, yet `D_4 ≇ Q_8`
   (5 elements of order 2 vs 1 element of order 2).
2. The Hom-pairing criterion `⟨ind V, W⟩ = ⟨V, res W⟩` for pseudoinjectivity:
   in any finite-rank based ring with nonnegative restriction matrix `A`,
   `ind` kills no nonzero effective class iff every target basis element
   appears in the restriction of some source basis element; however, on full
   Grothendieck rings (virtual classes), `ind` fails injectivity whenever
   `res` is Weyl-symmetric (e.g. `SL_2 → T` kills `x^m - x^{-m}` for `m ≠ 0`,
   even though `SL_2 → T` is effective-pseudoinjective).
3. Isogenous split semisimple groups (`SL_2` vs `PGL_2`): their based
   representation rings are not dimension-preservingly isomorphic (`SL_2`
   has a 2-dimensional irrep, `PGL_2` has only odd-dimensional irreps),
   and `PGL_2 → T_{SL_2}` fails effective pseudoinjectivity on odd weights
   whereas `PGL_2 → T_{PGL_2}` is effective-pseudoinjective.
-/

namespace OMA.S_mo_348303

/-- Finite sum of integers over `Fin n`. -/
def finSumInt : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt (fun i : Fin n => f i.castSucc) + f (Fin.last n)

/-- Group multiplication for `D_4` on `Fin 8` (`0..3` are `r^a`, `4..7` are `s * r^a`). -/
def d4Mul (x y : Fin 8) : Fin 8 :=
  let a := x.val % 4
  let b := y.val % 4
  if x.val < 4 then
    if y.val < 4 then ⟨(a + b) % 4, by omega⟩
    else ⟨4 + (b + 4 - a) % 4, by omega⟩
  else
    if y.val < 4 then ⟨4 + (a + b) % 4, by omega⟩
    else ⟨(b + 4 - a) % 4, by omega⟩

/-- Group multiplication for `Q_8` on `Fin 8` (`0..3` are `i^a`, `4..7` are `j * i^a`). -/
def q8Mul (x y : Fin 8) : Fin 8 :=
  let a := x.val % 4
  let b := y.val % 4
  if x.val < 4 then
    if y.val < 4 then ⟨(a + b) % 4, by omega⟩
    else ⟨4 + (b + 4 - a) % 4, by omega⟩
  else
    if y.val < 4 then ⟨4 + (a + b) % 4, by omega⟩
    else ⟨(2 + b + 4 - a) % 4, by omega⟩

/-- The 5 irreducible characters of both `D_4` and `Q_8` on `Fin 8`. -/
def chi8 (idx : Fin 5) (g : Fin 8) : Int :=
  match idx.val with
  | 0 => 1
  | 1 => if g.val < 4 then 1 else -1
  | 2 => if g.val % 2 = 0 then 1 else -1
  | 3 => (if g.val < 4 then 1 else -1) * (if g.val % 2 = 0 then 1 else -1)
  | _ => if g.val = 0 then 2 else if g.val = 2 then -2 else 0

/-- Dimension of each of the 5 irreducible representations. -/
def rep5Dim (idx : Fin 5) : Int :=
  if idx.val < 4 then 1 else 2

/-- Structure constants `c_{i,j}^k` of the shared Grothendieck ring of `D_4` and `Q_8`. -/
def rep5Coeff (i j k : Fin 5) : Int :=
  if i.val = 0 then (if k = j then 1 else 0)
  else if j.val = 0 then (if k = i then 1 else 0)
  else if i.val = 4 then
    if j.val = 4 then (if k.val < 4 then 1 else 0)
    else (if k.val = 4 then 1 else 0)
  else if j.val = 4 then (if k.val = 4 then 1 else 0)
  else if i = j then (if k.val = 0 then 1 else 0)
  else
    -- Distinct elements in `{1, 2, 3}` multiply to `6 - i - j`
    if k.val = 6 - i.val - j.val then 1 else 0

/-- Character inner product `(1 / 8) * ∑_g χ(g) ψ(g)` scaled by `8`. -/
def charDot8 (f g : Fin 8 → Int) : Int :=
  finSumInt (fun x : Fin 8 => f x * g x)

/-- Finite-rank restriction operator `res : (Fin r → Int) → (Fin m → Int)`. -/
def matRes {r m : Nat} (A : Fin m → Fin r → Nat) (v : Fin r → Int) (j : Fin m) : Int :=
  finSumInt (fun i : Fin r => (A j i : Int) * v i)

/-- Finite-rank induction operator `ind : (Fin m → Int) → (Fin r → Int)` (adjoint to `matRes`). -/
def matInd {r m : Nat} (A : Fin m → Fin r → Nat) (w : Fin m → Int) (i : Fin r) : Int :=
  finSumInt (fun j : Fin m => (A j i : Int) * w j)

/-- Standard positive-definite Hom pairing on finite-rank based rings. -/
def finDotInt : {n : Nat} → (Fin n → Int) → (Fin n → Int) → Int
  | 0, _, _ => 0
  | n + 1, u, v =>
      finDotInt (fun i : Fin n => u i.castSucc) (fun i : Fin n => v i.castSucc) +
        u (Fin.last n) * v (Fin.last n)

/-- Dimension of the `(k + 1)`-dimensional irrep `V_k` of `SL_2`. -/
def sl2Dim (k : Nat) : Int := (k : Int) + 1

/-- Dimension of the `(2m + 1)`-dimensional irrep `W_m = V_{2m}` of `PGL_2`. -/
def pgl2Dim (m : Nat) : Int := 2 * (m : Int) + 1

/-- Multiplicity of weight `t` in the restriction `res_T(V_k)` for `SL_2 → T`. -/
def sl2ResCoeff (k : Nat) (t : Int) : Int :=
  if Int.natAbs t ≤ k ∧ (k - Int.natAbs t) % 2 = 0 then 1 else 0

/-- Restriction of a bounded `SL_2`-representation (`k ≤ N`) to `T = 𝔾_m`. -/
def sl2Res (N : Nat) (f : Nat → Int) (t : Int) : Int :=
  finSumInt (fun k : Fin (N + 1) => f k.val * sl2ResCoeff k.val t)

/-- Induction of a bounded `T`-representation (`|t| ≤ M`) to `SL_2`. -/
def sl2Ind (M : Nat) (g : Int → Int) (k : Nat) : Int :=
  finSumInt (fun t : Fin (2 * M + 1) =>
    g ((t.val : Int) - (M : Int)) * sl2ResCoeff k ((t.val : Int) - (M : Int)))

/-- Pairing of `SL_2`-characters up to highest weight `N`. -/
def sl2Dot (N : Nat) (u v : Nat → Int) : Int :=
  finSumInt (fun k : Fin (N + 1) => u k.val * v k.val)

/-- Pairing of `T`-characters on weights `[-M, M]`. -/
def torusDot (M : Nat) (g h : Int → Int) : Int :=
  finSumInt (fun t : Fin (2 * M + 1) =>
    g ((t.val : Int) - (M : Int)) * h ((t.val : Int) - (M : Int)))

/-- Induction from `T_{SL_2}` (`[-M, M]`) to `PGL_2`. -/
def pgl2IndViaSL2Torus (M : Nat) (g : Int → Int) (m : Nat) : Int :=
  finSumInt (fun t : Fin (2 * M + 1) =>
    g ((t.val : Int) - (M : Int)) * sl2ResCoeff (2 * m) ((t.val : Int) - (M : Int)))

/-- Induction from `T_{PGL_2}` (`u = x^2`, `[-M, M]`) to `PGL_2`. -/
def pgl2IndViaPGL2Torus (M : Nat) (g : Int → Int) (m : Nat) : Int :=
  finSumInt (fun t : Fin (2 * M + 1) =>
    g ((t.val : Int) - (M : Int)) * sl2ResCoeff (2 * m) (2 * ((t.val : Int) - (M : Int))))

theorem main :
    -- (1) D_4 and Q_8 are non-isomorphic groups of order 8 with identical based Grothendieck rings
    (∀ x y z : Fin 8, d4Mul (d4Mul x y) z = d4Mul x (d4Mul y z)) ∧
    (∀ x : Fin 8, d4Mul 0 x = x ∧ d4Mul x 0 = x) ∧
    (∀ x y z : Fin 8, q8Mul (q8Mul x y) z = q8Mul x (q8Mul y z)) ∧
    (∀ x : Fin 8, q8Mul 0 x = x ∧ q8Mul x 0 = x) ∧
    (∀ (i : Fin 5) (x y : Fin 8),
      chi8 i (d4Mul x y) = chi8 i (d4Mul y x) ∧
      chi8 i (q8Mul x y) = chi8 i (q8Mul y x)) ∧
    (∀ i j : Fin 5, charDot8 (chi8 i) (chi8 j) = if i = j then 8 else 0) ∧
    (∀ (i j : Fin 5) (g : Fin 8),
      chi8 i g * chi8 j g = finSumInt (fun k : Fin 5 => rep5Coeff i j k * chi8 k g)) ∧
    (∀ i : Fin 5, chi8 i 0 = rep5Dim i) ∧
    (∀ φ : Fin 8 → Fin 8,
      (∀ x y, φ (d4Mul x y) = q8Mul (φ x) (φ y)) →
      (∀ y, ∃ x, φ x = y) → False) ∧
    -- (2) Finite-rank Hom-pairing adjointness and effective pseudoinjectivity iff criterion
    (∀ {r m : Nat} (A : Fin m → Fin r → Nat) (v : Fin r → Int) (w : Fin m → Int),
      finDotInt (matInd A w) v = finDotInt w (matRes A v)) ∧
    (∀ {r m : Nat} (A : Fin m → Fin r → Nat),
      (∀ w : Fin m → Nat, (∃ j, 0 < w j) → matInd A (fun j => (w j : Int)) ≠ fun _ => 0) ↔
      (∀ j : Fin m, ∃ i : Fin r, 0 < A j i)) ∧
    -- (3) SL_2 vs T: adjointness, effective pseudoinjectivity, and failure on virtual classes
    (∀ (N M : Nat) (f : Nat → Int) (g : Int → Int),
      (∀ k : Nat, N < k → f k = 0) →
      (∀ t : Int, (M : Int) < t ∨ t < -(M : Int) → g t = 0) →
      sl2Dot N (sl2Ind M g) f = torusDot M g (sl2Res N f)) ∧
    (∀ (M : Nat) (g : Int → Nat),
      (∃ t : Int, Int.natAbs t ≤ M ∧ 0 < g t) →
      sl2Ind M (fun t => (g t : Int)) ≠ fun _ => 0) ∧
    (∀ (M : Nat) (m : Int), 0 < m → m ≤ (M : Int) →
      sl2Ind M (fun t => if t = m then 1 else if t = -m then -1 else 0) = fun _ => 0) ∧
    -- (4) SL_2 vs PGL_2: non-isomorphic representation bases & maximal torus distinction
    (∀ φ : Nat → Nat, (∀ k : Nat, pgl2Dim (φ k) = sl2Dim k) → False) ∧
    (∀ M : Nat, pgl2IndViaSL2Torus M (fun t => if t = 1 then 1 else 0) = fun _ => 0) ∧
    (∀ (M : Nat) (g : Int → Nat),
      (∃ t : Int, Int.natAbs t ≤ M ∧ 0 < g t) →
      pgl2IndViaPGL2Torus M (fun t => (g t : Int)) ≠ fun _ => 0) := by
  sorry

end OMA.S_mo_348303
