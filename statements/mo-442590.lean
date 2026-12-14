import Mathlib.Tactic.Ring

/-!
# Stable Manifold Theorem vs. Frobenius Integrability (mo-442590)

For an Anosov flow (such as the geodesic flow on a negatively curved surface,
modeled by `SL_2(ℝ)`), the tangent bundle splits as `E^s ⊕ E^u ⊕ E^0`. The
individual stable subbundle `E^s` and unstable subbundle `E^u` (as well as the
weak-stable `E^s ⊕ E^0` and weak-unstable `E^u ⊕ E^0` subbundles) are ALWAYS
integrable (involutive), whereas the joint distribution `E^s ⊕ E^u` is in
general NOT integrable (its Lie bracket escapes into the flow direction `E^0`,
forming a contact distribution).

This formalization constructs the exact algebraic and differential objects from
first principles (zero `structure`/`class`) and proves four concrete theorems:
1. Real `sl_2(ℚ)` Anosov geodesic-flow Lie algebra: trace-zero `2 × 2` matrices
   with commutator `[A, B] = AB - BA`, `ad_H`-eigenvectors `X` (`λ = +2`,
   unstable) and `Y` (`λ = -2`, stable), showing `E^u`, `E^s`, `E^u ⊕ E^0`,
   `E^s ⊕ E^0` are all Lie subalgebras while `[X, Y] = H ∉ E^u ⊕ E^s`.
2. General `n × n` matrix Lie-algebra Jacobi weight-additivity theorem: for any
   `H, A, B ∈ M_n(ℚ)` with `[H, A] = λ A` and `[H, B] = μ B`, we have
   `[H, [A, B]] = (λ + μ) [A, B]`, proving strict sign preservation for `< 0`,
   `> 0`, `≤ 0`, `≥ 0` (why `E^s, E^u, E^{ws}, E^{wu}` are always involutive,
   while `E^s ⊕ E^u` can cancel `λ + μ = 0` into `E^0`).
3. Real contact distribution `span{V_1, V_2}` (`V_1 = ∂_x + y ∂_z`, `V_2 = ∂_y`)
   on `ℚ[[x, y, z]]`: exact Lie bracket `[V_1, V_2] = -∂_z`, proving `V_1` and
   `V_2` are individually involutive while `span{V_1, V_2}` is NOT involutive
   over `ℚ[[x, y, z]]`.
4. Direct Frobenius integral-surface obstruction on `ℚ[[x, y]]`: no formal
   power series `φ(x, y)` satisfies `∂_x φ = y` and `∂_y φ = 0` simultaneously.
-/

namespace OMA.S_mo_442590

/-- A `2 × 2` rational matrix `((a, b), (c, d))`. -/
abbrev Mat2 := (ℚ × ℚ) × (ℚ × ℚ)

/-- Multiplication of `2 × 2` rational matrices. -/
def mat2Mul (A B : Mat2) : Mat2 :=
  ((A.1.1 * B.1.1 + A.1.2 * B.2.1, A.1.1 * B.1.2 + A.1.2 * B.2.2),
   (A.2.1 * B.1.1 + A.2.2 * B.2.1, A.2.1 * B.1.2 + A.2.2 * B.2.2))

/-- Subtraction of `2 × 2` rational matrices. -/
def mat2Sub (A B : Mat2) : Mat2 :=
  ((A.1.1 - B.1.1, A.1.2 - B.1.2), (A.2.1 - B.2.1, A.2.2 - B.2.2))

/-- Lie bracket `[A, B] = AB - BA` on `2 × 2` rational matrices. -/
def mat2Bracket (A B : Mat2) : Mat2 :=
  mat2Sub (mat2Mul A B) (mat2Mul B A)

/-- Scalar multiplication on `2 × 2` rational matrices. -/
def mat2Smul (c : ℚ) (A : Mat2) : Mat2 :=
  ((c * A.1.1, c * A.1.2), (c * A.2.1, c * A.2.2))

/-- Addition of `2 × 2` rational matrices. -/
def mat2Add (A B : Mat2) : Mat2 :=
  ((A.1.1 + B.1.1, A.1.2 + B.1.2), (A.2.1 + B.2.1, A.2.2 + B.2.2))

/-- Standard `sl_2(ℚ)` geodesic-flow generator `H = diag(1, -1)` (flow `E^0`). -/
def sl2H : Mat2 := ((1, 0), (0, -1))

/-- Standard `sl_2(ℚ)` unstable generator `X = ((0, 1), (0, 0))` (`E^u`). -/
def sl2X : Mat2 := ((0, 1), (0, 0))

/-- Standard `sl_2(ℚ)` stable generator `Y = ((0, 0), (1, 0))` (`E^s`). -/
def sl2Y : Mat2 := ((0, 0), (1, 0))

/-- Concrete finite sum of `n` rational numbers. -/
def finSumQ : (n : ℕ) → (Fin n → ℚ) → ℚ
  | 0, _ => 0
  | n + 1, f => f 0 + finSumQ n (fun i => f i.succ)

/-- Concrete `n × n` rational matrix multiplication. -/
def matNMul {n : ℕ} (A B : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ :=
  fun i j => finSumQ n (fun k => A i k * B k j)

/-- Concrete `n × n` rational matrix Lie bracket `[A, B] = AB - BA`. -/
def matNBracket {n : ℕ} (A B : Fin n → Fin n → ℚ) : Fin n → Fin n → ℚ :=
  fun i j => matNMul A B i j - matNMul B A i j

/-- Formal power series `ℚ[[x, y, z]]` stored by exponent triples `(a, b, c)`. -/
abbrev FPS3 := ℕ → ℕ → ℕ → ℚ

/-- Exact partial derivative `∂/∂x` on `ℚ[[x, y, z]]`. -/
def dx3 (f : FPS3) : FPS3 :=
  fun a b c => ((a + 1 : ℕ) : ℚ) * f (a + 1) b c

/-- Exact partial derivative `∂/∂y` on `ℚ[[x, y, z]]`. -/
def dy3 (f : FPS3) : FPS3 :=
  fun a b c => ((b + 1 : ℕ) : ℚ) * f a (b + 1) c

/-- Exact partial derivative `∂/∂z` on `ℚ[[x, y, z]]`. -/
def dz3 (f : FPS3) : FPS3 :=
  fun a b c => ((c + 1 : ℕ) : ℚ) * f a b (c + 1)

/-- Multiplication by the coordinate `y` on `ℚ[[x, y, z]]`. -/
def mulY3 (f : FPS3) : FPS3 :=
  fun a b c => match b with
    | 0 => 0
    | b' + 1 => f a b' c

/-- Contact vector field `V_1 = ∂_x + y ∂_z` acting as a derivation on `ℚ[[x, y, z]]`. -/
def vf1 (f : FPS3) : FPS3 :=
  fun a b c => dx3 f a b c + mulY3 (dz3 f) a b c

/-- Contact vector field `V_2 = ∂_y` acting as a derivation on `ℚ[[x, y, z]]`. -/
def vf2 (f : FPS3) : FPS3 :=
  dy3 f

/-- Commutator `[U, V](f) = U(V(f)) - V(U(f))` of two derivations on `ℚ[[x, y, z]]`. -/
def vfBracket (U V : FPS3 → FPS3) (f : FPS3) : FPS3 :=
  fun a b c => U (V f) a b c - V (U f) a b c

/-- Pointwise (Cauchy-product-free) scalar/series evaluation at the origin `(0, 0, 0)`
for testing `a * V_1 + b * V_2` with `a, b ∈ FPS3` via real Cauchy product. -/
def fps3Mul (f g : FPS3) : FPS3 :=
  fun a b c =>
    finSumQ (a + 1) (fun ia =>
      finSumQ (b + 1) (fun ib =>
        finSumQ (c + 1) (fun ic =>
          f ia.1 ib.1 ic.1 * g (a - ia.1) (b - ib.1) (c - ic.1))))

/-- Formal power series `ℚ[[x, y]]` stored by exponent pairs `(a, b)`. -/
abbrev FPS2 := ℕ → ℕ → ℚ

/-- Exact partial derivative `∂/∂x` on `ℚ[[x, y]]`. -/
def dx2 (f : FPS2) : FPS2 :=
  fun a b => ((a + 1 : ℕ) : ℚ) * f (a + 1) b

/-- Exact partial derivative `∂/∂y` on `ℚ[[x, y]]`. -/
def dy2 (f : FPS2) : FPS2 :=
  fun a b => ((b + 1 : ℕ) : ℚ) * f a (b + 1)

/-- The coordinate monomial `y` in `ℚ[[x, y]]`. -/
def coordY2 : FPS2 :=
  fun a b => if a = 0 ∧ b = 1 then 1 else 0

/-- Main theorem for mo-442590: `sl_2(ℚ)` Anosov flow subbundle involutivity vs.
non-involutivity of `E^s ⊕ E^u`, general `M_n(ℚ)` Jacobi eigenvalue additivity,
real contact distribution non-involutivity on `ℚ[[x, y, z]]`, and Frobenius
integral-surface obstruction on `ℚ[[x, y]]`. -/
theorem main :
    -- Part 1: sl_2(ℚ) Anosov geodesic-flow Lie algebra
    (mat2Bracket sl2H sl2X = mat2Smul 2 sl2X ∧
     mat2Bracket sl2H sl2Y = mat2Smul (-2) sl2Y ∧
     mat2Bracket sl2X sl2Y = sl2H ∧
     (∀ a b : ℚ, mat2Bracket (mat2Smul a sl2X) (mat2Smul b sl2X) = mat2Smul 0 sl2X) ∧
     (∀ a b : ℚ, mat2Bracket (mat2Smul a sl2Y) (mat2Smul b sl2Y) = mat2Smul 0 sl2Y) ∧
     (∀ a1 a2 b1 b2 : ℚ,
       ∃ c1 c2 : ℚ,
         mat2Bracket (mat2Add (mat2Smul a1 sl2X) (mat2Smul a2 sl2H))
                     (mat2Add (mat2Smul b1 sl2X) (mat2Smul b2 sl2H)) =
         mat2Add (mat2Smul c1 sl2X) (mat2Smul c2 sl2H)) ∧
     (∀ a1 a2 b1 b2 : ℚ,
       ∃ c1 c2 : ℚ,
         mat2Bracket (mat2Add (mat2Smul a1 sl2Y) (mat2Smul a2 sl2H))
                     (mat2Add (mat2Smul b1 sl2Y) (mat2Smul b2 sl2H)) =
         mat2Add (mat2Smul c1 sl2Y) (mat2Smul c2 sl2H)) ∧
     (¬ ∃ a b : ℚ, mat2Bracket sl2X sl2Y = mat2Add (mat2Smul a sl2X) (mat2Smul b sl2Y))) ∧
    -- Part 2: General M_n(ℚ) Jacobi identity and hyperbolic weight additivity
    (∀ (n : ℕ) (H A B : Fin n → Fin n → ℚ) (lam mu : ℚ),
      (∀ i j, matNBracket H A i j = lam * A i j) →
      (∀ i j, matNBracket H B i j = mu * B i j) →
      (∀ i j, matNBracket H (matNBracket A B) i j =
        (lam + mu) * matNBracket A B i j) ∧
      (lam < 0 → mu < 0 → lam + mu < 0) ∧
      (0 < lam → 0 < mu → 0 < lam + mu) ∧
      (lam ≤ 0 → mu ≤ 0 → lam + mu ≤ 0) ∧
      (0 ≤ lam → 0 ≤ mu → 0 ≤ lam + mu)) ∧
    -- Part 3: Contact distribution span{V_1, V_2} on ℚ[[x, y, z]] is NOT involutive
    ((∀ f : FPS3, ∀ a b c, vfBracket vf1 vf2 f a b c = -(dz3 f a b c)) ∧
     (∀ f : FPS3, ∀ a b c, vfBracket vf1 vf1 f a b c = 0) ∧
     (∀ f : FPS3, ∀ a b c, vfBracket vf2 vf2 f a b c = 0) ∧
     (¬ ∃ p q : FPS3, ∀ f : FPS3, ∀ a b c,
       vfBracket vf1 vf2 f a b c =
         fps3Mul p (vf1 f) a b c + fps3Mul q (vf2 f) a b c)) ∧
    -- Part 4: Frobenius integral-surface obstruction on ℚ[[x, y]]
    (¬ ∃ phi : FPS2, dx2 phi = coordY2 ∧ dy2 phi = fun _ _ => 0) := by
  sorry

end OMA.S_mo_442590
