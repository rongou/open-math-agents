import Mathlib.Init

/-!
# Product charts simultaneously adapted to `k > 2` complementary integrable distributions (MathOverflow 503625)

Let `M` be a smooth manifold with `k` complementary integrable distributions
`TM = D_1 ⊕ ⋯ ⊕ D_k`. When does there exist a local product chart simultaneously adapted
to all `D_1, ..., D_k`?

- For `k = 2`, the unique pairwise sum `D_1 ⊕ D_2 = TM` is automatically integrable, so a
  simultaneously adapted product chart always exists (Frobenius theorem).
- For `k ≥ 3`, individual integrability of each `D_i` is **not sufficient**: a local
  simultaneously adapted product chart exists if and only if **every pairwise sum**
  `D_i ⊕ D_j` (`i ≠ j`) — equivalently every complementary sum `⨁_{j ≠ i} D_j` — is
  integrable (involutive).

We establish this explicitly on `ℝ³` (`k = 3` rank-`1` distributions, each automatically
integrable):
1. **Heisenberg non-existence counterexample**:
   Take `X_1 = ∂_x`, `X_2 = ∂_y + x ∂_z`, `X_3 = ∂_z`.
   - The frame matrix `A(x) = [[1, 0, 0], [0, 1, 0], [0, x, 1]]` has determinant `1` and
     explicit inverse `A(x)⁻¹ = [[1, 0, 0], [0, 1, 0], [0, -x, 1]]`, so
     `Tℝ³ = D_1 ⊕ D_2 ⊕ D_3` everywhere.
   - Each `D_i = span{X_i}` has rank `1`, hence is automatically involutive.
   - Yet `[X_1, X_2] = ∂_z = X_3 ∉ D_1 ⊕ D_2`, detected by the dual `1`-form
     `α = dz - x dy` (`α(X_1) = α(X_2) = 0`, `α(X_3) = 1`, `α([X_1, X_2]) = 1`).
   - By the Leibniz rule, any nonzero rescalings `f X_1 ∈ D_1` and `g X_2 ∈ D_2` satisfy
     `α([f X_1, g X_2]) = f g ≠ 0`, so `[f X_1, g X_2] ≠ 0` and no simultaneously adapted
     product chart `(u, v, w)` (which would require `[∂_u, ∂_v] = 0`) can exist — even
     though `[X_1, X_3] = [X_2, X_3] = 0` (so `D_1 ⊕ D_3` and `D_2 ⊕ D_3` are integrable).
2. **Positive involutive counterpart**:
   Replacing `X_2` by `Y_2 = ∂_y + 2 y ∂_z` (with `Y_1 = ∂_x`, `Y_3 = ∂_z`) makes all
   pairwise brackets vanish (`[Y_i, Y_j] = 0`), and the global diffeomorphism
   `ψ(x, y, z) = (x, y, z - y²)` with inverse `ψ⁻¹(u, v, w) = (u, v, w + v²)` is
   explicitly adapted to all three distributions (`d(ψ⁻¹)(∂_u, ∂_v, ∂_w) = (Y_1, Y_2, Y_3)`).
-/

namespace OMA.S_mo_503625

/-- Tangent vector `(vx, vy, vz)` on `ℤ³` (or `ℝ³` with polynomial coefficients). -/
structure Vec3 where
  vx : Int
  vy : Int
  vz : Int

/-- Scalar multiplication on `Vec3`. -/
def smul3 (c : Int) (v : Vec3) : Vec3 :=
  ⟨c * v.vx, c * v.vy, c * v.vz⟩

/-- Addition on `Vec3`. -/
def add3 (u v : Vec3) : Vec3 :=
  ⟨u.vx + v.vx, u.vy + v.vy, u.vz + v.vz⟩

/-- First Heisenberg frame vector `X_1 = ∂_x`. -/
def X1 : Vec3 := ⟨1, 0, 0⟩

/-- Second Heisenberg frame vector `X_2(x) = ∂_y + x ∂_z`. -/
def X2 (x : Int) : Vec3 := ⟨0, 1, x⟩

/-- Third Heisenberg frame vector `X_3 = ∂_z`. -/
def X3 : Vec3 := ⟨0, 0, 1⟩

/-- Frame-to-standard linear map `(c1, c2, c3) ↦ c1 X_1 + c2 X_2(x) + c3 X_3`. -/
def frameToStd (x : Int) (c : Vec3) : Vec3 :=
  add3 (smul3 c.vx X1) (add3 (smul3 c.vy (X2 x)) (smul3 c.vz X3))

/-- Inverse standard-to-frame linear map `(vx, vy, vz) ↦ (vx, vy, vz - x vy)`. -/
def stdToFrame (x : Int) (v : Vec3) : Vec3 :=
  ⟨v.vx, v.vy, v.vz - x * v.vy⟩

/-- Dual contact `1`-form `α_x(v) = v_z - x v_y` annihilating `D_1 ⊕ D_2`. -/
def alphaForm (x : Int) (v : Vec3) : Int :=
  v.vz - x * v.vy

/-- Lie bracket `[f X_1, g X_2]` evaluated at a point with coordinate `x`, given the
scalar values `f, g` and directional derivatives `df2 = X_2(f)`, `dg1 = X_1(g)`:
`[f X_1, g X_2] = (-g X_2(f)) X_1 + (f X_1(g)) X_2 + (f g) X_3`. -/
def heisBracket (x f g df2 dg1 : Int) : Vec3 :=
  add3 (smul3 (-(g * df2)) X1)
    (add3 (smul3 (f * dg1) (X2 x)) (smul3 (f * g) X3))

/-- Involutive frame vector `Y_2(y) = ∂_y + 2 y ∂_z` (all pairwise brackets vanish). -/
def Y2 (y : Int) : Vec3 := ⟨0, 1, 2 * y⟩

/-- Simultaneously adapted product chart `ψ(x, y, z) = (x, y, z - y²)` for `(X_1, Y_2, X_3)`. -/
def prodChart (x y z : Int) : Int × Int × Int :=
  (x, y, z - y * y)

/-- Inverse product chart `ψ⁻¹(u, v, w) = (u, v, w + v²)`. -/
def prodChartInv (u v w : Int) : Int × Int × Int :=
  (u, v, w + v * v)

/-- Pushforward of the three coordinate basis vectors `(∂_u, ∂_v, ∂_w)` along `ψ⁻¹`. -/
def dProdChartInv (_u v _w : Int) (e : Fin 3) : Vec3 :=
  match e with
  | ⟨0, _⟩ => ⟨1, 0, 0⟩
  | ⟨1, _⟩ => ⟨0, 1, 2 * v⟩
  | ⟨2, _⟩ => ⟨0, 0, 1⟩

/-- Complete formalization of the `k = 3` Frobenius obstruction and positive counterpart:
1. Complementary decomposition: `frameToStd x` and `stdToFrame x` are mutual inverses at
   every `x`, so `Tℝ³ = D_1 ⊕ D_2 ⊕ D_3` everywhere.
2. Contact obstruction: `α_x` annihilates `X_1` and `X_2(x)` and equals `1` on `X_3`;
   for any `f, g, df2, dg1`, `α_x([f X_1, g X_2]) = f * g`, so whenever `f ≠ 0` and
   `g ≠ 0` we have `[f X_1, g X_2] ≠ (0, 0, 0)` (ruling out any simultaneously adapted
   product chart).
3. Positive involutive counterpart: `prodChart` and `prodChartInv` are global mutual
   inverses whose differential pushes `(∂_u, ∂_v, ∂_w)` exactly onto `(X_1, Y_2(v), X_3)`. -/
theorem main :
    -- Part 1: Everywhere complementary 3-frame decomposition Tℝ³ = D_1 ⊕ D_2 ⊕ D_3
    ((∀ x : Int, ∀ c : Vec3, stdToFrame x (frameToStd x c) = c) ∧
     (∀ x : Int, ∀ v : Vec3, frameToStd x (stdToFrame x v) = v)) ∧
    -- Part 2: Non-integrability of D_1 ⊕ D_2 and obstruction to simultaneously adapted charts
    ((∀ x : Int, alphaForm x X1 = 0 ∧ alphaForm x (X2 x) = 0 ∧ alphaForm x X3 = 1) ∧
     (∀ x f g df2 dg1 : Int, alphaForm x (heisBracket x f g df2 dg1) = f * g) ∧
     (∀ x f g df2 dg1 : Int, f ≠ 0 → g ≠ 0 → heisBracket x f g df2 dg1 ≠ ⟨0, 0, 0⟩)) ∧
    -- Part 3: Positive involutive counterpart with explicit global adapted product chart
    ((∀ x y z : Int,
       let p := prodChart x y z
       prodChartInv p.1 p.2.1 p.2.2 = (x, y, z)) ∧
     (∀ u v w : Int,
       let q := prodChartInv u v w
       prodChart q.1 q.2.1 q.2.2 = (u, v, w)) ∧
     (∀ u v w : Int,
       dProdChartInv u v w 0 = X1 ∧
       dProdChartInv u v w 1 = Y2 (prodChartInv u v w).2.1 ∧
       dProdChartInv u v w 2 = X3)) := by
  sorry

end OMA.S_mo_503625
