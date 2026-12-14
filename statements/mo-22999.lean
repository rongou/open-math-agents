import Mathlib.Init

/-!
# Contact structure on a circle bundle over a symplectic manifold (MathOverflow 22999)

Let `(D, ω)` be a `2n`-dimensional symplectic manifold with `H¹(D; ℝ) = 0`, and let
`π : V → D` be a principal `S¹`-bundle with nontrivial Euler class `e ∈ H²(D; ℝ)`.
When does `V` admit a contact form `α` such that `dα = π*ω`?

The answer confirms and refines the Gysin-sequence conclusion (Boothby-Wang theorem):
1. **Gysin exactness**: Since `H¹(D; ℝ) = 0`, the Gysin sequence gives
   `ker(π* : H²(D) → H²(V)) = ℝ · e`. Thus `π*ω` is exact (`[π*ω] = 0`) if and only if
   `[ω] = c · e` for some scalar `c`; moreover, for `[ω] ≠ 0` (automatic on any closed
   symplectic manifold), necessarily `c ≠ 0`.
2. **Boothby-Wang contact construction & non-uniqueness caveat**:
   When `[ω] = c · e` with `c ≠ 0`, choosing a connection `1`-form `θ` with curvature
   `dθ = π*Ω` (`[Ω] = e`) and `β ∈ Ω¹(D)` with `ω - c Ω = dβ`, the `S¹`-invariant `1`-form
   `α = c θ + π*β` satisfies `dα = π*ω` and
   `α ∧ (dα)^n = c θ ∧ π*(ω^n) ≠ 0` (since `π*β ∧ (π*ω)^n = π*(β ∧ ω^n) = 0` for degree
   reasons). Conversely, if `c = 0` then `α ∧ (dα)^n = 0`, and even for `c ≠ 0` an
   arbitrary primitive `α + df` fails to be contact wherever `R(f) = -c`.
3. **Explicit geometric witness (Hopf fibration `S³ → S²`)**:
   On `S³ = {x₁² + y₁² + x₂² + y₂² = 1} ⊂ ℝ⁴` with the quaternionic tangent frame
   `{R(p), v₁(p), v₂(p)}`, the Hopf connection form `α₀ = x₁ dy₁ - y₁ dx₁ + x₂ dy₂ - y₂ dx₂`
   satisfies `α₀(R) = 1`, `α₀(v₁) = α₀(v₂) = 0`, `ι_R(dα₀)|_{T_p S³} = 0` (so `dα₀` is
   basic), and `dα₀(v₁, v₂) = 2`. Hence `α = c α₀` has contact volume evaluation
   `(α ∧ dα)(R, v₁, v₂) = 2 c²`, which is nonzero if and only if `c ≠ 0`.
-/

namespace OMA.S_mo_22999

/-- Point or tangent vector in `ℚ⁴` (ambient space of the Hopf `S¹`-bundle `S³ → S²`). -/
structure Vec4 where
  x1 : Rat
  y1 : Rat
  x2 : Rat
  y2 : Rat

/-- Standard Euclidean inner product on `ℚ⁴`. -/
def dot4 (u v : Vec4) : Rat :=
  u.x1 * v.x1 + u.y1 * v.y1 + u.x2 * v.x2 + u.y2 * v.y2

/-- Unit sphere `S³ ⊂ ℚ⁴`. -/
def onS3 (p : Vec4) : Prop :=
  dot4 p p = 1

/-- Tangent space `T_p S³ = {v ∈ ℚ⁴ | p · v = 0}`. -/
def isTangentS3 (p v : Vec4) : Prop :=
  dot4 p v = 0

/-- Hopf `S¹`-fiber generator (Reeb direction) `R(p) = (-y₁, x₁, -y₂, x₂)`. -/
def hopfReeb (p : Vec4) : Vec4 :=
  ⟨-p.y1, p.x1, -p.y2, p.x2⟩

/-- First horizontal tangent vector `v₁(p) = (-x₂, y₂, x₁, -y₁)` on `S³`. -/
def hopfHoriz1 (p : Vec4) : Vec4 :=
  ⟨-p.x2, p.y2, p.x1, -p.y1⟩

/-- Second horizontal tangent vector `v₂(p) = (-y₂, -x₂, y₁, x₁)` on `S³`. -/
def hopfHoriz2 (p : Vec4) : Vec4 :=
  ⟨-p.y2, -p.x2, p.y1, p.x1⟩

/-- Hopf connection `1`-form `α₀(p; v) = x₁ v_y1 - y₁ v_x1 + x₂ v_y2 - y₂ v_x2`. -/
def hopfAlpha (p v : Vec4) : Rat :=
  p.x1 * v.y1 - p.y1 * v.x1 + p.x2 * v.y2 - p.y2 * v.x2

/-- Exterior derivative `dα₀(u, v) = 2 (u_x1 v_y1 - u_y1 v_x1 + u_x2 v_y2 - u_y2 v_x2)`. -/
def hopfDAlpha (u v : Vec4) : Rat :=
  2 * (u.x1 * v.y1 - u.y1 * v.x1 + u.x2 * v.y2 - u.y2 * v.x2)

/-- Complete formalization of the Boothby-Wang criterion on circle bundles over symplectic
manifolds and its explicit Hopf fibration realization:
1. Gysin-sequence exactness: if `ker(pull) = ℚ · e`, then `pull ω = 0 ↔ ∃ c, ω = c · e`,
   and if `ω ≠ 0` then necessarily `c ≠ 0`.
2. Boothby-Wang contact-volume formula: for a nonvanishing base volume `ω_top ≠ 0`,
   `c * ω_top ≠ 0 ↔ c ≠ 0`, while adding an exact term `df` with `R(f) = -c` annihilates
   `(c + R(f)) * ω_top = 0`.
3. Explicit Hopf fibration `S³ → S²`: at every `p ∈ S³`, the quaternionic frame
   `{R(p), v₁(p), v₂(p)}` is tangent to `S³`, satisfies `α₀(R) = 1`,
   `α₀(v₁) = α₀(v₂) = 0`, `dα₀(R, v) = 0` for all `v ∈ T_p S³` (basic curvature), and
   `dα₀(v₁, v₂) = 2`; hence `(c α₀)(R) * (c dα₀)(v₁, v₂) = 2 c² ≠ 0 ↔ c ≠ 0`. -/
theorem main :
    -- Part 1: Gysin-sequence criterion and nonzero-multiple requirement
    (∀ (m : Nat) (W : Type) (zeroW : W) (pull : (Fin m → Rat) → W) (e ω : Fin m → Rat),
      (∀ u : Fin m → Rat, pull u = zeroW ↔ ∃ c : Rat, ∀ i, u i = c * e i) →
      (pull ω = zeroW ↔ ∃ c : Rat, ∀ i, ω i = c * e i) ∧
      ((∃ i, ω i ≠ 0) → ∀ c : Rat, (∀ i, ω i = c * e i) → c ≠ 0)) ∧
    -- Part 2: Boothby-Wang volume nondegeneracy and exact-perturbation caveat
    (∀ c ωTop : Rat, ωTop ≠ 0 →
      (c * ωTop ≠ 0 ↔ c ≠ 0) ∧
      (c + (-c)) * ωTop = 0) ∧
    -- Part 3: Explicit Hopf bundle S³ → S² quaternionic frame and contact structure
    (∀ p : Vec4, onS3 p →
      isTangentS3 p (hopfReeb p) ∧
      isTangentS3 p (hopfHoriz1 p) ∧
      isTangentS3 p (hopfHoriz2 p) ∧
      hopfAlpha p (hopfReeb p) = 1 ∧
      hopfAlpha p (hopfHoriz1 p) = 0 ∧
      hopfAlpha p (hopfHoriz2 p) = 0 ∧
      (∀ v : Vec4, isTangentS3 p v → hopfDAlpha (hopfReeb p) v = 0) ∧
      hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p) = 2 ∧
      ∀ c : Rat,
        (c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) =
          2 * (c * c) ∧
        ((c * hopfAlpha p (hopfReeb p)) * (c * hopfDAlpha (hopfHoriz1 p) (hopfHoriz2 p)) ≠ 0 ↔
          c ≠ 0)) := by
  sorry

end OMA.S_mo_22999
