import Mathlib.Logic.Basic

/-!
# MathOverflow 330651: How to Judge the Solution Process of an SDE to Lie on the Sphere?

Consider the `ℝᵈ`-valued Itô SDE for spherical (kinetic) Brownian motion:
`dX_t^i = -((d - 1)/2) X_t^i dt + ∑_{j=1}^d (δ_{ij} - X_t^i X_t^j) dW_t^j`.
We formalize the complete algebraic Itô, Stratonovich, and geometric verification that `X_t`
remains on the unit sphere `S^{d-1} = {x : ‖x‖² = 1}` whenever `X_0 ∈ S^{d-1}`:

1. **Exact Itô Calculus for `‖X_t‖²` and `(‖X_t‖² - 1)²`**:
   For `r = ‖x‖²` and `σ_{ij}(x) = δ_{ij} - x_i x_j`, the diffusion coefficient of `d(‖X_t‖²)` is
   `∑_i 2 x_i σ_{ij}(x) = 2 (1 - r) x_j`, the quadratic variation density is
   `∑_{i,j} σ_{ij}(x)² = d - 2r + r²`, the Itô generator is
   `L(‖x‖²) = (1 - r)(d - r)`, and the squared-distance generator is
   `L((‖x‖² - 1)²) = 2 (r - 1)² (3r - d)`. Thus `Y_t = 1 - ‖X_t‖²` solves a homogeneous linear
   SDE whose drift and diffusion vanish identically on `S^{d-1}`.
2. **Exact Stratonovich Conversion & Tangency to `S^{d-1}`**:
   With `∂_k σ_{ij}(x) = -(δ_{ik} x_j + δ_{jk} x_i)`, the Stratonovich contraction is
   `∑_{j,k} σ_{kj}(x) ∂_k σ_{ij}(x) = (2r - d - 1) x_i`, so the Stratonovich drift is
   `V_0^i(x) = -((d - 1)/2) x_i - (1/2) ∑_{j,k} σ_{kj} ∂_k σ_{ij} = (1 - r) x_i`. Every
   Stratonovich vector field `V_0, V_1, …, V_d` is tangent to `S^{d-1}` (`⟨x, V_0(x)⟩ = (1 - r)r`
   and `⟨x, V_j(x)⟩ = (1 - r) x_j` both vanish for `r = 1`).
3. **Orthogonal Projection Geometry of `σ(x)` on `T_x S^{d-1}`**:
   `σ(x)` is symmetric, satisfies `σ(x)² = σ(x) + (r - 1) x xᵀ` (idempotent on `S^{d-1}`),
   maps `x ↦ (1 - r) x` (annihilating `x` on `S^{d-1}`), fixes every tangent vector `v ⊥ x`,
   and has trace `tr(σ(x)) = d - r` (`= d - 1` on `S^{d-1}`).
4. **Explicit `d = 2` Sphere vs. Off-Sphere Witness**:
   At `e₁ = (1, 0) ∈ S¹`, `L(‖x‖²)(e₁) = 0`, `V_0(e₁) = 0`, and `tr(σ(e₁)) = 1`; at the origin
   `0 ∉ S¹`, `L(‖x‖²)(0) = 2 ≠ 0`, confirming non-degeneracy off the sphere.
-/

namespace OMA.S_mo_330651

/-- Commutative unital ring `K` (instantiating `ℝ`, `ℚ`, or any commutative ring with `1/2`). -/
structure CommRingData (K : Type) where
  zero : K
  one : K
  add : K → K → K
  mul : K → K → K
  neg : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

/-- Ring subtraction `a - b = a + (-b)`. -/
def rsub {K : Type} (R : CommRingData K) (a b : K) : K :=
  R.add a (R.neg b)

/-- Natural scalar `n · 1_K` in `K`. -/
def natK {K : Type} (R : CommRingData K) : Nat → K
  | 0 => R.zero
  | m + 1 => R.add (natK R m) R.one

/-- Finite sum over `Fin d` in `K`. -/
def rsum {K : Type} (R : CommRingData K) : {d : Nat} → (Fin d → K) → K
  | 0, _ => R.zero
  | _ + 1, f => R.add (rsum R (fun i => f i.castSucc)) (f (Fin.last _))

/-- Kronecker delta `δ_{ij}` in `K`. -/
def kdelta {K : Type} (R : CommRingData K) {d : Nat} (i j : Fin d) : K :=
  if i = j then R.one else R.zero

/-- Euclidean inner product `⟨x, y⟩ = ∑_i x_i y_i` on `Fin d → K`. -/
def dot {K : Type} (R : CommRingData K) {d : Nat} (x y : Fin d → K) : K :=
  rsum R (fun i => R.mul (x i) (y i))

/-- Diffusion matrix entry `σ_{ij}(x) = δ_{ij} - x_i x_j`. -/
def sigma {K : Type} (R : CommRingData K) {d : Nat} (x : Fin d → K) (i j : Fin d) : K :=
  rsub R (kdelta R i j) (R.mul (x i) (x j))

/-- Partial derivative `∂_k σ_{ij}(x) = -(δ_{ik} x_j + δ_{jk} x_i)`. -/
def dsigma {K : Type} (R : CommRingData K) {d : Nat} (x : Fin d → K) (k i j : Fin d) : K :=
  R.neg (R.add (R.mul (kdelta R i k) (x j)) (R.mul (kdelta R j k) (x i)))

/-- Itô drift vector `b_i(x) = -((d - 1)/2) x_i`. -/
def itoDrift {K : Type} (R : CommRingData K) (half : K) {d : Nat} (x : Fin d → K) (i : Fin d) : K :=
  R.neg (R.mul (R.mul half (rsub R (natK R d) R.one)) (x i))

/-- Itô generator applied to `‖x‖²`: `L(‖x‖²) = ∑_i 2 x_i b_i(x) + ∑_{i,j} σ_{ij}(x)²`. -/
def itoGenNormSq {K : Type} (R : CommRingData K) (half : K) {d : Nat} (x : Fin d → K) : K :=
  R.add
    (rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (itoDrift R half x i)))
    (rsum R (fun i => rsum R (fun j => R.mul (sigma R x i j) (sigma R x i j))))

/-- Stratonovich contraction `∑_{j,k} σ_{kj}(x) ∂_k σ_{ij}(x)`. -/
def stratContr {K : Type} (R : CommRingData K) {d : Nat} (x : Fin d → K) (i : Fin d) : K :=
  rsum R (fun j => rsum R (fun k => R.mul (sigma R x k j) (dsigma R x k i j)))

/-- Stratonovich drift vector `V_0^i(x) = b_i(x) - (1/2) ∑_{j,k} σ_{kj}(x) ∂_k σ_{ij}(x)`. -/
def stratDrift {K : Type} (R : CommRingData K) (half : K) {d : Nat} (x : Fin d → K) (i : Fin d) : K :=
  rsub R (itoDrift R half x i) (R.mul half (stratContr R x i))

/-- Main theorem resolving MathOverflow 330651. -/
theorem main :
    -- Part 1: Exact Itô calculus for ‖X_t‖² and (‖X_t‖² - 1)² on ℝᵈ
    (∀ (K : Type) (R : CommRingData K) (half : K) (d : Nat) (x : Fin d → K),
      R.mul half (natK R 2) = R.one →
      let r := dot R x x
      -- (1a) Diffusion coefficient of d(‖X_t‖²): ∑_i 2 x_i σ_{ij}(x) = 2 (1 - r) x_j
      (∀ j : Fin d,
        rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (sigma R x i j)) =
          R.mul (R.mul (natK R 2) (rsub R R.one r)) (x j)) ∧
      -- (1b) Quadratic variation density: ∑_{i,j} σ_{ij}(x)² = d - 2r + r²
      (rsum R (fun i => rsum R (fun j => R.mul (sigma R x i j) (sigma R x i j))) =
        R.add (rsub R (natK R d) (R.mul (natK R 2) r)) (R.mul r r)) ∧
      -- (1c) Itô generator L(‖x‖²) = (1 - r)(d - r)
      (itoGenNormSq R half x = R.mul (rsub R R.one r) (rsub R (natK R d) r)) ∧
      -- (1d) Squared-distance generator L((‖x‖² - 1)²) = 2 (r - 1)² (3r - d)
      (R.add (R.mul (R.mul (natK R 2) (rsub R r R.one)) (itoGenNormSq R half x))
             (R.mul (natK R 4) (rsum R (fun j =>
               let c := rsum R (fun i => R.mul (sigma R x i j) (x i))
               R.mul c c))) =
        R.mul (R.mul (natK R 2) (R.mul (rsub R r R.one) (rsub R r R.one)))
              (rsub R (R.mul (natK R 3) r) (natK R d))) ∧
      -- (1e) On the sphere ‖x‖² = 1, both drift and diffusion of d(‖X_t‖²) vanish identically
      (r = R.one →
        itoGenNormSq R half x = R.zero ∧
        ∀ j : Fin d, rsum R (fun i => R.mul (R.mul (natK R 2) (x i)) (sigma R x i j)) = R.zero)) ∧
    -- Part 2: Exact Stratonovich conversion and tangency of V_0, V_1, ..., V_d to S^{d-1}
    (∀ (K : Type) (R : CommRingData K) (half : K) (d : Nat) (x : Fin d → K),
      R.mul half (natK R 2) = R.one →
      let r := dot R x x
      -- (2a) Contraction ∑_{j,k} σ_{kj} ∂_k σ_{ij} = (2r - d - 1) x_i
      (∀ i : Fin d,
        stratContr R x i = R.mul (rsub R (rsub R (R.mul (natK R 2) r) (natK R d)) R.one) (x i)) ∧
      -- (2b) Stratonovich drift V_0^i(x) = (1 - r) x_i
      (∀ i : Fin d, stratDrift R half x i = R.mul (rsub R R.one r) (x i)) ∧
      -- (2c) Tangency inner products ⟨x, V_0(x)⟩ = (1 - r) r and ⟨x, V_j(x)⟩ = (1 - r) x_j
      (dot R x (stratDrift R half x) = R.mul (rsub R R.one r) r) ∧
      (∀ j : Fin d, dot R x (fun i => sigma R x i j) = R.mul (rsub R R.one r) (x j)) ∧
      -- (2d) On S^{d-1}, V_0 and all V_j are tangent to S^{d-1}
      (r = R.one →
        dot R x (stratDrift R half x) = R.zero ∧
        ∀ j : Fin d, dot R x (fun i => sigma R x i j) = R.zero)) ∧
    -- Part 3: Orthogonal projection geometry of σ(x) on T_x S^{d-1}
    (∀ (K : Type) (R : CommRingData K) (d : Nat) (x : Fin d → K),
      let r := dot R x x
      (∀ i j : Fin d, sigma R x i j = sigma R x j i) ∧
      (∀ i j : Fin d,
        rsum R (fun k => R.mul (sigma R x i k) (sigma R x k j)) =
          R.add (sigma R x i j) (R.mul (rsub R r R.one) (R.mul (x i) (x j)))) ∧
      (∀ i : Fin d, rsum R (fun j => R.mul (sigma R x i j) (x j)) = R.mul (rsub R R.one r) (x i)) ∧
      (∀ v : Fin d → K, dot R x v = R.zero →
        ∀ i : Fin d, rsum R (fun j => R.mul (sigma R x i j) (v j)) = v i) ∧
      (rsum R (fun i => sigma R x i i) = rsub R (natK R d) r)) ∧
    -- Part 4: Explicit d = 2 sphere vs. off-sphere non-degeneracy witness
    (∀ (K : Type) (R : CommRingData K) (half : K),
      R.mul half (natK R 2) = R.one →
      R.one ≠ R.zero →
      let e1 : Fin 2 → K := fun i => if i.val = 0 then R.one else R.zero
      let z0 : Fin 2 → K := fun _ => R.zero
      dot R e1 e1 = R.one ∧
      itoGenNormSq R half e1 = R.zero ∧
      (∀ i : Fin 2, stratDrift R half e1 i = R.zero) ∧
      rsum R (fun i => sigma R e1 i i) = R.one ∧
      itoGenNormSq R half z0 = natK R 2 ∧
      itoGenNormSq R half z0 ≠ R.zero) := by
  sorry

end OMA.S_mo_330651
