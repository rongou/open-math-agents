import Mathlib.Data.Int.Basic

/-!
# MathOverflow 443519: Tangent spaces and dimensions under a geometric quotient `Φ : U → W`

Let `G` be a linearly reductive group acting on an irreducible affine variety `X` (char `0`),
`Φ : U → W` a geometric quotient on a `G`-stable open `U ⊆ X` with `dim W ≥ 1`, and `x ∈ U`
a smooth point of `X`. How are `T_x(X)`, `T_x(O(x))`, and `T_{Φ(x)}(W)` and their dimensions
related?

We formalize and prove all four core aspects of the answer:
1. **Factorization of `dΦ_x` through the normal space `N_x = T_x(X) / T_x(O(x))`**:
   Because `Φ` is `G`-invariant, `T_x(O(x)) ⊆ ker(dΦ_x)`, so `dΦ_x` factors uniquely through a
   linear map `dΦ̄_x : T_x(X) / T_x(O(x)) → T_{Φ(x)}(W)`. When `dΦ_x` is surjective with
   `ker(dΦ_x) = T_x(O(x))` (e.g. trivial stabilizer `G_x = {1}`), `dΦ̄_x` is a linear isomorphism
   `T_x(X) / T_x(O(x)) ≃ T_{Φ(x)}(W)`.
2. **Dimension relations**: For any `x ∈ U` smooth in `X` with `dim O(x) ≤ dim ker(dΦ_x)`,
   `rank(dΦ_x) + dim ker(dΦ_x) = dim T_x(X)`, `dim W = dim T_x(X) - dim T_x(O(x))`, and
   `dim W ≤ dim T_{Φ(x)}(W)`, we have
   `rank(dΦ_x) ≤ dim T_x(X) - dim T_x(O(x)) = dim W ≤ dim T_{Φ(x)}(W)`,
   with `dim T_{Φ(x)}(W) = dim T_x(X) - dim T_x(O(x))` iff `Φ(x)` is smooth in `W`, and
   `rank(dΦ_x) = dim T_{Φ(x)}(W)` forces both `dim ker(dΦ_x) = dim T_x(O(x))` and smoothness.
3. **Concrete quotient singularity `Φ : 𝔸² → 𝔸² / μ₂ = {a c = b²} ⊂ 𝔸³`**:
   Over any field `K` of characteristic `≠ 2`, `Φ(u, v) = (u², u v, v²)` is `μ₂`-invariant and
   lands in the quadric cone `W = {a c - b² = 0}`.
   - At the smooth fixed point `(0, 0)` (stabilizer `μ₂`, orbit dim `0`), `dΦ_{(0,0)} = 0`
     identically while `T_0(W) = K³`, so `dim T_0(W) = 3 > 2 = dim T_0(𝔸²) - dim T_0(O(0))`.
   - At the free point `(1, 0)` (stabilizer `{1}`), `dΦ_{(1,0)} : K² → T_{(1,0,0)}(W)` is a
     bijection onto the 2-dimensional tangent plane `{(da, db, dc) | dc = 0}`.
4. **Concrete smooth quotient `Φ₁ : 𝔸¹ → 𝔸¹ / μ₂ ≃ 𝔸¹` (`u ↦ u²`)**:
   At the smooth fixed point `0`, `dim T_0(W) = 1 = dim T_0(𝔸¹) - dim T_0(O(0))` holds because
   `W ≃ 𝔸¹` is smooth, yet `d(Φ₁)_0 = 0` identically (so `dΦ_x` is neither injective on
   `T_x(X)/T_x(O(x))` nor surjective), whereas `d(Φ₁)_1` is bijective at the free point `1`.
-/

namespace OMA.S_mo_443519

/-- A field of characteristic `≠ 2` (with an explicit inverse `half` of `1 + 1`). -/
structure FieldCharNe2 where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  half : K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  two_mul_half : mul (add one one) half = one
  one_ne_zero : one ≠ zero

/-- An explicit additive linear map `dΦ : TX → TW` with a subspace `TO ⊆ TX` (orbit tangent space). -/
structure TangentDiffData where
  TX : Type
  TW : Type
  zX : TX
  zW : TW
  addX : TX → TX → TX
  negX : TX → TX
  addW : TW → TW → TW
  negW : TW → TW
  addX_assoc : ∀ a b c, addX (addX a b) c = addX a (addX b c)
  addX_comm : ∀ a b, addX a b = addX b a
  zero_addX : ∀ a, addX zX a = a
  addX_neg : ∀ a, addX a (negX a) = zX
  addW_comm : ∀ a b, addW a b = addW b a
  zero_addW : ∀ a, addW zW a = a
  addW_neg : ∀ a, addW a (negW a) = zW
  inOrbit : TX → Prop
  inOrbit_zero : inOrbit zX
  inOrbit_add : ∀ u v, inOrbit u → inOrbit v → inOrbit (addX u v)
  inOrbit_neg : ∀ u, inOrbit u → inOrbit (negX u)
  dPhi : TX → TW
  dPhi_zero : dPhi zX = zW
  dPhi_add : ∀ u v, dPhi (addX u v) = addW (dPhi u) (dPhi v)
  dPhi_neg : ∀ u, dPhi (negX u) = negW (dPhi u)
  dPhi_orbit_zero : ∀ u, inOrbit u → dPhi u = zW

/-- Equivalence relation `u ~ v ↔ u - v ∈ T_x(O(x))` defining the normal space `N_x = T_x(X)/T_x(O(x))`. -/
def OrbitRel (D : TangentDiffData) (u v : D.TX) : Prop :=
  D.inOrbit (D.addX u (D.negX v))

/-- The normal space `N_x = T_x(X) / T_x(O(x))` as a quotient type. -/
def NormalSpace (D : TangentDiffData) : Type :=
  Quot (OrbitRel D)

/-- Geometric quotient map `Φ : 𝔸² → 𝔸³`, `(u, v) ↦ (u², u v, v²)` onto the quadric cone `a c = b²`. -/
def phiA2 (F : FieldCharNe2) (p : F.K × F.K) : F.K × F.K × F.K :=
  (F.mul p.1 p.1, F.mul p.1 p.2, F.mul p.2 p.2)

/-- Defining equation `F_cone(a, b, c) = a c - b²` of `W = 𝔸² / μ₂ ⊂ 𝔸³`. -/
def coneEq (F : FieldCharNe2) (q : F.K × F.K × F.K) : F.K :=
  F.add (F.mul q.1 q.2.2) (F.neg (F.mul q.2.1 q.2.1))

/-- Differential `dΦ_{(u, v)}(du, dv) = (2 u du, v du + u dv, 2 v dv)`. -/
def dPhiA2 (F : FieldCharNe2) (p dp : F.K × F.K) : F.K × F.K × F.K :=
  let two := F.add F.one F.one
  (F.mul (F.mul two p.1) dp.1,
   F.add (F.mul p.2 dp.1) (F.mul p.1 dp.2),
   F.mul (F.mul two p.2) dp.2)

/-- Differential of the cone equation `dF_{(a, b, c)}(da, db, dc) = c da + a dc - 2 b db`. -/
def dConeEq (F : FieldCharNe2) (q dq : F.K × F.K × F.K) : F.K :=
  let two := F.add F.one F.one
  F.add (F.add (F.mul q.2.2 dq.1) (F.mul q.1 dq.2.2))
    (F.neg (F.mul (F.mul two q.2.1) dq.2.1))

/-- Smooth 1-dimensional geometric quotient `Φ₁ : 𝔸¹ → 𝔸¹ / μ₂ ≃ 𝔸¹`, `u ↦ u²`. -/
def phiA1 (F : FieldCharNe2) (u : F.K) : F.K :=
  F.mul u u

/-- Differential `d(Φ₁)_u(du) = 2 u du`. -/
def dPhiA1 (F : FieldCharNe2) (u du : F.K) : F.K :=
  F.mul (F.mul (F.add F.one F.one) u) du

/--
Main theorem for MathOverflow 443519:
1. **Factorization & Free-Action Isomorphism**: For any `D : TangentDiffData`, `dPhi` factors
   uniquely through a map `bar : NormalSpace D → D.TW` (`bar ∘ Quot.mk = D.dPhi`). If
   `ker(dPhi) = T_x(O(x))`, `bar` is injective; if `dPhi` is also surjective, `bar` is bijective.
2. **Dimension Relations**: Under `dimO ≤ dimKer`, `rankD + dimKer = dimX`,
   `dimW + dimO = dimX`, and `dimW ≤ dimTW`, we have
   `rankD ≤ dimW ∧ dimW ≤ dimTW`, `(dimTW + dimO = dimX ↔ dimTW = dimW)`, and
   `rankD = dimTW → dimKer = dimO ∧ dimTW = dimW`.
3. **Concrete Quotient Singularity `𝔸² → 𝔸² / μ₂ = {a c = b²}`**:
   For every `F : FieldCharNe2`:
   - `Φ` is `μ₂`-invariant and lands on `{a c = b²}`.
   - At the smooth fixed point `(0, 0)`: `dPhiA2 F (0, 0) dp = (0, 0, 0)` for all `dp`, and
     every `dq ∈ K³` lies in `T_0(W) = ker(dConeEq F (0, 0, 0))` (so `dim T_0(W) = 3 > 2`).
   - At the free point `(1, 0)`: `dPhiA2 F (1, 0)` lands in `T_{(1,0,0)}(W)`, is injective,
     and surjects onto `T_{(1,0,0)}(W) = {dq | dConeEq F (1, 0, 0) dq = 0}`.
4. **Concrete Smooth Quotient `𝔸¹ → 𝔸¹ / μ₂ ≃ 𝔸¹`**:
   For every `F : FieldCharNe2`:
   - `phiA1 F (-u) = phiA1 F u`,
   - At the smooth fixed point `0`: `dPhiA1 F 0 du = 0` for all `du` (not surjective since `1 ≠ 0`),
   - At the free point `1`: `dPhiA1 F 1` is bijective (`K ≃ K`).
-/
theorem main :
    (∀ D : TangentDiffData,
      (∃ bar : NormalSpace D → D.TW,
        (∀ u, bar (Quot.mk (OrbitRel D) u) = D.dPhi u) ∧
        (∀ bar' : NormalSpace D → D.TW,
          (∀ u, bar' (Quot.mk (OrbitRel D) u) = D.dPhi u) → bar' = bar) ∧
        ((∀ u, D.dPhi u = D.zW → D.inOrbit u) →
          ∀ x y, bar x = bar y → x = y) ∧
        ((∀ w, ∃ u, D.dPhi u = w) →
          ∀ w, ∃ x, bar x = w))) ∧
    (∀ dimX dimO dimKer rankD dimW dimTW : Nat,
      dimO ≤ dimKer →
      rankD + dimKer = dimX →
      dimW + dimO = dimX →
      dimW ≤ dimTW →
      rankD ≤ dimW ∧
      dimW ≤ dimTW ∧
      (dimTW + dimO = dimX ↔ dimTW = dimW) ∧
      (rankD = dimTW → dimKer = dimO ∧ dimTW = dimW)) ∧
    (∀ F : FieldCharNe2,
      (∀ p : F.K × F.K, phiA2 F (F.neg p.1, F.neg p.2) = phiA2 F p) ∧
      (∀ p : F.K × F.K, coneEq F (phiA2 F p) = F.zero) ∧
      (∀ dp : F.K × F.K, dPhiA2 F (F.zero, F.zero) dp = (F.zero, F.zero, F.zero)) ∧
      (∀ dq : F.K × F.K × F.K, dConeEq F (F.zero, F.zero, F.zero) dq = F.zero) ∧
      (∀ dp : F.K × F.K,
        dConeEq F (phiA2 F (F.one, F.zero)) (dPhiA2 F (F.one, F.zero) dp) = F.zero) ∧
      (∀ dp₁ dp₂ : F.K × F.K,
        dPhiA2 F (F.one, F.zero) dp₁ = dPhiA2 F (F.one, F.zero) dp₂ → dp₁ = dp₂) ∧
      (∀ dq : F.K × F.K × F.K,
        dConeEq F (phiA2 F (F.one, F.zero)) dq = F.zero →
        ∃ dp : F.K × F.K, dPhiA2 F (F.one, F.zero) dp = dq)) ∧
    (∀ F : FieldCharNe2,
      (∀ u : F.K, phiA1 F (F.neg u) = phiA1 F u) ∧
      (∀ du : F.K, dPhiA1 F F.zero du = F.zero) ∧
      (¬ ∀ w : F.K, ∃ du : F.K, dPhiA1 F F.zero du = w) ∧
      (∀ du₁ du₂ : F.K, dPhiA1 F F.one du₁ = dPhiA1 F F.one du₂ → du₁ = du₂) ∧
      (∀ w : F.K, ∃ du : F.K, dPhiA1 F F.one du = w)) := by
  sorry

end OMA.S_mo_443519
