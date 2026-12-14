import Mathlib.Data.Int.Basic

/-!
# Pseudo-tensor and tensor densities as sections of vector bundles (MO 392192)

MathOverflow question 392192 asks:
On a smooth manifold `M`, ordinary `(p, q)`-tensor fields are sections of
`T^p_q(M) = (T M)^{otimes p} otimes (T^* M)^{otimes q}`. How are tensor densities and
pseudo-tensor densities of weight `w` (defined in physics by multiplying the transformation
rule by `|det J|^w` or `sgn(det J) |det J|^w`) defined globally as sections of vector bundles?

The exact geometric answer is via line bundles associated to the frame bundle `F(M)`
(principal `GL_n(R)`-bundle):
- The **density bundle** `|Lambda|^w(M) := F(M) x_{|det|^w} R` is associated to the
  character `A |-> |det A|^w`. **True tensor densities** of type `(p, q)` and weight `w`
  are sections of `T^p_q(M) otimes |Lambda|^w(M)`.
- The **orientation bundle** `Or(M) := F(M) x_{sgn o det} R` is associated to
  `A |-> sgn(det A)`. **Pseudo-tensors** are sections of `T^p_q(M) otimes Or(M)`, and
  **pseudo-tensor densities** of weight `w` are sections of
  `T^p_q(M) otimes Or(M) otimes |Lambda|^w(M)`.

We formalize:
1. Over any field `F` with polar decomposition `sgn(a) * |a| = a` and any matrix group `GL`
   with `det : GL -> F^*`:
   - `densityChar w`, `orientChar`, `pseudoDensityChar w`, and `detChar w` are all group
     characters `GL -> F^*`.
   - Weight additivity `|Lambda|^{w1} otimes |Lambda|^{w2} ~= |Lambda|^{w1 + w2}`.
   - `Or(M)^{otimes 2} ~= R` (trivial).
   - `Or(M) otimes |Lambda|^1(M) ~= Lambda^n(T^* M)` (weight-1 pseudo-densities are top forms).
   - Even weights: `|Lambda|^{2w}(M) ~= (Lambda^n T^* M)^{otimes 2w}`;
     odd weights: `Or(M) otimes |Lambda|^{2w+1}(M) ~= (Lambda^n T^* M)^{otimes (2w+1)}`.
2. **Associated-bundle equivalence**: for any atlas transition cocycle `g_{ij} : GL` and any
   character `chi : GL -> F^*`, global `chi`-equivariant functions on the frame bundle
   `F(M)` are in canonical bijection with local chart sections `{ s_i }` satisfying the
   physics transformation law `s_i = chi(g_{ij}) * s_j`.
3. **Orientability & non-orientable Mobius contrast**:
   - On an orientable atlas (`sgn(det g_{ij}) = 1`), pseudo-density and true density
     transition cocycles coincide.
   - On the Mobius-band two-overlap cocycle (`det g_+ = +1`, `det g_- = -1`), every global
     section of `Or(M)` vanishes identically (`s_0 = s_1 = 0`), whereas `|Lambda|^w(M)`
     admits the nowhere-vanishing global section `s_0 = s_1 = 1` for every weight `w in Z`.
-/

namespace OMA.S_mo_392192

/-- Field with absolute value and sign satisfying polar decomposition `sgn(a) * |a| = a`
(modeling the real numbers `R` with `|.|` and `sgn` on `R^*`). -/
structure PolarField where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  two_ne_zero : add one one ≠ zero
  one_ne_zero : one ≠ zero
  abs : K → K
  sgn : K → K
  abs_mul : ∀ a b, abs (mul a b) = mul (abs a) (abs b)
  abs_one : abs one = one
  abs_neg_one : abs (neg one) = one
  abs_ne_zero : ∀ a, a ≠ zero → abs a ≠ zero
  sgn_mul : ∀ a b, sgn (mul a b) = mul (sgn a) (sgn b)
  sgn_one : sgn one = one
  sgn_neg_one : sgn (neg one) = neg one
  sgn_sq : ∀ a, a ≠ zero → mul (sgn a) (sgn a) = one
  sgn_mul_abs : ∀ a, mul (sgn a) (abs a) = a

/-- Natural power `a^n` in `F`. -/
def npow (F : PolarField) (a : F.K) : Nat → F.K
  | 0 => F.one
  | n + 1 => F.mul (npow F a n) a

/-- Integer power `a^w` in `F` (for `a != 0`). -/
def zpow (F : PolarField) (a : F.K) : Int → F.K
  | Int.ofNat n => npow F a n
  | Int.negSucc n => F.inv (npow F a (n + 1))

/-- A structure group `GL` equipped with a determinant homomorphism `det : GL -> F^*`. -/
structure DetGroup (F : PolarField) where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  inv_mul : ∀ a, mul (inv a) a = one
  mul_inv : ∀ a, mul a (inv a) = one
  det : G → F.K
  det_mul : ∀ a b, det (mul a b) = F.mul (det a) (det b)
  det_one : det one = F.one
  det_ne_zero : ∀ a, det a ≠ F.zero

/-- True density character `|det A|^w` defining `|Lambda|^w(M)`. -/
def densityChar {F : PolarField} (GL : DetGroup F) (w : Int) (A : GL.G) : F.K :=
  zpow F (F.abs (GL.det A)) w

/-- Orientation character `sgn(det A)` defining `Or(M)`. -/
def orientChar {F : PolarField} (GL : DetGroup F) (A : GL.G) : F.K :=
  F.sgn (GL.det A)

/-- Pseudo-density character `sgn(det A) * |det A|^w` defining `Or(M) otimes |Lambda|^w(M)`. -/
def pseudoDensityChar {F : PolarField} (GL : DetGroup F) (w : Int) (A : GL.G) : F.K :=
  F.mul (orientChar GL A) (densityChar GL w A)

/-- Determinant power character `(det A)^w` defining `(Lambda^n T^* M)^{otimes w}`. -/
def detChar {F : PolarField} (GL : DetGroup F) (w : Int) (A : GL.G) : F.K :=
  zpow F (GL.det A) w

/-- A 1-dimensional representation (character) `chi : GL -> F^*`. -/
structure Char1D {F : PolarField} (GL : DetGroup F) where
  chi : GL.G → F.K
  chi_mul : ∀ a b, chi (GL.mul a b) = F.mul (chi a) (chi b)
  chi_one : chi GL.one = F.one
  chi_ne_zero : ∀ a, chi a ≠ F.zero

/-- Atlas transition cocycle `g_{ij} : GL` on a chart index set `I`. -/
structure AtlasCocycle {F : PolarField} (GL : DetGroup F) where
  I : Type
  g : I → I → GL.G
  g_refl : ∀ i, g i i = GL.one
  g_cocycle : ∀ i j k, GL.mul (g i j) (g j k) = g i k

/-- Local chart section `{ s_i }` satisfying the physics transformation law
`s_i = chi(g_{ij}) * s_j`. -/
def IsChartSection {F : PolarField} {GL : DetGroup F}
    (Atl : AtlasCocycle GL) (χ : Char1D GL) (s : Atl.I → F.K) : Prop :=
  ∀ i j : Atl.I, s i = F.mul (χ.chi (Atl.g i j)) (s j)

/-- Global `chi`-equivariant function `sigma : F(M) -> F` on the frame bundle
(in local trivializations `(i, A) |-> sigma i A`): chart gluing `sigma i A = sigma j (g_{ji} A)`
and right equivariance `sigma i (A * B) = chi(B)^{-1} * sigma i A`. -/
def IsFrameEquiv {F : PolarField} {GL : DetGroup F}
    (Atl : AtlasCocycle GL) (χ : Char1D GL) (σ : Atl.I → GL.G → F.K) : Prop :=
  (∀ i j A, σ i A = σ j (GL.mul (Atl.g j i) A)) ∧
  (∀ i A B, σ i (GL.mul A B) = F.mul (F.inv (χ.chi B)) (σ i A))

/-- Forward map from local chart sections to frame-bundle equivariant functions:
`sigma i A = chi(A)^{-1} * s_i`. -/
def chartToFrame {F : PolarField} {GL : DetGroup F}
    (Atl : AtlasCocycle GL) (χ : Char1D GL) (s : Atl.I → F.K) : Atl.I → GL.G → F.K :=
  fun i A => F.mul (F.inv (χ.chi A)) (s i)

/-- Backward map from frame-bundle equivariant functions to local chart sections:
`s_i = sigma i 1`. -/
def frameToChart {F : PolarField} {GL : DetGroup F}
    (Atl : AtlasCocycle GL) (σ : Atl.I → GL.G → F.K) : Atl.I → F.K :=
  fun i => σ i GL.one

/-- Main theorem for MO 392192:
1. Bundle character identities on `GL`:
   - `densityChar w`, `orientChar`, `pseudoDensityChar w`, `detChar w` are multiplicative
     characters sending `1` to `1`.
   - `densityChar (w1 + w2) A = densityChar w1 A * densityChar w2 A`.
   - `orientChar A * orientChar A = 1`.
   - `pseudoDensityChar 1 A = GL.det A` (`Or otimes |Lambda|^1 ~= Lambda^n T^* M`).
   - `densityChar (2 * w) A = detChar (2 * w) A` and
     `pseudoDensityChar (2 * w + 1) A = detChar (2 * w + 1) A`.
2. Canonical bijection between physics chart sections (`IsChartSection`) and associated
   frame-bundle equivariant functions (`IsFrameEquiv`).
3. Orientability & Mobius contrast:
   - On an orientable atlas (`orientChar (g i j) = 1`), `pseudoDensityChar w (g i j)` equals
     `densityChar w (g i j)` for all `w`.
   - On the Mobius two-overlap cocycle (`det = +1` on one overlap, `det = -1` on the other):
     every global section of `Or(M)` is identically `0`, whereas `|Lambda|^w(M)` admits the
     nowhere-vanishing global section `(1, 1)` for every integer weight `w`. -/
theorem main :
    (∀ (F : PolarField) (GL : DetGroup F) (w w1 w2 : Int) (A B : GL.G),
      densityChar GL w (GL.mul A B) = F.mul (densityChar GL w A) (densityChar GL w B) ∧
      orientChar GL (GL.mul A B) = F.mul (orientChar GL A) (orientChar GL B) ∧
      pseudoDensityChar GL w (GL.mul A B) =
        F.mul (pseudoDensityChar GL w A) (pseudoDensityChar GL w B) ∧
      detChar GL w (GL.mul A B) = F.mul (detChar GL w A) (detChar GL w B) ∧
      densityChar GL (w1 + w2) A = F.mul (densityChar GL w1 A) (densityChar GL w2 A) ∧
      F.mul (orientChar GL A) (orientChar GL A) = F.one ∧
      pseudoDensityChar GL 1 A = GL.det A ∧
      densityChar GL (2 * w) A = detChar GL (2 * w) A ∧
      pseudoDensityChar GL (2 * w + 1) A = detChar GL (2 * w + 1) A) ∧
    (∀ (F : PolarField) (GL : DetGroup F) (Atl : AtlasCocycle GL) (χ : Char1D GL),
      (∀ s, IsChartSection Atl χ s →
        IsFrameEquiv Atl χ (chartToFrame Atl χ s) ∧
        ∀ i, frameToChart Atl (chartToFrame Atl χ s) i = s i) ∧
      (∀ σ, IsFrameEquiv Atl χ σ →
        IsChartSection Atl χ (frameToChart Atl σ) ∧
        ∀ i A, chartToFrame Atl χ (frameToChart Atl σ) i A = σ i A)) ∧
    (∀ (F : PolarField) (GL : DetGroup F) (Atl : AtlasCocycle GL),
      (∀ i j, orientChar GL (Atl.g i j) = F.one) →
      ∀ (w : Int) (i j : Atl.I),
        pseudoDensityChar GL w (Atl.g i j) = densityChar GL w (Atl.g i j)) ∧
    (∀ (F : PolarField),
      (∀ s0 s1 : F.K,
        s0 = F.mul (F.sgn F.one) s1 →
        s0 = F.mul (F.sgn (F.neg F.one)) s1 →
        s0 = F.zero ∧ s1 = F.zero) ∧
      (∀ w : Int,
        F.one = F.mul (zpow F (F.abs F.one) w) F.one ∧
        F.one = F.mul (zpow F (F.abs (F.neg F.one)) w) F.one ∧
        F.one ≠ F.zero)) := by
  sorry

end OMA.S_mo_392192
