import Mathlib.Init

/-!
# Blow-up of a singular variety along a smooth center need not be l.c.i. (MathOverflow 336160)

Consider a morphism `f : X → Y` of projective varieties with `X` smooth, `Z ⊂ Y` a smooth
closed subvariety, `f` an isomorphism over `Y \ Z`, and `f⁻¹(Z) → Z` a `ℙ^n`-bundle.
Does it follow that `f` is a local complete intersection (l.c.i.) morphism?

The answer is **no**, and the proposed proof fails at two levels:
1. Locally around `y ∈ Z`, `f` is only a `ℙ^n`-bundle over the closed subvariety `Z`, not
   over an open neighborhood `U ⊂ Y` of `y`: over `U \ Z` the fibers are singletons, so
   `f⁻¹(U) ≇ U × ℙ^n`.
2. More fundamentally, if `X` is smooth and `f : X → Y` factors locally as a regular
   embedding `U ↪ W` followed by a smooth morphism `W → Y`, then regularity ascends along
   the regular sequence to `W` and descends along the smooth morphism to `Y`, forcing `Y`
   to be smooth along `f(X)`.

We exhibit the explicit counterexample `f : Bl_0 Y → Y` where `Y = {x z - y² = 0} ⊂ 𝔸³_ℚ`
is the quadric cone (with smooth center `Z = {0}`):
- `X = Bl_0 Y` is covered by two smooth affine charts `U_0 = 𝔸²_{(u,s)}` and
  `U_1 = 𝔸²_{(r,w)}` with morphisms `f_0(u, s) = (u, u s, u s²)` and
  `f_1(r, w) = (r² w, r w, w)`, glued along `s ≠ 0 ↔ r ≠ 0` by `r = s⁻¹, w = u s²`.
- `f` is an isomorphism over `Y \ {0}` (unique preimage on the corresponding chart) and
  has fiber `ℙ¹` over `Z = {0}` (`u = 0` in `U_0` glued to `w = 0` in `U_1`).
- The Zariski tangent space `T_0 Y = ker(∇(x z - y²)|_0)` is all of `ℚ³`, which cannot be
  spanned by any `2` vectors (`edim O_{Y,0} = 3 > 2 = dim O_{Y,0}`), whereas `Y \ {0}` is
  smooth; hence `Y` is singular at `0` and `f` cannot be an l.c.i. morphism.
-/

namespace OMA.S_mo_336160

/-- Defining equation `x z = y²` of the quadric cone `Y ⊂ 𝔸³_ℚ`. -/
def onCone (p : Rat × Rat × Rat) : Prop :=
  p.1 * p.2.2 = p.2.1 * p.2.1

/-- First affine chart `f_0 : 𝔸²_{(u,s)} → Y` of the blow-up `X = Bl_0 Y`. -/
def chart0 (u s : Rat) : Rat × Rat × Rat :=
  (u, u * s, u * s * s)

/-- Second affine chart `f_1 : 𝔸²_{(r,w)} → Y` of the blow-up `X = Bl_0 Y`. -/
def chart1 (r w : Rat) : Rat × Rat × Rat :=
  (r * r * w, r * w, w)

/-- Transition map `U_0 ∩ {s ≠ 0} → U_1 ∩ {r ≠ 0}` on `Bl_0 Y`. -/
def glue01 (u s : Rat) : Rat × Rat :=
  (s⁻¹, u * s * s)

/-- Inverse transition map `U_1 ∩ {r ≠ 0} → U_0 ∩ {s ≠ 0}` on `Bl_0 Y`. -/
def glue10 (r w : Rat) : Rat × Rat :=
  (r * r * w, r⁻¹)

/-- Gradient `∇(x z - y²) = (z, -2 y, x)` of the defining equation of `Y`. -/
def coneGrad (p : Rat × Rat × Rat) : Rat × Rat × Rat :=
  (p.2.2, -(2 * p.2.1), p.1)

/-- Zariski tangent space condition `d(x z - y²)_p(v) = 0`. -/
def isTangent (p v : Rat × Rat × Rat) : Prop :=
  (coneGrad p).1 * v.1 + (coneGrad p).2.1 * v.2.1 + (coneGrad p).2.2 * v.2.2 = 0

/-- Complete refutation of the l.c.i. claim via the explicit quadric-cone resolution
`f : Bl_0 Y → Y` and the embedding-dimension obstruction:
1. Both smooth affine charts `chart0`, `chart1` land on the quadric cone `Y` and glue
   compatibly via mutual inverses `glue01`, `glue10`.
2. Over `Y \ {0}`, every point has a unique preimage on the appropriate chart; over the
   smooth center `Z = {0}`, the fiber is `ℙ¹` (`u = 0` glued to `w = 0`). In particular,
   the fiber over `0` is non-singleton while fibers over `(t, 0, 0)` (`t ≠ 0`) are
   singletons, refuting local triviality `f⁻¹(U) ≅ U × ℙ¹`.
3. Every vector in `ℚ³` is tangent to `Y` at `0`, no two vectors span `ℚ³` (so
   `edim O_{Y,0} = 3 > 2 = dim O_{Y,0}`), while at every `p ∈ Y \ {0}` the gradient is
   nonzero and a non-tangent vector exists.
4. Any factorization of a smooth local ring `(dim = d_X, edim = d_X)` through a regular
   sequence of length `r` and a smooth morphism of relative dimension `d_f` forces
   `edim_Y ≤ dim_Y`, ruling out an l.c.i. factorization at the singular vertex `0`. -/
theorem main :
    -- Part 1: Smooth blow-up charts and transition compatibility
    ((∀ u s : Rat, onCone (chart0 u s)) ∧
     (∀ r w : Rat, onCone (chart1 r w)) ∧
     (∀ u s : Rat, s ≠ 0 →
       glue10 (glue01 u s).1 (glue01 u s).2 = (u, s) ∧
       chart1 (glue01 u s).1 (glue01 u s).2 = chart0 u s) ∧
     (∀ r w : Rat, r ≠ 0 →
       glue01 (glue10 r w).1 (glue10 r w).2 = (r, w) ∧
       chart0 (glue10 r w).1 (glue10 r w).2 = chart1 r w)) ∧
    -- Part 2: Isomorphism away from {0}, ℙ¹-fiber over {0}, and non-triviality near 0
    ((∀ p : Rat × Rat × Rat, onCone p → p ≠ (0, 0, 0) →
       (p.1 ≠ 0 ∧ ∀ u s : Rat, chart0 u s = p ↔ u = p.1 ∧ s = p.2.1 / p.1) ∨
       (p.2.2 ≠ 0 ∧ ∀ r w : Rat, chart1 r w = p ↔ r = p.2.1 / p.2.2 ∧ w = p.2.2)) ∧
     (∀ u s : Rat, chart0 u s = (0, 0, 0) ↔ u = 0) ∧
     (∀ r w : Rat, chart1 r w = (0, 0, 0) ↔ w = 0) ∧
     (chart0 0 0 = (0, 0, 0) ∧ chart0 0 1 = (0, 0, 0) ∧
       ∀ t : Rat, t ≠ 0 → ∀ u s : Rat, chart0 u s = (t, 0, 0) → u = t ∧ s = 0)) ∧
    -- Part 3: Singularity of Y at 0 (T_0 Y = ℚ³ not spanned by 2 vectors) vs smoothness on Y \ {0}
    ((∀ v : Rat × Rat × Rat, isTangent (0, 0, 0) v) ∧
     (∀ v1 v2 : Rat × Rat × Rat, ∃ w : Rat × Rat × Rat,
       ∀ c1 c2 : Rat,
         (c1 * v1.1 + c2 * v2.1,
          c1 * v1.2.1 + c2 * v2.2.1,
          c1 * v1.2.2 + c2 * v2.2.2) ≠ w) ∧
     (∀ p : Rat × Rat × Rat, onCone p → p ≠ (0, 0, 0) →
       ∃ v : Rat × Rat × Rat, ¬ isTangent p v)) ∧
    -- Part 4: Regular-sequence & smooth-factorization embedding-dimension obstruction
    (∀ dX r df dimW edimW dimY edimY : Nat,
      dimW = dX + r →
      edimW ≤ dX + r →
      dimW = dimY + df →
      edimW = edimY + df →
      edimY ≤ dimY) := by
  sorry

end OMA.S_mo_336160
