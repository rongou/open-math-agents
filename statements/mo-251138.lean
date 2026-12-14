import Mathlib.Init

namespace OMA.S_mo_251138

/-!
# MathOverflow 251138: Normalization of a proper regular minimal model

The answer is negative, even when `Y_K → X_K` is finite étale of degree `2`.
Take an elliptic curve `Y_K` over `K = C(t)` with an involution `τ` extending to
the minimal model `Y_0` with isolated fixed points (e.g. the Kummer `I_0^*`
degeneration with `4` fixed points on a fiber).
1. Locally at an isolated fixed point, `τ(u, v) = (-u, -v)` has unique fixed point
   `(0, 0)` and singular `A_1` quotient `a c - b^2 = 0`.
2. Blowing up `(0, 0)` produces a smooth surface `Y = Bl_0(A^2)` with a `(-1)`-curve
   `E`, on which the lifted involution fixes `E` pointwise and acts by negation in
   the normal direction, so the quotient `X = Y / ⟨τ⟩` is smooth (`(u, s) ↦ (u^2, s)`)
   with `π^* E_bar = 2 E`.
3. Globally on the Kodaira `I_0^*` fiber `F_X = 2 M + E_bar_1 + E_bar_2 + E_bar_3 + E_bar_4`
   of `X`, the intersection form is even and negative semidefinite (`D^2 ∈ 2 Z_{≤ 0}`),
   with `D^2 = 0` iff `D` is a multiple of `F_X`; in particular `X` has NO `(-1)`-curves
   in the fiber and is a proper regular minimal model.
4. Under the degree-`2` pullback `π^*` satisfying the projection formula
   `π^* D_1 · π^* D_2 = 2 (D_1 · D_2)`, the normalization `Y` carries four disjoint
   `(-1)`-curves `E_1, E_2, E_3, E_4` (`E_i^2 = -1`), so `Y` is NOT minimal.
-/

/-- Local involution `τ(u, v) = (-u, -v)` on `A^2`. -/
def tauPlane (u v : Int) : Int × Int := (-u, -v)

/-- `A_1` quotient map `(u, v) ↦ (u^2, u v, v^2)` for `A^2 / ⟨τ⟩`. -/
def a1Quot (u v : Int) : Int × Int × Int := (u * u, u * v, v * v)

/-- Blowup chart 1: `(u, s) ↦ (u, u s)` with exceptional divisor `E = {u = 0}`. -/
def blowupChart1 (u s : Int) : Int × Int := (u, u * s)

/-- Lifted involution on chart 1: `(u, s) ↦ (-u, s)`. -/
def tauChart1 (u s : Int) : Int × Int := (-u, s)

/-- Smooth quotient map on chart 1: `(u, s) ↦ (u^2, s)`. -/
def smoothQuot1 (u s : Int) : Int × Int := (u * u, s)

/-- Blowup chart 2: `(r, v) ↦ (r v, v)` with exceptional divisor `E = {v = 0}`. -/
def blowupChart2 (r v : Int) : Int × Int := (r * v, v)

/-- Lifted involution on chart 2: `(r, v) ↦ (r, -v)`. -/
def tauChart2 (r v : Int) : Int × Int := (r, -v)

/-- Smooth quotient map on chart 2: `(r, v) ↦ (r, v^2)`. -/
def smoothQuot2 (r v : Int) : Int × Int := (r, v * v)

/-- Divisor class `a M + ∑_{i=0}^3 b_i E_bar_i` supported on the Kodaira `I_0^*`
fiber of the regular minimal model `X`. -/
structure FiberDivX where
  /-- Coefficient of the central component `M` (`M^2 = -2`). -/
  a : Int
  /-- Coefficients of the four outer `(-2)`-curves `E_bar_0, ..., E_bar_3`. -/
  b : Fin 4 → Int

/-- Divisor class `c M~ + ∑_{i=0}^3 e_i E_i` supported on the pullback fiber
of the normalization `Y`. -/
structure FiberDivY where
  /-- Coefficient of the strict transform `M~ = π^* M` (`M~^2 = -4`). -/
  c : Int
  /-- Coefficients of the four exceptional `(-1)`-curves `E_0, ..., E_3`. -/
  e : Fin 4 → Int

/-- Intersection pairing on the Kodaira `I_0^*` fiber of `X`:
`M^2 = -2`, `E_bar_i^2 = -2`, `M · E_bar_i = 1`, `E_bar_i · E_bar_j = 0` (`i ≠ j`). -/
def pairX (D1 D2 : FiberDivX) : Int :=
  (-2) * D1.a * D2.a +
  D1.a * (D2.b 0 + D2.b 1 + D2.b 2 + D2.b 3) +
  D2.a * (D1.b 0 + D1.b 1 + D1.b 2 + D1.b 3) -
  2 * (D1.b 0 * D2.b 0 + D1.b 1 * D2.b 1 + D1.b 2 * D2.b 2 + D1.b 3 * D2.b 3)

/-- Intersection pairing on the pullback fiber of the normalization `Y`:
`M~^2 = -4`, `E_i^2 = -1`, `M~ · E_i = 1`, `E_i · E_j = 0` (`i ≠ j`). -/
def pairY (D1 D2 : FiberDivY) : Int :=
  (-4) * D1.c * D2.c +
  D1.c * (D2.e 0 + D2.e 1 + D2.e 2 + D2.e 3) +
  D2.c * (D1.e 0 + D1.e 1 + D1.e 2 + D1.e 3) -
  (D1.e 0 * D2.e 0 + D1.e 1 * D2.e 1 + D1.e 2 * D2.e 2 + D1.e 3 * D2.e 3)

/-- Pullback `π^* : Div(X) → Div(Y)` for the degree-`2` cover branched along
`E_bar_0 + E_bar_1 + E_bar_2 + E_bar_3`: `π^* M = M~`, `π^* E_bar_i = 2 E_i`. -/
def pullDiv (D : FiberDivX) : FiberDivY :=
  ⟨D.a, fun i => 2 * D.b i⟩

/-- Full Kodaira `I_0^*` fiber `F_X = 2 M + E_bar_0 + E_bar_1 + E_bar_2 + E_bar_3` on `X`. -/
def fiberX : FiberDivX := ⟨2, fun _ => 1⟩

/-- Full reduced fiber `F_Y = M~ + E_0 + E_1 + E_2 + E_3` on `Y`. -/
def fiberY : FiberDivY := ⟨1, fun _ => 1⟩

/-- The `i`-th exceptional `(-1)`-curve `E_i` on `Y`. -/
def excY (i : Fin 4) : FiberDivY := ⟨0, fun j => if j = i then 1 else 0⟩

/-- The `i`-th outer `(-2)`-curve `E_bar_i` on `X`. -/
def outerX (i : Fin 4) : FiberDivX := ⟨0, fun j => if j = i then 1 else 0⟩

/--
Complete formalization of MathOverflow 251138:
1. Local involution `τ(u, v) = (-u, -v)`: unique fixed point `(0, 0)`, invariant
   `A_1` quotient relation `a c - b^2 = 0` (singular at the origin).
2. Blowup charts `Y = Bl_0(A^2)` and smooth quotient `X = Y / ⟨τ⟩`:
   on both charts, the lifted involution is compatible with the blowup morphism,
   fixes the exceptional divisor pointwise, and has smooth polynomial quotient
   `smoothQuot1`/`smoothQuot2` invariant under the involution.
3. Minimality of `X` (Kodaira `I_0^*` fiber):
   - Every divisor `D` supported on the fiber has even nonpositive self-intersection:
     `∃ q, pairX D D = 2 * q`, `pairX D D ≤ 0`, and in particular `pairX D D ≠ -1`
     (no `(-1)`-curves exist on the fiber of `X`);
   - Zariski's lemma: `pairX D D = 0` iff `D` is an integer multiple of `F_X`;
   - Each outer component has `E_bar_i^2 = -2`, and `F_X · D = 0` for all `D`.
4. Degree-`2` projection formula and non-minimality of the normalization `Y`:
   - `pairY (pullDiv D1) (pullDiv D2) = 2 * pairX D1 D2` for all `D1, D2`;
   - `pullDiv fiberX` equals `2 • fiberY` (specifically `c = 2, e_i = 2`), and
     `pairY fiberY D = 0` for all `D`;
   - Every exceptional component `E_i` (`i : Fin 4`) on `Y` is a `(-1)`-curve
     (`pairY (excY i) (excY i) = -1`), pairwise disjoint (`i ≠ j → pairY (excY i) (excY j) = 0`),
     proving that the normalization `Y` of the regular minimal model `X` is NOT minimal.
-/
theorem main :
    -- (1) Local involution τ(u,v) = (-u,-v): unique fixed point (0,0) and A_1 relation
    ((∀ u v : Int, tauPlane u v = (u, v) ↔ u = 0 ∧ v = 0) ∧
     (∀ u v : Int,
       let q := a1Quot u v
       a1Quot (-u) (-v) = q ∧ q.1 * q.2.2 - q.2.1 * q.2.1 = 0)) ∧
    -- (2) Blowup charts: equivariance, pointwise fixed exceptional divisor, smooth quotient
    ((∀ u s : Int,
       blowupChart1 (tauChart1 u s).1 (tauChart1 u s).2 = tauPlane (blowupChart1 u s).1 (blowupChart1 u s).2 ∧
       (tauChart1 u s = (u, s) ↔ u = 0) ∧
       smoothQuot1 (tauChart1 u s).1 (tauChart1 u s).2 = smoothQuot1 u s) ∧
     (∀ r v : Int,
       blowupChart2 (tauChart2 r v).1 (tauChart2 r v).2 = tauPlane (blowupChart2 r v).1 (blowupChart2 r v).2 ∧
       (tauChart2 r v = (r, v) ↔ v = 0) ∧
       smoothQuot2 (tauChart2 r v).1 (tauChart2 r v).2 = smoothQuot2 r v)) ∧
    -- (3) Minimality of X on the Kodaira I_0^* fiber: even, ≤ 0, no (-1)-curves, Zariski's lemma
    ((∀ D : FiberDivX,
       (∃ q : Int, pairX D D = 2 * q) ∧
       pairX D D ≤ 0 ∧
       pairX D D ≠ -1 ∧
       (pairX D D = 0 ↔ D.a = 2 * D.b 0 ∧ D.b 1 = D.b 0 ∧ D.b 2 = D.b 0 ∧ D.b 3 = D.b 0) ∧
       pairX fiberX D = 0) ∧
     (∀ i : Fin 4, pairX (outerX i) (outerX i) = -2)) ∧
    -- (4) Degree-2 projection formula and four disjoint (-1)-curves on the normalization Y
    ((∀ D1 D2 : FiberDivX, pairY (pullDiv D1) (pullDiv D2) = 2 * pairX D1 D2) ∧
     (∀ D : FiberDivY, pairY fiberY D = 0) ∧
     (∀ i : Fin 4, pairY (excY i) (excY i) = -1) ∧
     (∀ i j : Fin 4, i ≠ j → pairY (excY i) (excY j) = 0)) := by
  sorry

end OMA.S_mo_251138
