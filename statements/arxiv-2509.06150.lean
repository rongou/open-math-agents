import Mathlib

/-!
# Question 8.10(ii) of arXiv:2509.06150 (Newton diagram subdiagram and isolated singularities)

Source: https://arxiv.org/abs/2509.06150 (Baldur Sigurdsson, On the Jacobian polygon and
Lojasiewicz exponent of isolated complex hypersurface singularities, Section 7.2,
Definition 8.3, Theorem 8.4, and Question 8.10(ii)).

In Section 7.2, for a nonzero convergent power series germ `f` in `C{z_0, ..., z_n}` vanishing
at `0`, the Newton polyhedron `Gamma_+(f)` is the convex closure of the union of positive
orthants `alpha + R_{>= 0}^{n+1}` over `alpha in supp(f)`. For each weight vector
`v in (0, +infty]^{n+1}`, let `wedge_f(v) = inf_{u in Gamma_+(f)} sum_i v_i u_i`, and let
`K_f(v) = {u in Gamma_+(f) | v(u) = wedge_f(v)}` when `wedge_f(v) < +infty` (and empty
otherwise). The Newton diagram `Gamma(f)` is the union of all compact faces `K_f(v)` over
`v in (0, +infty]^{n+1}`, and `Gamma_-(f)` is the union of line segments joining `0` to
points of `Gamma(f)`. A germ `f` is Newton nondegenerate if for every compact face `K_f(v)`
the face polynomial `f_v` has no critical point in `(C*)^{n+1}`.

Definition 8.3 defines the Newton number of a measurable set `S subset R^{n+1}` as
`nu(S) = sum_{J subset {0, ..., n}} (-1)^{n+1-|J|} |J|! Vol_{|J|}(S cap R^J)`.

Question 8.10(ii) asks: assuming `f` in `C{z_0, ..., z_n}` is a Newton nondegenerate isolated
singularity at `0` (in the setting of Theorem 8.4, where `n` is even or `f` does not have a
Morse point at `0`), and `f'` in `C{z_0, ..., z_n}` is nonzero, vanishes at `0`, is Newton
nondegenerate, satisfies `Gamma(f') subset Gamma(f)`, and has the same Newton number
`nu(Gamma_-(f)) = nu(Gamma_-(f'))`, must `f'` also have an isolated singularity at `0`?
-/

namespace OMA.S_arxiv_2509_06150

open scoped BigOperators Classical
open MeasureTheory

/-- A convergent power series germ in `n + 1` complex variables around `0`. -/
structure ConvPowerSeries (n : ℕ) where
  coeff : (Fin (n + 1) → ℕ) → ℂ
  fn : (Fin (n + 1) → ℂ) → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  hasSum_on : ∀ z : Fin (n + 1) → ℂ, (∀ i, ‖z i‖ < radius) →
    HasSum (fun α : Fin (n + 1) → ℕ => coeff α * ∏ i, z i ^ α i) (fn z)

/-- The support of a convergent power series: multi-indices with nonzero coefficient. -/
def supp {n : ℕ} (f : ConvPowerSeries n) : Set (Fin (n + 1) → ℕ) :=
  { α | f.coeff α ≠ 0 }

/-- The Newton polyhedron `Gamma_+(f)` in `R^{n+1}`: convex closure of the union of positive
orthants translated by elements of `supp f`. -/
def newtonPolyhedron {n : ℕ} (f : ConvPowerSeries n) : Set (Fin (n + 1) → ℝ) :=
  closure (convexHull ℝ (⋃ α ∈ supp f, { u : Fin (n + 1) → ℝ | ∀ i, (α i : ℝ) ≤ u i }))

/-- Evaluation of an extended nonnegative weight vector `v in [0, infty]^{n+1}` on `u in R^{n+1}`. -/
noncomputable def evalWeight {n : ℕ} (v : Fin (n + 1) → ENNReal) (u : Fin (n + 1) → ℝ) : ENNReal :=
  ∑ i, v i * ENNReal.ofReal (u i)

/-- The minimum value `wedge_f(v) = inf_{u in Gamma_+(f)} v(u)`. -/
noncomputable def weightInf {n : ℕ} (f : ConvPowerSeries n) (v : Fin (n + 1) → ENNReal) : ENNReal :=
  ⨅ u ∈ newtonPolyhedron f, evalWeight v u

/-- The face `K_f(v)` determined by a weight vector `v` with strictly positive entries in
`(0, +infty]`. -/
def compactFace {n : ℕ} (f : ConvPowerSeries n) (v : Fin (n + 1) → ENNReal) :
    Set (Fin (n + 1) → ℝ) :=
  { u ∈ newtonPolyhedron f | weightInf f v ≠ ⊤ ∧ evalWeight v u = weightInf f v }

/-- The Newton diagram `Gamma(f)`: union of all compact faces `K_f(v)` for `v in (0, +infty]^{n+1}`. -/
def newtonDiagram {n : ℕ} (f : ConvPowerSeries n) : Set (Fin (n + 1) → ℝ) :=
  ⋃ (v : Fin (n + 1) → ENNReal) (_ : ∀ i, 0 < v i), compactFace f v

/-- The region `Gamma_-(f)` below the Newton diagram: union of segments from `0` to `Gamma(f)`. -/
def underDiagram {n : ℕ} (f : ConvPowerSeries n) : Set (Fin (n + 1) → ℝ) :=
  { x : Fin (n + 1) → ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ u ∈ newtonDiagram f, x = t • u }

/-- The `i`-th partial derivative of the face polynomial `f_v` evaluated at `z`. -/
noncomputable def facePartial {n : ℕ} (f : ConvPowerSeries n) (v : Fin (n + 1) → ENNReal)
    (i : Fin (n + 1)) (z : Fin (n + 1) → ℂ) : ℂ :=
  ∑' α : Fin (n + 1) → ℕ,
    if (fun j => (α j : ℝ)) ∈ compactFace f v then
      f.coeff α * (α i : ℂ) * (∏ j, z j ^ (if j = i then α j - 1 else α j))
    else 0

/-- Kouchnirenko Newton nondegeneracy: on every nonempty compact face `K_f(v)`, the face
polynomial `f_v` has no critical point in `(C*)^{n+1}`. -/
def IsNewtonNondegenerate {n : ℕ} (f : ConvPowerSeries n) : Prop :=
  ∀ (v : Fin (n + 1) → ENNReal), (∀ i, 0 < v i) → (compactFace f v).Nonempty →
    ∀ z : Fin (n + 1) → ℂ, (∀ i, z i ≠ 0) → ∃ i, facePartial f v i z ≠ 0

/-- Coordinate subspace embedding `R^J -> R^{n+1}`. -/
def coordEmbed {n : ℕ} (J : Finset (Fin (n + 1))) (y : J → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if h : i ∈ J then y ⟨i, h⟩ else 0

/-- The Newton number `nu(S)` from Definition 8.3(i). -/
noncomputable def newtonNumber {n : ℕ} (S : Set (Fin (n + 1) → ℝ)) : ℝ :=
  ∑ J : Finset (Fin (n + 1)),
    (-1 : ℝ) ^ (n + 1 - J.card) * (J.card.factorial : ℝ) *
      (volume (coordEmbed J ⁻¹' S)).toReal

/-- `f` has an isolated singularity (critical point) at `0`: `f(0) = 0`, `Df(0) = 0`, and `0` is
isolated among critical points of `f`. -/
def HasIsolatedSingularityAtZero {n : ℕ} (f : ConvPowerSeries n) : Prop :=
  f.fn 0 = 0 ∧ fderiv ℂ f.fn 0 = 0 ∧
    ∃ r > 0, ∀ z : Fin (n + 1) → ℂ, (∀ i, ‖z i‖ < r) → z ≠ 0 → fderiv ℂ f.fn z ≠ 0

/-- `f` has a Morse critical point at `0`: its quadratic part is nondegenerate. -/
def IsMorseAtZero {n : ℕ} (f : ConvPowerSeries n) : Prop :=
  let H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := fun i j =>
    if i = j then
      2 * f.coeff (Pi.single i 2)
    else
      f.coeff (Pi.single i 1 + Pi.single j 1)
  H.det ≠ 0

/--
Question 8.10(ii) of Baldur Sigurdsson, *On the Jacobian polygon and Lojasiewicz exponent
of isolated complex hypersurface singularities* (https://arxiv.org/abs/2509.06150).

If `f` is a Newton nondegenerate isolated singularity at `0` (with `n` even or `f` non-Morse
at `0`), and `f'` is a nonzero convergent power series vanishing at `0` that is Newton
nondegenerate with `Gamma(f') subset Gamma(f)` and `nu(Gamma_-(f)) = nu(Gamma_-(f'))`,
then `f'` has an isolated singularity at `0`.
-/
theorem main :
    ∀ (n : ℕ) (f f' : ConvPowerSeries n),
      (Even n ∨ ¬ IsMorseAtZero f) →
      (supp f).Nonempty →
      IsNewtonNondegenerate f →
      HasIsolatedSingularityAtZero f →
      (supp f').Nonempty →
      f'.fn 0 = 0 →
      IsNewtonNondegenerate f' →
      newtonDiagram f' ⊆ newtonDiagram f →
      newtonNumber (underDiagram f) = newtonNumber (underDiagram f') →
      HasIsolatedSingularityAtZero f' := by
  sorry

end OMA.S_arxiv_2509_06150
