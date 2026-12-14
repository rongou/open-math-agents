import Mathlib.Tactic.Ring

namespace OMA.S_mo_327313

/-!
# Injectivity of Simple Closed Curves under Geometric Intersection Number (`mo-327313`)

On a closed orientable surface `Σ_g` of genus `g ≥ 2`, a pants decomposition `P` cuts
`Σ_g` into `2g - 2` pairs of pants along `3g - 3` disjoint essential simple closed
curves `γ_0, ..., γ_{3g-4}`. In Fathi–Laudenbach–Poénaru (Exposé Six & Appendix C),
Dehn–Thurston coordinates `(m_k, t_k) ∈ ℕ × ℤ` parameterize multicurves (including all
free homotopy classes of essential simple closed curves) subject to pants parity and
nonnegative twist on parallel components.

Choosing two dual curves `α_k` and `β_k = T_{γ_k}(α_k)` for each pants curve `γ_k`
yields a finite test family `K` of `3(3g - 3) = 9g - 9` curves. The geometric
intersection map `x ↦ (i(x, c))_{c ∈ K}` is injective, satisfies Dehn-twist
equivariance `i(x, β_k) = i(T_{γ_k}⁻¹(x), α_k)`, and strictly improves on the
non-injective `3g - 3` and `6g - 6` subfamilies.
-/

/-- A topological-combinatorial pants decomposition of a closed orientable surface of
genus `g`: `2g - 2` pairs of pants glued along `3g - 3` pants curves, where each pair
of pants has 3 boundary cuff-slots and each pants curve glues exactly 2 distinct
cuff-slots. -/
structure PantsDecomp (g : ℕ) where
  cuff : Fin (2 * g - 2) → Fin 3 → Fin (3 * g - 3)
  adj : Fin (3 * g - 3) → (Fin (2 * g - 2) × Fin 3) × (Fin (2 * g - 2) × Fin 3)
  adj_ne : ∀ k, (adj k).1 ≠ (adj k).2
  adj_cuff_fst : ∀ k, cuff (adj k).1.1 (adj k).1.2 = k
  adj_cuff_snd : ∀ k, cuff (adj k).2.1 (adj k).2.2 = k
  cuff_mem_adj : ∀ p i, (p, i) = (adj (cuff p i)).1 ∨ (p, i) = (adj (cuff p i)).2

/-- Admissible Dehn–Thurston coordinates `(m, t)` relative to a pants decomposition `P`:
`m k` is the geometric intersection number with the `k`-th pants curve `γ_k`, and `t k`
is the signed twist parameter along `γ_k`, satisfying twist nonnegativity on parallel
components (`m k = 0 → 0 ≤ t k`) and the pants parity condition on every pair of pants. -/
structure DTCurve {g : ℕ} (P : PantsDecomp g) where
  m : Fin (3 * g - 3) → ℕ
  t : Fin (3 * g - 3) → ℤ
  twist_nonneg : ∀ k, m k = 0 → 0 ≤ t k
  pants_even : ∀ p : Fin (2 * g - 2),
    Even (m (P.cuff p 0) + m (P.cuff p 1) + m (P.cuff p 2))

/-- The two cuff indices of a pair of pants other than `i : Fin 3`. -/
def otherCuffs (i : Fin 3) : Fin 3 × Fin 3 :=
  match i.1 with
  | 0 => (⟨1, by decide⟩, ⟨2, by decide⟩)
  | 1 => (⟨0, by decide⟩, ⟨2, by decide⟩)
  | _ => (⟨0, by decide⟩, ⟨1, by decide⟩)

/-- The unique third cuff index of a pair of pants other than two distinct indices `i, j`. -/
def thirdCuff (i j : Fin 3) : Fin 3 :=
  ⟨(3 - i.1 - j.1) % 3, by omega⟩

/-- Number of arcs in a pair of pants with boundary weights `(a, b, m)` connecting the
first two cuffs `A` and `B`, which cross the returning seam from the third cuff to itself. -/
def pantsArcAB (a b m : ℕ) : ℕ :=
  min (min a b) ((a + b - m) / 2)

/-- Number of returning arcs at the boundary of a 1-holed torus `T_{1,1}` with boundary
weight `c` and interior pants-curve weight `m`, crossing the dual curve `α`. -/
def torusReturnArcs (c m : ℕ) : ℕ :=
  c / 2 - m

/-- Minimal intersection number `i(γ_k, α_k) ∈ {1, 2}` of a pants curve `γ_k` with its
dual curve `α_k`: `1` when `γ_k` lies inside a 1-holed torus (`p₁ = p₂`), and `2` when
`γ_k` separates two distinct pairs of pants (`p₁ ≠ p₂`, forming a 4-holed sphere). -/
def dualCoeff {g : ℕ} (P : PantsDecomp g) (k : Fin (3 * g - 3)) : ℕ :=
  if (P.adj k).1.1 = (P.adj k).2.1 then 1 else 2

/-- Boundary-arc contribution `R_k(m)` to `i(x, α_k)` and `i(x, β_k)`, depending solely
on the pants-curve intersection numbers `m`. -/
def returnOffset {g : ℕ} (P : PantsDecomp g) (m : Fin (3 * g - 3) → ℕ)
    (k : Fin (3 * g - 3)) : ℕ :=
  let s₁ := (P.adj k).1
  let s₂ := (P.adj k).2
  if s₁.1 = s₂.1 then
    torusReturnArcs (m (P.cuff s₁.1 (thirdCuff s₁.2 s₂.2))) (m k)
  else
    let (a₁, b₁) := otherCuffs s₁.2
    let (a₂, b₂) := otherCuffs s₂.2
    pantsArcAB (m (P.cuff s₁.1 a₁)) (m (P.cuff s₁.1 b₁)) (m k) +
      pantsArcAB (m (P.cuff s₂.1 a₂)) (m (P.cuff s₂.1 b₂)) (m k)

/-- Right Dehn twist `T_{γ_k}` acting on Dehn–Thurston coordinates: leaves all `m`
unchanged and shifts `t k ↦ t k + m k`. -/
def dehnTwist {g : ℕ} (P : PantsDecomp g) (k : Fin (3 * g - 3)) (x : DTCurve P) :
    DTCurve P where
  m := x.m
  t := fun j => if j = k then x.t j + (x.m j : ℤ) else x.t j
  twist_nonneg := fun j hj => by
    by_cases hjk : j = k
    · subst hjk
      simpa [hj] using x.twist_nonneg j hj
    · simpa [hjk] using x.twist_nonneg j hj
  pants_even := x.pants_even

/-- Left (inverse) Dehn twist `T_{γ_k}⁻¹` acting on Dehn–Thurston coordinates: leaves
all `m` unchanged and shifts `t k ↦ t k - m k`. -/
def dehnTwistInv {g : ℕ} (P : PantsDecomp g) (k : Fin (3 * g - 3)) (x : DTCurve P) :
    DTCurve P where
  m := x.m
  t := fun j => if j = k then x.t j - (x.m j : ℤ) else x.t j
  twist_nonneg := fun j hj => by
    by_cases hjk : j = k
    · subst hjk
      simpa [hj] using x.twist_nonneg j hj
    · simpa [hjk] using x.twist_nonneg j hj
  pants_even := x.pants_even

/-- The geometric intersection number of a Dehn–Thurston curve `x` with the `idx`-th curve
in the finite test family `K` of cardinality `9g - 9`: for `k = idx / 3 < 3g - 3`,
- `idx % 3 = 0` tests the pants curve `γ_k`,
- `idx % 3 = 1` tests the dual curve `α_k`,
- `idx % 3 = 2` tests the twisted dual curve `β_k = T_{γ_k}(α_k)`. -/
def dtIntersect {g : ℕ} (P : PantsDecomp g) (x : DTCurve P) (idx : Fin (9 * g - 9)) : ℕ :=
  let k : Fin (3 * g - 3) := ⟨idx.1 / 3, by omega⟩
  match idx.1 % 3 with
  | 0 => x.m k
  | 1 => dualCoeff P k * (x.t k).natAbs + returnOffset P x.m k
  | _ => dualCoeff P k * (x.t k - (x.m k : ℤ)).natAbs + returnOffset P x.m k

/-- Main theorem for `mo-327313`:
1. Every closed orientable surface of genus `g ≥ 2` admits a pants decomposition `P`
   with `2g - 2` pairs of pants and `3g - 3` pants curves.
2. For every `g ≥ 2` and every pants decomposition `P`, the geometric intersection map
   `dtIntersect P : DTCurve P → (Fin (9 * g - 9) → ℕ)` against the `9g - 9` curves
   `{γ_k, α_k, β_k}` is injective.
3. Exact Dehn-twist equivariance: `i(x, β_k) = i(T_{γ_k}⁻¹(x), α_k)` for all `x` and `k`,
   and `T_{γ_k}` preserves all `3g - 3` pants-curve intersections.
4. Sharpness: neither the `3g - 3` pants curves `{γ_k}` alone nor the `6g - 6` untwisted
   curves `{γ_k, α_k}` yield an injective intersection map on `DTCurve P`. -/
theorem main :
    (∀ g : ℕ, 2 ≤ g → Nonempty (PantsDecomp g)) ∧
    (∀ (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g),
      Function.Injective (fun x : DTCurve P => fun idx : Fin (9 * g - 9) =>
        dtIntersect P x idx)) ∧
    (∀ (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g) (x : DTCurve P) (k : Fin (3 * g - 3)),
      dtIntersect P x ⟨3 * k.1 + 2, by omega⟩ =
        dtIntersect P (dehnTwistInv P k x) ⟨3 * k.1 + 1, by omega⟩ ∧
      ∀ j : Fin (3 * g - 3),
        dtIntersect P (dehnTwist P k x) ⟨3 * j.1, by omega⟩ =
          dtIntersect P x ⟨3 * j.1, by omega⟩) ∧
    (∀ (g : ℕ) (_hg : 2 ≤ g) (P : PantsDecomp g),
      ¬ Function.Injective (fun x : DTCurve P => fun k : Fin (3 * g - 3) =>
          dtIntersect P x ⟨3 * k.1, by omega⟩) ∧
      ¬ Function.Injective (fun x : DTCurve P => fun idx : Fin (6 * g - 6) =>
          dtIntersect P x ⟨3 * (idx.1 / 2) + idx.1 % 2, by omega⟩)) := by
  sorry

end OMA.S_mo_327313
