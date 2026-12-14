import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.RingTheory.ClassGroup.Basic

namespace OMA.S_mo_258002

open scoped NumberField nonZeroDivisors

/-- The closed fundamental parallelepiped spanned by a finite family of vectors in a real
normed space. -/
def parallelepiped {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] (b : ι → E) : Set E :=
  {x | ∃ c : ι → ℝ, (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ x = ∑ i, c i • b i}

/-- The orthonormality defect of a basis `b` of a finite-dimensional real inner product space `E`
with respect to an orthonormal basis `e`: `o(b) = diam(P(b)) / (2 * |det_e(b)|^(1 / dim E))`. -/
noncomputable def basisDefect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) (b : Module.Basis ι ℝ E) : ℝ :=
  Metric.diam (parallelepiped b) / (2 * |e.toBasis.det b| ^ ((1 : ℝ) / Fintype.card ι))

/-- The orthonormality defect of a full `ℤ`-lattice `L ⊆ E`, defined as the infimum of
`basisDefect e b` over all `ℤ`-bases `b` of `L` that are `ℝ`-bases of `E`. -/
noncomputable def latticeDefect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) (L : Submodule ℤ E) : ℝ :=
  sInf {r : ℝ | ∃ b : Module.Basis ι ℝ E,
    Submodule.span ℤ (Set.range b) = L ∧ r = basisDefect e b}

/-- The Euclidean Minkowski lattice of a nonzero fractional ideal `I` of a number field `K`
inside `NumberField.mixedEmbedding.euclidean.mixedSpace K`. -/
noncomputable def idealLatticeEuc (K : Type) [Field K] [NumberField K]
    (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    Submodule ℤ (NumberField.mixedEmbedding.euclidean.mixedSpace K) :=
  Submodule.map
    ((NumberField.mixedEmbedding.euclidean.toMixed K).symm.toLinearMap.restrictScalars ℤ)
    (NumberField.mixedEmbedding.idealLattice K I)

open Classical in
/-- The minimal orthonormality defect (radius) `ρ(C)` of an ideal class `C ∈ ClassGroup (𝓞 K)`,
defined as the infimum of `o(L_I)` over all nonzero fractional ideals `I` representing `C`. -/
noncomputable def idealClassRadius (K : Type) [Field K] [NumberField K]
    (C : ClassGroup (𝓞 K)) : ℝ :=
  sInf {r : ℝ | ∃ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ,
    ClassGroup.mk (R := 𝓞 K) (K := K) I = C ∧
      r = latticeDefect (NumberField.mixedEmbedding.euclidean.stdOrthonormalBasis K)
        (idealLatticeEuc K I)}

open Classical in
/-- Minimal diameter and orthonormality defect bounds for lattices and ideal classes in number
fields (MathOverflow 258002):
1. Universal sharp lower bound `o(b) ≥ √n / 2`, homothety invariance `o(c · b) = o(b)` for
   `c > 0`, and attainment `o(e_n) = √n / 2` on the standard orthonormal basis of `ℝ^n`.
2. Sharp 2D Gauss-reduction upper bound: every full lattice `L ⊆ ℝ^2` with covolume `Δ` admits
   a `ℤ`-basis `b'` whose first vector `b' 0` attains the first minimum `λ₁(L)` and satisfies
   `o(b') ≤ √Δ / ‖b' 0‖`, whence `o(L) ≤ √Δ / m` whenever every nonzero `x ∈ L` has `m ≤ ‖x‖`.
3. General degree-`n` number field bounds: for every number field `K` of degree `n = [K : ℚ]`,
   every nonzero fractional ideal `I` satisfies the AM-GM first-minimum lower bound
   `‖x‖ ≥ (√n / |discr K|^(1 / (2n))) * covol(L_I)^(1 / n)` for all nonzero `x ∈ L_I`, and every
   ideal class `C ∈ ClassGroup (𝓞 K)` satisfies `ρ(C) ≥ √n / 2`.
4. Sharp discriminant upper bound for all quadratic number fields: whenever `[K : ℚ] = 2`, every
   ideal class `C ∈ ClassGroup (𝓞 K)` satisfies
   `√2 / 2 ≤ ρ(C) ≤ |discr K|^(1/4) / √2`. -/
theorem main :
    (∀ (n : ℕ), 0 < n →
      let e := EuclideanSpace.basisFun (Fin n) ℝ
      (∀ b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
        Real.sqrt n / 2 ≤ basisDefect e b) ∧
      (∀ (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (c : ℝ) (hc : 0 < c),
        basisDefect e (b.unitsSMul (fun _ => Units.mk0 c hc.ne')) = basisDefect e b) ∧
      basisDefect e e.toBasis = Real.sqrt n / 2) ∧
    (∀ b : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
      let e := EuclideanSpace.basisFun (Fin 2) ℝ
      let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := Submodule.span ℤ (Set.range b)
      let Δ : ℝ := |e.toBasis.det b|
      (∃ b' : Module.Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)),
        Submodule.span ℤ (Set.range b') = L ∧
        (∀ x ∈ L, x ≠ 0 → ‖b' 0‖ ≤ ‖x‖) ∧
        basisDefect e b' ≤ Real.sqrt Δ / ‖b' 0‖) ∧
      (∀ m : ℝ, 0 < m → (∀ x ∈ L, x ≠ 0 → m ≤ ‖x‖) →
        latticeDefect e L ≤ Real.sqrt Δ / m)) ∧
    (∀ (K : Type) [Field K] [NumberField K],
      let n : ℕ := Module.finrank ℚ K
      (∀ (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (x : K),
        x ∈ (I : Set K) → x ≠ 0 →
        Real.sqrt n / (|(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / (2 * n))) *
          (ZLattice.covolume (NumberField.mixedEmbedding.idealLattice K I)) ^ ((1 : ℝ) / n) ≤
          ‖(NumberField.mixedEmbedding.euclidean.toMixed K).symm
            (NumberField.mixedEmbedding K x)‖) ∧
      (∀ C : ClassGroup (𝓞 K), Real.sqrt n / 2 ≤ idealClassRadius K C)) ∧
    (∀ (K : Type) [Field K] [NumberField K],
      Module.finrank ℚ K = 2 →
      ∀ C : ClassGroup (𝓞 K),
        Real.sqrt 2 / 2 ≤ idealClassRadius K C ∧
        idealClassRadius K C ≤ |(NumberField.discr K : ℝ)| ^ ((1 : ℝ) / 4) / Real.sqrt 2) := by
  sorry

end OMA.S_mo_258002
