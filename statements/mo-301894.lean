import Mathlib

namespace OMA.S_mo_301894

open Set
open scoped Topology ContDiff

abbrev Model (n : ℕ) := Fin n → ℂ

def unitDisc : Set ℂ := Metric.ball 0 1

def changeDomain {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : OpenPartialHomeomorph X Y)
    (f : OpenPartialHomeomorph X Z) : Set Y :=
  e.target ∩ e.symm ⁻¹' f.source

structure SmoothAtlas (n : ℕ) (M : Type*) [TopologicalSpace M] where
  chart : M → OpenPartialHomeomorph M (Model n)
  covers : ∀ x, x ∈ (chart x).source
  smoothChange : ∀ i j, ContDiffOn ℝ ∞ (chart j ∘ (chart i).symm)
    (changeDomain (chart i) (chart j))

noncomputable def productChart {n : ℕ} {M : Type*} [TopologicalSpace M]
    (A : SmoothAtlas n M) (i : M) : OpenPartialHomeomorph (ℂ × M) (ℂ × Model n) :=
  (OpenPartialHomeomorph.refl ℂ).prod (A.chart i)

/-- Adapted holomorphic charts on the smoothly marked family over the disc. -/
structure AnalyticFamily {n : ℕ} {M : Type*} [TopologicalSpace M] (A : SmoothAtlas n M) where
  chart : ℂ × M → OpenPartialHomeomorph (ℂ × M) (ℂ × Model n)
  covers : ∀ p, p.1 ∈ unitDisc → p ∈ (chart p).source
  overDisc : ∀ i p, p ∈ (chart i).source → p.1 ∈ unitDisc
  overBase : ∀ i p, p ∈ (chart i).source → (chart i p).1 = p.1
  holomorphicChange : ∀ i j, ContDiffOn ℂ ∞ (chart j ∘ (chart i).symm)
    (changeDomain (chart i) (chart j))
  smoothFromProduct : ∀ i j, ContDiffOn ℝ ∞ (chart j ∘ (productChart A i).symm)
    (changeDomain (productChart A i) (chart j))
  smoothToProduct : ∀ i j, ContDiffOn ℝ ∞ (productChart A i ∘ (chart j).symm)
    (changeDomain (chart j) (productChart A i))

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

def chartDomain (A : SmoothAtlas n M) (U : Set M) (i : M) : Set (Model n) :=
  (A.chart i).target ∩ (A.chart i).symm ⁻¹' U

/-- Smooth real differential forms, specified by their compatible chart coefficients. -/
structure Form (A : SmoothAtlas n M) (U : Set M) (k : ℕ) where
  coeff : M → Model n → ContinuousAlternatingMap ℝ (Model n) ℝ (Fin k)
  smooth : ∀ i, ContDiffOn ℝ ∞ (coeff i) (chartDomain A U i)
  compatible : ∀ i j z, z ∈ chartDomain A U i →
    z ∈ changeDomain (A.chart i) (A.chart j) →
    coeff i z =
      (coeff j (A.chart j ((A.chart i).symm z))).compContinuousLinearMap
        (fderiv ℝ (A.chart j ∘ (A.chart i).symm) z)

def IsKahler {A : SmoothAtlas n M} (F : AnalyticFamily A) (t : ℂ)
    (ω₀ : Form A univ 2) : Prop :=
  (∀ i z, z ∈ (A.chart i).target → extDeriv (ω₀.coeff i) z = 0) ∧
  ∀ p i z, (t, z) ∈ (F.chart p).target →
    ((F.chart p).symm (t, z)).2 ∈ (A.chart i).source →
    let g : Model n → Model n := fun w ↦ A.chart i ((F.chart p).symm (t, w)).2
    let β := (ω₀.coeff i (g z)).compContinuousLinearMap (fderiv ℝ g z)
    (∀ v : Fin 2 → Model n, β (fun j ↦ Complex.I • v j) = β v) ∧
      (∀ v : Model n, v ≠ 0 → 0 < β ![v, Complex.I • v])

/-- The local primitive and integral Čech cocycle description of an integral class. -/
def IsIntegral {A : SmoothAtlas n M} (ω₀ : Form A univ 2) : Prop :=
  ∃ (U : M → Set M) (α : ∀ i, Form A (U i) 1) (g : M → M → M → ℝ),
    (∀ i, IsOpen (U i) ∧ i ∈ U i) ∧
    (∀ i a z, z ∈ chartDomain A (U i) a → extDeriv ((α i).coeff a) z = ω₀.coeff a z) ∧
    (∀ i j a, ContDiffOn ℝ ∞ (g i j ∘ (A.chart a).symm)
      (chartDomain A (U i ∩ U j) a)) ∧
    (∀ i j a z, z ∈ chartDomain A (U i ∩ U j) a →
      (α j).coeff a z - (α i).coeff a z =
        ContinuousAlternatingMap.ofSubsingleton ℝ (Model n) ℝ (0 : Fin 1)
          (fderiv ℝ (g i j ∘ (A.chart a).symm) z)) ∧
    ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      ∃ m : ℤ, g i j x + g j k x - g i k x = (m : ℝ)

def SameClass {A : SmoothAtlas n M} (ω₀ η : Form A univ 2) : Prop :=
  ∃ α : Form A univ 1, ∀ i z, z ∈ (A.chart i).target →
    η.coeff i z - ω₀.coeff i z = extDeriv (α.coeff i) z

/--
Wei Xia, https://mathoverflow.net/questions/301894.

The first question about nearby fibers asks whether every integral Kähler class
on the central fiber is represented by a Kähler form on every sufficiently
nearby fiber, after identifying the cohomology of the fibers.

The surjective proper submersion over the open unit disc is expressed in a
smooth marking of its fibers by one nonempty compact manifold M. Ehresmann
triviality over the disc permits this marking. The projection in the adapted
holomorphic charts is the first coordinate. The marking induces the local
system identification implicit in the question's equality with the class on X.
An integral lift is transported by this identification, and the forms
represent its real image.
Integrality uses local primitives with integer Čech coboundaries, expressing
the question's integral Kähler class condition. This is the Čech description
of Weil integrality (https://arxiv.org/abs/2306.00178). On the central compact
Kähler fiber it is the first Chern class condition for an ample line bundle.
The question's Kähler (1,1)-form is a closed, complex-structure-invariant
real two-form, positive on each pair v, Jv for nonzero v.
Equality of de Rham classes means the representing forms differ by an exact form.
The radius is positive and at most one, as in the question's nearby fibers
over the open unit disc. The forms on the nearby fibers are chosen individually.

Controls used the marked real four-torus with coordinates x, y, z, w and
the class of dx ∧ dy + dz ∧ dw. In the varying complex coordinates
(x + iy + tw, z + iw), the class is of type (1,1) at zero. Exact rational
checks compared the form on all coordinate basis pairs with its values
after applying the fiber complex structure to both arguments. On the
x and z pair the differences at t = 0, 1/2, 1/10 and −1/100 were
0, 1/2, 1/10 and −1/100 respectively. The local primitive x dy + z dw
also gave integral Čech coboundaries for the 6561 tested pairs of lattice
shifts with coordinates in {−1, 0, 1}. On this torus, translation averaging
preserves type (1,1) and kills exact terms, so the constant representative
detects the obstruction to a Kähler representative of its class.
Magnússon discusses the torus Hodge obstruction in
https://arxiv.org/abs/1112.1343.

Not stated here: extension of the class, metric or line bundle to the total
space, and the follow-up questions about the cited Kuranishi-family results.
These ask for separate conclusions.
-/
theorem main :
    ∀ (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
      [SecondCountableTopology M] [Nonempty M] [CompactSpace M]
      (A : SmoothAtlas n M) (F : AnalyticFamily A) (ω₀ : Form A univ 2),
      IsKahler F 0 ω₀ → IsIntegral ω₀ →
      ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ t : ℂ, ‖t‖ < r →
        ∃ η : Form A univ 2, IsKahler F t η ∧ SameClass ω₀ η := by
  sorry

end OMA.S_mo_301894
