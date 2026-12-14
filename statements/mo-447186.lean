import Mathlib

/-!
# Homogenization of Morse-Bott functions

Source https://mathoverflow.net/questions/447186, asked by Sergiy Maksymenko.
Credit: @evnsnclr
-/

namespace OMA.S_mo_447186

open Bundle Set Topology
open scoped ContDiff Manifold

abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)

structure CompactSubmanifold (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (Rn n) M] where
  dim : ℕ
  carrier : Type*
  [topology : TopologicalSpace carrier]
  [charted : ChartedSpace (Rn dim) carrier]
  [smooth : IsManifold 𝓘(ℝ, Rn dim) ∞ carrier]
  [compact : CompactSpace carrier]
  incl : carrier → M
  embedding : Manifold.IsSmoothEmbedding 𝓘(ℝ, Rn dim) 𝓘(ℝ, Rn n) ∞ incl

section

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Rn n) M]

instance (C : CompactSubmanifold n M) : TopologicalSpace C.carrier := C.topology

instance (C : CompactSubmanifold n M) : ChartedSpace (Rn C.dim) C.carrier := C.charted

def TransverselyNondegenerate (f : M → ℝ) (C : CompactSubmanifold n M) : Prop :=
  ∀ c : C.carrier, ∀ v : Rn n,
    let chart := extChartAt 𝓘(ℝ, Rn n) (C.incl c)
    let fInChart := fun y => f (chart.symm y)
    (∀ w : Rn n, fderiv ℝ (fderiv ℝ fInChart) (chart (C.incl c)) v w = 0) ↔
      ∃ u : Rn C.dim, mfderiv 𝓘(ℝ, Rn C.dim) 𝓘(ℝ, Rn n) C.incl c u = v

structure RegularNeighborhood (C : CompactSubmanifold n M) where
  openSet : TopologicalSpace.Opens M
  fiber : C.carrier → Type
  [fiberAdd : ∀ c, AddCommGroup (fiber c)]
  [fiberModule : ∀ c, Module ℝ (fiber c)]
  [fiberTopology : ∀ c, TopologicalSpace (fiber c)]
  [totalTopology : TopologicalSpace (TotalSpace (Rn (n - C.dim)) fiber)]
  [bundle : FiberBundle (Rn (n - C.dim)) fiber]
  [vectorBundle : VectorBundle ℝ (Rn (n - C.dim)) fiber]
  [smoothBundle : ContMDiffVectorBundle ∞ (Rn (n - C.dim)) fiber 𝓘(ℝ, Rn C.dim)]
  identify : TotalSpace (Rn (n - C.dim)) fiber ≃ₘ⟮
    𝓘(ℝ, Rn C.dim).prod 𝓘(ℝ, Rn (n - C.dim)), 𝓘(ℝ, Rn n)⟯ openSet
  identify_zero : ∀ c : C.carrier, (identify ⟨c, 0⟩ : M) = C.incl c

def HasHomogeneousNeighborhood (f : M → ℝ) (C : CompactSubmanifold n M) : Prop :=
  ∃ N : RegularNeighborhood C,
    letI := N.fiberAdd
    letI := N.fiberModule
    letI := N.fiberTopology
    letI := N.totalTopology
    letI := N.bundle
    ∃ g : TotalSpace (Rn (n - C.dim)) N.fiber → ℝ,
      ContMDiff (𝓘(ℝ, Rn C.dim).prod 𝓘(ℝ, Rn (n - C.dim))) 𝓘(ℝ, ℝ) ∞ g ∧
      (∀ (c : C.carrier) (v : N.fiber c) (t : ℝ), 0 ≤ t →
        g ⟨c, t • v⟩ = t ^ 2 * g ⟨c, v⟩) ∧
      ∃ U : Set (TotalSpace (Rn (n - C.dim)) N.fiber),
        IsOpen U ∧ (∀ c : C.carrier, ⟨c, 0⟩ ∈ U) ∧
        EqOn (fun x => f (N.identify x : M)) g U

/--
Sergiy Maksymenko asks whether a connected critical component of a Morse–Bott
function on a compact manifold has a regular neighborhood in which the function,
centered at the critical value of that component, agrees near the component
with a smooth, fiberwise 2-homogeneous function.
Source https://mathoverflow.net/questions/447186.

The opening manifold and submanifold sentences use the usual smooth Hausdorff
manifolds without boundary, as in the Euclidean charts of (2). The compact
embedded pieces give the finite disjoint union in the definition of Morse–Bott.
Condition (1) says the Hessian radical is exactly the image of the tangent
space of the piece. The phrase ‘connected critical submanifold’ selects a
nonempty connected piece of this union.

The displayed formula in (2) and the homogeneity in (3) use the critical value
as zero. Accordingly hzero centers the value on the selected component,
which is constant because the component is connected and critical. Taking the
scaling factor to be zero forces g to vanish on the zero section. The
definition of regular neighborhood uses the bundle projection transported
through identify, which maps the zero section to the original component. The
fiber rank is the codimension since the total space models an open subset of M.
The final formula f ∘ q is read as the restriction of f to that open
neighborhood, written in the bundle coordinates, as in (3). Scaling by every
nonnegative real is on each whole fiber, as in the source definition.

Not stated here: The local equivalences (1)–(3) describe the background for
the global question.

On the three-torus with f(u,v,w) = cos v - cos w, we checked the pullback
under v = 2 asin(a / √2) and w = 2 asin(b / √2) against b² - a² near the
critical circle v = w = 0, including nonnegative scalings and zero.
The maximum absolute error across 200 comparisons was below 4 × 10⁻¹⁷.
Adding a constant was checked to violate the equality at the zero section.
The semi-global Morse–Bott lemma appears as Theorem 2.4 of
https://doi.org/10.56994/armj.012.001.005.
-/
theorem main :
    ∀ [T2Space M] [CompactSpace M] [IsManifold 𝓘(ℝ, Rn n) ∞ M]
    (f : M → ℝ) (hf : ContMDiff 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) ∞ f)
    {r : ℕ} (C : Fin r → CompactSubmanifold n M)
    (hdisjoint : Pairwise fun i j => Disjoint (range (C i).incl) (range (C j).incl))
    (hcritical : {x | mfderiv 𝓘(ℝ, Rn n) 𝓘(ℝ, ℝ) f x = 0} = ⋃ j, range (C j).incl)
    (hessian : ∀ j, TransverselyNondegenerate f (C j))
    (i : Fin r) (hconnected : IsConnected (range (C i).incl))
    (hzero : ∀ c : (C i).carrier, f ((C i).incl c) = 0),
    HasHomogeneousNeighborhood f (C i) := by
  sorry

end

end OMA.S_mo_447186
