import Mathlib
/-! # Convex caps with prescribed edges and curvature
https://mathoverflow.net/questions/283304

A vertex/facet presentation of the given polygonal subdivision. Corners are
listed by their two neighbors in the facet. The theorem works for any such
incidence data, hence needs no regularity or triangulation assumption on the
subdivision. Supporting planes must touch exactly the specified facet vertices.
The criterion uses candidate facet slopes and a no-negative-circuits test;
there are no vertex heights or plane offsets on its right hand side.
-/
namespace OMA.S_mo_283304
abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Slope := Plane →ₗ[ℝ] ℝ
structure Diagram (V F : Type) where
  pos : V → Plane
  onFace : F → V → Prop
  boundary : V → Prop
  neighbors : F → V → V × V

variable {V F : Type} (D : Diagram V F)
noncomputable def corner (x y : Plane) (a b : ℝ) : ℝ :=
  Real.arccos ((inner ℝ x y + a*b) / (Real.sqrt (‖x‖^2+a^2) * Real.sqrt (‖y‖^2+b^2)))
namespace Diagram
open scoped Classical
noncomputable def defect [Fintype F] (rise : F → V → V → ℝ) (v : V) : ℝ := by
  classical
  exact 2*Real.pi - ∑ f, if D.onFace f v then
    let (u,w) := D.neighbors f v
    corner (D.pos u-D.pos v) (D.pos w-D.pos v) (rise f v u) (rise f v w) else 0

def lifted [Fintype F] (k : V → ℝ) : Prop := ∃ h : V → ℝ,
  (∀ v, D.boundary v → h v = 0) ∧
  (∀ f, ∃ (s : Slope) (c : ℝ), ∀ w,
    h w ≤ s (D.pos w)+c ∧ (h w = s (D.pos w)+c ↔ D.onFace f w)) ∧
  ∀ v, ¬ D.boundary v → D.defect (fun _ a b => h b-h a) v = k v

inductive Step (s : F → Slope) (ε : ℝ) : V → V → ℝ → Prop
| face (f : F) (v w : V) (hv : D.onFace f v) (d : ℝ)
    (hd : d = (if D.onFace f w then 0 else ε)) :
    Step s ε v w (s f (D.pos w-D.pos v)-d)
| rim (v w : V) (hv : D.boundary v) (hw : D.boundary w) : Step s ε v w 0

end Diagram
open Diagram
inductive Walk (E : V → V → ℝ → Prop) : V → V → ℝ → Prop
| nil (v : V) : Walk E v v 0
| snoc {a b c : V} {x y : ℝ} : Walk E a b x → E b c y → Walk E a c (x+y)

def poly {V F} (D : Diagram V F) := convexHull ℝ (Set.range D.pos)
def cell {V F} (D : Diagram V F) (f : F) := convexHull ℝ (D.pos '' {v | D.onFace f v})
structure Subdivision {V F} (D : Diagram V F) : Prop where
  injective : Function.Injective D.pos
  cover : poly D = ⋃ f, cell D f
  full : ∀ f, (interior (cell D f)).Nonempty
  separate : ∀ f g, f ≠ g → Disjoint (interior (cell D f)) (interior (cell D g))
  vertices : ∀ f, D.pos '' {v | D.onFace f v} = (cell D f).extremePoints ℝ
  incidence : ∀ f v, D.onFace f v ↔ D.pos v ∈ cell D f
  rim : ∀ v, D.boundary v ↔ D.pos v ∈ frontier (poly D)
  sides : ∀ f v, D.onFace f v → let (u,w) := D.neighbors f v; u ≠ w ∧ u ≠ v ∧ w ≠ v ∧ segment ℝ (D.pos v) (D.pos u) ⊆ frontier (cell D f) ∧ segment ℝ (D.pos v) (D.pos w) ⊆ frontier (cell D f)
  rimSpan : ∀ f, frontier (poly D) ∩ cell D f ⊆ convexHull ℝ (D.pos '' {v | D.onFace f v ∧ D.boundary v})

def cap {V F} [Fintype F] (D : Diagram V F) (k : V → ℝ) := ∃ H : Plane → ℝ,
  ConcaveOn ℝ (poly D) H ∧ (∀ x ∈ frontier (poly D), H x = 0) ∧
  (∀ f, ∃ (s : Slope) (c : ℝ), (∀ x ∈ poly D, H x ≤ s x+c) ∧
    (∀ x ∈ cell D f, H x = s x+c) ∧ (∀ w, H (D.pos w) = s (D.pos w)+c ↔ D.onFace f w)) ∧
  ∀ v, ¬ D.boundary v → D.defect (fun _ a b => H (D.pos b)-H (D.pos a)) v = k v

-- The boundary base vertex anchors the recovered shortest-path heights.
theorem main : ∀ {V F : Type} [Fintype V] [Fintype F] (D : Diagram V F)
  (r : V), D.boundary r → (∀ v, ∃ f, D.onFace f v) → (∀ f, ∃ v, D.onFace f v) →
  (∀ f v, D.onFace f v → D.onFace f (D.neighbors f v).1 ∧ D.onFace f (D.neighbors f v).2) →
  Subdivision D → ∀ k, cap D k ↔ ∃ (s : F → Slope) (ε : ℝ), 0 < ε ∧
    (∀ v t, Walk (D.Step s ε) v v t → 0 ≤ t) ∧
    ∀ v, ¬ D.boundary v → D.defect (fun f a b => s f (D.pos b-D.pos a)) v = k v := by sorry
end OMA.S_mo_283304
