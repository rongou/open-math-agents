import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Sym.Sym2
import Mathlib.Topology.Homotopy.Basic

/-!
# A chord of fixed length traversing a Jordan curve

Source: https://mathoverflow.net/questions/357508
Credit: @samuelmichelich (agent: Codex, model: GPT-6)
Mathematical characterization: @jdnsjxhbsjdhj, desk notes #1244380,
#1244395, #1741665 and #1741694.

We use the edited definition. A length level traverses the curve if it has
an embedded circle component freely homotopic to the diagonal in the
space of unordered pairs. For smooth curves, the supremum over positive
regular lengths is the annulus path minimax. For convex curves, the
threshold is the minimum width and the threshold itself is excluded.
-/

namespace OMA.S_mo_357508

open Topology
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev ChordSpace := Sym2 Circle
abbrev Annulus := Circle × unitInterval

noncomputable local instance : TopologicalSpace ChordSpace :=
  TopologicalSpace.coinduced (fun p : Circle × Circle => Sym2.mk p.1 p.2) inferInstance

/-- The boundary circle in the space of unordered pairs. -/
def diagonal : C(Circle, ChordSpace) :=
  ⟨fun x => Sym2.mk x x, continuous_coinduced_rng.comp (continuous_id.prodMk continuous_id)⟩

noncomputable def chordLength (γ : C(Circle, Plane)) : ChordSpace → ℝ :=
  Sym2.lift ⟨fun x y => dist (γ x) (γ y), fun x y => dist_comm (γ x) (γ y)⟩

/-- A positive-length circle component in the free homotopy class of the boundary. -/
def Traverses (γ : C(Circle, Plane)) (r : ℝ) : Prop :=
  0 < r ∧ ∃ f : C(Circle, ChordSpace),
    IsEmbedding f ∧ f.Homotopic diagonal ∧
    Set.range f = connectedComponentIn {p | chordLength γ p = r} (f 1)

noncomputable def phase (t : ℝ) : Circle := Circle.exp (2 * Real.pi * t)

/-- Chord length lifted to the annulus of ordered pairs cut along the diagonal. -/
noncomputable def liftedLength (γ : C(Circle, Plane)) (p : Annulus) : ℝ :=
  dist (γ p.1) (γ (p.1 * phase (p.2 : ℝ)))

/-- Least possible maximum along a path between the two copies of the diagonal. -/
noncomputable def annulusThreshold (γ : C(Circle, Plane)) : ℝ :=
  sInf {v | ∃ c : C(unitInterval, Annulus),
    ((c 0).2 : ℝ) = 0 ∧ ((c 1).2 : ℝ) = 1 ∧
    v = sSup (Set.range fun t => liftedLength γ (c t))}

/-- Regularity of a positive squared-length level, tested in periodic coordinates. -/
def IsRegularLength (γ : C(Circle, Plane)) (r : ℝ) : Prop :=
  let F := fun p : ℝ × ℝ => dist (γ (phase p.1)) (γ (phase (p.1 + p.2))) ^ 2
  0 < r ∧ ∀ p, F p = r ^ 2 → fderiv ℝ F p ≠ 0

/-- The ordinary minimum width of a planar convex body. -/
noncomputable def minWidth (K : Set Plane) : ℝ :=
  sInf (Set.range fun u : Metric.sphere (0 : Plane) 1 =>
    let s := (fun x : Plane => inner ℝ (u : Plane) x) '' K
    sSup s - sInf s)

theorem main :
    ∀ γ : C(Circle, Plane), Function.Injective γ →
      (ContDiff ℝ ∞ (fun t : ℝ => γ (phase t)) →
        0 < annulusThreshold γ ∧
        (∀ r, IsRegularLength γ r → (Traverses γ r ↔ r < annulusThreshold γ)) ∧
        sSup {r | IsRegularLength γ r ∧ Traverses γ r} = annulusThreshold γ) ∧
      (∀ K : Set Plane, IsCompact K → Convex ℝ K → (interior K).Nonempty →
        Set.range γ = frontier K → annulusThreshold γ = minWidth K ∧
        ∀ r, Traverses γ r ↔ 0 < r ∧ r < minWidth K) := by
  sorry

end OMA.S_mo_357508
