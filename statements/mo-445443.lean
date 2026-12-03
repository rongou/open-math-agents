import Mathlib

namespace OMA.S_mo_445443

/-- A sufficient condition for the square requested in MathOverflow 445443:
if `X` contains an embedded product of two spaces each containing an arc,
then `X` contains an embedded compact copy of `[0,1]²`. The existence of
arcs in locally connected continua and the dimension-only question are not
formalized here.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main : ∀ (X Y Z : Type*) [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : Set.Icc (0 : ℝ) 1 → Y) (g : Set.Icc (0 : ℝ) 1 → Z) (h : Y × Z → X),
    Topology.IsEmbedding f → Topology.IsEmbedding g → Topology.IsEmbedding h →
    Topology.IsEmbedding (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2)) ∧
    IsCompact (Set.range (fun p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 => h (f p.1, g p.2))) := by
  sorry

end OMA.S_mo_445443