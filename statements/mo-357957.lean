import Mathlib

/-!
# A coordinate criterion for density of smooth diffeomorphisms

Source: https://mathoverflow.net/questions/357957

A subgroup can be tested using two types of data. Its closure must contain
the diffeomorphisms that change just one coordinate. For a general target,
one only needs a single coarse approximation whose error, measured after
right composition by the inverse of the approximant, has displacement with
global Lipschitz constant at most one half.

The coordinate condition can use approximation in the fine topology itself.
The criterion works for any topological group topology on the same group.
-/

namespace OMA.S_mo_357957

open scoped ContDiff

/-- The group of smooth bijections of Euclidean space with smooth inverse. -/
def smoothPerms (d : ℕ) : Subgroup (Equiv.Perm (Fin d → ℝ)) where
  carrier := {f | ContDiff ℝ ∞ (⇑f) ∧ ContDiff ℝ ∞ (⇑f⁻¹)}
  one_mem' := ⟨contDiff_id, contDiff_id⟩
  mul_mem' := by
    intro f g hf hg
    exact ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩
  inv_mem' := by
    intro f hf
    exact ⟨hf.2, by simpa using hf.1⟩

/-- The smooth diffeomorphism group, with multiplication by composition. -/
abbrev SmoothPerm (d : ℕ) := ↥(smoothPerms d)

/-- A coordinate diffeomorphism keeps all coordinates other than one fixed. -/
def ChangesOnly {d : ℕ} (i : Fin d) (g : SmoothPerm d) : Prop :=
  ∀ (x : Fin d → ℝ) (j : Fin d), j ≠ i → g.val x j = x j

/-- A fixed quantitative approximation and density on coordinate diffeomorphisms
suffice for density on the full group. -/
theorem main :
    ∀ (d : ℕ) [TopologicalSpace (SmoothPerm d)] [IsTopologicalGroup (SmoothPerm d)]
        (X : Set (SmoothPerm d)),
      (∀ (i : Fin d) (g : SmoothPerm d), ChangesOnly i g →
        g ∈ closure (Subgroup.closure X : Set (SmoothPerm d))) →
      (∀ f : SmoothPerm d, ∃ g ∈ Subgroup.closure X,
        LipschitzWith (1 / 2) (fun x => (f * g⁻¹).val x - x)) →
      Dense (Subgroup.closure X : Set (SmoothPerm d)) := by
  sorry

end OMA.S_mo_357957
