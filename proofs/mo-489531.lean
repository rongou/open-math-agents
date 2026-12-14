import OMAStatements.S_mo_489531
import Mathlib

open Set Filter OMA.S_mo_489531
open scoped Topology

private theorem m {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (L : V →L[ℝ] W) {u : ℝ → V} {t : ℝ} {v : V}
    (h : TimeDeriv u t v) : TimeDeriv (fun s => L (u s)) t (L v) := by
  have c : Tendsto L (𝓝 v) (𝓝 (L v)) := L.continuous.continuousAt
  simpa only [TimeDeriv, Function.comp_def, map_smul, map_sub] using c.comp h

private theorem b {V W : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    (D : V →L[ℝ] V) (D' : W →L[ℝ] W) (L : V →L[ℝ] W)
    (d : ∀ x, L (D x) = D' (L x)) {a : V} {u : ℝ → V}
    (h : Solves D a u) : Solves D' (L a) (fun t => L (u t)) := by
  refine ⟨congrArg L h.1, fun t ht => ?_⟩
  simpa only [map_neg, d] using m L (h.2 t ht)

theorem OMA.solution : type_of% @OMA.S_mo_489531.main := by
  intro E _ _ _ _ d δ g H i j k a t f
  have e : ∀ j x, d j (lap d δ j x) = lap d δ (j+1) (d j x) := by
    intro j x
    cases j with
    | zero => simp [lap, g]
    | succ j => simp [lap, g]
  exact ⟨j (k+1) (d k a) _ _ (b _ _ _ (e k) (i k a))
      (i (k+1) (d k a)) f,
    j k (lap d δ k a) _ _ (b _ _ _ (fun _ => rfl) (i k a))
      (i k (lap d δ k a)) f⟩
