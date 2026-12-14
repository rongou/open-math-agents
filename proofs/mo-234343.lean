import OMAStatements.S_mo_234343
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Algebra.BigOperators.Pi

/-!
# mo-234343: path indicators span the vertex space

If every vertex of a finite digraph is the head of a simple path that starts in
the vertex set `S`, then the indicator functions of those paths span the whole
space of real functions on the vertices.

The proof goes through the standard basis: a path `v :: u :: p` extends the
shorter path `u :: p` by the single new vertex `v`, so `Pi.single v 1` is the
difference of two path indicators, and every vertex contributes a basis vector.
-/

open OMA.S_mo_234343

theorem OMA.solution : type_of% @OMA.S_mo_234343.main := by
  intro V _ edge S hreach
  classical
  let W : Submodule ℝ (V → ℝ) :=
    Submodule.span ℝ (indicator '' {p : List V | FromSource edge S p})
  have hpath : ∀ p : List V, FromSource edge S p → indicator p ∈ W := by
    intro p hp
    exact Submodule.subset_span ⟨p, hp, rfl⟩
  have key : ∀ (l : List V), FromSource edge S l →
      ∀ (v : V) (tl : List V), l = v :: tl → Pi.single v (1 : ℝ) ∈ W := by
    intro l hl
    induction hl with
    | start hv =>
      intro v' tl heq
      cases tl with
      | nil =>
        have hP : FromSource edge S [v'] := by
          rw [← heq]
          exact FromSource.start hv
        have hind : indicator [v'] = Pi.single v' (1 : ℝ) := by
          funext x
          simp [indicator, Pi.single_apply]
        rw [← hind]
        exact hpath _ hP
      | cons u tl' => simp at heq
    | @extend u w p hsub hEdge hnot =>
      intro v tl heq
      have hpair : w = v ∧ u :: p = tl := by simpa using heq
      have hwv : w = v := hpair.1
      subst hwv
      have h1 : indicator (w :: u :: p) ∈ W := hpath _ (FromSource.extend hsub hEdge hnot)
      have h2 : indicator (u :: p) ∈ W := hpath _ hsub
      have hdec : indicator (w :: u :: p) = indicator (u :: p) + Pi.single w (1 : ℝ) := by
        funext x
        by_cases hx : x = w
        · subst hx
          simp [indicator, hnot]
        · simp [indicator, hx]
      have hdiff : Pi.single w (1 : ℝ) = indicator (w :: u :: p) - indicator (u :: p) := by
        rw [hdec]
        abel
      rw [hdiff]
      exact W.sub_mem h1 h2
  have hsingle : ∀ v : V, Pi.single v (1 : ℝ) ∈ W := by
    intro v
    obtain ⟨p, hp⟩ := hreach v
    exact key _ hp v p rfl
  change W = ⊤
  rw [eq_top_iff]
  intro f _
  have hsum : (∑ v : V, f v • Pi.single v (1 : ℝ)) = f := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  rw [← hsum]
  exact Submodule.sum_mem W (fun v _ => Submodule.smul_mem W (f v) (hsingle v))

