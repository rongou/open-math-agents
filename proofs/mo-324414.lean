import OMAStatements.S_mo_324414
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_324414.main := by
  classical
  intro U B V W _ _ _ _ _ _ _ _ A S t T n tan _ read put br bp hd h0 hsum hs hr hp
  let K : Submodule ℝ V := S ⊓ T.toLinearMap.ker
  change closure (K : Set V) = _
  apply Set.Subset.antisymm
  · apply closure_minimal
    · exact fun x hx => hx.2
    · exact isClosed_eq T.continuous continuous_const
  · intro v hv
    have hv0 : T v = 0 := hv
    have hterm (j : Fin n) : put j (read j v) ∈ K.topologicalClosure := by
      change _ ∈ closure (K : Set V)
      have hc : IsClosed ((put j) ⁻¹' closure (K : Set V)) :=
        isClosed_closure.preimage (put j).continuous
      by_cases hj : tan j
      · have hz : t (read j v) = 0 := by rw [hr j hj, hv0, map_zero]
        apply (closure_minimal (t := (put j) ⁻¹' closure (K : Set V)) ?_ hc) (h0 _ hz)
        rintro x ⟨hx, hzx⟩
        exact subset_closure ⟨hs j x hx, by change T (put j x) = 0; rw [hp, if_pos hj, hzx, map_zero]⟩
      · apply (closure_minimal (t := (put j) ⁻¹' closure (K : Set V)) ?_ hc) (hd (read j v))
        intro x hx
        exact subset_closure ⟨hs j x hx, by change T (put j x) = 0; rw [hp, if_neg hj]⟩
    rw [← hsum v]
    exact K.topologicalClosure.sum_mem (fun j _ => hterm j)

