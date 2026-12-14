import OMAStatements.S_mo_393423
import Mathlib
open Set OMA.S_mo_393423

theorem OMA.solution : type_of% @OMA.S_mo_393423.main := by
  intro E Y _ _ p L hL X hm hu hc hq y hy n a b _ h0 h1 hr
  have hK : IsCompact (range b) := isCompact_range b.continuous
  obtain ⟨i, hi⟩ := hc _ hK
  have hx : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 1 := by simp
  let x : D n := ⟨0,hx⟩
  have hiy : y ∈ X i := h1 x ▸ hi (mem_range_self (x,1))
  obtain ⟨A,B,_,h⟩ := hq i y hiy n a b (fun z t => hi (mem_range_self (z,t))) h0 h1 hr
  exact ⟨A,B,fun _ _ _ => trivial,h⟩
