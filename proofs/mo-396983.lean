import OMAStatements.S_mo_396983
import Mathlib
open OMA.S_mo_396983 Set

theorem OMA.solution : type_of% @OMA.S_mo_396983.main := by
  intro s x
  simp only [denotes, graph, Set.mem_setOf_eq, Nat.unpair_pair]
  constructor
  · intro hx k
    let U : Set Point := ⋂ i ∈ Finset.range k, {y | y i = x i}
    have ho : IsOpen U := isOpen_biInter_finset fun i _ =>
      by
        have hc : Continuous (fun y : Point => y i) := continuous_apply i
        exact (isOpen_discrete ({x i} : Set ℕ)).preimage hc
    have hu : x ∈ U := by simp [U]
    obtain ⟨y, hy, n, rfl⟩ := (mem_closure_iff.mp hx) U ho hu
    exact ⟨n, by simpa [U] using hy⟩
  · intro h
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨I, V, hV, hsub⟩ := (Filter.mem_pi'.mp (by simpa [nhds_pi] using hU))
    obtain ⟨n, hn⟩ := h (I.sup id + 1)
    refine ⟨s n, hsub ?_, n, rfl⟩
    intro i hi
    rw [hn i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))]
    simpa using (hV i)
