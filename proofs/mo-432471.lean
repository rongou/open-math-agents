import OMAStatements.S_mo_432471
open OMA.S_mo_432471 Finset

theorem OMA.solution : type_of% @OMA.S_mo_432471.main := by
  intro n p h hp hs
  have pos : 0 < p 0 := by
    by_contra! hh
    have hz := sum_nonpos (s := univ) (f := p) (fun i _ => (h (Fin.zero_le i)).trans hh)
    linarith
  have one : univ.filter (fun i : Fin (n+1) => i.val < 1) = {0} := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro hi; apply Fin.ext; change i.val = 0; omega
    · rintro rfl; exact Nat.zero_lt_one
  have all : univ.filter (fun i : Fin (n+1) => i.val < n+1) = univ :=
    filter_true_of_mem (fun i _ => i.isLt)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk
    apply lt_of_lt_of_le pos
    apply single_le_sum (fun i _ => hp i)
    simpa using hk
  · unfold entropy mass
    rw [one]
    simp only [sum_singleton]
    apply (div_eq_iff pos.ne').2
    ring
  · unfold entropy mass
    rw [all, hs, div_one, sum_neg_distrib]
  · intro k q he
    unfold entropy mass
    congr 1 <;> apply sum_congr rfl <;> intro i hi
    · change -(p i * Real.log (p i)) = -(q i * Real.log (q i))
      rw [he i (mem_filter.mp hi).2]
    · exact he i (mem_filter.mp hi).2

