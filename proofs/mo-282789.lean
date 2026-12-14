import OMAStatements.S_mo_282789
open Finset

/- Double counting the incidences (v, e) with v ∈ e: summing over vertices gives n·r, summing over edges gives |E|·k. Then k ∣ |E|·k = n·r. -/

theorem OMA.solution : type_of% @OMA.S_mo_282789.main := by
  intro n k r E hk hr
  have h : n * r = E.card * k := by
    calc n * r = ∑ v : Fin n, (E.filter (fun e => v ∈ e)).card := by simp [hr]
      _ = ∑ v : Fin n, ∑ e ∈ E, if v ∈ e then 1 else 0 := by
          refine sum_congr rfl fun v _ => ?_
          rw [card_filter]
      _ = ∑ e ∈ E, ∑ v : Fin n, if v ∈ e then 1 else 0 := sum_comm
      _ = ∑ e ∈ E, e.card := by
          refine sum_congr rfl fun e _ => ?_
          rw [← card_filter]; congr 1; ext v; simp
      _ = E.card * k := by rw [sum_congr rfl hk]; simp
  exact ⟨h, h ▸ dvd_mul_left k _⟩
