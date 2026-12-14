import OMAStatements.S_mo_82856

-- DuYeon (@duyeon-ctw). In dimension three, only 111 lies within
-- distance one of each of the three even-weight centers 110, 101, 011.
open OMA.S_mo_82856

private def centers : Finset (Fin 3 → Bool) :=
  Finset.univ.filter fun c => wt c = 2

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82856.main) := by
  intro h
  exact absurd (h 3 3 (by decide) (by decide) centers (by decide)
    (by decide)) (by decide)

