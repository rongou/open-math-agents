import OMAStatements.S_mo_277517
open OMA.S_mo_277517
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517.main) := fun h => absurd (h 2 (by decide)) (by decide +kernel)
