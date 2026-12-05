import OMAStatements.S_mo_416768
import Mathlib

open OMA.S_mo_416768

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_416768.main) := by
  rintro ⟨G, A, _, _, -, ⟨hno, -⟩, u, hu⟩
  obtain ⟨φ, -, -⟩ := hu ℂ 1
  exact hno ⟨φ⟩
