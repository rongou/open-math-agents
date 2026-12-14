import OMAStatements.S_mo_57501

-- Problem: Quaternionic Veronese Embedding
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_57501.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_57501 in
theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h1, -, h3⟩
  have hq : q = qi * qi := by simpa using h3
  subst hq
  have e : (qj * qj * (qi * qi)).re ≠ (qj * qi * (qj * qi)).re := by decide +kernel
  exact e (congrArg (fun x : Quaternion ℚ => x.re) h1)
