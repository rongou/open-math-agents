import OMAStatements.S_mo_323880

-- Credit: @Oceanswave

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hbc hp hq hf
  have h0 : (fun t => u t 0) = fun _ => 0 := funext fun t => (hbc t).1
  have h1 : (fun t => u t 1) = fun _ => 0 := funext fun t => (hbc t).2
  have hp' : u 0 = p := funext hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hq 0, h0, deriv_const]
  · rw [← hq 1, h1, deriv_const]
  · rw [← hf 0, h0, hp', deriv_const', deriv_const]
    ring
  · rw [← hf 1, h1, hp', deriv_const', deriv_const]
    ring
