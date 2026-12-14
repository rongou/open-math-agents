import OMAStatements.S_mo_90912
open OMA.S_mo_90912

-- The least-degree point of each fibre is Function.argminOn; every least-degree point of the
-- fibre has that same degree, so the set sits inside one finite degree level.
open Function in
theorem OMA.solution : type_of% @OMA.S_mo_90912.main := fun f d hf hd => have a c := argminOn_mem d {k | f k = c} (hf c); ⟨fun c => ⟨_, fun _ hk => argminOn_le d _ (hk.trans (a c)), a c⟩, fun c => (hd _).subset fun _ ⟨hL, hc⟩ => le_antisymm (hL _ ((a c).trans hc.symm)) (argminOn_le d _ hc)⟩
