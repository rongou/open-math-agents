import OMAStatements.S_mo_154699

open OMA.S_mo_154699

-- Term-mode equivalences via anonymous constructors; the set identities by simp,
-- and the open-set adjunction from IsOpen.subset_interior_iff and Set.subset_kernImage_iff.
theorem OMA.solution : type_of% @OMA.S_mo_154699.main := fun f =>
  ⟨fun F G => ⟨⟨⟨fun g x z => g (f x) ⟨⟨x, rfl⟩, z⟩, fun h _ ⟨⟨x, e⟩, z⟩ => e ▸ h x z,
      fun g => by ext _ ⟨⟨_, rfl⟩⟩; rfl, fun _ => rfl⟩⟩,
    ⟨⟨fun h _ g ⟨x, e⟩ => h x (e ▸ g), fun h x g => h (f x) g ⟨x, rfl⟩, fun _ => rfl,
      fun h => by ext _ _ ⟨_, rfl⟩; rfl⟩⟩⟩,
   fun F => by constructor <;> ext <;> simp [fiberSum, fiberProduct, Classical.nonempty_pi, and_comm],
   fun _ U V => ⟨(V.isOpen.subset_interior_iff.trans Set.subset_kernImage_iff).symm,
     fun hf => ⟨hf _ U.2, Set.image_subset_iff⟩⟩⟩
