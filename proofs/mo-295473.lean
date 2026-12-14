import OMAStatements.S_mo_295473

-- U is the complement of the closed image of the complement of V; injectivity of the
-- closed embedding gives the trace, and any W with trace V misses that image.
theorem OMA.solution : type_of% @OMA.S_mo_295473.main := fun i _ V =>
  let e := i.isClosedEmbedding
  ⟨⟨_, (e.isClosedMap _ V.2.isClosed_compl).isOpen_compl⟩, by ext; simp [e.injective.eq_iff], rfl, fun W h => h ▸ fun _ hx ⟨_, hy, e⟩ => hy (e ▸ hx :)⟩
