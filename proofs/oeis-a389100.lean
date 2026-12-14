import OMAStatements.S_oeis_a389100

open OMA.S_oeis_a389100 in

theorem OMA.solution : type_of% @OMA.S_oeis_a389100.main := by
  rintro k ⟨⟨a, b, hab, hak, hkb⟩, hn⟩
  refine ⟨a, b, hab, ?_, hak, hkb⟩
  have := hab.2.1
  by_contra h
  have : b = a := by omega
  subst b
  have : k = a := by omega
  subst k
  exact hn (by simpa [InA070003] using hab.2.2)
