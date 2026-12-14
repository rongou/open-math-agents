import OMAStatements.S_mo_121375
open OMA.S_mo_121375

theorem OMA.solution : type_of% @OMA.S_mo_121375.main := by
  intro R _ M _ _ d e h he i v
  constructor
  · intro hv
    have h2 : e i v.1 + d i v.2 = 0 := congrArg Prod.snd hv
    obtain ⟨a, ha⟩ := (h i _).mp (congrArg Prod.fst hv)
    have ht := he i a
    rw [ha] at ht
    have hz : d i (v.2 - e (i+1) a) = 0 := by
      rw [map_sub]; abel_nf at *; grind
    obtain ⟨b, hb⟩ := (h i _).mp hz
    refine ⟨(a,b), Prod.ext ha ?_⟩
    change e (i+1) a + d (i+1) b = v.2
    rw [hb]; abel
  · rintro ⟨⟨a,b⟩, rfl⟩
    apply Prod.ext
    · exact (h i _).mpr ⟨a,rfl⟩
    · change e i (d (i+1) a) + d i (e (i+1) a + d (i+1) b) = 0
      rw [map_add, (h i _).mpr ⟨b,rfl⟩, add_zero, he]

