import OMAReductions.R_arxiv_2610_41977_R1
import Mathlib

open SimpleGraph OMA.S_arxiv_2610_41977 OMA.R_arxiv_2610_41977_R1

theorem OMA.solution : OMA.R_arxiv_2610_41977_R1.H1 := by
  intro n m G H h
  have p1 : orCapacity (categoricalProduct G H) ≤ orCapacity G :=
    capacity_mono
      ({ toFun := Prod.fst, map_rel' := fun hab => hab.1 } : categoricalProduct G H →g G)
  have p2 : orCapacity (categoricalProduct G H) ≤ orCapacity H :=
    capacity_mono
      ({ toFun := Prod.snd, map_rel' := fun hab => hab.2 } : categoricalProduct G H →g H)
  rcases h with hf | hf
  · obtain ⟨f⟩ := hf
    have d : orCapacity G ≤ orCapacity (categoricalProduct G H) :=
      capacity_mono
        ({ toFun := fun v => (v, f v), map_rel' := fun hab => ⟨hab, f.map_rel hab⟩ } :
          G →g categoricalProduct G H)
    rw [min_eq_left (capacity_mono f)]
    exact le_antisymm p1 d
  · obtain ⟨f⟩ := hf
    have d : orCapacity H ≤ orCapacity (categoricalProduct G H) :=
      capacity_mono
        ({ toFun := fun v => (f v, v), map_rel' := fun hab => ⟨f.map_rel hab, hab⟩ } :
          H →g categoricalProduct G H)
    rw [min_eq_right (capacity_mono f)]
    exact le_antisymm p2 d
