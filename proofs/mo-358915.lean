import OMAStatements.S_mo_358915
import Mathlib

open OMA.S_mo_358915
open scoped symmDiff

theorem OMA.solution : type_of% @OMA.S_mo_358915.main := by
  classical
  intro d hd
  refine ⟨fun X a => d a ∆ (X ∩ Set.Iio a), ?_, ?_⟩
  · intro X
    constructor
    · intro a i hi
      have h := hd.1 a
      simp only [Set.mem_symmDiff, Set.mem_inter_iff] at hi
      grind
    · intro T C hC
      obtain ⟨a, ha, he⟩ := hd.2 (T ∆ X) C hC
      refine ⟨a, ha, ?_⟩
      dsimp
      rw [he]
      ext i
      simp only [Set.mem_symmDiff, Set.mem_inter_iff]
      tauto
  · intro X Y hne ⟨C, hC, he⟩
    apply hne
    ext i
    obtain ⟨a, ha, hia⟩ := hC.2 i
    have hh := Set.ext_iff.mp (he a ha) i
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_Iio, hia, and_true] at hh
    tauto
