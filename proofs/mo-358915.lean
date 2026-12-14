import OMAStatements.S_mo_358915
open OMA.S_mo_358915 Set symmDiff
-- Take F X a = (d a ∆ X) ∩ Iio a, so the first diamond clause is immediate; grind does the set algebra.
theorem OMA.solution : type_of% @OMA.S_mo_358915.main := fun d hd =>
  ⟨fun X a => d a ∆ X ∩ Iio a, fun X => ⟨by grind, fun T C hC => by have := hd.2 (T ∆ X) C hC; grind⟩,
    fun X Y h ⟨C, hC, e⟩ => h <| by ext i; have ⟨a, h⟩ := hC.2 i; grind [congr(i ∈ $(e a h.1))]⟩
