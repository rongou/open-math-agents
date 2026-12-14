import OMAStatements.S_mo_286517

import Mathlib
open Finset in
theorem OMA.solution : type_of% @OMA.S_mo_286517.main := by
  classical
  intro k hk
  let F := GaloisField 2 k
  letI := Fintype.ofFinite F
  let g : F ↪ F × F := ⟨fun x => (x,x⁻¹),fun _ _ h => congrArg Prod.fst h⟩
  refine ⟨by rw [Module.finrank_prod,GaloisField.finrank 2 hk]; omega,
    (univ.erase (0:F)).map g,?_,?_⟩
  · rw [card_map,card_erase_of_mem (mem_univ _),card_univ,← Nat.card_eq_fintype_card,GaloisField.card 2 k hk]
  · intro a ha b hb c hc d hd hab hac _ hbc _ _ hsum
    simp only [mem_map,mem_erase,mem_univ,and_true] at ha hb hc hd
    obtain ⟨x,hx,rfl⟩ := ha
    obtain ⟨y,hy,rfl⟩ := hb
    obtain ⟨z,hz,rfl⟩ := hc
    obtain ⟨t,ht,rfl⟩ := hd
    obtain ⟨e₁,e₂⟩ := Prod.ext_iff.mp hsum
    change x+y+z+t=0 at e₁
    change x⁻¹+y⁻¹+z⁻¹+t⁻¹=0 at e₂
    have coeff : y*z*t+x*z*t+x*y*t+x*y*z=0 := by
      linear_combination x*y*z*t*e₂ - y*z*t*(inv_mul_cancel₀ hx) - x*z*t*(inv_mul_cancel₀ hy) - x*y*t*(inv_mul_cancel₀ hz) - x*y*z*(inv_mul_cancel₀ ht)
    have eq : (x+y)*(x+z)*(y+z)=0 := by
      linear_combination (x*y+x*z+y*z)*e₁ - coeff
    have neg {u v : F} (hh : u+v=0) : u=v := CharTwo.add_eq_zero.mp hh
    rcases mul_eq_zero.mp eq with he|he
    · rcases mul_eq_zero.mp he with hh|hh
      · exact hab (congrArg g (neg hh))
      · exact hac (congrArg g (neg hh))
    · exact hbc (congrArg g (neg he))
