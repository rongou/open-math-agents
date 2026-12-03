import OMAStatements.S_mo_254784
import Mathlib
open OMA.S_mo_254784
theorem OMA.solution : type_of% @OMA.S_mo_254784.main := by
  constructor
  · intro ξ h
    have hx : (ξ : ℂ) ≠ 0 := by exact_mod_cast h
    refine ⟨fun a b e => mul_left_cancel₀ hx (congrArg Prod.fst e), ?_, ?_⟩
    · intro u v
      constructor
      · intro e
        refine ⟨u / ξ, ?_⟩
        simp [(mul_eq_zero.mp e).resolve_left hx] <;> field_simp
      · rintro ⟨z,e⟩
        have := congrArg Prod.snd e
        simp_all
    · intro w
      refine ⟨(0,w/ξ), ?_⟩
      dsimp
      field_simp
  constructor
  · let f : Seq := fun n => if n = 0 then 1 else 0
    let g : Seq := fun n => -f n
    have hf : Smooth f := by
      intro k
      refine ⟨1, fun n => ?_⟩
      by_cases hn : n = 0 <;> simp [f, hn]
    refine ⟨f,g,⟨hf, ?_, ?_⟩, ?_⟩
    · simpa [Smooth,g] using hf
    · intro n
      by_cases hn : n = 0 <;> simp [roll,f,g,hn,freq]
    · intro e
      have := congrFun e 0
      simp [f] at this
  · intro f g h
    have aux (n : ℤ) : f n = 0 ∧ g n = 0 := by
      have e := h.2.2 n
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      simp [roll] at a b
      have F : freq n - 1/2 ≠ 0 := by
        intro q
        have := congrArg Complex.re q
        simp [freq, Complex.mul_re] at this
        <;> norm_num at this
      have G : 1 - freq n ≠ 0 := by
        intro q
        have := congrArg Complex.re q
        simp [freq, Complex.mul_re] at this
      have eq : (freq n - 1/2) * f n = 0 := by linear_combination a - (1/2 : ℂ)*b
      have hf := (mul_eq_zero.mp eq).resolve_left F
      refine ⟨hf, ?_⟩
      rw [hf,zero_add] at b
      exact (mul_eq_zero.mp b).resolve_left G
    exact ⟨funext fun n => (aux n).1, funext fun n => (aux n).2⟩
