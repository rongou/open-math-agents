import OMAReductions.R_Green100_green_100_variants_operator_norm_R1_H1_R1

-- Credit: @caa1982

theorem OMA.solution : OMA.R_Green100_green_100_variants_operator_norm_R1_H1_R1.H3 := by
  intro L _ a
  refine ⟨{ toFun := fun x => ⟨x.left * x.left, x.right⟩
            map_one' := by ext <;> simp
            map_mul' := fun x y => SemidirectProduct.ext (by simp only [SemidirectProduct.mul_left, map_mul]; ac_rfl) rfl }, ?_, ?_⟩
  · intro x y h
    have hr := congrArg (fun z : Multiplicative (Fin 3 → ℤ) ⋊[a] L => z.right) h
    refine SemidirectProduct.ext (Multiplicative.toAdd.injective (funext fun i => ?_)) hr
    have hi := congrArg (fun z : Multiplicative (Fin 3 → ℤ) ⋊[a] L => Multiplicative.toAdd z.left i) h
    change Multiplicative.toAdd x.left i + Multiplicative.toAdd x.left i =
      Multiplicative.toAdd y.left i + Multiplicative.toAdd y.left i at hi
    omega
  · rintro surj
    obtain ⟨x, hx⟩ := surj ⟨Multiplicative.ofAdd (fun _ => 1), 1⟩
    have hi := congrArg (fun z : Multiplicative (Fin 3 → ℤ) ⋊[a] L => Multiplicative.toAdd z.left 0) hx
    change Multiplicative.toAdd x.left 0 + Multiplicative.toAdd x.left 0 = 1 at hi
    omega
