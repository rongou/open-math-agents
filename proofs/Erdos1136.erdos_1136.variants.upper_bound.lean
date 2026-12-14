import FormalConjectures.ErdosProblems.«1136»

/-! Reflection argument from the incumbent proof, credited to @Genbox and Prajwal Hendre.
This variant lets the interval simp lemmas discharge closure and uses a single arithmetic argument for injectivity. -/
open Set Filter in
theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.upper_bound := by
  intro A hA
  refine liminf_le_of_frequently_le (frequently_atTop.2 fun k => ⟨2^k+1, k.lt_two_pow_self.le.step, ?_⟩)
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  let I := Iio (2^k+1)
  have b := ncard_le_ncard_of_injOn (s := I ∩ A) (t := I \ A) (2^k - ·)
    (fun x ⟨hx, ha⟩ => by
      change x < _ at hx
      exact ⟨by simp [I], fun h => hA x ha _ h k (by omega)⟩)
    (by intro x hx y hy h; simp [I] at *; omega)
  have e := ncard_inter_add_ncard_sdiff_eq_ncard I A
  dsimp [I] at b
  simp only [I, Nat.ncard_Iio] at e
  simp [partialDensity, inter_comm A]
  field_simp
  norm_cast
  omega
