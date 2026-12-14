import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1

-- Step Green21.green_21.variants.fox_kleitman_modular.R2.H1.R1.H1: hypothesis H1 of reduction
-- Green21.green_21.variants.fox_kleitman_modular.R2.H1.R1
-- Credit: @MatEE404
-- H1 := the two binary obstructions a + a + c b = 0 and a + b + c a = 0 (c = u 2) admit a proper
-- colouring of the units with 9 colours.
-- Proof: greedy colouring. Each equation, read in either direction, determines the partner from a
-- (c, 2 and 1 + c are nonzero by the subset-sum hypothesis), so every unit has at most 4 partners;
-- a unit is never its own partner since (2 + c) a is nonzero. Colour the units one by one avoiding
-- the colours of the at most 4 partners.

namespace OMA.Green21FK

lemma greedy {V : Type*} [Fintype V] [DecidableEq V] (R : V → V → Prop) [DecidableRel R]
    (hirr : ∀ v, ¬ R v v)
    (hdeg : ∀ v, (Finset.univ.filter (fun w => R v w ∨ R w v)).card ≤ 8) :
    ∃ col : V → Fin 9, ∀ a b, R a b → col a ≠ col b := by
  suffices h : ∀ s : Finset V, ∃ col : V → Fin 9, ∀ a ∈ s, ∀ b ∈ s, R a b → col a ≠ col b by
    obtain ⟨col, hcol⟩ := h Finset.univ
    exact ⟨col, fun a b hab => hcol a (Finset.mem_univ _) b (Finset.mem_univ _) hab⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert v s hv ih =>
    obtain ⟨col, hcol⟩ := ih
    have hlt : ((Finset.univ.filter (fun w => R v w ∨ R w v)).image col).card <
        (Finset.univ : Finset (Fin 9)).card := by
      have h1 := Finset.card_image_le (s := Finset.univ.filter (fun w => R v w ∨ R w v)) (f := col)
      have h2 := hdeg v
      simp only [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    refine ⟨Function.update col v c, ?_⟩
    intro a ha b hb hab
    rw [Finset.mem_insert] at ha hb
    by_cases hav : a = v
    · subst hav
      by_cases hbv : b = a
      · subst hbv; exact absurd hab (hirr _)
      · rw [Function.update_self, Function.update_of_ne hbv]
        intro e
        apply hc
        rw [e]
        exact Finset.mem_image_of_mem _ (by simp [hab])
    · by_cases hbv : b = v
      · subst hbv
        rw [Function.update_self, Function.update_of_ne hav]
        intro e
        apply hc
        rw [← e]
        exact Finset.mem_image_of_mem _ (by simp [hab])
      · rw [Function.update_of_ne hav, Function.update_of_ne hbv]
        exact hcol a (ha.resolve_left hav) b (hb.resolve_left hbv) hab

end OMA.Green21FK

theorem OMA.solution :
    OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1.H1 := by
  intro p hp big u h0 h1 h2 subs height
  classical
  have := Fact.mk hp
  set c : ZMod p := ((u 2 : (ZMod p)ˣ) : ZMod p) with hcdef
  have hc0 : c ≠ 0 := Units.ne_zero (u 2)
  have h2ne : (2 : ZMod p) ≠ 0 := by
    have := subs {0, 1} (by simp)
    rw [Finset.sum_pair (by decide), h0, h1, Units.val_one] at this
    intro e; apply this; rw [← e]; norm_num
  have h1c : (1 : ZMod p) + c ≠ 0 := by
    have := subs {0, 2} (by simp)
    rw [Finset.sum_pair (by decide), h0, Units.val_one] at this
    exact this
  have h2c : (2 : ZMod p) + c ≠ 0 := by
    have := subs Finset.univ (by simp)
    rw [Fin.sum_univ_three, h0, h1, Units.val_one] at this
    intro e; apply this; rw [← hcdef]; linear_combination e
  let R : (ZMod p)ˣ → (ZMod p)ˣ → Prop := fun a b =>
    (a : ZMod p) + a + c * b = 0 ∨ (a : ZMod p) + b + c * a = 0
  have hirr : ∀ v, ¬ R v v := by
    intro v hv
    have hv' : ((2 : ZMod p) + c) * v = 0 := by
      rcases hv with h | h <;> linear_combination h
    rcases mul_eq_zero.mp hv' with h | h
    · exact h2c h
    · exact Units.ne_zero v h
  have hdeg : ∀ v, (Finset.univ.filter (fun w => R v w ∨ R w v)).card ≤ 8 := by
    intro v
    let T : Finset (ZMod p) := {c⁻¹ * (-(v + v)), -(v + c * v), 2⁻¹ * (-(c * v)), (1 + c)⁻¹ * (-v)}
    have hsub : (Finset.univ.filter (fun w => R v w ∨ R w v)).image (fun w : (ZMod p)ˣ => (w : ZMod p))
        ⊆ T := by
      intro x hx
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨w, hw, rfl⟩ := hx
      simp only [T, Finset.mem_insert, Finset.mem_singleton]
      rcases hw with (h | h) | (h | h)
      · left
        rw [eq_comm, inv_mul_eq_iff_eq_mul₀ hc0]
        linear_combination -h
      · right; left
        linear_combination h
      · right; right; left
        rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h2ne]
        linear_combination -h
      · right; right; right
        rw [eq_comm, inv_mul_eq_iff_eq_mul₀ h1c]
        linear_combination -h
    have hc1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Units.val_injective] at hc1
    have hc2 : T.card ≤ 4 := Finset.card_le_four
    omega
  obtain ⟨col, hcol⟩ := OMA.Green21FK.greedy R hirr hdeg
  refine ⟨col, fun a b hab => ⟨fun h => hcol a b (Or.inl h) hab, fun h => hcol a b (Or.inr h) hab⟩⟩
