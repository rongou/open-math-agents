import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1

/-- Two binary obstructions. Each forbidden ratio is a single multiplier,
so a pair of three-colour cycle colourings would suffice. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → 54 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 → u 1 = 1 → u 2 ≠ 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ,
        27 < ∑ i : Fin 3, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
          (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
      ∃ col : (ZMod p)ˣ → Fin 9, ∀ a b : (ZMod p)ˣ, col a = col b →
        ((a : ZMod p) + a + (u 2 : ZMod p) * b ≠ 0) ∧
        ((a : ZMod p) + b + (u 2 : ZMod p) * a ≠ 0)

/-- The remaining hyperedges have three distinct vertices. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (p : ℕ), p.Prime → 54 < p →
    ∀ u : Fin 3 → (ZMod p)ˣ, u 0 = 1 → u 1 = 1 → u 2 ≠ 1 →
      (∀ I : Finset (Fin 3), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
      (∀ m : (ZMod p)ˣ,
        27 < ∑ i : Fin 3, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
          (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
      ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin 3 → (ZMod p)ˣ,
        Function.Injective x → (∀ i j, col (x i) = col (x j)) →
        (x 0 : ZMod p) + x 1 + (u 2 : ZMod p) * x 2 ≠ 0

theorem main : H1 → H2 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2.H1 := by
  rintro binary ⟨C, triples⟩
  refine ⟨9 * C, ?_⟩
  intro p hp big u h0 h1 h2 subs height
  obtain ⟨b, hb⟩ := binary p hp big u h0 h1 h2 subs height
  obtain ⟨t, ht⟩ := triples p hp big u h0 h1 h2 subs height
  refine ⟨fun a => finProdFinEquiv (b a, t a), ?_⟩
  intro x mono
  have both (i j : Fin 3) : (b (x i), t (x i)) = (b (x j), t (x j)) :=
    finProdFinEquiv.injective (mono i j)
  have same (i j : Fin 3) : b (x i) = b (x j) := congrArg Prod.fst (both i j)
  rw [Fin.sum_univ_three, h0, h1, Units.val_one, one_mul, one_mul]
  by_cases h01 : x 0 = x 1
  · rw [← h01]
    exact (hb _ _ (same 0 2)).1
  by_cases h02 : x 0 = x 2
  · rw [← h02]
    exact (hb _ _ (same 0 1)).2
  by_cases h12 : x 1 = x 2
  · rw [← h12, add_comm (x 0 : ZMod p) (x 1 : ZMod p)]
    exact (hb _ _ (same 1 0)).2
  apply ht x
  · intro i j hij
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact (h01 hij).elim
      | exact (h02 hij).elim
      | exact (h12 hij).elim
      | exact (h01 hij.symm).elim
      | exact (h02 hij.symm).elim
      | exact (h12 hij.symm).elim
  · exact fun i j => congrArg Prod.snd (both i j)

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H1_R1
