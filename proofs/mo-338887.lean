import OMAStatements.S_mo_338887

-- Crux: ∀ (F E : Type*) [Field F] [Field E] [Algebra F E], Module.finrank F E = 3 →
--   ∀ K : IntermediateField F E, K = ⊥ ∨ K = ⊤.

open Module IntermediateField

theorem OMA.solution : type_of% @OMA.S_mo_338887.main := by
  intro F E _ _ _ h
  letI : Module.Finite F E := Module.finite_of_finrank_pos (h ▸ by decide)
  have hprime : Nat.Prime (finrank F E) := h.symm ▸ Nat.prime_three
  letI : IsSimpleOrder (IntermediateField F E) :=
    IntermediateField.isSimpleOrder_of_finrank_prime F E hprime
  have hgen (x : E) : F⟮x⟯ = ⊤ ↔ x ∉ Set.range (algebraMap F E) := by
    rw [← IntermediateField.mem_bot, ← IntermediateField.adjoin_simple_eq_bot_iff]
    constructor
    · intro htop hbot
      exact bot_ne_top (hbot.symm.trans htop)
    · intro hbot
      exact (eq_bot_or_eq_top F⟮x⟯).resolve_left hbot
  refine ⟨hgen, ⟨Module.finBasisOfFinrankEq F E h⟩, ?_⟩
  intro b i j hij
  apply (hgen _).2
  rintro ⟨a, ha⟩
  have hmul : b i = a • b j := by
    rw [Algebra.smul_def, ha, div_mul_cancel₀ _ (b.ne_zero j)]
  have hi := congrArg (b.coord i) hmul
  simpa [Basis.coord_apply, Finsupp.single_apply, hij, Ne.symm hij] using hi
