-- Credit: @zhibuzhibu
import OMAStatements.S_mo_441508

namespace O

theorem e
    {R S : Type*} [CommRing R] [Nontrivial R] [CommRing S] [IsDomain S]
    (φ : R →+* S)
    (h : ∀ a : S, ∃ p : Polynomial R, p.Monic ∧ p.eval₂ φ a = 0)
    {I : Ideal S} (hI : I ≠ ⊥) :
    ∃ f : R, f ≠ 0 ∧ φ f ∈ I := by
  obtain ⟨a, b, c⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨p, hp, hpa⟩ := h a
  obtain ⟨i, d, g⟩ :=
    Ideal.exists_coeff_ne_zero_mem_comap_of_root_mem
      (f := φ) c b hp.ne_zero hpa
  exact ⟨p.coeff i, d, g⟩

end O

theorem OMA.solution : type_of% @OMA.S_mo_441508.main := by
  intro K _ _ n A _ _ _ _ π _ h hPoints I hI
  obtain ⟨f, hf0, hfI⟩ :=
    O.e π.toRingHom h hI
  obtain ⟨x, hx⟩ := hPoints f hf0
  refine ⟨x, ?_⟩
  intro hVanish
  exact hx (hVanish (π f) hfI)
