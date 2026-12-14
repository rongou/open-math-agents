import FormalConjectures.Millennium.PvsNP

/-!
Shortening of the accepted argument, following @KSchonberg's PR #123640.
Reuse the machine, input alphabet and time polynomial. Only the output
equivalence needs to change, since a boolean encodes as a singleton.
-/
open ComplexityTheory

theorem OMA.solution : type_of% @ComplexityTheory.coP_eq_P := by
  have c {L} : L ∈ P → Lᶜ ∈ P := fun ⟨⟨⟨m, i, o⟩, t, h⟩⟩ =>
    ⟨⟨⟨m, i, o.trans .boolNot⟩, t, fun a => by
      simpa [BitstringEncoding.toEncoding] using h a⟩⟩
  ext L
  exact ⟨by simpa using @c Lᶜ, c⟩

