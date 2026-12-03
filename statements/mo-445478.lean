import Mathlib

/-!
# Regular nuclei as meets of complemented nuclei

Source: https://mathoverflow.net/questions/445478
Credit: @harryxo

The question asks for a simpler characterization of the nuclei that are fixed by
double negation in the frame of nuclei on a frame L.

`main` states that a nucleus is regular precisely when it is the meet of all
complemented nuclei above it. A disproof would give a frame and a nucleus for
which this characterization fails.

Formalization notes
* `Nucleus L` is Mathlib's frame of inflationary, idempotent, meet-preserving maps.
* `Heyting.IsRegular j` asserts that double pseudocomplement in the frame
  `Nucleus L` fixes j. This is the frame operation on nuclei.
* `IsCompl k l` means that k and l have bottom meet and top join in that frame.
  The meet in the criterion ranges over all such complemented k above j.
-/

namespace OMA.S_mo_445478

theorem main : ∀ (L : Type*) [Order.Frame L] (j : Nucleus L),
    Heyting.IsRegular j ↔ j = sInf {k : Nucleus L | j ≤ k ∧ ∃ l, IsCompl k l} := by
  sorry

end OMA.S_mo_445478
