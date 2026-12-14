import OMAReductions.R_Constant6a_c6a_eq_half_R1

/-!
Reduction of `Constant6a.c6a_eq_half.R1.H2` (`1 / 2 ≤ Constant6a.C6a`):
1. Unconditionally proves boundedness of the defining set via `{∅, {0}}`.
2. Unconditionally discharges `A = ∅` and reduces `∅ ∉ A` to `∅ ∈ A` by inserting `∅`.
3. Splits the remaining union-closed families with `∅ ∈ A` into small families (`|A| ≤ 4`, `H1`)
   and larger families (`5 ≤ |A|`, `H2`).
-/

open Finset

namespace OMA.R_Constant6a_c6a_eq_half_R1_H2_R1

/-- Small union-closed families containing `∅` (`|A| ≤ 4`, `A ≠ {∅}`). -/
def H1 : Prop :=
  ∀ A : Finset (Finset ℕ), A ≠ {∅} → ∅ ∈ A → A.card ≤ 4 →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    ∃ i : ℕ, A.card ≤ 2 * (A.filter fun x => i ∈ x).card

/-- Union-closed families containing `∅` with at least five sets (`5 ≤ |A|`). -/
def H2 : Prop :=
  ∀ A : Finset (Finset ℕ), ∅ ∈ A → 5 ≤ A.card →
    (∀ X ∈ A, ∀ Y ∈ A, X ∪ Y ∈ A) →
    ∃ i : ℕ, A.card ≤ 2 * (A.filter fun x => i ∈ x).card

lemma bddAbove_c6a_set :
    BddAbove {c : ℝ | ∀ (A : Finset (Finset ℕ)), A ≠ {∅} →
      (∀ᵉ (X ∈ A) (Y ∈ A), X ∪ Y ∈ A) → ∃ i, c * #A ≤ #{x ∈ A | i ∈ x}} := by
  refine ⟨1, fun c hc => ?_⟩
  let A₀ : Finset (Finset ℕ) := {∅, {0}}
  have hne : A₀ ≠ {∅} := by decide
  have huc : ∀ᵉ (X ∈ A₀) (Y ∈ A₀), X ∪ Y ∈ A₀ := by decide
  obtain ⟨i, hi⟩ := hc A₀ hne huc
  have hcard : A₀.card = 2 := by decide
  have hfilt : (A₀.filter fun x => i ∈ x).card ≤ 2 := by
    calc
      (A₀.filter fun x => i ∈ x).card ≤ A₀.card := Finset.card_filter_le _ _
      _ = 2 := hcard
  have hle : c * (2 : ℝ) ≤ (2 : ℝ) := by
    have h1 : (A₀.card : ℝ) = 2 := by exact_mod_cast hcard
    have h2 : ((A₀.filter fun x => i ∈ x).card : ℝ) ≤ 2 := by exact_mod_cast hfilt
    rw [h1] at hi
    linarith
  linarith

theorem main : H1 → H2 → OMA.R_Constant6a_c6a_eq_half_R1.H2 := by
  intro h1 h2
  change 1 / 2 ≤ Constant6a.C6a
  unfold Constant6a.C6a
  refine le_csSup bddAbove_c6a_set ?_
  intro A hne huc
  by_cases hAempty : A = ∅
  · subst hAempty
    exact ⟨0, by simp⟩
  · have hstep : ∀ B : Finset (Finset ℕ), B ≠ {∅} → ∅ ∈ B →
        (∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B) →
        ∃ i : ℕ, B.card ≤ 2 * (B.filter fun x => i ∈ x).card := by
      intro B hBne hB0 hBuc
      by_cases hle : B.card ≤ 4
      · exact h1 B hBne hB0 hle hBuc
      · exact h2 B hB0 (by omega) hBuc
    have hnat : ∃ i : ℕ, A.card ≤ 2 * (A.filter fun x => i ∈ x).card := by
      by_cases h0 : ∅ ∈ A
      · exact hstep A hne h0 (fun X hX Y hY => huc X hX Y hY)
      · let B : Finset (Finset ℕ) := insert ∅ A
        have hBne : B ≠ {∅} := by
          intro hEq
          have hAnemp : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hAempty
          obtain ⟨S, hSA⟩ := hAnemp
          have hSB : S ∈ B := Finset.mem_insert_of_mem hSA
          rw [hEq, Finset.mem_singleton] at hSB
          subst hSB
          exact h0 hSA
        have hB0 : ∅ ∈ B := Finset.mem_insert_self ∅ A
        have hBuc : ∀ X ∈ B, ∀ Y ∈ B, X ∪ Y ∈ B := by
          intro X hX Y hY
          rcases Finset.mem_insert.mp hX with rfl | hXA
          · simpa using hY
          · rcases Finset.mem_insert.mp hY with rfl | hYA
            · rw [Finset.union_empty]
              exact Finset.mem_insert_of_mem hXA
            · exact Finset.mem_insert_of_mem (huc X hXA Y hYA)
        obtain ⟨i, hi⟩ := hstep B hBne hB0 hBuc
        refine ⟨i, ?_⟩
        have hBcard : A.card ≤ B.card := Finset.card_le_card (Finset.subset_insert ∅ A)
        have hBfilt : (B.filter fun x => i ∈ x) = A.filter fun x => i ∈ x := by
          ext x
          simp only [B, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨rfl | hxA, hix⟩
            · exact (Finset.notMem_empty i hix).elim
            · exact ⟨hxA, hix⟩
          · rintro ⟨hxA, hix⟩
            exact ⟨Or.inr hxA, hix⟩
        rw [hBfilt] at hi
        exact hBcard.trans hi
    obtain ⟨i, hi⟩ := hnat
    refine ⟨i, ?_⟩
    have hiR : (A.card : ℝ) ≤ 2 * ((A.filter fun x => i ∈ x).card : ℝ) := by exact_mod_cast hi
    linarith

end OMA.R_Constant6a_c6a_eq_half_R1_H2_R1
