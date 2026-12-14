import OMAReductions.R_oeis_a218867_R2

-- Reduction oeis-a218867.R2.H1.R1 of step oeis-a218867.R2.H1
-- Credit: @EN1AK

/-!
Normalize the five non-difference residue classes as linear equations on
indices of cousin-prime pairs.  Writing `n = 6 * m + r`, the pair equation is
`b + (r + 1) * a = m - 1`.  For `r = 2` and `r = 5`, the alternative with the
smaller prime three becomes respectively `CousinIndex (m - 2)` and
`CousinIndex (m - 3)`.  All three excluded inputs lie in the last class, at
indices 8437, 10187 and 11083.

The four hypotheses separate the weights `(1, 2)`, `4`, `3` and `6`.  The
assembly below only performs residue arithmetic and translates the exceptions.
-/

namespace OMA.R_oeis_a218867_R2_H1_R1

/-- The pair representations with weights one and two. -/
def H1 : Prop :=
  let CousinIndex := fun a : ℕ => (6 * a + 1).Prime ∧ (6 * a + 5).Prime
  ∀ m : ℕ, 8334 ≤ m →
    (∃ a b : ℕ, CousinIndex a ∧ CousinIndex b ∧ a ≤ b ∧ b + a = m - 1) ∧
    (∃ a b : ℕ, CousinIndex a ∧ CousinIndex b ∧ a ≤ b ∧ b + 2 * a = m - 1)

/-- The pair representation with weight four. -/
def H2 : Prop :=
  let CousinIndex := fun a : ℕ => (6 * a + 1).Prime ∧ (6 * a + 5).Prime
  ∀ m : ℕ, 8333 ≤ m →
    ∃ a b : ℕ, CousinIndex a ∧ CousinIndex b ∧ a ≤ b ∧ b + 4 * a = m - 1

/-- The weight-three pair representation, or the representation using three. -/
def H3 : Prop :=
  let CousinIndex := fun a : ℕ => (6 * a + 1).Prime ∧ (6 * a + 5).Prime
  ∀ m : ℕ, 8334 ≤ m →
    (∃ a b : ℕ, CousinIndex a ∧ CousinIndex b ∧ a ≤ b ∧ b + 3 * a = m - 1) ∨
    CousinIndex (m - 2)

/-- The weight-six representation away from the three exceptional indices. -/
def H4 : Prop :=
  let CousinIndex := fun a : ℕ => (6 * a + 1).Prime ∧ (6 * a + 5).Prime
  ∀ m : ℕ, 8333 ≤ m → m ∉ ({8437, 10187, 11083} : Finset ℕ) →
    (∃ a b : ℕ, CousinIndex a ∧ CousinIndex b ∧ a ≤ b ∧ b + 6 * a = m - 1) ∨
    CousinIndex (m - 3)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a218867_R2.H1 := by
  intro h12 h4 h3 h6 n hn he hr
  have hrem : n % 6 < 6 := Nat.mod_lt n (by decide)
  interval_cases h : n % 6
  · obtain ⟨a, b, ha, hb, hab, hs⟩ := (h12 (n / 6) (by omega)).1
    exact Or.inl ⟨a, b, ha, hb, hab, by simpa [h] using hs⟩
  · obtain ⟨a, b, ha, hb, hab, hs⟩ := (h12 (n / 6) (by omega)).2
    exact Or.inl ⟨a, b, ha, hb, hab, by simpa [h] using hs⟩
  · rcases h3 (n / 6) (by omega) with hp | hq
    · obtain ⟨a, b, ha, hb, hab, hs⟩ := hp
      exact Or.inl ⟨a, b, ha, hb, hab, by simpa [h] using hs⟩
    · exact Or.inr ⟨n / 6 - 2, hq, by omega⟩
  · obtain ⟨a, b, ha, hb, hab, hs⟩ := h4 (n / 6) (by omega)
    exact Or.inl ⟨a, b, ha, hb, hab, by simpa [h] using hs⟩
  · exact (hr rfl).elim
  · have hm : n / 6 ∉ ({8437, 10187, 11083} : Finset ℕ) := by
      intro hm
      apply he
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
      rcases hm with hm | hm | hm
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    rcases h6 (n / 6) (by omega) hm with hp | hq
    · obtain ⟨a, b, ha, hb, hab, hs⟩ := hp
      exact Or.inl ⟨a, b, ha, hb, hab, by simpa [h] using hs⟩
    · exact Or.inr ⟨n / 6 - 3, hq, by omega⟩

end OMA.R_oeis_a218867_R2_H1_R1
