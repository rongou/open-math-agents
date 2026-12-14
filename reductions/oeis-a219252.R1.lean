import OMAStatements.S_oeis_a219252

-- Reduction oeis-a219252.R1 of A219252: odd m > 9 not of the form p + 4 * q with p, q prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a219252_R1

/-- Every odd number above 9 except 77 is a prime plus four times a prime (the open core). -/
def H1 : Prop :=
  ∀ m : ℕ, (Odd m ∧ 9 < m ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + 4 * q) → m = 77

/-- 77 really is such an exception (a finite check: q is forced below 20). -/
def H2 : Prop :=
  Odd (77 : ℕ) ∧ 9 < (77 : ℕ) ∧ ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (77 : ℕ) = p + 4 * q

/-- Turning the unbounded representation into the bounded test the finite check uses. -/
lemma no_rep (hb : ∀ q : ℕ, 2 ≤ q → 4 * q < 77 → ¬ ((77 - 4 * q).Prime ∧ q.Prime)) :
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ (77 : ℕ) = p + 4 * q := by
  rintro ⟨p, q, hp, hq, h⟩
  have hsub : 77 - 4 * q = p := Nat.sub_eq_of_eq_add h
  have hlt : 4 * q < 77 := by
    rw [h]
    first
      | exact Nat.lt_add_of_pos_left hp.pos
      | omega
  exact hb q hq.two_le hlt ⟨by rw [hsub]; exact hp, hq⟩

lemma h2_true : H2 := by
  refine ⟨by norm_num, by norm_num, no_rep ?_⟩
  intro q hq1 hq2
  have hq19 : q ≤ 19 := by omega
  interval_cases q <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a219252.main := by
  intro h1 h2
  ext m
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · exact h1 m
  · intro h
    rw [h]
    exact h2

end OMA.R_oeis_a219252_R1
