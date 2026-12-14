import OMAStatements.S_oeis_a329203

-- Reduction oeis-a329203.R1 of A329203: n whose residues modulo every smaller square are
-- never prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a329203_R1

/-- Every number outside the twenty-three listed ones leaves a prime residue modulo some
smaller square (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (1 ≤ n ∧ ∀ m : ℕ, 1 < m → m * m < n → ¬ (n % (m ^ 2)).Prime) →
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 24 ∨
      n = 33 ∨ n = 40 ∨ n = 64 ∨ n = 76 ∨ n = 108 ∨ n = 116 ∨ n = 208 ∨ n = 220 ∨ n = 324 ∨
      n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176)

/-- Each of the twenty-three listed numbers really has the property (a finite check: m * m < n
forces m below 35 for every listed n, so each case is one residue and one primality test). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 8 ∨ n = 9 ∨ n = 13 ∨ n = 17 ∨ n = 24 ∨
      n = 33 ∨ n = 40 ∨ n = 64 ∨ n = 76 ∨ n = 108 ∨ n = 116 ∨ n = 208 ∨ n = 220 ∨ n = 324 ∨
      n = 496 ∨ n = 504 ∨ n = 564 ∨ n = 1176) →
    (1 ≤ n ∧ ∀ m : ℕ, 1 < m → m * m < n → ¬ (n % (m ^ 2)).Prime)

lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    refine ⟨by norm_num, ?_⟩ <;>
    intro m hm1 hm2 <;>
    (have hmb : m ≤ 34 := by nlinarith) <;>
    interval_cases m <;>
    first
      | omega
      | norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329203.main := by
  intro h1 h2
  ext n
  simp only [_root_.OMA.S_oeis_a329203.a329203Set, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a329203_R1
