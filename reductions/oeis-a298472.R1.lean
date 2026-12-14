import OMAStatements.S_oeis_a298472

-- Reduction oeis-a298472.R1 of A298472: n and n - 1 both nontrivial binomial coefficients.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a298472_R1

/-- No number outside the twenty listed ones has this property (the open core; Blokhuis et al.
verified it up to 10 ^ 30). -/
def H1 : Prop :=
  ∀ n : ℕ, (_root_.OMA.S_oeis_a298472.IsNontrivialBinomial n ∧ _root_.OMA.S_oeis_a298472.IsNontrivialBinomial (n - 1)) →
      (n = 21 ∨ n = 36 ∨ n = 56 ∨ n = 253 ∨ n = 496 ∨ n = 561 ∨ n = 1771 ∨ n = 2926 ∨
      n = 3655 ∨ n = 5985 ∨ n = 26335 ∨ n = 2895621 ∨ n = 2919736 ∨ n = 6471003 ∨
      n = 21474181 ∨ n = 48792381 ∨ n = 346700278 ∨ n = 402073903 ∨ n = 1260501229261 ∨
      n = 12864662659597529)

/-- Each of the twenty listed numbers has the property, with explicit binomial witnesses for
both n and n - 1 (a finite check). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 21 ∨ n = 36 ∨ n = 56 ∨ n = 253 ∨ n = 496 ∨ n = 561 ∨ n = 1771 ∨ n = 2926 ∨
      n = 3655 ∨ n = 5985 ∨ n = 26335 ∨ n = 2895621 ∨ n = 2919736 ∨ n = 6471003 ∨
      n = 21474181 ∨ n = 48792381 ∨ n = 346700278 ∨ n = 402073903 ∨ n = 1260501229261 ∨
      n = 12864662659597529) →
    (_root_.OMA.S_oeis_a298472.IsNontrivialBinomial n ∧ _root_.OMA.S_oeis_a298472.IsNontrivialBinomial (n - 1))

set_option maxRecDepth 100000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨7, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨6, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨9, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨7, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨8, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨11, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨23, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨10, 5, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨32, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨12, 4, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨34, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨16, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨23, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨60, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨77, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨27, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨86, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨29, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨21, 4, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨34, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨230, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨22, 5, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨2407, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨260, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨2417, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨93, 4, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨3598, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨62, 5, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨6554, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨28, 11, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨9879, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨665, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨26333, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨135, 5, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨28358, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨139, 5, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨1587767, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨19630, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩
  · exact ⟨⟨425779, 3, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩,
      ⟨160403633, 2, by norm_num, by norm_num, by norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial]⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a298472.main := by
  intro h1 h2
  ext n
  simp only [_root_.OMA.S_oeis_a298472.terms, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a298472_R1
