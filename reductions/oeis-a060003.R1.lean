import OMAStatements.S_oeis_a060003

-- Reduction oeis-a060003.R1 of A060003: odd numbers not of the form p + 2 * k ^ 2.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a060003_R1

/-- Every odd number outside the ten listed ones is a prime plus twice a positive square
(the open core; this is the odd Goldbach-Stern problem). -/
def H1 : Prop :=
  ∀ n : ℕ, (Odd n ∧ ¬ _root_.OMA.S_oeis_a060003.Rep n) →
      (n = 1 ∨ n = 3 ∨ n = 17 ∨ n = 137 ∨ n = 227 ∨ n = 977 ∨ n = 1187 ∨ n = 1493 ∨
      n = 5777 ∨ n = 5993)

/-- Each of the ten listed numbers is odd and has no such representation (a finite check:
k is forced below 55, so each case is a primality test on a single number). -/
def H2 : Prop :=
  ∀ n : ℕ,
      (n = 1 ∨ n = 3 ∨ n = 17 ∨ n = 137 ∨ n = 227 ∨ n = 977 ∨ n = 1187 ∨ n = 1493 ∨
      n = 5777 ∨ n = 5993) →
    (Odd n ∧ ¬ _root_.OMA.S_oeis_a060003.Rep n)

/-- Turning the unbounded representation into the bounded test the finite check uses. -/
lemma bridge {n : ℕ}
    (hb : ∀ k : ℕ, 1 ≤ k → 2 * k ^ 2 < n → ¬ (n - 2 * k ^ 2).Prime) :
    ¬ _root_.OMA.S_oeis_a060003.Rep n := by
  rintro ⟨p, k, hp, hk, h⟩
  have hsub : n - 2 * k ^ 2 = p := Nat.sub_eq_of_eq_add h
  have hlt : 2 * k ^ 2 < n := by
    rw [h]
    first
      | exact Nat.lt_add_of_pos_left hp.pos
      | omega
      | simp [hp.pos]
  exact hb k hk hlt (by rw [hsub]; exact hp)

lemma h2_true : H2 := by
  intro n hn
  refine ⟨?_, bridge ?_⟩
  · rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · intro k hk1 hk2
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (have hkb : k < 55 := by nlinarith) <;> interval_cases k <;> norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060003.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a060003_R1
