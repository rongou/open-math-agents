import OMAStatements.S_oeis_a326381

-- Reduction oeis-a326381.R1 of A326381, restricted to its primes: beta(m) = tau(m)/2 + 1.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a326381_R1

/-- No prime outside 31 and 8191 satisfies the relation (the open core). -/
def H1 : Prop :=
  ∀ p : ℕ, (p.Prime ∧ _root_.OMA.S_oeis_a326381.IsTerm p) → (p = 31 ∨ p = 8191)

/-- Both 31 and 8191 do (a finite check: each is a repdigit in exactly two bases, 2 and 5 for 31
and 2 and 90 for 8191, and each has exactly two divisors). -/
def H2 : Prop :=
  ∀ p : ℕ, (p = 31 ∨ p = 8191) → (p.Prime ∧ _root_.OMA.S_oeis_a326381.IsTerm p)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 4000000 in
lemma h2_true : H2 := by
  intro p hp
  rcases hp with rfl | rfl
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hb : _root_.OMA.S_oeis_a326381.beta 31 = 2 := by decide +kernel
    have hd : (31 : ℕ).divisors.card = 2 := by decide +kernel
    rw [hb, hd]
    norm_num
  · refine ⟨by norm_num, by norm_num, ?_⟩
    have hb : _root_.OMA.S_oeis_a326381.beta 8191 = 2 := by decide +kernel
    have hd : (8191 : ℕ).divisors.card = 2 := by decide +kernel
    rw [hb, hd]
    norm_num

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326381.main := by
  intro h1 h2
  ext p
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 p h, fun h => h2 p h⟩

end OMA.R_oeis_a326381_R1
