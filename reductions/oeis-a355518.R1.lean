import OMAStatements.S_oeis_a355518

-- Reduction oeis-a355518.R1 of A355518: primes not of the form 2p - q with 2p^2 - q^2 prime.
-- Credit: @RicoMinovo
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a355518_R1

/-- Every prime outside the eight listed ones has such a representation (the open core). -/
def H1 : Prop :=
  ∀ n : ℕ, (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n) →
      (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137)

/-- None of the eight listed primes has one (a finite check: q determines p through
n + q = 2 * p, and r >= 2 forces q below an explicit bound). -/
def H2 : Prop :=
  ∀ n : ℕ, (n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 13 ∨ n = 17 ∨ n = 37 ∨ n = 61 ∨ n = 137) → (n.Prime ∧ ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n)

/-- The search needs one variable only: q determines p as (n + q) / 2 and r as 2p^2 - q^2, and
r >= 2 bounds q. The caller supplies the bound B for its own n. -/
lemma bridge {n : ℕ} (B : ℕ)
    (hsearch : ∀ q : ℕ, 2 ≤ q → q ≤ B → (n + q) % 2 = 0 →
      ¬ (q.Prime ∧ ((n + q) / 2).Prime ∧ (2 * ((n + q) / 2) ^ 2 - q ^ 2).Prime))
    (hbound : ∀ p q : ℕ, n + q = 2 * p → q ^ 2 + 2 ≤ 2 * p ^ 2 → q ≤ B) :
    ¬ _root_.OMA.S_oeis_a355518.IsRepresentable n := by
  rintro ⟨p, q, r, hp, hq, hr, h1, h2⟩
  have hpv : (n + q) / 2 = p := by omega
  have hrv : 2 * p ^ 2 - q ^ 2 = r := Nat.sub_eq_of_eq_add h2.symm
  have hineq : q ^ 2 + 2 ≤ 2 * p ^ 2 := by
    have := hr.two_le
    omega
  refine hsearch q hq.two_le (hbound p q h1 hineq) (by omega) ⟨hq, ?_, ?_⟩
  · rw [hpv]; exact hp
  · rw [hpv, hrv]; exact hr

set_option maxHeartbeats 2000000 in
lemma h2_true : H2 := by
  intro n hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨by norm_num, bridge 6 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (2 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 9 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (3 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 14 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (5 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 33 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (13 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 43 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (17 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 91 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (37 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 149 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (61 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]
  · refine ⟨by norm_num, bridge 332 ?_ ?_⟩
    · intro q hq2 hqb hpar
      interval_cases q <;> first | omega | norm_num
    · intro p q heq hineq
      have hsq : 4 * p ^ 2 = (137 + q) ^ 2 := by rw [heq]; ring
      nlinarith [hineq, hsq]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a355518.main := by
  intro h1 h2
  ext n
  simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h1 n h, fun h => h2 n h⟩

end OMA.R_oeis_a355518_R1
