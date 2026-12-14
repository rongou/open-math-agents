import OMAStatements.S_mo_152689

-- Reduction mo-152689.R2 of Consecutive averages of sequence (or difference quotients of partial sums) always square
-- Credit: @dnsll0507
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Route K = 4. Call four integers b 0, b 1, b 2, b 3 a good block when every run of k consecutive
terms inside it (1 ≤ k ≤ 4) sums to k times the square of an integer. Wang's example
(47², 23², 23², 47²) shows a good block need not be constant. The two steps say that every good
block is a palindrome (x, y, y, x): H1 gives the outer pair, H2 the inner pair once the outer
pair is known. Overlapping good blocks then force a (n + 1) = a n. K = 3 is not enough:
23², 23², 47² repeated with period 3 has square 1-, 2- and 3-averages.
-/

namespace OMA.R_mo_152689_R2

/-- In a good block of four integers the first and last entries agree. -/
def H1 : Prop :=
  ∀ b : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → n + k ≤ 4 → ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2) →
      b 3 = b 0

/-- In a good block of four integers whose first and last entries agree, the two middle
entries agree. -/
def H2 : Prop :=
  ∀ b : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → n + k ≤ 4 → ∃ m : ℤ, ∑ i ∈ Finset.range k, b (n + i) = k * m ^ 2) →
      b 3 = b 0 → b 2 = b 1

theorem main : H1 → H2 → type_of% @OMA.S_mo_152689.main := by
  intro h1 h2
  refine ⟨4, by norm_num, fun a ha => ?_⟩
  have win : ∀ n, a (n + 3) = a n ∧ a (n + 2) = a (n + 1) := by
    intro n
    have good : ∀ j k : ℕ, 1 ≤ k → j + k ≤ 4 →
        ∃ m : ℤ, ∑ i ∈ Finset.range k, (fun i => a (n + i)) (j + i) = k * m ^ 2 := by
      intro j k hk hjk
      obtain ⟨m, hm⟩ := ha (n + j) k hk (by omega)
      exact ⟨m, by simpa [add_assoc] using hm⟩
    have o := h1 (fun i => a (n + i)) good
    have i := h2 (fun i => a (n + i)) good o
    exact ⟨by simpa using o, by simpa using i⟩
  have step : ∀ n, a (n + 1) = a n := by
    intro n
    obtain ⟨e1, e2⟩ := win n
    obtain ⟨-, e4⟩ := win (n + 1)
    have e4' : a (n + 3) = a (n + 2) := by
      rwa [show n + 1 + 2 = n + 3 by omega, show n + 1 + 1 = n + 2 by omega] at e4
    calc a (n + 1) = a (n + 2) := e2.symm
      _ = a (n + 3) := e4'.symm
      _ = a n := e1
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [step n, ih]

end OMA.R_mo_152689_R2
