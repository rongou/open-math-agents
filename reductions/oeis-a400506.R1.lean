import OMAStatements.S_oeis_a400506

-- Reduction oeis-a400506.R1 of A400506: arbitrary witnesses, least witnesses, and quotient squeeze.
-- Credit: @EN1AK
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a400506_R1

open Filter Finset
open scoped Topology BigOperators
open OMA.S_oeis_a400506

/-- Arbitrary witnesses suffice: their sum is small and the first one has the asserted density.
Unlike the final statement, the witnesses need not be least divisors. -/
def H1 : Prop :=
  ∃ u v : ℕ → ℕ,
    (u 1 = 1 ∧ ∀ n > 1, 0 < u n ∧ u n ∣ OMA.S_oeis_a400506.primorial n ∧
      Nat.Prime (OMA.S_oeis_a400506.primorial n / u n - u n)) ∧
    (∀ n > 0, 0 < v n ∧ v n ∣ OMA.S_oeis_a400506.primorial n ∧
      Nat.Prime (OMA.S_oeis_a400506.primorial n / v n + v n)) ∧
    (∀ n > 0, u n + v n < 2 * Nat.nth Nat.Prime (n - 1)) ∧
      Tendsto (fun N : ℕ =>
        (∑ i ∈ range N, (u (i + 1) : ℝ)) /
          (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0)

/-- Pointwise smaller nonnegative sequences have smaller quotients, so the density estimate can
be transferred from an arbitrary witness to the least one by squeezing. -/
def H2 : Prop :=
  ∀ u a : ℕ → ℕ, (∀ n, 0 < n → a n ≤ u n) →
    Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, (u (i + 1) : ℝ)) /
        (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0) →
    Tendsto (fun N : ℕ =>
      (∑ i ∈ range N, (a (i + 1) : ℝ)) /
        (∑ i ∈ range N, (Nat.nth Nat.Prime i : ℝ))) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400506.main := by
  rintro ⟨u, v, hu, hv, huv, hlim⟩ hsqueeze
  let M (n : ℕ) : Set ℕ := {d | 0 < d ∧ d ∣ OMA.S_oeis_a400506.primorial n ∧
    Nat.Prime (OMA.S_oeis_a400506.primorial n / d - d)}
  let P (n : ℕ) : Set ℕ := {d | 0 < d ∧ d ∣ OMA.S_oeis_a400506.primorial n ∧
    Nat.Prime (OMA.S_oeis_a400506.primorial n / d + d)}
  let a : ℕ → ℕ := fun n => if n = 1 then 1 else sInf (M n)
  let b : ℕ → ℕ := fun n => sInf (P n)
  have hM (n : ℕ) (hn : 1 < n) : (M n).Nonempty := by
    exact ⟨u n, hu.2 n hn⟩
  have hP (n : ℕ) (hn : 0 < n) : (P n).Nonempty := by
    exact ⟨v n, hv n hn⟩
  have ha_le (n : ℕ) (hnpos : 0 < n) : a n ≤ u n := by
    by_cases hn : n = 1
    · subst n
      simp only [a, if_pos rfl]
      exact hu.1.ge
    · have hn' : 1 < n := by omega
      simp only [a, if_neg hn]
      exact Nat.sInf_le (hu.2 n hn')
  have hb_le (n : ℕ) (hn : 0 < n) : b n ≤ v n := by
    exact Nat.sInf_le (hv n hn)
  have ha_mem (n : ℕ) (hn : 1 < n) : a n ∈ M n := by
    simp only [a, if_neg (by omega : n ≠ 1)]
    exact Nat.sInf_mem (hM n hn)
  have hb_mem (n : ℕ) (hn : 0 < n) : b n ∈ P n := by
    exact Nat.sInf_mem (hP n hn)
  refine ⟨a, b, by simp [a], ?_, ?_, ?_⟩
  · intro n hn
    refine ⟨?_, ?_⟩
    · change a n ∈ M n
      exact ha_mem n hn
    · intro d hd
      change d ∈ M n at hd
      simp only [a, if_neg (by omega : n ≠ 1)]
      exact Nat.sInf_le hd
  · intro n hn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change b n ∈ P n
      exact hb_mem n hn
    · intro d hd
      change d ∈ P n at hd
      exact Nat.sInf_le hd
    · have ha' := ha_le n hn
      have hb' := hb_le n hn
      have huv' := huv n hn
      omega
  · exact hsqueeze u a ha_le hlim

end OMA.R_oeis_a400506_R1
