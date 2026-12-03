import FormalConjectures.OEIS.«191004»

-- Reduction OeisA191004.conjecture_2.R2 of Representations of $n = p + q + (n \bmod 2)q$ with Jacobi symbol constraints — conjecture 2
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_OeisA191004_conjecture_2_R2

/-- The underlying Lemoine problem with the prime `q` coprime to `m`. -/
def H1 : Prop :=
  ∀ m : ℕ, 64 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    ((Finset.Icc 2 (m / 2)).filter fun q =>
      q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m).Nonempty

/-- When there are coprime Lemoine representations, the sum of the
nonempty-subset character contributions cannot cancel the untwisted count. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 < m → Odd m → m ∉ ({105, 247, 255, 1105} : Finset ℕ) →
    let candidates := (Finset.Icc 2 (m / 2)).filter fun q =>
      q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m
    candidates.Nonempty → -(candidates.card : ℤ) <
      ∑ factors ∈ m.primeFactors.powerset.erase ∅,
        ∑ q ∈ candidates, ∏ r ∈ factors, jacobiSym (q : ℤ) r

lemma exists_all_one_of_positive_sum {α β : Type*} [DecidableEq β]
    (A : Finset α) (B : Finset β) (χ : α → β → ℤ)
    (sign : ∀ a ∈ A, ∀ b ∈ B, χ a b = 1 ∨ χ a b = -1)
    (positive : 0 < ∑ S ∈ B.powerset, ∑ a ∈ A, ∏ b ∈ S, χ a b) :
    ∃ a ∈ A, ∀ b ∈ B, χ a b = 1 := by
  classical
  by_contra! failed
  have zero (a : α) (ha : a ∈ A) : ∑ S ∈ B.powerset, ∏ b ∈ S, χ a b = 0 := by
    rw [← Finset.prod_one_add]
    obtain ⟨b, hb, hne⟩ := failed a ha
    exact Finset.prod_eq_zero hb (by simp [(sign a ha b hb).resolve_left hne])
  rw [Finset.sum_comm, Finset.sum_eq_zero zero] at positive
  exact (lt_irrefl 0) positive

theorem main : H1 → H2 → type_of% @OeisA191004.conjecture_2 := by
  intro untwisted cancellation m hm odd allowed
  let candidates := (Finset.Icc 2 (m / 2)).filter fun q =>
    q.Prime ∧ (m - 2 * q).Prime ∧ Nat.Coprime q m
  have bias : -(candidates.card : ℤ) < ∑ factors ∈ m.primeFactors.powerset.erase ∅,
      ∑ q ∈ candidates, ∏ r ∈ factors, jacobiSym (q : ℤ) r :=
    cancellation m hm odd allowed (untwisted m hm odd allowed)
  have total : 0 < ∑ factors ∈ m.primeFactors.powerset,
      ∑ q ∈ candidates, ∏ r ∈ factors, jacobiSym (q : ℤ) r := by
    have split := Finset.sum_erase_add m.primeFactors.powerset
      (fun factors => ∑ q ∈ candidates, ∏ r ∈ factors, jacobiSym (q : ℤ) r)
      (Finset.empty_mem_powerset m.primeFactors)
    simp only [Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one] at split
    omega
  have sign (q : ℕ) (hq : q ∈ candidates) (r : ℕ) (hr : r ∈ m.primeFactors) :
      jacobiSym (q : ℤ) r = 1 ∨ jacobiSym (q : ℤ) r = -1 := by
    have coprime := (Finset.mem_filter.mp hq).2.2.2
    have small : Nat.Coprime q r := coprime.of_dvd_right (Nat.dvd_of_mem_primeFactors hr)
    exact jacobiSym.eq_one_or_neg_one (by simpa [Int.gcd_natCast_natCast] using small)
  obtain ⟨q, hq, signs⟩ := exists_all_one_of_positive_sum candidates m.primeFactors _ sign total
  obtain ⟨range, primeQ, primeP, _⟩ := Finset.mem_filter.mp hq
  have bound : q ≤ m / 2 := (Finset.mem_Icc.mp range).2
  exact ⟨m - 2 * q, q, primeP, primeQ, by omega, signs⟩

end OMA.R_OeisA191004_conjecture_2_R2
