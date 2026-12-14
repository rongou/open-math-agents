import OMAStatements.S_oeis_a046052

-- Reduction oeis-a046052.R1 of A046052: Number of prime factors of Fermat number F(n).
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- A descent at a known index does not exist: OEIS A046052 lists a(0..11) = 1,1,1,1,1,2,2,2,2,3,4,5,
-- nondecreasing, and a(12) is not published (F12 = 2^4096 + 1 is composite: 114689, 26017793,
-- 63766529, 190274191361, 1256132134125569 and further factors, with a large cofactor), so there
-- is no witness to hand. The reduction is the standard argument in the direction that matters:
-- H1 asks for a Fermat prime at an index at least 6, with F(n-1) composite. F(n) prime gives
-- a(n) = 1, F(n-1) composite gives a(n-1) >= 2, so m = n-1 is a descent witness. H1 is an
-- open, concrete, checkable claim (finding a large Fermat prime), not a weakening of the target.
-- H2 is the base fact that starts the sequence off: F(5) = 641 * 6700417, so a(5) = 2.

namespace OMA.R_oeis_a046052_R1

def H1 : Prop :=
  ∃ n : ℕ, 6 ≤ n ∧ Nat.Prime (OMA.S_oeis_a046052.fermat n) ∧
    ¬ Nat.Prime (OMA.S_oeis_a046052.fermat (n - 1))

def H2 : Prop := 2 ≤ OMA.S_oeis_a046052.a 5

/-- (i) A prime has exactly one prime factor, counted with multiplicity. -/
private theorem len_one_of_prime {p : ℕ} (hp : Nat.Prime p) :
    p.primeFactorsList.length = 1 := by
  rw [Nat.primeFactorsList_prime hp]
  simp

/-- (ii) A number at least 2 that is not prime has at least two prime factors counted with
multiplicity: its factor list is nonempty (since 1 < k), and a one-element list would force
k to be equal to that prime. -/
private theorem len_ge_two_of_not_prime (k : ℕ) (h2 : 2 ≤ k) (hnp : ¬ k.Prime) :
    2 ≤ k.primeFactorsList.length := by
  have hk0 : k ≠ 0 := by omega
  have hprod : k.primeFactorsList.prod = k := Nat.prod_primeFactorsList hk0
  obtain ⟨q, rest, hlist⟩ : ∃ q rest, k.primeFactorsList = q :: rest := by
    cases h : k.primeFactorsList with
    | nil => rw [h, List.prod_nil] at hprod; omega
    | cons q rest => exact ⟨q, rest, rfl⟩
  have hq : Nat.Prime q := Nat.prime_of_mem_primeFactorsList (by rw [hlist]; simp)
  cases rest with
  | nil =>
      rw [hlist] at hprod
      simp only [List.prod_cons, List.prod_nil, mul_one] at hprod
      exfalso
      exact hnp (hprod ▸ hq)
  | cons r rest =>
      rw [hlist]
      simp only [List.length_cons]
      omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046052.main := by
  intro h1 _h2
  obtain ⟨n, hn, hp, hnp⟩ := h1
  -- since 1 <= n, the witness m = n - 1 satisfies m + 1 = n
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
  -- a n = 1 because F(n) is prime
  have ha_n : OMA.S_oeis_a046052.a n = 1 := by
    show (OMA.S_oeis_a046052.fermat n).primeFactorsList.length = 1
    rw [Nat.primeFactorsList_prime hp]
    simp
  -- F(n-1) >= 3, so the hypothesis 2 <= k of (ii) applies
  have hge2 : 2 ≤ OMA.S_oeis_a046052.fermat (n - 1) := by
    show 2 ≤ 2 ^ (2 ^ (n - 1)) + 1
    have h1 : 1 ≤ 2 ^ (2 ^ (n - 1)) := Nat.one_le_pow (2 ^ (n - 1)) 2 (by norm_num : 1 ≤ 2)
    omega
  refine ⟨n - 1, ?_⟩
  rw [hsub, ha_n]
  exact Nat.lt_of_lt_of_le (by decide : (1 : ℕ) < 2)
    (len_ge_two_of_not_prime (OMA.S_oeis_a046052.fermat (n - 1)) hge2 hnp)

end OMA.R_oeis_a046052_R1
