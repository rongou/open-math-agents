import OMAStatements.S_oeis_a263317

-- Reduction oeis-a263317.R1 of A263317: Least prime p > n such that the numbers sigma(k^2)/k^2 (k = 1,...,n) are pairwise incongruent modulo p, where sigma(m) is the sum 
-- Credit: @allgrit
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a263317_R1

open OMA.S_oeis_a263317

private theorem nonzero_cast {k p : ℕ} (hk : 0 < k) (hkp : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro h
  exact (not_le_of_gt hkp) (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp h))

private theorem eq_residue_iff {p i j : ℕ} [Fact p.Prime]
    (hi : 0 < i) (hip : i < p) (hj : 0 < j) (hjp : j < p) :
    s p i = s p j ↔
      (((fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) i * j^2 : ℕ) : ZMod p) = (((fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) j * i^2 : ℕ) : ZMod p) := by
  change ((fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) i : ZMod p) * ((i : ZMod p)^2)⁻¹ =
    ((fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) j : ZMod p) * ((j : ZMod p)^2)⁻¹ ↔ _
  push_cast
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  exact div_eq_div_iff (pow_ne_zero _ (nonzero_cast hi hip)) (pow_ne_zero _ (nonzero_cast hj hjp))

private theorem exists_good_iff {n : ℕ} :
    (∃ p : ℕ, p.Prime ∧ n < p ∧ Good n p) ↔
    ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 n,
      (fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) i * j^2 = (fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) j * i^2 → i = j := by
  constructor
  · rintro ⟨p, hp, hnp, hgood⟩ i hi j hj h
    let _ : Fact p.Prime := ⟨hp⟩
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    apply hgood hi hj
    apply (eq_residue_iff (by omega) (by omega) (by omega) (by omega)).mpr
    exact congrArg (fun t : ℕ => (t : ZMod p)) h
  · intro hsep
    let S := Finset.Icc 1 n
    let B := S.sum (fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) * n^2
    obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max n B + 1)
    have hn : n < p := by have := le_max_left n B; omega
    have hb : B < p := by have := le_max_right n B; omega
    let _ : Fact p.Prime := ⟨hp⟩
    refine ⟨p, hp, hn, ?_⟩
    intro i hi j hj h
    change i ∈ S at hi
    change j ∈ S at hj
    have hi' := Finset.mem_Icc.mp hi
    have hj' := Finset.mem_Icc.mp hj
    have smaller (a b : ℕ) (ha : a ∈ S) (hb' : b ≤ n) : (fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) a * b^2 < p := by
      apply lt_of_le_of_lt _ hb
      apply Nat.mul_le_mul _ (Nat.pow_le_pow_left hb' 2)
      exact Finset.single_le_sum (fun k _ => Nat.zero_le ((fun k : ℕ => ∑ d ∈ (k ^ 2).divisors, d) k)) ha
    apply hsep i hi j hj
    have he := (eq_residue_iff (by omega) (by omega) (by omega) (by omega)).mp h
    have he' := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he
    simpa only [Nat.mod_eq_of_lt (smaller i j hi hj'.2),
      Nat.mod_eq_of_lt (smaller j i hj hi'.2)] using he'

/-- Different positive squares have different rational abundancy indices. -/
def H1 : Prop := ∀ i j : ℕ, 0 < i → 0 < j → (∑ d ∈ (i ^ 2).divisors, d) * j ^ 2 = (∑ d ∈ (j ^ 2).divisors, d) * i ^ 2 → i = j

/-- The product of the strictly positive cross-differences misses a prime in (n,n²).
The max replaces zero and negative directional differences by a neutral factor. -/
def H2 : Prop := ∀ n : ℕ, 2 < n → ∃ p : ℕ, p.Prime ∧ n < p ∧ p < n^2 ∧
  ¬ p ∣ ∏ i ∈ Finset.Icc 1 n, ∏ j ∈ Finset.Icc 1 n, max 1 ((∑ d ∈ (i ^ 2).divisors, d) * j ^ 2 - (∑ d ∈ (j ^ 2).divisors, d) * i ^ 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a263317.main := by
  intro h₁ h₂
  constructor
  · intro n _
    apply exists_good_iff.mpr
    intro i hi j hj
    exact h₁ i j (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hj).1
  · intro n hn
    obtain ⟨p,hp,hnp,hpn,avoid⟩ := h₂ n hn
    refine ⟨p,hp,hnp,hpn,?_⟩
    let _ : Fact p.Prime := ⟨hp⟩
    let S := Finset.Icc 1 n
    let X (i j : ℕ) := (∑ d ∈ (i^2).divisors, d) * j^2
    change ¬ p ∣ ∏ i ∈ S, ∏ j ∈ S, max 1 (X i j - X j i) at avoid
    have ruled (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S)
        (hlt : X j i < X i j) (he : X j i ≡ X i j [MOD p]) : False := by
      have hd := (Nat.modEq_iff_dvd' hlt.le).mp he
      apply avoid
      have hfactor : p ∣ max 1 (X i j-X j i) := by rwa [max_eq_right (by omega)]
      exact (hfactor.trans (Finset.dvd_prod_of_mem (fun t => max 1 (X i t-X t i)) hj)).trans
        (Finset.dvd_prod_of_mem (fun s => ∏ t ∈ S, max 1 (X s t-X t s)) hi)
    intro i hi j hj h
    have hb := Finset.mem_Icc.mp hi
    have hc := Finset.mem_Icc.mp hj
    have hh := (eq_residue_iff (by omega) (by omega) (by omega) (by omega)).mp h
    have hm : X i j ≡ X j i [MOD p] := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hh
    rcases lt_trichotomy (X i j) (X j i) with lt | eq | gt
    · exact (ruled j i hj hi lt hm).elim
    · exact h₁ i j hb.1 hc.1 eq
    · exact (ruled i j hi hj gt hm.symm).elim

end OMA.R_oeis_a263317_R1
