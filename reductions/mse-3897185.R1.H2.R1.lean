import OMAReductions.R_mse_3897185_R1

-- Reduction mse-3897185.R1.H2.R1 of step mse-3897185.R1.H2
-- Credit: @danielrjazz

/-!
Step `R1.H2` asks: for `n ≥ 4`, `n ≡ 1 (mod 3)`, outside the residue classes for `5, 7, 11, 13` and the
`n + 1` test of reduction `R1`, `X n = (n - 1) ^ n + n` is not prime. Proved here, for such `n`:

* Order test at `n + 1`. If a prime `p` divides `n + 1` and the multiplicative order of `-2` modulo `p`
  divides `n`, then `p ∣ X n`: modulo `p`, `n ≡ -1` and `n - 1 ≡ -2`, so `X n ≡ (-2) ^ n - 1 = 0`.
  This strengthens the test of `R1` (there `p - 1 ∣ n`, which the order always divides), and it is an
  infinite family: no finite list of residues contains it.
* Nine more primes. For `q = 17, 19, ..., 47`, `q ∣ X n` as soon as `n mod q (q - 1)` lies in an explicit
  list (Fermat in `ZMod q`, reusing the lemmas of `R1`; each list is checked by the kernel). For moduli
  divisible by `3`, only residues compatible with `n ≡ 1 (mod 3)` are listed.

Every divisor found is proper (`p ≤ n + 1 < X n` and `q ≤ 47 < X n`). What is left is split by parity:
`H1` is the case `n ≡ 4 (mod 6)`, `H2` the case `n ≡ 1 (mod 6)`. Below `20000`, the two new families
remove `797` of the `3901` values of `n` that `R1.H2` leaves open.
-/

namespace OMA.R_mse_3897185_R1_H2_R1

/-- Case `n ≡ 4 (mod 6)` of step `R1.H2`, with the order test and the classes for `17` to `47` removed. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 6 = 4 →
    n % 20 ∉ ({4, 13} : Finset ℕ) →
    n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →
    n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →
    n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ orderOf (-2 : ZMod p) ∣ n) →
    n % 272 ∉ ({4, 9, 16, 91, 109, 131, 145, 152, 181, 246, 268, 270} : Finset ℕ) →
    n % 342 ∉ ({10, 22, 181} : Finset ℕ) →
    n % 506 ∉ ({22, 29, 31, 38, 41, 53, 80, 106, 158, 180, 212, 217, 247, 265, 269, 306, 359, 433, 458, 465, 470, 500} : Finset ℕ) →
    n % 812 ∉ ({6, 28, 65, 81, 143, 193, 194, 273, 312, 382, 412, 421, 467, 468, 471, 487, 654, 765, 788, 792} : Finset ℕ) →
    n % 930 ∉ ({25, 208, 238, 340, 352, 481, 703, 817} : Finset ℕ) →
    n % 1332 ∉ ({448, 685, 958, 1114, 1126, 1168} : Finset ℕ) →
    n % 1640 ∉ ({21, 40, 64, 255, 406, 499, 582, 709, 833, 841, 860, 875, 968, 1019, 1056, 1075, 1086, 1102, 1177, 1226, 1412, 1492, 1585, 1629} : Finset ℕ) →
    n % 1806 ∉ ({22, 49, 61, 241, 343, 622, 760, 925, 964, 976, 1144, 1246} : Finset ℕ) →
    n % 2162 ∉ ({26, 44, 46, 61, 89, 113, 124, 264, 292, 309, 429, 445, 457, 510, 522, 550, 584, 647, 693, 795, 815, 859, 905, 908, 1019, 1025, 1026, 1105, 1107, 1194, 1345, 1373, 1488, 1525, 1526, 1603, 1631, 1762, 1774, 1844, 1876, 1940, 1972, 1989, 2106, 2156} : Finset ℕ) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- Case `n ≡ 1 (mod 6)` of step `R1.H2`, with the same classes removed. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 6 = 1 →
    n % 20 ∉ ({4, 13} : Finset ℕ) →
    n % 42 ∉ ({5, 6, 17, 25, 26, 38} : Finset ℕ) →
    n % 110 ∉ ({3, 6, 10, 18, 61, 65, 74, 97} : Finset ℕ) →
    n % 156 ∉ ({12, 17, 23, 56, 62, 85, 94, 95, 99, 101, 134, 140} : Finset ℕ) →
    (∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ orderOf (-2 : ZMod p) ∣ n) →
    n % 272 ∉ ({4, 9, 16, 91, 109, 131, 145, 152, 181, 246, 268, 270} : Finset ℕ) →
    n % 342 ∉ ({10, 22, 181} : Finset ℕ) →
    n % 506 ∉ ({22, 29, 31, 38, 41, 53, 80, 106, 158, 180, 212, 217, 247, 265, 269, 306, 359, 433, 458, 465, 470, 500} : Finset ℕ) →
    n % 812 ∉ ({6, 28, 65, 81, 143, 193, 194, 273, 312, 382, 412, 421, 467, 468, 471, 487, 654, 765, 788, 792} : Finset ℕ) →
    n % 930 ∉ ({25, 208, 238, 340, 352, 481, 703, 817} : Finset ℕ) →
    n % 1332 ∉ ({448, 685, 958, 1114, 1126, 1168} : Finset ℕ) →
    n % 1640 ∉ ({21, 40, 64, 255, 406, 499, 582, 709, 833, 841, 860, 875, 968, 1019, 1056, 1075, 1086, 1102, 1177, 1226, 1412, 1492, 1585, 1629} : Finset ℕ) →
    n % 1806 ∉ ({22, 49, 61, 241, 343, 622, 760, 925, 964, 976, 1144, 1246} : Finset ℕ) →
    n % 2162 ∉ ({26, 44, 46, 61, 89, 113, 124, 264, 292, 309, 429, 445, 457, 510, 522, 550, 584, 647, 693, 795, 815, 859, 905, 908, 1019, 1025, 1026, 1105, 1107, 1194, 1345, 1373, 1488, 1525, 1526, 1603, 1631, 1762, 1774, 1844, 1876, 1940, 1972, 1989, 2106, 2156} : Finset ℕ) →
    ¬ Nat.Prime ((n - 1) ^ n + n)

/-- A prime `p` dividing `n + 1` such that the order of `-2` modulo `p` divides `n` divides `X n`. -/
lemma dvd_of_ord (p n : ℕ) (hn : 1 ≤ n) (h1 : p ∣ n + 1) (h2 : orderOf (-2 : ZMod p) ∣ n) :
    p ∣ (n - 1) ^ n + n := by
  rw [← CharP.cast_eq_zero_iff (ZMod p) p]
  have hc : (n : ZMod p) = -1 := by
    have h0 : ((n + 1 : ℕ) : ZMod p) = 0 := (CharP.cast_eq_zero_iff (ZMod p) p _).2 h1
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hb : ((n - 1 : ℕ) : ZMod p) = -2 := by
    rw [Nat.cast_sub hn, hc]; ring
  rw [Nat.cast_add, Nat.cast_pow, hb, hc, orderOf_dvd_iff_pow_eq_one.mp h2]
  ring

/-- Residue-list test with the check done in `ℕ` (fast in the kernel), then moved to `ZMod q`. -/
lemma dvd_of_res_nat (q M n : ℕ) (hq : q.Prime) (hM : q * (q - 1) = M) (hn : 1 ≤ n)
    (S : Finset ℕ) (hS : ∀ r ∈ S, 0 < r ∧ ((r - 1) ^ r + r) % q = 0)
    (hmem : n % M ∈ S) : q ∣ (n - 1) ^ n + n := by
  subst hM
  obtain ⟨hr, hc⟩ := hS _ hmem
  have hz : (((n % (q * (q - 1)) - 1) ^ (n % (q * (q - 1))) + n % (q * (q - 1)) : ℕ) : ZMod q) = 0 :=
    (CharP.cast_eq_zero_iff (ZMod q) q _).2 (Nat.dvd_of_mod_eq_zero hc)
  rw [Nat.cast_add, Nat.cast_pow, Nat.cast_sub (by omega), Nat.cast_one] at hz
  exact OMA.R_mse_3897185_R1.dvd_of_res_one q n _ hq hn rfl hr hz

theorem main : H1 → H2 → OMA.R_mse_3897185_R1.H2 := by
  intro h1 h2 n hn h3 h20 h42 h110 h156 _hP hX
  have hb := OMA.R_mse_3897185_R1.big n hn
  have kill : ∀ q, 2 ≤ q → q < (n - 1) ^ n + n → q ∣ (n - 1) ^ n + n → False :=
    fun q hq2 hq h => Nat.not_prime_of_dvd_of_lt h hq2 hq hX
  by_cases h17 : n % 272 ∈ ({4, 9, 16, 91, 109, 131, 145, 152, 181, 246, 268, 270} : Finset ℕ)
  · exact kill 17 (by norm_num) (by omega)
      (dvd_of_res_nat 17 272 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h17)
  by_cases h19 : n % 342 ∈ ({10, 22, 181} : Finset ℕ)
  · exact kill 19 (by norm_num) (by omega)
      (dvd_of_res_nat 19 342 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h19)
  by_cases h23 : n % 506 ∈ ({22, 29, 31, 38, 41, 53, 80, 106, 158, 180, 212, 217, 247, 265, 269, 306, 359, 433, 458, 465, 470, 500} : Finset ℕ)
  · exact kill 23 (by norm_num) (by omega)
      (dvd_of_res_nat 23 506 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h23)
  by_cases h29 : n % 812 ∈ ({6, 28, 65, 81, 143, 193, 194, 273, 312, 382, 412, 421, 467, 468, 471, 487, 654, 765, 788, 792} : Finset ℕ)
  · exact kill 29 (by norm_num) (by omega)
      (dvd_of_res_nat 29 812 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h29)
  by_cases h31 : n % 930 ∈ ({25, 208, 238, 340, 352, 481, 703, 817} : Finset ℕ)
  · exact kill 31 (by norm_num) (by omega)
      (dvd_of_res_nat 31 930 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h31)
  by_cases h37 : n % 1332 ∈ ({448, 685, 958, 1114, 1126, 1168} : Finset ℕ)
  · exact kill 37 (by norm_num) (by omega)
      (dvd_of_res_nat 37 1332 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h37)
  by_cases h41 : n % 1640 ∈ ({21, 40, 64, 255, 406, 499, 582, 709, 833, 841, 860, 875, 968, 1019, 1056, 1075, 1086, 1102, 1177, 1226, 1412, 1492, 1585, 1629} : Finset ℕ)
  · exact kill 41 (by norm_num) (by omega)
      (dvd_of_res_nat 41 1640 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h41)
  by_cases h43 : n % 1806 ∈ ({22, 49, 61, 241, 343, 622, 760, 925, 964, 976, 1144, 1246} : Finset ℕ)
  · exact kill 43 (by norm_num) (by omega)
      (dvd_of_res_nat 43 1806 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h43)
  by_cases h47 : n % 2162 ∈ ({26, 44, 46, 61, 89, 113, 124, 264, 292, 309, 429, 445, 457, 510, 522, 550, 584, 647, 693, 795, 815, 859, 905, 908, 1019, 1025, 1026, 1105, 1107, 1194, 1345, 1373, 1488, 1525, 1526, 1603, 1631, 1762, 1774, 1844, 1876, 1940, 1972, 1989, 2106, 2156} : Finset ℕ)
  · exact kill 47 (by norm_num) (by omega)
      (dvd_of_res_nat 47 2162 n (by norm_num) (by norm_num) (by omega) _ (by decide +kernel) h47)
  have hord : ∀ p : ℕ, p.Prime → Odd p → p ∣ n + 1 → ¬ orderOf (-2 : ZMod p) ∣ n := by
    intro p hp _ hd ho
    have hle : p ≤ n + 1 := Nat.le_of_dvd (by omega) hd
    exact kill p hp.two_le (by omega) (dvd_of_ord p n (by omega) hd ho)
  have h6 : n % 6 = 4 ∨ n % 6 = 1 := by omega
  rcases h6 with h | h
  · exact h1 n hn h h20 h42 h110 h156 hord h17 h19 h23 h29 h31 h37 h41 h43 h47 hX
  · exact h2 n hn h h20 h42 h110 h156 hord h17 h19 h23 h29 h31 h37 h41 h43 h47 hX

end OMA.R_mse_3897185_R1_H2_R1
