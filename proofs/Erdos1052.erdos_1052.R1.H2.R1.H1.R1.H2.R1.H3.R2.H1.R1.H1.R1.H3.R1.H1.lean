import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1

/- References:
Édouard Lucas, Lucas primality test (1891), https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LucasPrimality.html.
usjpin, Reduction of the odd prime factors of the exponent for z = 5, 2026, https://github.com/lefttosolve2/open-math-agents/pull/98577.
Repository sibling certificate, 2026, proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R2.H1.R1.H1.R1.H2.R1.H1.lean.
-/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1
  (closed_of dvd_of_odd_factor dvd_split3)

private theorem prime_95110361 : Nat.Prime 95110361 := by
  apply lucas_primality _ (3 : ZMod 95110361)
  · reduce_mod_char
  · intro q hq hd
    rw [show (95110361 : ℕ) - 1 = 2 ^ 3 * (5 * (59 * (191 * 211))) by norm_num] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with h2 | h5 | h59 | h191 | h211
    · have eq := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2)
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp h5
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 59)).mp h59
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 191)).mp h191
      subst q
      reduce_mod_char
      decide
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 211)).mp h211
      subst q
      reduce_mod_char
      decide

private theorem dvd_two_pow_422_add_one : 95110361 ∣ (2 ^ (2 * 211) + 1 : ℕ) := by
  exact dvd_split3 (c := 95110361) (a := 141) (b := 141) (d := 140) (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hu _ _ _ _ _ ha4 h211 _ _ hclean _ _ _
  have hD : 2 ^ (2 * 211) + 1 ∣ 2 ^ padicValNat 2 n + 1 :=
    dvd_of_odd_factor ha4 (by norm_num) h211
  obtain ⟨P, seed, _, residue⟩ := closed_of hn hu hclean hD
  have hp : 95110361 ∈ P :=
    seed 95110361 prime_95110361 (by norm_num) (by norm_num) dvd_two_pow_422_add_one
  exact (residue 95110361 hp (by norm_num)).elim
