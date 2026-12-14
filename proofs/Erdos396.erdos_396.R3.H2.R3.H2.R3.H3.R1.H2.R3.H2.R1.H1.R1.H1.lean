import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1

-- Credit: @Oceanswave

/-!
# Carry criterion for prime divisibility of central binomial coefficients

By Kummer's theorem (`Nat.Prime.emultiplicity_choose'`), a base-`p` carry in `v + v` at place
`j ≥ 1` (`p ^ j ≤ 2 * (v % p ^ j)`) contributes at least `1` to `emultiplicity p v.centralBinom`,
hence `p ∣ v.centralBinom`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro p v j hp hj hc
  set b : ℕ := max (Nat.log p (v + v)) j + 1
  have hnb : Nat.log p (v + v) < b := Nat.lt_succ_of_le (le_max_left _ _)
  have hmem : j ∈ (Finset.Ico 1 b).filter (fun i => p ^ i ≤ v % p ^ i + v % p ^ i) :=
    (Finset.mem_filter).mpr
      ⟨(Finset.mem_Ico).mpr ⟨hj, Nat.lt_succ_of_le (le_max_right _ _)⟩, by omega⟩
  have hpos : 1 ≤ ((Finset.Ico 1 b).filter (fun i => p ^ i ≤ v % p ^ i + v % p ^ i)).card :=
    (Finset.card_pos).mpr ⟨j, hmem⟩
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul, ← pow_one p, pow_dvd_iff_le_emultiplicity,
    hp.emultiplicity_choose' hnb]
  exact_mod_cast hpos
