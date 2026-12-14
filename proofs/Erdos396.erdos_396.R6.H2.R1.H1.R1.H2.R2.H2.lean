import OMAReductions.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R2

open Finset Nat

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  intro M s hM hs
  refine ⟨4 * s, by omega, M, ?_⟩
  intro T hT n hn hnT
  let b := nthRoot (2 * s) T + 1
  let S := (range (nthRoot s T + 1)).filter fun q =>
    q.Prime ∧ nthRoot (2 * s) T < q ∧ q ∣ n
  change S.card ≤ 4 * s
  have hd : (∏ q ∈ S, q) ∣ n :=
    prod_primes_dvd n (fun q hq => (mem_filter.mp hq).2.1.prime)
      (fun q hq => (mem_filter.mp hq).2.2.2)
  have hb : b ^ S.card ≤ ∏ q ∈ S, q := by
    simpa using (prod_le_prod' (s := S) (f := fun _ => b) (g := fun q => q)
      (fun q hq => (mem_filter.mp hq).2.2.1))
  have hroot : T < b ^ (2 * s) := lt_pow_nthRoot_add_one (by omega) T
  by_contra! hcard
  have hexp : b ^ ((2 * s) * 2) ≤ b ^ S.card :=
    pow_le_pow_right' (by dsimp [b]; omega) (by omega)
  rw [pow_mul, sq] at hexp
  have hprod := hexp.trans (hb.trans (Nat.le_of_dvd hn hd))
  have hsquare : T * T < b ^ (2 * s) * b ^ (2 * s) := Nat.mul_self_lt_mul_self hroot
  exact (Nat.not_lt_of_ge (hprod.trans (hnT.trans (Nat.mul_le_mul_right T hT)))) hsquare
