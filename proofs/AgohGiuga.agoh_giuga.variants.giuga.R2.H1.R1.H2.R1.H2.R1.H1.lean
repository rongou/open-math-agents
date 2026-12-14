-- Credit: @MBimrose
import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1

/-!
# Finite wheel certificates for the Giuga branch `3 ∣ n`, `5 ∤ n`

This is step `AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H2.R1.H2.R1.H1`, the pure
finite-arithmetic half of the wheel bound in
`reductions/AgohGiuga.agoh_giuga.variants.giuga.R2.H1.R1.H2.R1.H2.R1.lean`: three
decidable inequalities over `Finset.range`.

The prime-prefix sum is decided in the kernel through `fastP`, a primality test that
only looks for a divisor in `[2, 173]`.  For `2 ≤ p ≤ 30030` this is equivalent to
`Nat.Prime p`, because a composite `p` has a prime factor `q` with `q * q ≤ p`, hence
`q ≤ 173` (`Nat.minFac_sq_le_self`).  Deciding `Nat.Prime` directly is far too slow for
the 30030 kernel evaluations involved (≈ 5 s each), and `native_decide` is not permitted
by the lint, so the equivalence is proved and the cheap test is what gets decided.
-/

open Finset

namespace OMA

/-- A cheap decidable primality test: no divisor in `[2, 173]` other than the number
itself.  For `2 ≤ p ≤ 30030` this agrees with `Nat.Prime p`. -/
def fastP (p : ℕ) : Bool :=
  (List.range 172).all (fun i => decide (i + 2 = p) || decide (p % (i + 2) ≠ 0))

theorem fastP_spec {p : ℕ} (hp2 : 2 ≤ p) (hp : p ≤ 30030) : fastP p = true ↔ p.Prime := by
  rw [fastP, List.all_eq_true]
  constructor
  · intro h
    by_contra hnp
    have hqprime : (p.minFac).Prime := Nat.minFac_prime (by omega)
    have hqdvd : p.minFac ∣ p := Nat.minFac_dvd p
    have hsq : p.minFac ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
    have hq2 : 2 ≤ p.minFac := hqprime.two_le
    have hle : p.minFac ≤ 173 := by nlinarith
    have hidx : p.minFac - 2 ∈ List.range 172 := List.mem_range.mpr (by omega)
    have hval := h (p.minFac - 2) hidx
    simp only [decide_eq_true_eq, Bool.or_eq_true] at hval
    have hgl : p.minFac - 2 + 2 = p.minFac := by omega
    rw [hgl] at hval
    rcases hval with heq | hnd
    · have : p.minFac = p := heq
      nlinarith
    · exact hnd (Nat.mod_eq_zero_of_dvd hqdvd)
  · intro hpp i hi
    have hi' : i < 172 := List.mem_range.mp hi
    by_cases heq : i + 2 = p
    · simp [heq]
    · have hnd : ¬ (i + 2) ∣ p := fun hd => by
        rcases hpp.eq_one_or_self_of_dvd (i + 2) hd with h1 | h1
        · omega
        · exact heq h1
      have hne : p % (i + 2) ≠ 0 := fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
      simp [heq, hne]

theorem agoh_giuga_wheel_residue_count :
    ((Finset.range 30030).filter (fun r => Nat.Coprime r 30030 ∧ r % 3 = 2)).card ≤ 2880 := by
  set_option maxRecDepth 100000 in
  decide

theorem agoh_giuga_wheel_harmonic :
    (∑ i ∈ Finset.range 2800, (1000000000 / (i+1)+1)) ≤ (8515000000 : ℕ) := by
  set_option maxRecDepth 100000 in
  decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 4000000 in
theorem agoh_giuga_wheel_prime_prefix :
    (∑ p ∈ (Finset.range 30030).filter (fun p =>
      p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29)),
      (1000000000 / p + 1)) ≤ (1085000000 : ℕ) := by
  have hfilter :
      (Finset.range 30030).filter (fun p =>
        p.Prime ∧ (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29))
      = (Finset.range 30030).filter (fun p =>
        (p = 3 ∨ p % 30 = 11 ∨ p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29) ∧ fastP p = true) := by
    refine Finset.filter_congr ?_
    intro p hpr
    have hp30 : p < 30030 := Finset.mem_range.mp hpr
    constructor
    · rintro ⟨hpp, hc⟩
      exact ⟨hc, (fastP_spec hpp.two_le hp30.le).mpr hpp⟩
    · rintro ⟨hc, hf⟩
      have hp2 : 2 ≤ p := by
        rcases hc with rfl | h | h | h | h <;> omega
      exact ⟨(fastP_spec hp2 hp30.le).mp hf, hc⟩
  rw [hfilter]
  decide

end OMA

theorem OMA.solution : OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H1_R1_H2_R1_H2_R1.H1 :=
  ⟨OMA.agoh_giuga_wheel_prime_prefix, OMA.agoh_giuga_wheel_residue_count,
   OMA.agoh_giuga_wheel_harmonic⟩
