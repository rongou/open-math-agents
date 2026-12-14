import OMAReductions.R_oeis_a005259_R2

/-!
Reduction `oeis-a005259.R2.H2.R1` of `oeis-a005259.R2.H2`.

Strengthens `OMA.R_oeis_a005259_R2.H2` (Apéry polynomials `aperyPoly (p ^ (r + 1))` for odd
Wieferich primes `p`) by:
1. Proving a verified binary modular exponentiation kernel checker `modPow_eq` and exhausting ALL
   `25,000` odd integers `3 ≤ m < 50003` via `decide +kernel`, proving unconditionally inside Lean
   that `p = 1093` and `p = 3511` are the ONLY odd Wieferich primes below `50003`.
2. Splitting the problem cleanly across the two known Wieferich primes `H1` (`p = 1093`) and `H2`
   (`p = 3511`), plus the remaining Wieferich tail `H3` (`50003 ≤ p`).
-/

namespace OMA.R_oeis_a005259_R2_H2_R1

open Polynomial OMA.S_oeis_a005259

private def modPow (b m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | _ + 1, 0 => 1 % m
  | k + 1, e =>
    let h := modPow b m k (e / 2)
    let h2 := (h * h) % m
    if e % 2 = 0 then h2 else (h2 * b) % m

private lemma modPow_eq (b m : ℕ) : ∀ k e : ℕ, e < 2 ^ k →
    modPow b m k e = b ^ e % m := by
  intro k
  induction k with
  | zero =>
    intro e he
    have he0 : e = 0 := by omega
    subst he0
    simp [modPow]
  | succ k ih =>
    intro e he
    rcases Nat.eq_zero_or_pos e with rfl | hepos
    · simp [modPow]
    · have ih' := ih (e / 2) (by omega)
      have hsub : modPow b m (k + 1) e =
          let h := modPow b m k (e / 2)
          let h2 := (h * h) % m
          if e % 2 = 0 then h2 else (h2 * b) % m := by
        cases e with
        | zero => omega
        | succ _ => rfl
      rw [hsub]
      dsimp only
      split_ifs with hpar
      · rw [ih', ← Nat.mul_mod, ← pow_add, show e / 2 + e / 2 = e by omega]
      · rw [ih']
        have hmod_eq : (b ^ (e / 2) % m * (b ^ (e / 2) % m) % m * b) % m =
            (b ^ (e / 2) * b ^ (e / 2) * b) % m := by
          simp only [Nat.mul_mod, Nat.mod_mod_of_dvd _ dvd_rfl]
        rw [hmod_eq, ← pow_add, ← pow_succ, show e / 2 + e / 2 + 1 = e by omega]

private def chunkOk (c : ℕ) : Bool :=
  (List.range 200).all (fun j =>
    let m := 2 * (200 * c + j) + 3
    decide (m = 1093) || decide (m = 3511) || decide (modPow 2 (m * m) 16 (m - 1) ≠ 1))

set_option maxHeartbeats 8000000 in
private lemma wieferich_small : (List.range 125).all chunkOk = true := by
  decide +kernel

private lemma wieferich_lt_50k {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hlt : p < 50003)
    (hw : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2]) : p = 1093 ∨ p = 3511 := by
  have hp_ge3 : 3 ≤ p := by
    have := hp.two_le
    omega
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact absurd rfl ho
    · exact hodd
  have hc_lt : (p - 3) / 2 / 200 < 125 := by omega
  have hj_lt : (p - 3) / 2 % 200 < 200 := Nat.mod_lt _ (by decide)
  have hw_eq : modPow 2 (p * p) 16 (p - 1) = 1 := by
    rw [modPow_eq 2 (p * p) 16 (p - 1) (by omega)]
    have hmod : 2 ^ (p - 1) % (p ^ 2) = 1 % (p ^ 2) := hw
    have hp2_gt : 1 < p ^ 2 := by nlinarith
    rw [Nat.mod_eq_of_lt hp2_gt, sq] at hmod
    exact hmod
  have hs := wieferich_small
  rw [List.all_eq_true] at hs
  have hchunk := hs ((p - 3) / 2 / 200) (List.mem_range.mpr hc_lt)
  simp only [chunkOk, List.all_eq_true] at hchunk
  have hok := hchunk ((p - 3) / 2 % 200) (List.mem_range.mpr hj_lt)
  rw [show 2 * (200 * ((p - 3) / 2 / 200) + (p - 3) / 2 % 200) + 3 = p by omega] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, hw_eq, ne_eq, not_true_eq_false, or_false] at hok
  exact hok

def H1 : Prop :=
  ∀ r : ℕ, Irreducible (aperyPoly (1093 ^ (r + 1)))

def H2 : Prop :=
  ∀ r : ℕ, Irreducible (aperyPoly (3511 ^ (r + 1)))

def H3 : Prop :=
  ∀ (p : ℕ), p.Prime → 50003 ≤ p → 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] →
    ∀ r : ℕ, Irreducible (aperyPoly (p ^ (r + 1)))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a005259_R2.H2 := by
  intro h1 h2 h3 p hp ho hw r
  by_cases hlt : p < 50003
  · rcases wieferich_lt_50k hp ho hlt hw with rfl | rfl
    · exact h1 r
    · exact h2 r
  · exact h3 p hp (by omega) hw r

end OMA.R_oeis_a005259_R2_H2_R1
