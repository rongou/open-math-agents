import OMAReductions.R_oeis_a341861_R1
import Mathlib

namespace OMA.Proof_oeis_a341861_R1_H1

private def W73 : ℕ := 40729680599249024150621323470

private def witnessK : ℕ → ℕ
  | 3 => 1 | 5 => 1 | 7 => 2 | 11 => 1 | 13 => 2 | 17 => 3 | 19 => 5
  | 23 => 1 | 29 => 1 | 31 => 5 | 37 => 2 | 41 => 1 | 43 => 2 | 47 => 3
  | 53 => 1 | 59 => 6 | 61 => 3 | 67 => 2 | 71 => 4 | 73 => 2 | 79 => 2
  | 83 => 1 | 89 => 1 | 97 => 2 | 101 => 3 | 103 => 3 | 107 => 3 | 109 => 5
  | 113 => 1 | 127 => 2 | 131 => 1 | 137 => 3 | 139 => 2 | 149 => 4 | 151 => 3
  | 157 => 5 | 163 => 2 | 167 => 7 | 173 => 1 | 179 => 1 | 181 => 3 | 191 => 1
  | 193 => 2 | 197 => 9 | 199 => 2 | 211 => 5 | 223 => 6 | 227 => 12 | 229 => 6
  | 233 => 1 | 239 => 1 | 241 => 3 | 251 => 1 | 257 => 3 | 263 => 3 | 269 => 4
  | 271 => 3 | 277 => 2 | 281 => 1 | 283 => 3 | 293 => 1
  | _ => 0

private def isPrimeWheel (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 || n == 7 then true
  else if n < 121 then Nat.gcd n 210 == 1
  else if n < 6241 then Nat.gcd n W73 == 1
  else false

private lemma dvd_210_of_prime_le_10 : ∀ d : Fin 11, d.val.Prime → d.val ∣ 210 := by
  decide

private lemma dvd_W73_of_prime_le_78 : ∀ d : Fin 79, d.val.Prime → d.val ∣ W73 := by
  decide

private lemma prime_of_coprime_wheel {n W B : ℕ} (hn : 2 ≤ n) (hlt : n < B * B)
    (hdvd : ∀ d : ℕ, d.Prime → d < B → d ∣ W) (hcop : Nat.gcd n W = 1) : n.Prime := by
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hm_prime : n.minFac.Prime := Nat.minFac_prime hne1
  have hm_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hm_lt : n.minFac < B := by
    by_contra hge
    have h1 : B ≤ n.minFac := Nat.le_of_not_lt hge
    have h2 : B * B ≤ n.minFac ^ 2 := by nlinarith
    omega
  have h1 : n.minFac ∣ n := Nat.minFac_dvd n
  have h2 : n.minFac ∣ W := hdvd n.minFac hm_prime hm_lt
  have h3 : n.minFac ∣ Nat.gcd n W := Nat.dvd_gcd h1 h2
  rw [hcop] at h3
  exact hm_prime.ne_one (Nat.dvd_one.mp h3)

private lemma prime_of_isPrimeWheel {n : ℕ} (h : isPrimeWheel n = true) : n.Prime := by
  unfold isPrimeWheel at h
  by_cases h1 : n < 2
  · simp [h1] at h
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : (n == 2 || n == 3 || n == 5 || n == 7) = true
    · simp only [Bool.or_eq_true, beq_iff_eq] at h2
      rcases h2 with ((rfl | rfl) | rfl) | rfl <;> decide
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      by_cases h3 : n < 121
      · simp only [h3, ↓reduceIte, beq_iff_eq] at h
        exact prime_of_coprime_wheel (W := 210) (B := 11) (by omega) (by omega)
          (fun d hd hlt => dvd_210_of_prime_le_10 ⟨d, hlt⟩ hd) h
      · simp only [h3, ↓reduceIte] at h
        by_cases h4 : n < 6241
        · simp only [h4, ↓reduceIte, beq_iff_eq] at h
          exact prime_of_coprime_wheel (W := W73) (B := 79) (by omega) (by omega)
            (fun d hd hlt => dvd_W73_of_prime_le_78 ⟨d, hlt⟩ hd) h
        · simp [h4] at h

private def hasSmallDiv (p : ℕ) : Bool :=
  (List.range 18).any (fun d => 2 ≤ d && d < p && p % d == 0)

private lemma not_prime_of_hasSmallDiv {p : ℕ} (h : hasSmallDiv p = true) : ¬ p.Prime := by
  unfold hasSmallDiv at h
  rw [List.any_eq_true] at h
  rcases h with ⟨d, _, hd⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hd
  rcases hd with ⟨⟨hd2, hdp⟩, hmod⟩
  intro hp
  have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega

private def checkOne (p : ℕ) : Bool :=
  if p < 3 then true
  else if witnessK p == 0 then hasSmallDiv p
  else 1 ≤ witnessK p && 2 * witnessK p * p + 1 < p * p && isPrimeWheel (2 * witnessK p * p + 1)

private lemma checkAllList : (List.range 301).all checkOne = true := by
  decide +kernel

private lemma checkAll (p : ℕ) (hp : p ≤ 300) : checkOne p = true :=
  List.all_eq_true.mp checkAllList p (List.mem_range.mpr (by omega))

end OMA.Proof_oeis_a341861_R1_H1

theorem OMA.solution : OMA.R_oeis_a341861_R1.H1 := by
  intro p hp300 hp_prime hp3
  have hchk := OMA.Proof_oeis_a341861_R1_H1.checkAll p hp300
  unfold OMA.Proof_oeis_a341861_R1_H1.checkOne at hchk
  simp only [show ¬ p < 3 by omega, ↓reduceIte] at hchk
  by_cases hk0 : OMA.Proof_oeis_a341861_R1_H1.witnessK p = 0
  · simp only [hk0, beq_self_eq_true, ↓reduceIte] at hchk
    exact False.elim (OMA.Proof_oeis_a341861_R1_H1.not_prime_of_hasSmallDiv hchk hp_prime)
  · simp only [beq_iff_eq, hk0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hk1, hlt⟩, hpw⟩
    refine ⟨OMA.Proof_oeis_a341861_R1_H1.witnessK p, hk1,
      OMA.Proof_oeis_a341861_R1_H1.prime_of_isPrimeWheel hpw, ?_⟩
    simpa [sq] using hlt
