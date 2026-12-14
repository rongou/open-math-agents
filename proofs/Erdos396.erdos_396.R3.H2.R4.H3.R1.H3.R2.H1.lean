import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2

import Mathlib

private lemma residue_below {n d p : ℕ} (hd : 0 < d) (hlt : d < p)
    (h : p ∣ n + d) : n % p = p - d := by
  obtain ⟨q, hq⟩ := h
  cases q with
  | zero => simp at hq; omega
  | succ q =>
    rw [Nat.mul_succ] at hq
    have hn : n = p * q + (p - d) := by omega
    rw [hn, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4_H3_R1_H3_R2.H1 := by
  intro K
  let M := 2 ^ (2*K)
  have hK : K < 2^K := Nat.lt_two_pow_self
  have hKM : K < M := hK.trans_le (Nat.pow_le_pow_right (by decide) (show K ≤ 2*K by omega))
  refine ⟨2*M, ?_⟩
  intro a
  let t := M * (a / M + 2)
  have ht : t = M * (a / M) + 2*M := by dsimp [t]; ring
  have ha := Nat.mod_add_div a M
  have hr := Nat.mod_lt a (show 0 < M by positivity)
  let s := t - (a + K + 1)
  have hs : a + s + K + 1 = t := by dsimp [s]; omega
  refine ⟨s, by omega, ?_⟩
  intro j hj e he
  let n := a + s + 1 + j
  let d := K - j
  have hd : 0 < d := by dsimp [d]; omega
  have hdK : d ≤ K := Nat.sub_le _ _
  have hnd : n + d = t := by dsimp [n,d]; omega
  have hdiv (i : ℕ) (hi : i ≤ 2*K) : 2^i ∣ n+d := by
    rw [hnd]
    exact dvd_trans (pow_dvd_pow 2 hi) (dvd_mul_right M _)
  have heK : e ≤ K := by
    by_contra! h
    have hn : 2^K ∣ n := dvd_trans (pow_dvd_pow 2 h.le) he
    have hdd := (Nat.dvd_add_iff_right hn).mpr (hdiv K (by omega))
    have := Nat.le_of_dvd hd hdd
    omega
  change 2^e ∣ n.centralBinom
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.centralBinom_pos n).ne').mpr
  let b := Nat.log 2 (n+n) + 2*K + 1
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul,
    Nat.factorization_choose' Nat.prime_two (b := b) (by dsimp [b]; omega)]
  have hsub : Finset.Ico (K+1) (2*K+1) ⊆
      (Finset.Ico 1 b).filter (fun i => 2^i ≤ n % 2^i + n % 2^i) := by
    intro i hi
    obtain ⟨hil, hiu⟩ := Finset.mem_Ico.mp hi
    have hp : 2 * 2^K ≤ 2^i := by
      simpa [pow_succ, Nat.mul_comm] using Nat.pow_le_pow_right (n := 2) (by decide) hil
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨by omega, by dsimp [b]; omega⟩, ?_⟩
    rw [residue_below hd (by omega : d < 2^i) (hdiv i (by omega))]
    omega
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  omega
