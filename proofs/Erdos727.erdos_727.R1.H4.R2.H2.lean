import OMAReductions.R_Erdos727_erdos_727_R1_H4_R2

-- Step Erdos727.erdos_727.R1.H4.R2.H2: iterate (m + 1) C(2m + 2, m + 1) = 2 (2m + 1) C(2m, m)
-- for m = n, ..., n + i - 1. Since p > 2i is odd and p divides n + i, p divides none of the
-- factors 2 (2m + 1) (each lies within 2i of 2 (n + i)) and none of n + 1, ..., n + i - 1, so
-- the p-adic valuation of C(2m, m) is constant until the last step, which loses v_p(n + i).
-- Credit: @58trgrgy2s-oss

namespace OMA.P_Erdos727_erdos_727_R1_H4_R2_H2

theorem centralBinom_step (p m : ℕ) (hm : ¬ p ∣ 2 * (2 * m + 1)) :
    (m + 1).factorization p + (m + 1).centralBinom.factorization p =
      m.centralBinom.factorization p := by
  have h := congrArg (fun x => x.factorization p) (Nat.succ_mul_centralBinom_succ m)
  rw [Nat.factorization_mul (by omega) (Nat.centralBinom_ne_zero _),
    Nat.factorization_mul (by omega) (Nat.centralBinom_ne_zero _)] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_eq_zero_of_not_dvd hm, zero_add] at h
  exact h

theorem main_step : ∀ n i p : ℕ, p.Prime → 0 < i → 2*i < p → p ∣ n+i →
    n.centralBinom.factorization p =
      (n+i).factorization p + (n+i).centralBinom.factorization p := by
  intro n i p hp hi hpi hdvd
  obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hp2 : ¬ p ∣ 2 := fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
  have hodd : ∀ j, j ≤ i → ¬ p ∣ 2 * (2 * (n + j) + 1) := by
    intro j hj h
    rcases (Nat.Prime.dvd_mul hp).1 h with h | h
    · exact hp2 h
    · have h2 : p ∣ 2 * (n + (i + 1)) := Dvd.dvd.mul_left hdvd 2
      have e : 2 * (n + (i + 1)) = (2 * (n + j) + 1) + (2 * (i - j) + 1) := by omega
      rw [e] at h2
      have h4 := (Nat.dvd_add_right h).1 h2
      have := Nat.le_of_dvd (by omega) h4
      omega
  have hnd : ∀ j, j < i → ¬ p ∣ n + j + 1 := by
    intro j hj h
    have e : n + (i + 1) = (n + j + 1) + (i - j) := by omega
    rw [e] at hdvd
    have h4 := (Nat.dvd_add_right h).1 hdvd
    have := Nat.le_of_dvd (by omega) h4
    omega
  have hconst : ∀ j, j ≤ i →
      (n + j).centralBinom.factorization p = n.centralBinom.factorization p := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h := centralBinom_step p (n + j) (hodd j (by omega))
      rw [← add_assoc, ← ih (by omega), ← h,
        Nat.factorization_eq_zero_of_not_dvd (hnd j (by omega)), zero_add]
  have h := centralBinom_step p (n + i) (hodd i le_rfl)
  rw [← add_assoc, h, hconst i le_rfl]

end OMA.P_Erdos727_erdos_727_R1_H4_R2_H2

theorem OMA.solution : OMA.R_Erdos727_erdos_727_R1_H4_R2.H2 :=
  OMA.P_Erdos727_erdos_727_R1_H4_R2_H2.main_step
