import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1

/-! Largest-prime cancellation for the residual cyclotomic balance. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1_H2_R1

/-- Peel off the largest remaining prime in descending order. The terminal
integer has no prime divisor above three, so no larger factor can mask
the next prime to be removed. -/
def H1 : Prop :=
  ∀ (E T : Finset ℕ) (A D : ℕ), 0 < A → 0 < D →
    (∀ p : ℕ, p.Prime → p ∣ D → p ≤ 3) →
    (∀ q ∈ T, q.Prime ∧ 3 < q ∧ q ∉ E) →
    A * (∏ q ∈ T, (q+1)) = D * ∏ q ∈ T, q →
    Relation.ReflTransGen (fun x y : ℕ => ∃ q : ℕ, q.Prime ∧ q ∉ E ∧ q ∣ x ∧ ¬ q^2 ∣ x ∧
      (∀ p : ℕ, p.Prime → p ∣ x → p ≤ q) ∧ y = x / q * (q+1)) A D

/-- Finiteness of successful exponents for the largest-prime iteration
starting at the scaled cyclotomic quotient. -/
def H2 : Prop :=
  let E := ({2,3,5,7,11,13,17,19,43,103,257,617,398581} : Finset ℕ)
  ∃ N : ℕ, ∀ r : ℕ, r.Prime → Odd r → r ≠ 257 →
    Relation.ReflTransGen (fun x y : ℕ => ∃ q : ℕ, q.Prime ∧ q ∉ E ∧ q ∣ x ∧ ¬ q^2 ∣ x ∧
      (∀ p : ℕ, p.Prime → p ∣ x → p ≤ q) ∧ y = x / q * (q+1))
      (((2^(8*r)+1)/257)*2^20) (2^(8*r+1)*2187) → r ≤ N

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1.H2 := by
  intro peel finite
  obtain ⟨N, bound⟩ := finite
  refine ⟨2^(8*N)+1, ?_⟩
  intro r B pr od ex seed T spec bal
  have bpos : 0 < B := by
    by_contra! hz
    have : B = 0 := by omega
    simp [this] at seed
  have path := peel ({2,3,5,7,11,13,17,19,43,103,257,617,398581} : Finset ℕ) T (B*2^20)
    (2^(8*r+1)*2187) (by positivity) (by positivity) (by
      intro p hp hd
      rcases hp.dvd_mul.mp hd with h | h
      · have := hp.dvd_of_dvd_pow h
        exact (Nat.le_of_dvd (by decide : 0 < 2) this).trans (by decide)
      · change p ∣ 3^7 at h
        exact Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h)) (by
      intro q hq
      obtain ⟨prime, off⟩ := spec q hq
      have two := prime.two_le
      refine ⟨prime, ?_, off⟩
      by_contra! small
      interval_cases q <;> simp at off) bal
  have div : (2^(8*r)+1)/257 = B := by rw [seed]; simp
  have hr := bound r pr od ex (by simpa only [div] using path)
  have powle := Nat.pow_le_pow_right (by decide : 0 < 2) (show 8*r ≤ 8*N by omega)
  have fac := Nat.minFac_le bpos
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R2_H2_R1_H2_R1
