import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1

private theorem core_sum_eq_gen {k h : ℕ} (hk : 2 ≤ k) (hh : 2 ≤ h) :
    (∏ q ∈ (19 ^ k * 181 ^ h : ℕ).primeFactors,
      (1 + q ^ (19 ^ k * 181 ^ h : ℕ).factorization q)) = (1 + 19 ^ k) * (1 + 181 ^ h) := by
  have p19 : Nat.Prime 19 := by norm_num
  have p181 : Nat.Prime 181 := by norm_num
  have hk0 : k ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  have h19 : (19 : ℕ) ^ k ≠ 0 := pow_ne_zero k (by decide)
  have h181 : (181 : ℕ) ^ h ≠ 0 := pow_ne_zero h (by decide)
  have hs : (19 ^ k * 181 ^ h : ℕ).primeFactors = ({19, 181} : Finset ℕ) := by
    rw [Nat.primeFactors_mul h19 h181, Nat.primeFactors_prime_pow hk0 p19,
      Nat.primeFactors_prime_pow hh0 p181, Finset.singleton_union]
  have hf : (19 ^ k * 181 ^ h : ℕ).factorization =
      Finsupp.single 19 k + Finsupp.single 181 h := by
    rw [Nat.factorization_mul h19 h181, p19.factorization_pow, p181.factorization_pow]
  rw [hs, Finset.prod_pair (by decide : (19 : ℕ) ≠ 181)]
  simp only [hf, Finsupp.add_apply, Finsupp.single_apply, if_true,
    if_neg (by decide : (19 : ℕ) ≠ 181), if_neg (by decide : (181 : ℕ) ≠ 19), add_zero, zero_add]

private theorem balance_of_test_gen {k h a : ℕ} {S : Finset ℕ}
    (hk : 2 ≤ k) (hh : 2 ≤ h) (ha : 0 < a)
    (hp : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * (19 ^ k * 181 ^ h))
    (E : (∏ q ∈ (2 ^ a * (19 ^ k * 181 ^ h)).primeFactors,
        (1 + q ^ (2 ^ a * (19 ^ k * 181 ^ h)).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * (19 ^ k * 181 ^ h))) * (∏ p ∈ S, p)) :
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ (∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ)) ∧
    (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
      2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) := by
  have hc_odd : Odd (19 ^ k * 181 ^ h) :=
    ((by decide : Odd 19).pow).mul ((by decide : Odd 181).pow)
  have hc0 : 19 ^ k * 181 ^ h ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (by decide)) (pow_ne_zero h (by decide))
  have h2 : 2 ∣ 2 ^ a * (19 ^ k * 181 ^ h) := (dvd_pow_self 2 ha.ne').mul_right _
  have hps : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hS =>
    ⟨(hp p hS).1, fun he => (hp p hS).2 (he.symm ▸ h2)⟩
  have hout : ∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ) := by
    intro p hm hx
    have hd : p ∣ 19 ^ k * 181 ^ h := by
      rcases Finset.mem_insert.mp hx with rfl | hhx
      · exact (dvd_pow_self 19 (by omega : k ≠ 0)).mul_right _
      · rw [Finset.mem_singleton.mp hhx]
        exact (dvd_pow_self 181 (by omega : h ≠ 0)).mul_left _
    exact (hp p hm).2 (hd.mul_left _)
  rw [Core19181.sigma_power_two_times ha hc_odd hc0, core_sum_eq_gen hk hh] at E
  have eprod : (∏ p ∈ S, (1 + p)) = ∏ p ∈ S, (p + 1) :=
    Finset.prod_congr rfl (fun p _ => Nat.add_comm 1 p)
  rw [eprod] at E
  refine ⟨hps, hout, ?_⟩
  calc
    _ = (2 * (2 ^ a * (19 ^ k * 181 ^ h))) * (∏ p ∈ S, p) := E
    _ = _ := by rw [pow_succ (2 : ℕ) a]; ac_rfl

def H1 : Prop :=
  ∀ k h : ℕ, Even k → 4 ≤ k → Even h → 2 ≤ h → ∃ B : ℕ,
    ∀ a : ℕ, a % 4 = 2 → 18 ≤ a → ∀ S : Finset ℕ,
      (∀ p ∈ S, p.Prime ∧ p ≠ 2) → (∀ p ∈ S, p ∉ ({19, 181} : Finset ℕ)) →
      (2 ^ a + 1) * ((1 + 19 ^ k) * (1 + 181 ^ h)) * (∏ p ∈ S, (p + 1)) =
        2 ^ (a + 1) * (19 ^ k * 181 ^ h) * (∏ p ∈ S, p) → S.card ≤ B

def H2 : Prop :=
  ∀ C D B : ℕ, 0 < C → 0 < D →
    {a : ℕ | ∃ S : Finset ℕ, S.card ≤ B ∧ (∀ p ∈ S, 0 < p) ∧
      (2 ^ a + 1) * D * (∏ p ∈ S, (p + 1)) =
        2 ^ (a + 1) * C * (∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3.H2 := by
  intro size fin k h ek hk eh hh
  obtain ⟨B, hB⟩ := size k h ek hk eh hh
  apply (fin (19 ^ k * 181 ^ h) ((1 + 19 ^ k) * (1 + 181 ^ h)) B
    (by positivity) (by positivity)).subset
  rintro a ⟨ha, hlo, S, _, _, hp, he⟩
  obtain ⟨hs, hout, eqn⟩ := balance_of_test_gen (by omega : 2 ≤ k) hh
    (by omega : 0 < a) hp he
  exact ⟨S, hB a ha hlo S hs hout eqn, fun p hm => (hs p hm).1.pos, eqn⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1
