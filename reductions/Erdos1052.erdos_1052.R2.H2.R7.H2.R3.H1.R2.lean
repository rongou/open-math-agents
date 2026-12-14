import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R2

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

private theorem core_support_gen {k h : ℕ} (p : ℕ) (hp : p.Prime)
    (hd : p ∣ 19 ^ k * 181 ^ h) : p ∈ ({19, 181} : Finset ℕ) := by
  rcases hp.dvd_mul.mp hd with hh1 | hh2
  · exact Finset.mem_insert.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp
      (hp.dvd_of_dvd_pow hh1)))
  · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr
      ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp (hp.dvd_of_dvd_pow hh2))))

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

private theorem S_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N)
    (hd : c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1)) : c ∈ P := by
  rw [E] at hd
  rcases (Nat.Prime.dvd_mul hc).mp hd with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hc (hP p hp).1).mp hcp]

private theorem S_sq {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ∉ N) :
    ¬ c * c ∣ (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by
  intro hd
  have hcP : c ∈ P := S_mem hP hK E hc hc2 hcz ((dvd_mul_right c c).trans hd)
  rw [E, ← Finset.mul_prod_erase P (fun p => p) hcP, mul_left_comm] at hd
  have h1 : c ∣ 2 ^ (m + 1) * K * ∏ p ∈ P.erase c, p := Nat.dvd_of_mul_dvd_mul_left hc.pos hd
  rcases (Nat.Prime.dvd_mul hc).mp h1 with h | h
  · rcases (Nat.Prime.dvd_mul hc).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h)) hc2
    · exact absurd (hK c hc h) hcz
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hc (hP p (Finset.mem_of_mem_erase hp)).1).mp hcp
    exact (Finset.ne_of_mem_erase hp) this.symm

private theorem facts_gen {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, c ∣ p + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ 2 ^ m + 1 → ∀ p ∈ P, ¬ c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → ∀ p ∈ P, ¬ c * c ∣ p + 1) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → c ∈ P) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ N → c ∣ K' → ∀ p ∈ P, ¬ c ∣ p + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hcz p hp hd
    exact S_mem hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_right _).mul_right _)
  · intro c hc hc2 hcz p hp p' hp' hd hd'
    by_contra hne
    apply S_sq hP hK E hc hc2 hcz
    have hsub : ({p, p'} : Finset ℕ) ⊆ P := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hp
      · rw [Finset.mem_singleton.mp hx]; exact hp'
    have h1 : (p + 1) * (p' + 1) ∣ ∏ x ∈ P, (x + 1) := by
      have := Finset.prod_dvd_prod_of_subset _ _ (fun x => x + 1) hsub
      rwa [Finset.prod_pair hne] at this
    exact ((mul_dvd_mul hd hd').trans h1).mul_left _
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left K'
    have e : K' * ((2 ^ m + 1) * ∏ p ∈ P, (p + 1)) = (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) := by ring
    rwa [e] at h
  · intro c hc hc2 hcz p hp hd
    exact S_sq hP hK E hc hc2 hcz
      ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)
  · intro c hc hc2 hcz hd
    exact S_mem hP hK E hc hc2 hcz ((hd.mul_left _).mul_right _)
  · intro c hc hc2 hcz hd p hp hd'
    apply S_sq hP hK E hc hc2 hcz
    have h := (mul_dvd_mul hd (hd'.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp))).mul_left (2 ^ m + 1)
    rwa [← mul_assoc] at h

private theorem seed_five {a : ℕ} (ha : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  apply (ZMod.natCast_eq_zero_iff _ 5).mp
  push_cast
  rw [show a = 4 * (a / 4) + 2 by omega, pow_add, pow_mul, show (2 : ZMod 5) ^ 4 = 1 by decide, one_pow]
  decide

def H1 : Prop :=
  ∀ h : ℕ, 4 ≤ h → h % 4 = 2 → ∃ B : ℕ, ∀ a : ℕ, a % 4 = 2 → 18 ≤ a →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ∉ ({3, 5, 8191, 16381, 19, 181} : Finset ℕ)) →
      23724032 * (2 ^ a + 1) * (1 + 181 ^ h) * (∏ p ∈ T, (p + 1)) =
        29567705 * 2 ^ a * 181 ^ h * (∏ p ∈ T, p) → a ≤ B

def H2 : Prop :=
  ∀ h : ℕ, 4 ≤ h → 16 ∣ h → ∃ B : ℕ, ∀ a : ℕ, a % 4 = 2 → 18 ≤ a →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 3 = 1 ∧ p ∉ ({3, 5, 19, 181} : Finset ℕ)) →
      1448 * (2 ^ a + 1) * (1 + 181 ^ h) * (∏ p ∈ T, (p + 1)) =
        1805 * 2 ^ a * 181 ^ h * (∏ p ∈ T, p) → a ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3.H1 := by
  intro small large h hev hh
  by_cases case2 : h % 4 = 2
  · obtain ⟨B, bound⟩ := small h hh case2
    refine (Set.finite_Iic B).subset ?_
    rintro a ⟨ha, hlo, S, _, _, hpS, E⟩
    obtain ⟨hp, hout, bal⟩ := balance_of_test_gen (k := 2) (by decide) (by omega : 2 ≤ h) (by omega) hpS E
    obtain ⟨shift, seed, uniq, _, _, core, _⟩ := facts_gen hp (@core_support_gen 2 h) bal
    have m5 := seed 5 (by decide) (by decide) (by decide) (seed_five ha)
    have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
    have res : ∀ p ∈ S, p ≠ 3 → p ≠ 5 → p % 3 = 1 := by
      intro p hm h3 h5
      have hzero : ¬ 3 ∣ p := fun hd => h3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp p hm).1).mp hd).symm)
      have htwo : ¬ 3 ∣ p + 1 := fun hd => h5 (uniq 3 (by decide) (by decide) (by decide) p hm 5 m5 hd (by decide))
      omega
    have liftCore : ∀ n d : ℕ, Odd d → h = n*d → 1 + 181^n ∣ 1 + 181^h := by
      rintro n d hd rfl
      simpa [pow_mul, Nat.add_comm] using hd.nat_add_dvd_pow_add_pow (181^n) 1
    have m16381 := core 16381 (by norm_num) (by decide) (by decide)
      (((by decide : 16381 ∣ 1 + 181^2).trans (liftCore 2 (h / 2) (by exact ⟨h / 4, by omega⟩) (by omega))).mul_left (1+19^2))
    have m8191 := shift 8191 (by norm_num) (by decide) (by decide) 16381 m16381 (by decide)
    let T0 := S.erase 3
    have e3 := m3
    rw [← Finset.mul_prod_erase S (fun p => p + 1) e3, ← Finset.mul_prod_erase S (fun p => p) e3] at bal
    let T1 := T0.erase 5
    have e5 : 5 ∈ T0 := by simpa [T0] using m5
    rw [← Finset.mul_prod_erase T0 (fun p => p + 1) e5, ← Finset.mul_prod_erase T0 (fun p => p) e5] at bal
    let T2 := T1.erase 8191
    have e8191 : 8191 ∈ T1 := by simpa [T0, T1] using m8191
    rw [← Finset.mul_prod_erase T1 (fun p => p + 1) e8191, ← Finset.mul_prod_erase T1 (fun p => p) e8191] at bal
    let T3 := T2.erase 16381
    have e16381 : 16381 ∈ T2 := by simpa [T0, T1, T2] using m16381
    rw [← Finset.mul_prod_erase T2 (fun p => p + 1) e16381, ← Finset.mul_prod_erase T2 (fun p => p) e16381] at bal
    apply bound a ha hlo T3
    · intro p hm
      simp only [T3, T2, T1, T0, Finset.mem_erase] at hm
      have hs : p ∈ S := by tauto
      have ho := hout p hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at ho ⊢
      exact ⟨(hp p hs).1, res p hs (by tauto) (by tauto), by tauto⟩
    · rw [pow_succ (2 : ℕ) a] at bal
      apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 49146)
      convert bal using 1 <;> ring
  · by_cases case16 : 16 ∣ h
    · obtain ⟨B, bound⟩ := large h hh case16
      refine (Set.finite_Iic B).subset ?_
      rintro a ⟨ha, hlo, S, _, _, hpS, E⟩
      obtain ⟨hp, hout, bal⟩ := balance_of_test_gen (k := 2) (by decide) (by omega : 2 ≤ h) (by omega) hpS E
      obtain ⟨shift, seed, uniq, _, _, core, _⟩ := facts_gen hp (@core_support_gen 2 h) bal
      have m5 := seed 5 (by decide) (by decide) (by decide) (seed_five ha)
      have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
      have res : ∀ p ∈ S, p ≠ 3 → p ≠ 5 → p % 3 = 1 := by
        intro p hm h3 h5
        have hzero : ¬ 3 ∣ p := fun hd => h3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp p hm).1).mp hd).symm)
        have htwo : ¬ 3 ∣ p + 1 := fun hd => h5 (uniq 3 (by decide) (by decide) (by decide) p hm 5 m5 hd (by decide))
        omega
      have liftCore : ∀ n d : ℕ, Odd d → h = n*d → 1 + 181^n ∣ 1 + 181^h := by
        rintro n d hd rfl
        simpa [pow_mul, Nat.add_comm] using hd.nat_add_dvd_pow_add_pow (181^n) 1
      let T0 := S.erase 3
      have e3 := m3
      rw [← Finset.mul_prod_erase S (fun p => p + 1) e3, ← Finset.mul_prod_erase S (fun p => p) e3] at bal
      let T1 := T0.erase 5
      have e5 : 5 ∈ T0 := by simpa [T0] using m5
      rw [← Finset.mul_prod_erase T0 (fun p => p + 1) e5, ← Finset.mul_prod_erase T0 (fun p => p) e5] at bal
      apply bound a ha hlo T1
      · intro p hm
        simp only [T1, T0, Finset.mem_erase] at hm
        have hs : p ∈ S := by tauto
        have ho := hout p hs
        simp only [Finset.mem_insert, Finset.mem_singleton] at ho ⊢
        exact ⟨(hp p hs).1, res p hs (by tauto) (by tauto), by tauto⟩
      · rw [pow_succ (2 : ℕ) a] at bal
        apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
        convert bal using 1 <;> ring
    · refine Set.finite_empty.subset ?_
      rintro a ⟨ha, hlo, S, _, _, hpS, E⟩
      obtain ⟨hp, hout, bal⟩ := balance_of_test_gen (k := 2) (by decide) (by omega : 2 ≤ h) (by omega) hpS E
      obtain ⟨shift, seed, uniq, _, _, core, _⟩ := facts_gen hp (@core_support_gen 2 h) bal
      have m5 := seed 5 (by decide) (by decide) (by decide) (seed_five ha)
      have m3 := shift 3 (by decide) (by decide) (by decide) 5 m5 (by decide)
      have res : ∀ p ∈ S, p ≠ 3 → p ≠ 5 → p % 3 = 1 := by
        intro p hm h3 h5
        have hzero : ¬ 3 ∣ p := fun hd => h3 (((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) (hp p hm).1).mp hd).symm)
        have htwo : ¬ 3 ∣ p + 1 := fun hd => h5 (uniq 3 (by decide) (by decide) (by decide) p hm 5 m5 hd (by decide))
        omega
      have liftCore : ∀ n d : ℕ, Odd d → h = n*d → 1 + 181^n ∣ 1 + 181^h := by
        rintro n d hd rfl
        simpa [pow_mul, Nat.add_comm] using hd.nat_add_dvd_pow_add_pow (181^n) 1
      obtain ⟨v, hv⟩ := hev
      by_cases four : h % 8 = 4
      · have m1777 := core 1777 (by norm_num) (by decide) (by decide)
          (((by decide : 1777 ∣ 1 + 181^4).trans (liftCore 4 (h / 4) (by exact ⟨h / 8, by omega⟩) (by omega))).mul_left (1+19^2))
        have m301993 := core 301993 (by norm_num) (by decide) (by decide)
          (((by decide : 301993 ∣ 1 + 181^4).trans (liftCore 4 (h / 4) (by exact ⟨h / 8, by omega⟩) (by omega))).mul_left (1+19^2))
        have := uniq 7 (by decide) (by decide) (by decide) 1777 m1777 301993 m301993 (by decide) (by decide)
        omega
      · have m17 := core 17 (by norm_num) (by decide) (by decide)
          (((by decide : 17 ∣ 1 + 181^8).trans (liftCore 8 (h / 8) (by exact ⟨h / 16, by omega⟩) (by omega))).mul_left (1+19^2))
        have := res 17 m17 (by decide) (by decide)
        omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H1_R2
