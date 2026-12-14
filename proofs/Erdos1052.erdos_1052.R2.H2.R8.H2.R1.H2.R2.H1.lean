import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2

/-! Cancel the eight forced primes and bound the contribution of the five remaining slots. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H2_R1_H2_R2.H1 := by
  intro a S b u ha hcard hp hE
  obtain ⟨hps, hout, hbal⟩ := Core42255027.balance_of_test (by omega : 0 < a) hp hE
  let F : Finset ℕ := {5, 19, 23, 137, 151, 547, 4831, 9661}
  have hF : F ⊆ S := Core3139Seed.block_subset (fun p h => (hps p h).1) hbal
  let P : Finset ℕ := S \ F
  have hFcard : F.card = 8 := by decide
  have hnat : (2 ^ a + 1) * 2 ^ 21 * (∏ q ∈ P, (q + 1)) = 2 ^ (a + 1) * 1565001 * (∏ q ∈ P, q) :=
    Core3139Seed.nat_balance hbal hF
  have hpos : ∀ q ∈ P, 0 < q := fun q hq => (hps q (Finset.sdiff_subset hq)).1.pos
  have hmass := Core3139Seed.residual_mass_exact hpos hnat
  have hcop : Nat.Coprime 2 (1565001*(∏ q ∈ P, q)) := by
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    intro h
    rcases Nat.prime_two.dvd_mul.mp h with hd | hd
    · exact (by decide : ¬ 2 ∣ (1565001 : ℕ)) hd
    · obtain ⟨q,hq,hdiv⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
      exact (hps q (Finset.sdiff_subset hq)).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hps q (Finset.sdiff_subset hq)).1).mp hdiv).symm
  have hnum : (2:ℕ)^21 ∣ 2^(a+1)*(1565001*(∏ q ∈ P, q)) := by
    rw [← Nat.mul_assoc, ← hnat]
    exact (dvd_mul_left (2^21) (2^a+1)).mul_right _
  have hpow := (hcop.pow_left 21).dvd_of_dvd_mul_right hnum
  have hsize : 21 ≤ a+1 :=
    (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp
      (Nat.le_of_dvd (Nat.two_pow_pos _) hpow)
  have hc : P.card ≤ 5 := by
    have hs := Finset.card_sdiff_add_card_eq_card hF
    change P.card + F.card = S.card at hs
    omega
  let T : Finset ℕ := {7,11,13,17}
  let w := fun q : ℕ => (((q : ℚ)+1)/q) / (30/29)
  have wpos (q : ℕ) : 0 ≤ w q := by dsimp [w]; positivity
  have upper (q : ℕ) (hq : q ∈ P) (ht : q ∉ T) : w q ≤ 1 := by
    have hs : q ∈ S := Finset.sdiff_subset hq
    obtain ⟨pr, ne⟩ := hps q hs
    have h3 := hout q hs
    have hf := (Finset.mem_sdiff.mp hq).2
    change q ∉ F at hf
    have large : 29 ≤ q := by
      by_contra! small
      exact (by decide : ∀ x : Fin 29, (x : ℕ).Prime → (x : ℕ) ≠ 2 → (x : ℕ) ∉ ({3,139} : Finset ℕ) → (x : ℕ) ∉ F → (x : ℕ) ∉ T → False) ⟨q,small⟩ pr ne h3 hf ht
    have cast : (29 : ℚ) ≤ q := by exact_mod_cast large
    dsimp [w]
    rw [div_le_iff₀ (by norm_num), div_le_iff₀ (by linarith)]
    linarith
  have smallprod : (∏ q ∈ P ∩ T, w q) ≤ ∏ q ∈ T, w q := by
    apply Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right (fun q _ => wpos q)
    intro q hq _
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> norm_num [w]
  have tail : (∏ q ∈ P \ T, w q) ≤ 1 := by
    apply Finset.prod_le_one (fun q _ => wpos q)
    intro q hq
    exact upper q (Finset.mem_sdiff.mp hq).1 (Finset.mem_sdiff.mp hq).2
  have full : (∏ q ∈ P, w q) ≤ ∏ q ∈ T, w q := by
    rw [← Finset.prod_inter_mul_prod_sdiff P T w]
    exact (mul_le_of_le_one_right (Finset.prod_nonneg fun q _ => wpos q) tail).trans smallprod
  have mass : (∏ q ∈ P, ((q:ℚ)+1)/q) ≤ (∏ q ∈ T, w q) * (30/29)^5 := by
    calc
      _ = ∏ q ∈ P, w q * (30/29) := by
        apply Finset.prod_congr rfl
        intro q _
        simp [w]
      _ = (∏ q ∈ P, w q) * (30/29)^P.card := by rw [Finset.prod_mul_distrib, Finset.prod_const]
      _ ≤ _ := mul_le_mul full (pow_le_pow_right₀ (by norm_num) hc) (by positivity)
        (Finset.prod_nonneg fun q _ => wpos q)
  rw [hmass] at mass
  norm_num [T,w,Finset.prod_insert] at mass
  have big : (1024 : ℚ) ≤ (2:ℚ)^a := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ a))
  have lb : (1024/1025 : ℚ) ≤ (2:ℚ)^a / ((2:ℚ)^a+1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith only [lb, mass]
