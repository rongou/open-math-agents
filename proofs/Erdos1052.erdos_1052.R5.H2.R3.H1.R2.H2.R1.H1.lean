import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R1

namespace OMA.Sol1052H1

lemma bern0 (n : ℕ) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ n ≤ 1 + (2 ^ n - 1) * t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp : (1:ℚ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have h1t : 0 ≤ 1 + t := by linarith
    calc (1 + t) ^ (n + 1) = (1 + t) ^ n * (1 + t) := pow_succ _ _
      _ ≤ (1 + (2 ^ n - 1) * t) * (1 + t) := mul_le_mul_of_nonneg_right ih h1t
      _ ≤ 1 + (2 ^ (n + 1) - 1) * t := by
        rw [pow_succ]; nlinarith [mul_nonneg (by linarith : (0:ℚ) ≤ 2 ^ n - 1) (mul_nonneg h0 (by linarith : (0:ℚ) ≤ 1 - t))]

lemma bern (n : ℕ) (t : ℚ) (h0 : 0 ≤ t) (h1 : t ≤ 1) : (1 + t) ^ n ≤ 1 + 2 ^ n * t := by
  have := bern0 n t h0 h1
  linarith

lemma cpos (a : ℕ) : (0:ℚ) < 2 - 2 / (2 ^ a + 1) := by
  have h : (1:ℚ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
  have : 2 / ((2:ℚ) ^ a + 1) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  linarith

lemma clt (a : ℕ) : 2 - 2 / ((2:ℚ) ^ a + 1) < 2 := by
  have : (0:ℚ) < 2 / (2 ^ a + 1) := by positivity
  linarith

lemma cbound (ε : ℚ) (hε : 0 < ε) (a : ℕ) (h : 2 - 2 / ((2:ℚ) ^ a + 1) ≤ 2 - ε / 2) :
    a ≤ ⌈4 / ε⌉₊ := by
  have h1 : ε / 2 ≤ 2 / ((2:ℚ) ^ a + 1) := by linarith
  rw [le_div_iff₀ (by positivity)] at h1
  have h2 : ((2:ℚ) ^ a) ≤ 4 / ε := by
    rw [le_div_iff₀ hε]; nlinarith
  have h3 : (a:ℚ) < 2 ^ a := by exact_mod_cast Nat.lt_two_pow_self
  have h4 := Nat.le_ceil (4 / ε)
  have : (a:ℚ) ≤ (⌈4 / ε⌉₊ : ℚ) := by linarith
  exact_mod_cast this

lemma key (n : ℕ) : ∀ P : ℚ, ∃ A : ℕ, ∀ (a : ℕ) (s : Finset ℕ) (g : ℕ → ℕ), s.card ≤ n →
    P * ∏ i ∈ s, (1 + 1 / (g i : ℚ)) = 2 - 2 / (2 ^ a + 1) → a ≤ A := by
  induction n with
  | zero =>
    intro P
    refine ⟨⌈4 / (2 - P)⌉₊, ?_⟩
    intro a s g hs heq
    have : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst this
    simp only [Finset.prod_empty, mul_one] at heq
    have := clt a
    apply cbound (2 - P) (by linarith) a
    have := cpos a
    nlinarith
  | succ n ih =>
    choose A' hA' using ih
    intro P
    set ε := 2 - P with hεdef
    set X : ℕ := ⌈4 * 2 ^ (n + 1) / ε⌉₊ + 1 with hX
    refine ⟨⌈4 / ε⌉₊ + ∑ x ∈ Finset.range (X + 1), A' (P * (1 + 1 / (x : ℚ))), ?_⟩
    intro a s g hcard heq
    by_cases h : ∃ i ∈ s, g i ≤ X
    · obtain ⟨i, hi, hgi⟩ := h
      rw [← Finset.mul_prod_erase s _ hi, ← mul_assoc] at heq
      have h1 := hA' _ a (s.erase i) g (by rw [Finset.card_erase_of_mem hi]; omega) heq
      have h2 : A' (P * (1 + 1 / (g i : ℚ))) ≤ ∑ x ∈ Finset.range (X + 1), A' (P * (1 + 1 / (x : ℚ))) :=
        Finset.single_le_sum (f := fun x : ℕ => A' (P * (1 + 1 / (x : ℚ)))) (fun _ _ => Nat.zero_le _)
          (Finset.mem_range.mpr (by omega))
      omega
    · push_neg at h
      have hnn : ∀ i ∈ s, (0:ℚ) ≤ 1 + 1 / (g i : ℚ) := fun i _ => by positivity
      have hge : (1:ℚ) ≤ ∏ i ∈ s, (1 + 1 / (g i : ℚ)) := by
        have := Finset.prod_le_prod (s := s) (f := fun _ => (1:ℚ)) (g := fun i => (1:ℚ) + 1 / (g i : ℚ)) (fun _ _ => zero_le_one)
          (fun i _ => by have : (0:ℚ) ≤ 1 / (g i : ℚ) := by positivity
                         linarith)
        simpa using this
      have hca := cpos a
      have hcb := clt a
      rcases le_or_gt P 0 with hP | hP
      · nlinarith
      rcases le_or_gt 2 P with hP2 | hP2
      · nlinarith
      have hεpos : 0 < ε := by rw [hεdef]; linarith
      have hXpos : (1:ℚ) ≤ X := by rw [hX]; push_cast; linarith [Nat.cast_nonneg (α := ℚ) ⌈4 * 2 ^ (n + 1) / ε⌉₊]
      have hXge : 4 * 2 ^ (n + 1) / ε ≤ (X:ℚ) := by
        rw [hX]; push_cast; linarith [Nat.le_ceil (4 * 2 ^ (n + 1) / ε)]
      have hle1 : ∏ i ∈ s, (1 + 1 / (g i : ℚ)) ≤ ∏ i ∈ s, (1 + 1 / (X : ℚ)) := by
        apply Finset.prod_le_prod hnn
        intro i hi
        have hgi : (X:ℚ) < g i := by exact_mod_cast h i hi
        have : 1 / (g i : ℚ) ≤ 1 / (X:ℚ) := one_div_le_one_div_of_le (by linarith) hgi.le
        linarith
      rw [Finset.prod_const] at hle1
      have ht0 : (0:ℚ) ≤ 1 / (X:ℚ) := by positivity
      have ht1 : 1 / (X:ℚ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hXpos
      have hle2 : (1 + 1 / (X:ℚ)) ^ s.card ≤ (1 + 1 / (X:ℚ)) ^ (n + 1) :=
        pow_le_pow_right₀ (by linarith) hcard
      have hle3 := bern (n + 1) (1 / (X:ℚ)) ht0 ht1
      have hsmall : 2 ^ (n + 1) * (1 / (X:ℚ)) ≤ ε / 4 := by
        rw [mul_one_div, div_le_iff₀ (by linarith)]
        rw [div_le_iff₀ hεpos] at hXge
        nlinarith
      have hprod : ∏ i ∈ s, (1 + 1 / (g i : ℚ)) ≤ 1 + ε / 4 := by linarith
      have : 2 - 2 / ((2:ℚ) ^ a + 1) ≤ 2 - ε / 2 := by
        rw [← heq]
        have := mul_le_mul_of_nonneg_left hprod hP.le
        nlinarith
      have := cbound ε hεpos a this
      omega

end OMA.Sol1052H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R1.H1 := by
  intro k
  obtain ⟨A, hA⟩ := OMA.Sol1052H1.key k 1
  refine ⟨A, ?_⟩
  intro m r hr hc hk heq
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at heq
  by_cases h2 : 2 ∈ m.primeFactors
  swap
  · have : ¬ 2 ∣ m := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hm0⟩)
    rw [padicValNat.eq_zero_of_not_dvd this]
    exact Nat.zero_le _
  have h2d : 2 ∣ m := (Nat.mem_primeFactors.mp h2).2.1
  rw [← Nat.factorization_def m Nat.prime_two]
  set a := m.factorization 2 with ha
  have hrm : r ∉ m.primeFactors := by
    intro hmem
    have hd : r ∣ m := (Nat.mem_primeFactors.mp hmem).2.1
    have : r ∣ Nat.gcd m r := Nat.dvd_gcd hd dvd_rfl
    rw [hc] at this
    exact hr.one_lt.ne' (Nat.dvd_one.mp this)
  set T := m.primeFactors.erase 2 with hT
  have hrT : r ∉ T := fun h => hrm (Finset.mem_of_mem_erase h)
  have hmT : 2 ^ a * ∏ p ∈ T, p ^ m.factorization p = m := by
    have := Nat.factorization_prod_pow_eq_self hm0
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase _ _ h2] at this
    exact this
  have heq2 : (1 + 2 ^ a) * (∏ p ∈ T, (1 + p ^ m.factorization p)) * (r + 1)
      = 2 * (2 ^ a * ∏ p ∈ T, p ^ m.factorization p) * r := by
    rw [hmT, ← heq, ← Finset.mul_prod_erase _ _ h2]
  have heqQ : ((1:ℚ) + 2 ^ a) * (∏ p ∈ T, ((1:ℚ) + (p:ℚ) ^ m.factorization p)) * ((r:ℚ) + 1)
      = 2 * (2 ^ a * ∏ p ∈ T, (p:ℚ) ^ m.factorization p) * r := by
    exact_mod_cast heq2
  have hTpos : ∀ p ∈ T, (0:ℚ) < (p:ℚ) ^ m.factorization p := by
    intro p hp
    have : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    have : (0:ℚ) < p := by exact_mod_cast this.pos
    positivity
  have hQpos : (0:ℚ) < ∏ p ∈ T, (p:ℚ) ^ m.factorization p := Finset.prod_pos hTpos
  have hrpos : (0:ℚ) < r := by exact_mod_cast hr.pos
  refine hA a (insert r T) (fun i => if i = r then r else i ^ m.factorization i) ?_ ?_
  · refine le_trans (Finset.card_le_card ?_) hk
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primeFactors.mpr ⟨hr, dvd_mul_left _ _, mul_ne_zero hm0 hr.ne_zero⟩
    · exact Nat.primeFactors_mono (dvd_mul_right _ _) (mul_ne_zero hm0 hr.ne_zero)
        (Finset.mem_of_mem_erase hx)
  · rw [Finset.prod_insert hrT, if_pos rfl, one_mul]
    have hc2 : ∏ x ∈ T, (1 + 1 / (((if x = r then r else x ^ m.factorization x : ℕ)) : ℚ))
        = (∏ p ∈ T, ((1:ℚ) + (p:ℚ) ^ m.factorization p)) / ∏ p ∈ T, (p:ℚ) ^ m.factorization p := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro x hx
      have hxr : x ≠ r := fun h => hrT (h ▸ hx)
      rw [if_neg hxr]
      have := hTpos x hx
      push_cast
      field_simp
      ring
    rw [hc2]
    have h2a : (0:ℚ) < 2 ^ a + 1 := by positivity
    field_simp
    nlinarith [heqQ]
