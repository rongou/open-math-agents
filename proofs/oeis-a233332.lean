import OMAStatements.S_oeis_a233332

open OMA.S_oeis_a233332

namespace OMA.P_oeis_a233332

def validComp (n a : ℕ) : Finset (Composition a) :=
  Finset.univ.filter fun c : Composition a =>
    c.blocks.all fun part => decide (part ≤ n - 1)

def w (n a : ℕ) : ℕ :=
  (validComp n a).card

lemma angleWays_ofNat (n a : ℕ) : angleWays n (a : ℤ) = w n a := by
  simp [angleWays, w, validComp]

lemma angleWays_of_nonneg (n : ℕ) {z : ℤ} (hz : 0 ≤ z) :
    angleWays n z = w n z.toNat := by
  have h : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz
  conv_lhs => rw [← h]
  exact angleWays_ofNat n z.toNat

lemma angleWays_of_neg (n : ℕ) {z : ℤ} (hz : z < 0) : angleWays n z = 0 := by
  simp [angleWays, hz]

lemma mem_validComp_iff {n a : ℕ} {c : Composition a} :
    c ∈ validComp n a ↔ ∀ p ∈ c.blocks, p ≤ n - 1 := by
  simp [validComp, List.all_eq_true]

lemma w_eq_pow (n a : ℕ) (ha : a ≤ n - 1) : w n a = 2 ^ (a - 1) := by
  have huniv : validComp n a = Finset.univ := by
    ext c
    simp only [mem_validComp_iff, Finset.mem_univ, iff_true]
    intro p hp
    exact le_trans (c.blocks_le hp) ha
  rw [w, huniv, Finset.card_univ, composition_card]

lemma w_zero (n : ℕ) : w n 0 = 1 := by
  simpa using w_eq_pow n 0 (Nat.zero_le _)

lemma w_rec (n a : ℕ) (ha : 1 ≤ a) :
    w n a = ∑ p ∈ Finset.Ico 1 (min a (n - 1) + 1), w n (a - p) := by
  have hne : ∀ c : Composition a, c.blocks ≠ [] := by
    intro c h
    have := c.blocks_sum
    rw [h] at this
    simp at this
    omega
  let hd : Composition a → ℕ := fun c => c.blocks.head (hne c)
  have hmap : ∀ c ∈ validComp n a, hd c ∈ Finset.Ico 1 (min a (n - 1) + 1) := by
    intro c hc
    have hmem : hd c ∈ c.blocks := List.head_mem (hne c)
    have h1 : 1 ≤ hd c := c.one_le_blocks hmem
    have h2 : hd c ≤ a := c.blocks_le hmem
    have h3 : hd c ≤ n - 1 := mem_validComp_iff.mp hc (hd c) hmem
    simp only [Finset.mem_Ico]
    omega
  rw [w, Finset.card_eq_sum_card_fiberwise hmap]
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [Finset.mem_Ico] at hp
  have hp1 : 1 ≤ p := hp.1
  have hpa : p ≤ a := by omega
  have hpn : p ≤ n - 1 := by omega
  symm
  rw [w]
  refine Finset.card_bij (fun c _ =>
    ({ blocks := p :: c.blocks
       blocks_pos := by
         intro i hi
         rcases List.mem_cons.mp hi with rfl | hi'
         · omega
         · exact c.blocks_pos hi'
       blocks_sum := by
         rw [List.sum_cons, c.blocks_sum]
         omega } : Composition a)) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, mem_validComp_iff]
    refine ⟨?_, ?_⟩
    · intro q hq
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hpn
      · exact mem_validComp_iff.mp hc q hq'
    · simp [hd]
  · intro c₁ _ c₂ _ heq
    ext1
    have := congrArg Composition.blocks heq
    exact (List.cons.inj this).2
  · intro d hd'
    simp only [Finset.mem_filter, mem_validComp_iff] at hd'
    rcases hblocks : d.blocks with _ | ⟨q, t⟩
    · exact (hne d hblocks).elim
    · have hqp : q = p := by
        have := hd'.2
        simp [hd, hblocks] at this
        exact this
      subst hqp
      have hsum : t.sum = a - q := by
        have := d.blocks_sum
        rw [hblocks, List.sum_cons] at this
        omega
      let c : Composition (a - q) :=
        { blocks := t
          blocks_pos := fun {i} hi => d.blocks_pos (by rw [hblocks]; exact List.mem_cons_of_mem _ hi)
          blocks_sum := hsum }
      refine ⟨c, ?_, ?_⟩
      · rw [mem_validComp_iff]
        intro r hr
        exact hd'.1 r (by rw [hblocks]; exact List.mem_cons_of_mem _ hr)
      · ext1
        exact hblocks.symm

lemma w_step (n a : ℕ) (hn : 4 ≤ n) (ha : n ≤ a) :
    w n a + w n (a - n) = 2 * w n (a - 1) := by
  have h1 : w n a = ∑ p ∈ Finset.Ico 1 n, w n (a - p) := by
    rw [w_rec n a (by omega)]
    have hm : min a (n - 1) + 1 = n := by omega
    rw [hm]
  have h2 : w n (a - 1) = ∑ p ∈ Finset.Ico 1 n, w n (a - 1 - p) := by
    rw [w_rec n (a - 1) (by omega)]
    have hm : min (a - 1) (n - 1) + 1 = n := by omega
    rw [hm]
  rw [h1, Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < n)]
  have hshift :
      ∑ p ∈ Finset.Ico 2 n, w n (a - p) = ∑ q ∈ Finset.Ico 1 (n - 1), w n (a - 1 - q) := by
    have hI : Finset.Ico 2 n = Finset.Ico (1 + 1) ((n - 1) + 1) := by
      congr 1; omega
    rw [hI, ← Finset.sum_Ico_add' (fun x => w n (a - x)) 1 (n - 1) 1]
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1; omega
  have htop :
      ∑ p ∈ Finset.Ico 1 n, w n (a - 1 - p) =
        (∑ q ∈ Finset.Ico 1 (n - 1), w n (a - 1 - q)) + w n (a - n) := by
    have hI : Finset.Ico 1 n = Finset.Ico 1 ((n - 1) + 1) := by
      congr 1; omega
    rw [hI, Finset.sum_Ico_succ_top (by omega : 1 ≤ n - 1),
      show a - 1 - (n - 1) = a - n by omega]
  rw [hshift, h2, htop]
  ring

lemma w_n (n : ℕ) (hn : 4 ≤ n) : w n n + 1 = 2 ^ (n - 1) := by
  have hs := w_step n n hn le_rfl
  rw [Nat.sub_self, w_zero, w_eq_pow n (n - 1) le_rfl] at hs
  have hpow : 2 * 2 ^ (n - 1 - 1) = 2 ^ (n - 1) := by
    have he : n - 1 = (n - 1 - 1) + 1 := by omega
    conv_rhs => rw [he, pow_succ]
    ring
  omega

lemma w_n_sq_modEq (n : ℕ) (hn : 4 ≤ n) :
    Nat.ModEq (2 ^ (n - 3)) (w n n ^ 2) 1 := by
  have hwn := w_n n hn
  have h2ge : 2 ≤ 2 ^ (n - 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using h1
  have hsq : w n n ^ 2 = 2 ^ (n - 1) * (2 ^ (n - 1) - 2) + 1 := by
    zify [h2ge]
    have hwnz : (w n n : ℤ) = (2 ^ (n - 1) : ℤ) - 1 := by
      have : ((w n n + 1 : ℕ) : ℤ) = ((2 ^ (n - 1) : ℕ) : ℤ) := congrArg Nat.cast hwn
      push_cast at this
      linarith
    rw [hwnz]
    ring
  have hdvd : 2 ^ (n - 3) ∣ 2 ^ (n - 1) := Nat.pow_dvd_pow 2 (by omega)
  rcases hdvd with ⟨q, hq⟩
  rw [hsq, hq, mul_assoc]
  have h0 : Nat.ModEq (2 ^ (n - 3)) (2 ^ (n - 3) * (q * (2 ^ (n - 3) * q - 2))) 0 :=
    Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)
  simpa only [zero_add] using h0.add_right 1

def exp2 (n a : ℕ) : ℕ :=
  if a < n then a - 1 else a - n - 1

lemma two_pow_exp2_dvd_w (n : ℕ) (hn : 4 ≤ n) :
    ∀ a, a ≤ 2 * n - 1 → 2 ^ exp2 n a ∣ w n a := by
  intro a
  induction a with
  | zero =>
    intro _
    simp [exp2]
  | succ a ih =>
    intro ha
    by_cases hlt : a + 1 < n
    · simp only [exp2, hlt, ite_true]
      rw [w_eq_pow n (a + 1) (by omega)]
    · by_cases hsmall : a + 1 ≤ n + 1
      · have he : exp2 n (a + 1) = 0 := by
          simp only [exp2, hlt, ite_false]
          omega
        rw [he, pow_zero]
        exact one_dvd _
      · have hs := w_step n (a + 1) hn (by omega)
        have ha1 : a ≤ 2 * n - 1 := by omega
        have hih := ih ha1
        have he1 : exp2 n (a + 1) = exp2 n a + 1 := by
          simp only [exp2]
          split_ifs <;> omega
        have hdvd1 : 2 ^ exp2 n (a + 1) ∣ 2 * w n a := by
          rw [he1, pow_succ, mul_comm (2 ^ exp2 n a) 2]
          exact mul_dvd_mul_left 2 hih
        have hsub : w n (a + 1 - n) = 2 ^ exp2 n (a + 1) := by
          rw [w_eq_pow n (a + 1 - n) (by omega)]
          congr 1
          simp only [exp2, hlt, ite_false]
        have hdvd2 : 2 ^ exp2 n (a + 1) ∣ w n (a + 1 - n) := by
          rw [hsub]
        have hdvd_sum : 2 ^ exp2 n (a + 1) ∣ w n (a + 1) + w n (a + 1 - n) := by
          simpa [hs] using hdvd1
        exact (Nat.dvd_add_left hdvd2).mp hdvd_sum

def swapIdx (n m : ℕ) : ℕ :=
  (m % (n - 1) ^ 2) * (n - 1) ^ 2 + m / (n - 1) ^ 2

def term (n k m : ℕ) : ℕ :=
  ∏ i : Fin 4, angleWays n (availableAngle n k m i)

lemma coreParameter_bounds (n m : ℕ) (hn : 4 ≤ n) (i : Fin 4) :
    1 ≤ coreParameter n m i ∧ coreParameter n m i ≤ n - 1 := by
  unfold coreParameter
  have hN : 0 < n - 1 := by omega
  have hlt := Nat.mod_lt (m / (n - 1) ^ (3 - i.val)) hN
  omega

lemma swapIdx_lt (n m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) :
    swapIdx n m < (n - 1) ^ 4 := by
  unfold swapIdx
  have hN : 0 < n - 1 := by omega
  set M := (n - 1) ^ 2
  have hM : 0 < M := by positivity
  have h4 : (n - 1) ^ 4 = M * M := by ring
  rw [h4] at hm ⊢
  have hhi : m / M < M := Nat.div_lt_of_lt_mul hm
  have hlo : m % M < M := Nat.mod_lt m hM
  calc
    m % M * M + m / M < m % M * M + M := Nat.add_lt_add_left hhi _
    _ = (m % M + 1) * M := by ring
    _ ≤ M * M := Nat.mul_le_mul_right M hlo

lemma swapIdx_div_mod (n m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) :
    swapIdx n m / (n - 1) ^ 2 = m % (n - 1) ^ 2 ∧
      swapIdx n m % (n - 1) ^ 2 = m / (n - 1) ^ 2 := by
  unfold swapIdx
  have hN : 0 < n - 1 := by omega
  set M := (n - 1) ^ 2
  have hM : 0 < M := by positivity
  have h4 : (n - 1) ^ 4 = M * M := by ring
  rw [h4] at hm
  have hhi : m / M < M := Nat.div_lt_of_lt_mul hm
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hhi, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hhi]

lemma swapIdx_invol (n m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) :
    swapIdx n (swapIdx n m) = m := by
  have ⟨hd, hmo⟩ := swapIdx_div_mod n m hn hm
  change (swapIdx n m % (n - 1) ^ 2) * (n - 1) ^ 2 + swapIdx n m / (n - 1) ^ 2 = m
  rw [hd, hmo, mul_comm]
  exact Nat.div_add_mod m ((n - 1) ^ 2)

lemma coreParameter_decomp (n m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) :
    coreParameter n m 0 = 1 + (m / (n - 1) ^ 2) / (n - 1) ∧
    coreParameter n m 1 = 1 + (m / (n - 1) ^ 2) % (n - 1) ∧
    coreParameter n m 2 = 1 + (m % (n - 1) ^ 2) / (n - 1) ∧
    coreParameter n m 3 = 1 + (m % (n - 1) ^ 2) % (n - 1) := by
  set N := n - 1
  have hN : 0 < N := by omega
  have hM : 0 < N ^ 2 := by positivity
  have h4 : N ^ 4 = N ^ 2 * N ^ 2 := by ring
  have hhi : m / N ^ 2 < N ^ 2 := Nat.div_lt_of_lt_mul (by rwa [← h4])
  have hlo : m % N ^ 2 < N ^ 2 := Nat.mod_lt m hM
  have hhi_div : (m / N ^ 2) / N < N := Nat.div_lt_of_lt_mul (by rwa [← sq])
  have hlo_div : (m % N ^ 2) / N < N := Nat.div_lt_of_lt_mul (by rwa [← sq])
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold coreParameter
    simp only [Fin.val_zero, Nat.sub_zero]
    have hpow : N ^ 3 = N ^ 2 * N := by ring
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mod_eq_of_lt hhi_div]
  · unfold coreParameter
    simp only [Fin.val_one]
    rfl
  · unfold coreParameter
    simp only [Fin.val_two, show (3 : ℕ) - 2 = 1 by rfl, pow_one]
    have hsplit : m = m % N ^ 2 + (m / N ^ 2 * N) * N := by
      have := Nat.mod_add_div m (N ^ 2)
      linarith [show N ^ 2 * (m / N ^ 2) = m / N ^ 2 * N * N by ring]
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_div_right _ _ hN, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo_div]
  · unfold coreParameter
    simp only [show (3 : Fin 4).val = 3 by rfl, Nat.sub_self, pow_zero, Nat.div_one]
    have hsplit : m = m % N ^ 2 + (m / N ^ 2 * N) * N := by
      have := Nat.mod_add_div m (N ^ 2)
      linarith [show N ^ 2 * (m / N ^ 2) = m / N ^ 2 * N * N by ring]
    conv_lhs => rw [hsplit]
    rw [Nat.add_mul_mod_self_right]

lemma coreParameter_swapIdx (n m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) (i : Fin 4) :
    coreParameter n (swapIdx n m) i = coreParameter n m (i + 2) := by
  have hlt := swapIdx_lt n m hn hm
  have ⟨hd, hmo⟩ := swapIdx_div_mod n m hn hm
  have h1 := coreParameter_decomp n (swapIdx n m) hn hlt
  have h2 := coreParameter_decomp n m hn hm
  fin_cases i
  · exact h1.1.trans (by rw [hd]; exact h2.2.2.1.symm)
  · exact h1.2.1.trans (by rw [hd]; exact h2.2.2.2.symm)
  · exact h1.2.2.1.trans (by rw [hmo]; exact h2.1.symm)
  · exact h1.2.2.2.trans (by rw [hmo]; exact h2.2.1.symm)

lemma availableAngle_swapIdx (n k m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) (i : Fin 4) :
    availableAngle n k (swapIdx n m) i = availableAngle n k m (i + 2) := by
  have hneg1 : (-1 : Fin 4) = 3 := by decide
  have hnot3 : ¬ Even (3 : ℕ) := by decide
  fin_cases i <;>
    simp [availableAngle, coreParameter_swapIdx n m hn hm, hneg1, hnot3]

lemma term_swapIdx (n k m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4) :
    term n k (swapIdx n m) = term n k m := by
  simp only [term, Fin.prod_univ_four]
  rw [availableAngle_swapIdx n k m hn hm 0,
      availableAngle_swapIdx n k m hn hm 1,
      availableAngle_swapIdx n k m hn hm 2,
      availableAngle_swapIdx n k m hn hm 3]
  change angleWays n (availableAngle n k m 2) *
      angleWays n (availableAngle n k m 3) *
      angleWays n (availableAngle n k m 0) *
      angleWays n (availableAngle n k m 1) = _
  ring

lemma swapIdx_eq_of_coreParameter_eq (n m : ℕ) (hn : 4 ≤ n) (hm : m < (n - 1) ^ 4)
    (h02 : coreParameter n m 0 = coreParameter n m 2)
    (h13 : coreParameter n m 1 = coreParameter n m 3) :
    swapIdx n m = m := by
  have hd := coreParameter_decomp n m hn hm
  have hdiv : (m / (n - 1) ^ 2) / (n - 1) = (m % (n - 1) ^ 2) / (n - 1) := by
    omega
  have hmod : (m / (n - 1) ^ 2) % (n - 1) = (m % (n - 1) ^ 2) % (n - 1) := by
    omega
  have heq : m / (n - 1) ^ 2 = m % (n - 1) ^ 2 := by
    have h1 := Nat.div_add_mod (m / (n - 1) ^ 2) (n - 1)
    have h2 := Nat.div_add_mod (m % (n - 1) ^ 2) (n - 1)
    rw [← h1, ← h2, hdiv, hmod]
  unfold swapIdx
  rw [← heq, mul_comm]
  have h3 := Nat.div_add_mod m ((n - 1) ^ 2)
  rw [← heq] at h3
  exact h3

lemma nonfixed_term_dvd (n k m : ℕ) (hn : 4 ≤ n)
    (hm : m < (n - 1) ^ 4) (hne : swapIdx n m ≠ m) :
    2 ^ (n - 4) ∣ term n k m := by
  by_cases hneg : ∃ i : Fin 4, availableAngle n k m i < 0
  · rcases hneg with ⟨i, hi⟩
    have hzero : term n k m = 0 := by
      unfold term
      exact Finset.prod_eq_zero (Finset.mem_univ i) (angleWays_of_neg n hi)
    rw [hzero]
    exact dvd_zero _
  · push Not at hneg
    let B : Fin 4 → ℕ := fun i => (availableAngle n k m i).toNat
    have hB : ∀ i : Fin 4, (B i : ℤ) = availableAngle n k m i := fun i =>
      Int.toNat_of_nonneg (hneg i)
    have hc := coreParameter_bounds n m hn
    have hA0 : (B 0 : ℤ) = (k : ℤ) + (coreParameter n m 3 : ℤ) - (coreParameter n m 0 : ℤ) := by
      simpa [availableAngle, show (-1 : Fin 4) = 3 by decide] using hB 0
    have hA1 : (B 1 : ℤ) = (n : ℤ) - k + (coreParameter n m 0 : ℤ) - (coreParameter n m 1 : ℤ) := by
      simpa [availableAngle] using hB 1
    have hA2 : (B 2 : ℤ) = (k : ℤ) + (coreParameter n m 1 : ℤ) - (coreParameter n m 2 : ℤ) := by
      simpa [availableAngle] using hB 2
    have hA3 : (B 3 : ℤ) = (n : ℤ) - k + (coreParameter n m 2 : ℤ) - (coreParameter n m 3 : ℤ) := by
      simpa [availableAngle, show ¬ Even (3 : ℕ) by decide] using hB 3
    have hc0 := hc 0
    have hc1 := hc 1
    have hc2 := hc 2
    have hc3 := hc 3
    have hsum : B 0 + B 1 + B 2 + B 3 = 2 * n := by omega
    have hle0 : B 0 ≤ 2 * n - 1 := by omega
    have hle1 : B 1 ≤ 2 * n - 1 := by omega
    have hle2 : B 2 ≤ 2 * n - 1 := by omega
    have hle3 : B 3 ≤ 2 * n - 1 := by omega
    have h01 : B 0 + B 1 < 2 * n := by omega
    have h12 : B 1 + B 2 < 2 * n := by omega
    have h23 : B 2 + B 3 < 2 * n := by omega
    have h30 : B 3 + B 0 < 2 * n := by omega
    have hnot02 : ¬ (n ≤ B 0 ∧ n ≤ B 2) := by
      rintro ⟨h0, h2⟩
      have h02 : coreParameter n m 0 = coreParameter n m 2 := by omega
      have h13 : coreParameter n m 1 = coreParameter n m 3 := by omega
      exact hne (swapIdx_eq_of_coreParameter_eq n m hn hm h02 h13)
    have hnot13 : ¬ (n ≤ B 1 ∧ n ≤ B 3) := by
      rintro ⟨h1, h3⟩
      have h02 : coreParameter n m 0 = coreParameter n m 2 := by omega
      have h13 : coreParameter n m 1 = coreParameter n m 3 := by omega
      exact hne (swapIdx_eq_of_coreParameter_eq n m hn hm h02 h13)
    have hexp : n - 4 ≤ exp2 n (B 0) + exp2 n (B 1) + exp2 n (B 2) + exp2 n (B 3) := by
      unfold exp2
      split_ifs <;> omega
    have hd0 : 2 ^ exp2 n (B 0) ∣ w n (B 0) := two_pow_exp2_dvd_w n hn (B 0) hle0
    have hd1 : 2 ^ exp2 n (B 1) ∣ w n (B 1) := two_pow_exp2_dvd_w n hn (B 1) hle1
    have hd2 : 2 ^ exp2 n (B 2) ∣ w n (B 2) := two_pow_exp2_dvd_w n hn (B 2) hle2
    have hd3 : 2 ^ exp2 n (B 3) ∣ w n (B 3) := two_pow_exp2_dvd_w n hn (B 3) hle3
    have hterm : term n k m = w n (B 0) * w n (B 1) * w n (B 2) * w n (B 3) := by
      simp only [term, Fin.prod_univ_four]
      rw [angleWays_of_nonneg n (hneg 0),
          angleWays_of_nonneg n (hneg 1),
          angleWays_of_nonneg n (hneg 2),
          angleWays_of_nonneg n (hneg 3)]
    rw [hterm]
    refine dvd_trans (Nat.pow_dvd_pow 2 hexp) ?_
    rw [pow_add, pow_add, pow_add]
    exact mul_dvd_mul (mul_dvd_mul (mul_dvd_mul hd0 hd1) hd2) hd3

def diagIdx (n : ℕ) (p : ℕ × ℕ) : ℕ :=
  (p.1 * (n - 1) + p.2) * (n - 1) ^ 2 + (p.1 * (n - 1) + p.2)

lemma diagIdx_lt (n : ℕ) {x y : ℕ} (hx : x < n - 1) (hy : y < n - 1) :
    diagIdx n (x, y) < (n - 1) ^ 4 := by
  unfold diagIdx
  set N := n - 1
  set p := x * N + y
  have hp : p < N ^ 2 := by
    calc
      x * N + y < x * N + N := Nat.add_lt_add_left hy _
      _ = (x + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N hx
      _ = N ^ 2 := by ring
  have h4 : N ^ 4 = N ^ 2 * N ^ 2 := by ring
  rw [h4]
  calc
    p * N ^ 2 + p < p * N ^ 2 + N ^ 2 := Nat.add_lt_add_left hp _
    _ = (p + 1) * N ^ 2 := by ring
    _ ≤ N ^ 2 * N ^ 2 := Nat.mul_le_mul_right (N ^ 2) hp

lemma diagIdx_div_mod (n : ℕ) {x y : ℕ} (hx : x < n - 1) (hy : y < n - 1) :
    diagIdx n (x, y) / (n - 1) ^ 2 = x * (n - 1) + y ∧
      diagIdx n (x, y) % (n - 1) ^ 2 = x * (n - 1) + y := by
  unfold diagIdx
  set N := n - 1
  have hN : 0 < N := by omega
  have hM : 0 < N ^ 2 := by positivity
  have hp : x * N + y < N ^ 2 := by
    calc
      x * N + y < x * N + N := Nat.add_lt_add_left hy _
      _ = (x + 1) * N := by ring
      _ ≤ N * N := Nat.mul_le_mul_right N hx
      _ = N ^ 2 := by ring
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt hp, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp]

lemma diagIdx_term (n k : ℕ) (hn : 4 ≤ n) {x y : ℕ} (hx : x < n - 1) (hy : y < n - 1) :
    term n k (diagIdx n (x, y)) =
      angleWays n ((k : ℤ) + y - x) ^ 2 * angleWays n ((n : ℤ) - k + x - y) ^ 2 := by
  have hlt := diagIdx_lt n hx hy
  have ⟨hd, hmo⟩ := diagIdx_div_mod n hx hy
  have hdec := coreParameter_decomp n (diagIdx n (x, y)) hn hlt
  have hN : 0 < n - 1 := by omega
  have hdiv : (x * (n - 1) + y) / (n - 1) = x := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hy, zero_add]
  have hmod : (x * (n - 1) + y) % (n - 1) = y := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
  have hc0 : coreParameter n (diagIdx n (x, y)) 0 = 1 + x := by rw [hdec.1, hd, hdiv]
  have hc1 : coreParameter n (diagIdx n (x, y)) 1 = 1 + y := by rw [hdec.2.1, hd, hmod]
  have hc2 : coreParameter n (diagIdx n (x, y)) 2 = 1 + x := by rw [hdec.2.2.1, hmo, hdiv]
  have hc3 : coreParameter n (diagIdx n (x, y)) 3 = 1 + y := by rw [hdec.2.2.2, hmo, hmod]
  have hA0 : availableAngle n k (diagIdx n (x, y)) 0 = (k : ℤ) + y - x := by
    simp only [availableAngle, Fin.val_zero, show Even (0 : ℕ) by decide, ite_true,
      show (0 : Fin 4) - 1 = 3 by decide, hc0, hc3]
    push_cast; ring
  have hA1 : availableAngle n k (diagIdx n (x, y)) 1 = (n : ℤ) - k + x - y := by
    simp only [availableAngle, Fin.val_one, show ¬ Even (1 : ℕ) by decide, ite_false,
      show (1 : Fin 4) - 1 = 0 by decide, hc0, hc1]
    push_cast; ring
  have hA2 : availableAngle n k (diagIdx n (x, y)) 2 = (k : ℤ) + y - x := by
    simp only [availableAngle, Fin.val_two, show Even (2 : ℕ) by decide, ite_true,
      show (2 : Fin 4) - 1 = 1 by decide, hc1, hc2]
    push_cast; ring
  have hA3 : availableAngle n k (diagIdx n (x, y)) 3 = (n : ℤ) - k + x - y := by
    simp only [availableAngle, show (3 : Fin 4).val = 3 by rfl, show ¬ Even (3 : ℕ) by decide,
      ite_false, show (3 : Fin 4) - 1 = 2 by decide, hc2, hc3]
    push_cast; ring
  simp only [term, Fin.prod_univ_four, hA0, hA1, hA2, hA3]
  ring

lemma fixed_sum_modEq (n k : ℕ) (hn : 4 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    Nat.ModEq (2 ^ (n - 3))
      (∑ m ∈ (Finset.range ((n - 1) ^ 4)).filter (fun m => swapIdx n m = m), term n k m)
      (n - 2) := by
  set N := n - 1
  let F : ℕ × ℕ → ℕ := fun p =>
    angleWays n ((k : ℤ) + p.2 - p.1) ^ 2 * angleWays n ((n : ℤ) - k + p.1 - p.2) ^ 2
  have hbij :
      ∑ m ∈ (Finset.range (N ^ 4)).filter (fun m => swapIdx n m = m), term n k m =
        ∑ p ∈ Finset.range N ×ˢ Finset.range N, F p := by
    symm
    refine Finset.sum_bij (fun p _ => diagIdx n p) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨diagIdx_lt n hp.1 hp.2, ?_⟩
      have ⟨hd, hmo⟩ := diagIdx_div_mod n hp.1 hp.2
      unfold swapIdx
      rw [hd, hmo]
      rfl
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
      have h1 := (diagIdx_div_mod n hp₁.1 hp₁.2).1
      have h2 := (diagIdx_div_mod n hp₂.1 hp₂.2).1
      have hlin : p₁.1 * N + p₁.2 = p₂.1 * N + p₂.2 := by
        rw [← h1, ← h2, heq]
      have hN : 0 < N := by omega
      have hx : p₁.1 = p₂.1 := by
        have e1 : (p₁.1 * N + p₁.2) / N = p₁.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hp₁.2, zero_add]
        have e2 : (p₂.1 * N + p₂.2) / N = p₂.1 := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt hp₂.2, zero_add]
        rw [← e1, ← e2, hlin]
      have hy : p₁.2 = p₂.2 := by
        rw [hx] at hlin
        omega
      exact Prod.ext hx hy
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      set M := N ^ 2
      have hN : 0 < N := by omega
      have hM : 0 < M := by positivity
      have h4 : N ^ 4 = M * M := by ring
      have hhi : m / M < M := Nat.div_lt_of_lt_mul (h4 ▸ hm.1)
      have hdiv_eq : m / M = m % M := by
        have hsd := (swapIdx_div_mod n m hn hm.1).1
        rw [hm.2] at hsd
        exact hsd
      let x := (m / M) / N
      let y := (m / M) % N
      have hx : x < N := Nat.div_lt_of_lt_mul (by rwa [← sq])
      have hy : y < N := Nat.mod_lt _ hN
      refine ⟨(x, y), by simp [Finset.mem_product, Finset.mem_range, hx, hy], ?_⟩
      have hxy : x * N + y = m / M := by
        dsimp [x, y]
        rw [mul_comm]
        exact Nat.div_add_mod (m / M) N
      unfold diagIdx
      rw [hxy]
      conv_rhs => rw [← Nat.div_add_mod m M, ← hdiv_eq]
      ring
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact (diagIdx_term n k hn hp.1 hp.2).symm
  rw [hbij]
  let P : ℕ × ℕ → Prop := fun p => (k : ℤ) + p.2 - p.1 = 0 ∨ (k : ℤ) + p.2 - p.1 = n
  have : DecidablePred P := fun p => inferInstanceAs (Decidable (_ ∨ _))
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N ×ˢ Finset.range N) P F]
  have hother_dvd :
      2 ^ (n - 3) ∣ ∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ P p), F p := by
    refine Finset.dvd_sum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    rcases hp with ⟨⟨hx, hy⟩, hnotP⟩
    set d : ℤ := (k : ℤ) + p.2 - p.1
    have hother : (n : ℤ) - k + p.1 - p.2 = (n : ℤ) - d := by ring
    dsimp only [F]
    rw [hother]
    by_cases hd0 : d < 0
    · rw [angleWays_of_neg n hd0]; simp
    · by_cases hdn : (n : ℤ) - d < 0
      · rw [angleWays_of_neg n hdn]; simp
      · have hd_pos : 1 ≤ d := by
          have : d ≠ 0 := fun h => hnotP (Or.inl h)
          omega
        have hd_lt : d ≤ (n : ℤ) - 1 := by
          have : d ≠ n := fun h => hnotP (Or.inr h)
          omega
        rw [angleWays_of_nonneg n (by omega), angleWays_of_nonneg n (by omega)]
        rw [w_eq_pow n d.toNat (by omega), w_eq_pow n ((n : ℤ) - d).toNat (by omega)]
        rw [← pow_mul, ← pow_mul, ← pow_add]
        refine Nat.pow_dvd_pow 2 ?_
        omega
  have hspec_val :
      ∀ p ∈ (Finset.range N ×ˢ Finset.range N).filter P, F p = w n n ^ 2 := by
    intro p hp
    simp only [Finset.mem_filter] at hp
    dsimp only [F]
    rcases hp.2 with h0 | hnn
    · have h2 : (n : ℤ) - k + p.1 - p.2 = (n : ℤ) := by omega
      rw [h0, h2, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, angleWays_ofNat, angleWays_ofNat, w_zero]
      ring
    · have h2 : (n : ℤ) - k + p.1 - p.2 = (0 : ℤ) := by omega
      rw [hnn, h2, show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, angleWays_ofNat, angleWays_ofNat, w_zero]
      ring
  rw [Finset.sum_congr rfl hspec_val, Finset.sum_const, smul_eq_mul]
  let S0 := (Finset.range N ×ˢ Finset.range N).filter (fun p => (k : ℤ) + p.2 - p.1 = 0)
  let Sn := (Finset.range N ×ˢ Finset.range N).filter (fun p => (k : ℤ) + p.2 - p.1 = n)
  have hunion : (Finset.range N ×ˢ Finset.range N).filter P = S0 ∪ Sn := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union, S0, Sn, P]
    tauto
  have hdisj : Disjoint S0 Sn := by
    rw [Finset.disjoint_left]
    intro p hp0 hpn
    simp only [Finset.mem_filter, S0, Sn] at hp0 hpn
    omega
  have hcard0 : S0.card = N - k := by
    symm
    rw [← Finset.card_range (N - k)]
    refine Finset.card_bij (fun y _ => (y + k, y)) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_range] at hy
      simp only [S0, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, by push_cast; ring⟩
    · intro y₁ _ y₂ _ heq
      exact congrArg Prod.snd heq
    · intro p hp
      simp only [S0, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨p.2, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · dsimp; omega
      · rfl
  have hcardn : Sn.card = k - 1 := by
    symm
    rw [← Finset.card_range (k - 1)]
    refine Finset.card_bij (fun x _ => (x, x + n - k)) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_range] at hx
      simp only [Sn, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      omega
    · intro x₁ _ x₂ _ heq
      exact congrArg Prod.fst heq
    · intro p hp
      simp only [Sn, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
      refine ⟨p.1, Finset.mem_range.mpr (by omega), ?_⟩
      ext
      · rfl
      · dsimp; omega
  have hcard : ((Finset.range N ×ˢ Finset.range N).filter P).card = n - 2 := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hcard0, hcardn]
    omega
  rw [hcard]
  have hmod1 : Nat.ModEq (2 ^ (n - 3)) ((n - 2) * w n n ^ 2) (n - 2) := by
    simpa using (Nat.ModEq.refl (n - 2)).mul (w_n_sq_modEq n hn)
  have hmod2 :
      Nat.ModEq (2 ^ (n - 3))
        (∑ p ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => ¬ P p), F p) 0 :=
    Nat.modEq_zero_iff_dvd.mpr hother_dvd
  simpa using hmod1.add hmod2

lemma main_proof (n k : ℕ) (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    Nat.ModEq (2 ^ (n - 3)) (coronaCount n k) (n - 2) := by
  by_cases hn3 : n = 3
  · subst hn3
    simpa using Nat.modEq_one
  · have hn4 : 4 ≤ n := by omega
    set S := Finset.range ((n - 1) ^ 4)
    have hcount : coronaCount n k = ∑ m ∈ S, term n k m := rfl
    rw [hcount]
    rw [← Finset.sum_filter_add_sum_filter_not S (fun m => swapIdx n m = m) (term n k)]
    rw [← Finset.sum_filter_add_sum_filter_not (S.filter (fun m => swapIdx n m ≠ m))
      (fun m => m < swapIdx n m) (term n k)]
    have hpair :
        ∑ m ∈ (S.filter (fun m => swapIdx n m ≠ m)).filter (fun m => ¬ m < swapIdx n m),
            term n k m =
          ∑ m ∈ (S.filter (fun m => swapIdx n m ≠ m)).filter (fun m => m < swapIdx n m),
            term n k m := by
      refine Finset.sum_bij (fun m _ => swapIdx n m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_filter, S, Finset.mem_range] at hm ⊢
        have hlt := swapIdx_lt n m hn4 hm.1.1
        have hinv := swapIdx_invol n m hn4 hm.1.1
        refine ⟨⟨hlt, ?_⟩, ?_⟩
        · rw [hinv]; exact Ne.symm hm.1.2
        · rw [hinv]; omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_filter, S, Finset.mem_range] at hm₁ hm₂
        have h1 := swapIdx_invol n m₁ hn4 hm₁.1.1
        have h2 := swapIdx_invol n m₂ hn4 hm₂.1.1
        rw [← h1, ← h2, heq]
      · intro m hm
        simp only [Finset.mem_filter, S, Finset.mem_range] at hm
        have hlt := swapIdx_lt n m hn4 hm.1.1
        have hinv := swapIdx_invol n m hn4 hm.1.1
        refine ⟨swapIdx n m, ?_, hinv⟩
        simp only [Finset.mem_filter, S, Finset.mem_range]
        refine ⟨⟨hlt, ?_⟩, ?_⟩
        · rw [hinv]; exact Ne.symm hm.1.2
        · rw [hinv]; omega
      · intro m hm
        simp only [Finset.mem_filter, S, Finset.mem_range] at hm
        exact (term_swapIdx n k m hn4 hm.1.1).symm
    rw [hpair, ← two_mul]
    have hdvd_lower :
        2 ^ (n - 4) ∣
          ∑ m ∈ (S.filter (fun m => swapIdx n m ≠ m)).filter (fun m => m < swapIdx n m),
            term n k m := by
      refine Finset.dvd_sum fun m hm => ?_
      simp only [Finset.mem_filter, S, Finset.mem_range] at hm
      exact nonfixed_term_dvd n k m hn4 hm.1.1 hm.1.2
    have hdvd_two :
        2 ^ (n - 3) ∣
          2 * ∑ m ∈ (S.filter (fun m => swapIdx n m ≠ m)).filter (fun m => m < swapIdx n m),
            term n k m := by
      have hpow : 2 ^ (n - 3) = 2 * 2 ^ (n - 4) := by
        have he : n - 3 = (n - 4) + 1 := by omega
        rw [he, pow_succ, mul_comm]
      rw [hpow]
      exact mul_dvd_mul_left 2 hdvd_lower
    have hmod_nonfixed :
        Nat.ModEq (2 ^ (n - 3))
          (2 * ∑ m ∈ (S.filter (fun m => swapIdx n m ≠ m)).filter (fun m => m < swapIdx n m),
            term n k m) 0 :=
      Nat.modEq_zero_iff_dvd.mpr hdvd_two
    simpa using (fixed_sum_modEq n k hn4 hk1 hk2).add hmod_nonfixed

end OMA.P_oeis_a233332

theorem OMA.solution : type_of% @OMA.S_oeis_a233332.main :=
  OMA.P_oeis_a233332.main_proof
