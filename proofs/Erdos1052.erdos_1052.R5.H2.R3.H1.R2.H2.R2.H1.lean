import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R5.H2.R3.H1.R2.H2.R2.H1: with at most k odd prime power components plus r, the abundancy product stays a fixed distance below 2, which bounds the power of two
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R5_H2_R3_H1_R2_H2_R2.H1 := by
  have gap : ∀ k a b : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (q : ℕ → ℕ), S.card ≤ k → (∀ i ∈ S, 0 < q i) → b * ∏ i ∈ S, (1 + q i) < a * ∏ i ∈ S, q i → b * ∏ i ∈ S, (1 + q i) ≤ 2 ^ B * (a * ∏ i ∈ S, q i - b * ∏ i ∈ S, (1 + q i)) := by
    have aux : ∀ x n : ℕ, n ≤ x → (1 + x) ^ n * (x - n) ≤ x ^ (n + 1) := by
      intro x n
      induction n with
      | zero =>
        intro _
        simp
      | succ n ih =>
        intro hn
        have h1 := ih (by omega)
        obtain ⟨y, hy⟩ : ∃ y, x = n + 1 + y := ⟨x - (n + 1), by omega⟩
        have e1 : x - (n + 1) = y := by omega
        have e2 : x - n = y + 1 := by omega
        rw [e1]
        rw [e2] at h1
        have h2 : (1 + x) * y ≤ x * (y + 1) := by
          have hyx : y ≤ x := by omega
          calc (1 + x) * y = y + x * y := by ring
            _ ≤ x + x * y := by omega
            _ = x * (y + 1) := by ring
        calc (1 + x) ^ (n + 1) * y = (1 + x) ^ n * ((1 + x) * y) := by ring
          _ ≤ (1 + x) ^ n * (x * (y + 1)) := Nat.mul_le_mul_left _ h2
          _ = x * ((1 + x) ^ n * (y + 1)) := by ring
          _ ≤ x * x ^ (n + 1) := Nat.mul_le_mul_left _ h1
          _ = x ^ (n + 1 + 1) := by ring
    have base : ∀ a b : ℕ, b < a → b ≤ 2 ^ b * (a - b) := by
      intro a b hlt
      have h1 : b < 2 ^ b := Nat.lt_two_pow_self
      have h2 : 1 ≤ a - b := by omega
      calc b ≤ 2 ^ b * 1 := by omega
        _ ≤ 2 ^ b * (a - b) := Nat.mul_le_mul_left _ h2
    intro k
    induction k with
    | zero =>
      intro a b
      refine ⟨b, ?_⟩
      intro S q hc _ hlt
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS] at hlt ⊢
      simp only [Finset.prod_empty, mul_one] at hlt ⊢
      exact base a b hlt
    | succ k ih =>
      intro a b
      obtain ⟨M, hM⟩ : ∃ M, M = (k + 1) * (2 * b + 1) + 1 := ⟨_, rfl⟩
      choose g hg using fun y : ℕ => ih (a * y) (b * (1 + y))
      refine ⟨b + 1 + ∑ y ∈ Finset.range M, g y, ?_⟩
      intro S q hc hpos hlt
      obtain ⟨Bt, hBt⟩ : ∃ Bt, Bt = b + 1 + ∑ y ∈ Finset.range M, g y := ⟨_, rfl⟩
      rw [← hBt]
      have hpowmono : ∀ e, e ≤ Bt → ∀ X Y : ℕ, X ≤ 2 ^ e * Y → X ≤ 2 ^ Bt * Y := by
        intro e he X Y h
        exact le_trans h (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) he))
      rcases S.eq_empty_or_nonempty with hS | hne
      · rw [hS] at hlt ⊢
        simp only [Finset.prod_empty, mul_one] at hlt ⊢
        exact hpowmono b (by omega) _ _ (base a b hlt)
      · obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S q hne
        obtain ⟨y, hy⟩ : ∃ y, y = q i0 := ⟨_, rfl⟩
        have hmin' : ∀ j ∈ S, y ≤ q j := by
          intro j hj
          rw [hy]
          exact hmin j hj
        have hypos : 0 < y := by
          rw [hy]
          exact hpos i0 hi0
        have eR := Finset.mul_prod_erase S (fun j => 1 + q j) hi0
        have eQ := Finset.mul_prod_erase S (fun j => q j) hi0
        by_cases hyM : y < M
        · have hcard : (S.erase i0).card ≤ k := by
            rw [Finset.card_erase_of_mem hi0]
            omega
          have hlt' : b * (1 + y) * ∏ j ∈ S.erase i0, (1 + q j) < a * y * ∏ j ∈ S.erase i0, q j := by
            rw [← eR, ← eQ, ← hy] at hlt
            calc b * (1 + y) * ∏ j ∈ S.erase i0, (1 + q j) = b * ((1 + y) * ∏ j ∈ S.erase i0, (1 + q j)) := by ring
              _ < a * (y * ∏ j ∈ S.erase i0, q j) := hlt
              _ = a * y * ∏ j ∈ S.erase i0, q j := by ring
          have hrec := hg y (S.erase i0) q hcard (fun j hj => hpos j (Finset.mem_of_mem_erase hj)) hlt'
          have hgy : g y ≤ Bt := by
            have h2 : g y ≤ ∑ y ∈ Finset.range M, g y :=
              Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hyM)
            omega
          apply hpowmono (g y) hgy
          rw [← eR, ← eQ, ← hy]
          have e1 : b * ((1 + y) * ∏ j ∈ S.erase i0, (1 + q j)) = b * (1 + y) * ∏ j ∈ S.erase i0, (1 + q j) := by ring
          have e2 : a * (y * ∏ j ∈ S.erase i0, q j) = a * y * ∏ j ∈ S.erase i0, q j := by ring
          rw [e1, e2]
          exact hrec
        · have hE1 : (∏ j ∈ S, (1 + q j)) * y ^ S.card ≤ (∏ j ∈ S, q j) * (1 + y) ^ S.card := by
            have h1 : ∏ j ∈ S, ((1 + q j) * y) ≤ ∏ j ∈ S, (q j * (1 + y)) := by
              apply Finset.prod_le_prod
              · intro j _
                exact Nat.zero_le _
              · intro j hj
                have hm := hmin' j hj
                calc (1 + q j) * y = y + q j * y := by ring
                  _ ≤ q j + q j * y := by omega
                  _ = q j * (1 + y) := by ring
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
            exact h1
          have hDpos : 0 < ∏ j ∈ S, q j := Finset.prod_pos hpos
          have hDN : ∏ j ∈ S, q j ≤ ∏ j ∈ S, (1 + q j) :=
            Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun j _ => by omega)
          obtain ⟨n, hn⟩ : ∃ n, n = S.card := ⟨_, rfl⟩
          obtain ⟨Nn, hNn⟩ : ∃ Nn, Nn = ∏ j ∈ S, (1 + q j) := ⟨_, rfl⟩
          obtain ⟨Dd, hDd⟩ : ∃ Dd, Dd = ∏ j ∈ S, q j := ⟨_, rfl⟩
          rw [← hn] at hE1 hc
          rw [← hNn, ← hDd] at hE1 hlt hDN ⊢
          rw [← hDd] at hDpos
          have hny : n * (2 * b + 1) < y := by
            have h1 : n * (2 * b + 1) ≤ (k + 1) * (2 * b + 1) := Nat.mul_le_mul_right _ hc
            rw [hM] at hyM
            omega
          have hnle : n ≤ n * (2 * b + 1) := Nat.le_mul_of_pos_right n (by omega)
          obtain ⟨d, hd⟩ : ∃ d, y = n + d := ⟨y - n, by omega⟩
          have e : y - n = d := by omega
          have h1 := aux y n (by omega)
          rw [e] at h1
          have h2 : y ^ n * (Nn * d) ≤ y ^ n * (Dd * y) := by
            calc y ^ n * (Nn * d) = (Nn * y ^ n) * d := by ring
              _ ≤ (Dd * (1 + y) ^ n) * d := Nat.mul_le_mul_right _ hE1
              _ = Dd * ((1 + y) ^ n * d) := by ring
              _ ≤ Dd * y ^ (n + 1) := Nat.mul_le_mul_left _ h1
              _ = y ^ n * (Dd * y) := by ring
          have h3 : Nn * d ≤ Dd * y := Nat.le_of_mul_le_mul_left h2 (pow_pos hypos n)
          have e3 : n * (2 * b + 1) = 2 * b * n + n := by ring
          have hd2 : 2 * b * n ≤ d := by omega
          have hdpos : 0 < d := by omega
          have h4 : d * (2 * (b * Nn)) ≤ d * (2 * (b * Dd) + Dd) := by
            have h5 : 2 * b * (Nn * d) ≤ 2 * b * (Dd * y) := Nat.mul_le_mul_left _ h3
            have h6 : (2 * b * n) * Dd ≤ d * Dd := Nat.mul_le_mul_right _ hd2
            calc d * (2 * (b * Nn)) = 2 * b * (Nn * d) := by ring
              _ ≤ 2 * b * (Dd * y) := h5
              _ = 2 * b * (Dd * (n + d)) := by rw [hd]
              _ = (2 * b * n) * Dd + d * (2 * (b * Dd)) := by ring
              _ ≤ d * Dd + d * (2 * (b * Dd)) := Nat.add_le_add_right h6 _
              _ = d * (2 * (b * Dd) + Dd) := by ring
          have hC : 2 * (b * Nn) ≤ 2 * (b * Dd) + Dd := Nat.le_of_mul_le_mul_left h4 hdpos
          have hab : b + 1 ≤ a := by
            by_contra hcon
            have h5 : a * Dd ≤ b * Dd := Nat.mul_le_mul_right _ (by omega)
            have h6 : b * Dd ≤ b * Nn := Nat.mul_le_mul_left _ hDN
            omega
          have hQ : b * Dd + Dd ≤ a * Dd := by
            calc b * Dd + Dd = (b + 1) * Dd := by ring
              _ ≤ a * Dd := Nat.mul_le_mul_right _ hab
          have h7 : Dd ≤ 2 * (a * Dd - b * Nn) := by omega
          have h8 : (2 * b + 1) * Dd ≤ (2 * b + 1) * (2 * (a * Dd - b * Nn)) := Nat.mul_le_mul_left _ h7
          have e4 : (2 * b + 1) * Dd = 2 * (b * Dd) + Dd := by ring
          have e5 : (2 * b + 1) * (2 * (a * Dd - b * Nn)) = 2 * ((2 * b + 1) * (a * Dd - b * Nn)) := by ring
          have h9 : b * Nn ≤ (2 * b + 1) * (a * Dd - b * Nn) := by omega
          have h10 : 2 * b + 1 ≤ 2 ^ Bt := by
            have h11 : b < 2 ^ b := Nat.lt_two_pow_self
            have h12 : 2 ^ (b + 1) = 2 * 2 ^ b := by ring
            have h13 : 2 ^ (b + 1) ≤ 2 ^ Bt := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega
          exact le_trans h9 (Nat.mul_le_mul_right _ h10)
  have f15 : ∀ K : ℕ, ∃ B : ℕ, ∀ (S : Finset ℕ) (f : ℕ → ℕ) (t : ℕ), S.card ≤ K → 0 < t → (∀ p ∈ S, 0 < f p) → let N := (1 + t) * ∏ p ∈ S, (1 + f p); let D := t * ∏ p ∈ S, f p; N < 2 * D → N ≤ 2 ^ B * (2 * D - N) := by
    intro K
    obtain ⟨B, hB⟩ := gap (K + 1) 2 1
    refine ⟨B, ?_⟩
    intro S f t hc ht hf N D hND
    obtain ⟨q, hq0, hqs⟩ : ∃ q : ℕ → ℕ, q 0 = t ∧ ∀ p, q (p + 1) = f p :=
      ⟨fun i => if i = 0 then t else f (i - 1), by simp, by intro p; simp⟩
    have h0 : (0:ℕ) ∉ S.image (fun p => p + 1) := by simp
    have hinj : ∀ a ∈ S, ∀ b ∈ S, a + 1 = b + 1 → a = b := by
      intro a _ b _ h
      omega
    have hP1 : ∏ i ∈ insert 0 (S.image (fun p => p + 1)), (1 + q i) = (1 + t) * ∏ p ∈ S, (1 + f p) := by
      rw [Finset.prod_insert h0, Finset.prod_image hinj, hq0]
      congr 1
      exact Finset.prod_congr rfl (fun p _ => by rw [hqs p])
    have hP2 : ∏ i ∈ insert 0 (S.image (fun p => p + 1)), q i = t * ∏ p ∈ S, f p := by
      rw [Finset.prod_insert h0, Finset.prod_image hinj, hq0]
      congr 1
      exact Finset.prod_congr rfl (fun p _ => hqs p)
    have hposT : ∀ i ∈ insert 0 (S.image (fun p => p + 1)), 0 < q i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, hq0]
        exact ht
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        rw [hqs p]
        exact hf p hp
    have hcT : (insert 0 (S.image (fun p => p + 1))).card ≤ K + 1 := by
      have a1 := Finset.card_insert_le (0:ℕ) (S.image (fun p => p + 1))
      have a3 := Finset.card_image_le (s := S) (f := fun p => p + 1)
      omega
    have h := hB _ q hcT hposT (by
      rw [hP1, hP2, one_mul]
      exact hND)
    rw [hP1, hP2, one_mul] at h
    exact h
  intro k
  obtain ⟨B, hB⟩ := f15 k
  refine ⟨B, ?_⟩
  intro m r hk hr hc heq
  have arith : ∀ T X Y B : ℕ, 0 < X → (1 + T) * X = T * (2 * Y) →
      (X < 2 * Y → X ≤ 2 ^ B * (2 * Y - X)) → T ≤ 2 ^ B := by
    intro T X Y B hX h1 h
    have e1 : (1 + T) * X = X + T * X := by ring
    have hlt : X < 2 * Y := by
      by_contra hge
      push_neg at hge
      have h3 := Nat.mul_le_mul_left T hge
      omega
    obtain ⟨Z, hZ⟩ : ∃ Z, 2 * Y = X + Z := ⟨2 * Y - X, by omega⟩
    have h2 := h hlt
    have hZ2 : 2 * Y - X = Z := by omega
    rw [hZ2] at h2
    rw [hZ] at h1
    have e2 : T * (X + Z) = T * X + T * Z := by ring
    have hXZ : X = T * Z := by omega
    have hZpos : 0 < Z := by omega
    rw [hXZ] at h2
    exact Nat.le_of_mul_le_mul_right h2 hZpos
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [Nat.coprime_zero_left] at hc
    exact hr.one_lt.ne' hc
  by_cases h2 : 2 ∣ m
  swap
  · rw [padicValNat.eq_zero_of_not_dvd h2]
    exact Nat.zero_le _
  have h2m : 2 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, hm0⟩
  have hfac : m.factorization 2 = padicValNat 2 m := Nat.factorization_def m Nat.prime_two
  have hP : (1 + 2 ^ padicValNat 2 m) * ∏ p ∈ m.primeFactors.erase 2, (1 + p ^ m.factorization p)
      = ∏ p ∈ m.primeFactors, (1 + p ^ m.factorization p) := by
    rw [← hfac]
    exact Finset.mul_prod_erase m.primeFactors (fun p => 1 + p ^ m.factorization p) h2m
  have hM : 2 ^ padicValNat 2 m * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p = m := by
    rw [← hfac]
    exact (Finset.mul_prod_erase m.primeFactors (fun p => p ^ m.factorization p) h2m).trans
      ((Nat.prod_factorization_eq_prod_primeFactors (fun p k => p ^ k)).symm.trans
        (Nat.factorization_prod_pow_eq_self hm0))
  have heq' : (r + 1) * ((1 + 2 ^ padicValNat 2 m) * ∏ p ∈ m.primeFactors.erase 2, (1 + p ^ m.factorization p))
      = 2 * (2 ^ padicValNat 2 m * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p) * r := by
    rw [hP, hM]
    exact heq
  have hcard : (m.primeFactors.erase 2).card ≤ k :=
    le_trans (Finset.card_le_card (Finset.erase_subset _ _)) hk
  have h := hB (m.primeFactors.erase 2) (fun p => p ^ m.factorization p) r hcard hr.pos
    (fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).pos _)
  have hT := arith (2 ^ padicValNat 2 m)
    ((1 + r) * ∏ p ∈ m.primeFactors.erase 2, (1 + p ^ m.factorization p))
    (r * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p) B
    (Nat.mul_pos (by omega) (Finset.prod_pos (fun p _ => Nat.add_pos_left Nat.one_pos _)))
    (by
      calc (1 + 2 ^ padicValNat 2 m) * ((1 + r) * ∏ p ∈ m.primeFactors.erase 2, (1 + p ^ m.factorization p))
          = (r + 1) * ((1 + 2 ^ padicValNat 2 m) * ∏ p ∈ m.primeFactors.erase 2, (1 + p ^ m.factorization p)) := by ring
        _ = 2 * (2 ^ padicValNat 2 m * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p) * r := heq'
        _ = 2 ^ padicValNat 2 m * (2 * (r * ∏ p ∈ m.primeFactors.erase 2, p ^ m.factorization p)) := by ring)
    h
  by_contra hne
  push_neg at hne
  exact absurd hT (Nat.not_le.mpr (Nat.pow_lt_pow_right (by norm_num) hne))
