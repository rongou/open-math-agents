import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R7.H2.R2.H2.R1.H2.R1.H2: 8x^2+4x+1 over 8x^2 is (1+1/(2x))(1+1/(8x^2+4x)), so the equation is a product of at most m+2 unit-fraction factors with a bounded ratio, and such products have bounded entries
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R2_H2_R1_H2_R1.H2 := by
  have famCore : ∀ k A B : ℕ, 0 < A → ∃ N : ℕ, ∀ (S : Finset ℕ) (q : ℕ → ℕ), S.card ≤ k → (∀ i ∈ S, 0 < q i) → A * ∏ i ∈ S, (1 + q i) = B * ∏ i ∈ S, q i → ∀ i ∈ S, q i ≤ N := by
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
    intro k
    induction k with
    | zero =>
      intro A B hA
      refine ⟨0, ?_⟩
      intro S q hc _ _ i hi
      have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
      rw [hS] at hi
      simp at hi
    | succ k ih =>
      intro A B hA
      choose g hg using fun x : ℕ => ih (A * (1 + x)) (B * x) (Nat.mul_pos hA (by omega))
      refine ⟨(A + 1) * (k + 1) + ∑ y ∈ Finset.range ((A + 1) * (k + 1) + 1), g y, ?_⟩
      intro S q hc hpos heq i hi
      have hne : S.Nonempty := ⟨i, hi⟩
      obtain ⟨i0, hi0, hmin⟩ := Finset.exists_min_image S q hne
      obtain ⟨x, hx⟩ : ∃ x, x = q i0 := ⟨_, rfl⟩
      have hmin' : ∀ j ∈ S, x ≤ q j := by
        intro j hj
        rw [hx]
        exact hmin j hj
      have hxpos : 0 < x := by
        rw [hx]
        exact hpos i0 hi0
      have hQpos : 0 < ∏ j ∈ S, q j := Finset.prod_pos hpos
      have hE1 : (∏ j ∈ S, (1 + q j)) * x ^ S.card ≤ (∏ j ∈ S, q j) * (1 + x) ^ S.card := by
        have h1 : ∏ j ∈ S, ((1 + q j) * x) ≤ ∏ j ∈ S, (q j * (1 + x)) := by
          apply Finset.prod_le_prod
          · intro j _
            exact Nat.zero_le _
          · intro j hj
            have hm := hmin' j hj
            calc (1 + q j) * x = x + q j * x := by ring
              _ ≤ q j + q j * x := by omega
              _ = q j * (1 + x) := by ring
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
        exact h1
      have hBA : A + 1 ≤ B := by
        by_contra hcon
        have hBle : B ≤ A := by omega
        have hlt : ∏ j ∈ S, q j < ∏ j ∈ S, (1 + q j) :=
          Finset.prod_lt_prod_of_nonempty hpos (fun j _ => by omega) hne
        have h1 : A * ∏ j ∈ S, (1 + q j) ≤ A * ∏ j ∈ S, q j := by
          rw [heq]
          exact Nat.mul_le_mul_right _ hBle
        have h2 := Nat.le_of_mul_le_mul_left h1 hA
        omega
      obtain ⟨n, hn⟩ : ∃ n, n = S.card := ⟨_, rfl⟩
      rw [← hn] at hE1 hc
      have hE2 : (A + 1) * x ^ n ≤ A * (1 + x) ^ n := by
        have h1 : (∏ j ∈ S, q j) * ((A + 1) * x ^ n) ≤ (∏ j ∈ S, q j) * (A * (1 + x) ^ n) := by
          calc (∏ j ∈ S, q j) * ((A + 1) * x ^ n) ≤ (∏ j ∈ S, q j) * (B * x ^ n) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hBA)
            _ = (B * ∏ j ∈ S, q j) * x ^ n := by ring
            _ = (A * ∏ j ∈ S, (1 + q j)) * x ^ n := by rw [heq]
            _ = A * ((∏ j ∈ S, (1 + q j)) * x ^ n) := by ring
            _ ≤ A * ((∏ j ∈ S, q j) * (1 + x) ^ n) := Nat.mul_le_mul_left _ hE1
            _ = (∏ j ∈ S, q j) * (A * (1 + x) ^ n) := by ring
        exact Nat.le_of_mul_le_mul_left h1 hQpos
      have hxX : x ≤ (A + 1) * (k + 1) := by
        by_cases hxn : x ≤ n
        · have h7 : (A + 1) * (k + 1) = A * (k + 1) + (k + 1) := by ring
          omega
        · have hnx : n ≤ x := by omega
          have h1 := aux x n hnx
          obtain ⟨d, hd⟩ : ∃ d, x = n + d := ⟨x - n, by omega⟩
          have e : x - n = d := by omega
          rw [e] at h1
          have h2 : x ^ n * ((A + 1) * d) ≤ x ^ n * (A * x) := by
            calc x ^ n * ((A + 1) * d) = ((A + 1) * x ^ n) * d := by ring
              _ ≤ (A * (1 + x) ^ n) * d := Nat.mul_le_mul_right _ hE2
              _ = A * ((1 + x) ^ n * d) := by ring
              _ ≤ A * x ^ (n + 1) := Nat.mul_le_mul_left _ h1
              _ = x ^ n * (A * x) := by ring
          have h3 : (A + 1) * d ≤ A * x := Nat.le_of_mul_le_mul_left h2 (pow_pos hxpos n)
          have h4 : (A + 1) * d = A * d + d := by ring
          have h5 : A * x = A * n + A * d := by
            rw [hd]
            ring
          have h6 : A * n ≤ A * (k + 1) := Nat.mul_le_mul_left _ hc
          have h7 : (A + 1) * (k + 1) = A * (k + 1) + (k + 1) := by ring
          omega
      have eR := Finset.mul_prod_erase S (fun j => 1 + q j) hi0
      have eQ := Finset.mul_prod_erase S (fun j => q j) hi0
      have heq' : (A * (1 + x)) * ∏ j ∈ S.erase i0, (1 + q j) = (B * x) * ∏ j ∈ S.erase i0, q j := by
        rw [← eR, ← eQ] at heq
        rw [hx]
        calc A * (1 + q i0) * ∏ j ∈ S.erase i0, (1 + q j)
              = A * ((1 + q i0) * ∏ j ∈ S.erase i0, (1 + q j)) := by ring
          _ = B * (q i0 * ∏ j ∈ S.erase i0, q j) := heq
          _ = B * q i0 * ∏ j ∈ S.erase i0, q j := by ring
      have hcard : (S.erase i0).card ≤ k := by
        rw [Finset.card_erase_of_mem hi0]
        omega
      have hrest := hg x (S.erase i0) q hcard (fun j hj => hpos j (Finset.mem_of_mem_erase hj)) heq'
      by_cases hii : i = i0
      · rw [hii, ← hx]
        omega
      · have h1 := hrest i (Finset.mem_erase.mpr ⟨hii, hi⟩)
        have h2 : g x ≤ ∑ y ∈ Finset.range ((A + 1) * (k + 1) + 1), g y :=
          Finset.single_le_sum (f := g) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        omega
  intro D m
  have W : ∀ A B : ℕ, ∃ N : ℕ, ∀ (T : Finset ℕ) (u v : ℕ), T.card ≤ m → 0 < u → 0 < v → (∀ q ∈ T, 0 < q) →
      (A + 1) * ((1 + u) * ((1 + v) * ∏ q ∈ T, (1 + q))) = B * (u * (v * ∏ q ∈ T, q)) → u ≤ N := by
    intro A B
    obtain ⟨N, hN⟩ := famCore (m + 2) (A + 1) B (Nat.succ_pos A)
    refine ⟨N, ?_⟩
    intro T u v hc hu hv hT heq
    obtain ⟨q, hq0, hq1, hqs⟩ : ∃ q : ℕ → ℕ, q 0 = u ∧ q 1 = v ∧ ∀ p, q (p + 2) = p :=
      ⟨fun i => if i = 0 then u else if i = 1 then v else i - 2, by simp, by simp, by intro p; simp⟩
    have h1 : (1:ℕ) ∉ T.image (fun p => p + 2) := by simp
    have h0 : (0:ℕ) ∉ insert 1 (T.image (fun p => p + 2)) := by simp
    have hinj : ∀ a ∈ T, ∀ b ∈ T, a + 2 = b + 2 → a = b := by
      intro a _ b _ h
      omega
    have hP1 : ∏ i ∈ insert 0 (insert 1 (T.image (fun p => p + 2))), (1 + q i) = (1 + u) * ((1 + v) * ∏ p ∈ T, (1 + p)) := by
      rw [Finset.prod_insert h0, Finset.prod_insert h1, Finset.prod_image hinj, hq0, hq1]
      congr 2
      exact Finset.prod_congr rfl (fun p _ => by rw [hqs p])
    have hP2 : ∏ i ∈ insert 0 (insert 1 (T.image (fun p => p + 2))), q i = u * (v * ∏ p ∈ T, p) := by
      rw [Finset.prod_insert h0, Finset.prod_insert h1, Finset.prod_image hinj, hq0, hq1]
      congr 2
      exact Finset.prod_congr rfl (fun p _ => hqs p)
    have hposT : ∀ i ∈ insert 0 (insert 1 (T.image (fun p => p + 2))), 0 < q i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, hq0]
        exact hu
      · rcases Finset.mem_insert.mp h with h | h
        · rw [h, hq1]
          exact hv
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
          rw [hqs p]
          exact hT p hp
    have hcT : (insert 0 (insert 1 (T.image (fun p => p + 2)))).card ≤ m + 2 := by
      have a1 := Finset.card_insert_le (0:ℕ) (insert 1 (T.image (fun p => p + 2)))
      have a2 := Finset.card_insert_le (1:ℕ) (T.image (fun p => p + 2))
      have a3 := Finset.card_image_le (s := T) (f := fun p => p + 2)
      omega
    have hall := hN _ q hcT hposT (by rw [hP1, hP2]; exact heq)
    have h := hall 0 (Finset.mem_insert_self _ _)
    rw [hq0] at h
    exact h
  choose N hN using W
  refine ⟨∑ A ∈ Finset.range (D + 1), ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B, ?_⟩
  intro n d s hd T hc hT heq
  have hbound : ∀ A B : ℕ, A < D + 1 → B < D + 2 ^ (m + 2) + 1 →
      N A B ≤ ∑ A ∈ Finset.range (D + 1), ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B := by
    intro A B hA hB
    have h1 : N A B ≤ ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B :=
      Finset.single_le_sum (f := fun B => N A B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hB)
    have h2 : ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B ≤ ∑ A ∈ Finset.range (D + 1), ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B :=
      Finset.single_le_sum (f := fun A => ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hA)
    exact le_trans h1 h2
  have hTne : ∀ p ∈ T, (p : ℚ) ≠ 0 := by
    intro p hp
    exact_mod_cast (hT p hp).ne'
  have hprod : (∏ p ∈ T, (1 + 1 / (p : ℚ))) * ((∏ p ∈ T, p : ℕ) : ℚ) = ((∏ p ∈ T, (1 + p) : ℕ) : ℚ) := by
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp0 := hTne p hp
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, one_div, inv_mul_cancel₀ hp0, add_comm (p : ℚ) 1]
  have hE1q : (8 * ((2:ℚ)^n)^2 + 4 * 2^n + 1) * ((∏ p ∈ T, (1 + p) : ℕ) : ℚ) = (d : ℚ) * 2^s * ((∏ p ∈ T, p : ℕ) : ℚ) := by
    rw [← hprod, ← mul_assoc, heq]
  have hE1 : (8 * (2^n)^2 + 4 * 2^n + 1) * ∏ p ∈ T, (1 + p) = d * 2 ^ s * ∏ p ∈ T, p := by
    exact_mod_cast hE1q
  have hP0pos : 0 < ∏ p ∈ T, p := Finset.prod_pos hT
  have hP01 : ∏ p ∈ T, p ≤ ∏ p ∈ T, (1 + p) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p _ => by omega)
  have hP1le : ∏ p ∈ T, (1 + p) ≤ 2 ^ m * ∏ p ∈ T, p := by
    have h1 : ∏ p ∈ T, (1 + p) ≤ ∏ p ∈ T, (2 * p) :=
      Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => by have := hT p hp; omega)
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hc))
  obtain ⟨x, hx⟩ : ∃ x : ℕ, x = 2 ^ n := ⟨_, rfl⟩
  have hxpos : 0 < x := by
    rw [hx]
    positivity
  have hnx : n < x := by
    rw [hx]
    exact Nat.lt_two_pow_self
  rw [← hx] at hE1
  obtain ⟨u, hu⟩ : ∃ u : ℕ, u = 2 * x := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : ℕ, w = 8 * x ^ 2 + 4 * x := ⟨_, rfl⟩
  have hu0 : 0 < u := by omega
  have hw0 : 0 < w := by
    have h1 : 0 < 4 * x := by omega
    omega
  obtain ⟨P1, hP1⟩ : ∃ P1 : ℕ, P1 = ∏ p ∈ T, (1 + p) := ⟨_, rfl⟩
  obtain ⟨P0, hP0⟩ : ∃ P0 : ℕ, P0 = ∏ p ∈ T, p := ⟨_, rfl⟩
  rw [← hP1, ← hP0] at hE1 hP01 hP1le
  rw [← hP0] at hP0pos
  have hP1pos : 0 < P1 := lt_of_lt_of_le hP0pos hP01
  have hRpos : 0 < u * (w * P0) := Nat.mul_pos hu0 (Nat.mul_pos hw0 hP0pos)
  have hRL : u * (w * P0) < (1 + u) * ((1 + w) * P1) := by
    have h1 : u * (w * P0) ≤ u * (w * P1) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hP01)
    have e : (1 + u) * ((1 + w) * P1) = u * (w * P1) + (P1 + u * P1 + w * P1) := by ring
    rw [e]
    omega
  have hLle : (1 + u) * ((1 + w) * P1) ≤ 2 ^ (m + 2) * (u * (w * P0)) := by
    calc (1 + u) * ((1 + w) * P1) ≤ (2 * u) * ((2 * w) * (2 ^ m * P0)) :=
          Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hP1le)
      _ = 2 ^ (m + 2) * (u * (w * P0)) := by ring
  have hfin : u ≤ ∑ A ∈ Finset.range (D + 1), ∑ B ∈ Finset.range (D + 2 ^ (m + 2) + 1), N A B := by
    rcases Nat.le_total s (2 * n + 3) with hs | hs
    · obtain ⟨j, hj⟩ : ∃ j, j + s = 2 * n + 3 := ⟨2 * n + 3 - s, by omega⟩
      have h23 : 2 ^ j * 2 ^ s = 8 * x ^ 2 := by
        rw [← pow_add, hj, hx]
        ring
      have key : 2 ^ j * ((1 + u) * ((1 + w) * P1)) = d * (u * (w * P0)) := by
        calc 2 ^ j * ((1 + u) * ((1 + w) * P1)) = 2 ^ j * ((1 + 2 * x) * ((8 * x ^ 2 + 4 * x + 1) * P1)) := by
              rw [hu, hw]
              ring
          _ = 2 ^ j * ((1 + 2 * x) * (d * 2 ^ s * P0)) := by rw [hE1]
          _ = d * (1 + 2 * x) * (2 ^ j * 2 ^ s) * P0 := by ring
          _ = d * (1 + 2 * x) * (8 * x ^ 2) * P0 := by rw [h23]
          _ = d * (u * (w * P0)) := by
              rw [hu, hw]
              ring
      have hjpos : 0 < 2 ^ j := by positivity
      have hlt : 2 ^ j < d := by
        by_contra hge
        have hge' : d ≤ 2 ^ j := by omega
        have h1 : d * (u * (w * P0)) ≤ 2 ^ j * (u * (w * P0)) := Nat.mul_le_mul_right _ hge'
        have h2 : 2 ^ j * (u * (w * P0)) < 2 ^ j * ((1 + u) * ((1 + w) * P1)) := mul_lt_mul_of_pos_left hRL hjpos
        omega
      have h3 := hN (2 ^ j - 1) d T u w hc hu0 hw0 hT (by
        rw [Nat.sub_add_cancel hjpos, ← hP1, ← hP0]
        exact key)
      exact le_trans h3 (hbound _ _ (by omega) (Nat.lt_succ_of_le (le_trans hd (Nat.le_add_right _ _))))
    · obtain ⟨j, hj⟩ : ∃ j, s = 2 * n + 3 + j := ⟨s - (2 * n + 3), by omega⟩
      have h23 : 2 ^ s = 2 ^ j * (8 * x ^ 2) := by
        rw [hj, hx]
        ring
      have key : (0 + 1) * ((1 + u) * ((1 + w) * P1)) = (d * 2 ^ j) * (u * (w * P0)) := by
        calc (0 + 1) * ((1 + u) * ((1 + w) * P1)) = (1 + 2 * x) * ((8 * x ^ 2 + 4 * x + 1) * P1) := by
              rw [hu, hw]
              ring
          _ = (1 + 2 * x) * (d * 2 ^ s * P0) := by rw [hE1]
          _ = (1 + 2 * x) * (d * (2 ^ j * (8 * x ^ 2)) * P0) := by rw [h23]
          _ = (d * 2 ^ j) * (u * (w * P0)) := by
              rw [hu, hw]
              ring
      have hle : d * 2 ^ j ≤ 2 ^ (m + 2) := by
        by_contra hgt
        have hgt' : 2 ^ (m + 2) < d * 2 ^ j := by omega
        have h2 : 2 ^ (m + 2) * (u * (w * P0)) < (d * 2 ^ j) * (u * (w * P0)) := mul_lt_mul_of_pos_right hgt' hRpos
        omega
      have h3 := hN 0 (d * 2 ^ j) T u w hc hu0 hw0 hT (by
        rw [← hP1, ← hP0]
        exact key)
      exact le_trans h3 (hbound _ _ (by omega) (Nat.lt_succ_of_le (le_trans hle (Nat.le_add_left _ _))))
  omega
