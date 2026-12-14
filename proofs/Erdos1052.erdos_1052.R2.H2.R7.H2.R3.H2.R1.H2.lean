import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R7.H2.R3.H2.R1.H2: finitely many ways to write a fixed ratio as a product of at most k factors 1 + 1/x: the smallest x is bounded, then induction on k
-- Credit: @jacobtop-tcg

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H2_R3_H2_R1.H2 := by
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
  have famGen : ∀ k A B : ℕ, 0 < A → ∃ N : ℕ, ∀ (x : ℕ) (S : Finset ℕ), 0 < x → (∀ p ∈ S, 0 < p) → S.card ≤ k → A * ((1 + x) * ∏ p ∈ S, (1 + p)) = B * (x * ∏ p ∈ S, p) → x ≤ N ∧ ∀ p ∈ S, p ≤ N := by
    intro k A B hA
    obtain ⟨N, hN⟩ := famCore (k + 1) A B hA
    refine ⟨N, ?_⟩
    intro x S hx hS hc heq
    obtain ⟨q, hq0, hqs⟩ : ∃ q : ℕ → ℕ, q 0 = x ∧ ∀ p, q (p + 1) = p :=
      ⟨fun i => if i = 0 then x else i - 1, by simp, by intro p; simp⟩
    have h0 : (0:ℕ) ∉ S.image (fun p => p + 1) := by simp
    have hinj : ∀ a ∈ S, ∀ b ∈ S, a + 1 = b + 1 → a = b := by
      intro a _ b _ h
      omega
    have hP1 : ∏ i ∈ insert 0 (S.image (fun p => p + 1)), (1 + q i) = (1 + x) * ∏ p ∈ S, (1 + p) := by
      rw [Finset.prod_insert h0, Finset.prod_image hinj, hq0]
      congr 1
      exact Finset.prod_congr rfl (fun p _ => by rw [hqs p])
    have hP2 : ∏ i ∈ insert 0 (S.image (fun p => p + 1)), q i = x * ∏ p ∈ S, p := by
      rw [Finset.prod_insert h0, Finset.prod_image hinj, hq0]
      congr 1
      exact Finset.prod_congr rfl (fun p _ => hqs p)
    have hposT : ∀ i ∈ insert 0 (S.image (fun p => p + 1)), 0 < q i := by
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · rw [h, hq0]
        exact hx
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
        rw [hqs p]
        exact hS p hp
    have hcT : (insert 0 (S.image (fun p => p + 1))).card ≤ k + 1 := by
      have h1 := Finset.card_insert_le (0:ℕ) (S.image (fun p => p + 1))
      have h2 := Finset.card_image_le (s := S) (f := fun p => p + 1)
      omega
    have hall := hN _ q hcT hposT (by rw [hP1, hP2]; exact heq)
    constructor
    · have h := hall 0 (Finset.mem_insert_self _ _)
      rw [hq0] at h
      exact h
    · intro p hp
      have h := hall (p + 1) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hp))
      rw [hqs p] at h
      exact h
  intro C D B _ hD
  obtain ⟨N, hN⟩ := famGen B D (2 * C) hD
  apply Set.Finite.subset (Set.finite_Iic N)
  rintro a ⟨S, hc, hS, heq⟩
  have hkey : D * ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) = 2 * C * (2 ^ a * ∏ p ∈ S, p) := by
    have e : ∏ p ∈ S, (p + 1) = ∏ p ∈ S, (1 + p) := Finset.prod_congr rfl (fun p _ => add_comm p 1)
    have e1 : D * ((1 + 2 ^ a) * ∏ p ∈ S, (1 + p)) = (2 ^ a + 1) * D * (∏ p ∈ S, (1 + p)) := by ring
    have e2 : 2 * C * (2 ^ a * ∏ p ∈ S, p) = 2 ^ (a + 1) * C * (∏ p ∈ S, p) := by ring
    rw [e1, e2, ← e]
    exact heq
  have h := (hN (2 ^ a) S (by positivity) hS hc hkey).1
  have h2 : a < 2 ^ a := Nat.lt_two_pow_self
  exact Set.mem_Iic.mpr (by omega)
