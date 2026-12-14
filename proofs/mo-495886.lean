import OMAStatements.S_mo_495886


open Finset Filter OMA.S_mo_495886

/-- Sums of at most `k` elements of `B`. -/
def T (B : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k + 1 => T B k ∪ Finset.image₂ (· + ·) (T B k) B

lemma T_succ (B : Finset ℕ) (k : ℕ) : T B k ⊆ T B (k + 1) := subset_union_left

lemma T_mono (B : Finset ℕ) {k l : ℕ} (h : k ≤ l) : T B k ⊆ T B l := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (T_succ B _)

lemma card_T (B : Finset ℕ) (k : ℕ) : (T B k).card ≤ (B.card + 1) ^ k := by
  induction k with
  | zero => simp [T]
  | succ k ih =>
    calc (T B (k + 1)).card ≤ (T B k).card + (Finset.image₂ (· + ·) (T B k) B).card :=
          card_union_le _ _
      _ ≤ (T B k).card + (T B k).card * B.card := by
          have := card_image₂_le (· + ·) (T B k) B
          omega
      _ = (T B k).card * (B.card + 1) := by ring
      _ ≤ (B.card + 1) ^ k * (B.card + 1) := Nat.mul_le_mul_right _ ih
      _ = (B.card + 1) ^ (k + 1) := by ring

lemma mem_T (B : Finset ℕ) (s : Multiset ℕ) :
    ∀ k, (∀ x ∈ s, x ∈ B) → s.card ≤ k → s.sum ∈ T B k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k _ _
    simp only [Multiset.sum_zero]
    exact T_mono B (Nat.zero_le k) (by simp [T])
  | cons x t ih =>
    intro k hB hc
    rw [Multiset.card_cons] at hc
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have ht := ih k' (fun y hy => hB y (Multiset.mem_cons_of_mem hy)) (by omega)
    rw [Multiset.sum_cons]
    apply mem_union_right
    rw [add_comm]
    exact mem_image₂_of_mem ht (hB x (Multiset.mem_cons_self x t))

theorem OMA.solution : type_of% @OMA.S_mo_495886.main := by
  classical
  intro a h hle hsup ⟨k, hk⟩
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hk
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · obtain ⟨s, -, hc, hs⟩ := hn0 (n0 + 1) (by omega)
    have : s = 0 := Multiset.card_eq_zero.1 (by omega)
    subst this
    simp at hs
  obtain ⟨i0, hi0⟩ := eventually_atTop.1 (hsup (2 * k))
  obtain ⟨c, hc⟩ : ∃ c, c = 2 ^ k := ⟨_, rfl⟩
  set M := c + n0 + i0 + 3 with hM
  set N := M ^ (2 * k) with hN
  set A : Set ℕ := insert 1 (Set.range a) with hA
  set B : Finset ℕ := (range (N + 1)).filter (fun x => x ∈ A) with hB
  -- every number in [n0, N] is a sum of at most k elements of B
  have hsub : Icc n0 N ⊆ T B k := by
    intro n hn
    rw [mem_Icc] at hn
    obtain ⟨s, hsA, hc, hs⟩ := hn0 n hn.1
    rw [← hs]
    refine mem_T B s k (fun x hx => ?_) hc
    rw [hB, mem_filter, mem_range]
    refine ⟨?_, hsA x hx⟩
    have := Multiset.le_sum_of_mem hx
    omega
  -- B is small
  have hBsub : B ⊆ insert 1 ((range (i0 + M + 1)).image a) := by
    intro x hx
    rw [hB, mem_filter, mem_range] at hx
    obtain ⟨hxN, hxA⟩ := hx
    rw [hA, Set.mem_insert_iff, Set.mem_range] at hxA
    rcases hxA with rfl | ⟨i, rfl⟩
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      refine mem_image.2 ⟨i, ?_, rfl⟩
      rw [mem_range]
      by_contra hi
      have hi' : i0 ≤ i := by omega
      have h1 : i ^ (2 * k) ≤ M ^ (2 * k) := by
        have := hi0 i hi'
        have := hle i
        omega
      have h2 : i ≤ M := (Nat.pow_le_pow_iff_left (by omega)).1 h1
      omega
  have hBcard : B.card + 1 ≤ 2 * M := by
    have h1 := card_le_card hBsub
    have h2 := card_insert_le 1 ((range (i0 + M + 1)).image a)
    have h3 : ((range (i0 + M + 1)).image a).card ≤ i0 + M + 1 :=
      card_image_le.trans (by simp)
    omega
  have hcount : N + 1 - n0 ≤ (2 * M) ^ k := by
    have h1 := card_le_card hsub
    rw [Nat.card_Icc] at h1
    exact h1.trans ((card_T B k).trans (Nat.pow_le_pow_left hBcard k))
  -- arithmetic contradiction
  set P := M ^ k with hP
  have hNP : N = P * P := by rw [hN, hP, ← pow_add]; ring_nf
  have hPM : M ≤ P := Nat.le_self_pow (by omega) M
  have h2P : (2 * M) ^ k = c * P := by rw [mul_pow, hc]
  have hbig : c * P + n0 + 1 ≤ P * P := by nlinarith
  rw [h2P, hNP] at hcount
  generalize P * P = Q at hcount hbig
  generalize c * P = R at hcount hbig
  omega

