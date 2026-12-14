import OMAReductions.R_Erdos1026_erdos_1026_R1

-- Step Erdos1026.erdos_1026.R1.H2: hypothesis H2 of reduction Erdos1026.erdos_1026.R1
-- Credit: @scipher888

theorem OMA.solution : OMA.R_Erdos1026_erdos_1026_R1.H2 := by
  intro c hc
  by_contra hgt
  push Not at hgt
  set ε : ℝ := (c - 1) / 2 with hε_def
  have hε : 0 < ε := by linarith
  have hev := hc ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
  set k : ℕ := max (max N 1) (M + 1)
  have hk1 : 1 ≤ k := le_trans (le_max_right N 1) (le_max_left _ _)
  have hkN : N ≤ k ^ 2 := by
    have h1 : N ≤ k := le_trans (le_max_left N 1) (le_max_left _ _)
    calc N ≤ k := h1
      _ = k * 1 := (Nat.mul_one k).symm
      _ ≤ k * k := Nat.mul_le_mul_left k hk1
      _ = k ^ 2 := (sq k).symm
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_eps : 1 < ε * (k : ℝ) := by
    have hkM : (M : ℝ) < (k : ℝ) := by
      have : M < k := lt_of_lt_of_le (Nat.lt_succ_self M) (le_max_right _ _)
      exact Nat.cast_lt.mpr this
    have h1 : 1 / ε < (k : ℝ) := lt_trans hM hkM
    linarith [(div_lt_iff₀ hε).mp h1]
  let f : Fin (k ^ 2) → ℕ := fun i => k * (i.val / k) + (k - 1 - i.val % k)
  let x : Fin (k ^ 2) → ℝ := fun i => 1 + (f i : ℝ) / (k : ℝ) ^ 4
  have hf_lt : ∀ i : Fin (k ^ 2), f i < k ^ 2 := by
    intro i
    have hq : i.val / k < k := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [sq] using i.isLt)
    have hr : k - 1 - i.val % k < k := by omega
    dsimp [f]
    nlinarith
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hri : k - 1 - i.val % k < k := by omega
    have hrj : k - 1 - j.val % k < k := by omega
    have hdiv : i.val / k = j.val / k := by
      have h1 : f i / k = i.val / k := by
        dsimp [f]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hri, add_zero]
      have h2 : f j / k = j.val / k := by
        dsimp [f]
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hrj, add_zero]
      rw [← h1, ← h2, hij]
    have hmod : i.val % k = j.val % k := by
      have h1 : f i % k = k - 1 - i.val % k := by
        dsimp [f]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hri]
      have h2 : f j % k = k - 1 - j.val % k := by
        dsimp [f]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrj]
      have heq : k - 1 - i.val % k = k - 1 - j.val % k := by rw [← h1, ← h2, hij]
      have hmi : i.val % k < k := Nat.mod_lt _ (by omega)
      have hmj : j.val % k < k := Nat.mod_lt _ (by omega)
      omega
    exact Fin.ext (by
      rw [← Nat.div_add_mod i.val k, ← Nat.div_add_mod j.val k, hdiv, hmod])
  have hx_inj : Function.Injective x := by
    intro i j hij
    have h1 : (f i : ℝ) / (k : ℝ) ^ 4 = (f j : ℝ) / (k : ℝ) ^ 4 := by
      dsimp [x] at hij; linarith
    have h2 : (f i : ℝ) = (f j : ℝ) := (div_left_inj' (by positivity)).mp h1
    exact hf_inj (Nat.cast_injective h2)
  have hx_ge1 : ∀ i : Fin (k ^ 2), 1 ≤ x i := by
    intro i; dsimp [x]
    have : (0 : ℝ) ≤ (f i : ℝ) / (k : ℝ) ^ 4 := by positivity
    linarith
  have hx_pos : ∀ i : Fin (k ^ 2), 0 < x i := fun i => lt_of_lt_of_le zero_lt_one (hx_ge1 i)
  have hx_le : ∀ i : Fin (k ^ 2), x i ≤ 1 + 1 / (k : ℝ) ^ 2 := by
    intro i
    dsimp [x]
    have hfi : (f i : ℝ) ≤ (k : ℝ) ^ 2 := by exact_mod_cast le_of_lt (hf_lt i)
    have hdiv : (f i : ℝ) / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  obtain ⟨S, ⟨I, hmono, hS⟩, hbound⟩ := hN (k ^ 2) hkN x hx_inj hx_pos
  have hI_card : I.card ≤ k := by
    rcases hmono with hinc | hdec
    · -- In an increasing subsequence, `i ↦ i.val / k` is injective on `I`
      have hinj : Set.InjOn (fun i : Fin (k ^ 2) =>
          (⟨i.val / k, (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [sq] using i.isLt)⟩ : Fin k)) ↑I := by
        intro i hi j hj heq
        have hq : i.val / k = j.val / k := Fin.mk.inj heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hle : x i ≤ x j := hinc hi hj (le_of_lt hij)
          have hfle : f i ≤ f j := by
            have h1 : (f i : ℝ) / (k : ℝ) ^ 4 ≤ (f j : ℝ) / (k : ℝ) ^ 4 := by dsimp [x] at hle; linarith
            have h2 : (f i : ℝ) ≤ (f j : ℝ) := (div_le_div_iff_of_pos_right (by positivity)).mp h1
            exact_mod_cast h2
          have hmod_lt : i.val % k < j.val % k := by
            have h1 := Nat.div_add_mod i.val k
            have h2 := Nat.div_add_mod j.val k
            rw [hq] at h1
            have hlt : i.val < j.val := hij
            omega
          have hmj : j.val % k < k := Nat.mod_lt _ (by omega)
          dsimp [f] at hfle
          rw [hq] at hfle
          omega
        · have hle : x j ≤ x i := hinc hj hi (le_of_lt hji)
          have hfle : f j ≤ f i := by
            have h1 : (f j : ℝ) / (k : ℝ) ^ 4 ≤ (f i : ℝ) / (k : ℝ) ^ 4 := by dsimp [x] at hle; linarith
            have h2 : (f j : ℝ) ≤ (f i : ℝ) := (div_le_div_iff_of_pos_right (by positivity)).mp h1
            exact_mod_cast h2
          have hmod_lt : j.val % k < i.val % k := by
            have h1 := Nat.div_add_mod i.val k
            have h2 := Nat.div_add_mod j.val k
            rw [hq] at h1
            have hlt : j.val < i.val := hji
            omega
          have hmi : i.val % k < k := Nat.mod_lt _ (by omega)
          dsimp [f] at hfle
          rw [hq] at hfle
          omega
      calc I.card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
        _ = k := by simp
    · -- In a decreasing subsequence, `i ↦ i.val % k` is injective on `I`
      have hinj : Set.InjOn (fun i : Fin (k ^ 2) =>
          (⟨i.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k)) ↑I := by
        intro i hi j hj heq
        have hr : i.val % k = j.val % k := Fin.mk.inj heq
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hle : x j ≤ x i := hdec hi hj (le_of_lt hij)
          have hfle : f j ≤ f i := by
            have h1 : (f j : ℝ) / (k : ℝ) ^ 4 ≤ (f i : ℝ) / (k : ℝ) ^ 4 := by dsimp [x] at hle; linarith
            have h2 : (f j : ℝ) ≤ (f i : ℝ) := (div_le_div_iff_of_pos_right (by positivity)).mp h1
            exact_mod_cast h2
          have hq_lt : i.val / k < j.val / k := by
            have h1 := Nat.div_add_mod i.val k
            have h2 := Nat.div_add_mod j.val k
            have hlt : i.val < j.val := hij
            nlinarith
          have hri : k - 1 - i.val % k < k := by omega
          dsimp [f] at hfle
          nlinarith
        · have hle : x i ≤ x j := hdec hj hi (le_of_lt hji)
          have hfle : f i ≤ f j := by
            have h1 : (f i : ℝ) / (k : ℝ) ^ 4 ≤ (f j : ℝ) / (k : ℝ) ^ 4 := by dsimp [x] at hle; linarith
            have h2 : (f i : ℝ) ≤ (f j : ℝ) := (div_le_div_iff_of_pos_right (by positivity)).mp h1
            exact_mod_cast h2
          have hq_lt : j.val / k < i.val / k := by
            have h1 := Nat.div_add_mod i.val k
            have h2 := Nat.div_add_mod j.val k
            have hlt : j.val < i.val := hji
            nlinarith
          have hrj : k - 1 - j.val % k < k := by omega
          dsimp [f] at hfle
          nlinarith
      calc I.card ≤ (Finset.univ : Finset (Fin k)).card :=
            Finset.card_le_card_of_injOn _ (fun _ _ => Finset.mem_univ _) hinj
        _ = k := by simp
  have hS_upper : S ≤ (k : ℝ) + 1 := by
    rw [← hS]
    calc ∑ i ∈ I, x i ≤ ∑ _i ∈ I, (1 + 1 / (k : ℝ) ^ 2) := Finset.sum_le_sum fun i _ => hx_le i
      _ = (I.card : ℝ) * (1 + 1 / (k : ℝ) ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (k : ℝ) * (1 + 1 / (k : ℝ) ^ 2) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hI_card)
          positivity
      _ = (k : ℝ) + 1 / (k : ℝ) := by field_simp
      _ ≤ (k : ℝ) + 1 := by
          have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have : 1 / (k : ℝ) ≤ 1 := div_le_one_of_le₀ hk1' (le_of_lt hkpos)
          linarith
  have hsum_lower : ((k : ℝ) ^ 2) ≤ ∑ i : Fin (k ^ 2), x i := by
    calc (k : ℝ) ^ 2 = ∑ _i : Fin (k ^ 2), (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin (k ^ 2), x i := Finset.sum_le_sum fun i _ => hx_ge1 i
  have hsqrt : Real.sqrt ((k ^ 2 : ℕ) : ℝ) = (k : ℝ) := by
    rw [Nat.cast_pow, Real.sqrt_sq (le_of_lt hkpos)]
  rw [hsqrt] at hbound
  have hce : c - ε = 1 + ε := by rw [hε_def]; ring
  rw [hce] at hbound
  have hlower : (1 + ε) * (k : ℝ) ≤ S := by
    calc (1 + ε) * (k : ℝ) = (1 + ε) / (k : ℝ) * (k : ℝ) ^ 2 := by field_simp
      _ ≤ (1 + ε) / (k : ℝ) * ∑ i : Fin (k ^ 2), x i := by
          apply mul_le_mul_of_nonneg_left hsum_lower
          positivity
      _ ≤ S := hbound
  linarith
