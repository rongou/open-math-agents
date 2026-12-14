import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R2.H2.R1
-- H2 := starts a < N whose window (a, a+W] meets a multiple of p^2 for a prime p > B have density below 1/D.
-- Proof: for fixed shift j and k in (B, sqrt(N+W)] at most N/k^2 + 1 starts; summing, the count is at most
-- W (N/B + sqrt(N+W)) by the telescoping bound sum N/k^2 <= N/B; take B = 2DW + 1 and N large.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos396.erdos_396.R1.H2.R1.H3.R2.H1.R3.H3.R3.H1.lean (via LTS Wiki)
-- (the lemmas sum_inv_sq_le and sum_div_sq_le are copied from that file)

open scoped Classical BigOperators

namespace OMA.ST0E396b

lemma sum_inv_sq_le (B d : ℕ) (hB : 0 < B) :
    ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) ≤ (1 : ℚ) / (B : ℚ) := by
  have htel : ∀ k : ℕ,
      ∑ j ∈ Finset.range k,
        ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) =
        (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + k : ℕ) : ℚ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((B + (k + 1) : ℕ) : ℚ) = ((B + k + 1 : ℕ) : ℚ) := by
        push_cast; ring
      rw [hcast]
      ring
  have hstep : ∀ j ∈ Finset.range d,
      (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2 ≤
        (1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) := by
    intro j _
    have ha : (0 : ℚ) < ((B + j : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j)
    have hb : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j + 1)
    have hdiff : ((B + j + 1 : ℕ) : ℚ) - ((B + j : ℕ) : ℚ) = 1 := by push_cast; ring
    have hle : ((B + j : ℕ) : ℚ) ≤ ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : B + j ≤ B + j + 1)
    rw [div_sub_div _ _ ha.ne' hb.ne', one_mul, mul_one, hdiff]
    exact one_div_le_one_div_of_le (mul_pos ha hb) (by nlinarith)
  calc ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2)
      ≤ ∑ j ∈ Finset.range d,
          ((1 : ℚ) / ((B + j : ℕ) : ℚ) - (1 : ℚ) / ((B + j + 1 : ℕ) : ℚ)) :=
        Finset.sum_le_sum hstep
    _ = (1 : ℚ) / (B : ℚ) - (1 : ℚ) / ((B + d : ℕ) : ℚ) := htel d
    _ ≤ (1 : ℚ) / (B : ℚ) := by
        have hpos : (0 : ℚ) ≤ (1 : ℚ) / ((B + d : ℕ) : ℚ) := by positivity
        linarith

lemma sum_div_sq_le (T B S : ℕ) (hB : 0 < B) :
    ∑ k ∈ Finset.Ioc B S, T / k ^ 2 ≤ T / B := by
  by_cases hBS : S ≤ B
  · have hE : Finset.Ioc B S = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    exact Nat.zero_le _
  · have hBS' : B < S := by omega
    let d := S - B
    have hbij : ∑ k ∈ Finset.Ioc B S, T / k ^ 2 =
        ∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 := by
      refine Finset.sum_nbij (fun k => k - B - 1) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        rw [Finset.mem_range]
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_coe, Finset.mem_Ioc] at hk₁ hk₂
        dsimp only at heq
        omega
      · intro j hj
        rw [Finset.mem_coe, Finset.mem_range] at hj
        refine ⟨B + j + 1, ?_, ?_⟩
        · rw [Finset.mem_coe, Finset.mem_Ioc]; omega
        · dsimp only; omega
      · intro k hk
        rw [Finset.mem_Ioc] at hk
        congr 1
        have : B + (k - B - 1) + 1 = k := by omega
        rw [this]
    have hq_le : ((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 : ℕ) : ℚ) ≤
        (T : ℚ) / (B : ℚ) := by
      calc ((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2 : ℕ) : ℚ)
          = ∑ j ∈ Finset.range d, ((T / (B + j + 1) ^ 2 : ℕ) : ℚ) := by push_cast; rfl
        _ ≤ ∑ j ∈ Finset.range d, (T : ℚ) * ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [mul_one_div]
            have hden : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) ^ 2 := by
              have : (0 : ℚ) < ((B + j + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < B + j + 1)
              positivity
            rw [le_div_iff₀ hden]
            have hnat : (T / (B + j + 1) ^ 2) * (B + j + 1) ^ 2 ≤ T :=
              Nat.div_mul_le_self T ((B + j + 1) ^ 2)
            exact_mod_cast hnat
        _ = (T : ℚ) * ∑ j ∈ Finset.range d, ((1 : ℚ) / ((B + j + 1 : ℕ) : ℚ) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (T : ℚ) * ((1 : ℚ) / (B : ℚ)) :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le B d hB) (Nat.cast_nonneg T)
        _ = (T : ℚ) / (B : ℚ) := by ring
    have hB_pos_q : (0 : ℚ) < (B : ℚ) := by exact_mod_cast hB
    have hmul_q : (((∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2) * B : ℕ) : ℚ) ≤ (T : ℚ) := by
      rw [Nat.cast_mul]
      exact (le_div_iff₀ hB_pos_q).mp hq_le
    have hmul_nat : (∑ j ∈ Finset.range d, T / (B + j + 1) ^ 2) * B ≤ T := by
      exact_mod_cast hmul_q
    rw [hbij]
    exact (Nat.le_div_iff_mul_le hB).mpr hmul_nat

lemma card_dvd_shift_le (N q j : ℕ) (hq : 0 < q) :
    ((Finset.range N).filter (fun a => q ∣ a + j)).card ≤ N / q + 1 := by
  rw [← Finset.card_range (N / q + 1)]
  refine Finset.card_le_card_of_injOn (fun a => a / q) ?_ ?_
  · intro a ha
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha ⊢
    exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt ha.1))
  · intro a₁ ha₁ a₂ ha₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha₁ ha₂
    have h1 : a₁ + j ≡ a₂ + j [MOD q] := by
      have e1 : (a₁ + j) % q = 0 := Nat.mod_eq_zero_of_dvd ha₁.2
      have e2 : (a₂ + j) % q = 0 := Nat.mod_eq_zero_of_dvd ha₂.2
      unfold Nat.ModEq
      rw [e1, e2]
    have hmod : a₁ % q = a₂ % q := Nat.ModEq.add_right_cancel' j h1
    dsimp only at heq
    rw [← Nat.div_add_mod a₁ q, ← Nat.div_add_mod a₂ q, heq, hmod]

end OMA.ST0E396b

open OMA.ST0E396b in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro W D
  refine ⟨2 * D * W + 1, 4 * D ^ 2 * W ^ 2 * (1 + W) + 1, ?_⟩
  intro N hN
  set B := 2 * D * W + 1 with hB
  set S := Nat.sqrt (N + W) with hS
  refine ⟨(Finset.range N).filter (fun a => ∃ j ∈ Finset.Icc 1 W, ∃ k ∈ Finset.Ioc B S, k ^ 2 ∣ a + j),
    ?_, ?_⟩
  · -- the counting bound
    have hsub : (Finset.range N).filter (fun a => ∃ j ∈ Finset.Icc 1 W, ∃ k ∈ Finset.Ioc B S, k ^ 2 ∣ a + j)
        ⊆ (Finset.Icc 1 W).biUnion (fun j => (Finset.Ioc B S).biUnion
            (fun k => (Finset.range N).filter (fun a => k ^ 2 ∣ a + j))) := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_range] at ha
      obtain ⟨haN, j, hj, k, hk, hdvd⟩ := ha
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range]
      exact ⟨j, hj, k, hk, haN, hdvd⟩
    have hcard : ((Finset.range N).filter
        (fun a => ∃ j ∈ Finset.Icc 1 W, ∃ k ∈ Finset.Ioc B S, k ^ 2 ∣ a + j)).card
        ≤ W * (N / B + S) := by
      refine (Finset.card_le_card hsub).trans ?_
      refine (Finset.card_biUnion_le).trans ?_
      have hj : ∀ j ∈ Finset.Icc 1 W, ((Finset.Ioc B S).biUnion
            (fun k => (Finset.range N).filter (fun a => k ^ 2 ∣ a + j))).card ≤ N / B + S := by
        intro j _
        refine (Finset.card_biUnion_le).trans ?_
        calc ∑ k ∈ Finset.Ioc B S, ((Finset.range N).filter (fun a => k ^ 2 ∣ a + j)).card
            ≤ ∑ k ∈ Finset.Ioc B S, (N / k ^ 2 + 1) := by
              refine Finset.sum_le_sum fun k hk => ?_
              have hk0 : 0 < k ^ 2 := by
                have := (Finset.mem_Ioc.mp hk).1
                exact pow_pos (by omega) 2
              exact card_dvd_shift_le N (k ^ 2) j hk0
          _ = ∑ k ∈ Finset.Ioc B S, N / k ^ 2 + (Finset.Ioc B S).card := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
          _ ≤ N / B + S := by
              have h1 := sum_div_sq_le N B S (by omega)
              have h2 : (Finset.Ioc B S).card ≤ S := by
                rw [Nat.card_Ioc]; omega
              omega
      calc ∑ j ∈ Finset.Icc 1 W, ((Finset.Ioc B S).biUnion
            (fun k => (Finset.range N).filter (fun a => k ^ 2 ∣ a + j))).card
          ≤ ∑ j ∈ Finset.Icc 1 W, (N / B + S) := Finset.sum_le_sum hj
        _ = W * (N / B + S) := by
          rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul]
          congr 1
    refine (Nat.mul_le_mul_left D hcard).trans ?_
    -- D W (N/B + S) <= N
    have e : D * (W * (N / B + S)) = D * W * (N / B) + D * W * S := by ring
    rw [e]
    have h1 : 2 * (D * W * (N / B)) ≤ N := by
      have a := Nat.div_mul_le_self N B
      have b : N / B * B = 2 * (D * W * (N / B)) + N / B := by
        calc N / B * B = N / B * (2 * D * W + 1) := by rw [← hB]
          _ = 2 * (D * W * (N / B)) + N / B := by ring
      linarith [Nat.zero_le (N / B)]
    have hs := Nat.sqrt_le (N + W)
    have h2 : 2 * (D * W * S) ≤ N := by
      have hsq : (2 * (D * W * S)) * (2 * (D * W * S)) ≤ N * N := by
        have c1 : (2 * (D * W * S)) * (2 * (D * W * S)) = 4 * D ^ 2 * W ^ 2 * (S * S) := by ring
        rw [c1]
        have hN1 : 1 ≤ N := by omega
        have hNW : 4 * D ^ 2 * W ^ 2 * (1 + W) ≤ N := by omega
        calc 4 * D ^ 2 * W ^ 2 * (S * S) ≤ 4 * D ^ 2 * W ^ 2 * (N + W) := Nat.mul_le_mul_left _ hs
          _ ≤ 4 * D ^ 2 * W ^ 2 * (N + W * N) := by
              apply Nat.mul_le_mul_left; nlinarith
          _ = (4 * D ^ 2 * W ^ 2 * (1 + W)) * N := by ring
          _ ≤ N * N := Nat.mul_le_mul_right _ hNW
      exact Nat.mul_self_le_mul_self_iff.mp hsq
    omega
  · -- membership
    intro a haN m hm p hp hBp hpm
    simp only [Set.mem_Ioc] at hm
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨haN, m - a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, p, ?_, ?_⟩
    · refine Finset.mem_Ioc.mpr ⟨hBp, ?_⟩
      have hle : p ^ 2 ≤ m := Nat.le_of_dvd (by omega) hpm
      apply Nat.le_sqrt.mpr
      nlinarith
    · have : a + (m - a) = m := by omega
      rw [this]; exact hpm
