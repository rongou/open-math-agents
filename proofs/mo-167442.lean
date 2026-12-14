-- Upstream: statements/mo-167442.lean (declaration OMA.S_mo_167442.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_167442
import Mathlib

open OMA.S_mo_167442

theorem OMA.solution : type_of% @OMA.S_mo_167442.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp k _ φ hφ
    have endo : ∀ m, 1 ≤ m → isLogPointEndo φ (scaledLogFrob p m) := by
      intro m hm
      refine ⟨?_, ?_, ?_⟩
      · simp [scaledLogFrob]
      · intro x y
        simp [scaledLogFrob, stdLogMul, mul_pow, mul_add]
      · intro x
        by_cases h : x.2 = 0
        · simp [stdLogMap, scaledLogFrob, h, hφ]
        · have h' : m * x.2 ≠ 0 := Nat.mul_ne_zero (by omega) h
          simp [stdLogMap, scaledLogFrob, h, h']
    refine ⟨endo, endo 1 le_rfl, endo p (by omega), ?_, ?_, ?_, ?_, ?_⟩
    · intro h01 ⟨_, _, h3⟩
      have := h3 (1, 1)
      simp [stdLogMap, scaledLogFrob] at this
      exact h01 this.symm
    · intro x
      simp [wittInducedLogFrob, scaledLogFrob]
    · intro n₁ n₂ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · rintro ⟨n, hn⟩
      have := Nat.eq_one_of_mul_eq_one_right hn
      omega
    · intro h
      have := congrArg Prod.snd h
      simp [wittInducedLogFrob, absLogFrob, scaledLogFrob] at this <;> omega
  · intro p hp W _ σ
    refine ⟨map_natCast σ p, ?_, ?_, ?_⟩
    · intro f₁ f₂ h1 h2
      funext x
      apply Subtype.ext
      rw [h1, h2]
    · intro k _ π φ hφ hπ u n
      constructor
      · simp [map_mul, map_pow, map_natCast]
      · refine Prod.ext ?_ ?_
        · ext
          simp [exactImmersionRed, wittInducedLogFrob, scaledLogFrob, hπ, hφ]
        · simp [exactImmersionRed, wittInducedLogFrob, scaledLogFrob]
    · intro hD hp0 hnu ⟨u, hu⟩
      rw [map_natCast] at hu
      have hpp : (p : W) ^ p = (p : W) ^ (p - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h3 : (p : W) * 1 = (p : W) * ((u : W) * (p : W) ^ (p - 1)) := by
        linear_combination hu + (u : W) * hpp
      have h4 := mul_left_cancel₀ hp0 h3
      have h5 : IsUnit ((p : W) ^ (p - 1)) :=
        ⟨⟨(p : W) ^ (p - 1), (u : W), by rw [mul_comm]; exact h4.symm, h4.symm⟩, rfl⟩
      exact hnu ((isUnit_pow_iff (by omega : p - 1 ≠ 0)).mp h5)
  · intro d p hd hp
    refine ⟨fun g => ⟨fun h n => ?_, fun h n => ?_⟩, fun n => rfl, ?_⟩
    · have := congrFun (h n) ⟨0, by omega⟩
      simp only [semistableChartFrob, semistableChart] at this
      omega
    · funext i
      simp [semistableChartFrob, semistableChart, h n]
    · intro h
      have := congrFun h ⟨0, by omega⟩
      simp only [semistableChartFrob, semistableChart] at this
      omega
  · intro p hp W _ σ
    have hp0 : 0 < p := by omega
    have hc : ∀ c : W, hkFrob σ p (constSeries c) = constSeries (σ c) := by
      intro c
      funext m
      simp only [hkFrob, constSeries]
      by_cases hm : m = 0
      · subst hm
        simp
      · by_cases hd : p ∣ m
        · have h1 := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd
          have h2 := Nat.div_pos h1 hp0
          have h3 : m / p ≠ 0 := by omega
          simp [hd, hm, h3]
        · simp [hd, hm]
    have cs : ∀ (f g : ℕ → W) (n k : ℕ),
        cauchySum f g n k = ∑ i ∈ Finset.range (k + 1), f i * g (n - i) := by
      intro f g n k
      induction k with
      | zero => simp [cauchySum]
      | succ k ih => rw [cauchySum, ih, Finset.sum_range_succ (n := k + 1)]
    refine ⟨by rw [hc, map_zero], by rw [hc, map_one], hc, ?_, ?_, ?_, ?_⟩
    · intro f g
      funext m
      simp only [hkFrob, seriesAdd]
      split_ifs <;> simp [map_add]
    · intro f g
      funext m
      simp only [hkFrob, seriesMul, cs]
      by_cases hd : p ∣ m
      · obtain ⟨q, rfl⟩ := hd
        rw [if_pos (dvd_mul_right p q), Nat.mul_div_cancel_left q hp0, map_sum]
        symm
        have hsub : (Finset.range (q + 1)).image (fun j => p * j) ⊆ Finset.range (p * q + 1) := by
          intro i hi
          simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
          obtain ⟨j, hj, rfl⟩ := hi
          have := Nat.mul_le_mul_left p (show j ≤ q by omega)
          omega
        rw [← Finset.sum_subset hsub, Finset.sum_image]
        · apply Finset.sum_congr rfl
          intro j hj
          rw [Finset.mem_range] at hj
          have hjq : j ≤ q := by omega
          have h1 : p * q - p * j = p * (q - j) := by
            have := Nat.mul_le_mul_left p hjq
            zify [hjq, this]
            ring
          rw [h1, if_pos (dvd_mul_right p j), if_pos (dvd_mul_right p _),
            Nat.mul_div_cancel_left _ hp0, Nat.mul_div_cancel_left _ hp0, map_mul]
        · intro a _ b _ h
          exact Nat.eq_of_mul_eq_mul_left hp0 h
        · intro i hi hni
          rw [if_neg, zero_mul]
          rintro ⟨j, rfl⟩
          apply hni
          simp only [Finset.mem_image, Finset.mem_range] at hi ⊢
          refine ⟨j, ?_, rfl⟩
          by_contra hcon
          push Not at hcon
          have := Nat.mul_le_mul_left p hcon
          rw [Nat.mul_succ] at this
          omega
      · rw [if_neg hd]
        symm
        apply Finset.sum_eq_zero
        intro i hi
        rw [Finset.mem_range] at hi
        by_cases h1 : p ∣ i
        · by_cases h2 : p ∣ m - i
          · exfalso
            apply hd
            have := Nat.dvd_add h1 h2
            rwa [Nat.add_sub_cancel' (by omega)] at this
          · rw [if_neg h2, mul_zero]
        · rw [if_neg h1, zero_mul]
    · intro n
      funext m
      simp only [hkFrob, tPow]
      by_cases hd : p ∣ m
      · obtain ⟨q, rfl⟩ := hd
        rw [Nat.mul_div_cancel_left q hp0]
        by_cases hq : q = n
        · simp [hq]
        · have : p * q ≠ p * n := fun h => hq (Nat.eq_of_mul_eq_mul_left hp0 h)
          simp [hq, this]
      · have : m ≠ p * n := fun h => hd ⟨n, h⟩
        simp [hd, this]
    · intro hD hp0' hnu
      set c := seriesAdd (hkFrob σ p (tPow 1)) (constSeries (-(p : W))) with hcdef
      have hlow : ∀ d, d < p → evalTrunc c (p : W) d = -(p : W) := by
        intro d
        induction d with
        | zero =>
          intro _
          simp [evalTrunc, hcdef, seriesAdd, hkFrob, tPow, constSeries]
        | succ d ih =>
          intro hd
          rw [evalTrunc, ih (by omega)]
          have hnd : ¬ p ∣ d + 1 := fun h => by
            have := Nat.le_of_dvd (by omega) h
            omega
          simp [hcdef, seriesAdd, hkFrob, tPow, constSeries, hnd]
      have hcp : c p = 1 := by
        simp [hcdef, seriesAdd, hkFrob, tPow, constSeries, Nat.div_self hp0,
          show p ≠ 0 by omega]
      have key : ∀ q, q + 1 = p → evalTrunc c (p : W) (q + 1) = -(p : W) + (p : W) ^ p := by
        intro q hq
        rw [evalTrunc, hlow q (by omega), hq, hcp, one_mul]
      have e := key (p - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at e
      rw [e]
      intro h
      have hpp : (p : W) ^ p = (p : W) ^ (p - 1) * p := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      have h3 : (p : W) * 1 = (p : W) * (p : W) ^ (p - 1) := by
        linear_combination -h + hpp
      have h4 := mul_left_cancel₀ hp0' h3
      have h5 : IsUnit ((p : W) ^ (p - 1)) := by
        rw [← h4]
        exact isUnit_one
      exact hnu ((isUnit_pow_iff (by omega : p - 1 ≠ 0)).mp h5)
  · intro p hp
    constructor
    · omega
    · rw [Int.isUnit_iff]
      omega
