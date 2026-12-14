import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R1
open Finset

namespace OMA.Fable

theorem class_card (M q T c : ℕ) (hq : 0 < q) (hcop : Nat.Coprime q M) :
    ((range T).filter (fun u => q ∣ M * (u + 1) - c ∧ c ≤ M * (u + 1))).card ≤
      T / q + 1 := by
  have key : ∀ a b : ℕ, a ≤ b → q ∣ M * (a + 1) - c → c ≤ M * (a + 1) →
      q ∣ M * (b + 1) - c → a / q = b / q → a = b := by
    intro a b hab ha hca hb hdiv
    have h1 : q ∣ (M * (b + 1) - c) - (M * (a + 1) - c) := Nat.dvd_sub hb ha
    have h4 : M * (b + 1) = M * (a + 1) + M * (b - a) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have h2 : (M * (b + 1) - c) - (M * (a + 1) - c) = M * (b - a) := by omega
    rw [h2] at h1
    have h5 : q ∣ b - a := hcop.dvd_of_dvd_mul_left h1
    by_contra hne
    have h6 : q ≤ b - a := Nat.le_of_dvd (by omega) h5
    have h7 : a / q + 1 ≤ b / q := by
      calc a / q + 1 = (a + q) / q := (Nat.add_div_right a hq).symm
        _ ≤ b / q := Nat.div_le_div_right (by omega)
    omega
  have h : ((range T).filter (fun u => q ∣ M * (u + 1) - c ∧ c ≤ M * (u + 1))).card ≤
      (range (T / q + 1)).card := by
    refine card_le_card_of_injOn (fun u => u / q) ?_ ?_
    · intro u hu
      rw [mem_coe, mem_filter, mem_range] at hu
      rw [mem_coe, mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hu.1))
    · intro u hu v hv huv
      rw [mem_coe, mem_filter, mem_range] at hu hv
      have huv' : u / q = v / q := huv
      rcases Nat.le_total u v with h | h
      · exact key u v h hu.2.1 hu.2.2 hv.2.1 huv'
      · exact (key v u h hv.2.1 hv.2.2 hu.2.1 huv'.symm).symm
  rw [card_range] at h
  exact h

theorem sum_inv_sq_floor (T B S : ℕ) (hB : 0 < B) :
    ∑ n ∈ Ioc B S, T / n ^ 2 ≤ T / B := by
  rcases Nat.lt_or_ge S B with hSB | hSB
  · rw [Ioc_eq_empty (by omega)]
    simp
  have hB0 : B ≠ 0 := by omega
  rw [Nat.le_div_iff_mul_le hB]
  have h1 : ((∑ n ∈ Ioc B S, T / n ^ 2 : ℕ) : ℝ) ≤
      ∑ n ∈ Ioc B S, (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by
    rw [Nat.cast_sum]
    refine sum_le_sum (fun n _ => ?_)
    calc ((T / n ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / ((n ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) := by rw [Nat.cast_pow, div_eq_mul_inv]
  have h2 : ∑ n ∈ Ioc B S, (T : ℝ) * (((n : ℝ) ^ 2)⁻¹) ≤ (T : ℝ) * ((B : ℝ)⁻¹) := by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg T)
    have h3 := sum_Ioc_inv_sq_le_sub (α := ℝ) hB0 hSB
    have h4 : (0 : ℝ) ≤ ((S : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg S)
    linarith
  have hBpos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB
  have hreal : ((∑ n ∈ Ioc B S, T / n ^ 2 : ℕ) : ℝ) * (B : ℝ) ≤ (T : ℝ) := by
    calc ((∑ n ∈ Ioc B S, T / n ^ 2 : ℕ) : ℝ) * (B : ℝ)
        ≤ ((T : ℝ) * ((B : ℝ)⁻¹)) * (B : ℝ) :=
          mul_le_mul_of_nonneg_right (le_trans h1 h2) hBpos.le
      _ = (T : ℝ) := by field_simp
  exact_mod_cast hreal

theorem sq_div_cover (k C B T M S : ℕ) (hM : M = B.factorial ^ (k + 1))
    (hS : S = Nat.sqrt (M * T)) (hB : 2 * C * (k + 1) + 2 ≤ B)
    (hT : 4 * C ^ 2 * (k + 1) ^ 2 * M ≤ T) (X : Finset ℕ)
    (hX : X ⊆ (range (k + 1)).biUnion (fun i =>
      ((Ioc B S).filter Nat.Prime).biUnion (fun p =>
        (range T).filter
          (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1))))) :
    C * X.card ≤ T := by
  have hclass : ∀ i ∈ range (k + 1), ∀ p ∈ (Ioc B S).filter Nat.Prime,
      ((range T).filter
        (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1))).card ≤
        T / p ^ 2 + 1 := by
    intro i _ p hp
    rw [mem_filter, mem_Ioc] at hp
    have hpp : p.Prime := hp.2
    have hcop : Nat.Coprime (p ^ 2) M := by
      rw [hM]
      apply Nat.Coprime.pow
      rw [Nat.Prime.coprime_iff_not_dvd hpp, Nat.Prime.dvd_factorial hpp]
      omega
    exact class_card M (p ^ 2) T (1 + i) (Nat.pow_pos hpp.pos) hcop
  have hprimes : ∑ p ∈ (Ioc B S).filter Nat.Prime, (T / p ^ 2 + 1) ≤ T / B + S := by
    rw [sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_one]
    have h1 : ∑ p ∈ (Ioc B S).filter Nat.Prime, T / p ^ 2 ≤
        ∑ n ∈ Ioc B S, T / n ^ 2 :=
      sum_le_sum_of_subset (filter_subset _ _)
    have h2 : ((Ioc B S).filter Nat.Prime).card ≤ S := by
      calc ((Ioc B S).filter Nat.Prime).card ≤ (Ioc B S).card :=
            card_filter_le _ _
        _ = S - B := Nat.card_Ioc B S
        _ ≤ S := Nat.sub_le _ _
    exact Nat.add_le_add (le_trans h1 (sum_inv_sq_floor T B S (by omega))) h2
  have hcard : X.card ≤ (k + 1) * (T / B + S) := by
    calc X.card ≤ ((range (k + 1)).biUnion (fun i =>
          ((Ioc B S).filter Nat.Prime).biUnion (fun p =>
            (range T).filter
              (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1))))).card :=
          card_le_card hX
      _ ≤ ∑ i ∈ range (k + 1), (((Ioc B S).filter Nat.Prime).biUnion (fun p =>
            (range T).filter
              (fun u => p ^ 2 ∣ M * (u + 1) - (1 + i) ∧ 1 + i ≤ M * (u + 1)))).card :=
          card_biUnion_le
      _ ≤ ∑ i ∈ range (k + 1), ∑ p ∈ (Ioc B S).filter Nat.Prime,
            (T / p ^ 2 + 1) :=
          sum_le_sum (fun i hi => le_trans card_biUnion_le
            (sum_le_sum (fun p hp => hclass i hi p hp)))
      _ ≤ ∑ _i ∈ range (k + 1), (T / B + S) := sum_le_sum (fun _ _ => hprimes)
      _ = (k + 1) * (T / B + S) := by rw [sum_const, card_range, smul_eq_mul]
  have ha : 2 * (C * (k + 1) * (T / B)) ≤ T := by
    calc 2 * (C * (k + 1) * (T / B)) = (2 * C * (k + 1)) * (T / B) := by ring
      _ ≤ B * (T / B) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ T := Nat.mul_div_le T B
  have hb : 2 * (C * (k + 1) * S) ≤ T := by
    have h10 : (2 * (C * (k + 1) * S)) ^ 2 ≤ T ^ 2 := by
      calc (2 * (C * (k + 1) * S)) ^ 2 = 4 * C ^ 2 * (k + 1) ^ 2 * (S * S) := by ring
        _ ≤ 4 * C ^ 2 * (k + 1) ^ 2 * (M * T) := by
            rw [hS]
            exact Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        _ = (4 * C ^ 2 * (k + 1) ^ 2 * M) * T := by ring
        _ ≤ T * T := Nat.mul_le_mul_right _ hT
        _ = T ^ 2 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h10
  have h : C * X.card ≤ C * ((k + 1) * (T / B + S)) := Nat.mul_le_mul_left _ hcard
  have e : C * ((k + 1) * (T / B + S)) = C * (k + 1) * (T / B) + C * (k + 1) * S := by ring
  omega

theorem sq_div_mem (k C B T u : ℕ) (hB : 2 * C * (k + 1) + 2 ≤ B)
    (hu : u ∈ range T ∧ ∃ i ≤ k, ∃ p : ℕ, p.Prime ∧ B < p ∧
      p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - 1 - i) :
    u ∈ (range (k + 1)).biUnion (fun i =>
      ((Ioc B (Nat.sqrt (B.factorial ^ (k + 1) * T))).filter Nat.Prime).biUnion (fun p =>
        (range T).filter (fun u => p ^ 2 ∣ B.factorial ^ (k + 1) * (u + 1) - (1 + i) ∧
          1 + i ≤ B.factorial ^ (k + 1) * (u + 1)))) := by
  obtain ⟨huT, i, hik, p, hp, hBp, hdvd⟩ := hu
  rw [mem_range] at huT
  have h1 : 2 ≤ B.factorial := le_trans (by omega) (Nat.self_le_factorial B)
  have h2 : 2 ^ (k + 1) ≤ B.factorial ^ (k + 1) := Nat.pow_le_pow_left h1 _
  have h3 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hMu : B.factorial ^ (k + 1) ≤ B.factorial ^ (k + 1) * (u + 1) :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos u)
  have hpos : 0 < B.factorial ^ (k + 1) * (u + 1) - 1 - i := by omega
  have hle : p ^ 2 ≤ B.factorial ^ (k + 1) * (u + 1) - 1 - i := Nat.le_of_dvd hpos hdvd
  have hMT : B.factorial ^ (k + 1) * (u + 1) ≤ B.factorial ^ (k + 1) * T :=
    Nat.mul_le_mul_left _ (by omega)
  have hpS : p ≤ Nat.sqrt (B.factorial ^ (k + 1) * T) := by
    rw [Nat.le_sqrt']
    omega
  rw [mem_biUnion]
  refine ⟨i, mem_range.mpr (by omega), ?_⟩
  rw [mem_biUnion]
  refine ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hBp, hpS⟩, hp⟩, ?_⟩
  rw [mem_filter, mem_range]
  refine ⟨huT, ?_, by omega⟩
  have e : B.factorial ^ (k + 1) * (u + 1) - (1 + i) =
      B.factorial ^ (k + 1) * (u + 1) - 1 - i := by omega
  rw [e]
  exact hdvd

end OMA.Fable

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R2_H3_R1_H2_R1.H2 := by
  intro k _ C _
  classical
  refine ⟨2 * C * (k + 1) + 2, fun B hB =>
    ⟨4 * C ^ 2 * (k + 1) ^ 2 * B.factorial ^ (k + 1), fun T hT => ?_⟩⟩
  have hB1 : 2 * C * (k + 1) + 2 ≤ B := le_trans (le_max_left _ _) hB
  refine OMA.Fable.sq_div_cover k C B T _ _ rfl rfl hB1 hT _ ?_
  intro u hu
  exact OMA.Fable.sq_div_mem k C B T u hB1 (mem_filter.mp hu)
