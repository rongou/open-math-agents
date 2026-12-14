import OMAStatements.S_mo_337273
import Mathlib.Tactic.Linarith

open OMA.S_mo_337273

theorem OMA.solution : type_of% @OMA.S_mo_337273.main := by
  intro N hN
  have hpi2_pos : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  have hpart2 : ∀ c : ℝ, Real.pi ^ 2 < c →
      ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ torusDiamSq N ε < c := by
    intro c hc
    have hdiff : 0 < c - Real.pi ^ 2 := sub_pos.mpr hc
    have hden_pos : 0 < ((N : ℝ) + 1) * Real.pi ^ 2 := by positivity
    set δ : ℝ := min 1 (Real.sqrt ((c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2)))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (Real.sqrt_pos.mpr (div_pos hdiff hden_pos))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_sq : δ ^ 2 ≤ (c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2) := by
      have h1 : δ ≤ Real.sqrt ((c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2)) :=
        min_le_right _ _
      calc
        δ ^ 2 ≤ (Real.sqrt ((c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2))) ^ 2 := by
          nlinarith [hδ_pos]
        _ = (c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2) :=
          Real.sq_sqrt (le_of_lt (div_pos hdiff hden_pos))
    refine ⟨δ, hδ_pos, hδ_le1, ?_⟩
    dsimp only [torusDiamSq]
    have hNle : ((N - 1 : ℕ) : ℝ) < (N : ℝ) + 1 := by
      have h1 : N - 1 ≤ N := Nat.sub_le N 1
      have h2 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      linarith
    have hmul : Real.pi ^ 2 * (((N - 1 : ℕ) : ℝ) * δ ^ 2) < c - Real.pi ^ 2 := by
      calc
        Real.pi ^ 2 * (((N - 1 : ℕ) : ℝ) * δ ^ 2)
          < Real.pi ^ 2 * (((N : ℝ) + 1) * δ ^ 2) :=
            mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hNle (sq_pos_of_pos hδ_pos)) hpi2_pos
        _ ≤ Real.pi ^ 2 * (((N : ℝ) + 1) * ((c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2))) := by
            have : 0 ≤ Real.pi ^ 2 * ((N : ℝ) + 1) := by positivity
            nlinarith
        _ = c - Real.pi ^ 2 := by
            have hne : ((N : ℝ) + 1) * Real.pi ^ 2 ≠ 0 := ne_of_gt hden_pos
            calc
              Real.pi ^ 2 * (((N : ℝ) + 1) * ((c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2)))
                = (((N : ℝ) + 1) * Real.pi ^ 2) *
                    ((c - Real.pi ^ 2) / (((N : ℝ) + 1) * Real.pi ^ 2)) := by ring
              _ = c - Real.pi ^ 2 := mul_div_cancel₀ _ hne
    linarith
  refine ⟨?_, hpart2, ?_⟩
  · intro ε hε0 hε1
    refine ⟨?_, ?_⟩
    · intro k hk
      dsimp only [torusEigenvalue]
      have hsum_nonneg :
          0 ≤ ε⁻¹ ^ 2 * ∑ j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((k j : ℝ) ^ 2) := by
        refine mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun j _ => sq_nonneg _)
      by_cases hk0 : k ⟨0, hN⟩ = 0
      · have hex : ∃ j : Fin N, k j ≠ 0 := by
          by_contra hall
          push Not at hall
          exact hk (funext hall)
        obtain ⟨j, hj⟩ := hex
        have hj_ne0 : j ≠ ⟨0, hN⟩ := by
          intro heq
          rw [heq] at hj
          exact hj hk0
        have hj_mem : j ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N) :=
          Finset.mem_erase.mpr ⟨hj_ne0, Finset.mem_univ j⟩
        have hkj_sq : (1 : ℝ) ≤ (k j : ℝ) ^ 2 := by
          have habs : (1 : ℤ) ≤ |k j| := Int.one_le_abs hj
          have habsR : (1 : ℝ) ≤ |(k j : ℝ)| := by exact_mod_cast habs
          nlinarith [sq_abs (k j : ℝ)]
        have hsum_ge1 : (1 : ℝ) ≤ ∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((k i : ℝ) ^ 2) :=
          le_trans hkj_sq
            (Finset.single_le_sum (fun i _ => sq_nonneg (k i : ℝ)) hj_mem)
        have hinv_ge1 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hε0).mpr hε1
        have hinv_sq_ge1 : (1 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith
        have hprod_ge1 : (1 : ℝ) ≤
            ε⁻¹ ^ 2 * ∑ i ∈ Finset.univ.erase (⟨0, hN⟩ : Fin N), ((k i : ℝ) ^ 2) := by
          nlinarith
        nlinarith [sq_nonneg (k ⟨0, hN⟩ : ℝ)]
      · have hk0_sq : (1 : ℝ) ≤ (k ⟨0, hN⟩ : ℝ) ^ 2 := by
          have habs : (1 : ℤ) ≤ |k ⟨0, hN⟩| := Int.one_le_abs hk0
          have habsR : (1 : ℝ) ≤ |(k ⟨0, hN⟩ : ℝ)| := by exact_mod_cast habs
          nlinarith [sq_abs (k ⟨0, hN⟩ : ℝ)]
        linarith
    · refine ⟨fun j => if j = ⟨0, hN⟩ then 1 else 0, ?_, ?_⟩
      · intro h0
        have h := congrFun h0 ⟨0, hN⟩
        simp at h
      · dsimp only [torusEigenvalue]
        simp
  · intro c_N hbound
    by_contra hgt
    push Not at hgt
    obtain ⟨ε, hε0, hε1, hdiam⟩ := hpart2 c_N hgt
    have hd_pos : 0 < torusDiamSq N ε := by
      dsimp only [torusDiamSq]
      positivity
    have hle : c_N ≤ torusDiamSq N ε := by
      have h := hbound ε hε0 hε1
      rwa [div_le_one hd_pos] at h
    linarith
