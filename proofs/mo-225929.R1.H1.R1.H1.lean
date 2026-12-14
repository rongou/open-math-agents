import OMAReductions.R_mo_225929_R1_H1_R1

namespace OMA.P_mo_225929_R1_H1_R1_H1

open Finset

private lemma rpow_inv_pow_nat (x : ℝ) (hx : 0 ≤ x) {n : ℕ} (hn : 1 ≤ n) :
    (x ^ ((n : ℝ)⁻¹)) ^ n = x := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ hn0, Real.rpow_one]

theorem main_proof : OMA.R_mo_225929_R1_H1_R1.H1 := by
  intro L hL a
  constructor
  · rintro ⟨d, hd, hfl⟩ i hi j hj
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have h1 : (a i : ℝ) ≤ d ^ i := by
      rw [← hfl i hi]
      exact Nat.floor_le (pow_nonneg hd i)
    have h2 : d ^ j < (a j : ℝ) + 1 := by
      rw [← hfl j hj]
      exact Nat.lt_floor_add_one (d ^ j)
    have h1p : (a i : ℝ) ^ j ≤ (d ^ i) ^ j :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h1 j
    have h2p : (d ^ j) ^ i < ((a j : ℝ) + 1) ^ i :=
      pow_lt_pow_left₀ h2 (pow_nonneg hd j) (by omega)
    have hpow : (d ^ i) ^ j = (d ^ j) ^ i := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    have hreal : (a i : ℝ) ^ j < ((a j : ℝ) + 1) ^ i :=
      lt_of_le_of_lt (hpow ▸ h1p) h2p
    exact_mod_cast hreal
  · intro hcompat
    let S := Finset.Icc 1 L
    have hS : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩⟩
    let f : ℕ → ℝ := fun i => (a i : ℝ) ^ ((i : ℝ)⁻¹)
    obtain ⟨i₀, hi₀S, hi₀max⟩ := Finset.exists_max_image S f hS
    have hi₀1 : 1 ≤ i₀ := (Finset.mem_Icc.mp hi₀S).1
    have hd : 0 ≤ f i₀ := Real.rpow_nonneg (Nat.cast_nonneg _) _
    refine ⟨f i₀, hd, fun j hj => ?_⟩
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rw [Nat.floor_eq_iff (pow_nonneg hd j)]
    constructor
    · have hle : f j ≤ f i₀ := hi₀max j hj
      have hfj : 0 ≤ f j := Real.rpow_nonneg (Nat.cast_nonneg _) _
      have hp := pow_le_pow_left₀ hfj hle j
      rwa [rpow_inv_pow_nat (a j : ℝ) (Nat.cast_nonneg _) hj1] at hp
    · by_contra hnot
      push_neg at hnot
      have hge : ((a j : ℝ) + 1) ^ i₀ ≤ ((f i₀) ^ j) ^ i₀ :=
        pow_le_pow_left₀ (by positivity) hnot i₀
      have hpow : ((f i₀) ^ j) ^ i₀ = (a i₀ : ℝ) ^ j := by
        rw [← pow_mul, mul_comm, pow_mul,
          rpow_inv_pow_nat (a i₀ : ℝ) (Nat.cast_nonneg _) hi₀1]
      rw [hpow] at hge
      have hlt_nat : (a i₀) ^ j < (a j + 1) ^ i₀ := hcompat i₀ hi₀S j hj
      have hlt_real : (a i₀ : ℝ) ^ j < ((a j : ℝ) + 1) ^ i₀ := by exact_mod_cast hlt_nat
      linarith

end OMA.P_mo_225929_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_225929_R1_H1_R1.H1 :=
  OMA.P_mo_225929_R1_H1_R1_H1.main_proof
