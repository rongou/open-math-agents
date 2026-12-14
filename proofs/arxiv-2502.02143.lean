import OMAStatements.S_arxiv_2502_02143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_02143.main := by
  intro r k s d hgcd hr1 hrm1 hΔ
  set Δ : ℤ := k ^ 2 * d - r * s
  set M : ℕ := ((r ^ 2 - 1) * Δ).natAbs
  have hM_ne : M ≠ 0 := by
    rw [Int.natAbs_ne_zero]
    have hr2 : r ^ 2 - 1 ≠ 0 := by
      intro h
      have hfac : (r - 1) * (r + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hr1 (by linarith)
      · exact hrm1 (by linarith)
    exact mul_ne_zero hr2 (by linarith)
  classical
  let S₂ : Finset ℕ := M.primeFactors.filter (fun p => ¬ ((p : ℤ) ∣ r) ∧ ¬ ((p : ℤ) ∣ k))
  let t : ℤ := ((∏ p ∈ S₂, p : ℕ) : ℤ)
  refine ⟨t, ?_⟩
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp_dvd1 : (p : ℤ) ∣ (r ^ 2 - 1) * (s + 2 * k * t * d + r * t ^ 2 * d) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_left _ _)
  have hp_dvd2 : (p : ℤ) ∣ k + r * t :=
    dvd_trans (Int.natCast_dvd_natCast.mpr hpg) (Int.gcd_dvd_right _ _)
  have hp_dvd_prod : (p : ℤ) ∣ (r ^ 2 - 1) * Δ := by
    rcases hp_int.dvd_or_dvd hp_dvd1 with h1 | h2
    · exact dvd_mul_of_dvd_left h1 Δ
    · have hid : Δ = d * (k + r * t) ^ 2 - r * (s + 2 * k * t * d + r * t ^ 2 * d) := by
        dsimp [Δ]; ring
      have hpΔ : (p : ℤ) ∣ Δ := by
        rw [hid]
        exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow hp_dvd2 (by norm_num)) d)
          (dvd_mul_of_dvd_right h2 r)
      exact dvd_mul_of_dvd_right hpΔ (r ^ 2 - 1)
  have hp_mem : p ∈ M.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨hp, ?_, hM_ne⟩
    exact Int.natCast_dvd.mp hp_dvd_prod
  by_cases hpr : (p : ℤ) ∣ r
  · have hpk : (p : ℤ) ∣ k := by
      have : k = (k + r * t) - r * t := by ring
      rw [this]
      exact dvd_sub hp_dvd2 (dvd_mul_of_dvd_left hpr t)
    rcases hp_int.dvd_or_dvd hp_dvd1 with h1 | h2
    · have hp1 : (p : ℤ) ∣ 1 := by
        have : (1 : ℤ) = r ^ 2 - (r ^ 2 - 1) := by ring
        rw [this]
        exact dvd_sub (dvd_pow hpr (by norm_num)) h1
      have : p ∣ 1 := Int.natCast_dvd_natCast.mp hp1
      exact hp.not_dvd_one this
    · have hps : (p : ℤ) ∣ s := by
        have : s = (s + 2 * k * t * d + r * t ^ 2 * d) - 2 * k * t * d - r * t ^ 2 * d := by ring
        rw [this]
        exact dvd_sub (dvd_sub h2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hpk 2) t) d))
          (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpr (t ^ 2)) d)
      have hprk : (p : ℤ) ∣ (Int.gcd r k : ℤ) := Int.natCast_dvd_natCast.mpr (Int.dvd_gcd hpr hpk)
      have hp1 : p ∣ Int.gcd (Int.gcd r k : ℤ) s := Int.dvd_gcd hprk hps
      rw [hgcd] at hp1
      exact hp.not_dvd_one hp1
  · by_cases hpk : (p : ℤ) ∣ k
    · have hprt : (p : ℤ) ∣ r * t := by
        have : r * t = (k + r * t) - k := by ring
        rw [this]
        exact dvd_sub hp_dvd2 hpk
      have hpt : (p : ℤ) ∣ t := (hp_int.dvd_or_dvd hprt).resolve_left hpr
      have hpt_nat : p ∣ ∏ q ∈ S₂, q := Int.natCast_dvd_natCast.mp hpt
      obtain ⟨q, hqS₂, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpt_nat
      have hq_mem := Finset.mem_filter.mp hqS₂
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_mem.1
      have hpq_eq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq
      subst hpq_eq
      exact hq_mem.2.2 hpk
    · have hpS₂ : p ∈ S₂ := Finset.mem_filter.mpr ⟨hp_mem, hpr, hpk⟩
      have hpt_nat : p ∣ ∏ q ∈ S₂, q := Finset.dvd_prod_of_mem _ hpS₂
      have hpt : (p : ℤ) ∣ t := Int.natCast_dvd_natCast.mpr hpt_nat
      have : (p : ℤ) ∣ k := by
        have hk_eq : k = (k + r * t) - r * t := by ring
        rw [hk_eq]
        exact dvd_sub hp_dvd2 (dvd_mul_of_dvd_right hpt r)
      exact hpk this
