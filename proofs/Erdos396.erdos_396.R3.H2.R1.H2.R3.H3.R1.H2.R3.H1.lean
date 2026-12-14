import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R1.H2.R2.H3.R1.H2.R1
-- n ≡ -1 mod p^(k+1) gives v_p(n-i) = v_p(i+1) for i <= k; the sum is v_p((k+1)!) <= k+1 by Legendre.

open Finset

-- Credit (first proof): @futurum-dev
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R1_H2_R3.H1 := by
  intro p k n hp hkn hdvd
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  have hval : ∀ i ∈ range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    set v := padicValNat p (i + 1) with hv
    have hm0 : n - i ≠ 0 := by omega
    have hj : p ^ v ∣ i + 1 := pow_padicValNat_dvd
    have hjn : ¬ p ^ (v + 1) ∣ i + 1 := pow_succ_padicValNat_not_dvd (by omega)
    have hvk : v + 1 ≤ k + 1 := by
      by_contra hc
      have := Nat.le_of_dvd (by omega) ((pow_dvd_pow p (by omega : k + 1 ≤ v)).trans hj)
      have : k + 1 < p ^ (k + 1) := Nat.lt_pow_self hp1
      omega
    have e w (hw : w ≤ k + 1) : p ^ w ∣ n - i ↔ p ^ w ∣ i + 1 := by
      have h := (pow_dvd_pow p hw).trans hdvd
      rw [show n + 1 = n - i + (i + 1) by omega] at h
      exact ⟨fun d => (Nat.dvd_add_right d).1 h, fun d => (Nat.dvd_add_left d).1 h⟩
    have := (padicValNat_dvd_iff_le hm0).1 ((e v (by omega)).2 hj)
    have : ¬ v + 1 ≤ padicValNat p (n - i) := fun h => hjn ((e _ hvk).1 ((padicValNat_dvd_iff_le hm0).2 h))
    omega
  rw [Finset.sum_congr rfl hval]
  have hfact : ∀ m : ℕ, ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero m), add_comm]
  rw [hfact]
  have hleg := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega
