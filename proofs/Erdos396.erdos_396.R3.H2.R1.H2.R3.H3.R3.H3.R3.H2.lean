import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R3.H3.R3.H3.R3.H1: with p ^ (k + 1) ∣ n + 1 and a = i + 1 ≤ k + 1 < p ^ (k + 1),
-- v_p(n - i) = v_p((n + 1) - a) = v_p(a); so the sum is v_p((k + 1)!) ≤ k + 1
-- by (p - 1) v_p(m!) = m - s_p(m).

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R3_H3_R3.H2 := by
  intro k n p hp hkn hpk hdiv
  haveI := Fact.mk hp
  have key : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have ha0 : i + 1 ≠ 0 := by omega
    have hx : n - i = (n + 1) - (i + 1) := by omega
    have hx0 : n - i ≠ 0 := by omega
    have hta : p ^ padicValNat p (i + 1) ∣ i + 1 := pow_padicValNat_dvd
    have hle : p ^ padicValNat p (i + 1) ≤ i + 1 := Nat.le_of_dvd (by omega) hta
    have hlt : i + 1 < p ^ (k + 1) :=
      lt_of_le_of_lt (by omega : i + 1 ≤ k + 1) (Nat.lt_pow_self hp.one_lt)
    have htk : padicValNat p (i + 1) < k + 1 :=
      (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt hle hlt)
    apply le_antisymm
    · by_contra hc
      push Not at hc
      have h1 : p ^ (padicValNat p (i + 1) + 1) ∣ n - i := (padicValNat_dvd_iff_le hx0).2 hc
      have h2 : p ^ (padicValNat p (i + 1) + 1) ∣ n + 1 :=
        dvd_trans (pow_dvd_pow p (by omega)) hdiv
      have h3 : p ^ (padicValNat p (i + 1) + 1) ∣ i + 1 := by
        have e : n + 1 = (n - i) + (i + 1) := by omega
        rw [e] at h2
        exact (Nat.dvd_add_right h1).1 h2
      have := (padicValNat_dvd_iff_le ha0).1 h3
      omega
    · apply (padicValNat_dvd_iff_le hx0).1
      rw [hx]
      exact Nat.dvd_sub (dvd_trans (pow_dvd_pow p htk.le) hdiv) hta
  rw [Finset.sum_congr rfl key]
  have hfac : ∀ m, ∑ i ∈ Finset.range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
        padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
      ring
  rw [hfac]
  have h1 := sub_one_mul_padicValNat_factorial (p := p) (k + 1)
  have hp2 := hp.two_le
  have h2 : padicValNat p (k + 1).factorial ≤ (p - 1) * padicValNat p (k + 1).factorial :=
    Nat.le_mul_of_pos_left _ (by omega)
  omega
