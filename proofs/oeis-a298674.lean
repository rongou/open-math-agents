import OMAStatements.S_oeis_a298674
import Mathlib

-- Problem: oeis-a298674
-- Upstream: https://oeis.org/A298674
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux298674

theorem cnt (a b k h : ℕ) (ha : a ∣ k) (hb : b ∣ k) (hk : 0 < k) :
    ((Finset.Icc 1 k).filter (fun n => a ∣ n ∧ b ∣ n + h)).card =
      if Nat.gcd a b ∣ h then k / Nat.lcm a b else 0 := by
  have ha0 : a ≠ 0 := fun h0 => hk.ne' (by simpa [h0] using ha)
  have hb0 : b ≠ 0 := fun h0 => hk.ne' (by simpa [h0] using hb)
  split_ifs with hg
  · have h0 : 0 ≡ h * (b - 1) [MOD Nat.gcd a b] :=
      ((Nat.modEq_zero_iff_dvd).mpr (Dvd.dvd.mul_right hg _)).symm
    obtain ⟨v, hv1, hv2⟩ := Nat.chineseRemainder' h0
    have hbv : b ∣ v + h := by
      have h3 : v + h ≡ h * (b - 1) + h [MOD b] := hv2.add_right h
      have h4 : h * (b - 1) + h = h * b := by
        obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
        simp [mul_add]
      rw [h4] at h3
      exact (Nat.modEq_zero_iff_dvd).mp (h3.trans ((Nat.modEq_zero_iff_dvd).mpr (dvd_mul_left b h)))
    have hL : 0 < Nat.lcm a b := Nat.pos_of_ne_zero (Nat.lcm_ne_zero ha0 hb0)
    have hLk : Nat.lcm a b ∣ k := Nat.lcm_dvd ha hb
    have hp : ∀ n : ℕ, (a ∣ n ∧ b ∣ n + h) ↔ n ≡ v [MOD Nat.lcm a b] := by
      intro n
      have e1 : a ∣ n ↔ n ≡ v [MOD a] := by
        rw [← Nat.modEq_zero_iff_dvd]
        exact ⟨fun h => h.trans hv1.symm, fun h => h.trans hv1⟩
      have e2 : b ∣ n + h ↔ n ≡ v [MOD b] := by
        rw [← Nat.modEq_zero_iff_dvd]
        have hz : v + h ≡ 0 [MOD b] := (Nat.modEq_zero_iff_dvd).mpr hbv
        exact ⟨fun h1 => Nat.ModEq.add_right_cancel' h (h1.trans hz.symm),
          fun h1 => (h1.add_right h).trans hz⟩
      rw [e1, e2]
      exact ⟨fun h1 => Nat.mod_lcm h1.1 h1.2,
        fun h1 => ⟨h1.of_dvd (Nat.dvd_lcm_left a b), h1.of_dvd (Nat.dvd_lcm_right a b)⟩⟩
    have hper : Function.Periodic (fun n : ℕ => n ≡ v [MOD Nat.lcm a b]) k := by
      intro n
      apply propext
      have : n + k ≡ n [MOD Nat.lcm a b] := by
        have := ((Nat.modEq_zero_iff_dvd).mpr hLk).add_left n
        simpa using this
      exact ⟨fun h1 => this.symm.trans h1, fun h1 => this.trans h1⟩
    have hIcc : Finset.Icc 1 k = Finset.Ico 1 (1 + k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [Finset.filter_congr (fun n _ => hp n), hIcc,
      Nat.filter_Ico_card_eq_of_periodic 1 k _ hper, Nat.count_modEq_card k hL v]
    have : k % Nat.lcm a b = 0 := Nat.mod_eq_zero_of_dvd hLk
    simp [this]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro n - ⟨h1, h2⟩
    apply hg
    have g1 : Nat.gcd a b ∣ n := (Nat.gcd_dvd_left a b).trans h1
    have g2 : Nat.gcd a b ∣ n + h := (Nat.gcd_dvd_right a b).trans h2
    exact (Nat.dvd_add_right g1).mp g2

open OMA.S_oeis_a298674 in
theorem expand (h k : ℕ) :
    shiftedRowSum h k = ∑ d ∈ k.divisors, ∑ a ∈ d.divisors, ∑ b ∈ (k / d).divisors,
      ((a : ℤ) * ArithmeticFunction.moebius a) * ((b : ℤ) * ArithmeticFunction.moebius b) *
        (((Finset.Icc 1 k).filter (fun n => a ∣ n ∧ b ∣ n + h)).card : ℤ) := by
  unfold shiftedRowSum coefficient
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp_rw [Finset.sum_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  by_cases h1 : a ∣ n <;> by_cases h2 : b ∣ n + h <;> simp [h1, h2]

end OMA.Aux298674

theorem OMA.solution : type_of% @OMA.S_oeis_a298674.main := by
  intro h k e _ hk he
  rw [OMA.Aux298674.expand, OMA.Aux298674.expand]
  refine Finset.sum_congr rfl fun d hd => ?_
  refine Finset.sum_congr rfl fun a ha => ?_
  refine Finset.sum_congr rfl fun b hb => ?_
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hak : a ∣ k := (Nat.dvd_of_mem_divisors ha).trans hdk
  have hbk : b ∣ k := (Nat.dvd_of_mem_divisors hb).trans (Nat.div_dvd_of_dvd hdk)
  by_cases hmu : ArithmeticFunction.moebius a = 0
  · simp [hmu]
  · have hsq : Squarefree a := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hmu
    have hg : Squarefree (Nat.gcd a b) := hsq.squarefree_of_dvd (Nat.gcd_dvd_left a b)
    rw [OMA.Aux298674.cnt a b k _ hak hbk hk, OMA.Aux298674.cnt a b k _ hak hbk hk]
    simp only [hg.dvd_pow_iff_dvd he.ne']
