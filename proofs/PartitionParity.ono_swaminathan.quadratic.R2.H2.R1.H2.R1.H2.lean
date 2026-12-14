import OMAReductions.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1

namespace A8PP

lemma two_add_self : ∀ x : ZMod 2, x + x = 0 := by decide

lemma cast_odd {d : ℕ} (hd : Odd d) : (d : ZMod 2) = 1 := by
  rw [← ZMod.natCast_mod, Nat.odd_iff.mp hd, Nat.cast_one]

lemma sum_odd (n : ℕ) :
    ∑ d ∈ n.divisors, (d : ZMod 2) = ∑ d ∈ n.divisors.filter Odd, (d : ZMod 2) := by
  refine (Finset.sum_filter_of_ne fun d _ hd => ?_).symm
  by_contra hodd
  rw [Nat.not_odd_iff_even] at hodd
  exact hd ((ZMod.natCast_eq_zero_iff d 2).2 (even_iff_two_dvd.mp hodd))

lemma odd_div_double (m : ℕ) : (2 * m).divisors.filter Odd = m.divisors.filter Odd := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, hm⟩, hodd⟩
    refine ⟨⟨?_, by omega⟩, hodd⟩
    have hnd : ¬ 2 ∣ d := by
      have := Nat.odd_iff.mp hodd
      omega
    have hc : Nat.Coprime d 2 := ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnd).symm
    exact hc.dvd_of_dvd_mul_left hd
  · rintro ⟨⟨hd, hm⟩, hodd⟩
    exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, hodd⟩

lemma card_div_parity (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (1 : ZMod 2) = if IsSquare n then 1 else 0 := by
  rw [← Finset.sum_filter_add_sum_filter_not n.divisors (fun d => d * d = n)]
  have h2 : ∑ d ∈ n.divisors.filter (fun d => ¬ d * d = n), (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => n / d) ?_ ?_ ?_ ?_
    · intro a _
      decide
    · intro a ha _ heq
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      obtain ⟨⟨hd, -⟩, hne⟩ := ha
      apply hne
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' hd
      rw [heq] at h1
      exact h1
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha ⊢
      obtain ⟨⟨hd, hn0⟩, hne⟩ := ha
      refine ⟨⟨Nat.div_dvd_of_dvd hd, hn0⟩, ?_⟩
      intro h
      apply hne
      have h1 : a * (n / a) = n := Nat.mul_div_cancel' hd
      have hq : 0 < n / a := Nat.pos_of_ne_zero (fun h0 => hn0 (by rw [← h1, h0, mul_zero]))
      have hae : a = n / a := Nat.eq_of_mul_eq_mul_right hq (h1.trans h.symm)
      calc a * a = a * (n / a) := by rw [← hae]
        _ = n := h1
    · intro a ha
      simp only [Finset.mem_filter, Nat.mem_divisors] at ha
      exact Nat.div_div_self ha.1.1 ha.1.2
  rw [h2, add_zero]
  split_ifs with hsq
  · obtain ⟨r, hr⟩ := hsq
    have hfil : n.divisors.filter (fun d => d * d = n) = {r} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hd⟩
        rw [hr] at hd
        exact Nat.mul_self_inj.mp hd
      · intro h
        rw [h]
        exact ⟨⟨⟨r, hr⟩, hn⟩, hr.symm⟩
    rw [hfil, Finset.sum_singleton]
  · have hfil : n.divisors.filter (fun d => d * d = n) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d _ hd
      exact hsq ⟨d, hd.symm⟩
    rw [hfil, Finset.sum_empty]

end A8PP

open A8PP in
theorem OMA.solution : OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H2 := by
  unfold OMA.R_PartitionParity_ono_swaminathan_quadratic_R2_H2_R1_H2_R1.H2
  intro S J
  have sq := MvPowerSeries.map_frobenius_expand 2 (by decide) (f := S)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at sq
  have hsq : S ^ 2 = S.expand 2 (by decide) :=
    (show S.expand 2 (by decide) = S ^ 2 from sq).symm
  rw [hsq]
  ext n
  rw [map_add, PowerSeries.coeff_expand]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | hodd
  · have hdiv : 2 ∣ m + m := ⟨m, by ring⟩
    rw [if_pos hdiv, show (m + m) / 2 = m by omega]
    have hS : PowerSeries.coeff (m + m) S = PowerSeries.coeff m S := by
      simp only [S, PowerSeries.coeff_mk]
      rw [sum_odd, sum_odd m, show m + m = 2 * m by ring, odd_div_double]
    have hJ : PowerSeries.coeff (m + m) J = 0 := by
      simp only [J, PowerSeries.coeff_mk]
      rw [if_neg]
      rintro ⟨hodd, -⟩
      exact (Nat.not_odd_iff_even.2 ⟨m, rfl⟩) hodd
    rw [hS, hJ, two_add_self]
  · have hnd : ¬ 2 ∣ n := by
      have := Nat.odd_iff.mp hodd
      omega
    rw [if_neg hnd, zero_add]
    have hn0 : n ≠ 0 := by
      have := Nat.odd_iff.mp hodd
      omega
    simp only [S, J, PowerSeries.coeff_mk]
    have h1 : ∑ d ∈ n.divisors, (d : ZMod 2) = ∑ d ∈ n.divisors, (1 : ZMod 2) := by
      apply Finset.sum_congr rfl
      intro d hd
      exact cast_odd (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_divisors hd))
    rw [h1, card_div_parity n hn0]
    by_cases hs : IsSquare n <;> simp [hs, hodd]
