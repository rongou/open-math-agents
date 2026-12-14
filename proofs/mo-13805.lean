import OMAStatements.S_mo_13805

namespace OMA.Sol13805
open ArithmeticFunction

theorem mob_sum {R : Type} [CommRing R] (k : ℕ) :
    ∑ d ∈ k.divisors, ((moebius d : ℤ) : R) = if k = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction R => f k) (coe_moebius_mul_coe_zeta (R := R))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply] at h
  exact h

/-- Reindexing `∑_{d ∣ G} a d ∑_{e ∣ G/d} φ (d*e) = ∑_{k ∣ G} φ k ∑_{d ∣ k} a d`. -/
theorem reindex {R : Type} [CommRing R] (G : ℕ) (hG : 0 < G) (a φ : ℕ → R) :
    ∑ d ∈ G.divisors, a d * ∑ e ∈ (G / d).divisors, φ (d * e) =
      ∑ k ∈ G.divisors, φ k * ∑ d ∈ k.divisors, a d := by
  have inner : ∀ d ∈ G.divisors, ∑ e ∈ (G / d).divisors, φ (d * e) =
      ∑ k ∈ G.divisors, if d ∣ k then φ k else 0 := by
    intro d hd
    have hdG : d ∣ G := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter]
    apply Finset.sum_nbij' (fun e => d * e) (fun k => k / d)
    · intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he ⊢
      obtain ⟨⟨c, hc⟩, hG0⟩ := he
      refine ⟨⟨?_, hG.ne'⟩, dvd_mul_right d e⟩
      refine ⟨c, ?_⟩
      rw [mul_assoc, ← hc, Nat.mul_div_cancel' hdG]
    · intro k hk
      simp only [Finset.mem_filter, Nat.mem_divisors] at hk ⊢
      obtain ⟨⟨hkG, -⟩, hdk⟩ := hk
      refine ⟨Nat.div_dvd_div hdk hkG, ?_⟩
      have := Nat.div_pos (Nat.le_of_dvd hG hdG) hd0
      omega
    · intro e _
      rw [Nat.mul_div_cancel_left _ hd0]
    · intro k hk
      simp only [Finset.mem_filter] at hk
      exact Nat.mul_div_cancel' hk.2
    · intro e _
      rfl
  rw [Finset.sum_congr rfl (fun d hd => by rw [inner d hd])]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  have hkG : k ∣ G := Nat.dvd_of_mem_divisors hk
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter]
  have hfilt : G.divisors.filter (fun d => d ∣ k) = k.divisors := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨-, -⟩, hdk⟩
      exact ⟨hdk, Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hk)⟩
    · rintro ⟨hdk, hk0⟩
      exact ⟨⟨hdk.trans hkG, hG.ne'⟩, hdk⟩
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro d _
  ring

end OMA.Sol13805

open ArithmeticFunction OMA.Sol13805 in
theorem OMA.solution : type_of% @OMA.S_mo_13805.main := by
  intro R _ T hT m n hm hn
  have hT' : ∀ m' n' : ℕ, 0 < m' → 0 < n' →
      T m' * T n' = ∑ d ∈ (Nat.gcd m' n').divisors, T ((m' / d) * (n' / d)) := by
    intro m' n' hm' hn'
    rw [hT m' n' hm' hn']
    apply Finset.sum_congr rfl
    intro d hd
    have hdg := Nat.dvd_of_mem_divisors hd
    rw [Nat.div_mul_div_comm ((hdg.trans (Nat.gcd_dvd_left _ _))) ((hdg.trans (Nat.gcd_dvd_right _ _))),
      ← pow_two]
  set G := Nat.gcd m n with hGdef
  have hG : 0 < G := Nat.gcd_pos_of_pos_left _ hm
  let φ : ℕ → R := fun k => T ((m / k) * (n / k))
  have step : ∀ d ∈ G.divisors, T (m / d) * T (n / d) = ∑ e ∈ (G / d).divisors, φ (d * e) := by
    intro d hd
    have hdG := Nat.dvd_of_mem_divisors hd
    have hdm : d ∣ m := hdG.trans (Nat.gcd_dvd_left _ _)
    have hdn : d ∣ n := hdG.trans (Nat.gcd_dvd_right _ _)
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    rw [hT' _ _ (Nat.div_pos (Nat.le_of_dvd hm hdm) hd0) (Nat.div_pos (Nat.le_of_dvd hn hdn) hd0),
      Nat.gcd_div hdm hdn]
    apply Finset.sum_congr rfl
    intro e _
    simp only [φ, Nat.div_div_eq_div_mul]
  rw [Finset.sum_congr rfl (fun d hd => by rw [step d hd]), reindex G hG]
  rw [Finset.sum_eq_single 1]
  · simp only [φ, Nat.div_one, mob_sum, if_true, mul_one]
  · intro k _ hk
    rw [mob_sum, if_neg hk, mul_zero]
  · intro h
    exact absurd (Nat.one_mem_divisors.mpr hG.ne') h
