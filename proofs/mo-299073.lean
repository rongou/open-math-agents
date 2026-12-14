import OMAStatements.S_mo_299073

open OMA.S_mo_299073

namespace OMA.P_mo_299073

lemma cop_iff (m y : ℕ) (hm : 1 < m) :
    Nat.Coprime m (primorial y) ↔ y < m.minFac := by
  constructor
  · intro h
    by_contra hc
    have hc : m.minFac ≤ y := not_lt.1 hc
    have hp : (m.minFac).Prime := Nat.minFac_prime (by omega)
    have h1 : Nat.Coprime m.minFac (primorial y) :=
      Nat.Coprime.coprime_dvd_left (Nat.minFac_dvd m) h
    exact (Nat.Prime.coprime_iff_not_dvd hp).1 h1 ((Nat.Prime.dvd_primorial_iff hp).2 hc)
  · intro h
    apply Nat.coprime_of_dvd
    intro k hk hkm hkP
    have h1 := Nat.minFac_le_of_dvd hk.two_le hkm
    have h2 := (Nat.Prime.dvd_primorial_iff hk).1 hkP
    omega

end OMA.P_mo_299073

theorem OMA.solution : type_of% @OMA.S_mo_299073.main := by
  refine ⟨?_, ?_⟩
  · intro a x y
    rw [Finset.card_eq_sum_card_fiberwise (f := fun n => (a n).minFac)
      (t := Finset.Ioc y ((Finset.Icc 1 x).sup a))]
    · apply Finset.sum_congr rfl
      intro p hp
      congr 1
      ext n
      simp only [surviving, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h3⟩
        exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        refine ⟨⟨h1, h2, ?_⟩, h3⟩
        rw [OMA.P_mo_299073.cop_iff _ _ h2, h3]
        exact (Finset.mem_Ioc.1 hp).1
    · intro n hn
      simp only [Finset.mem_coe, surviving, Finset.mem_filter] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      show (a n).minFac ∈ (Finset.Ioc y ((Finset.Icc 1 x).sup a) : Set ℕ)
      rw [Finset.mem_coe, Finset.mem_Ioc]
      refine ⟨(OMA.P_mo_299073.cop_iff _ _ h2).1 h3, ?_⟩
      exact (Nat.minFac_le (by omega)).trans (Finset.le_sup (f := a) h1)
  · intro x y S hS
    refine ⟨fun n => if n ∈ S then primorial y + 1 else 1, ?_, ?_, ?_⟩
    · intro n
      by_cases hn : n ∈ S <;> simp [hn]
    · intro N
      refine ⟨max N (x + 1), le_max_left _ _, ?_⟩
      have : max N (x + 1) ∉ S := by
        intro h
        have := Finset.mem_Icc.1 (hS h)
        have := le_max_right N (x + 1)
        omega
      simp [this]
    · ext n
      simp only [surviving, Finset.mem_filter]
      constructor
      · rintro ⟨_, h2, _⟩
        by_contra hn
        simp [hn] at h2
      · intro hn
        have hP := primorial_pos y
        refine ⟨hS hn, ?_, ?_⟩
        · simp [hn]
          omega
        · simp only [hn, if_true]
          have : Nat.Coprime (primorial y + 1) (primorial y) := by
            simp
          exact this
