import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2

/-! The product equation identifies the residual primes with the closure of the seed divisors. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R11_H1_R1_H1_R2.H1 := by
  classical
  intro a P _ good eqn
  dsimp only
  let edge := fun q r : ℕ => r.Prime ∧ 3 < r ∧ r ∣ q + 1
  let reach := fun p : ℕ => ∃ t : ℕ, t.Prime ∧ 3 < t ∧ t ∣ 2 ^ a + 1 ∧
    Relation.ReflTransGen edge t p
  have forced {p : ℕ} (hp : p.Prime) (hlt : 3 < p)
      (hd : p ∣ (2 ^ a + 1) * 2 ^ 15 * (∏ q ∈ P, (q + 1))) : p ∈ P := by
    rw [eqn] at hd
    rcases hp.dvd_mul.mp hd with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
        omega
      · change p ∣ 3 ^ 9 at h
        have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow h)
        omega
    · obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
      exact (Nat.prime_dvd_prime_iff_eq hp (good q hq).1).mp hdq ▸ hq
  have support (p : ℕ) (hp : p ∈ P) : p ≤ 2 ^ a + 1 ∧ reach p := by
    generalize hm : P.sup id - p = m
    induction m using Nat.strong_induction_on generalizing p with
    | h m ih =>
      obtain ⟨hprime, htwo, hex⟩ := good p hp
      have hthree : p ≠ 3 := by rintro rfl; simp at hex
      have hlt : 3 < p := by have := hprime.two_le; omega
      by_cases hs : p ∣ 2 ^ a + 1
      · exact ⟨Nat.le_of_dvd (by positivity) hs, p, hprime, hlt, hs, .refl⟩
      have hd := Finset.dvd_prod_of_mem id hp
      have hh := dvd_mul_of_dvd_right hd (2 ^ (a + 1) * 19683)
      simp only [id_eq] at hh
      rw [← eqn] at hh
      rcases hprime.dvd_mul.mp hh with hl | hr
      · rcases hprime.dvd_mul.mp hl with hx | hx
        · exact (hs hx).elim
        · have := Nat.le_of_dvd (by decide : 0 < 2) (hprime.dvd_of_dvd_pow hx)
          omega
      · obtain ⟨q, hq, hdq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hr
        have hle := Nat.le_of_dvd (by omega : 0 < q + 1) hdq
        have qo := (good q hq).1.odd_of_ne_two (good q hq).2.1
        have po := hprime.odd_of_ne_two htwo
        obtain ⟨u, hu⟩ := qo
        obtain ⟨v, hv⟩ := po
        have hne : p ≠ q := by
          rintro rfl
          have := (Nat.dvd_add_right (dvd_refl p)).mp hdq
          have := Nat.le_of_dvd Nat.one_pos this
          omega
        have hmax : q ≤ P.sup id := Finset.le_sup (f := id) hq
        obtain ⟨hb, t, ht, ht3, htd, path⟩ := ih _ (by omega) q hq rfl
        exact ⟨by omega, t, ht, ht3, htd, path.tail ⟨hprime, hlt, hdq⟩⟩
  ext p
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · intro hp
    obtain ⟨hb, hr⟩ := support p hp
    obtain ⟨hpr, h2, hex⟩ := good p hp
    have h3 : p ≠ 3 := by rintro rfl; simp at hex
    have ho := hpr.odd_of_ne_two h2
    obtain ⟨v, hv⟩ := ho
    exact ⟨⟨by have := hpr.two_le; omega, hb⟩, hr⟩
  · rintro ⟨bounds, t, ht, ht3, htd, path⟩
    clear bounds
    induction path with
    | refl => exact forced ht ht3 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left htd _) _)
    | tail prev step ih =>
      obtain ⟨hr, hr3, hd⟩ := step
      exact forced hr hr3 (dvd_mul_of_dvd_right (dvd_trans hd
        (Finset.dvd_prod_of_mem (fun q : ℕ => q + 1) ih)) _)
