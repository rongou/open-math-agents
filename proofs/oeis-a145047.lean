import OMAStatements.S_oeis_a145047

open OMA.S_oeis_a145047 in
theorem OMA.solution : type_of% @OMA.S_oeis_a145047.main := by
  intro p s hp hp4 hs hg hmin
  have := Fact.mk hp
  by_cases hps : p ≤ s
  · obtain rfl := hps.eq_of_not_lt fun h => hmin p hp.pos h (by unfold Good; exact ⟨0, by simp [Nat.sqrt_eq, sq]⟩)
    unfold InA008784
    rw [ZMod.exists_sq_eq_neg_one_iff]
    omega
  obtain ⟨b, hb⟩ := hg
  obtain ⟨a, ha⟩ : ∃ a, Nat.sqrt (s * p) = a := ⟨_, rfl⟩
  have h1 := Nat.sqrt_le' (s * p)
  rw [ha] at hb h1
  have hab : s * p = a ^ 2 + b ^ 2 := by rw [sq b, ← hb]; omega
  have := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_isCoprime (n := ((s * p : ℕ) : ℤ)) (x := a) (y := b)
    (by rw [hab]; push_cast; ring) (Nat.isCoprime_iff_coprime.2 <| Nat.coprime_of_dvd fun r hr hra hrb => by
      obtain ⟨a', rfl⟩ := hra
      obtain ⟨b', rfl⟩ := hrb
      have hr2 : r ^ 2 ∣ s * p := ⟨a' ^ 2 + b' ^ 2, by rw [hab]; ring⟩
      have hrp : r ≠ p := by
        rintro rfl
        have := Nat.le_of_dvd hs (Nat.dvd_of_mul_dvd_mul_right hr.pos (by rwa [← sq] : r * r ∣ s * r))
        omega
      obtain ⟨t, rfl⟩ := (Nat.Coprime.pow_left 2 ((Nat.coprime_primes hr hp).2 hrp)).dvd_of_dvd_mul_right hr2
      have h0 := pow_pos hr.pos 2
      have htp : t * p = a' ^ 2 + b' ^ 2 :=
        Nat.eq_of_mul_eq_mul_left h0 (by rw [← mul_assoc, hab]; ring)
      have ht : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at hs)
      have h2 := Nat.lt_succ_sqrt' (r ^ 2 * t * p)
      rw [ha] at h2
      refine hmin t ht (by nlinarith [hr.two_le]) ?_
      unfold Good
      rw [show Nat.sqrt (t * p) = a' by
        symm
        rw [Nat.eq_sqrt]
        exact ⟨Nat.le_of_mul_le_mul_left (by nlinarith : r ^ 2 * (a' * a') ≤ r ^ 2 * (t * p)) h0,
          Nat.lt_of_mul_lt_mul_left (a := r ^ 2) (by nlinarith [Nat.pow_le_pow_left (by nlinarith [hr.pos] : r * a' + 1 ≤ r * (a' + 1)) 2])⟩,
        htp, Nat.add_sub_cancel_left]
      exact ⟨b', sq b'⟩)
  rw [Int.natAbs_natCast] at this
  exact ZMod.isSquare_neg_one_of_dvd (Dvd.intro p rfl) this
