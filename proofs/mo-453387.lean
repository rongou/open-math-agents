import OMAStatements.S_mo_453387

theorem OMA.solution : type_of% @OMA.S_mo_453387.main := by
  intro a ha f
  have ha0 : 0 < a := by omega
  have pos : ∀ y, ¬ a ∣ y → 0 < y := fun y hy => Nat.pos_of_ne_zero (fun h => hy (h ▸ dvd_zero a))
  constructor
  · intro hf
    have inj : ∀ n n', 0 < n → 0 < n' → f n = f n' → n = n' := by
      intro n n' hn hn' h
      have h1 := (hf n hn).2
      have h2 := (hf n' hn').2
      rw [h] at h1
      have : a * n = a * n' := by rw [← h1, h2]
      exact Nat.eq_of_mul_eq_mul_left ha0 this
    have hmul : ∀ n, 0 < n → f (a * n) = a * f n := by
      intro n hn
      have h1 := (hf n hn).2
      have h2 := (hf (f n) (hf n hn).1).2
      rw [h1] at h2
      exact h2
    have hpow : ∀ m n, 0 < n → f (a ^ m * n) = a ^ m * f n := by
      intro m
      induction m with
      | zero => intro n _; simp
      | succ k ih =>
        intro n hn
        have hpos : 0 < a ^ k * n := Nat.mul_pos (Nat.pow_pos ha0) hn
        rw [pow_succ, mul_comm (a ^ k) a, mul_assoc, hmul _ hpos, ih n hn, mul_assoc]
    refine ⟨{x | ¬ a ∣ x ∧ ∀ n, 0 < n → f n ≠ x}, f, fun x hx => hx.1, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx
      have hx0 : 0 < x := pos _ hx.1
      refine ⟨?_, ?_⟩
      · rintro ⟨k, hk⟩
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · have := (hf x hx0).1; rw [hk, h] at this; simp at this
          · exact h
        have : f x = f (f k) := by rw [hk, (hf k hk0).2]
        exact hx.2 k hk0 (inj _ _ (hf k hk0).1 hx0 this.symm)
      · intro h
        exact h.2 x hx0 rfl
    · intro x hx y hy hxy
      have hx0 : 0 < x := pos _ hx.1
      have hy0 : 0 < y := pos _ hy.1
      exact inj _ _ hx0 hy0 hxy
    · intro y hy
      have hy0 : 0 < y := pos _ hy.1
      have : ¬ (¬ a ∣ y ∧ ∀ n, 0 < n → f n ≠ y) := hy.2
      push_neg at this
      obtain ⟨n, hn, hny⟩ := this hy.1
      refine ⟨n, ⟨?_, ?_⟩, hny⟩
      · rintro ⟨k, hk⟩
        have hk0 : 0 < k := by
          rcases Nat.eq_zero_or_pos k with h | h
          · rw [hk, h] at hn; simp at hn
          · exact h
        apply hy.1
        rw [← hny, hk, hmul k hk0]
        exact dvd_mul_right a _
      · intro n' hn' h
        apply hy.1
        rw [← hny, ← h, (hf n' hn').2]
        exact dvd_mul_right a _
    · intro m x hx
      have hx0 : 0 < x := pos _ hx.1
      refine ⟨hpow m x hx0, ?_⟩
      rw [← hpow m x hx0, (hf _ (Nat.mul_pos (Nat.pow_pos ha0) hx0)).2, pow_succ,
        mul_comm (a ^ m) a, mul_assoc]
  · rintro ⟨M, u, hM, hb, hfm⟩
    intro n hn
    obtain ⟨m, x, hx, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' a (by omega)
    by_cases hxM : x ∈ M
    · obtain ⟨h1, h2⟩ := hfm m x hxM
      have hu : ¬ a ∣ u x := (hb.mapsTo hxM).1
      refine ⟨?_, ?_⟩
      · rw [h1]; exact Nat.mul_pos (Nat.pow_pos ha0) (pos _ hu)
      · rw [h1, h2, pow_succ, mul_comm (a ^ m) a, mul_assoc]
    · obtain ⟨y, hyM, rfl⟩ := hb.surjOn ⟨hx, hxM⟩
      obtain ⟨h1, _⟩ := hfm (m + 1) y hyM
      obtain ⟨_, h2⟩ := hfm m y hyM
      refine ⟨?_, ?_⟩
      · rw [h2]; exact Nat.mul_pos (Nat.pow_pos ha0) (pos _ (hM y hyM))
      · rw [h2, h1, pow_succ, mul_comm (a ^ m) a, mul_assoc]
