import OMAReductions.R_oeis_a397683_R1

theorem L {k y : ℕ} (hk : 1 ≤ k) (hy : ¬ 7 ∣ y) :
    (y : ZMod 7) ^ (orderOf (y : ZMod (7 ^ k))).gcd 6 = 1 ∧
      ∀ g, (y : ZMod 7) ^ g = 1 → (orderOf (y : ZMod (7 ^ k))).gcd 6 ∣ g := by
  have := Fact.mk (show Nat.Prime 7 by norm_num)
  have e := congrArg (ZMod.castHom (dvd_pow_self 7 (by omega)) (ZMod 7)) (pow_orderOf_eq_one (y : ZMod (7 ^ k)))
  simp only [map_pow, map_natCast, map_one] at e
  refine ⟨pow_gcd_eq_one.2 ⟨e, ZMod.pow_card_sub_one_eq_one
    (by rwa [Ne, ZMod.natCast_eq_zero_iff])⟩, fun g hg => ?_⟩
  have h := dvd_sub_pow_of_dvd_sub ((ZMod.intCast_zmod_eq_zero_iff_dvd ((y : ℤ) ^ g - 1) 7).1
    (by simp [hg])) (k - 1)
  rw [Nat.sub_add_cancel hk, one_pow, ← pow_mul] at h
  have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (7 ^ k)).2 (by exact_mod_cast h)
  push_cast at this
  have := orderOf_dvd_of_pow_eq_one (sub_eq_zero.1 this)
  refine (Nat.gcd_dvd_gcd_of_dvd_left 6 this).trans ?_
  rw [Nat.Coprime.gcd_mul_right_cancel _ (Nat.Coprime.pow_left _ (by decide))]
  exact Nat.gcd_dvd_left g 6

theorem OMA.solution : OMA.R_oeis_a397683_R1.H4 := by
  intro k hk
  unfold OMA.S_oeis_a397683.f
  rw [if_neg (Nat.one_lt_pow (by omega) (by decide)).ne', Finset.card_eq_zero,
    Finset.filter_eq_empty_iff]
  rintro x - ⟨hx, hx1, hord⟩
  have h7 : 7 ∣ 7 ^ k := dvd_pow_self 7 (by omega)
  have a : ¬ 7 ∣ x := fun h => by simpa [hx] using Nat.dvd_gcd h h7
  have b : ¬ 7 ∣ x + 1 := fun h => by simpa [hx1] using Nat.dvd_gcd h h7
  obtain ⟨u, v⟩ := L hk a
  obtain ⟨w, z⟩ := L hk b
  rw [← ZMod.natCast_eq_zero_iff] at a b
  rw [← hord] at w z
  push_cast at w z b
  have key : ∀ r : ZMod 7, ∀ G : Fin 7, r ≠ 0 → r + 1 ≠ 0 → r ^ (G : ℕ) = 1 →
      (r + 1) ^ (G : ℕ) = 1 →
      (∀ g : Fin 7, (r ^ (g : ℕ) = 1 → (G : ℕ) ∣ g) ∧ ((r + 1) ^ (g : ℕ) = 1 → (G : ℕ) ∣ g)) → False := by decide
  exact key _ ⟨_, (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ 6)).trans_lt (by omega)⟩ a b u w
    (fun g => ⟨v g, z g⟩)

