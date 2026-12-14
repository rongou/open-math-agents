import OMAReductions.R_oeis_a401478_R1

-- Step oeis-a401478.R1.H1
-- Credit: @Orion258

open scoped Pointwise

private lemma sum_six_powers {p : ℕ} [Fact p.Prime] (z : ZMod p) :
    ∃ a b c d e f : ZMod p, a ^ 6 + b ^ 6 + c ^ 6 + d ^ 6 + e ^ 6 + f ^ 6 = z := by
  classical
  let A := Finset.univ.image (fun x : ZMod p => x ^ 6)
  have hzero : (0 : ZMod p) ∈ A := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by simp⟩
  -- Count nonzero inputs separately because the fibre above zero has just one element.
  have hcount : (Finset.univ.erase (0 : ZMod p)).card ≤ 6 * (A.erase 0).card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun x : ZMod p => x ^ 6) ?_ 6 ?_
    · intro x hx
      refine Finset.mem_erase.mpr ⟨pow_ne_zero _ (Finset.mem_erase.mp hx).1, ?_⟩
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · intro y _
      have hdeg : 0 < ((Polynomial.X : Polynomial (ZMod p)) ^ 6).degree := by
        rw [Polynomial.degree_X_pow]
        decide
      have hroots : ((Finset.univ.erase (0 : ZMod p)).filter (fun x => x ^ 6 = y)) ⊆
          ((Polynomial.X : Polynomial (ZMod p)) ^ 6 - Polynomial.C y).roots.toFinset := by
        intro x hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots_sub_C hdeg]
        simpa only [Polynomial.eval_pow, Polynomial.eval_X] using (Finset.mem_filter.mp hx).2
      exact (Finset.card_le_card hroots).trans ((Multiset.toFinset_card_le _).trans
        (Polynomial.card_roots_X_pow_sub_C (by decide) y))
  have hcard : p - 1 ≤ 6 * (A.card - 1) := by
    simpa only [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod p)),
      Finset.card_erase_of_mem hzero, Finset.card_univ, ZMod.card] using hcount
  have hA : A.Nonempty := ⟨0, hzero⟩
  have hApos := Finset.card_pos.mpr hA
  have grow_below_card (s : Finset (ZMod p)) (hs : s.Nonempty)
      (hlt : (s + A).card < p) : s.card + A.card - 1 ≤ (s + A).card := by
    have hg := ZMod.cauchy_davenport (Fact.out : p.Prime) hs hA
    rcases le_total p (s.card + A.card - 1) with h | h
    · rw [min_eq_left h] at hg
      omega
    · rwa [min_eq_right h] at hg
  have hAA := hA.add hA
  have hAAA := hAA.add hA
  have hAAAA := hAAA.add hA
  have hAAAAA := hAAAA.add hA
  have huniv : A + A + A + A + A + A = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [ZMod.card]
    have hle := Finset.card_le_univ (A + A + A + A + A + A)
    rw [ZMod.card] at hle
    refine Nat.le_antisymm hle ?_
    by_contra! hlt
    have h6 := grow_below_card (A + A + A + A + A) hAAAAA hlt
    have h5 := grow_below_card (A + A + A + A) hAAAA (by omega)
    have h4 := grow_below_card (A + A + A) hAAA (by omega)
    have h3 := grow_below_card (A + A) hAA (by omega)
    have h2 := grow_below_card A hA (by omega)
    omega
  have hz : z ∈ A + A + A + A + A + A := by
    rw [huniv]
    exact Finset.mem_univ _
  obtain ⟨s5, hs5, f, hf, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨s4, hs4, e, he, rfl⟩ := Finset.mem_add.mp hs5
  obtain ⟨s3, hs3, d, hd, rfl⟩ := Finset.mem_add.mp hs4
  obtain ⟨s2, hs2, c, hc, rfl⟩ := Finset.mem_add.mp hs3
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs2
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp he
  obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hf
  exact ⟨a, b, c, d, e, f, rfl⟩

private lemma pow_expand (d : ℕ) (x w : ℤ) :
    ∃ r : ℤ, (x + w) ^ (d + 1) = x ^ (d + 1) + (d + 1 : ℕ) * x ^ d * w + w ^ 2 * r := by
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(d + 1 : ℕ) * x ^ d + (x + w) * r, ?_⟩
    rw [pow_succ (x + w), hr]
    push_cast
    simp only [pow_succ]
    ring

private lemma lift_one {p d C n : ℕ} [Fact p.Prime]
    (hd : ((d + 1 : ℕ) : ZMod p) ≠ 0) (hbase : Nat.ModEq p (1 + C) n) (k : ℕ) :
    ∃ x : ℕ, Nat.ModEq (p ^ k) (x ^ (d + 1) + C) n ∧ Nat.ModEq p x 1 := by
  induction k with
  | zero => exact ⟨1, by simp [Nat.ModEq, Nat.mod_one], Nat.ModEq.refl 1⟩
  | succ k ih =>
    by_cases hk : k = 0
    · subst k
      exact ⟨1, by simpa using hbase, Nat.ModEq.refl 1⟩
    obtain ⟨x, hx, hxone⟩ := ih
    let q : ℤ := (p : ℤ) ^ k
    have hq : p ∣ p ^ k := dvd_pow_self p hk
    obtain ⟨v, hv⟩ := hq
    have hqeq : q = (p : ℤ) * (v : ℤ) := by
      dsimp [q]
      exact_mod_cast hv
    obtain ⟨err, herr⟩ := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hx)
    push_cast at herr
    change (n : ℤ) - ((x : ℤ) ^ (d + 1) + (C : ℤ)) = q * err at herr
    have hxfield : (x : ZMod p) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff x 1 p).mpr hxone
    -- At x ≡ 1, the derivative modulo p is just the exponent.
    let t := ((err : ZMod p) / ((d + 1 : ℕ) : ZMod p)).val
    have htfield : (t : ZMod p) * ((d + 1 : ℕ) : ZMod p) = (err : ZMod p) := by
      dsimp [t]
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hd]
    have hcorr : ((err - (t : ℤ) * (d + 1 : ℕ) * (x : ℤ) ^ d : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hxfield, one_pow, mul_one]
      simpa only [Nat.cast_succ] using sub_eq_zero.mpr htfield.symm
    obtain ⟨carry, hcarry⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hcorr
    obtain ⟨r, hr⟩ := pow_expand d (x : ℤ) (q * (t : ℤ))
    let y := x + p ^ k * t
    refine ⟨y, ?_, ?_⟩
    · apply Int.natCast_modEq_iff.mp
      apply Int.modEq_iff_dvd.mpr
      refine ⟨carry - (v : ℤ) * (t : ℤ) ^ 2 * r, ?_⟩
      have hy : (y : ℤ) = (x : ℤ) + q * (t : ℤ) := by simp [y, q]
      have hqq : q ^ 2 = q * ((p : ℤ) * (v : ℤ)) := by rw [← hqeq, pow_two]
      push_cast
      rw [hy, hr]
      calc
        _ = q * (err - (t : ℤ) * (d + 1 : ℕ) * (x : ℤ) ^ d) - q ^ 2 * (t : ℤ) ^ 2 * r := by
          linear_combination herr
        _ = _ := by
          rw [hcarry, hqq, pow_succ]
          change _ = q * (p : ℤ) * _
          ring
    · have htzero : Nat.ModEq p (p ^ k * t) 0 :=
        Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (dvd_pow_self p hk) t)
      simpa [y] using hxone.add htzero

theorem OMA.solution : OMA.R_oeis_a401478_R1.H1 := by
  intro n p hp k
  let inst : Fact p.Prime := ⟨hp⟩
  by_cases h7 : p = 7
  · subst p
    -- Over ZMod 7, seventh powers are the identity. Lift a sixth power instead.
    let g := ((n : ZMod 7) - 1).val
    have hbase : Nat.ModEq 7 (1 + g ^ 7) n := by
      apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_pow, g, ZMod.natCast_zmod_val, ZMod.pow_card]
      ring
    have hunit : (6 : ZMod 7) ≠ 0 := by
      change ((6 : ℕ) : ZMod 7) ≠ 0
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      decide
    obtain ⟨a, ha, _⟩ := lift_one (d := 5) hunit hbase k
    exact ⟨a, 0, 0, 0, 0, 0, g, by simpa using ha⟩
  -- For p ≠ 7, fix the seventh-power coordinate at 1 modulo p.
  have hunit : (7 : ZMod p) ≠ 0 := by
    change ((7 : ℕ) : ZMod p) ≠ 0
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    intro h
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 7)).mp h)
  obtain ⟨a, b, c, d, e, f, hs⟩ := sum_six_powers ((n : ZMod p) - 1)
  let C := a.val ^ 6 + b.val ^ 6 + c.val ^ 6 + d.val ^ 6 + e.val ^ 6 + f.val ^ 6
  have hbase : Nat.ModEq p (1 + C) n := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simp only [C, Nat.cast_add, Nat.cast_one, Nat.cast_pow, ZMod.natCast_zmod_val]
    rw [hs]
    ring
  obtain ⟨g, hg, _⟩ := lift_one (d := 6) hunit hbase k
  refine ⟨a.val, b.val, c.val, d.val, e.val, f.val, g, ?_⟩
  simpa only [C, add_comm (g ^ 7)] using hg
