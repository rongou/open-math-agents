import OMAReductions.R_OeisA231830_conjecture_R2_H2_R1

-- Step OeisA231830.conjecture.R2.H2.R1.H1: hypothesis H1 of reduction OeisA231830.conjecture.R2.H2.R1
-- Credit: @scipher888

private lemma orbit_is_sq (p : ℕ) :
    ∀ i : ℕ, ∃ t : ZMod p,
      ((Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p) i : ℕ) : ZMod p) =
        t ^ 2 := by
  intro i
  induction i with
  | zero =>
    refine ⟨2, ?_⟩
    change ((4 % p : ℕ) : ZMod p) = 2 ^ 2
    rw [ZMod.natCast_mod]
    norm_num
  | succ i ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨t * ((Nat.rec (motive := fun _ => ℕ) (4 % p) (fun _ x => (x * (x + 1) ^ 2) % p) i : ℕ) + 1), ?_⟩
    dsimp only
    rw [ZMod.natCast_mod]
    push_cast
    rw [ht]
    ring

theorem OMA.solution : OMA.R_OeisA231830_conjecture_R2_H2_R1.H1 := by
  intro p hp hp4 i
  dsimp only
  intro hr
  have : Fact p.Prime := ⟨hp⟩
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    omega
  obtain ⟨t, ht⟩ := orbit_is_sq p i
  have h3t : (3 : ZMod p) * t ^ 2 + 1 = 0 := by
    have h0 : ((3 * Nat.rec (motive := fun _ => ℕ) (4 % p)
        (fun _ x => (x * (x + 1) ^ 2) % p) i + 1 : ℕ) : ZMod p) = 0 := by
      rw [← ZMod.natCast_mod, hr, Nat.cast_zero]
    push_cast at h0
    rw [ht] at h0
    exact h0
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h2
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h3
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let ω : ZMod p := (3 * t - 1) * (2 : ZMod p)⁻¹
  have hω3 : ω ^ 3 = 1 := by
    have hnum : (3 * t - 1 : ZMod p) ^ 3 = 2 ^ 3 := by
      linear_combination (9 * t - 9) * h3t
    dsimp only [ω]
    rw [mul_pow, hnum, ← mul_pow, mul_inv_cancel₀ h2ne, one_pow]
  have hωne1 : ω ≠ 1 := by
    intro h1
    have hsub : (3 * t - 1 : ZMod p) = 2 := by
      have := congrArg (· * (2 : ZMod p)) h1
      dsimp only [ω] at this
      rw [mul_assoc, inv_mul_cancel₀ h2ne, mul_one, one_mul] at this
      exact this
    have ht1 : t = 1 := by
      have h3eq : (3 : ZMod p) * t = 3 := by linear_combination hsub
      exact mul_left_cancel₀ h3ne (by simpa using h3eq)
    have h4 : (4 : ZMod p) = 0 := by
      rw [ht1] at h3t
      linear_combination h3t
    have hdvd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h4)
    have := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hω0 : ω ≠ 0 := by
    intro h0
    rw [h0] at hω3
    norm_num at hω3
  let u : (ZMod p)ˣ := Units.mk0 ω hω0
  have hu3 : u ^ 3 = 1 := by
    ext
    simpa [u] using hω3
  have hune1 : u ≠ 1 := by
    intro h
    exact hωne1 (congrArg Units.val h)
  have hord : orderOf u = 3 := by
    have hdvd : orderOf u ∣ 3 := orderOf_dvd_of_pow_eq_one hu3
    rcases (Nat.prime_three.eq_one_or_self_of_dvd _ hdvd) with h1 | h3
    · exact absurd (orderOf_eq_one_iff.mp h1) hune1
    · exact h3
  have hcard_dvd : orderOf u ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units] at hcard_dvd
  simpa [Nat.totient_prime hp] using hcard_dvd
