import OMAStatements.S_arxiv_2011_03268
import Mathlib

theorem OMA.totpow (N d : ℕ) (hd : d ∣ N) (hN : 0 < N) :
    ∀ j, Nat.totient (N * d ^ j) = d ^ j * Nat.totient N := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd hN
    have h := Nat.totient_gcd_mul_totient_mul (N * d ^ j) d
    have hg : Nat.gcd (N * d ^ j) d = d := Nat.gcd_eq_right (Dvd.dvd.mul_right hd _)
    rw [hg, ih] at h
    have hφ : 0 < Nat.totient d := Nat.totient_pos.2 hdpos
    rw [pow_succ, ← mul_assoc]
    apply Nat.eq_of_mul_eq_mul_left hφ
    rw [h]; ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2011_03268.main := by
  intro N p q _ hpN hq1 hqN hqp d N' q' hd hNeq hqeq k _
  have hNpos : 0 < N := by omega
  have hdN : d ∣ N := hd ▸ Nat.gcd_dvd_left _ _
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdN hNpos
  have hqcop : Nat.Coprime q N := by
    have := hqp.gcd_eq
    unfold Nat.Coprime
    rw [this]
    exact hpN
  have hx : (q : ZMod N) ^ Nat.totient N = 1 := by
    have := (ZMod.natCast_eq_natCast_iff _ _ _).2 (Nat.ModEq.pow_totient hqcop)
    push_cast at this
    exact this
  have hcop' : Nat.Coprime N' q' := by
    have h1 : Nat.gcd (d * N') (d * q') = d := by rw [← hNeq, ← hqeq]; exact hd.symm
    rw [Nat.gcd_mul_left] at h1
    exact Nat.eq_of_mul_eq_mul_left hdpos (by rw [h1, mul_one])
  have hdvd1 : N ∣ (q - 1) * ∑ i ∈ Finset.range (Nat.totient N), q ^ i := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub hq1]
    rw [mul_geom_sum, hx, sub_self]
  have hN'T : N' ∣ ∑ i ∈ Finset.range (Nat.totient N), q ^ i := by
    generalize (∑ i ∈ Finset.range (Nat.totient N), q ^ i) = T at hdvd1 ⊢
    rw [hNeq, hqeq, mul_assoc] at hdvd1
    exact hcop'.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hdpos hdvd1)
  have hsum : ∀ m, ∑ i ∈ Finset.range (m * Nat.totient N), (q : ZMod N) ^ i
      = m * ∑ i ∈ Finset.range (Nat.totient N), (q : ZMod N) ^ i := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih]
      have hpw : ∀ i, (q : ZMod N) ^ (m * Nat.totient N + i) = (q : ZMod N) ^ i := by
        intro i
        rw [pow_add, mul_comm m, pow_mul, hx, one_pow, one_mul]
      simp only [hpw]
      push_cast
      ring
  have hfin : N ∣ d ^ (k + 1) * ∑ i ∈ Finset.range (Nat.totient N), q ^ i := by
    obtain ⟨u, hu⟩ := hN'T
    rw [hu]
    exact ⟨d ^ k * u, by rw [pow_succ, hNeq]; ring⟩
  rw [OMA.totpow N d hdN hNpos (k + 1), ← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [((ZMod.natCast_eq_natCast_iff _ _ _).2 hqp).symm, hsum]
  have h2 := (ZMod.natCast_eq_zero_iff _ _).2 hfin
  push_cast at h2 ⊢
  exact h2
