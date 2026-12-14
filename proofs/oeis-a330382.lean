import OMAStatements.S_oeis_a330382

/-!
# A counterexample to the Mersenne-cube conjecture in OEIS A330382

Take y = 39151219427839, p = 24(y - 1) + 1 and q = 24y + 1.
Then n = yp and n - 1 = (y - 1)q. The construction makes q divide the
sixth cyclotomic factor at 2^n while the other factors divide 2^n - 2.

The two sufficient periods were identified in reduction oeis-a330382.R1.
Here we prove sufficiency directly, absorbing the common factor 3 by
writing 2^(n - 1) = 3u + 1. A single binary powering certificate checks n.
-/

namespace MersenneCube330382

private def residue (m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | s + 1, e => (residue m s (e / 2) ^ 2 * 2 ^ (e % 2)) % m

private theorem residue_spec (m s e : ℕ) (he : e < 2 ^ s) :
    residue m s e ≡ 2 ^ e [MOD m] := by
  induction s generalizing e with
  | zero =>
    rw [pow_zero] at he
    rw [show e = 0 by omega, residue, pow_zero]
  | succ s ih =>
    rw [pow_succ] at he
    have h := ((ih (e / 2) (by omega)).pow 2).mul_right (2 ^ (e % 2))
    rw [← pow_mul, ← pow_add, show e / 2 * 2 + e % 2 = e by omega] at h
    exact (Nat.mod_modEq _ _).trans h

private theorem liftPower {d e c z : ℕ} (hz : 2 ^ e = d * z + 1) (he : e ∣ c) :
    d ∣ 2 ^ c - 1 := by
  have h : 1 ≡ 2 ^ e [MOD d] := hz.symm ▸ Nat.ModEq.modulus_mul_add.symm
  obtain ⟨j, rfl⟩ := he
  have h' := h.pow j
  rw [one_pow, ← pow_mul] at h'
  exact h'.dvd'

private theorem sufficient {n : ℕ} (hn : 2 < n) (even : Even (n - 1))
    (ha : 3 * (n - 1) ∣ (2 ^ n - 1) ^ 3 - 1)
    (hb : 6 * n ∣ (2 ^ n - 1) ^ 3 - 1) :
    (2 ^ n - 1) ^ 3 - 1 ∣ 2 ^ ((2 ^ n - 1) ^ 3) - 2 := by
  have ha3 : 1 ≡ 2 ^ (n - 1) [MOD 3] := by
    obtain ⟨j, hj⟩ := even
    rw [hj, ← two_mul, pow_mul]
    simpa only [one_pow] using (show 1 ≡ 2 ^ 2 [MOD 3] by decide).pow j
  obtain ⟨u, hu⟩ := (Nat.modEq_iff_exists_eq_add (Nat.one_le_two_pow (n := n - 1))).mp ha3
  have h2 : 2 ^ n = 6 * u + 2 := by
    calc
      2 ^ n = 2 ^ (n - 1 + 1) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
      _ = 6 * u + 2 := by rw [pow_succ, hu]; ring
  let b := 1 + 3 * u * (2 + 4 * u)
  let c := (2 ^ n - 1) ^ 3 - 1
  have hc : (2 ^ n - 1) ^ 3 = 2 * (9 * u * b) + 1 := by
    rw [h2, show 6 * u + 2 - 1 = 6 * u + 1 by omega]
    dsimp only [b]
    ring
  have h₁ : 9 * u ∣ 2 ^ c - 1 := by
    apply liftPower (z := 3 * u ^ 2 + 3 * u + 1) _ ha
    rw [mul_comm 3, pow_mul, hu]
    ring
  have h₂ : b ∣ 2 ^ c - 1 := by
    apply liftPower (z := 3 * (6 * u + 3) * ((6 * u) ^ 3 + 6 * (6 * u) ^ 2 + 12 * (6 * u) + 7)) _ hb
    rw [mul_comm 6, pow_mul, h2]
    dsimp only [b]
    ring
  have cop : (3 * u).Coprime b :=
    (Nat.coprime_add_mul_left_right (3 * u) 1 (2 + 4 * u)).mpr (Nat.coprime_one_right _)
  have cop' : (9 * u).Coprime b :=
    (cop.pow_left 2).of_dvd_left ⟨u, by ring⟩
  have both := Nat.mul_dvd_mul_left 2 (cop'.mul_dvd_of_dvd_of_dvd h₁ h₂)
  have ec : c = 2 * (9 * u * b) := by simp only [c, hc, Nat.add_sub_cancel]
  have ek : (2 ^ n - 1) ^ 3 = c + 1 := by rw [ec, hc]
  change c ∣ 2 ^ ((2 ^ n - 1) ^ 3) - 2
  rw [ek, pow_succ, show 2 ^ c * 2 - 2 = 2 * (2 ^ c - 1) by
    have := Nat.one_le_two_pow (n := c)
    omega]
  rwa [← ec] at both

private theorem certificate (n m r : ℕ) (hn : 2 < n) (even : Even (n - 1))
    (bound : n < 2 ^ 96) (exactRes : residue m 96 n = r + 1)
    (ma : 3 * (n - 1) ∣ m) (mb : 6 * n ∣ m)
    (cube : 1 ≡ r ^ 3 [MOD m]) (different : ¬ 2 ≡ r + 1 [MOD n - 1]) :
    ¬ ((2 ^ n - 1) ^ 3 - 1 ∣ 2 ^ ((2 ^ n - 1) ^ 3) - 2 ↔ n * (n - 1) ∣ 2 ^ n - 2) := by
  have h := residue_spec m 96 n bound
  rw [exactRes] at h
  have he : r ≡ 2 ^ n - 1 [MOD m] := by
    apply Nat.ModEq.add_right_cancel' 1
    rwa [Nat.sub_add_cancel (Nat.one_le_two_pow (n := n))]
  have hK := (cube.trans (he.pow 3)).dvd'
  intro iffClaim
  have hdiv := iffClaim.mp (sufficient hn even (ma.trans hK) (mb.trans hK))
  have hpred : n - 1 ∣ 2 ^ n - 2 := (dvd_mul_left (n - 1) n).trans hdiv
  have htwo : 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n)
  have hn1 : n - 1 ∣ m := (dvd_mul_left (n - 1) 3).trans ma
  exact different (((Nat.modEq_iff_dvd' htwo).mpr hpred).trans (h.symm.of_dvd hn1))

end MersenneCube330382

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330382.main) := by
  intro conjecture
  exact MersenneCube330382.certificate
    36787631584482250430630197807
    4059989512786788154208192091536930556656209538595952234326
    2116893626622816880503780767060524485538040140603057153873
    (by decide) ⟨18393815792241125215315098903, by decide⟩
    (by decide) (by decide +kernel) (by decide) (by decide)
    (by decide) (by decide) (conjecture _ (by decide))
