import OMAStatements.S_oeis_a072872

namespace OMA.S_oeis_a072872

/-- For the positive even residue i ≤ 1518, phase i selects the first valid block. -/
def phase (i : ℕ) : ℕ := (836 * (2 ^ i - i)) % 3149

/-- Multiplication by 836 inverts multiplication by 1518 modulo 3149. -/
private theorem invert (q b : ℕ) :
    1518 * q ≡ b [MOD 3149] ↔ q ≡ 836 * b [MOD 3149] := by
  have inv : 836 * 1518 ≡ 1 [MOD 3149] := by decide
  constructor
  · intro h
    exact (by simpa only [one_mul, mul_assoc] using (inv.mul_right q).symm :
      q ≡ 836 * (1518 * q) [MOD 3149]).trans (h.mul_left 836)
  · intro h
    have inv' : 1518 * 836 ≡ 1 [MOD 3149] := by decide
    exact (h.mul_left 1518).trans (by simpa only [one_mul, mul_assoc] using inv'.mul_right b)

/-- The even residue i repeats in exactly one block class modulo 3149. -/
theorem good_blocks (q i : ℕ) (hi : 0 < i) (he : 2 ∣ i) :
    Good 6298 (1518 * q + i) ↔ q % 3149 = phase i := by
  let k := 1518 * q + i
  have hpow : 2 ^ k ≡ 2 ^ i [MOD 3149] := by
    have hp : (2 ^ 1518) ^ q ≡ 1 [MOD 3149] := by
      simpa only [one_pow] using (show 2 ^ 1518 ≡ 1 [MOD 3149] by decide +kernel).pow q
    simpa only [k, pow_add, pow_mul, one_mul] using hp.mul_right (2 ^ i)
  have heven : k ≡ 2 ^ k [MOD 2] := by
    have h₁ : 2 ∣ k := dvd_add (dvd_mul_of_dvd_left (by decide) q) he
    have h₂ : 2 ∣ 2 ^ k := dvd_pow_self _ (by dsimp [k]; omega)
    exact (Nat.modEq_zero_iff_dvd.mpr h₁).trans (Nat.modEq_zero_iff_dvd.mpr h₂).symm
  change (0 < k ∧ 6298 ∣ 2 ^ k - k) ↔ _
  rw [and_iff_right (show 0 < k by dsimp [k]; omega), ← Nat.modEq_iff_dvd' (Nat.lt_two_pow_self.le)]
  change k ≡ 2 ^ k [MOD 2 * 3149] ↔ _
  rw [← Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 2 3149), and_iff_right heven]
  have hi' := (Nat.lt_two_pow_self (n := i)).le
  calc k ≡ 2 ^ k [MOD 3149] ↔ k ≡ 2 ^ i [MOD 3149] := ⟨(·.trans hpow), (·.trans hpow.symm)⟩
    _ ↔ 1518 * q ≡ 2 ^ i - i [MOD 3149] := by
      conv_lhs => rhs; rw [← Nat.sub_add_cancel hi']
      exact Nat.ModEq.add_iff_right (Nat.ModEq.refl i)
    _ ↔ _ := invert q _

/-- Every positive solution belongs to one of 759 arithmetic progressions. -/
theorem good_iff_progression (k : ℕ) : Good 6298 k ↔
    ∃ i t : ℕ, 0 < i ∧ i ≤ 1518 ∧ 2 ∣ i ∧ k = 1518 * (3149 * t + phase i) + i := by
  constructor
  · rintro ⟨hk, hd⟩
    have hm := (Nat.modEq_iff_dvd' (Nat.lt_two_pow_self (n := k)).le).mpr hd
    have he : 2 ∣ k := (hm.dvd_iff (by decide : 2 ∣ 6298)).mpr (dvd_pow_self _ (by omega))
    let q := (k - 1) / 1518
    let i := (k - 1) % 1518 + 1
    have split : k = 1518 * q + i := by dsimp [q, i]; omega
    have hi : 0 < i := by dsimp [i]; omega
    have bound : i ≤ 1518 := by dsimp [i]; omega
    have good : Good 6298 (1518 * q + i) := split ▸ (show Good 6298 k from ⟨hk, hd⟩)
    have even_i : 2 ∣ i := by omega
    have phase_eq := (good_blocks q i hi even_i).mp good
    exact ⟨i, q / 3149, hi, bound, even_i, by omega⟩
  · rintro ⟨i, t, hi, _, he, rfl⟩
    apply (good_blocks _ i hi he).2
    have : phase i < 3149 := Nat.mod_lt _ (by decide)
    omega

set_option maxRecDepth 10000 in
/-- Minimizing the first representatives recovers the known witness 77,742. -/
theorem least_witness : IsLeast {k | Good 6298 k} 77742 := by
  constructor
  · apply (good_iff_progression _).2
    exact ⟨324, 0, by decide, by decide, by decide, by decide +kernel⟩
  · intro k hk
    obtain ⟨i, t, hi, bound, he, rfl⟩ := (good_iff_progression k).1 hk
    have cert : ∀ j < 1518, 2 ∣ j + 1 → 77742 ≤ 1518 * phase (j + 1) + (j + 1) := by decide +kernel
    have hj : i - 1 + 1 = i := by omega
    have lower := cert (i - 1) (by omega) (by rwa [hj])
    rw [hj] at lower
    omega

/-- For this finite prime count it suffices to screen against primes up to 251. -/
private def primeTest (n : ℕ) : Prop :=
  if n ≤ 251 then n.Prime else n.Coprime (251).factorial

private instance (n : ℕ) : Decidable (primeTest n) := by
  unfold primeTest
  split <;> infer_instance

private theorem primeTest_iff (n : ℕ) (hn : n < 62754) : primeTest n ↔ n.Prime := by
  unfold primeTest
  split_ifs with h
  · rfl
  constructor
  · intro hp
    rw [Nat.coprime_factorial_iff (by omega)] at hp
    by_contra hnp
    have := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    nlinarith
  · exact fun hp => hp.coprime_factorial_of_lt (by omega)

set_option maxRecDepth 20000 in
private theorem count_test : Nat.count primeTest 62753 = 6297 := by
  let stop (j : ℕ) := min (4000 * j) 62753
  let total (j : ℕ) := ([0, 550, 1007, 1438, 1862, 2262, 2668, 3055, 3432, 3824, 4203, 4579, 4946, 5319, 5683, 6057, 6297] : List ℕ).getD j 0
  have block (j : Fin 16) : total j + Nat.count (fun k => primeTest (stop j + k))
      (stop (j.val + 1) - stop j) = total (j.val + 1) := by
    fin_cases j <;> decide +kernel
  have count (j : ℕ) (hj : j ≤ 16) : Nat.count primeTest (stop j) = total j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj' : j < 16 := by omega
      have h : stop j + (stop (j+1) - stop j) = stop (j+1) := by dsimp [stop]; omega
      rw [← h, Nat.count_add, ih (by omega)]
      exact block ⟨j, hj'⟩
  exact count 16 (by decide)

theorem prime_index : Nat.nth Nat.Prime 6297 = 62753 := by
  have hc : Nat.count Nat.Prime 62753 = Nat.count primeTest 62753 :=
    le_antisymm (Nat.count_mono_left fun i hi => (primeTest_iff i (by omega)).mpr)
      (Nat.count_mono_left fun i hi => (primeTest_iff i (by omega)).mp)
  rw [← count_test, ← hc]
  exact Nat.nth_count (by norm_num)

end OMA.S_oeis_a072872

open OMA.S_oeis_a072872

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a072872.main) := by
  intro h
  obtain ⟨k, hk, bound⟩ := h 6298 (by decide)
  change k < Nat.nth Nat.Prime 6297 at bound
  rw [prime_index] at bound
  have := least_witness.2 hk.1
  omega
