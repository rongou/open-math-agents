import OMAReductions.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1

/-! Ramanujan's congruences restrict possible prime zeros in this step. After combining
the restrictions modulo 96, 5 and 691, the first surviving prime is 3316799. -/

-- Reduction RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2.R1 of step RamanujanTau.lehmer_ramanujan_tau.R1.H4.R1.H2.R1.H2.R1.H2
-- Credit: @Gallium71

namespace OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction RamanujanTau

/-- Ramanujan's divisor-sum congruences in characteristics five and seven. -/
def H1 : Prop := ∀ n : ℕ,
  (τ n : ZMod 5) = n * (sigma 1 n : ZMod 5) ∧
  (τ n : ZMod 7) = n * (sigma 3 n : ZMod 7)

/-- The restrictions modulo 32 and 3 on a vanishing prime coefficient. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → τ p = 0 → p % 96 = 95

/-- The unbounded assertion on the primes surviving the congruences. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 3316799 ≤ p → p % 331680 = 331679 →
  (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) → (τ p : ZMod 23) = 0 → τ p ≠ 0

lemma sieve_residues (h : H1) {p : ℕ} (hp : p.Prime) (hlarge : 7 < p) (hz : τ p = 0) :
    p % 5 = 4 ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) := by
  obtain ⟨h5, h7⟩ := h p
  have hs (k : ℕ) : sigma k p = 1 + p^k := by
    simpa [Finset.sum_range_succ] using ArithmeticFunction.sigma_apply_prime_pow (k := k) (i := 1) hp
  rw [hz, hs, pow_one] at h5
  rw [hz, hs] at h7
  push_cast at h5 h7
  have hunit (q : ℕ) (hq : 1 < q) (hlt : q < p) : p % q ≠ 0 := by
    intro he
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero he) with hh | hh <;> omega
  have five : ∀ x : ZMod 5, x.val ≠ 0 → 0 = x*(1+x) → x.val = 4 := by decide
  have seven : ∀ x : ZMod 7, x.val ≠ 0 → 0 = x*(1+x^3) →
      x.val = 3 ∨ x.val = 5 ∨ x.val = 6 := by decide
  exact ⟨five p (by simpa only [ZMod.val_natCast] using hunit 5 (by decide) (by omega)) h5,
    seven p (by simpa only [ZMod.val_natCast] using hunit 7 (by decide) hlarge) h7⟩

lemma first_candidate_bound {p : ℕ} (hp : p.Prime) (hr : p % 331680 = 331679)
    (hs : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) : 3316799 ≤ p := by
  by_contra hlo
  have hk : p / 331680 ≤ 8 := by omega
  interval_cases k : p / 331680 <;>
    have he := Nat.mod_add_div p 331680 <;> rw [hr, k] at he <;> norm_num at he <;>
    subst p <;> (try norm_num at hs) <;> norm_num at hp

lemma first_candidate : Nat.Prime 3316799 ∧ 3316799 % 331680 = 331679 ∧
    3316799 % 7 = 3 ∧ (τ 3316799 : ZMod 23) = 0 := by
  refine ⟨by norm_num, rfl, rfl, OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1.nonsquare_mod23 ?_⟩
  decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp hlo h691 _ hz
  obtain ⟨h5, h7⟩ := sieve_residues h1 hp (by omega) hz
  have hr : p ≡ 331679 [MOD (96*5)*691] :=
    (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime (96*5) 691)).mp
      ⟨(Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 96 5)).mp ⟨h2 p hp hz, h5⟩, h691⟩
  exact h3 p hp (first_candidate_bound hp hr h7) hr h7 (by simp [hz]) hz

end OMA.R_RamanujanTau_lehmer_ramanujan_tau_R1_H4_R1_H2_R1_H2_R1_H2_R1
