import OMAReductions.R_mo_239499_R3
import Mathlib

/-! Separate the Korselt case from the case of a proper order divisor. -/

-- Source: reductions/mo-239499.R3.lean
namespace OMA.R_mo_239499_R3_H1_R1

private lemma residue {r : ℕ} (hr : r % 2 = 1) : (4 + r ^ 2) % 8 = 5 := by
  have h : r % 8 = 1 ∨ r % 8 = 3 ∨ r % 8 = 5 ∨ r % 8 = 7 := by omega
  rw [Nat.add_mod, Nat.pow_mod]
  rcases h with h | h | h | h <;> norm_num [h]

private lemma order_data {p c : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hn : (p * c) % 8 = 5)
    (hs : (2 : ZMod p) ^ ((c - 1) / 2) * (2 : ZMod p) ^ (p / 2) = -1) :
    let d := orderOf (2 : ZMod p)
    4 ∣ d ∧ ¬ 8 ∣ d ∧ d ∣ p - 1 ∧ d ∣ c - 1 := by
  let d := orderOf (2 : ZMod p)
  have hodd : Odd (p * c) := Nat.odd_iff.mpr (by omega)
  obtain ⟨hpo, hco⟩ := Nat.odd_mul.mp hodd
  have hpass := (OMA.R_mo_239499_R3.signedCofactor hp
    (Nat.odd_iff.mp hpo) (Nat.odd_iff.mp hco)).mpr hs
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hpass
  push_cast at hz
  have hpow : (2 : ZMod p) ^ ((p * c - 1) / 2) = -1 := add_eq_zero_iff_eq_neg.mp hz
  have hd : d ∣ p * c - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show p * c - 1 = (p * c - 1) / 2 * 2 by omega, pow_mul, hpow]
    norm_num
  have hhalf : ¬ d ∣ (p * c - 1) / 2 := by
    letI : Fact (2 < p) := ⟨by have := hp.two_le; omega⟩
    intro hd'
    exact ZMod.neg_one_ne_one (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp hd'))
  have h4 : 4 ∣ d := by
    obtain ⟨k, hk⟩ := hd
    have hko : Odd k := by
      apply Nat.odd_iff.mpr
      by_contra he
      have heq : k = k / 2 * 2 := by omega
      apply hhalf
      refine ⟨k / 2, ?_⟩
      have hmul : p * c - 1 = d * (k / 2) * 2 := by rw [mul_assoc, ← heq, ← hk]
      omega
    have hdk : 4 ∣ d * k := by rw [← hk]; omega
    exact (hko.coprime_two_left.pow_left 2).dvd_of_dvd_mul_right hdk
  have h8 : ¬ 8 ∣ d := by
    intro he
    have := Nat.mod_eq_zero_of_dvd (he.trans hd)
    omega
  have hdp : d ∣ p - 1 := by
    have he := (ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.pow_totient hpo.coprime_two_left)
    rw [← Nat.totient_prime hp]
    exact orderOf_dvd_of_pow_eq_one (by simpa using he)
  have hdc : d ∣ c - 1 := by
    have ht := Nat.dvd_sub hd (dvd_mul_of_dvd_left hdp c)
    have hmul : p * c = (p - 1) * c + c := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left c hp.pos)]
    rwa [show p * c - 1 - (p - 1) * c = c - 1 by omega] at ht
  exact ⟨h4, h8, hdp, hdc⟩

/-- Away from Korselt, one prime has a proper order divisor of its predecessor. -/
def H1 : Prop := ∀ r : ℕ, r % 2 = 1 →
  Squarefree (4 + r ^ 2) → ¬ (4 + r ^ 2).Prime →
  (∀ p c : ℕ, p.Prime → 4 + r ^ 2 = p * c →
    let d := orderOf (2 : ZMod p)
    p % 4 = 1 ∧ 4 ∣ d ∧ ¬ 8 ∣ d ∧ d ∣ p - 1 ∧ d ∣ c - 1) →
  (∃ p : ℕ, p.Prime ∧ p ∣ 4 + r ^ 2 ∧ ¬ (p - 1 ∣ 4 + r ^ 2 - 1)) → False

/-- In the Korselt case every prime has residue five and its cofactor exceeds the root. -/
def H2 : Prop := ∀ r : ℕ, r % 2 = 1 →
  Squarefree (4 + r ^ 2) → ¬ (4 + r ^ 2).Prime →
  (∀ p c : ℕ, p.Prime → 4 + r ^ 2 = p * c →
    p % 8 = 5 ∧ p - 1 ∣ 4 + r ^ 2 - 1 ∧ r < c) → False

theorem main : H1 → H2 → OMA.R_mo_239499_R3.H1 := by
  intro nonKorselt korselt r hr
  dsimp only
  intro hsq hcomp
  have hn := residue hr
  by_cases hk : ∀ p : ℕ, p.Prime → p ∣ 4 + r ^ 2 → p - 1 ∣ 4 + r ^ 2 - 1
  · exfalso
    apply korselt r hr hsq hcomp
    intro p c hp he
    have hf : p ∣ 4 + r ^ 2 := ⟨c, he⟩
    have hd := hk p hp hf
    have hp4 := OMA.R_mo_239499_R3.factorModFour hr hp hf
    have hp5 : p % 8 = 5 := by
      by_contra h
      have h8 : 8 ∣ p - 1 := by omega
      have := Nat.mod_eq_zero_of_dvd (h8.trans hd)
      omega
    have hc : 1 < c := by
      by_contra h
      have : c = 0 ∨ c = 1 := by omega
      rcases this with h0 | h1
      · rw [h0, mul_zero] at he
        omega
      · rw [h1, mul_one] at he
        exact hcomp (he.symm ▸ hp)
    have hshape : 4 + r ^ 2 = c * 1 * p := by rw [mul_one, mul_comm c p, ← he]
    have hlt := OMA.R_mo_239499_R3.tripleRootBound
      (by simpa using hc : 1 < c * 1) hp.one_lt hshape hd
    exact ⟨hp5, hd, by simpa using hlt⟩
  · by_contra h
    push Not at hk
    refine nonKorselt r hr hsq hcomp ?_ hk
    intro p c hp he
    have hp4 := OMA.R_mo_239499_R3.factorModFour hr hp (show p ∣ 4 + r ^ 2 from ⟨c, he⟩)
    have hs : (2 : ZMod p) ^ ((c - 1) / 2) * (2 : ZMod p) ^ (p / 2) = -1 := by
      by_contra bad
      exact h ⟨p, c, hp, he, bad⟩
    exact ⟨hp4, order_data hp hp4 (by rw [← he]; exact hn) hs⟩

end OMA.R_mo_239499_R3_H1_R1
