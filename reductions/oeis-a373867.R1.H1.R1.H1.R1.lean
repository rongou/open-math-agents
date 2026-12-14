import OMAReductions.R_oeis_a373867_R1_H1_R1
import Mathlib

namespace OMA.R_oeis_a373867_R1_H1_R1_H1_R1

-- Source: https://github.com/m66se/mathematical/issues/8#issuecomment-7506857657

private theorem not_isSquare_add_pow_of_dvd_of_not_isSquare {p : ℕ} [hp : Fact p.Prime]
    {x y : ℕ} (hx_odd : x % 2 = 1) (hy_pos : 0 < y)
    (hpx : p ∣ x) (hnr : ¬ IsSquare (y : ZMod p)) :
    ¬ IsSquare (x ^ y + y ^ x) := by
  rintro ⟨s, hs⟩
  have hcast : ((x ^ y + y ^ x : ℕ) : ZMod p) = (s : ZMod p) * (s : ZMod p) := by
    simpa [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hs
  have hx0 : (x : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff x p).mpr hpx
  have hy_ne : (y : ZMod p) ≠ 0 := by
    intro h0
    apply hnr
    exact ⟨0, by simp [h0]⟩
  obtain ⟨m, hm⟩ : ∃ m, x = 2 * m + 1 := ⟨x / 2, by omega⟩
  have hpow_y : ((y ^ x : ℕ) : ZMod p) = (y : ZMod p) * ((y : ZMod p) ^ m) ^ 2 := by
    push_cast
    rw [hm, pow_succ, pow_mul]
    ring
  have heq : (s : ZMod p) ^ 2 = (y : ZMod p) * ((y : ZMod p) ^ m) ^ 2 := by
    rw [sq, ← hcast]
    push_cast
    rw [hx0, zero_pow hy_pos.ne', zero_add]
    exact_mod_cast hpow_y
  have hm_ne : (y : ZMod p) ^ m ≠ 0 := pow_ne_zero m hy_ne
  apply hnr
  refine ⟨(s : ZMod p) / (y : ZMod p) ^ m, ?_⟩
  field_simp [hm_ne]
  linear_combination -heq

/-- Specialization to the exact `H1` valuation hypothesis: if `2 ∣ s.factorization 2`
and `u = ordCompl[2] s`, then `a ^ 2 = u` implies `IsSquare s`. -/
private theorem not_sq_oddPart_of_not_isSquare {s a : ℕ}
    (h2 : 2 ∣ s.factorization 2) (hns : ¬ IsSquare s) :
    a ^ 2 ≠ ordCompl[2] s := by
  intro ha
  apply hns
  obtain ⟨k, hk⟩ := h2
  have hord : 2 ^ s.factorization 2 * ordCompl[2] s = s := Nat.ordProj_mul_ordCompl_eq_self s 2
  refine ⟨2 ^ k * a, ?_⟩
  symm
  calc 2 ^ k * a * (2 ^ k * a)
      = (2 ^ k) ^ 2 * a ^ 2 := by ring
    _ = 2 ^ (2 * k) * a ^ 2 := by rw [← pow_mul, mul_comm k 2]
    _ = 2 ^ s.factorization 2 * ordCompl[2] s := by rw [← hk, ha]
    _ = s := hord

/-- Unconditional exclusion for `oeis-a373867.R1.H1.R1.H1` whenever an odd prime `p ∣ x`
and `y` is a quadratic non-residue mod `p` (e.g. `p = 3, y % 3 = 2` or `p = 5, y % 5 ∈ {2, 3}`). -/
private theorem h1_of_dvd_x_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {x y : ℕ} (hx_odd : x % 2 = 1) (hy_pos : 0 < y)
    (hpx : p ∣ x) (hnr : ¬ IsSquare (y : ZMod p))
    (h2 : 2 ∣ (x ^ y + y ^ x).factorization 2) (a : ℕ) :
    a ^ 2 ≠ ordCompl[2] (x ^ y + y ^ x) :=
  not_sq_oddPart_of_not_isSquare h2
    (not_isSquare_add_pow_of_dvd_of_not_isSquare hx_odd hy_pos hpx hnr)

/-- Symmetric exclusion whenever an odd prime `p ∣ y` and `x` is a quadratic non-residue mod `p`. -/
private theorem h1_of_dvd_y_of_not_isSquare {p : ℕ} [Fact p.Prime]
    {x y : ℕ} (hy_odd : y % 2 = 1) (hx_pos : 0 < x)
    (hpy : p ∣ y) (hnr : ¬ IsSquare (x : ZMod p))
    (h2 : 2 ∣ (x ^ y + y ^ x).factorization 2) (a : ℕ) :
    a ^ 2 ≠ ordCompl[2] (x ^ y + y ^ x) := by
  rw [add_comm] at h2 ⊢
  exact h1_of_dvd_x_of_not_isSquare hy_odd hx_pos hpy hnr h2 a

/-- Every prime dividing one base sees the other as a square. -/
private def CrossResidues (x y : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime →
    (p ∣ x → IsSquare (y : ZMod p)) ∧ (p ∣ y → IsSquare (x : ZMod p))

/-- Coprime pairs surviving both families of prime tests. -/
def H1 : Prop :=
  ∀ x y : ℕ, 1 < x → x < y → x % 2 = 1 → y % 2 = 1 → x % 4 ≠ y % 4 →
    x.Coprime y → CrossResidues x y →
    let s := x ^ y + y ^ x
    let u := ordCompl[2] s
    2 ∣ s.factorization 2 → (u % 24 = 1 ∨ u % 24 = 9) →
    ∀ a : ℕ, a ^ 2 ≠ u

/-- Pairs with a common prime factor surviving both families of prime tests. -/
def H2 : Prop :=
  ∀ x y : ℕ, 1 < x → x < y → x % 2 = 1 → y % 2 = 1 → x % 4 ≠ y % 4 →
    ¬ x.Coprime y → CrossResidues x y →
    let s := x ^ y + y ^ x
    let u := ordCompl[2] s
    2 ∣ s.factorization 2 → (u % 24 = 1 ∨ u % 24 = 9) →
    ∀ a : ℕ, a ^ 2 ≠ u

theorem main : H1 → H2 → OMA.R_oeis_a373867_R1_H1_R1.H1 := by
  intro cop shared x y hx hxy ox oy h4
  dsimp only
  intro h2 hu a ha
  have cross : CrossResidues x y := by
    intro p hp
    letI : Fact p.Prime := ⟨hp⟩
    constructor
    · intro hpx
      by_contra hnr
      exact h1_of_dvd_x_of_not_isSquare ox (by omega : 0 < y) hpx hnr h2 a ha
    · intro hpy
      by_contra hnr
      exact h1_of_dvd_y_of_not_isSquare oy (by omega : 0 < x) hpy hnr h2 a ha
  by_cases hc : x.Coprime y
  · exact cop x y hx hxy ox oy h4 hc cross h2 hu a ha
  · exact shared x y hx hxy ox oy h4 hc cross h2 hu a ha

end OMA.R_oeis_a373867_R1_H1_R1_H1_R1
