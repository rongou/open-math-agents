import OMAStatements.S_arxiv_2207_02509
import Mathlib

/-!
# Three square classes for reflecting congruent primes

The three nonidentity classes of the two-descent quotient have rational
charts with positive abscissa on the congruent-number curve. A point on the
reflecting chart gives the required squares directly. Points on both other
charts can be combined by a secant to give a point on the reflecting chart.

The open input is the parity balance between the two other charts.
-/

namespace OMA.R_arxiv_2207_02509_R1

open OMA.S_arxiv_2207_02509

private def covering (p a b c : ℚ) : Prop :=
  ∃ x u v w : ℚ, p < x ∧ x + p = a * u ^ 2 ∧ x = b * v ^ 2 ∧ x - p = c * w ^ 2

private abbrev reflectingCover (p : ℕ) : Prop := covering p p 1 p
private abbrev firstCover (p : ℕ) : Prop := covering p p p 1
private abbrev secondCover (p : ℕ) : Prop := covering p 1 p p

private theorem from_reflectingCover {p : ℕ} (hp : 0 < (p : ℚ)) (h : reflectingCover p) :
    IsReflectingCongruent p := by
  obtain ⟨x, u, v, w, hx, hplus, hcenter, hminus⟩ := h
  simp only [one_mul] at hcenter
  have hv : v ≠ 0 := by
    intro hz
    simp [hz] at hcenter
    linarith
  have hA : ((p : ℚ) * u / v) ^ 2 = p + ((p : ℚ) / v) ^ 2 := by
    field_simp [hv]
    linear_combination -hplus + hcenter
  have hB : ((p : ℚ) * w / v) ^ 2 = p - ((p : ℚ) / v) ^ 2 := by
    field_simp [hv]
    linear_combination -hminus + hcenter
  have hne : (p : ℚ) / v ≠ 0 := div_ne_zero (ne_of_gt hp) hv
  refine ⟨(p : ℚ) * u / v, (p : ℚ) * w / v, (p : ℚ) / v, hne, ?_, ?_, ?_⟩
  · intro hsame
    nlinarith [sq_pos_of_ne_zero hne]
  · linarith
  · linarith

private theorem transfer_square {a b d y : ℚ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a * b ^ 2 * d = y ^ 2) : d = a * (y / (a * b)) ^ 2 := by
  field_simp [ha, hb]
  linear_combination h

private theorem combine_covers
    (secant : ∀ p x₁ y₁ x₂ y₂ : ℚ, x₁ ≠ x₂ →
      y₁ ^ 2 = x₁ * (x₁ + p) * (x₁ - p) → y₂ ^ 2 = x₂ * (x₂ + p) * (x₂ - p) →
        let m := (y₂ - y₁) / (x₂ - x₁)
        let x₃ := m ^ 2 - x₁ - x₂
        ∀ e : ℚ, e * (e + p) * (e - p) = 0 →
          (x₁ - e) * (x₂ - e) * (x₃ - e) = (y₁ + m * (e - x₁)) ^ 2)
    {p : ℕ} (hp : p.Prime)
    (h₁ : firstCover p) (h₂ : secondCover p) : reflectingCover p := by
  have hp0 : 0 < (p : ℚ) := by exact_mod_cast hp.pos
  have hpne : (p : ℚ) ≠ 0 := ne_of_gt hp0
  have hpsq : ¬ IsSquare (p : ℚ) :=
    fun h ↦ (Nat.prime_iff.mp hp).not_isSquare (Rat.isSquare_natCast_iff.mp h)
  obtain ⟨x₁, u₁, v₁, w₁, hx₁, h₁plus, h₁center, h₁minus⟩ := h₁
  obtain ⟨x₂, u₂, v₂, w₂, hx₂, h₂plus, h₂center, h₂minus⟩ := h₂
  simp only [one_mul] at h₁minus h₂plus
  have hu₁ : u₁ ≠ 0 := by intro h; simp [h] at h₁plus; linarith
  have hu₂ : u₂ ≠ 0 := by intro h; simp [h] at h₂plus; linarith
  have hv₁ : v₁ ≠ 0 := by intro h; simp [h] at h₁center; linarith
  have hv₂ : v₂ ≠ 0 := by intro h; simp [h] at h₂center; linarith
  have hw₁ : w₁ ≠ 0 := by intro h; simp [h] at h₁minus; linarith
  have hw₂ : w₂ ≠ 0 := by intro h; simp [h] at h₂minus; linarith
  have hne : x₁ ≠ x₂ := by
    intro heq
    apply hpsq
    refine ⟨u₂ / u₁, ?_⟩
    field_simp [hu₁]
    linarith
  let y₁ : ℚ := (p : ℚ) * u₁ * v₁ * w₁
  let y₂ : ℚ := (p : ℚ) * u₂ * v₂ * w₂
  have hy₁ : y₁ ^ 2 = x₁ * (x₁ + p) * (x₁ - p) := by
    rw [h₁plus, h₁minus, h₁center]
    dsimp [y₁]
    ring
  have hy₂ : y₂ ^ 2 = x₂ * (x₂ + p) * (x₂ - p) := by
    rw [h₂plus, h₂minus, h₂center]
    dsimp [y₂]
    ring
  let m := (y₂ - y₁) / (x₂ - x₁)
  let x₃ := m ^ 2 - x₁ - x₂
  let line (e : ℚ) := y₁ + m * (e - x₁)
  have hcenter : x₃ = (line 0 / ((p : ℚ) * v₁ * v₂)) ^ 2 := by
    have h := secant (p : ℚ) x₁ y₁ x₂ y₂ hne hy₁ hy₂ 0 (by ring)
    change (x₁ - 0) * (x₂ - 0) * (x₃ - 0) = (line 0) ^ 2 at h
    rw [sub_zero, sub_zero, sub_zero, h₁center, h₂center] at h
    have hc : 1 * ((p : ℚ) * v₁ * v₂) ^ 2 * x₃ = (line 0) ^ 2 := by
      linear_combination h
    simpa only [one_mul] using
      transfer_square one_ne_zero (mul_ne_zero (mul_ne_zero hpne hv₁) hv₂) hc
  have hplus : x₃ + p = (p : ℚ) * (line (-(p : ℚ)) / ((p : ℚ) * (u₁ * u₂))) ^ 2 := by
    have h := secant (p : ℚ) x₁ y₁ x₂ y₂ hne hy₁ hy₂ (-(p : ℚ)) (by ring)
    change (x₁ - -(p : ℚ)) * (x₂ - -(p : ℚ)) * (x₃ - -(p : ℚ)) = (line (-p)) ^ 2 at h
    rw [sub_neg_eq_add, sub_neg_eq_add, sub_neg_eq_add, h₁plus, h₂plus] at h
    apply transfer_square hpne (mul_ne_zero hu₁ hu₂)
    linear_combination h
  have hminus : x₃ - p = (p : ℚ) * (line p / ((p : ℚ) * (w₁ * w₂))) ^ 2 := by
    have h := secant (p : ℚ) x₁ y₁ x₂ y₂ hne hy₁ hy₂ (p : ℚ) (by ring)
    change (x₁ - p) * (x₂ - p) * (x₃ - p) = (line p) ^ 2 at h
    rw [h₁minus, h₂minus] at h
    apply transfer_square hpne (mul_ne_zero hw₁ hw₂)
    linear_combination h
  have hgt : (p : ℚ) < x₃ := by
    have hge : (p : ℚ) ≤ x₃ := sub_nonneg.mp
      (hminus ▸ mul_nonneg hp0.le (sq_nonneg _))
    apply lt_of_le_of_ne hge
    intro heq
    exact hpsq ⟨_, by simpa [pow_two, heq] using hcenter⟩
  exact ⟨x₃, _, _, _, hgt, hplus, by simpa only [one_mul] using hcenter, hminus⟩

/-- The product formula at a root of the cubic for a secant through two rational points. -/
def H1 : Prop :=
  ∀ p x₁ y₁ x₂ y₂ : ℚ, x₁ ≠ x₂ →
    y₁ ^ 2 = x₁ * (x₁ + p) * (x₁ - p) → y₂ ^ 2 = x₂ * (x₂ + p) * (x₂ - p) →
      let m := (y₂ - y₁) / (x₂ - x₁)
      let x₃ := m ^ 2 - x₁ - x₂
      ∀ e : ℚ, e * (e + p) * (e - p) = 0 →
        (x₁ - e) * (x₂ - e) * (x₃ - e) = (y₁ + m * (e - x₁)) ^ 2

/-- A congruent prime in this residue class realizes one of the nonidentity descent classes. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 1 → IsCongruent p →
    reflectingCover p ∨ firstCover p ∨ secondCover p

/-- The two non-reflecting charts have rational points together. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 1 → (firstCover p ↔ secondCover p)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2207_02509.main := by
  intro secant nonidentity balanced p hp hmod hcong
  apply from_reflectingCover (by exact_mod_cast hp.pos)
  rcases nonidentity p hp hmod hcong with hrefl | h₁ | h₂
  · exact hrefl
  · exact combine_covers secant hp h₁ ((balanced p hp hmod).mp h₁)
  · exact combine_covers secant hp ((balanced p hp hmod).mpr h₂) h₂

end OMA.R_arxiv_2207_02509_R1
