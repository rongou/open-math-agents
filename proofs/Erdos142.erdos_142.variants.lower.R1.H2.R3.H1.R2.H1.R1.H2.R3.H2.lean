import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3
import Mathlib

/-!
# The `U^5` cube sum is controlled by one Fourier coefficient of each third derivative (step `H2`)

For `G = g3 h₁ h₂ h₃` (bounded by one) the inner sum over `h₄, h₅, x` is the `U^2` sum of `G`,
`∑_u (∑_y G(y) G(y+u))^2 = (1/p) ∑_ξ |Ĝ(ξ)|^4` (`fourth_moment`). With `ξ*` a largest coefficient,
`∑_ξ |Ĝ(ξ)|^4 ≤ |Ĝ(ξ*)|^2 ∑_ξ |Ĝ(ξ)|^2 = |Ĝ(ξ*)|^2 p ∑_y G(y)^2 ≤ |Ĝ(ξ*)|^2 p^2` (`parseval`). So the `U^2` sum is
at most `p |Ĝ(ξ*)|^2`; take `ξ h₁ h₂ h₃ = ξ*` and sum over `h₁, h₂, h₃`.

The Fourier lemmas up to `fourth_moment` are the ones of my merged proof of
`Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2`.
-/

namespace E142U5Parseval

open Finset

section General

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

end General

section Char

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = ZMod.stdAddChar t := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(ZMod.stdAddChar t : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (ZMod.isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (ZMod.stdAddChar (x * t) : ℂ) :=
    Finset.sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((Finset.univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [Finset.card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * ZMod.stdAddChar (u * ξ) *
        ((d v : ℂ) * ZMod.stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun ξ _ => ?_)
    have h3 : (ZMod.stdAddChar (u * ξ) : ℂ) * ZMod.stdAddChar (-(v * ξ))
        = ZMod.stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [Finset.sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (Finset.mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * ZMod.stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
  rw [normSq_expand, Finset.mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)) *
        ((a y : ℂ) * ZMod.stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ) := by
    intro y
    rw [Finset.sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (ZMod.stdAddChar ((y + u) * ξ) : ℂ) * ZMod.stdAddChar (-(y * ξ))
        = ZMod.stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, Finset.sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

lemma fourth_moment (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 := by
  have key : ∀ ξ : ZMod p,
      (((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * ZMod.stdAddChar (u * ξ)) *
        (∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ))) := by
    intro ξ
    have h1 := normSq_fourier a ξ
    have h2 : (starRingEnd ℂ)
          ((‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
        = ∑ v : ZMod p, ((∑ y : ZMod p, a y * a (y + v) : ℝ) : ℂ)
          * ZMod.stdAddChar (-(v * ξ)) := by
      rw [h1, map_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    rw [Complex.conj_ofReal] at h2
    rw [← h1, ← h2]
    push_cast
    ring
  have h : ((∑ ξ : ZMod p,
        (‖∑ x : ZMod p, (a x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2) ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, a y * a (y + u)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [key]
    rw [plancherel]
    push_cast
    congr 1
    refine Finset.sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

/-- The `U^2` sum of a bounded function is at most `p` times its largest squared Fourier coefficient. -/
lemma u2_le (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    ∃ ξ : ZMod p, ∑ u : ZMod p, ∑ h : ZMod p, ∑ x : ZMod p,
        (G x * G (x + u)) * (G (x + h) * G (x + h + u)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ZMod p → ℝ, ∀ ξ, Φ ξ =
      ‖∑ x : ZMod p, (G x : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have hΦ0 : ∀ ξ, 0 ≤ Φ ξ := fun ξ => by
    rw [hΦ]
    positivity
  obtain ⟨ξ, -, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p)) Φ
    Finset.univ_nonempty
  refine ⟨ξ, ?_⟩
  rw [← hΦ]
  have h4 := fourth_moment G
  have h2 := parseval G
  simp only [← hΦ] at h4 h2
  have hsq : ∑ y : ZMod p, G y ^ 2 ≤ (p : ℝ) := by
    calc ∑ y : ZMod p, G y ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h := abs_le.mp (hG y)
          nlinarith [h.1, h.2]
      _ = (p : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  have hb : ∑ η : ZMod p, (Φ η) ^ 2 ≤ Φ ξ * ∑ η : ZMod p, Φ η := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hmax η (Finset.mem_univ _)) (hΦ0 η)
  have hU : ∑ u : ZMod p, ∑ h : ZMod p, ∑ x : ZMod p,
      (G x * G (x + u)) * (G (x + h) * G (x + h + u)) =
      ∑ u : ZMod p, (∑ y : ZMod p, G y * G (y + u)) ^ 2 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [sq, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    exact Equiv.sum_comp (Equiv.addLeft y) (fun z => G y * G (y + u) * (G z * G (z + u)))
  rw [hU]
  have h5 : (p : ℝ) * ∑ u : ZMod p, (∑ y : ZMod p, G y * G (y + u)) ^ 2 ≤
      (p : ℝ) * ((p : ℝ) * Φ ξ) := by
    rw [← h4]
    calc ∑ η : ZMod p, (Φ η) ^ 2 ≤ Φ ξ * ∑ η : ZMod p, Φ η := hb
      _ = Φ ξ * ((p : ℝ) * ∑ y : ZMod p, G y ^ 2) := by rw [h2]
      _ ≤ Φ ξ * ((p : ℝ) * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hp.le) (hΦ0 ξ)
      _ = (p : ℝ) * ((p : ℝ) * Φ ξ) := by ring
  exact le_of_mul_le_mul_left h5 hp

end Char

theorem h2_main :
  ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ), (∀ x, |f x| ≤ 1) →
    let g1 : ZMod p → ZMod p → ℝ := fun h₁ x => f x * f (x + h₁)
    let g2 : ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ x => g1 h₁ x * g1 h₁ (x + h₂)
    let g3 : ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ x => g2 h₁ h₂ x * g2 h₁ h₂ (x + h₃)
    let g4 : ZMod p → ZMod p → ZMod p → ZMod p → ZMod p → ℝ := fun h₁ h₂ h₃ h₄ x => g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + h₄)
    ∃ ξ : ZMod p → ZMod p → ZMod p → ZMod p,
      ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p, ∑ h₄ : ZMod p, ∑ h₅ : ZMod p, ∑ x : ZMod p,
        g4 h₁ h₂ h₃ h₄ x * g4 h₁ h₂ h₃ h₄ (x + h₅) ≤
      (p : ℝ) * ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂ h₃).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro p _ f hf g1 g2 g3 g4
  have hg1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => abs_mul_le_one' (hf _) (hf _)
  have hg2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x => abs_mul_le_one' (hg1 _ _) (hg1 _ _)
  have hg3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun h₁ h₂ h₃ x =>
    abs_mul_le_one' (hg2 _ _ _) (hg2 _ _ _)
  have key : ∀ h₁ h₂ h₃ : ZMod p, ∃ ξ : ZMod p,
      ∑ u : ZMod p, ∑ h : ZMod p, ∑ x : ZMod p,
        (g3 h₁ h₂ h₃ x * g3 h₁ h₂ h₃ (x + u)) * (g3 h₁ h₂ h₃ (x + h) * g3 h₁ h₂ h₃ (x + h + u)) ≤
      (p : ℝ) * ‖∑ x : ZMod p, ((g3 h₁ h₂ h₃ x : ℝ) : ℂ) * ZMod.stdAddChar (x * ξ)‖ ^ 2 :=
    fun h₁ h₂ h₃ => u2_le (g3 h₁ h₂ h₃) (hg3 h₁ h₂ h₃)
  choose ξ hξ using key
  refine ⟨ξ, ?_⟩
  simp_rw [exp_eq_stdAddChar]
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₃ _ => ?_
  exact hξ h₁ h₂ h₃

end E142U5Parseval

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1_H2_R3.H2 :=
  E142U5Parseval.h2_main
