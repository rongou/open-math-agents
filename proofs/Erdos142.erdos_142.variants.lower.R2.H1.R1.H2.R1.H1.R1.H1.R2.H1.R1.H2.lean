import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1
abbrev Z (n : ℕ) : Type := ZMod n

namespace W
open Finset

variable {p : ℕ} [NeZero p]

lemma ee (a : Z p) :
    Complex.exp (2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (p : ℂ)) =
      (ZMod.stdAddChar a : ℂ) := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma sn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma pa (u : Z p → ℝ) :
    ∑ ξ : Z p, ‖∑ t : Z p, (u t : ℂ) * ZMod.stdAddChar (t * ξ)‖ ^ 2 =
      (p : ℝ) * ∑ t : Z p, (u t) ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [sn]
  push_cast
  simp_rw [map_sum, map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj,
    sum_mul_sum]
  have ke : ∀ x i j : Z p, (u i : ℂ) * ZMod.stdAddChar (i * x) *
      ((u j : ℂ) * ZMod.stdAddChar (-(j * x))) =
      (u i : ℂ) * (u j : ℂ) * ZMod.stdAddChar (x * (i - j)) := by
    intro x i j
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [ke]
  rw [sum_comm]
  refine (sum_congr rfl fun i _ => (sum_comm)).trans ?_
  have h2 : ∀ i y : Z p, ∑ x : Z p, (u i : ℂ) * (u y : ℂ) * ZMod.stdAddChar (x * (i - y))
      = if i = y then (u i : ℂ) * (u y : ℂ) * p else 0 := by
    intro i y
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
    by_cases h : i = y <;> simp [h, sub_eq_zero]
  simp_rw [h2, sum_ite_eq, mem_univ, if_true, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

noncomputable def G (g : Z p → ℝ) (ξ : Z p) : ℂ :=
  ∑ x : Z p, (g x : ℂ) * ZMod.stdAddChar (x * ξ)

noncomputable def co (g : Z p → ℝ) (t : Z p) : ℝ := ∑ y : Z p, g y * g (y + t)

noncomputable def U2 (g : Z p → ℝ) : ℝ :=
  ∑ x : Z p, ∑ h₁ : Z p, ∑ h₂ : Z p, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂)

lemma sg (g : Z p → ℝ) (ξ : Z p) :
    ((‖G g ξ‖ ^ 2 : ℝ) : ℂ) = ∑ t : Z p, (co g t : ℂ) * ZMod.stdAddChar (t * ξ) := by
  rw [sn, G, map_sum, sum_mul_sum]
  simp_rw [map_mul, Complex.conj_ofReal, ← AddChar.map_neg_eq_conj]
  rw [sum_comm]
  have hy : ∀ y : Z p, ∑ x : Z p, (g x : ℂ) * ZMod.stdAddChar (x * ξ) *
      ((g y : ℂ) * ZMod.stdAddChar (-(y * ξ))) =
      ∑ t : Z p, (g y : ℂ) * (g (y + t) : ℂ) * ZMod.stdAddChar (t * ξ) := by
    intro y
    rw [← Equiv.sum_comp (Equiv.addLeft y)]
    refine sum_congr rfl fun t _ => ?_
    simp only [Equiv.coe_addLeft]
    rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    rw [show (y + t) * ξ + -(y * ξ) = t * ξ by ring]
    ring
  simp_rw [hy]
  rw [sum_comm]
  simp_rw [co, Complex.ofReal_sum, Complex.ofReal_mul, sum_mul]

lemma sc (g : Z p → ℝ) : ∑ t : Z p, co g t ^ 2 = U2 g := by
  simp_rw [U2, co, sq, sum_mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.addLeft i)]
  refine sum_congr rfl fun h _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [add_right_comm i t h]
  ring

lemma ke (g : Z p → ℝ) (hg : ∀ x, |g x| ≤ 1) : ∃ q0 : Z p, U2 g ≤ (p : ℝ) * ‖G g q0‖ ^ 2 := by
  obtain ⟨q0, -, qa⟩ := exists_max_image univ (fun ξ => ‖G g ξ‖ ^ 2)
    univ_nonempty
  refine ⟨q0, ?_⟩
  have h4 : ∑ ξ : Z p, (‖G g ξ‖ ^ 2) ^ 2 = p * U2 g := by
    rw [← sc, ← pa]
    refine sum_congr rfl fun ξ _ => ?_
    rw [← sg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have qb : ∑ x : Z p, g x ^ 2 ≤ p := by
    simpa [ZMod.card] using sum_le_sum fun x (_ : x ∈ univ) =>
      show g x ^ 2 ≤ 1 by nlinarith [abs_le.1 (hg x)]
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  have hM : 0 ≤ ‖G g q0‖ ^ 2 := by positivity
  have qc : ∑ ξ : Z p, (‖G g ξ‖ ^ 2) ^ 2 ≤ ‖G g q0‖ ^ 2 * ∑ ξ : Z p, ‖G g ξ‖ ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun ξ _ => by nlinarith [qa ξ (mem_univ _), sq_nonneg ‖G g ξ‖]
  rw [h4] at qc
  simp only [G, pa] at qc hM ⊢
  nlinarith [mul_le_mul_of_nonneg_left qb hM]

end W

open Finset

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R1_H1_R1_H1_R2_H1_R1.H2 := by
  intro p _ f hf
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hb : ∀ h x : Z p, |f x * f (x + h)| ≤ 1 := fun h x =>
    (abs_mul _ _).trans_le (mul_le_one₀ (hf x) (abs_nonneg _) (hf _))
  choose ξ hξ using fun h => W.ke (fun x => f x * f (x + h)) (hb h)
  refine ⟨ξ, ?_⟩
  simp_rw [W.ee]
  calc _ = ∑ h₃ : Z p, W.U2 (fun x => f x * f (x + h₃)) := by
        simp only [W.U2]
        refine (sum_congr rfl fun x _ =>
          (sum_congr rfl fun h1 _ => sum_comm).trans sum_comm).trans ?_
        rw [sum_comm]
        refine sum_congr rfl fun h3 _ => sum_congr rfl fun x _ =>
          sum_congr rfl fun h1 _ => sum_congr rfl fun h2 _ => ?_
        ring
    _ ≤ ∑ h : Z p, (p : ℝ) * ‖W.G (fun x => f x * f (x + h)) (ξ h)‖ ^ 2 :=
        sum_le_sum fun h _ => hξ h
    _ = _ := by rw [← mul_sum]; rfl
