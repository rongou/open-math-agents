import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R1_H1_R3_H3_R1
import Mathlib
open Finset ZMod Complex
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R2.H1.R2.H3.R1.H1.R3.H3.R1.H1, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R1.H2.R2.H1.R1.H1.R1.H1.R3.H3.R1.H1 has the same statement.

/-!
# Step: the additive energy of a graph is `p^2` plus at most `p` times a squared Fourier coefficient

For a prime `p` and any map `ξ : ZMod p → ZMod p` let `E` be the number of quadruples `(a, b, c, d)` with
`a + b = c + d` and `ξ a + ξ b = ξ c + ξ d`, and `Ĝ(r, s) = ∑_h e((r h + s ξ h) / p)`. Then there is a frequency
`(r₀, s₀)` with `s₀ ≠ 0` and `E - p^2 ≤ p |Ĝ(r₀, s₀)|^2` (`energy_fourier`).

Proof. Orthogonality of characters on `ZMod p × ZMod p` (`double_orth`) gives `∑_{r,s} |Ĝ(r,s)|^2 = p^3` and
`∑_{r,s} |Ĝ(r,s)|^4 = p^2 E` (`sum_Fc`, `sum_Fc_sq`). The frequencies with `s = 0` contribute exactly `p^4` to the
fourth moment (`Fc_zero`). With `M` the largest `|Ĝ(r,s)|^2` over `s ≠ 0`,
`p^2 E - p^4 = ∑_{s ≠ 0} |Ĝ|^4 ≤ M ∑ |Ĝ|^2 = M p^3`.
-/

namespace E142EF

open Finset

section Char

variable {p : ℕ} [Fact p.Prime]

/- `exp_eq_stdAddChar`, `norm_char`, `conj_char`, `sum_char` are copied unchanged from this fleet's own file
`lanes/e142-fresh-a/final_R3H1R1H2R1_H2.lean` (merged upstream as pull request #51368). -/

lemma exp_eq_stdAddChar (t : ZMod p) :
    exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = stdAddChar t := by
  rw [stdAddChar_apply, toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(stdAddChar t : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (stdAddChar t : ℂ) = stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (ZMod.stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (stdAddChar (x * t) : ℂ) :=
    sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

/-- Orthogonality on `ZMod p × ZMod p`: the squared character sums of a family of points `(u i, v i)`, summed
over all frequencies `(r, s)`, count the coincidences of the points. -/
lemma double_orth {ι : Type*} [Fintype ι] [DecidableEq ι] (u v : ι → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, ‖∑ i : ι, (stdAddChar (r * u i + s * v i) : ℂ)‖ ^ 2
      = (p : ℝ) ^ 2 *
        (((univ : Finset (ι × ι)).filter
          (fun q => u q.1 = u q.2 ∧ v q.1 = v q.2)).card : ℝ) := by
  have key : ∀ r s : ZMod p,
      ((‖∑ i : ι, (stdAddChar (r * u i + s * v i) : ℂ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ i : ι, ∑ j : ι, (stdAddChar ((u i - u j) * r) : ℂ) *
          stdAddChar ((v i - v j) * s) := by
    intro r s
    rw [ofReal_pow, ← mul_conj', map_sum, sum_mul_sum]
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
    rw [conj_char, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  have key' : ∀ r s : ZMod p,
      ((‖∑ i : ι, (stdAddChar (r * u i + s * v i) : ℂ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ q : ι × ι, (stdAddChar ((u q.1 - u q.2) * r) : ℂ) *
          stdAddChar ((v q.1 - v q.2) * s) := fun r s =>
    (key r s).trans (Fintype.sum_prod_type' (fun i j : ι =>
      (stdAddChar ((u i - u j) * r) : ℂ) * stdAddChar ((v i - v j) * s))).symm
  have step : ∀ q : ι × ι,
      ∑ r : ZMod p, ∑ s : ZMod p, (stdAddChar ((u q.1 - u q.2) * r) : ℂ) *
          stdAddChar ((v q.1 - v q.2) * s)
        = if u q.1 = u q.2 ∧ v q.1 = v q.2 then (p : ℂ) ^ 2 else 0 := by
    intro q
    refine (sum_mul_sum _ _ _ _).symm.trans ?_
    rw [sum_char, sum_char]
    by_cases h1 : u q.1 = u q.2 <;> by_cases h2 : v q.1 = v q.2 <;>
      simp [h1, h2, sub_eq_zero, sq]
  have h : ((∑ r : ZMod p, ∑ s : ZMod p,
        ‖∑ i : ι, (stdAddChar (r * u i + s * v i) : ℂ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) ^ 2 * (((univ : Finset (ι × ι)).filter
          (fun q => u q.1 = u q.2 ∧ v q.1 = v q.2)).card : ℝ) : ℝ) : ℂ) := by
    rw [ofReal_sum]
    simp_rw [ofReal_sum, key']
    calc ∑ r : ZMod p, ∑ s : ZMod p, ∑ q : ι × ι, (stdAddChar ((u q.1 - u q.2) * r) : ℂ) *
            stdAddChar ((v q.1 - v q.2) * s)
        = ∑ r : ZMod p, ∑ q : ι × ι, ∑ s : ZMod p, (stdAddChar ((u q.1 - u q.2) * r) : ℂ) *
            stdAddChar ((v q.1 - v q.2) * s) :=
          sum_congr rfl (fun r _ => sum_comm)
      _ = ∑ q : ι × ι, ∑ r : ZMod p, ∑ s : ZMod p, (stdAddChar ((u q.1 - u q.2) * r) : ℂ) *
            stdAddChar ((v q.1 - v q.2) * s) := sum_comm
      _ = ∑ q : ι × ι, (if u q.1 = u q.2 ∧ v q.1 = v q.2 then (p : ℂ) ^ 2 else 0) :=
          sum_congr rfl (fun q _ => step q)
      _ = _ := by
          rw [← sum_filter, sum_const, nsmul_eq_mul]
          push_cast
          ring
  exact_mod_cast h

/-- The squared Fourier coefficient of the graph of `ξ` at the frequency `(r, s)`. -/
noncomputable def Fc (ξ : ZMod p → ZMod p) (r s : ZMod p) : ℝ :=
  ‖∑ h : ZMod p, (stdAddChar (r * h + s * ξ h) : ℂ)‖ ^ 2

lemma Fc_nonneg (ξ : ZMod p → ZMod p) (r s : ZMod p) : 0 ≤ Fc ξ r s := sq_nonneg _

/-- Parseval for the graph: `∑_{r, s} |Ĝ(r, s)|^2 = p^3`. -/
lemma sum_Fc (ξ : ZMod p → ZMod p) : ∑ r : ZMod p, ∑ s : ZMod p, Fc ξ r s = (p : ℝ) ^ 3 := by
  have h := double_orth (p := p) (fun h : ZMod p => h) ξ
  have hc : ((univ : Finset (ZMod p × ZMod p)).filter
      (fun q => q.1 = q.2 ∧ ξ q.1 = ξ q.2)).card = p := by
    have e : (univ : Finset (ZMod p × ZMod p)).filter (fun q => q.1 = q.2 ∧ ξ q.1 = ξ q.2)
        = (univ : Finset (ZMod p)).image (fun h => (h, h)) := by
      ext q
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨h1, -⟩
        exact ⟨q.1, Prod.ext rfl h1⟩
      · rintro ⟨h, rfl⟩
        exact ⟨rfl, rfl⟩
    rw [e, card_image_of_injective _ (fun a b hab => (Prod.ext_iff.1 hab).1),
      Finset.card_univ, ZMod.card]
  rw [hc] at h
  unfold Fc
  rw [h]
  ring

/-- The fourth moment counts additive quadruples: `∑_{r, s} |Ĝ(r, s)|^4 = p^2 E(G)`. -/
lemma sum_Fc_sq (ξ : ZMod p → ZMod p) :
    ∑ r : ZMod p, ∑ s : ZMod p, Fc ξ r s ^ 2 = (p : ℝ) ^ 2 *
      ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  have h := double_orth (p := p) (fun q : ZMod p × ZMod p => q.1 + q.2) (fun q => ξ q.1 + ξ q.2)
  have hsq : ∀ r s : ZMod p,
      ∑ q : ZMod p × ZMod p, (stdAddChar (r * (q.1 + q.2) + s * (ξ q.1 + ξ q.2)) : ℂ)
        = (∑ h : ZMod p, (stdAddChar (r * h + s * ξ h) : ℂ)) ^ 2 := by
    intro r s
    rw [sq, sum_mul_sum, Fintype.sum_prod_type]
    refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hc : ((univ : Finset ((ZMod p × ZMod p) × (ZMod p × ZMod p))).filter
        (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2 ∧ ξ q.1.1 + ξ q.1.2 = ξ q.2.1 + ξ q.2.2)).card
      = ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card := by
    refine card_equiv (Equiv.prodAssoc _ _ _) (fun q => ?_)
    simp only [mem_filter, mem_univ, true_and, Equiv.prodAssoc_apply]
  rw [hc] at h
  rw [← h]
  refine sum_congr rfl (fun r _ => sum_congr rfl (fun s _ => ?_))
  unfold Fc
  rw [hsq, norm_pow]

lemma Fc_zero (ξ : ZMod p → ZMod p) (r : ZMod p) :
    Fc ξ r 0 = if r = 0 then (p : ℝ) ^ 2 else 0 := by
  unfold Fc
  have h : ∑ h : ZMod p, (stdAddChar (r * h + 0 * ξ h) : ℂ) = if r = 0 then (p : ℂ) else 0 := by
    rw [← sum_char r]
    refine sum_congr rfl (fun h _ => ?_)
    rw [zero_mul, add_zero]
  rw [h]
  split_ifs
  · simp
  · simp

lemma final_arith {P E M R : ℝ} (hP : 0 < P) (h1 : P ^ 4 + R = P ^ 2 * E) (h2 : R ≤ M * P ^ 3) :
    E - P ^ 2 ≤ P * M := by
  have h3 : P ^ 2 * (E - P ^ 2) ≤ P ^ 2 * (P * M) := by nlinarith
  exact le_of_mul_le_mul_left h3 (pow_pos hP 2)

end Char

/-- The additive energy of the graph of `ξ` exceeds `p^2` by at most `p` times the largest squared Fourier
coefficient at a frequency `(r₀, s₀)` with `s₀ ≠ 0`. -/
theorem energy_fourier : ∀ (p : ℕ) [Fact p.Prime] (ξ : ZMod p → ZMod p),
    ∃ r₀ s₀ : ZMod p, s₀ ≠ 0 ∧
      ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
          ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) - (p : ℝ) ^ 2 ≤
      (p : ℝ) * ‖∑ h : ZMod p, exp (2 * Real.pi * Complex.I *
        (((r₀ * h + s₀ * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  intro p _ ξ
  simp_rw [exp_eq_stdAddChar]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hne : ((univ : Finset (ZMod p × ZMod p)).filter (fun q => q.2 ≠ 0)).Nonempty :=
    ⟨(0, 1), mem_filter.2 ⟨mem_univ _, one_ne_zero⟩⟩
  obtain ⟨q₀, hq₀, hmax⟩ :=
    exists_max_image _ (fun q : ZMod p × ZMod p => Fc ξ q.1 q.2) hne
  refine ⟨q₀.1, q₀.2, (mem_filter.1 hq₀).2, ?_⟩
  have I1 := sum_Fc_sq ξ
  have I2 := sum_Fc ξ
  have I3 : ∑ r : ZMod p, Fc ξ r 0 ^ 2 = (p : ℝ) ^ 4 := by
    simp_rw [Fc_zero]
    rw [sum_eq_single 0]
    · rw [if_pos rfl]
      ring
    · intro r _ hr
      rw [if_neg hr]
      ring
    · intro h
      exact absurd (mem_univ _) h
  have hM : ∀ r s : ZMod p, s ≠ 0 → Fc ξ r s ≤ Fc ξ q₀.1 q₀.2 := fun r s hs =>
    hmax (r, s) (mem_filter.2 ⟨mem_univ _, hs⟩)
  have hA : ∑ r : ZMod p, ∑ s ∈ (univ : Finset (ZMod p)).erase 0, Fc ξ r s ^ 2
      ≤ Fc ξ q₀.1 q₀.2 * (p : ℝ) ^ 3 := by
    calc ∑ r : ZMod p, ∑ s ∈ (univ : Finset (ZMod p)).erase 0, Fc ξ r s ^ 2
        ≤ ∑ r : ZMod p, ∑ s ∈ (univ : Finset (ZMod p)).erase 0,
            Fc ξ q₀.1 q₀.2 * Fc ξ r s := by
          refine sum_le_sum (fun r _ => sum_le_sum (fun s hs => ?_))
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hM r s (ne_of_mem_erase hs)) (Fc_nonneg ξ r s)
      _ ≤ ∑ r : ZMod p, ∑ s : ZMod p, Fc ξ q₀.1 q₀.2 * Fc ξ r s :=
          sum_le_sum (fun r _ => sum_le_sum_of_subset_of_nonneg
            (erase_subset _ _)
            (fun s _ _ => mul_nonneg (Fc_nonneg ξ _ _) (Fc_nonneg ξ r s)))
      _ = Fc ξ q₀.1 q₀.2 * (p : ℝ) ^ 3 := by
          simp_rw [← mul_sum]
          rw [I2]
  have hB : ∑ r : ZMod p, ∑ s : ZMod p, Fc ξ r s ^ 2
      = (p : ℝ) ^ 4 + ∑ r : ZMod p, ∑ s ∈ (univ : Finset (ZMod p)).erase 0, Fc ξ r s ^ 2 := by
    rw [← I3, ← sum_add_distrib]
    exact sum_congr rfl (fun r _ =>
      (add_sum_erase _ (fun s => Fc ξ r s ^ 2) (mem_univ 0)).symm)
  rw [hB] at I1
  exact final_arith hp0 I1 hA

end E142EF

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R2_H1_R1_H1_R1_H1_R3_H3_R1.H1 :=
  E142EF.energy_fourier
