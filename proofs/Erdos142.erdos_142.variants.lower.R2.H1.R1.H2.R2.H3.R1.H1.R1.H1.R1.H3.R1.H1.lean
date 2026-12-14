import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1
import Mathlib
open ZMod
open Real
-- This file is this fleet's own proof of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R3.H1.R3.H2.R1.H1, with the import and the name of
-- the hypothesis changed: step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H3.R1.H1.R1.H1.R1.H3.R1.H1 has the same statement.

/-!
# Step: additive quadruples of the frequency maps `ξ h₁`, summed over `h₁`

`f : ZMod p → ℝ` is bounded by one, `ξ : ZMod p → ZMod p → ZMod p`, and the squared Fourier coefficients of the
second derivatives `f(x) f(x+h₁) f(x+h₂) f(x+h₁+h₂)` at the frequencies `ξ h₁ h₂` sum to at least `p^4 θ`. Then the
graphs of the maps `ξ h₁` have at least `θ^4 p^4` additive quadruples in total (`two_var`).

Proof. For fixed `h₁` put `g(x) = f(x) f(x + h₁)` and `A(h₁) = ∑_{h₂} |∑_x g(x) g(x + h₂) e(x ξ h₁ h₂)|^2`. By
`h1_graph` with `η = A(h₁) / p^3` the graph of `ξ h₁` has at least `A(h₁)^4 / p^9` additive quadruples, and
`∑ A(h₁)^4 ≥ (∑ A(h₁))^4 / p^3 ≥ (p^4 θ)^4 / p^3` (`pow4_sum_le`, `family`).

Everything from `namespace E142GowersSV` up to and including `gowers_energy` is copied unchanged from this fleet's
own file `lanes/e142-fresh-a/final_R3H1R1H2R1_H2.lean`; `gowers_energy` and what it needs are the proof this fleet
has merged upstream as step `Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R1.H1.R1.H2` (pull request
#51368). `h1_graph` and `quad_alpha` are this lane's (pull requests of this fleet); the section `Family` is new.
-/

namespace E142GowersSV

open Finset

section General

lemma sum_swap4 {ι κ : Type*} (s : Finset ι) (t : Finset κ) (G : ι → ι → κ → κ → ℂ) :
    ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' := by
  calc ∑ u ∈ s, ∑ y ∈ s, ∑ γ ∈ t, ∑ γ' ∈ t, G u y γ γ'
      = ∑ u ∈ s, ∑ γ ∈ t, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' :=
        sum_congr rfl (fun u _ => sum_comm)
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ y ∈ s, ∑ γ' ∈ t, G u y γ γ' := sum_comm
    _ = ∑ γ ∈ t, ∑ u ∈ s, ∑ γ' ∈ t, ∑ y ∈ s, G u y γ γ' :=
        sum_congr rfl (fun γ _ => sum_congr rfl (fun u _ => sum_comm))
    _ = ∑ γ ∈ t, ∑ γ' ∈ t, ∑ u ∈ s, ∑ y ∈ s, G u y γ γ' :=
        sum_congr rfl (fun γ _ => sum_comm)

lemma sum_card_filter_eq {β : Type*} (A : Finset β) (R : β → β → Prop) [DecidableRel R] :
    ∑ v ∈ A, (A.filter (fun a => R a v)).card = ((A ×ˢ A).filter (fun q => R q.1 q.2)).card := by
  simp_rw [card_filter]
  rw [sum_product]
  exact sum_comm

lemma abs_mul_le_one' {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |x * y| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ hx (abs_nonneg _) hy

/-- Cauchy-Schwarz over the differences of a finite set: the energy bounds the sum of `Φ (γ - γ')`. -/
lemma energy_cs {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α] (Γ : Finset α)
    (Φ : α → ℝ) :
    (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * ∑ d : α, Φ d ^ 2 := by
  have h1 : ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Φ (γ - γ')
      = ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d := by
    rw [← sum_product' Γ Γ (fun γ γ' => Φ (γ - γ')),
      ← sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2) Φ]
    refine sum_congr rfl (fun d _ => ?_)
    rw [sum_const, nsmul_eq_mul]
  have h2n : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card ^ 2
      ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
    have e1 : ∑ d : α, ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card ^ 2
        = ∑ d : α, ∑ _q ∈ (Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d),
            ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card := by
      refine sum_congr rfl (fun d _ => ?_)
      rw [sum_const, smul_eq_mul, sq]
    have e2 := sum_fiberwise' (Γ ×ˢ Γ) (fun q : α × α => q.1 - q.2)
      (fun d => ((Γ ×ˢ Γ).filter (fun q : α × α => q.1 - q.2 = d)).card)
    have e3 := sum_card_filter_eq (Γ ×ˢ Γ) (fun q u : α × α => q.1 - q.2 = u.1 - u.2)
    have e4 : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
        (fun w : (α × α) × (α × α) => w.1.1 - w.1.2 = w.2.1 - w.2.2)).card
        ≤ (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter
          (fun q : (α × α) × (α × α) => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
      refine card_le_card_of_injOn
        (fun w : (α × α) × (α × α) => ((w.1.1, w.2.2), (w.2.1, w.1.2))) ?_ ?_
      · intro w hw
        rw [mem_coe, mem_filter, mem_product, mem_product,
          mem_product] at hw
        obtain ⟨⟨⟨h11, h12⟩, ⟨h21, h22⟩⟩, hd⟩ := hw
        rw [mem_coe, mem_filter, mem_product, mem_product,
          mem_product]
        exact ⟨⟨⟨h11, h22⟩, ⟨h21, h12⟩⟩, sub_eq_sub_iff_add_eq_add.mp hd⟩
      · intro w _ w' _ h
        have h1 := (Prod.mk.injEq _ _ _ _).mp h
        have h2 := (Prod.mk.injEq _ _ _ _).mp h1.1
        have h3 := (Prod.mk.injEq _ _ _ _).mp h1.2
        exact Prod.ext (Prod.ext h2.1 h3.2) (Prod.ext h3.1 h2.2)
    rw [e1, e2, e3]
    exact e4
  have h2 : ∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2
      ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) :=
    mod_cast h2n
  rw [h1]
  calc (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) * Φ d) ^ 2
      ≤ (∑ d : α, (((Γ ×ˢ Γ).filter (fun q => q.1 - q.2 = d)).card : ℝ) ^ 2)
          * ∑ d : α, Φ d ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * ∑ d : α, Φ d ^ 2 :=
        mul_le_mul_of_nonneg_right h2 (sum_nonneg (fun d _ => sq_nonneg _))

end General

section Char

variable {p : ℕ} [Fact p.Prime]

lemma exp_eq_stdAddChar (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = stdAddChar t := by
  rw [stdAddChar_apply, toCircle_apply]

lemma norm_char (t : ZMod p) : ‖(stdAddChar t : ℂ)‖ = 1 := by
  rw [stdAddChar_apply]
  exact Circle.norm_coe _

lemma conj_char (t : ZMod p) :
    (starRingEnd ℂ) (stdAddChar t : ℂ) = stdAddChar (-t) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_char t)]

lemma sum_char (t : ZMod p) :
    ∑ ξ : ZMod p, (stdAddChar (t * ξ) : ℂ) = if t = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (R := ZMod p) (R' := ℂ) t (isPrimitive_stdAddChar p)
  rw [ZMod.card] at h
  have h' : ∑ ξ : ZMod p, (stdAddChar (t * ξ) : ℂ)
      = ∑ x : ZMod p, (stdAddChar (x * t) : ℂ) :=
    sum_congr rfl (fun ξ _ => by rw [mul_comm])
  rw [h', h]
  split_ifs
  · rfl
  · exact Nat.cast_zero

lemma card_zmod_real : ((univ : Finset (ZMod p)).card : ℝ) = (p : ℝ) := by
  rw [card_univ, ZMod.card]

lemma plancherel (c d : ZMod p → ℝ) :
    ∑ ξ : ZMod p, (∑ u : ZMod p, (c u : ℂ) * stdAddChar (u * ξ)) *
        (∑ v : ZMod p, (d v : ℂ) * stdAddChar (-(v * ξ)))
      = (p : ℂ) * ∑ u : ZMod p, ((c u * d u : ℝ) : ℂ) := by
  simp_rw [sum_mul_sum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl (fun u _ => ?_)
  rw [sum_comm]
  have h : ∀ v : ZMod p, ∑ ξ : ZMod p, (c u : ℂ) * stdAddChar (u * ξ) *
        ((d v : ℂ) * stdAddChar (-(v * ξ)))
      = (c u : ℂ) * (d v : ℂ) * (if u - v = 0 then (p : ℂ) else 0) := by
    intro v
    rw [← sum_char (u - v), mul_sum]
    refine sum_congr rfl (fun ξ _ => ?_)
    have h3 : (stdAddChar (u * ξ) : ℂ) * stdAddChar (-(v * ξ))
        = stdAddChar ((u - v) * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    linear_combination (c u : ℂ) * (d v : ℂ) * h3
  simp_rw [h]
  rw [sum_eq_single u]
  · rw [sub_self, if_pos rfl]
    push_cast
    ring
  · intro v _ hv
    rw [if_neg (sub_ne_zero.mpr (Ne.symm hv)), mul_zero]
  · intro h'
    exact absurd (mem_univ u) h'

lemma normSq_expand (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)) *
        (∑ y : ZMod p, (a y : ℂ) * stdAddChar (-(y * ξ))) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  congr 1
  refine sum_congr rfl (fun y _ => ?_)
  rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]

lemma normSq_fourier (a : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, a y * a (y + u) : ℝ) : ℂ) * stdAddChar (u * ξ) := by
  rw [normSq_expand, mul_sum]
  have h2 : ∀ y : ZMod p, (∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)) *
        ((a y : ℂ) * stdAddChar (-(y * ξ)))
      = ∑ u : ZMod p, ((a y * a (y + u) : ℝ) : ℂ) * stdAddChar (u * ξ) := by
    intro y
    rw [sum_mul]
    refine (Fintype.sum_equiv (Equiv.addLeft y) _ _ (fun u => ?_)).symm
    have h3 : (stdAddChar ((y + u) * ξ) : ℂ) * stdAddChar (-(y * ξ))
        = stdAddChar (u * ξ) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [Equiv.coe_addLeft, Complex.ofReal_mul]
    linear_combination (-(a y : ℂ) * (a (y + u) : ℂ)) * h3
  simp_rw [h2]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  rw [Complex.ofReal_sum, sum_mul]

lemma parseval (a : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ y : ZMod p, a y ^ 2 := by
  have h : ((∑ ξ : ZMod p, ‖∑ x : ZMod p, (a x : ℂ) * stdAddChar (x * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ y : ZMod p, a y ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [normSq_expand]
    rw [plancherel]
    push_cast
    congr 1
    refine sum_congr rfl (fun u _ => ?_)
    ring
  exact_mod_cast h

/-- the squared derivative Fourier coefficient -/
noncomputable def Phi (f : ZMod p → ℝ) (k ξ : ZMod p) : ℝ :=
  ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * stdAddChar (x * ξ)‖ ^ 2

/-- the four-fold kernel -/
noncomputable def K4 (f : ZMod p → ℝ) (y k u : ZMod p) : ℝ :=
  f y * f (y + k) * (f (y + u) * f (y + u + k))

/-- Gowers' auxiliary sum -/
noncomputable def TT (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) (u y : ZMod p) : ℂ :=
  ∑ γ ∈ Γ, ((f (y + γ.1) * f (y + γ.1 + u) : ℝ) : ℂ) * stdAddChar (u * γ.2)

lemma Phi_nonneg (f : ZMod p → ℝ) (k ξ : ZMod p) : 0 ≤ Phi f k ξ := by
  unfold Phi
  positivity

lemma Phi_eq (f : ZMod p → ℝ) (k ξ : ZMod p) :
    ((Phi f k ξ : ℝ) : ℂ)
      = ∑ u : ZMod p, ((∑ y : ZMod p, K4 f y k u : ℝ) : ℂ) * stdAddChar (u * ξ) :=
  normSq_fourier (fun x => f x * f (x + k)) ξ

lemma Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (k ξ : ZMod p) :
    Phi f k ξ ≤ (p : ℝ) ^ 2 := by
  unfold Phi
  have h : ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * stdAddChar (x * ξ)‖ ≤ (p : ℝ) := by
    calc ‖∑ x : ZMod p, ((f x * f (x + k) : ℝ) : ℂ) * stdAddChar (x * ξ)‖
        ≤ ∑ x : ZMod p, ‖((f x * f (x + k) : ℝ) : ℂ) * stdAddChar (x * ξ)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _x : ZMod p, (1 : ℝ) := by
          refine sum_le_sum (fun x _ => ?_)
          rw [norm_mul, norm_char, mul_one, Complex.norm_real, norm_eq_abs]
          exact abs_mul_le_one' (hf x) (hf (x + k))
      _ = (p : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, card_zmod_real]
  exact pow_le_pow_left₀ (norm_nonneg _) h 2

lemma sum_Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (k : ZMod p) :
    ∑ ξ : ZMod p, Phi f k ξ ≤ (p : ℝ) ^ 2 := by
  have h' : ∑ ξ : ZMod p, Phi f k ξ = (p : ℝ) * ∑ y : ZMod p, (f y * f (y + k)) ^ 2 :=
    parseval (fun x => f x * f (x + k))
  rw [h', sq]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  calc ∑ y : ZMod p, (f y * f (y + k)) ^ 2 ≤ ∑ _y : ZMod p, (1 : ℝ) := by
        refine sum_le_sum (fun y _ => ?_)
        have h1 := abs_mul_le_one' (hf y) (hf (y + k))
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h1
    _ = (p : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one, card_zmod_real]

lemma sum_all_Phi_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ≤ (p : ℝ) ^ 3 := by
  rw [Fintype.sum_prod_type]
  calc ∑ k : ZMod p, ∑ ξ : ZMod p, Phi f k ξ ≤ ∑ _k : ZMod p, (p : ℝ) ^ 2 :=
        sum_le_sum (fun k _ => sum_Phi_le f hf k)
    _ = (p : ℝ) ^ 3 := by
        rw [sum_const, nsmul_eq_mul, card_zmod_real]
        ring

lemma sum_all_Phi_sq_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2 ≤ (p : ℝ) ^ 5 := by
  calc ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 ^ 2
      ≤ ∑ γ : ZMod p × ZMod p, (p : ℝ) ^ 2 * Phi f γ.1 γ.2 := by
        refine sum_le_sum (fun γ _ => ?_)
        rw [sq]
        exact mul_le_mul_of_nonneg_right (Phi_le f hf γ.1 γ.2) (Phi_nonneg f γ.1 γ.2)
    _ = (p : ℝ) ^ 2 * ∑ γ : ZMod p × ZMod p, Phi f γ.1 γ.2 := by rw [mul_sum]
    _ ≤ (p : ℝ) ^ 2 * (p : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_left (sum_all_Phi_le f hf) (by positivity)
    _ = (p : ℝ) ^ 5 := by ring

lemma W_eq (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) :
    ((∑ γ ∈ Γ, Phi f γ.1 γ.2 : ℝ) : ℂ) =
      ∑ u : ZMod p, ∑ y : ZMod p, ((f y * f (y + u) : ℝ) : ℂ) * TT f Γ u y := by
  rw [Complex.ofReal_sum]
  simp_rw [Phi_eq]
  rw [sum_comm]
  refine sum_congr rfl (fun u _ => ?_)
  unfold TT
  simp_rw [mul_sum, Complex.ofReal_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun y _ => sum_congr rfl (fun γ _ => ?_))
  unfold K4
  rw [add_right_comm y u γ.1]
  push_cast
  ring

lemma W_sq_le (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
  have hW0 : 0 ≤ ∑ γ ∈ Γ, Phi f γ.1 γ.2 :=
    sum_nonneg (fun γ _ => Phi_nonneg f γ.1 γ.2)
  have h1 : ∑ γ ∈ Γ, Phi f γ.1 γ.2 ≤ ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ := by
    have h2 : ‖((∑ γ ∈ Γ, Phi f γ.1 γ.2 : ℝ) : ℂ)‖
        ≤ ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ := by
      rw [W_eq f Γ]
      refine (norm_sum_le _ _).trans (sum_le_sum (fun u _ => ?_))
      refine (norm_sum_le _ _).trans (sum_le_sum (fun y _ => ?_))
      rw [norm_mul, Complex.norm_real, norm_eq_abs]
      calc |f y * f (y + u)| * ‖TT f Γ u y‖ ≤ 1 * ‖TT f Γ u y‖ :=
            mul_le_mul_of_nonneg_right (abs_mul_le_one' (hf y) (hf (y + u))) (norm_nonneg _)
        _ = ‖TT f Γ u y‖ := one_mul _
    rwa [Complex.norm_real, norm_eq_abs, abs_of_nonneg hW0] at h2
  have h3 : (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2
      ≤ (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (ZMod p × ZMod p)))
      (f := fun q => ‖TT f Γ q.1 q.2‖)
    rw [card_univ, Fintype.card_prod, ZMod.card, Fintype.sum_prod_type,
      Fintype.sum_prod_type] at hcs
    calc (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2
        ≤ ((p * p : ℕ) : ℝ) * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := hcs
      _ = (p : ℝ) ^ 2 * ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 := by
          push_cast
          ring
  calc (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2 ≤ (∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖) ^ 2 :=
        pow_le_pow_left₀ hW0 h1 2
    _ ≤ _ := h3

lemma sum_normSq_TT (f : ZMod p → ℝ) (Γ : Finset (ZMod p × ZMod p)) :
    ∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2
      = ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) := by
  have hT : ∀ u y : ZMod p, ((‖TT f Γ u y‖ ^ 2 : ℝ) : ℂ) =
      ∑ γ ∈ Γ, ∑ γ' ∈ Γ,
        ((f (y + γ.1) * f (y + γ.1 + u) * (f (y + γ'.1) * f (y + γ'.1 + u)) : ℝ) : ℂ)
          * stdAddChar (u * (γ.2 - γ'.2)) := by
    intro u y
    rw [Complex.ofReal_pow, ← Complex.mul_conj']
    unfold TT
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl (fun γ _ => sum_congr rfl (fun γ' _ => ?_))
    rw [map_mul (starRingEnd ℂ), Complex.conj_ofReal, conj_char]
    have h3 : (stdAddChar (u * γ.2) : ℂ) * stdAddChar (-(u * γ'.2))
        = stdAddChar (u * (γ.2 - γ'.2)) := by
      rw [← AddChar.map_add_eq_mul]
      congr 1
      ring
    push_cast
    linear_combination ((f (y + γ.1) : ℂ) * (f (y + γ.1 + u) : ℂ) *
      ((f (y + γ'.1) : ℂ) * (f (y + γ'.1 + u) : ℂ))) * h3
  have h : ((∑ u : ZMod p, ∑ y : ZMod p, ‖TT f Γ u y‖ ^ 2 : ℝ) : ℂ)
      = ((∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) : ℝ) : ℂ) := by
    simp only [Complex.ofReal_sum]
    simp_rw [hT, Phi_eq]
    rw [sum_swap4]
    refine sum_congr rfl (fun γ _ => sum_congr rfl (fun γ' _ =>
      sum_congr rfl (fun u _ => ?_)))
    rw [← sum_mul, ← Complex.ofReal_sum]
    congr 2
    refine Fintype.sum_equiv (Equiv.addRight γ'.1) _ _ (fun y => ?_)
    have e1 : y + γ'.1 + (γ.1 - γ'.1) = y + γ.1 := by ring
    have e2 : y + γ'.1 + u + (γ.1 - γ'.1) = y + γ.1 + u := by ring
    simp only [Equiv.coe_addRight, K4]
    rw [e1, e2]
    ring
  exact_mod_cast h

/-- Gowers: the fourth power of the spectral mass is at most `p^9` times the additive energy. -/
lemma gowers_energy (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (Γ : Finset (ZMod p × ZMod p)) :
    (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 ≤ (p : ℝ) ^ 9 *
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
  have h1 := W_sq_le f hf Γ
  rw [sum_normSq_TT] at h1
  have h2 := energy_cs Γ (fun d : ZMod p × ZMod p => Phi f d.1 d.2)
  have h3 := sum_all_Phi_sq_le f hf
  have hS0 : 0 ≤ ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2) :=
    sum_nonneg (fun γ _ => sum_nonneg (fun γ' _ => Phi_nonneg f _ _))
  have hE0 : (0 : ℝ) ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) :=
    Nat.cast_nonneg _
  have h2' : (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 ≤
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
        * (p : ℝ) ^ 5 :=
    le_trans h2 (mul_le_mul_of_nonneg_left h3 hE0)
  calc (∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 4 = ((∑ γ ∈ Γ, Phi f γ.1 γ.2) ^ 2) ^ 2 := by ring
    _ ≤ ((p : ℝ) ^ 2 * ∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (p : ℝ) ^ 4 * (∑ γ ∈ Γ, ∑ γ' ∈ Γ, Phi f (γ.1 - γ'.1) (γ.2 - γ'.2)) ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 4 *
        (((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ)
          * (p : ℝ) ^ 5) := mul_le_mul_of_nonneg_left h2' (by positivity)
    _ = _ := by ring

/-- Additive quadruples on the whole graph of `ξ`: if `∑_h Φ(h, ξ h) ≥ η p^3` then the graph of `ξ` has at least
`η^4 p^3` additive quadruples. New in this file. -/
theorem h1_graph : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (η : ℝ) (ξ : ZMod p → ZMod p),
    (∀ x, |f x| ≤ 1) → 0 ≤ η →
    (p : ℝ) ^ 3 * η ≤
      ∑ h : ZMod p,
        ‖∑ x : ZMod p, ((f x * f (x + h) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
    (p : ℝ) ^ 3 * η ^ 4 ≤
      (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card : ℝ) := by
  intro p _ f η ξ hf hη hsum
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  simp only [exp_eq_stdAddChar] at hsum
  have hsum' : (p : ℝ) ^ 3 * η ≤ ∑ h : ZMod p, Phi f h (ξ h) := hsum
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Finset (ZMod p × ZMod p),
      Γ = (univ : Finset (ZMod p)).image (fun h => (h, ξ h)) := ⟨_, rfl⟩
  have hΓmem : ∀ γ ∈ Γ, γ.2 = ξ γ.1 := by
    intro γ hγ
    rw [hΓ] at hγ
    obtain ⟨h, -, rfl⟩ := mem_image.mp hγ
    rfl
  have hWΓ : ∑ γ ∈ Γ, Phi f γ.1 γ.2 = ∑ h : ZMod p, Phi f h (ξ h) := by
    rw [hΓ]
    exact sum_image (fun a _ b _ hab => (Prod.mk.injEq _ _ _ _ ▸ hab).1)
  have hen := gowers_energy f hf Γ
  rw [hWΓ] at hen
  have hcard : (((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ≤
      ((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ξ q.1 + ξ q.2.1 = ξ q.2.2.1 + ξ q.2.2.2)).card := by
    refine card_le_card_of_injOn
      (fun q => (q.1.1.1, q.1.2.1, q.2.1.1, q.2.2.1)) ?_ ?_
    · intro q hq
      have hq' := mem_filter.mp (mem_coe.mp hq)
      simp only [mem_product] at hq'
      obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, hsumq⟩ := hq'
      have ea := hΓmem _ ha
      have eb := hΓmem _ hb
      have ec := hΓmem _ hc
      have ed := hΓmem _ hd
      have hs1 := congrArg Prod.fst hsumq
      have hs2 := congrArg Prod.snd hsumq
      simp only [Prod.fst_add, Prod.snd_add] at hs1 hs2
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hs1, ?_⟩)
      show ξ q.1.1.1 + ξ q.1.2.1 = ξ q.2.1.1 + ξ q.2.2.1
      rw [← ea, ← eb, ← ec, ← ed]
      exact hs2
    · intro q hq q' hq' heq
      have hq1 := mem_filter.mp (mem_coe.mp hq)
      have hq2 := mem_filter.mp (mem_coe.mp hq')
      simp only [mem_product] at hq1 hq2
      obtain ⟨⟨⟨ha, hb⟩, hc, hd⟩, _⟩ := hq1
      obtain ⟨⟨⟨ha', hb'⟩, hc', hd'⟩, _⟩ := hq2
      simp only [Prod.mk.injEq] at heq
      obtain ⟨e1, e2, e3, e4⟩ := heq
      have key : ∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ.1 = γ'.1 → γ = γ' := by
        intro γ hγ γ' hγ' h1
        refine Prod.ext h1 ?_
        rw [hΓmem γ hγ, hΓmem γ' hγ', h1]
      exact Prod.ext (Prod.ext (key _ ha _ ha' e1) (key _ hb _ hb' e2))
        (Prod.ext (key _ hc _ hc' e3) (key _ hd _ hd' e4))
  have h1 : ((p : ℝ) ^ 3 * η) ^ 4 ≤ (∑ h : ZMod p, Phi f h (ξ h)) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hsum' 4
  have h2 : (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) ≤ (p : ℝ) ^ 9 *
      ((((Γ ×ˢ Γ) ×ˢ (Γ ×ˢ Γ)).filter (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card : ℝ) := by
    calc (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * η ^ 4) = ((p : ℝ) ^ 3 * η) ^ 4 := by ring
      _ ≤ _ := h1.trans hen
  have h3 := le_of_mul_le_mul_left h2 (by positivity)
  exact h3.trans (by exact_mod_cast hcard)

end Char


section Family

/-- `(∑ A)^4 ≤ n^3 ∑ A^4` (Cauchy-Schwarz twice). New in this file. -/
lemma pow4_sum_le {ι : Type*} [Fintype ι] (A : ι → ℝ) :
    (∑ i, A i) ^ 4 ≤ (Fintype.card ι : ℝ) ^ 3 * ∑ i, A i ^ 4 := by
  have h1 : (∑ i, A i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, A i ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := A)
  have h2 : (∑ i, A i ^ 2) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (A i ^ 2) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := univ) (f := fun i => A i ^ 2)
  have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have e : ∑ i, (A i ^ 2) ^ 2 = ∑ i, A i ^ 4 := sum_congr rfl (fun i _ => by ring)
  calc (∑ i, A i) ^ 4 = ((∑ i, A i) ^ 2) ^ 2 := by ring
    _ ≤ ((Fintype.card ι : ℝ) * ∑ i, A i ^ 2) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (Fintype.card ι : ℝ) ^ 2 * (∑ i, A i ^ 2) ^ 2 := by ring
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ((Fintype.card ι : ℝ) * ∑ i, (A i ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (Fintype.card ι : ℝ) ^ 3 * ∑ i, A i ^ 4 := by
        rw [e]
        ring

/-- A family of bounded functions `g i` and frequency maps `Ξ i`: if the spectral masses sum to at least
`n p^3 θ` (`n` the size of the family), the graphs of the `Ξ i` have at least `θ^4 n p^3` additive quadruples
in total. New in this file: `h1_graph` for each `i`, then `pow4_sum_le`. -/
theorem family {ι : Type*} [Fintype ι] [Nonempty ι] (p : ℕ) [Fact p.Prime]
    (g : ι → ZMod p → ℝ) (Ξ : ι → ZMod p → ZMod p) (hg : ∀ i x, |g i x| ≤ 1) (θ : ℝ) (hθ : 0 ≤ θ)
    (h : (Fintype.card ι : ℝ) * (p : ℝ) ^ 3 * θ ≤ ∑ i, ∑ h₂ : ZMod p,
        ‖∑ x : ZMod p, ((g i x * g i (x + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * Ξ i h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2) :
    θ ^ 4 * ((Fintype.card ι : ℝ) * (p : ℝ) ^ 3) ≤ ∑ i,
      (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          Ξ i q.1 + Ξ i q.2.1 = Ξ i q.2.2.1 + Ξ i q.2.2.2)).card : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  obtain ⟨A, hA⟩ : ∃ A : ι → ℝ, A = fun i => ∑ h₂ : ZMod p,
      ‖∑ x : ZMod p, ((g i x * g i (x + h₂) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((x * Ξ i h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : ι → ℝ, E = fun i =>
      (((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
        (fun q => q.1 + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          Ξ i q.1 + Ξ i q.2.1 = Ξ i q.2.2.1 + Ξ i q.2.2.2)).card : ℝ) := ⟨_, rfl⟩
  have hA0 : ∀ i, 0 ≤ A i := by
    intro i
    simp only [hA]
    exact sum_nonneg (fun _ _ => by positivity)
  have hi : ∀ i, A i ^ 4 ≤ (p : ℝ) ^ 9 * E i := by
    intro i
    have e1 : (p : ℝ) ^ 3 * (A i / (p : ℝ) ^ 3) = A i := by field_simp
    have h1 := h1_graph p (g i) (A i / (p : ℝ) ^ 3) (Ξ i) (hg i) (div_nonneg (hA0 i) (by positivity))
      (by rw [e1]; exact le_of_eq (congrFun hA i))
    have e : A i ^ 4 = (p : ℝ) ^ 9 * ((p : ℝ) ^ 3 * (A i / (p : ℝ) ^ 3) ^ 4) := by field_simp
    rw [e]
    simp only [hE]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsumA : (Fintype.card ι : ℝ) * (p : ℝ) ^ 3 * θ ≤ ∑ i, A i := by
    simp only [hA]
    exact h
  have h4 : ((Fintype.card ι : ℝ) * (p : ℝ) ^ 3 * θ) ^ 4 ≤ (∑ i, A i) ^ 4 :=
    pow_le_pow_left₀ (by positivity) hsumA 4
  have h5 := pow4_sum_le A
  have h6 : ∑ i, A i ^ 4 ≤ (p : ℝ) ^ 9 * ∑ i, E i := by
    rw [mul_sum]
    exact sum_le_sum (fun i _ => hi i)
  have h7 : (Fintype.card ι : ℝ) ^ 3 * (p : ℝ) ^ 9 * (θ ^ 4 * ((Fintype.card ι : ℝ) * (p : ℝ) ^ 3)) ≤
      (Fintype.card ι : ℝ) ^ 3 * (p : ℝ) ^ 9 * ∑ i, E i := by
    calc (Fintype.card ι : ℝ) ^ 3 * (p : ℝ) ^ 9 * (θ ^ 4 * ((Fintype.card ι : ℝ) * (p : ℝ) ^ 3))
        = ((Fintype.card ι : ℝ) * (p : ℝ) ^ 3 * θ) ^ 4 := by ring
      _ ≤ (∑ i, A i) ^ 4 := h4
      _ ≤ (Fintype.card ι : ℝ) ^ 3 * ∑ i, A i ^ 4 := h5
      _ ≤ (Fintype.card ι : ℝ) ^ 3 * ((p : ℝ) ^ 9 * ∑ i, E i) :=
          mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = (Fintype.card ι : ℝ) ^ 3 * (p : ℝ) ^ 9 * ∑ i, E i := by ring
  have h8 := le_of_mul_le_mul_left h7 (by positivity)
  simp only [hE] at h8
  exact h8

/-- Two shifts: the functions `x ↦ f x f (x + h₁)` and the maps `ξ h₁`. New in this file. -/
theorem two_var : ∀ (p : ℕ) [Fact p.Prime] (f : ZMod p → ℝ) (θ : ℝ),
    (∀ x, |f x| ≤ 1) → 0 ≤ θ →
    ∀ ξ : ZMod p → ZMod p → ZMod p,
      (p : ℝ) ^ 4 * θ ≤
        ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          ‖∑ x : ZMod p, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (((x * ξ h₁ h₂).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 →
      θ ^ 4 * (p : ℝ) ^ 4 ≤
        ∑ h₁ : ZMod p,
          ((((univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
            (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
              ξ h₁ r.1 + ξ h₁ r.2.1 = ξ h₁ r.2.2.1 + ξ h₁ r.2.2.2)).card : ℕ) : ℝ) := by
  intro p _ f θ hf hθ ξ hsum
  have e : ∀ h₁ h₂ x : ZMod p, f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) =
      (f x * f (x + h₁)) * (f (x + h₂) * f (x + h₂ + h₁)) := by
    intro h₁ h₂ x
    rw [add_right_comm x h₂ h₁]
    ring
  simp only [e] at hsum
  have hcard : (Fintype.card (ZMod p) : ℝ) = p := by simp [ZMod.card]
  have h := family p (fun h₁ x => f x * f (x + h₁)) ξ
    (fun h₁ x => abs_mul_le_one' (hf x) (hf _)) θ hθ
    (by
      rw [hcard]
      calc (p : ℝ) * (p : ℝ) ^ 3 * θ = (p : ℝ) ^ 4 * θ := by ring
        _ ≤ _ := hsum)
  rw [hcard] at h
  calc θ ^ 4 * (p : ℝ) ^ 4 = θ ^ 4 * ((p : ℝ) * (p : ℝ) ^ 3) := by ring
    _ ≤ _ := h

end Family

end E142GowersSV

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H3_R1_H1_R1_H1_R1_H3_R1.H1 :=
  E142GowersSV.two_var
