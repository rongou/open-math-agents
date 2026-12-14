import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R2
import Mathlib

-- Reused by lts-wiki: OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R2.H3 states the same proposition as OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R3.H3,
-- solved in proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H3.lean (LTS b87f826). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b87f826fcf41e5c5c866ec0e496c01ebfed17fda/proofs/Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R1.H1.R1.H1.R2.H1.R3.H3.lean (via LTS Wiki)

/-!
Proof of hypothesis H3 of the reduction
Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R3.H1.R1.H1.R2.

Notation: e(t) = exp(2 pi i t.val / p) is the standard additive character of ZMod p, and
A_h(θ) = sum_x f(x) f(x+h) e(x θ).

Part 1 (U^3 sum is controlled by the largest twisted autocorrelations). The U^3 sum of f equals
sum_h U^2(f * f(. + h)), and for real g with |g| <= 1 one has
p * U^2(g) = sum_θ |ĝ(θ)|^4 <= max_θ |ĝ(θ)|^2 * sum_θ |ĝ(θ)|^2 = max |ĝ|^2 * p * sum g^2.
Taking ξ(h) to be a maximising frequency of A_h gives U^3(f) <= p * sum_h |A_h(ξ h)|^2.

Part 2 (Gowers' lemma, any ξ). With S = sum_h |A_h(ξ h)|^2:
S^2 <= p * sum_x |B x|^2 (Cauchy-Schwarz after writing S = sum_x f(x) B(x)),
sum_x |B x|^2 <= sum_{h,l} |A_h(ξ h)| |A_l(ξ l)| |D(h,l)| <= S * T^(1/2) with T = sum_{h,l} |D(h,l)|^2,
and T = sum_m sum_h |A_m(ξ h - ξ(h+m))|^2 with
(sum_h |A_m(φ h)|^2)^2 <= p^4 * (number of pairs (h,h') with φ h = φ h') by orthogonality.
Summing over m gives T^2 <= p^5 * Q, Q the number of additive quadruples of the graph of ξ,
hence S^4 <= p^4 T^2 <= p^9 Q.
-/

open Complex Finset
open scoped ComplexConjugate

namespace U3SpectralStep

variable {p : ℕ} [NeZero p]

noncomputable def e (t : ZMod p) : ℂ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ) t

lemma e_add (a b : ZMod p) : e (a + b) = e a * e b := AddChar.map_add_eq_mul _ a b

lemma e_conj (a : ZMod p) : conj (e a) = e (-a) := (AddChar.map_neg_eq_conj _ a).symm

lemma e_norm (a : ZMod p) : ‖e a‖ = 1 := AddChar.norm_apply _ a

lemma e_sum (b : ZMod p) : ∑ x : ZMod p, e (b * x) = if b = 0 then (p : ℂ) else 0 := by
  have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) b
    (ZMod.isPrimitive_stdAddChar p)
  simp only [ZMod.card] at h
  unfold e
  simp_rw [mul_comm b]
  rw [h]
  split_ifs <;> simp

lemma e_exp (t : ZMod p) :
    Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) = e t := by
  unfold e; rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

lemma normsq_cast (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * conj z := by
  rw [mul_conj, normSq_eq_norm_sq]

/-- Expansion of a squared exponential sum with real weights. -/
lemma norm_sq_expand {ι : Type*} [Fintype ι] (w : ι → ℝ) (u : ι → ZMod p) (d : ZMod p) :
    ((‖∑ i, (w i : ℂ) * e (u i * d)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * e ((u i - u j) * d) := by
  rw [normsq_cast, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [map_mul, Complex.conj_ofReal, e_conj, sub_mul, sub_eq_add_neg, ← neg_mul, e_add]
  push_cast; ring

lemma sum_norm_sq_char {ι : Type*} [Fintype ι] (w : ι → ℝ) (u : ι → ZMod p) :
    ∑ d : ZMod p, ‖∑ i, (w i : ℂ) * e (u i * d)‖ ^ 2 =
      (p : ℝ) * ∑ i, ∑ j, (if u i = u j then w i * w j else 0) := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp_rw [norm_sq_expand]
  calc ∑ d : ZMod p, ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * e ((u i - u j) * d)
      = ∑ i, ∑ j, ∑ d : ZMod p, ((w i * w j : ℝ) : ℂ) * e ((u i - u j) * d) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = ∑ i, ∑ j, ((w i * w j : ℝ) : ℂ) * (if u i - u j = 0 then (p : ℂ) else 0) := by
        simp_rw [← Finset.mul_sum, e_sum]
    _ = (((p : ℝ) * ∑ i, ∑ j, (if u i = u j then w i * w j else 0) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Complex.ofReal_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        by_cases h : u i = u j
        · simp [h]; ring
        · have h' : u i - u j ≠ 0 := sub_ne_zero.mpr h
          simp [h, h']

lemma parseval (g : ZMod p → ℝ) :
    ∑ θ : ZMod p, ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 = (p : ℝ) * ∑ x, g x ^ 2 := by
  have h := sum_norm_sq_char g (fun x => x)
  try simp only at h
  rw [h]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_ite_eq]; simp [sq]


lemma sum_shift {M : Type*} [AddCommMonoid M] (c : ZMod p) (f : ZMod p → M) :
    ∑ x, f x = ∑ x, f (c + x) := (Equiv.sum_comp (Equiv.addLeft c) f).symm

lemma F_sq (g : ZMod p → ℝ) (θ : ZMod p) :
    (∑ x, (g x : ℂ) * e (x * θ)) ^ 2 =
      ∑ s, ((∑ x, g x * g (s - x) : ℝ) : ℂ) * e (s * θ) := by
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun s x => ((g x * g (s - x) : ℝ) : ℂ) * e (s * θ))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sum_shift x (fun s => ((g x * g (s - x) : ℝ) : ℂ) * e (s * θ))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [add_sub_cancel_left, add_mul, e_add]; push_cast; ring

lemma U2_eq_conv (g : ZMod p → ℝ) :
    ∑ x, ∑ h₁, ∑ h₂, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) =
      ∑ s, (∑ x, g x * g (s - x)) ^ 2 := by
  symm
  calc ∑ s, (∑ x, g x * g (s - x)) ^ 2
      = ∑ s, ∑ a, ∑ b, g a * g (s - a) * (g b * g (s - b)) := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = ∑ a, ∑ b, ∑ s, g a * g (s - a) * (g b * g (s - b)) := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ h₂, g a * g (a + b + h₂ - a) * (g b * g (a + b + h₂ - b)) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        exact sum_shift (a + b) (fun s => g a * g (s - a) * (g b * g (s - b)))
    _ = ∑ a, ∑ h₁, ∑ h₂, g a * g (a + (a + h₁) + h₂ - a) *
          (g (a + h₁) * g (a + (a + h₁) + h₂ - (a + h₁))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        exact sum_shift a (fun b => ∑ h₂, g a * g (a + b + h₂ - a) * (g b * g (a + b + h₂ - b)))
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h₁ _ =>
          Finset.sum_congr rfl fun h₂ _ => ?_
        have e1 : a + (a + h₁) + h₂ - a = a + h₁ + h₂ := by ring
        have e2 : a + (a + h₁) + h₂ - (a + h₁) = a + h₂ := by ring
        rw [e1, e2]; ring

lemma fourth_moment (g : ZMod p → ℝ) :
    (p : ℝ) * ∑ x, ∑ h₁, ∑ h₂, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) =
      ∑ θ : ZMod p, ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 4 := by
  rw [U2_eq_conv, ← parseval (fun s => ∑ x, g x * g (s - x))]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← norm_pow (∑ x, (g x : ℂ) * e (x * θ)) 2, F_sq]


lemma sum_one_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) : ∑ x, g x ^ 2 ≤ (p : ℝ) := by
  calc ∑ x, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
        Finset.sum_le_sum fun x _ => (sq_le_one_iff_abs_le_one _).mpr (hg x)
    _ = (p : ℝ) := by simp [Finset.card_univ, ZMod.card]

lemma U2_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (θ₀ : ZMod p)
    (hmax : ∀ θ, ‖∑ x, (g x : ℂ) * e (x * θ)‖ ≤ ‖∑ x, (g x : ℂ) * e (x * θ₀)‖) :
    ∑ x, ∑ h₁, ∑ h₂, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ‖∑ x, (g x : ℂ) * e (x * θ₀)‖ ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  set M := ‖∑ x, (g x : ℂ) * e (x * θ₀)‖ with hM
  have key : (p : ℝ) * ∑ x, ∑ h₁, ∑ h₂, g x * g (x + h₁) * g (x + h₂) * g (x + h₁ + h₂) ≤
      (p : ℝ) * ((p : ℝ) * M ^ 2) := by
    rw [fourth_moment]
    calc ∑ θ : ZMod p, ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 4
        ≤ ∑ θ : ZMod p, M ^ 2 * ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 := by
          refine Finset.sum_le_sum fun θ _ => ?_
          have h1 : ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 ≤ M ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hmax θ) 2
          have h2 : 0 ≤ ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 := by positivity
          calc ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 4
              = ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 * ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 := by ring
            _ ≤ M ^ 2 * ‖∑ x, (g x : ℂ) * e (x * θ)‖ ^ 2 := mul_le_mul_of_nonneg_right h1 h2
      _ = M ^ 2 * ((p : ℝ) * ∑ x, g x ^ 2) := by rw [← Finset.mul_sum, parseval]
      _ ≤ M ^ 2 * ((p : ℝ) * (p : ℝ)) := by
          gcongr; exact sum_one_le g hg
      _ = (p : ℝ) * ((p : ℝ) * M ^ 2) := by ring
  exact le_of_mul_le_mul_left key hp

/-- The twisted autocorrelation sums appearing in the hypothesis. -/
noncomputable def A (f : ZMod p → ℝ) (h θ : ZMod p) : ℂ :=
  ∑ x, ((f x * f (x + h) : ℝ) : ℂ) * e (x * θ)

lemma partA (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p)
    (hξ : ∀ h θ, ‖A f h θ‖ ≤ ‖A f h (ξ h)‖) :
    (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) ≤
      (p : ℝ) * ∑ h : ZMod p, ‖A f h (ξ h)‖ ^ 2 := by
  have reorder : (∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p, ∑ h₃ : ZMod p,
        f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
        f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) =
      ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
        (f x * f (x + h₃)) * (f (x + h₁) * f (x + h₁ + h₃)) *
        (f (x + h₂) * f (x + h₂ + h₃)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h₃)) := by
    calc _ = ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₃ : ZMod p, ∑ h₂ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun h₁ _ => Finset.sum_comm
      _ = ∑ x : ZMod p, ∑ h₃ : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) :=
          Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ h₃ : ZMod p, ∑ x : ZMod p, ∑ h₁ : ZMod p, ∑ h₂ : ZMod p,
          f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) *
          f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃) := Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun x _ =>
            Finset.sum_congr rfl fun h₁ _ => Finset.sum_congr rfl fun h₂ _ => ?_
          ring
  rw [reorder, Finset.mul_sum]
  refine Finset.sum_le_sum fun h _ => ?_
  have hg : ∀ x, |f x * f (x + h)| ≤ 1 := fun x => by
    rw [abs_mul]; exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h))
  have := U2_le (fun x => f x * f (x + h)) hg (ξ h) (fun θ => hξ h θ)
  try simp only at this
  calc _ = ∑ x, ∑ h₁, ∑ h₂, f x * f (x + h) * (f (x + h₁) * f (x + h₁ + h)) *
          (f (x + h₂) * f (x + h₂ + h)) * (f (x + h₁ + h₂) * f (x + h₁ + h₂ + h)) := rfl
    _ ≤ _ := this


lemma B1 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ h, ‖A f h (ξ h)‖ ^ 2) ^ 2 ≤
      (p : ℝ) * ∑ x, ‖∑ h, (f (x + h) : ℂ) * conj (A f h (ξ h)) * e (x * ξ h)‖ ^ 2 := by
  set S := ∑ h, ‖A f h (ξ h)‖ ^ 2 with hSdef
  set B : ZMod p → ℂ := fun x => ∑ h, (f (x + h) : ℂ) * conj (A f h (ξ h)) * e (x * ξ h) with hB
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun h _ => by positivity
  have hS : (S : ℂ) = ∑ x, (f x : ℂ) * B x := by
    calc (S : ℂ) = ∑ h, A f h (ξ h) * conj (A f h (ξ h)) := by
          rw [hSdef, Complex.ofReal_sum]; simp_rw [normsq_cast]
      _ = ∑ h, ∑ x, (f x : ℂ) * ((f (x + h) : ℂ) * conj (A f h (ξ h)) * e (x * ξ h)) := by
          refine Finset.sum_congr rfl fun h _ => ?_
          generalize conj (A f h (ξ h)) = c
          unfold A
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => ?_
          push_cast; ring
      _ = ∑ x, (f x : ℂ) * B x := by
          rw [Finset.sum_comm]; simp_rw [hB, Finset.mul_sum]
  have h1 : S ≤ ∑ x, |f x| * ‖B x‖ := by
    have : S = ‖(S : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hS0]
    rw [this, hS]
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have h2 : (∑ x, |f x| * ‖B x‖) ^ 2 ≤ (∑ x, |f x| ^ 2) * ∑ x, ‖B x‖ ^ 2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h3 : ∑ x, |f x| ^ 2 ≤ (p : ℝ) := by
    simp_rw [sq_abs]; exact sum_one_le f hf
  calc S ^ 2 ≤ (∑ x, |f x| * ‖B x‖) ^ 2 := pow_le_pow_left₀ hS0 h1 2
    _ ≤ (∑ x, |f x| ^ 2) * ∑ x, ‖B x‖ ^ 2 := h2
    _ ≤ (p : ℝ) * ∑ x, ‖B x‖ ^ 2 := by
        gcongr

lemma B2 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) (c : ZMod p → ℂ) :
    ∑ x, ‖∑ h, (f (x + h) : ℂ) * c h * e (x * ξ h)‖ ^ 2 ≤
      ∑ h, ∑ l, ‖c h‖ * ‖c l‖ *
        ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ := by
  set X := ∑ x, ‖∑ h, (f (x + h) : ℂ) * c h * e (x * ξ h)‖ ^ 2 with hXdef
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun h _ => by positivity
  have hX : (X : ℂ) = ∑ h, ∑ l, (c h * conj (c l)) *
      ∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l)) := by
    rw [hXdef, Complex.ofReal_sum]
    simp_rw [normsq_cast, map_sum, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, map_mul, Complex.conj_ofReal, e_conj, mul_sub, sub_eq_add_neg, e_add]
    push_cast; ring
  have : X = ‖(X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hX0]
  rw [this, hX]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun h _ => ?_)
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [norm_mul, norm_mul, Complex.norm_conj]

lemma B3 (M : ZMod p → ℝ) (d : ZMod p → ZMod p → ℝ) :
    (∑ h, ∑ l, M h * M l * d h l) ^ 2 ≤ (∑ h, M h ^ 2) ^ 2 * ∑ h, ∑ l, d h l ^ 2 := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ZMod p × ZMod p))
    (fun r => M r.1 * M r.2) (fun r => d r.1 r.2)
  simp only [Finset.univ_product_univ.symm, Finset.sum_product] at h1
  have h2 : ∑ h, ∑ l, (M h * M l) ^ 2 = (∑ h, M h ^ 2) ^ 2 := by
    rw [sq (∑ h, M h ^ 2), Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [← h2]; exact h1

lemma D_shift (f : ZMod p → ℝ) (h m θ : ZMod p) :
    ‖∑ x, ((f (x + h) * f (x + (h + m)) : ℝ) : ℂ) * e (x * θ)‖ = ‖A f m θ‖ := by
  have : ∑ x, ((f (x + h) * f (x + (h + m)) : ℝ) : ℂ) * e (x * θ) = e (-h * θ) * A f m θ := by
    unfold A
    rw [sum_shift (-h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have e1 : -h + y + h = y := by ring
    have e2 : -h + y + (h + m) = y + m := by ring
    rw [e1, e2, add_mul, e_add]; ring
  rw [this, norm_mul, e_norm, one_mul]

lemma B4 (f : ZMod p → ℝ) (ξ : ZMod p → ZMod p) :
    ∑ h, ∑ l, ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ ^ 2 =
      ∑ m, ∑ h, ‖A f m (ξ h - ξ (h + m))‖ ^ 2 := by
  rw [Finset.sum_comm (f := fun m h => ‖A f m (ξ h - ξ (h + m))‖ ^ 2)]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [sum_shift h (fun l => ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ ^ 2)]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [D_shift]


lemma B5 (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (φ : ZMod p → ZMod p) (m : ZMod p) :
    (∑ h, ‖A f m (φ h)‖ ^ 2) ^ 2 ≤
      (p : ℝ) ^ 4 * ∑ i, ∑ j, (if φ i = φ j then (1 : ℝ) * 1 else 0) := by
  set a : ZMod p → ℝ := fun y => f y * f (y + m) with ha
  set W : ZMod p → ℂ := fun d => ∑ i, (((fun _ => (1 : ℝ)) i : ℝ) : ℂ) * e (φ i * d) with hW
  set T := ∑ h, ‖A f m (φ h)‖ ^ 2 with hTdef
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun h _ => by positivity
  have ha1 : ∀ y, |a y| ≤ 1 := fun y => by
    simp only [ha]; rw [abs_mul]; exact mul_le_one₀ (hf y) (abs_nonneg _) (hf (y + m))
  have hTc : (T : ℂ) = ∑ y, ∑ y', ((a y * a y' : ℝ) : ℂ) * W (y - y') := by
    rw [hTdef, Complex.ofReal_sum]
    have hx : ∀ h, ((‖A f m (φ h)‖ ^ 2 : ℝ) : ℂ) =
        ∑ y, ∑ y', ((a y * a y' : ℝ) : ℂ) * e ((y - y') * φ h) :=
      fun h => norm_sq_expand a (fun x => x) (φ h)
    simp_rw [hx]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    rw [hW, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm (y - y')]; simp
  set Sg := ∑ d, ‖W d‖ with hSg
  have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun d _ => norm_nonneg _
  have hT1 : T ≤ (p : ℝ) * Sg := by
    have : T = ‖(T : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hT0]
    rw [this, hTc]
    calc ‖∑ y, ∑ y', ((a y * a y' : ℝ) : ℂ) * W (y - y')‖
        ≤ ∑ y, ∑ y', ‖W (y - y')‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y' _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
          have h1 : |a y| * |a y'| ≤ 1 := mul_le_one₀ (ha1 y) (abs_nonneg _) (ha1 y')
          calc |a y| * |a y'| * ‖W (y - y')‖ ≤ 1 * ‖W (y - y')‖ :=
                mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
            _ = ‖W (y - y')‖ := one_mul _
      _ = ∑ _y : ZMod p, Sg := by
          refine Finset.sum_congr rfl fun y _ => ?_
          exact Equiv.sum_comp (Equiv.subLeft y) (fun d => ‖W d‖)
      _ = (p : ℝ) * Sg := by simp [Finset.card_univ, ZMod.card]
  have hSg2 : Sg ^ 2 ≤ (p : ℝ) * ∑ d, ‖W d‖ ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p))) (f := fun d => ‖W d‖)
    simpa [Finset.card_univ, ZMod.card] using this
  have hpar : ∑ d, ‖W d‖ ^ 2 = (p : ℝ) * ∑ i, ∑ j, (if φ i = φ j then (1 : ℝ) * 1 else 0) :=
    sum_norm_sq_char (fun _ => (1 : ℝ)) φ
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  calc T ^ 2 ≤ ((p : ℝ) * Sg) ^ 2 := pow_le_pow_left₀ hT0 hT1 2
    _ = (p : ℝ) ^ 2 * Sg ^ 2 := by ring
    _ ≤ (p : ℝ) ^ 2 * ((p : ℝ) * ∑ d, ‖W d‖ ^ 2) := by gcongr
    _ = (p : ℝ) ^ 4 * ∑ i, ∑ j, (if φ i = φ j then (1 : ℝ) * 1 else 0) := by rw [hpar]; ring

lemma B7 (ξ : ZMod p → ZMod p) :
    ∑ m, ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m) then (1 : ℝ) * 1 else 0) =
      ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  rw [Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_one]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  -- left: ∑ m ∑ i ∑ j  →  ∑ i ∑ j ∑ m
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  -- right: ∑ r2 ∑ r3 ∑ r4 → ∑ r3 ∑ r4 ∑ r2
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)))
    (t := (Finset.univ : Finset (ZMod p)))
    (f := fun r2 r3 => ∑ r4 : ZMod p,
      if i + r2 = r3 + r4 ∧ ξ i + ξ r2 = ξ r3 + ξ r4 then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  rw [sum_shift (-i) (fun m => if ξ i - ξ (i + m) = ξ j - ξ (j + m) then (1 : ℝ) else 0)]
  refine Finset.sum_congr rfl fun r4 _ => ?_
  rw [Finset.sum_eq_single (j + r4 - i)]
  · have e1 : i + (-i + r4) = r4 := by ring
    have e2 : j + (-i + r4) = j + r4 - i := by ring
    have e3 : i + (j + r4 - i) = j + r4 := by ring
    simp only [e1, e2, e3, true_and, sub_eq_sub_iff_add_eq_add]
  · intro b _ hb
    rw [if_neg]
    rintro ⟨h1, _⟩
    apply hb
    rw [← h1]; ring
  · intro h; exact absurd (Finset.mem_univ _) h


lemma partB (f : ZMod p → ℝ) (hf : ∀ x, |f x| ≤ 1) (ξ : ZMod p → ZMod p) :
    (∑ h, ‖A f h (ξ h)‖ ^ 2) ^ 4 ≤
      (p : ℝ) ^ 9 *
        ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) := by
  set S := ∑ h, ‖A f h (ξ h)‖ ^ 2 with hSdef
  set X := ∑ x, ‖∑ h, (f (x + h) : ℂ) * conj (A f h (ξ h)) * e (x * ξ h)‖ ^ 2 with hXdef
  set Y := ∑ h, ∑ l, ‖A f h (ξ h)‖ * ‖A f l (ξ l)‖ *
        ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ with hYdef
  set T := ∑ h, ∑ l, ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖ ^ 2
    with hTdef
  set Q := ((((Finset.univ : Finset (ZMod p × ZMod p × ZMod p × ZMod p)).filter
          (fun r => r.1 + r.2.1 = r.2.2.1 + r.2.2.2 ∧
            ξ r.1 + ξ r.2.1 = ξ r.2.2.1 + ξ r.2.2.2)).card : ℕ) : ℝ) with hQdef
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun h _ => by positivity
  have hX0 : 0 ≤ X := Finset.sum_nonneg fun h _ => by positivity
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun l _ => by positivity
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  have k1 : S ^ 2 ≤ (p : ℝ) * X := B1 f hf ξ
  have k2 : X ≤ Y := by
    have := B2 f ξ (fun h => conj (A f h (ξ h)))
    simp only [Complex.norm_conj] at this
    exact this
  have k3 : Y ^ 2 ≤ S ^ 2 * T :=
    B3 (fun h => ‖A f h (ξ h)‖)
      (fun h l => ‖∑ x, ((f (x + h) * f (x + l) : ℝ) : ℂ) * e (x * (ξ h - ξ l))‖)
  have k4 : T ^ 2 ≤ (p : ℝ) ^ 5 * Q := by
    rw [hTdef, B4, hQdef, ← B7 ξ]
    set C : ZMod p → ℝ := fun m =>
      ∑ i, ∑ j, (if ξ i - ξ (i + m) = ξ j - ξ (j + m) then (1 : ℝ) * 1 else 0) with hC
    have h5 : ∀ m, (∑ h, ‖A f m (ξ h - ξ (h + m))‖ ^ 2) ^ 2 ≤ (p : ℝ) ^ 4 * C m :=
      fun m => B5 f hf (fun h => ξ h - ξ (h + m)) m
    have h6 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (ZMod p)))
      (f := fun m => ∑ h, ‖A f m (ξ h - ξ (h + m))‖ ^ 2)
    simp only [Finset.card_univ, ZMod.card] at h6
    calc (∑ m, ∑ h, ‖A f m (ξ h - ξ (h + m))‖ ^ 2) ^ 2
        ≤ (p : ℝ) * ∑ m, (∑ h, ‖A f m (ξ h - ξ (h + m))‖ ^ 2) ^ 2 := h6
      _ ≤ (p : ℝ) * ∑ m, (p : ℝ) ^ 4 * C m := by
          gcongr with m
          exact h5 m
      _ = (p : ℝ) ^ 5 * ∑ m, C m := by rw [← Finset.mul_sum]; ring
  have k5 : S ^ 4 ≤ (p : ℝ) ^ 2 * S ^ 2 * T := by
    have hXY : X ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ hX0 k2 2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) * X) ^ 2 := pow_le_pow_left₀ (by positivity) k1 2
      _ = (p : ℝ) ^ 2 * X ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 2 * Y ^ 2 := by gcongr
      _ ≤ (p : ℝ) ^ 2 * (S ^ 2 * T) := by gcongr
      _ = (p : ℝ) ^ 2 * S ^ 2 * T := by ring
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    positivity
  · have k6 : S ^ 2 ≤ (p : ℝ) ^ 2 * T := by
      have hS2 : 0 < S ^ 2 := by positivity
      have : S ^ 2 * S ^ 2 ≤ ((p : ℝ) ^ 2 * T) * S ^ 2 := by
        calc S ^ 2 * S ^ 2 = S ^ 4 := by ring
          _ ≤ (p : ℝ) ^ 2 * S ^ 2 * T := k5
          _ = ((p : ℝ) ^ 2 * T) * S ^ 2 := by ring
      exact le_of_mul_le_mul_right this hS2
    calc S ^ 4 = (S ^ 2) ^ 2 := by ring
      _ ≤ ((p : ℝ) ^ 2 * T) ^ 2 := pow_le_pow_left₀ (by positivity) k6 2
      _ = (p : ℝ) ^ 4 * T ^ 2 := by ring
      _ ≤ (p : ℝ) ^ 4 * ((p : ℝ) ^ 5 * Q) := by gcongr
      _ = (p : ℝ) ^ 9 * Q := by ring

end U3SpectralStep

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R2.H3 := by
  intro p _ f hf
  have hex : ∀ h : ZMod p, ∃ θ₀ : ZMod p,
      ∀ θ, ‖U3SpectralStep.A f h θ‖ ≤ ‖U3SpectralStep.A f h θ₀‖ :=
    fun h => Finite.exists_max _
  choose ξ hξ using hex
  refine ⟨ξ, ?_, ?_⟩
  · simp only [U3SpectralStep.e_exp]
    exact U3SpectralStep.partA f hf ξ hξ
  · simp only [U3SpectralStep.e_exp]
    exact U3SpectralStep.partB f hf ξ
