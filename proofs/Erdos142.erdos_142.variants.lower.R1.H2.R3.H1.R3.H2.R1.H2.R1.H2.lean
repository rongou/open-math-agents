import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R1
import Mathlib
open Finset ZMod Complex Equiv

/-!
# A Gowers norm is controlled by Fourier coefficients of derivatives

Step H1 of reduction R1.H2.R2.H1.R3.H2.R1.H2.R3 of Erdős 142 (reduction by @DPS0340): for a prime p,
the U^5 cube sum of a 1-bounded f on ZMod p (written with iterated derivatives g1, ..., g4)
is at most p times the sum over h₁, h₂, h₃ of the squared Fourier coefficient, at a frequency
ξ(h₁, h₂, h₃), of the third derivative g3 h₁ h₂ h₃.
A classical identity-plus-Parseval argument, formalized here.

Proof. Let e be the standard additive character of ZMod p (`stdAddChar`, which is the
exponential in the statement, `e_exp`). For a 1-bounded real G put F(ξ) = Σ_x G(x) e(x ξ).
Orthogonality of characters gives Parseval, Σ_ξ |Σ_a c(a) e(a ξ)|² = p Σ_a c(a)² (`parseval`).
Since |F(ξ)|² = Σ_a c(a) e(a ξ) with c(a) = Σ_y G(y + a) G(y), this gives
Σ_ξ |F(ξ)|⁴ = p Σ_a c(a)² = p · U²(G), where U²(G) = Σ_{x,a,b} G(x) G(x+a) G(x+b) G(x+a+b).
Also Σ_ξ |F(ξ)|² = p Σ_x G(x)² ≤ p². Taking ξ₀ with |F(ξ₀)| largest,
p · U²(G) ≤ |F(ξ₀)|² p², so U²(G) ≤ p |F(ξ₀)|² (`u2_le`, `core2`). The step follows by applying
this to the derivatives of f and summing.
-/

namespace OMAFourier

open Finset

variable {p : ℕ} [Fact p.Prime]

/-- The standard additive character of ZMod p. -/
noncomputable def e (t : ZMod p) : ℂ := stdAddChar t

lemma e_add (s t : ZMod p) : e (s + t) = e s * e t := AddChar.map_add_eq_mul _ s t

lemma e_conj (t : ZMod p) : (starRingEnd ℂ) (e t) = e (-t) := by
  unfold e
  rw [AddChar.map_neg_eq_inv, inv_eq_conj (AddChar.norm_apply _ t)]

lemma e_sum (b : ZMod p) : ∑ x : ZMod p, e (x * b) = if b = 0 then (p : ℂ) else 0 := by
  unfold e
  rw [AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split_ifs with h
  · rfl
  · exact Nat.cast_zero

lemma e_exp (t : ZMod p) :
    e t = exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (p : ℂ)) := by
  unfold e
  rw [stdAddChar_apply, toCircle_apply]

lemma norm_sq_expand (c : ZMod p → ℝ) (ξ : ZMod p) :
    ((‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖ ^ 2 : ℝ) : ℂ)
      = ∑ a : ZMod p, ∑ b : ZMod p, ((c a * c b : ℝ) : ℂ) * e ((a - b) * ξ) := by
  rw [ofReal_pow, ← mul_conj', map_sum, sum_mul_sum]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [map_mul, conj_ofReal, e_conj, ofReal_mul,
    show (a - b) * ξ = a * ξ + -(b * ξ) by ring, e_add]
  ring

/-- Parseval for real coefficients. -/
lemma parseval (c : ZMod p → ℝ) :
    ∑ ξ : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖ ^ 2
      = (p : ℝ) * ∑ a : ZMod p, c a ^ 2 := by
  have h2 : ∀ a : ZMod p,
      ∑ ξ : ZMod p, ∑ b : ZMod p, ((c a * c b : ℝ) : ℂ) * e ((a - b) * ξ)
        = ((c a ^ 2 : ℝ) : ℂ) * (p : ℂ) := by
    intro a
    rw [sum_comm]
    have h3 : ∀ b : ZMod p, ∑ ξ : ZMod p, ((c a * c b : ℝ) : ℂ) * e ((a - b) * ξ)
        = ((c a * c b : ℝ) : ℂ) * (if a - b = 0 then (p : ℂ) else 0) := by
      intro b
      rw [← mul_sum]
      congr 1
      rw [show (∑ ξ : ZMod p, e ((a - b) * ξ)) = ∑ ξ : ZMod p, e (ξ * (a - b)) from
        sum_congr rfl (fun ξ _ => by rw [mul_comm])]
      exact e_sum (a - b)
    rw [sum_congr rfl (fun b _ => h3 b), sum_eq_single a]
    · rw [sub_self, if_pos rfl]
      push_cast
      ring
    · intro b _ hb
      rw [if_neg (sub_ne_zero.mpr (Ne.symm hb)), mul_zero]
    · intro h
      exact absurd (mem_univ a) h
  have hC : ((∑ ξ : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖ ^ 2 : ℝ) : ℂ)
      = (((p : ℝ) * ∑ a : ZMod p, c a ^ 2 : ℝ) : ℂ) := by
    rw [ofReal_sum, sum_congr rfl (fun ξ _ => norm_sq_expand c ξ),
      sum_comm, sum_congr rfl (fun a _ => h2 a), ← sum_mul]
    push_cast
    ring
  exact_mod_cast hC

/-- The U^2 sum of a 1-bounded function is at most p times its largest squared Fourier
coefficient. -/
theorem u2_le (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, g x * g (x + a) * g (x + b) * g (x + a + b)
        ≤ (p : ℝ) * ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  obtain ⟨c, hc⟩ : ∃ c : ZMod p → ℝ, c = fun a => ∑ y : ZMod p, g (y + a) * g y := ⟨_, rfl⟩
  have hca : ∀ a, c a = ∑ y : ZMod p, g (y + a) * g y := by
    intro a
    rw [hc]
  obtain ⟨ξ₀, -, hmax⟩ := exists_max_image (univ : Finset (ZMod p))
    (fun ξ => ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖) univ_nonempty
  refine ⟨ξ₀, ?_⟩
  have hexp : ∀ ξ : ZMod p, ∑ a : ZMod p, (c a : ℂ) * e (a * ξ)
      = ((‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [norm_sq_expand g ξ, sum_comm]
    have hl : ∑ a : ZMod p, (c a : ℂ) * e (a * ξ)
        = ∑ y : ZMod p, ∑ a : ZMod p, ((g (y + a) * g y : ℝ) : ℂ) * e (a * ξ) := by
      rw [sum_comm]
      refine sum_congr rfl (fun a _ => ?_)
      rw [hca a, ofReal_sum, sum_mul]
    rw [hl]
    refine sum_congr rfl (fun y _ => ?_)
    have h := Equiv.sum_comp (Equiv.addRight y)
      (fun x => ((g x * g y : ℝ) : ℂ) * e ((x - y) * ξ))
    simp only [coe_addRight, add_sub_cancel_right] at h
    rw [← h]
    refine sum_congr rfl (fun a _ => ?_)
    rw [add_comm y a]
  have hQ : ∀ ξ : ZMod p, ‖∑ a : ZMod p, (c a : ℂ) * e (a * ξ)‖
      = ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 := by
    intro ξ
    rw [hexp ξ, Complex.norm_of_nonneg (sq_nonneg _)]
  have h4 : ∑ ξ : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2) ^ 2
      = (p : ℝ) * ∑ a : ZMod p, c a ^ 2 := by
    rw [← parseval c]
    exact sum_congr rfl (fun ξ _ => by rw [hQ ξ])
  have h2 : ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2
      = (p : ℝ) * ∑ x : ZMod p, g x ^ 2 := parseval g
  have hg2 : ∑ x : ZMod p, g x ^ 2 ≤ (p : ℝ) := by
    have h : ∑ x : ZMod p, g x ^ 2 ≤ ∑ _x : ZMod p, (1 : ℝ) :=
      sum_le_sum (fun x _ => (sq_le_one_iff_abs_le_one (g x)).mpr (hg x))
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one] at h
    exact h
  have hS : ∑ a : ZMod p, c a ^ 2
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
        g x * g (x + a) * g (x + b) * g (x + a + b) := by
    rw [sum_comm]
    refine sum_congr rfl (fun a _ => ?_)
    rw [hca a, sq, sum_mul_sum]
    refine sum_congr rfl (fun x _ => ?_)
    have h := Equiv.sum_comp (Equiv.addLeft x) (fun z => g (x + a) * g x * (g (z + a) * g z))
    simp only [coe_addLeft] at h
    rw [← h]
    refine sum_congr rfl (fun b _ => ?_)
    rw [show x + b + a = x + a + b by ring]
    ring
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ₀)‖ ^ 2 := ⟨_, rfl⟩
  have hle : ∑ ξ : ZMod p, (‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2) ^ 2
      ≤ m * ∑ ξ : ZMod p, ‖∑ x : ZMod p, (g x : ℂ) * e (x * ξ)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum (fun ξ _ => ?_)
    rw [sq, hm]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hmax ξ (mem_univ ξ)) 2) (sq_nonneg _)
  rw [h4, h2, hS] at hle
  rw [← hm]
  have hm0 : 0 ≤ m := by
    rw [hm]
    exact sq_nonneg _
  have h5 : m * ((p : ℝ) * ∑ x : ZMod p, g x ^ 2) ≤ m * ((p : ℝ) * (p : ℝ)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg2 hp.le) hm0
  have h6 : (p : ℝ) * (∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
      g x * g (x + a) * g (x + b) * g (x + a + b)) ≤ (p : ℝ) * ((p : ℝ) * m) := by
    linarith
  exact le_of_mul_le_mul_left h6 hp

lemma rot3 (T : ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T a b x
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T a b x := by
  calc ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T a b x
      = ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p, T a b x :=
        sum_congr rfl (fun a _ => sum_comm)
    _ = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T a b x := sum_comm

lemma rot4 (T : ZMod p → ZMod p → ZMod p → ZMod p → ℝ) :
    ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, T x a b c
      = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T x a b c := by
  calc ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ c : ZMod p, T x a b c
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ c : ZMod p, ∑ b : ZMod p, T x a b c :=
        sum_congr rfl (fun x _ => sum_congr rfl (fun a _ => sum_comm))
    _ = ∑ x : ZMod p, ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T x a b c :=
        sum_congr rfl (fun x _ => sum_comm)
    _ = ∑ c : ZMod p, ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, T x a b c := sum_comm
    _ = ∑ c : ZMod p, ∑ a : ZMod p, ∑ x : ZMod p, ∑ b : ZMod p, T x a b c :=
        sum_congr rfl (fun c _ => sum_comm)
    _ = ∑ c : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, T x a b c :=
        sum_congr rfl (fun c _ => sum_congr rfl (fun a _ => sum_comm))

lemma dbound (g : ZMod p → ℝ) (hg : ∀ x, |g x| ≤ 1) (h x : ZMod p) : |g x * g (x + h)| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (hg x) (abs_nonneg _) (hg _)

/-- The form used by the steps: the sum over a, b, x of the product of G at x, x + a, x + b,
x + b + a is at most p times the square of one Fourier coefficient of G, written with the
exponential exp(2 pi i (x xi).val / p). -/
theorem core2 (G : ZMod p → ℝ) (hG : ∀ x, |G x| ≤ 1) :
    ∃ ξ : ZMod p,
      ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, (G x * G (x + a)) * (G (x + b) * G (x + b + a))
        ≤ (p : ℝ) * ‖∑ x : ZMod p, ((G x : ℝ) : ℂ) *
          exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
  obtain ⟨ξ, hξ⟩ := u2_le G hG
  refine ⟨ξ, ?_⟩
  calc ∑ a : ZMod p, ∑ b : ZMod p, ∑ x : ZMod p, (G x * G (x + a)) * (G (x + b) * G (x + b + a))
      = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p,
          (G x * G (x + a)) * (G (x + b) * G (x + b + a)) :=
        rot3 (fun a b x => (G x * G (x + a)) * (G (x + b) * G (x + b + a)))
    _ = ∑ x : ZMod p, ∑ a : ZMod p, ∑ b : ZMod p, G x * G (x + a) * G (x + b) * G (x + a + b) := by
        refine sum_congr rfl (fun x _ => sum_congr rfl (fun a _ =>
          sum_congr rfl (fun b _ => ?_)))
        rw [show x + b + a = x + a + b by ring]
        ring
    _ ≤ (p : ℝ) * ‖∑ x : ZMod p, (G x : ℂ) * e (x * ξ)‖ ^ 2 := hξ
    _ = (p : ℝ) * ‖∑ x : ZMod p, ((G x : ℝ) : ℂ) *
          exp (2 * Real.pi * Complex.I * (((x * ξ).val : ℕ) : ℂ) / (p : ℂ))‖ ^ 2 := by
        simp only [e_exp]

end OMAFourier

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R3_H2_R1_H2_R1.H2 := by
  intro p _ f hf g1 g2 g3 g4
  have hb1 : ∀ h₁ x, |g1 h₁ x| ≤ 1 := fun h₁ x => OMAFourier.dbound f hf h₁ x
  have hb2 : ∀ h₁ h₂ x, |g2 h₁ h₂ x| ≤ 1 := fun h₁ h₂ x =>
    OMAFourier.dbound (g1 h₁) (hb1 h₁) h₂ x
  have hb3 : ∀ h₁ h₂ h₃ x, |g3 h₁ h₂ h₃ x| ≤ 1 := fun h₁ h₂ h₃ x =>
    OMAFourier.dbound (g2 h₁ h₂) (hb2 h₁ h₂) h₃ x
  choose ξ hξ using fun h₁ h₂ h₃ : ZMod p => OMAFourier.core2 (g3 h₁ h₂ h₃) (hb3 h₁ h₂ h₃)
  refine ⟨ξ, ?_⟩
  rw [mul_sum]
  refine sum_le_sum (fun h₁ _ => ?_)
  rw [mul_sum]
  refine sum_le_sum (fun h₂ _ => ?_)
  rw [mul_sum]
  exact sum_le_sum (fun h₃ _ => hξ h₁ h₂ h₃)
