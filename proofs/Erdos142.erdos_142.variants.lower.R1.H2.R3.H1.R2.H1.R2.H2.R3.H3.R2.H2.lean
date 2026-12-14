import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3_H3_R2

/-!
# Proof of Unconditional U^4 Parseval and Fourier-Bias Bound (`R1.H2.R3.H1.R1.H1.R1.H1.R1.H2.R3.H2`)

For any `q ≥ 1` and any real-valued function `f : ZMod q → ℝ` with `|f x| ≤ 1`, there exists
`ξ : ZMod q → ZMod q → ZMod q` such that the unnormalized Gowers `U^4` sum is bounded by
`q * ∑ h₁ h₂, |∑ x, Δ_{h₁, h₂} f(x) e(x ξ(h₁, h₂) / q)|^2`.
-/

open Finset

namespace OMA.P_GowersU4_H2

noncomputable def chi (q : ℕ) (t : ZMod q) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((t.val : ℕ) : ℂ) / (q : ℂ))

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.norm_def, Real.sq_sqrt (Complex.normSq_nonneg z)]

private lemma chi_zero (q : ℕ) : chi q 0 = 1 := by
  simp [chi]

private lemma chi_add (q : ℕ) [NeZero q] (a b : ZMod q) :
    chi q (a + b) = chi q a * chi q b := by
  have hq : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  let m : ℕ := (a.val + b.val) / q
  have hnat : (a + b).val + q * m = a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_add_div (a.val + b.val) q
  have hC : (((a + b).val : ℕ) : ℂ) + (q : ℂ) * (m : ℂ) =
      ((a.val : ℕ) : ℂ) + ((b.val : ℕ) : ℂ) := by
    exact_mod_cast hnat
  have harg :
      2 * Real.pi * Complex.I * (((a + b).val : ℕ) : ℂ) / (q : ℂ) =
      2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) +
      2 * Real.pi * Complex.I * ((b.val : ℕ) : ℂ) / (q : ℂ) +
      ((-(m : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    apply mul_right_cancel₀ hq
    rw [div_mul_cancel₀ _ hq, add_mul, add_mul, div_mul_cancel₀ _ hq, div_mul_cancel₀ _ hq]
    push_cast
    linear_combination 2 * Real.pi * Complex.I * hC
  rw [chi, chi, chi, harg, Complex.exp_add, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I,
    mul_one]

private lemma norm_chi (q : ℕ) [NeZero q] (a : ZMod q) : ‖chi q a‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * ((a.val : ℕ) : ℂ) / (q : ℂ) =
      (((2 * Real.pi * (a.val : ℝ) / (q : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [chi, heq, Complex.norm_exp_ofReal_mul_I]

private lemma star_chi (q : ℕ) [NeZero q] (a : ZMod q) : star (chi q a) = chi q (-a) := by
  have h1 : chi q a * star (chi q a) = 1 := by
    rw [mul_star_eq_norm_sq, norm_chi, one_pow, Complex.ofReal_one]
  have h2 : chi q a * chi q (-a) = 1 := by
    rw [← chi_add, add_neg_cancel, chi_zero]
  have hne : chi q a ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  exact mul_left_cancel₀ hne (h1.trans h2.symm)

private lemma chi_ne_one (q : ℕ) [NeZero q] {c : ZMod q} (hc : c ≠ 0) : chi q c ≠ 1 := by
  intro h1
  rw [chi, Complex.exp_eq_one_iff] at h1
  obtain ⟨n, hn⟩ := h1
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hmul : ((c.val : ℕ) : ℂ) * (2 * Real.pi * Complex.I) =
      ((n : ℂ) * (q : ℂ)) * (2 * Real.pi * Complex.I) := by
    have h2 : 2 * Real.pi * Complex.I * ((c.val : ℕ) : ℂ) =
        (n : ℂ) * (2 * Real.pi * Complex.I) * (q : ℂ) := by
      have := congrArg (· * (q : ℂ)) hn
      simpa [div_mul_cancel₀ _ hqC] using this
    linear_combination h2
  have heqC : ((c.val : ℕ) : ℂ) = (n : ℂ) * (q : ℂ) := mul_right_cancel₀ hpi hmul
  have heqR : (c.val : ℝ) = (n : ℝ) * (q : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    exact heqC
  have hcpos : 0 < c.val := Nat.pos_of_ne_zero (fun h => hc ((ZMod.val_eq_zero c).mp h))
  have hclt : c.val < q := ZMod.val_lt c
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hnpos : (0 : ℝ) < (n : ℝ) := by nlinarith [show (0 : ℝ) < (c.val : ℝ) by exact_mod_cast hcpos]
  have hnlt : (n : ℝ) < 1 := by nlinarith [show (c.val : ℝ) < (q : ℝ) by exact_mod_cast hclt]
  have hn1 : 0 < n := by exact_mod_cast hnpos
  have hn2 : n < 1 := by exact_mod_cast hnlt
  omega

private lemma sum_chi_mul (q : ℕ) [NeZero q] (c : ZMod q) :
    ∑ x : ZMod q, chi q (x * c) = if c = 0 then (q : ℂ) else 0 := by
  by_cases hc : c = 0
  · subst hc
    simp [chi_zero, ZMod.card]
  · simp only [hc, ite_false]
    have hshift : (∑ x : ZMod q, chi q (x * c)) = ∑ x : ZMod q, chi q ((x + 1) * c) :=
      (Equiv.sum_comp (Equiv.addRight (1 : ZMod q)) (fun x : ZMod q => chi q (x * c))).symm
    have hfactor : (∑ x : ZMod q, chi q ((x + 1) * c)) =
        (∑ x : ZMod q, chi q (x * c)) * chi q c := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [add_mul, one_mul, chi_add]
    have hzero : (∑ x : ZMod q, chi q (x * c)) * (chi q c - 1) = 0 := by
      linear_combination -(hshift.trans hfactor)
    rcases mul_eq_zero.mp hzero with h | h
    · exact h
    · exact False.elim (chi_ne_one q hc (sub_eq_zero.mp h))

noncomputable def hat (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) : ℂ :=
  ∑ x : ZMod q, (g x : ℂ) * chi q (x * r)

private lemma norm_hat_sq_expand (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (r : ZMod q) :
    ((‖hat q g r‖ ^ 2 : ℝ) : ℂ) =
      ∑ x : ZMod q, ∑ y : ZMod q, (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y)) := by
  rw [← mul_star_eq_norm_sq, hat, star_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, star_chi]
  have harg : x * r + -(y * r) = r * (x - y) := by ring
  rw [← harg, chi_add]
  ring

private lemma parseval_sq (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖hat q g r‖ ^ 2 = (q : ℝ) * ∑ x : ZMod q, g x ^ 2 := by
  have hC : ((∑ r : ZMod q, ‖hat q g r‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ x : ZMod q, g x ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    simp_rw [norm_hat_sq_expand]
    rw [Finset.sum_comm]
    calc
      ∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q, (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y))
          = ∑ x : ZMod q, ∑ y : ZMod q, ∑ r : ZMod q,
              (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : ZMod q, ∑ y : ZMod q,
            (g x : ℂ) * (g y : ℂ) * (if x - y = 0 then (q : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [← Finset.mul_sum, sum_chi_mul]
      _ = ∑ x : ZMod q, (q : ℂ) * (g x : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun x _ => ?_
            have hcond : ∀ y : ZMod q, (x - y = 0) ↔ (y = x) := fun y => by
              rw [sub_eq_zero, eq_comm]
            simp_rw [hcond]
            simp
            ring
      _ = (q : ℂ) * ∑ x : ZMod q, (g x : ℂ) ^ 2 := by rw [← Finset.mul_sum]
      _ = (((q : ℝ) * ∑ x : ZMod q, g x ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  exact Complex.ofReal_injective hC

private lemma parseval_fourth (q : ℕ) [NeZero q] (g : ZMod q → ℝ) :
    ∑ r : ZMod q, ‖hat q g r‖ ^ 4 =
      (q : ℝ) * ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
  have hC : ((∑ r : ZMod q, ‖hat q g r‖ ^ 4 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) : ℝ) : ℂ) := by
    have h4 (r : ZMod q) : ((‖hat q g r‖ ^ 4 : ℝ) : ℂ) =
        ((‖hat q g r‖ ^ 2 : ℝ) : ℂ) * ((‖hat q g r‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [Complex.ofReal_sum]
    simp_rw [h4, norm_hat_sq_expand]
    have hexp (r : ZMod q) :
        (∑ x : ZMod q, ∑ y : ZMod q, (g x : ℂ) * (g y : ℂ) * chi q (r * (x - y))) *
        (∑ z : ZMod q, ∑ w : ZMod q, (g z : ℂ) * (g w : ℂ) * chi q (r * (z - w))) =
        ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
          (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ) * chi q (r * (x - y + z - w)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have harg : r * (x - y) + r * (z - w) = r * (x - y + z - w) := by ring
      rw [← harg, chi_add]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc
      ∑ x : ZMod q, ∑ r : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
          (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ) * chi q (r * (x - y + z - w))
          = ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q, ∑ w : ZMod q,
              (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g w : ℂ) *
                (∑ r : ZMod q, chi q (r * (x - y + z - w))) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun w _ => by rw [← Finset.mul_sum]
      _ = ∑ x : ZMod q, ∑ y : ZMod q, ∑ z : ZMod q,
            (q : ℂ) * ((g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g (x - y + z) : ℂ)) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
              Finset.sum_congr rfl fun z _ => ?_
            have hcond : ∀ w : ZMod q, (x - y + z - w = 0) ↔ (w = x - y + z) := fun w => by
              constructor <;> intro h <;> linear_combination -h
            simp_rw [sum_chi_mul, hcond]
            simp
            ring
      _ = (q : ℂ) * ∑ y : ZMod q, ∑ x : ZMod q, ∑ z : ZMod q,
            (g x : ℂ) * (g y : ℂ) * (g z : ℂ) * (g (x - y + z) : ℂ) := by
            simp_rw [← Finset.mul_sum]
            rw [Finset.sum_comm]
      _ = (q : ℂ) * ∑ y : ZMod q, ∑ h₃ : ZMod q, ∑ h₄ : ZMod q,
            (g y : ℂ) * (g (y + h₃) : ℂ) * (g (y + h₄) : ℂ) * (g (y + h₃ + h₄) : ℂ) := by
            congr 1
            refine Finset.sum_congr rfl fun y _ => ?_
            symm
            refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun h₃ => ?_
            refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun h₄ => ?_
            change (g y : ℂ) * (g (y + h₃) : ℂ) * (g (y + h₄) : ℂ) * (g (y + h₃ + h₄) : ℂ) =
              (g (y + h₃) : ℂ) * (g y : ℂ) * (g (y + h₄) : ℂ) * (g (y + h₃ - y + (y + h₄)) : ℂ)
            have heq : y + h₃ - y + (y + h₄) = y + h₃ + h₄ := by ring
            rw [heq]
            ring
      _ = (((q : ℝ) * ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
            g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) : ℝ) : ℂ) := by
            push_cast
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_comm
  exact Complex.ofReal_injective hC

private lemma pointwise_bound (q : ℕ) [NeZero q] (g : ZMod q → ℝ) (hg : ∀ x, |g x| ≤ 1) :
    ∃ r₀ : ZMod q,
      (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)) ≤
      (q : ℝ) * ‖hat q g r₀‖ ^ 2 := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod q))
    (fun r => ‖hat q g r‖ ^ 2) Finset.univ_nonempty
  refine ⟨r₀, ?_⟩
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsq_le : ∑ x : ZMod q, g x ^ 2 ≤ (q : ℝ) := by
    calc
      ∑ x : ZMod q, g x ^ 2 ≤ ∑ _x : ZMod q, (1 : ℝ) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hx := abs_le.mp (hg x)
        nlinarith
      _ = (q : ℝ) := by simp [ZMod.card]
  have h4_le : ∑ r : ZMod q, ‖hat q g r‖ ^ 4 ≤ ‖hat q g r₀‖ ^ 2 * ∑ r : ZMod q, ‖hat q g r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    have hmax : ‖hat q g r‖ ^ 2 ≤ ‖hat q g r₀‖ ^ 2 := hr₀ r (Finset.mem_univ r)
    have hnn : 0 ≤ ‖hat q g r‖ ^ 2 := sq_nonneg _
    have hrew : ‖hat q g r‖ ^ 4 = ‖hat q g r‖ ^ 2 * ‖hat q g r‖ ^ 2 := by ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hmax hnn
  have hkey : (q : ℝ) * ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
      g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) ≤ (q : ℝ) * ((q : ℝ) * ‖hat q g r₀‖ ^ 2) := by
    calc
      (q : ℝ) * ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄)
          = ∑ r : ZMod q, ‖hat q g r‖ ^ 4 := (parseval_fourth q g).symm
      _ ≤ ‖hat q g r₀‖ ^ 2 * ∑ r : ZMod q, ‖hat q g r‖ ^ 2 := h4_le
      _ = ‖hat q g r₀‖ ^ 2 * ((q : ℝ) * ∑ x : ZMod q, g x ^ 2) := by rw [parseval_sq]
      _ ≤ ‖hat q g r₀‖ ^ 2 * ((q : ℝ) * (q : ℝ)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq_le hqpos.le) (sq_nonneg _)
      _ = (q : ℝ) * ((q : ℝ) * ‖hat q g r₀‖ ^ 2) := by ring
  exact le_of_mul_le_mul_left hkey hqpos

end OMA.P_GowersU4_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H2_R3_H3_R2.H2 := by
  intro q _ f hf
  have hpoint : ∀ h₁ h₂ : ZMod q, ∃ r₀ : ZMod q,
      (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
        (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
        (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
        ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
        (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) ≤
      (q : ℝ) *
        ‖∑ x : ZMod q, ((f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (((x * r₀).val : ℕ) : ℂ) / (q : ℂ))‖ ^ 2 := by
    intro h₁ h₂
    let g : ZMod q → ℝ := fun x => f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)
    have hg : ∀ x, |g x| ≤ 1 := by
      intro x
      dsimp only [g]
      have h1 : |f x * f (x + h₁)| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ (hf x) (abs_nonneg _) (hf (x + h₁))
      have h2 : |f x * f (x + h₁) * f (x + h₂)| ≤ 1 := by
        rw [abs_mul]
        exact mul_le_one₀ h1 (abs_nonneg _) (hf (x + h₂))
      rw [abs_mul]
      exact mul_le_one₀ h2 (abs_nonneg _) (hf (x + h₁ + h₂))
    obtain ⟨r₀, hr₀⟩ := OMA.P_GowersU4_H2.pointwise_bound q g hg
    refine ⟨r₀, ?_⟩
    have hmatch :
        (∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          (f x * f (x + h₁) * f (x + h₂) * f (x + h₁ + h₂)) *
          (f (x + h₃) * f (x + h₁ + h₃) * f (x + h₂ + h₃) * f (x + h₁ + h₂ + h₃)) *
          ((f (x + h₄) * f (x + h₁ + h₄) * f (x + h₂ + h₄) * f (x + h₁ + h₂ + h₄)) *
          (f (x + h₃ + h₄) * f (x + h₁ + h₃ + h₄) * f (x + h₂ + h₃ + h₄) * f (x + h₁ + h₂ + h₃ + h₄)))) =
        ∑ h₃ : ZMod q, ∑ h₄ : ZMod q, ∑ x : ZMod q,
          g x * g (x + h₃) * g (x + h₄) * g (x + h₃ + h₄) := by
      refine Finset.sum_congr rfl fun h₃ _ => Finset.sum_congr rfl fun h₄ _ =>
        Finset.sum_congr rfl fun x _ => ?_
      dsimp only [g]
      have e1 : x + h₃ + h₁ = x + h₁ + h₃ := by ring
      have e2 : x + h₃ + h₂ = x + h₂ + h₃ := by ring
      have e3 : x + h₃ + h₁ + h₂ = x + h₁ + h₂ + h₃ := by ring
      have e4 : x + h₄ + h₁ = x + h₁ + h₄ := by ring
      have e5 : x + h₄ + h₂ = x + h₂ + h₄ := by ring
      have e6 : x + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₄ := by ring
      have e7 : x + h₃ + h₄ + h₁ = x + h₁ + h₃ + h₄ := by ring
      have e8 : x + h₃ + h₄ + h₂ = x + h₂ + h₃ + h₄ := by ring
      have e9 : x + h₃ + h₄ + h₁ + h₂ = x + h₁ + h₂ + h₃ + h₄ := by ring
      rw [e9, e8, e7, e6, e5, e4, e3, e2, e1]
      ring
    rw [hmatch]
    simpa only [OMA.P_GowersU4_H2.hat, OMA.P_GowersU4_H2.chi, g] using hr₀
  choose ξ hξ using hpoint
  refine ⟨ξ, ?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun h₂ _ => hξ h₁ h₂
