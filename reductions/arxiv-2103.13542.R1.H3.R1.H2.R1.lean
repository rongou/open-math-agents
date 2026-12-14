import OMAReductions.R_arxiv_2103_13542_R1_H3_R1
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
The merged reduction separates the moment range at k = 1. Here Sahay's
fourth-moment theorem can remove k = 2 from the range k > 1.
For k = 2, square the character sum and expand its squared norm. Terms
where all four characters coincide contribute positive fourth moments.
Cauchy–Schwarz bounds the cross terms containing distinct character
pairs. The remaining cross terms are correlations of squares of
distinct characters. The last hypothesis contains the remaining k.

The analytic inputs are Propositions 6.7 and 6.8 and Lemma 6.9 of Sahay,
Moments of the Hurwitz zeta function on the critical line,
arXiv:2103.13542v3. The character expansion uses the parent reduction's
lemmas on complex conjugation and continuity on the critical line.
-/

namespace OMA.R_arxiv_2103_13542_R1_H3_R1_H2_R1

open MeasureTheory Filter Asymptotics
open scoped BigOperators

/-- Individual fourth moments, with a positive leading coefficient. -/
def H1 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), ∃ c : ℝ, 0 < c ∧
    IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2*T), ‖χ.LFunction (1/2+t*Complex.I)‖^4)
      (fun T : ℝ => c * (T * Real.log T ^ 4))

/-- The squared norm of the product of distinct characters has order at most T log² T. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ ν : DirichletCharacter ℂ q), χ ≠ ν →
    (fun T : ℝ => ∫ t in T..(2*T),
      ‖χ.LFunction (1/2+t*Complex.I) * ν.LFunction (1/2+t*Complex.I)‖ ^ 2)
      =O[atTop] (fun T : ℝ => T * Real.log T ^ 2)

/-- The square cross term for distinct characters has order at most T log² T. -/
def H3 : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ ν : DirichletCharacter ℂ q), χ ≠ ν →
    (fun T : ℝ => ∫ t in T..(2*T),
      χ.LFunction (1/2+t*Complex.I) ^ 2 * star (ν.LFunction (1/2+t*Complex.I) ^ 2))
      =O[atTop] (fun T : ℝ => T * Real.log T ^ 2)

/-- The moments of order k > 1 with k distinct from 2. -/
def H4 : Prop :=
  ∀ (q : ℕ) [NeZero q] (a : ℕ), Nat.Coprime a q → ∀ k : ℝ, 1 < k → k ≠ 2 →
    ∃ c : ℝ, 0 < c ∧
      IsEquivalent atTop
        (fun T : ℝ => ∫ t in T..(2*T),
          ‖∑ χ : DirichletCharacter ℂ q, star (χ a) * χ.LFunction (1/2+t*Complex.I)‖^(2*k))
        (fun T : ℝ => c * (T * Real.log T ^ (k ^ 2)))

section

open OMA.R_arxiv_2103_13542_R1
  (mul_star_eq_sq_norm continuous_LFunction_line star_mul_self_eq_one
    isLittleO_ofReal isLittleO_of_ofReal)

/-- Every four-character term other than an individual fourth moment is lower order. -/
private def OffDiagonal : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ₁ χ₂ χ₃ χ₄ : DirichletCharacter ℂ q),
    ¬ (χ₂ = χ₁ ∧ χ₃ = χ₁ ∧ χ₄ = χ₁) →
      (fun T : ℝ => ∫ t in T..(2*T),
        (χ₁.LFunction (1/2+t*Complex.I) * χ₂.LFunction (1/2+t*Complex.I)) *
          star (χ₃.LFunction (1/2+t*Complex.I) * χ₄.LFunction (1/2+t*Complex.I)))
      =o[atTop] (fun T : ℝ => T * Real.log T ^ 4)

private noncomputable def line {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  χ.LFunction (1/2+t*Complex.I)

private noncomputable def scale (n : ℕ) (T : ℝ) := T * Real.log T ^ n

private noncomputable def energy (f : ℝ → ℂ) (T : ℝ) := ∫ t in T..(2*T), ‖f t‖ ^ 2

private noncomputable def corr (f g : ℝ → ℂ) (T : ℝ) := ∫ t in T..(2*T), f t * star (g t)

private theorem interval_cauchy (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    {a b : ℝ} (hab : a ≤ b) :
    ‖∫ t in a..b, f t * star (g t)‖ ≤
      Real.sqrt (∫ t in a..b, ‖f t‖ ^ 2) * Real.sqrt (∫ t in a..b, ‖g t‖ ^ 2) := by
  have hLp (u : ℝ → ℂ) (hu : Continuous u) :
      MemLp u (ENNReal.ofReal 2) (volume.restrict (Set.Ioc a b)) := by
    simpa using (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).2
      ((hu.norm.pow 2).intervalIntegrable a b).1
  calc
    _ ≤ ∫ t in a..b, ‖f t * star (g t)‖ :=
      intervalIntegral.norm_integral_le_integral_norm hab
    _ = ∫ t in a..b, ‖f t‖ * ‖g t‖ := by simp only [norm_mul, norm_star]
    _ ≤ _ := by
      simpa only [intervalIntegral.integral_of_le hab, Real.sqrt_eq_rpow, Real.rpow_two] using
        integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (hLp f hf) (hLp g hg)

private theorem scale_littleO (n : ℕ) : scale n =o[atTop] scale (n + 1) := by
  have hlog : (fun _ : ℝ => (1 : ℝ)) =o[atTop] Real.log :=
    (isLittleO_one_left_iff ℝ).2 (tendsto_norm_atTop_atTop.comp Real.tendsto_log_atTop)
  refine (hlog.mul_isBigO (isBigO_refl (scale n) atTop)).congr ?_ ?_
  · intro T
    simp
  · intro T
    simp only [scale, pow_succ]
    ring

private theorem sqrt_product_bigO (f g : ℝ → ℂ)
    (h2 : energy f =O[atTop] scale 2) (h4 : energy g =O[atTop] scale 4) :
    (fun T => Real.sqrt (energy f T) * Real.sqrt (energy g T)) =O[atTop] scale 3 := by
  have hT : ∀ᶠ T : ℝ in atTop, 1 ≤ T := eventually_ge_atTop 1
  have hscale (n : ℕ) : 0 ≤ᶠ[atTop] scale n := by
    filter_upwards [hT] with T hT
    exact mul_nonneg (zero_le_one.trans hT) (pow_nonneg (Real.log_nonneg hT) _)
  have hsqrt := (h2.rpow (by norm_num : 0 ≤ (1 : ℝ)/2) (hscale 2)).mul
    (h4.rpow (by norm_num : 0 ≤ (1 : ℝ)/2) (hscale 4))
  have hprod (T : ℝ) (hT : 1 ≤ T) :
      Real.sqrt (scale 2 T) * Real.sqrt (scale 4 T) = scale 3 T := by
    dsimp only [scale]
    have hT0 : 0 ≤ T := zero_le_one.trans hT
    have hlog : 0 ≤ Real.log T := Real.log_nonneg hT
    rw [Real.sqrt_mul hT0, Real.sqrt_mul hT0, Real.sqrt_sq hlog,
      show Real.log T ^ 4 = (Real.log T ^ 2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
    calc
      _ = (Real.sqrt T * Real.sqrt T) * (Real.log T * Real.log T^2) := by ring
      _ = _ := by rw [Real.mul_self_sqrt hT0]; ring
  simp only [← Real.sqrt_eq_rpow] at hsqrt
  exact hsqrt.congr' (EventuallyEq.rfl) (hT.mono fun T hT => hprod T hT)

private theorem corr_littleO (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g)
    (h : (energy f =O[atTop] scale 2 ∧ energy g =O[atTop] scale 4) ∨
         (energy g =O[atTop] scale 2 ∧ energy f =O[atTop] scale 4)) :
    corr f g =o[atTop] scale 4 := by
  have hB : (fun T => Real.sqrt (energy f T) * Real.sqrt (energy g T)) =O[atTop] scale 3 := by
    rcases h with ⟨hf2, hg4⟩ | ⟨hg2, hf4⟩
    · exact sqrt_product_bigO f g hf2 hg4
    · simpa only [mul_comm (Real.sqrt (energy g _))] using sqrt_product_bigO g f hg2 hf4
  have hC : corr f g =O[atTop]
      (fun T => Real.sqrt (energy f T) * Real.sqrt (energy g T)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
    have hab : T ≤ 2*T := by linarith
    simpa only [corr, energy, one_mul, Real.norm_eq_abs] using
      (interval_cauchy f g hf hg hab).trans (le_abs_self _)
  exact (hC.trans hB).trans_isLittleO (scale_littleO 3)

private theorem pair_bigO (h1 : H1) (h2 : H2) {q : ℕ} [NeZero q]
    (χ ν : DirichletCharacter ℂ q) :
    energy (fun t => line χ t * line ν t) =O[atTop] scale 4 := by
  by_cases h : χ = ν
  · subst ν
    change (fun T : ℝ => ∫ t in T..(2*T), ‖line χ t * line χ t‖ ^ 2) =O[atTop]
      (fun T : ℝ => T * Real.log T ^ 4)
    have hnorm (t : ℝ) : ‖line χ t * line χ t‖ ^ 2 = ‖line χ t‖ ^ 4 := by
      rw [norm_mul]
      ring
    simp_rw [hnorm]
    obtain ⟨c, _, hc⟩ := h1 q χ
    exact hc.trans_isBigO ((isBigO_refl (scale 4) atTop).const_mul_left c)
  · exact (h2 q χ ν h).trans ((scale_littleO 2).trans (scale_littleO 3)).isBigO

private theorem offDiagonal : H1 → H2 → H3 → OffDiagonal := by
  intro h1 h2 h3 q _ χ₁ χ₂ χ₃ χ₄ hoff
  let f : ℝ → ℂ := fun t => line χ₁ t * line χ₂ t
  let g : ℝ → ℂ := fun t => line χ₃ t * line χ₄ t
  change corr f g =o[atTop] scale 4
  have hf : Continuous f := (continuous_LFunction_line χ₁).mul (continuous_LFunction_line χ₂)
  have hg : Continuous g := (continuous_LFunction_line χ₃).mul (continuous_LFunction_line χ₄)
  by_cases h12 : χ₁ = χ₂
  · by_cases h34 : χ₃ = χ₄
    · subst χ₂
      subst χ₄
      have h13 : χ₁ ≠ χ₃ := by
        intro he
        exact hoff ⟨rfl, he.symm, he.symm⟩
      have hsmall : corr f g =O[atTop] scale 2 := by
        change (fun T : ℝ => ∫ t in T..(2*T),
          (line χ₁ t * line χ₁ t) * star (line χ₃ t * line χ₃ t)) =O[atTop]
          (fun T : ℝ => T * Real.log T ^ 2)
        simpa only [line, ← pow_two] using h3 q χ₁ χ₃ h13
      exact hsmall.trans_isLittleO ((scale_littleO 2).trans (scale_littleO 3))
    · exact corr_littleO f g hf hg (Or.inr ⟨h2 q χ₃ χ₄ h34, pair_bigO h1 h2 χ₁ χ₂⟩)
  · exact corr_littleO f g hf hg (Or.inl ⟨h2 q χ₁ χ₂ h12, pair_bigO h1 h2 χ₃ χ₄⟩)


private theorem norm4_pairs {I : Type*} [Fintype I] (w f : I → ℂ) :
    ((‖∑ i, w i * f i‖ ^ 4 : ℝ) : ℂ) =
      ∑ i : I × I, ∑ j : I × I,
        (w i.1 * w i.2 * star (w j.1 * w j.2)) *
          (f i.1 * f i.2 * star (f j.1 * f j.2)) := by
  classical
  let v : I × I → ℂ := fun p => (w p.1 * w p.2) * (f p.1 * f p.2)
  have hpair : (∑ p, v p) = (∑ i, w i * f i)^2 := by
    rw [Fintype.sum_prod_type, pow_two, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp [v]
    ring
  have hnorm : ‖∑ i, w i * f i‖^4 = ‖∑ p, v p‖^2 := by
    rw [hpair, norm_pow, ← pow_mul]
  rw [hnorm, ← mul_star_eq_sq_norm, star_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [v, star_mul']
  ring

private theorem integral4_pairs {I : Type*} [Fintype I]
    (w : I → ℂ) (f : I → ℝ → ℂ) (hf : ∀ i, Continuous (f i)) (T : ℝ) :
    ((∫ t in T..(2*T), ‖∑ i, w i * f i t‖ ^ 4 : ℝ) : ℂ) =
      ∑ i : I × I, ∑ j : I × I,
        (w i.1 * w i.2 * star (w j.1 * w j.2)) *
          ∫ t in T..(2*T), (f i.1 t * f i.2 t) * star (f j.1 t * f j.2 t) := by
  have hcont (i j : I × I) : Continuous fun t =>
      (w i.1 * w i.2 * star (w j.1 * w j.2)) *
        (f i.1 t * f i.2 t * star (f j.1 t * f j.2 t)) :=
    continuous_const.mul (((hf i.1).mul (hf i.2)).mul (((hf j.1).mul (hf j.2)).star))
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm4_pairs]
  rw [intervalIntegral.integral_finsetSum fun i _ =>
    (continuous_finsetSum _ fun j _ => hcont i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum fun j _ => (hcont i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul]

private theorem fourth_moment (h1 : H1) (h2 : OffDiagonal)
    (q : ℕ) [NeZero q] (a : ℕ) (ha : Nat.Coprime a q) :
    ∃ c : ℝ, 0 < c ∧ IsEquivalent atTop
      (fun T : ℝ => ∫ t in T..(2*T),
        ‖∑ χ : DirichletCharacter ℂ q,
          star (χ a) * χ.LFunction (1/2+t*Complex.I)‖^4)
      (fun T : ℝ => c * (T * Real.log T ^ 4)) := by
  classical
  let I := DirichletCharacter ℂ q
  let w (i : I) : ℂ := star (i a)
  let f (i : I) (t : ℝ) : ℂ := i.LFunction (1/2+t*Complex.I)
  let scale (T : ℝ) := T * Real.log T ^ 4
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
  choose c hc hdiag using h1 q
  let C : ℝ := ∑ i : I, c i
  have hC : 0 < C :=
    Finset.sum_pos (fun i _ => hc i) ⟨(1 : I), Finset.mem_univ _⟩
  let g (i j : I × I) (T : ℝ) : ℂ :=
    (w i.1 * w i.2 * star (w j.1 * w j.2)) *
      ∫ t in T..(2*T), (f i.1 t * f i.2 t) * star (f j.1 t * f j.2 t)
  let d (i j : I × I) (T : ℝ) : ℂ :=
    if j = i then if i.2 = i.1 then ((c i.1 * scale T : ℝ) : ℂ) else 0 else 0
  have hterm (i j : I × I) :
      (fun T => g i j T - d i j T) =o[atTop] scale := by
    by_cases hj : j = i
    · subst j
      by_cases hi : i.2 = i.1
      · have hw : w i.1 * star (w i.1) = 1 := by
          change star (i.1 a) * star (star (i.1 a)) = 1
          rw [star_star]
          exact star_mul_self_eq_one i.1 hu
        have hcoef : w i.1 * w i.2 * star (w i.1 * w i.2) = 1 := by
          rw [hi, star_mul']
          calc
            _ = (w i.1 * star (w i.1))^2 := by ring
            _ = 1 := by rw [hw, one_pow]
        have hsq (z : ℂ) : (z*z)*star (z*z) = ((‖z‖^4 : ℝ) : ℂ) := by
          rw [star_mul', show z*z*(star z*star z) = (z*star z)^2 by ring,
            mul_star_eq_sq_norm, ← Complex.ofReal_pow, ← pow_mul]
        have hd := (hdiag i.1).isLittleO.trans_isBigO
          (isBigO_const_mul_self (c i.1) scale atTop)
        apply (isLittleO_ofReal hd).congr_left
        intro T
        simp only [Pi.sub_apply, Complex.ofReal_sub]
        dsimp only [g, d]
        rw [if_pos rfl, if_pos hi, hcoef, one_mul, hi, ← intervalIntegral.integral_ofReal]
        simp_rw [hsq, f]
        rfl
      · have hnd : ¬ (i.2 = i.1 ∧ i.1 = i.1 ∧ i.2 = i.1) := fun h => hi h.1
        have hh := (h2 q i.1 i.2 i.1 i.2 hnd).const_mul_left
          (w i.1 * w i.2 * star (w i.1 * w i.2))
        simpa [g,d,hi,f,scale] using hh
    · have hnd : ¬ (i.2 = i.1 ∧ j.1 = i.1 ∧ j.2 = i.1) := by
        rintro ⟨hi,hj1,hj2⟩
        exact hj (Prod.ext hj1 (hj2.trans hi.symm))
      have hh := (h2 q i.1 i.2 j.1 j.2 hnd).const_mul_left
        (w i.1 * w i.2 * star (w j.1 * w j.2))
      simpa [g,d,hj,f,scale] using hh
  have hsum := IsLittleO.sum (s := (Finset.univ : Finset (I × I)))
    (fun i _ => IsLittleO.sum (s := (Finset.univ : Finset (I × I))) (fun j _ => hterm i j))
  have hreal :
      (fun T : ℝ => (∫ t in T..(2*T), ‖∑ i : I, w i * f i t‖^4) - C * scale T)
      =o[atTop] scale := by
    apply isLittleO_of_ofReal
    apply hsum.congr_left
    intro T
    simp only [Finset.sum_apply, Finset.sum_sub_distrib, Complex.ofReal_sub]
    have hi := integral4_pairs w f (fun i => continuous_LFunction_line i) T
    change _ = ∑ i : I × I, ∑ j : I × I, g i j T at hi
    rw [hi]
    congr 1
    have hrow (i : I × I) :
        (∑ j : I × I, d i j T) =
          if i.2 = i.1 then ((c i.1 * scale T : ℝ) : ℂ) else 0 := by
      calc
        _ = d i i T := by
          refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
          intro j _ hji
          simp only [d, if_neg hji]
        _ = _ := by simp only [d, if_pos rfl]
    calc
      _ = ∑ i : I × I, if i.2 = i.1 then ((c i.1 * scale T : ℝ) : ℂ) else 0 :=
        Finset.sum_congr rfl fun i _ => hrow i
      _ = ∑ i : I, ((c i * scale T : ℝ) : ℂ) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        calc
          _ = if i = i then ((c i * scale T : ℝ) : ℂ) else 0 := by
            refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
            intro j _ hji
            rw [if_neg hji]
          _ = _ := if_pos rfl
      _ = _ := by simp only [C, Finset.sum_mul, Complex.ofReal_sum]
  refine ⟨C,hC,?_⟩
  exact hreal.trans_isBigO (isBigO_self_const_mul hC.ne' scale atTop)

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2103_13542_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 q _ a ha k hk
  by_cases hk2 : k = 2
  · subst k
    simpa only [show (2:ℝ)*2 = 4 by norm_num, show (2:ℝ)^2 = 4 by norm_num,
      ← Real.rpow_natCast _ 4, Nat.cast_ofNat] using fourth_moment h1 (offDiagonal h1 h2 h3) q a ha
  · exact h4 q a ha k hk hk2

end
end OMA.R_arxiv_2103_13542_R1_H3_R1_H2_R1
