import OMAStatements.S_mo_441214
import Mathlib

open OMA.S_mo_441214

namespace OMA.P_mo_441214

variable {m n k : ℕ}

lemma normNonneg (x : Fin k → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun i _ => sq_nonneg (x i)

lemma normZero (x : Fin k → ℝ) (h : sqNorm x = 0) (i : Fin k) : x i = 0 := by
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ (Finset.univ : Finset (Fin k))) => sq_nonneg (x j))).mp h i (Finset.mem_univ i)
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp hi

lemma quad (a b : Fin k → ℝ) (x : ℝ) :
    ∑ i, (a i - b i * x)^2 =
      (∑ i, (a i)^2) + (-2*x) * (∑ i, a i * b i) + x^2 * sqNorm b := by
  simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma colError (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) =
      ∑ j, ((∑ i, (A i j)^2) + (-2*v j) * (A.transpose.mulVec u j) + (v j)^2 * sqNorm u) := by
  unfold frobSq
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => quad (fun i => A i j) u (v j)

lemma rowError (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    frobSq (A - rankOne u v) =
      ∑ i, ((∑ j, (A i j)^2) + (-2*u i) * (A.mulVec v i) + (u i)^2 * sqNorm v) := by
  apply Finset.sum_congr rfl
  intro i _
  simpa only [rankOne, Matrix.sub_apply, Matrix.of_apply, mul_comm (u i), Matrix.mulVec_apply_eq_sum] using
    quad (fun j => A i j) v (u i)

lemma vStep (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ)
    (hu : sqNorm u ≠ 0) :
    frobSq (A - rankOne u v) =
        frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) ∧
    frobSq (A - rankOne u (optV A u)) = frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u ∧
    frobSq (A - rankOne u (optV A u)) ≤ frobSq (A - rankOne u v) ∧
    (frobSq (A - rankOne u v) = frobSq (A - rankOne u (optV A u)) ↔ v = optV A u) := by
  have hd : frobSq (A - rankOne u v) =
      frobSq (A - rankOne u (optV A u)) + sqNorm u * sqNorm (v - optV A u) := by
    rw [colError, colError, show sqNorm (v - optV A u) = ∑ j, (v j - optV A u j)^2 from rfl,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [optV]
    field_simp [hu] <;> ring
  have hr : frobSq (A - rankOne u (optV A u)) =
      frobSq A - sqNorm (A.transpose.mulVec u) / sqNorm u := by
    rw [colError, frobSq, Finset.sum_comm (f := fun i j => (A i j)^2)]
    rw [show sqNorm (A.transpose.mulVec u) = ∑ j, (A.transpose.mulVec u j)^2 from rfl,
      Finset.sum_div, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [optV]
    field_simp [hu] <;> ring
  refine ⟨hd, hr, by rw [hd]; linarith [mul_nonneg (normNonneg u) (normNonneg (v - optV A u))], ?_⟩
  refine ⟨fun he => funext fun j => ?_, fun he => by rw [he]⟩
  have hz : sqNorm (v - optV A u) = 0 :=
    (mul_eq_zero.mp (by linarith [hd, he] : sqNorm u * sqNorm (v - optV A u) = 0)).resolve_left hu
  exact sub_eq_zero.mp (normZero _ hz j)

lemma kkt (d a : ℝ) (hd : d ≠ 0) :
    2*d*(max a 0 / d) - 2*max (-a) 0 = 2*a ∧
    (2*max (-a) 0) * (max a 0 / d) = 0 := by
  rcases le_total 0 a with h | h
  · simp [max_eq_left h, max_eq_right (neg_nonpos.mpr h), ← mul_assoc, mul_comm (2*d),
      div_mul_eq_mul_div, mul_assoc, hd]
    field_simp <;> ring
  · simp [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]

lemma uError (A : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) (u : Fin m → ℝ)
    (hv : sqNorm v ≠ 0) (hu : ∀ i, 0 ≤ u i) :
    frobSq (A - rankOne u v) =
      frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
        ∑ i, optMu A v i * u i ∧
    frobSq (A - rankOne (optU A v) v) ≤ frobSq (A - rankOne u v) := by
  have he : frobSq (A - rankOne u v) =
      frobSq (A - rankOne (optU A v) v) + sqNorm v * sqNorm (u - optU A v) +
        ∑ i, optMu A v i * u i := by
    rw [rowError, rowError, show sqNorm (u - optU A v) = ∑ i, (u i - optU A v i)^2 from rfl,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨hs, hc⟩ := kkt (sqNorm v) (A.mulVec v i) hv
    change 2 * sqNorm v * optU A v i - optMu A v i = _ at hs
    change optMu A v i * optU A v i = 0 at hc
    have hcross := congrArg (fun x : ℝ => x * (u i - optU A v i)) hs
    linear_combination hcross - hc
  refine ⟨he, ?_⟩
  rw [he]
  have hm : 0 ≤ ∑ i, optMu A v i * u i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (hu i)
  linarith [mul_nonneg (normNonneg v) (normNonneg (u - optU A v))]

lemma normScale (c : ℝ) (x : Fin k → ℝ) : sqNorm (c • x) = c^2 * sqNorm x := by
  simp only [sqNorm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]

lemma mvScale (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (v : Fin n → ℝ) (i : Fin m) :
    A.mulVec (c • v) i = c * A.mulVec v i := by
  simp only [Matrix.mulVec_apply_eq_sum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

lemma divScale (c a d : ℝ) (hc : c ≠ 0) :
    c*a / (c^2*d) = c⁻¹ * (a/d) := by
  by_cases hd : d = 0
  · simp [hd]
  · field_simp <;> ring

lemma vScale (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → ℝ) (c : ℝ) (hc : c ≠ 0) :
    optV A (c • u) = c⁻¹ • optV A u := by
  funext j
  simp only [optV, mvScale, normScale, Pi.smul_apply, smul_eq_mul, divScale _ _ _ hc]

lemma rankScale (u : Fin m → ℝ) (v : Fin n → ℝ) (c : ℝ) (hc : c ≠ 0) :
    rankOne (c • u) (c⁻¹ • v) = rankOne u v := by
  ext i j
  change (c * u i) * (c⁻¹ * v j) = u i * v j
  rw [show (c * u i) * (c⁻¹ * v j) = (c * c⁻¹) * (u i * v j) by ring,
    mul_inv_cancel₀ hc, one_mul]

end OMA.P_mo_441214

open OMA.P_mo_441214

theorem OMA.solution : type_of% @OMA.S_mo_441214.main := by
  refine ⟨fun A u v h => vStep A u v h, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro m n A v hv
    have hm (i : Fin m) : 0 ≤ optMu A v i := mul_nonneg (by norm_num) (le_max_right _ _)
    refine ⟨fun i => (kkt _ _ hv).1, fun i => div_nonneg (le_max_right _ _) (normNonneg v),
      hm, ?_, fun u hu => uError A v u hv hu, ?_⟩
    · exact Finset.sum_eq_zero fun i _ => (kkt _ _ hv).2
    · intro u μ hs hu hμ hz
      have hcomp i := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j _ => mul_nonneg (hμ j) (hu j))).mp hz i (Finset.mem_univ i)
      have hd : 0 < sqNorm v := lt_of_le_of_ne (normNonneg v) (Ne.symm hv)
      have he : u = optU A v := by
        funext i
        rcases mul_eq_zero.mp (hcomp i) with hi | hi
        · have ha : 0 ≤ A.mulVec v i := by nlinarith [hs i, hu i, hi]
          rw [optU, max_eq_left ha, eq_div_iff hv]
          linarith [hs i]
        · have hs₀ := hs i
          rw [hi, mul_zero] at hs₀
          have ha : A.mulVec v i ≤ 0 := by linarith [hμ i]
          simp [optU, max_eq_right ha, hi]
      refine ⟨he, funext fun i => ?_⟩
      have hs' := (kkt (sqNorm v) (A.mulVec v i) hv).1
      change 2 * sqNorm v * optU A v i - optMu A v i = _ at hs'
      rw [he] at hs
      linarith [hs i]
  · intro m n A u v hu hv hs
    exact ⟨(vStep A (optU A v) v hs).2.2.1, (uError A v u hv hu).2⟩
  · intro m n A u v c hc
    have he : optU A (c • v) = c⁻¹ • optU A v := by
      funext i
      simp only [optU, mvScale, normScale, Pi.smul_apply, smul_eq_mul]
      have hmax : max (c * A.mulVec v i) 0 = c * max (A.mulVec v i) 0 := by
        simpa only [mul_zero] using (mul_max_of_nonneg (A.mulVec v i) 0 hc.le).symm
      rw [hmax, divScale _ _ _ hc.ne']
    refine ⟨rankScale u v c hc.ne', vScale A u c hc.ne', he, ?_⟩
    rw [he]
    simpa using rankScale (optU A v) v c⁻¹ (inv_ne_zero hc.ne')
  · intro m n u v₀ v hu hn hp
    dsimp only
    let p := ∑ j, v₀ j * v j
    have hp' : 0 < p := hp
    have hv : sqNorm v ≠ 0 := by
      intro h
      have hz : p = 0 := Finset.sum_eq_zero fun j _ => by rw [normZero v h j, mul_zero]
      exact (ne_of_gt hp') hz
    let c := p / sqNorm v
    have hc : c ≠ 0 := div_ne_zero hp'.ne' hv
    have hU : optU (rankOne u v₀) v = c • u := by
      funext i
      have hm : (rankOne u v₀).mulVec v i = u i * p := by
        simp only [Matrix.mulVec_apply_eq_sum, rankOne, Matrix.of_apply, p, Finset.mul_sum, mul_assoc]
      rw [optU, hm, max_eq_left (mul_nonneg (hu i) hp'.le)]
      change u i * p / sqNorm v = p / sqNorm v * u i
      ring
    have hV : optV (rankOne u v₀) u = v₀ := by
      funext j
      rw [optV, div_eq_iff hn, Matrix.mulVec_apply_eq_sum, sqNorm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by
        change (u i * v₀ j) * u i = v₀ j * (u i)^2
        ring
    rw [hU, vScale _ _ _ hc, hV, rankScale _ _ _ hc]
    simp [frobSq]
