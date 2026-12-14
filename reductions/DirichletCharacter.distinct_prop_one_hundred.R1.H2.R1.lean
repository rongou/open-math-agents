import OMAReductions.R_DirichletCharacter_distinct_prop_one_hundred_R1

/-!
# Short-interval variance and the triangular sum over zero pairs

An ordinate γ belongs to (t, t + U] for t in [γ - U, γ). The overlap of two
such intervals has length max(0, U - |γ - γ′|). Integrating the centered
local count over [-U, T) gives an exact identity at both endpoints.
-/

open MeasureTheory Set Filter ZetaZeros

namespace OMA.R_DirichletCharacter_distinct_prop_one_hundred_R1_H2_R1

variable {ι : Type*}

private lemma pair_indicator (a b p q U : ℝ) :
    (fun t => (Ico (a-U) a).indicator (fun _ => p) t *
      (Ico (b-U) b).indicator (fun _ => q) t) =
    (Ico (max (a-U) (b-U)) (min a b)).indicator (fun _ => p*q) := by
  rw [← Ico_inter_Ico]
  funext t
  by_cases ha : t ∈ Ico (a-U) a <;> by_cases hb : t ∈ Ico (b-U) b <;>
    simp [Set.indicator, ha, hb]

lemma first_moment (Z : Finset ι) (h m : ι → ℝ) {U : ℝ} (hU : 0 ≤ U) :
    (∫ t, (∑ z ∈ Z, (Ico (h z - U) (h z)).indicator (fun _ => m z) t)) = U * ∑ z ∈ Z, m z := by
  rw [integral_finsetSum Z (fun _ _ => IntegrableOn.integrable_indicator (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico]
  simp [max_eq_left hU]

lemma second_moment (Z : Finset ι) (h m : ι → ℝ) (U : ℝ) :
    (∫ t, (∑ z ∈ Z, (Ico (h z - U) (h z)).indicator (fun _ => m z) t) ^ 2) =
      ∑ z ∈ Z, ∑ w ∈ Z, m z * m w * max 0 (U - |h w - h z|) := by
  let P := fun (z w : ι) => (Ico (max (h z-U) (h w-U)) (min (h z) (h w))).indicator
    (fun _ => m z * m w)
  have integrable (z w : ι) : Integrable (P z w) :=
    IntegrableOn.integrable_indicator (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
  have expansion (t : ℝ) : (∑ z ∈ Z, (Ico (h z - U) (h z)).indicator (fun _ => m z) t) ^ 2 = ∑ z ∈ Z, ∑ w ∈ Z, P z w t := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
      congrFun (pair_indicator _ _ _ _ _) t
  simp_rw [expansion]
  rw [integral_finsetSum Z (fun z _ => integrable_finsetSum Z (fun w _ => integrable z w))]
  apply Finset.sum_congr rfl
  intro z _
  rw [integral_finsetSum Z (fun w _ => integrable z w)]
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [P]
  rw [integral_indicator measurableSet_Ico, setIntegral_const, Real.volume_real_Ico, smul_eq_mul,
    mul_comm, max_comm]
  congr 2
  rcases le_total (h z) (h w) with H | H
  · rw [min_eq_left H, max_eq_right (sub_le_sub_right H _), abs_of_nonneg (sub_nonneg.mpr H)]
    ring
  · rw [min_eq_right H, max_eq_left (sub_le_sub_right H _), abs_of_nonpos (sub_nonpos.mpr H)]
    ring

lemma centered_moment (Z : Finset ι) (h m : ι → ℝ) {U T : ℝ} (hU : 0 ≤ U)
    (hT : 0 ≤ T) (hz : ∀ z ∈ Z, 0 ≤ h z ∧ h z ≤ T) (B : ℝ) :
    (∫ t in Ico (-U) T, ((∑ z ∈ Z, (Ico (h z - U) (h z)).indicator (fun _ => m z) t) - B)^2) =
      (∫ t, (∑ z ∈ Z, (Ico (h z - U) (h z)).indicator (fun _ => m z) t) ^ 2) - 2*B*(U*∑ z ∈ Z, m z) + (T+U)*B^2 := by
  let C := fun t : ℝ => ∑ z ∈ Z, (Ico (h z - U) (h z)).indicator (fun _ => m z) t
  change (∫ t in Ico (-U) T, (C t - B)^2) = (∫ t, C t ^ 2) - 2*B*(U*∑ z ∈ Z, m z) + (T+U)*B^2
  let D := Ico (-U) T
  have supported {t : ℝ} (ht : t ∉ D) : C t = 0 := by
    apply Finset.sum_eq_zero
    intro z hZ
    apply Set.indicator_of_notMem
    intro hw
    exact ht ⟨by linarith [hw.1, (hz z hZ).1], hw.2.trans_le (hz z hZ).2⟩
  have hi (z : ι) : Integrable ((Ico (h z-U) (h z)).indicator (fun _ => m z)) :=
    IntegrableOn.integrable_indicator (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
  have hc : Integrable (C) := integrable_finsetSum Z (fun z _ => hi z)
  have hsq : Integrable (fun t => C t ^ 2) := by
    simp_rw [sq, C, Finset.sum_mul_sum]
    apply integrable_finsetSum Z
    intro z _
    apply integrable_finsetSum Z
    intro w _
    rw [pair_indicator]
    exact IntegrableOn.integrable_indicator (integrableOn_const measure_Ico_lt_top.ne) measurableSet_Ico
  have onDomain (f : ℝ → ℝ) (hf : ∀ t ∉ D, f t = 0) : (∫ t in D, f t) = ∫ t, f t := by
    rw [← integral_indicator (s := D) measurableSet_Ico]
    congr 1
    funext t
    by_cases ht : t ∈ D <;> simp [ht, hf]
  change (∫ t in D, (C t - B)^2) = _
  have expand (a : ℝ) : (a-B)^2 = (a^2 - 2*B*a) + B^2 := by ring
  simp_rw [expand]
  have ia : Integrable (fun t => C t ^ 2) (volume.restrict D) := hsq.integrableOn (s := D)
  have ib : Integrable (fun t => 2*B*C t) (volume.restrict D) :=
    (hc.const_mul (2*B)).integrableOn (s := D)
  have iab : Integrable (fun t => C t ^ 2 - 2*B*C t) (volume.restrict D) := ia.sub ib
  have ic : Integrable (fun _ : ℝ => B^2) (volume.restrict D) := integrableOn_const (s := D) measure_Ico_lt_top.ne
  rw [integral_add iab ic, integral_sub ia ib, integral_const_mul,
    onDomain _ (fun t ht => by simp [supported ht]), onDomain _ (fun t ht => supported ht),
    first_moment _ _ _ hU, setIntegral_const, Real.volume_real_Ico, smul_eq_mul]
  simp [sub_neg_eq_add, max_eq_left (add_nonneg hT hU)]

lemma clipped_count (f : ℂ → ℂ) {T : ℝ} (Z : Finset ℂ)
    (hZ : (Z : Set ℂ) = nontrivialZeros f 0 T) (t U : ℝ) :
    (∑ z ∈ Z, (Ico (Complex.im z - U) (Complex.im z)).indicator (fun _ => (analyticOrderNatAt f z : ℝ)) t) =
      (N f (max 0 t) (min T (t+U)) : ℝ) := by
  classical
  let W := Z.filter (fun z => t < z.im ∧ z.im ≤ t+U)
  have cut : (W : Set ℂ) = nontrivialZeros f (max 0 t) (min T (t+U)) := by
    ext z
    have memZ : z ∈ Z ↔ z ∈ nontrivialZeros f 0 T := by
      change z ∈ (Z : Set ℂ) ↔ _
      rw [hZ]
    simp only [W, Finset.mem_coe, Finset.mem_filter, memZ, nontrivialZeros, Set.mem_ofPred_eq,
      max_lt_iff, le_min_iff]
    tauto
  unfold N Complex.zeroCountOn
  rw [← cut, finsum_mem_coe_finset, Nat.cast_sum]
  dsimp only [W]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hw : t < z.im ∧ z.im ≤ t+U
  · have hm : t ∈ Ico (z.im-U) z.im := ⟨by linarith [hw.2], hw.1⟩
    simp [hm, hw]
  · have hm : t ∉ Ico (z.im-U) z.im := fun hh => hw ⟨hh.2, by linarith [hh.1]⟩
    simp [hm, hw]

def H1 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ η : ℝ, 0 < η → ∀ᶠ T : ℝ in atTop,
    (N (DirichletCharacter.LFunction χ) 0 T : ℝ) ≤ (1+η)*T*(Real.log T/(2*Real.pi))

def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M] (χ : DirichletCharacter ℂ M), χ.IsPrimitive →
  ∀ η : ℝ, 0 < η → ∀ᶠ B : ℝ in atTop, ∀ᶠ T : ℝ in atTop,
    let U := B/(Real.log T/(2*Real.pi))
    (∫ t in Ico (-U) T,
      ((N (DirichletCharacter.LFunction χ) (max 0 t) (min T (t+U)) : ℝ) - B)^2) ≤ η*B*T

lemma normalized_moment (Z : Finset ι) (h m : ι → ℝ) {B L : ℝ}
    (hB : 0 < B) (hL : 0 < L) :
    B/L * (∑ z ∈ Z, ∑ w ∈ Z, m z * m w * max 0 (1 - |h w-h z| *L/B)) =
      ∫ t, (∑ z ∈ Z, (Ico (h z - (B/L)) (h z)).indicator (fun _ => m z) t) ^ 2 := by
  rw [second_moment, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [mul_left_comm, mul_max_of_nonneg _ _ (div_nonneg hB.le hL.le), mul_zero]
  congr 2
  field_simp

lemma scalar_bound {S N B T U ε : ℝ} (hB : ε ≤ B) (hT : 0 ≤ T) (hU : 0 < U)
    (hε : 0 ≤ ε) (hN : U*N ≤ (B+ε/4)*T)
    (hv : U*S-2*B*(U*N)+(T+U)*B^2 ≤ ε/4*B*T) : S ≤ (B+ε)*N := by
  apply le_of_mul_le_mul_left (a := U) _ hU
  nlinarith [mul_le_mul_of_nonneg_left hN (sub_nonneg.mpr hB),
    mul_nonneg (mul_nonneg hε (hε.trans hB)) hT, mul_nonneg (sq_nonneg ε) hT,
    mul_nonneg hU.le (sq_nonneg B)]

theorem main : H1 → H2 → OMA.R_DirichletCharacter_distinct_prop_one_hundred_R1.H2 := by
  intro density variance M _ χ prim ε he
  filter_upwards [variance M χ prim (ε/4) (by positivity), eventually_ge_atTop ε] with B v hB
  have bpos := he.trans_le hB
  filter_upwards [v, density M χ prim (ε/(4*B)) (by positivity), eventually_gt_atTop (1 : ℝ)] with T bound mass hT
  intro Z hZ
  let f := DirichletCharacter.LFunction χ
  let L := Real.log T/(2*Real.pi)
  let U := B/L
  let m := fun z => (analyticOrderNatAt f z : ℝ)
  have tpos : 0 < T := by linarith
  have lpos : 0 < L := div_pos (Real.log_pos hT) (by positivity)
  have upos : 0 < U := div_pos bpos lpos
  have points (z : ℂ) (hz : z ∈ Z) : 0 ≤ z.im ∧ z.im ≤ T := by
    have H : z ∈ nontrivialZeros f 0 T := hZ ▸ (show z ∈ (Z : Set ℂ) from hz)
    exact ⟨H.2.2.2.1.le, H.2.2.2.2⟩
  have center := centered_moment Z Complex.im m upos.le tpos.le points B
  have num := OMA.R_DirichletCharacter_distinct_prop_one_hundred_R1.count_eq χ hZ
  change (N f 0 T : ℝ) = ∑ z ∈ Z, m z at num
  rw [← num, ← normalized_moment Z Complex.im m bpos lpos] at center
  have eqcount (t : ℝ) := clipped_count f Z hZ t U
  change ∀ t : ℝ, (∑ z ∈ Z, (Ico (Complex.im z - U) (Complex.im z)).indicator (fun _ => m z) t) = _ at eqcount
  simp_rw [eqcount] at center
  change (∫ t in Ico (-U) T, ((N f (max 0 t) (min T (t+U)) : ℝ)-B)^2) ≤ ε/4*B*T at bound
  rw [center] at bound
  apply scalar_bound hB tpos.le upos he.le _ bound
  change (N f 0 T : ℝ) ≤ (1+ε/(4*B))*T*L at mass
  calc U * N f 0 T ≤ U*((1+ε/(4*B))*T*L) := mul_le_mul_of_nonneg_left mass upos.le
    _ = _ := by dsimp [U]; field_simp

end OMA.R_DirichletCharacter_distinct_prop_one_hundred_R1_H2_R1
