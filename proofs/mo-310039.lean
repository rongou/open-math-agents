import OMAStatements.S_mo_310039

open OMA.S_mo_310039
open scoped Manifold ContDiff Topology
open IsManifold

namespace OMA.P_mo_310039

/-! Part 1: Rank-1 orthogonal projections on C^3 -/

abbrev Mat3 := Fin 3 → Fin 3 → ℂ

def IsProj3 (M : Mat3) : Prop :=
  (∀ i j, M j i = star (M i j)) ∧
  (∀ i j, ∑ k : Fin 3, M i k * M k j = M i j) ∧
  (∑ i : Fin 3, M i i = 1) ∧
  (∀ i j k l, M i k * M j l = M i l * M j k)

abbrev P3 := { M : Mat3 // IsProj3 M }

lemma isClosed_forall {α ι : Type*} [TopologicalSpace α] {p : ι → α → Prop}
    (hp : ∀ i, IsClosed { x : α | p i x }) : IsClosed { x : α | ∀ i, p i x } := by
  have : { x : α | ∀ i, p i x } = ⋂ i, { x : α | p i x } := by ext x; simp
  rw [this]
  exact isClosed_iInter hp

lemma isClosed_isProj3 : IsClosed { M : Mat3 | IsProj3 M } := by
  have hm : ∀ a b : Fin 3, Continuous (fun M : Mat3 ↦ M a b) := fun a b ↦
    (continuous_apply b).comp (continuous_apply a)
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
  · exact isClosed_forall fun i ↦ isClosed_forall fun j ↦
      isClosed_eq (hm j i) (continuous_star.comp (hm i j))
  · exact isClosed_forall fun i ↦ isClosed_forall fun j ↦
      isClosed_eq (continuous_finset_sum _ fun k _ ↦ (hm i k).mul (hm k j)) (hm i j)
  · exact isClosed_eq (continuous_finset_sum _ fun i _ ↦ hm i i) continuous_const
  · exact isClosed_forall fun i ↦ isClosed_forall fun j ↦
      isClosed_forall fun k ↦ isClosed_forall fun l ↦
        isClosed_eq ((hm i k).mul (hm j l)) ((hm i l).mul (hm j k))

lemma isProj3_norm_le_one {M : Mat3} (hM : IsProj3 M) : ‖M‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  have hdiag : ∀ a : Fin 3, (M a a).re = ∑ k : Fin 3, Complex.normSq (M a k) := by
    intro a
    have h1 := hM.2.1 a a
    rw [← h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hM.1 a k]
    simp [Complex.star_def, Complex.mul_conj]
  have hsum : ∑ a : Fin 3, ∑ k : Fin 3, Complex.normSq (M a k) = 1 := by
    have htr := congrArg Complex.re hM.2.2.1
    rw [Complex.re_sum] at htr
    simpa [hdiag] using htr
  have hle1 : Complex.normSq (M i j) ≤ ∑ k : Fin 3, Complex.normSq (M i k) :=
    Finset.single_le_sum (fun k _ ↦ Complex.normSq_nonneg _) (Finset.mem_univ j)
  have hle2 : ∑ k : Fin 3, Complex.normSq (M i k) ≤
      ∑ a : Fin 3, ∑ k : Fin 3, Complex.normSq (M a k) :=
    Finset.single_le_sum (fun a _ ↦ Finset.sum_nonneg fun k _ ↦ Complex.normSq_nonneg _)
      (Finset.mem_univ i)
  have hsq : ‖M i j‖ ^ 2 ≤ 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    linarith
  nlinarith [norm_nonneg (M i j)]

instance instCompactSpaceP3 : CompactSpace P3 := by
  rw [← isCompact_univ_iff]
  have hcomp : IsCompact { M : Mat3 | IsProj3 M } :=
    (isCompact_closedBall (0 : Mat3) 1).of_isClosed_subset isClosed_isProj3 fun M hM ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using isProj3_norm_le_one hM
  exact isCompact_iff_compactSpace.mp hcomp |>.isCompact_univ

noncomputable def normSq3 (v : Affine 3) : ℂ :=
  ∑ k : Fin 3, v k * star (v k)

lemma normSq3_re (v : Affine 3) :
    (normSq3 v).re = ∑ k : Fin 3, Complex.normSq (v k) := by
  unfold normSq3
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [Complex.star_def, Complex.mul_conj]

lemma normSq3_ne_zero {v : Affine 3} (hv : v ≠ 0) : normSq3 v ≠ 0 := by
  intro h0
  have hre : (normSq3 v).re = 0 := by simp [h0]
  rw [normSq3_re] at hre
  have hall : ∀ k : Fin 3, Complex.normSq (v k) = 0 := by
    intro k
    exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg (v i)).mp hre k
      (Finset.mem_univ k)
  apply hv
  ext k
  exact Complex.normSq_eq_zero.mp (hall k)

lemma star_normSq3 (v : Affine 3) : star (normSq3 v) = normSq3 v := by
  unfold normSq3
  rw [star_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [mul_comm]

noncomputable def proj3Mat (v : Affine 3) : Mat3 :=
  fun i j ↦ v i * star (v j) / normSq3 v

lemma isProj3_proj3Mat {v : Affine 3} (hv : v ≠ 0) : IsProj3 (proj3Mat v) := by
  have hs : normSq3 v ≠ 0 := normSq3_ne_zero hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [proj3Mat, star_div₀, star_mul', star_star, star_normSq3, mul_comm]
  · intro i j
    simp only [proj3Mat]
    have h : ∑ k : Fin 3, v i * star (v k) / normSq3 v * (v k * star (v j) / normSq3 v) =
        v i * star (v j) * (∑ k : Fin 3, v k * star (v k)) / (normSq3 v * normSq3 v) := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [h]
    change v i * star (v j) * normSq3 v / (normSq3 v * normSq3 v) =
      v i * star (v j) / normSq3 v
    field_simp [hs]
  · simp only [proj3Mat]
    rw [← Finset.sum_div]
    exact div_self hs
  · intro i j k l
    simp only [proj3Mat]
    ring

noncomputable def proj3 (v : Affine 3) (hv : v ≠ 0) : P3 :=
  ⟨proj3Mat v, isProj3_proj3Mat hv⟩

lemma proj3Mat_diag_ne_zero_iff {v : Affine 3} (hv : v ≠ 0) (i : Fin 3) :
    proj3Mat v i i ≠ 0 ↔ v i ≠ 0 := by
  have hs : normSq3 v ≠ 0 := normSq3_ne_zero hv
  simp only [proj3Mat, ne_eq, div_eq_zero_iff, mul_eq_zero, star_eq_zero, hs, or_false, or_self]

lemma proj3Mat_div_diag {v : Affine 3} (hv : v ≠ 0) {i : Fin 3} (hvi : v i ≠ 0) (j : Fin 3) :
    proj3Mat v j i / proj3Mat v i i = v j / v i := by
  have hs : normSq3 v ≠ 0 := normSq3_ne_zero hv
  have hstar : star (v i) ≠ 0 := by simp [hvi]
  simp only [proj3Mat]
  field_simp [hs, hvi, hstar]

lemma proj3Mat_smul {c : ℂ} (hc : c ≠ 0) (v : Affine 3) :
    proj3Mat (c • v) = proj3Mat v := by
  ext i j
  have hsc : star c ≠ 0 := by simp [hc]
  have hns : normSq3 (c • v) = (c * star c) * normSq3 v := by
    unfold normSq3
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, star_mul']
    ring
  simp only [proj3Mat, Pi.smul_apply, smul_eq_mul, star_mul', hns]
  field_simp [hc, hsc]

lemma P3.exists_diag_ne_zero (M : P3) : ∃ i : Fin 3, M.1 i i ≠ 0 := by
  by_contra h
  push_neg at h
  have hsum : ∑ i : Fin 3, M.1 i i = 0 := Finset.sum_eq_zero fun i _ ↦ h i
  rw [M.2.2.2.1] at hsum
  exact one_ne_zero hsum

lemma P3.eq_proj3_of_col {M : P3} {a : Fin 3} (ha : M.1 a a ≠ 0)
    {v : Affine 3} (hv : v ≠ 0) (hcol : ∀ j, M.1 j a = v j * M.1 a a) :
    M = proj3 v hv := by
  apply Subtype.ext
  ext i j
  have hstar_a : star (M.1 a a) = M.1 a a := (M.2.1 a a).symm
  have hva : v a = 1 := by
    have := hcol a
    have hmul : (v a - 1) * M.1 a a = 0 := by linear_combination -this
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right ha)
  have hns : normSq3 v * M.1 a a = 1 := by
    have h1 := M.2.2.1 a a
    have h2 : ∑ k : Fin 3, M.1 a k * M.1 k a =
        (∑ k : Fin 3, v k * star (v k)) * (M.1 a a * M.1 a a) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [M.2.1 k a, hcol k, star_mul', hstar_a]
      ring
    rw [h2] at h1
    change normSq3 v * (M.1 a a * M.1 a a) = M.1 a a at h1
    have h3 : (normSq3 v * M.1 a a - 1) * M.1 a a = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right ha)
  have hns_ne : normSq3 v ≠ 0 := normSq3_ne_zero hv
  have hminor : M.1 i j * M.1 a a = M.1 i a * M.1 a j := M.2.2.2.2 i a j a
  rw [M.2.1 j a, hcol i, hcol j, star_mul', hstar_a] at hminor
  have hMij : M.1 i j = v i * star (v j) * M.1 a a := by
    have h3 : (M.1 i j - v i * star (v j) * M.1 a a) * M.1 a a = 0 := by
      linear_combination hminor
    exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right ha)
  simp only [proj3, proj3Mat]
  rw [hMij]
  have hinv : M.1 a a = (normSq3 v)⁻¹ := eq_inv_of_mul_eq_one_right hns
  rw [hinv, div_eq_mul_inv]

lemma continuousOn_proj3Mat : ContinuousOn proj3Mat { v : Affine 3 | v ≠ 0 } := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  refine ContinuousOn.div ?_ ?_ fun v hv ↦ normSq3_ne_zero hv
  · exact ((continuous_apply i).mul (continuous_star.comp (continuous_apply j))).continuousOn
  · exact (continuous_finset_sum _ fun k _ ↦
      (continuous_apply k).mul (continuous_star.comp (continuous_apply k))).continuousOn

/-! Part 2: The blowup X0 = Bl_L(Bl_0(C^3)) as a closed subset of C^3 x P3 x P3 -/

def InX0 (p : Affine 3 × P3 × P3) : Prop :=
  let z := p.1
  let W := p.2.1.1
  let Q := p.2.2.1
  (∀ i j a, z i * W j a = z j * W i a) ∧
  (∀ a b, W 0 a ^ 2 * Q 1 b = W 1 a ^ 2 * Q 0 b) ∧
  (∀ a b, z 0 * W 0 a * Q 2 b = W 2 a * Q 0 b) ∧
  (∀ a b, z 1 * W 1 a * Q 2 b = W 2 a * Q 1 b) ∧
  (∀ b, z 2 * Q 0 b = z 0 ^ 2 * Q 2 b) ∧
  (∀ b, z 2 * Q 1 b = z 1 ^ 2 * Q 2 b)

abbrev X0 := { p : Affine 3 × P3 × P3 // InX0 p }

def f0 (x : X0) : Affine 3 := x.1.1

lemma isClosed_inX0 : IsClosed { p : Affine 3 × P3 × P3 | InX0 p } := by
  have hz : ∀ i : Fin 3, Continuous (fun p : Affine 3 × P3 × P3 ↦ p.1 i) := fun i ↦
    (continuous_apply i).comp continuous_fst
  have hW : ∀ i a : Fin 3, Continuous (fun p : Affine 3 × P3 × P3 ↦ p.2.1.1 i a) := fun i a ↦
    (continuous_apply a).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
  have hQ : ∀ i b : Fin 3, Continuous (fun p : Affine 3 × P3 × P3 ↦ p.2.2.1 i b) := fun i b ↦
    (continuous_apply b).comp ((continuous_apply i).comp
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  change IsClosed { p : Affine 3 × P3 × P3 |
    (∀ i j a, p.1 i * p.2.1.1 j a = p.1 j * p.2.1.1 i a) ∧
    (∀ a b, p.2.1.1 0 a ^ 2 * p.2.2.1 1 b = p.2.1.1 1 a ^ 2 * p.2.2.1 0 b) ∧
    (∀ a b, p.1 0 * p.2.1.1 0 a * p.2.2.1 2 b = p.2.1.1 2 a * p.2.2.1 0 b) ∧
    (∀ a b, p.1 1 * p.2.1.1 1 a * p.2.2.1 2 b = p.2.1.1 2 a * p.2.2.1 1 b) ∧
    (∀ b, p.1 2 * p.2.2.1 0 b = p.1 0 ^ 2 * p.2.2.1 2 b) ∧
    (∀ b, p.1 2 * p.2.2.1 1 b = p.1 1 ^ 2 * p.2.2.1 2 b) }
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
    (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))))
  · exact isClosed_forall fun i ↦ isClosed_forall fun j ↦ isClosed_forall fun a ↦
      isClosed_eq ((hz i).mul (hW j a)) ((hz j).mul (hW i a))
  · exact isClosed_forall fun a ↦ isClosed_forall fun b ↦
      isClosed_eq (((hW 0 a).pow 2).mul (hQ 1 b)) (((hW 1 a).pow 2).mul (hQ 0 b))
  · exact isClosed_forall fun a ↦ isClosed_forall fun b ↦
      isClosed_eq (((hz 0).mul (hW 0 a)).mul (hQ 2 b)) ((hW 2 a).mul (hQ 0 b))
  · exact isClosed_forall fun a ↦ isClosed_forall fun b ↦
      isClosed_eq (((hz 1).mul (hW 1 a)).mul (hQ 2 b)) ((hW 2 a).mul (hQ 1 b))
  · exact isClosed_forall fun b ↦
      isClosed_eq ((hz 2).mul (hQ 0 b)) (((hz 0).pow 2).mul (hQ 2 b))
  · exact isClosed_forall fun b ↦
      isClosed_eq ((hz 2).mul (hQ 1 b)) (((hz 1).pow 2).mul (hQ 2 b))

lemma isProperMap_f0 : IsProperMap f0 :=
  isProperMap_fst_of_compactSpace.comp isClosed_inX0.isProperMap_subtypeVal

lemma inX0_of_proj3 {z w q : Affine 3} (hw : w ≠ 0) (hq : q ≠ 0)
    (h1 : ∀ i j, z i * w j = z j * w i)
    (h2 : w 0 ^ 2 * q 1 = w 1 ^ 2 * q 0)
    (h3 : z 0 * w 0 * q 2 = w 2 * q 0)
    (h4 : z 1 * w 1 * q 2 = w 2 * q 1)
    (h5 : z 2 * q 0 = z 0 ^ 2 * q 2)
    (h6 : z 2 * q 1 = z 1 ^ 2 * q 2) :
    InX0 (z, proj3 w hw, proj3 q hq) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j a
    simp only [proj3, proj3Mat]
    have := h1 i j
    linear_combination (star (w a) / normSq3 w) * this
  · intro a b
    simp only [proj3, proj3Mat]
    linear_combination
      (star (w a) ^ 2 * star (q b) / (normSq3 w ^ 2 * normSq3 q)) * h2
  · intro a b
    simp only [proj3, proj3Mat]
    linear_combination (star (w a) * star (q b) / (normSq3 w * normSq3 q)) * h3
  · intro a b
    simp only [proj3, proj3Mat]
    linear_combination (star (w a) * star (q b) / (normSq3 w * normSq3 q)) * h4
  · intro b
    simp only [proj3, proj3Mat]
    linear_combination (star (q b) / normSq3 q) * h5
  · intro b
    simp only [proj3, proj3Mat]
    linear_combination (star (q b) / normSq3 q) * h6

noncomputable def mkX0 (z w q : Affine 3) (hw : w ≠ 0) (hq : q ≠ 0)
    (h : InX0 (z, proj3 w hw, proj3 q hq)) : X0 :=
  ⟨(z, proj3 w hw, proj3 q hq), h⟩

/-! Part 3: Five affine charts covering X0 -/

lemma vec3_ne_zero_of_eq_one {v : Affine 3} {i : Fin 3} (hi : v i = 1) : v ≠ 0 := by
  intro h0
  have : v i = 0 := congrFun h0 i
  rw [hi] at this
  exact one_ne_zero this

-- Chart 0: W 2 2 ≠ 0
def c0Z (u : Affine 3) : Affine 3 := ![u 0 * u 2, u 1 * u 2, u 2]
def c0W (u : Affine 3) : Affine 3 := ![u 0, u 1, 1]
def c0Q (u : Affine 3) : Affine 3 := ![u 0 ^ 2 * u 2, u 1 ^ 2 * u 2, 1]

lemma c0W_ne (u : Affine 3) : c0W u ≠ 0 := vec3_ne_zero_of_eq_one (i := 2) rfl
lemma c0Q_ne (u : Affine 3) : c0Q u ≠ 0 := vec3_ne_zero_of_eq_one (i := 2) rfl

noncomputable def c0Inv (u : Affine 3) : X0 :=
  mkX0 (c0Z u) (c0W u) (c0Q u) (c0W_ne u) (c0Q_ne u) <| by
    refine inX0_of_proj3 (c0W_ne u) (c0Q_ne u) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [c0Z, c0W] <;> ring
    · simp [c0W, c0Q]; ring
    · simp [c0Z, c0W, c0Q]; ring
    · simp [c0Z, c0W, c0Q]; ring
    · simp [c0Z, c0Q]; ring
    · simp [c0Z, c0Q]; ring

noncomputable def c0To (x : X0) : Affine 3 :=
  ![x.1.2.1.1 0 2 / x.1.2.1.1 2 2, x.1.2.1.1 1 2 / x.1.2.1.1 2 2, x.1.1 2]

-- Chart 1: W 1 1 ≠ 0 ∧ Q 2 2 ≠ 0
def c1Z (u : Affine 3) : Affine 3 := ![u 0 * u 1 * u 2, u 1 * u 2, u 1 * u 2 ^ 2]
def c1W (u : Affine 3) : Affine 3 := ![u 0, 1, u 2]
def c1Q (u : Affine 3) : Affine 3 := ![u 0 ^ 2 * u 1, u 1, 1]

lemma c1W_ne (u : Affine 3) : c1W u ≠ 0 := vec3_ne_zero_of_eq_one (i := 1) rfl
lemma c1Q_ne (u : Affine 3) : c1Q u ≠ 0 := vec3_ne_zero_of_eq_one (i := 2) rfl

noncomputable def c1Inv (u : Affine 3) : X0 :=
  mkX0 (c1Z u) (c1W u) (c1Q u) (c1W_ne u) (c1Q_ne u) <| by
    refine inX0_of_proj3 (c1W_ne u) (c1Q_ne u) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [c1Z, c1W] <;> ring
    · simp [c1W, c1Q]
    · simp [c1Z, c1W, c1Q]; ring
    · simp [c1Z, c1W, c1Q]; ring
    · simp [c1Z, c1Q]; ring
    · simp [c1Z, c1Q]; ring

noncomputable def c1To (x : X0) : Affine 3 :=
  ![x.1.2.1.1 0 1 / x.1.2.1.1 1 1, x.1.2.2.1 1 2 / x.1.2.2.1 2 2,
    x.1.2.1.1 2 1 / x.1.2.1.1 1 1]

-- Chart 2: W 1 1 ≠ 0 ∧ Q 1 1 ≠ 0
def c2Z (u : Affine 3) : Affine 3 := ![u 0 * u 1, u 1, u 1 ^ 2 * u 2]
def c2W (u : Affine 3) : Affine 3 := ![u 0, 1, u 1 * u 2]
def c2Q (u : Affine 3) : Affine 3 := ![u 0 ^ 2, 1, u 2]

lemma c2W_ne (u : Affine 3) : c2W u ≠ 0 := vec3_ne_zero_of_eq_one (i := 1) rfl
lemma c2Q_ne (u : Affine 3) : c2Q u ≠ 0 := vec3_ne_zero_of_eq_one (i := 1) rfl

noncomputable def c2Inv (u : Affine 3) : X0 :=
  mkX0 (c2Z u) (c2W u) (c2Q u) (c2W_ne u) (c2Q_ne u) <| by
    refine inX0_of_proj3 (c2W_ne u) (c2Q_ne u) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [c2Z, c2W] <;> ring
    · simp [c2W, c2Q]
    · simp [c2Z, c2W, c2Q]; ring
    · simp [c2Z, c2W, c2Q]
    · simp [c2Z, c2Q]; ring
    · simp [c2Z, c2Q]

noncomputable def c2To (x : X0) : Affine 3 :=
  ![x.1.2.1.1 0 1 / x.1.2.1.1 1 1, x.1.1 1, x.1.2.2.1 2 1 / x.1.2.2.1 1 1]

-- Chart 3: W 0 0 ≠ 0 ∧ Q 2 2 ≠ 0
def c3Z (u : Affine 3) : Affine 3 := ![u 0 * u 2, u 0 * u 1 * u 2, u 0 * u 2 ^ 2]
def c3W (u : Affine 3) : Affine 3 := ![1, u 1, u 2]
def c3Q (u : Affine 3) : Affine 3 := ![u 0, u 0 * u 1 ^ 2, 1]

lemma c3W_ne (u : Affine 3) : c3W u ≠ 0 := vec3_ne_zero_of_eq_one (i := 0) rfl
lemma c3Q_ne (u : Affine 3) : c3Q u ≠ 0 := vec3_ne_zero_of_eq_one (i := 2) rfl

noncomputable def c3Inv (u : Affine 3) : X0 :=
  mkX0 (c3Z u) (c3W u) (c3Q u) (c3W_ne u) (c3Q_ne u) <| by
    refine inX0_of_proj3 (c3W_ne u) (c3Q_ne u) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [c3Z, c3W] <;> ring
    · simp [c3W, c3Q]; ring
    · simp [c3Z, c3W, c3Q]; ring
    · simp [c3Z, c3W, c3Q]; ring
    · simp [c3Z, c3Q]; ring
    · simp [c3Z, c3Q]; ring

noncomputable def c3To (x : X0) : Affine 3 :=
  ![x.1.2.2.1 0 2 / x.1.2.2.1 2 2, x.1.2.1.1 1 0 / x.1.2.1.1 0 0,
    x.1.2.1.1 2 0 / x.1.2.1.1 0 0]

-- Chart 4: W 0 0 ≠ 0 ∧ Q 0 0 ≠ 0
def c4Z (u : Affine 3) : Affine 3 := ![u 0, u 0 * u 1, u 0 ^ 2 * u 2]
def c4W (u : Affine 3) : Affine 3 := ![1, u 1, u 0 * u 2]
def c4Q (u : Affine 3) : Affine 3 := ![1, u 1 ^ 2, u 2]

lemma c4W_ne (u : Affine 3) : c4W u ≠ 0 := vec3_ne_zero_of_eq_one (i := 0) rfl
lemma c4Q_ne (u : Affine 3) : c4Q u ≠ 0 := vec3_ne_zero_of_eq_one (i := 0) rfl

noncomputable def c4Inv (u : Affine 3) : X0 :=
  mkX0 (c4Z u) (c4W u) (c4Q u) (c4W_ne u) (c4Q_ne u) <| by
    refine inX0_of_proj3 (c4W_ne u) (c4Q_ne u) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i j; fin_cases i <;> fin_cases j <;> simp [c4Z, c4W] <;> ring
    · simp [c4W, c4Q]
    · simp [c4Z, c4W, c4Q]
    · simp [c4Z, c4W, c4Q]; ring
    · simp [c4Z, c4Q]
    · simp [c4Z, c4Q]; ring

noncomputable def c4To (x : X0) : Affine 3 :=
  ![x.1.1 0, x.1.2.1.1 1 0 / x.1.2.1.1 0 0, x.1.2.2.1 2 0 / x.1.2.2.1 0 0]

lemma continuous_mkX0 {z w q : Affine 3 → Affine 3}
    (hz : Continuous z) (hw : Continuous w) (hq : Continuous q)
    (hwne : ∀ u, w u ≠ 0) (hqne : ∀ u, q u ≠ 0)
    (hin : ∀ u, InX0 (z u, proj3 (w u) (hwne u), proj3 (q u) (hqne u))) :
    Continuous (fun u ↦ mkX0 (z u) (w u) (q u) (hwne u) (hqne u) (hin u)) := by
  refine Continuous.subtype_mk ?_ _
  refine hz.prodMk (Continuous.prodMk ?_ ?_)
  · refine Continuous.subtype_mk ?_ _
    exact continuousOn_proj3Mat.comp_continuous hw hwne
  · refine Continuous.subtype_mk ?_ _
    exact continuousOn_proj3Mat.comp_continuous hq hqne

lemma x0_cont_z (i : Fin 3) : Continuous (fun x : X0 ↦ x.1.1 i) :=
  (continuous_apply i).comp (continuous_fst.comp continuous_subtype_val)

lemma x0_cont_W (i j : Fin 3) : Continuous (fun x : X0 ↦ x.1.2.1.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))))

lemma x0_cont_Q (i j : Fin 3) : Continuous (fun x : X0 ↦ x.1.2.2.1 i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_snd.comp continuous_subtype_val))))

lemma continuous_fin3 {α : Type*} [TopologicalSpace α] {a b c : α → ℂ}
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) :
    Continuous (fun x ↦ ![a x, b x, c x]) := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i <;> assumption

lemma continuousOn_fin3 {α : Type*} [TopologicalSpace α] {s : Set α} {a b c : α → ℂ}
    (ha : ContinuousOn a s) (hb : ContinuousOn b s) (hc : ContinuousOn c s) :
    ContinuousOn (fun x ↦ ![a x, b x, c x]) s := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  fin_cases i <;> assumption

lemma contDiff_fin3 {a b c : Affine 3 → ℂ}
    (ha : ContDiff ℂ ω a) (hb : ContDiff ℂ ω b) (hc : ContDiff ℂ ω c) :
    ContDiff ℂ ω (fun u ↦ ![a u, b u, c u]) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i <;> assumption

lemma contDiffOn_fin3 {s : Set (Affine 3)} {a b c : Affine 3 → ℂ}
    (ha : ContDiffOn ℂ ω a s) (hb : ContDiffOn ℂ ω b s) (hc : ContDiffOn ℂ ω c s) :
    ContDiffOn ℂ ω (fun u ↦ ![a u, b u, c u]) s := by
  refine contDiffOn_pi.mpr fun i ↦ ?_
  fin_cases i <;> assumption

noncomputable def chart0 : OpenPartialHomeomorph X0 (Affine 3) where
  toFun := c0To
  invFun := c0Inv
  source := { x : X0 | x.1.2.1.1 2 2 ≠ 0 }
  target := Set.univ
  map_source' := fun _ _ ↦ trivial
  map_target' := fun u _ ↦ by
    change proj3Mat (c0W u) 2 2 ≠ 0
    rw [proj3Mat_diag_ne_zero_iff (c0W_ne u)]
    simp [c0W]
  left_inv' := fun x hx ↦ by
    set W := x.1.2.1
    set Q := x.1.2.2
    set z := x.1.1
    have hW22 : W.1 2 2 ≠ 0 := hx
    have hz0 : z 0 = (W.1 0 2 / W.1 2 2) * z 2 := by
      have h := x.2.1 0 2 2
      field_simp [hW22]; linear_combination h
    have hz1 : z 1 = (W.1 1 2 / W.1 2 2) * z 2 := by
      have h := x.2.1 1 2 2
      field_simp [hW22]; linear_combination h
    have hQ22 : Q.1 2 2 ≠ 0 := by
      intro hQ22_0
      obtain ⟨b, hb⟩ := Q.exists_diag_ne_zero
      have hQ2b : Q.1 2 b = 0 := by
        have hminor := Q.2.2.2.2 2 b 2 b
        rw [hQ22_0, zero_mul, Q.2.1 2 b] at hminor
        have : Complex.normSq (Q.1 2 b) = 0 := by
          have := congrArg Complex.re hminor
          simpa [Complex.star_def, Complex.mul_conj] using this.symm
        exact Complex.normSq_eq_zero.mp this
      have hQ0b : Q.1 0 b = 0 := by
        have h := x.2.2.2.1 2 b
        rw [hQ2b, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hW22
      have hQ1b : Q.1 1 b = 0 := by
        have h := x.2.2.2.2.1 2 b
        rw [hQ2b, mul_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left hW22
      fin_cases b
      · exact hb hQ0b
      · exact hb hQ1b
      · exact hb hQ2b
    have hQ02 : Q.1 0 2 = (W.1 0 2 / W.1 2 2) ^ 2 * z 2 * Q.1 2 2 := by
      have h : z 0 * W.1 0 2 * Q.1 2 2 = W.1 2 2 * Q.1 0 2 := x.2.2.2.1 2 2
      rw [hz0] at h
      field_simp [hW22] at h ⊢
      linear_combination -h
    have hQ12 : Q.1 1 2 = (W.1 1 2 / W.1 2 2) ^ 2 * z 2 * Q.1 2 2 := by
      have h : z 1 * W.1 1 2 * Q.1 2 2 = W.1 2 2 * Q.1 1 2 := x.2.2.2.2.1 2 2
      rw [hz1] at h
      field_simp [hW22] at h ⊢
      linear_combination -h
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [c0Inv, mkX0, c0Z, c0To, hz0, hz1, W, z]
    · symm
      refine P3.eq_proj3_of_col hW22 (c0W_ne (c0To x)) fun j ↦ ?_
      fin_cases j <;> simp [c0W, c0To, W] <;> field_simp [show x.1.2.1.1 2 2 ≠ 0 from hW22]
    · symm
      refine P3.eq_proj3_of_col hQ22 (c0Q_ne (c0To x)) fun j ↦ ?_
      fin_cases j <;> simp [c0Q, c0To, hQ02, hQ12, W, Q, z]
  right_inv' := fun u _ ↦ by
    ext i
    fin_cases i
    · change proj3Mat (c0W u) 0 2 / proj3Mat (c0W u) 2 2 = u 0
      rw [proj3Mat_div_diag (c0W_ne u) (i := 2) (by simp [c0W])]; simp [c0W]
    · change proj3Mat (c0W u) 1 2 / proj3Mat (c0W u) 2 2 = u 1
      rw [proj3Mat_div_diag (c0W_ne u) (i := 2) (by simp [c0W])]; simp [c0W]
    · simp [c0To, c0Inv, mkX0, c0Z]
  open_source := isOpen_ne_fun (x0_cont_W 2 2) continuous_const
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_fin3
    ((x0_cont_W 0 2).continuousOn.div (x0_cont_W 2 2).continuousOn fun _ hx ↦ hx)
    ((x0_cont_W 1 2).continuousOn.div (x0_cont_W 2 2).continuousOn fun _ hx ↦ hx)
    (x0_cont_z 2).continuousOn
  continuousOn_invFun := (continuous_mkX0
    (continuous_fin3 ((continuous_apply 0).mul (continuous_apply 2))
      ((continuous_apply 1).mul (continuous_apply 2)) (continuous_apply 2))
    (continuous_fin3 (continuous_apply 0) (continuous_apply 1) continuous_const)
    (continuous_fin3 (((continuous_apply 0).pow 2).mul (continuous_apply 2))
      (((continuous_apply 1).pow 2).mul (continuous_apply 2)) continuous_const)
    c0W_ne c0Q_ne (fun u ↦ (c0Inv u).2)).continuousOn

noncomputable def chart1 : OpenPartialHomeomorph X0 (Affine 3) where
  toFun := c1To
  invFun := c1Inv
  source := { x : X0 | x.1.2.1.1 1 1 ≠ 0 ∧ x.1.2.2.1 2 2 ≠ 0 }
  target := Set.univ
  map_source' := fun _ _ ↦ trivial
  map_target' := fun u _ ↦ by
    refine ⟨?_, ?_⟩
    · change proj3Mat (c1W u) 1 1 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c1W_ne u)]; simp [c1W]
    · change proj3Mat (c1Q u) 2 2 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c1Q_ne u)]; simp [c1Q]
  left_inv' := fun x hx ↦ by
    set W := x.1.2.1
    set Q := x.1.2.2
    set z := x.1.1
    have hW11 : W.1 1 1 ≠ 0 := hx.1
    have hQ22 : Q.1 2 2 ≠ 0 := hx.2
    have hz1 : z 1 = (Q.1 1 2 / Q.1 2 2) * (W.1 2 1 / W.1 1 1) := by
      have h := x.2.2.2.2.1 1 2
      field_simp [hW11, hQ22]; linear_combination h
    have hz0 : z 0 = (W.1 0 1 / W.1 1 1) * (Q.1 1 2 / Q.1 2 2) * (W.1 2 1 / W.1 1 1) := by
      have h : z 0 * W.1 1 1 = z 1 * W.1 0 1 := x.2.1 0 1 1
      rw [hz1] at h
      field_simp [hW11, hQ22] at h ⊢; linear_combination h
    have hz2 : z 2 = (Q.1 1 2 / Q.1 2 2) * (W.1 2 1 / W.1 1 1) ^ 2 := by
      have h : z 2 * W.1 1 1 = z 1 * W.1 2 1 := x.2.1 2 1 1
      rw [hz1] at h
      field_simp [hW11, hQ22] at h ⊢; linear_combination h
    have hQ02 : Q.1 0 2 = (W.1 0 1 / W.1 1 1) ^ 2 * (Q.1 1 2 / Q.1 2 2) * Q.1 2 2 := by
      have h := x.2.2.1 1 2
      field_simp [hW11, hQ22]; linear_combination -h
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [c1Inv, mkX0, c1Z, c1To, hz0, hz1, hz2, W, Q, z]
    · symm
      refine P3.eq_proj3_of_col hW11 (c1W_ne (c1To x)) fun j ↦ ?_
      fin_cases j <;> simp [c1W, c1To, W] <;> field_simp [show x.1.2.1.1 1 1 ≠ 0 from hW11]
    · symm
      refine P3.eq_proj3_of_col hQ22 (c1Q_ne (c1To x)) fun j ↦ ?_
      fin_cases j <;> simp [c1Q, c1To, hQ02, W, Q] <;> field_simp [show x.1.2.2.1 2 2 ≠ 0 from hQ22]
  right_inv' := fun u _ ↦ by
    ext i
    fin_cases i
    · change proj3Mat (c1W u) 0 1 / proj3Mat (c1W u) 1 1 = u 0
      rw [proj3Mat_div_diag (c1W_ne u) (i := 1) (by simp [c1W])]; simp [c1W]
    · change proj3Mat (c1Q u) 1 2 / proj3Mat (c1Q u) 2 2 = u 1
      rw [proj3Mat_div_diag (c1Q_ne u) (i := 2) (by simp [c1Q])]; simp [c1Q]
    · change proj3Mat (c1W u) 2 1 / proj3Mat (c1W u) 1 1 = u 2
      rw [proj3Mat_div_diag (c1W_ne u) (i := 1) (by simp [c1W])]; simp [c1W]
  open_source := (isOpen_ne_fun (x0_cont_W 1 1) continuous_const).inter
    (isOpen_ne_fun (x0_cont_Q 2 2) continuous_const)
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_fin3
    ((x0_cont_W 0 1).continuousOn.div (x0_cont_W 1 1).continuousOn fun _ hx ↦ hx.1)
    ((x0_cont_Q 1 2).continuousOn.div (x0_cont_Q 2 2).continuousOn fun _ hx ↦ hx.2)
    ((x0_cont_W 2 1).continuousOn.div (x0_cont_W 1 1).continuousOn fun _ hx ↦ hx.1)
  continuousOn_invFun := (continuous_mkX0
    (continuous_fin3 (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2))
      ((continuous_apply 1).mul (continuous_apply 2))
      ((continuous_apply 1).mul ((continuous_apply 2).pow 2)))
    (continuous_fin3 (continuous_apply 0) continuous_const (continuous_apply 2))
    (continuous_fin3 (((continuous_apply 0).pow 2).mul (continuous_apply 1))
      (continuous_apply 1) continuous_const)
    c1W_ne c1Q_ne (fun u ↦ (c1Inv u).2)).continuousOn

noncomputable def chart2 : OpenPartialHomeomorph X0 (Affine 3) where
  toFun := c2To
  invFun := c2Inv
  source := { x : X0 | x.1.2.1.1 1 1 ≠ 0 ∧ x.1.2.2.1 1 1 ≠ 0 }
  target := Set.univ
  map_source' := fun _ _ ↦ trivial
  map_target' := fun u _ ↦ by
    refine ⟨?_, ?_⟩
    · change proj3Mat (c2W u) 1 1 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c2W_ne u)]; simp [c2W]
    · change proj3Mat (c2Q u) 1 1 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c2Q_ne u)]; simp [c2Q]
  left_inv' := fun x hx ↦ by
    set W := x.1.2.1
    set Q := x.1.2.2
    set z := x.1.1
    have hW11 : W.1 1 1 ≠ 0 := hx.1
    have hQ11 : Q.1 1 1 ≠ 0 := hx.2
    have hW21 : W.1 2 1 = z 1 * (Q.1 2 1 / Q.1 1 1) * W.1 1 1 := by
      have h := x.2.2.2.2.1 1 1
      field_simp [hQ11]; linear_combination -h
    have hz0 : z 0 = (W.1 0 1 / W.1 1 1) * z 1 := by
      have h := x.2.1 0 1 1
      field_simp [hW11]; linear_combination h
    have hz2 : z 2 = z 1 ^ 2 * (Q.1 2 1 / Q.1 1 1) := by
      have h := x.2.2.2.2.2.2 1
      field_simp [hQ11]; linear_combination h
    have hQ01 : Q.1 0 1 = (W.1 0 1 / W.1 1 1) ^ 2 * Q.1 1 1 := by
      have h := x.2.2.1 1 1
      field_simp [hW11]; linear_combination -h
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [c2Inv, mkX0, c2Z, c2To, hz0, hz2, W, Q, z]
    · symm
      refine P3.eq_proj3_of_col hW11 (c2W_ne (c2To x)) fun j ↦ ?_
      fin_cases j <;> simp [c2W, c2To, hW21, W, Q, z] <;> field_simp [show x.1.2.1.1 1 1 ≠ 0 from hW11]
    · symm
      refine P3.eq_proj3_of_col hQ11 (c2Q_ne (c2To x)) fun j ↦ ?_
      fin_cases j <;> simp [c2Q, c2To, hQ01, W, Q] <;> field_simp [show x.1.2.2.1 1 1 ≠ 0 from hQ11]
  right_inv' := fun u _ ↦ by
    ext i
    fin_cases i
    · change proj3Mat (c2W u) 0 1 / proj3Mat (c2W u) 1 1 = u 0
      rw [proj3Mat_div_diag (c2W_ne u) (i := 1) (by simp [c2W])]; simp [c2W]
    · simp [c2To, c2Inv, mkX0, c2Z]
    · change proj3Mat (c2Q u) 2 1 / proj3Mat (c2Q u) 1 1 = u 2
      rw [proj3Mat_div_diag (c2Q_ne u) (i := 1) (by simp [c2Q])]; simp [c2Q]
  open_source := (isOpen_ne_fun (x0_cont_W 1 1) continuous_const).inter
    (isOpen_ne_fun (x0_cont_Q 1 1) continuous_const)
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_fin3
    ((x0_cont_W 0 1).continuousOn.div (x0_cont_W 1 1).continuousOn fun _ hx ↦ hx.1)
    (x0_cont_z 1).continuousOn
    ((x0_cont_Q 2 1).continuousOn.div (x0_cont_Q 1 1).continuousOn fun _ hx ↦ hx.2)
  continuousOn_invFun := (continuous_mkX0
    (continuous_fin3 ((continuous_apply 0).mul (continuous_apply 1))
      (continuous_apply 1) (((continuous_apply 1).pow 2).mul (continuous_apply 2)))
    (continuous_fin3 (continuous_apply 0) continuous_const
      ((continuous_apply 1).mul (continuous_apply 2)))
    (continuous_fin3 ((continuous_apply 0).pow 2) continuous_const (continuous_apply 2))
    c2W_ne c2Q_ne (fun u ↦ (c2Inv u).2)).continuousOn

noncomputable def chart3 : OpenPartialHomeomorph X0 (Affine 3) where
  toFun := c3To
  invFun := c3Inv
  source := { x : X0 | x.1.2.1.1 0 0 ≠ 0 ∧ x.1.2.2.1 2 2 ≠ 0 }
  target := Set.univ
  map_source' := fun _ _ ↦ trivial
  map_target' := fun u _ ↦ by
    refine ⟨?_, ?_⟩
    · change proj3Mat (c3W u) 0 0 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c3W_ne u)]; simp [c3W]
    · change proj3Mat (c3Q u) 2 2 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c3Q_ne u)]; simp [c3Q]
  left_inv' := fun x hx ↦ by
    set W := x.1.2.1
    set Q := x.1.2.2
    set z := x.1.1
    have hW00 : W.1 0 0 ≠ 0 := hx.1
    have hQ22 : Q.1 2 2 ≠ 0 := hx.2
    have hz0 : z 0 = (Q.1 0 2 / Q.1 2 2) * (W.1 2 0 / W.1 0 0) := by
      have h := x.2.2.2.1 0 2
      field_simp [hW00, hQ22]; linear_combination h
    have hz1 : z 1 = (Q.1 0 2 / Q.1 2 2) * (W.1 1 0 / W.1 0 0) * (W.1 2 0 / W.1 0 0) := by
      have h : z 1 * W.1 0 0 = z 0 * W.1 1 0 := x.2.1 1 0 0
      rw [hz0] at h
      field_simp [hW00, hQ22] at h ⊢; linear_combination h
    have hz2 : z 2 = (Q.1 0 2 / Q.1 2 2) * (W.1 2 0 / W.1 0 0) ^ 2 := by
      have h : z 2 * W.1 0 0 = z 0 * W.1 2 0 := x.2.1 2 0 0
      rw [hz0] at h
      field_simp [hW00, hQ22] at h ⊢; linear_combination h
    have hQ12 : Q.1 1 2 = (Q.1 0 2 / Q.1 2 2) * (W.1 1 0 / W.1 0 0) ^ 2 * Q.1 2 2 := by
      have h := x.2.2.1 0 2
      field_simp [hW00, hQ22]; linear_combination h
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [c3Inv, mkX0, c3Z, c3To, hz0, hz1, hz2, W, Q, z]
    · symm
      refine P3.eq_proj3_of_col hW00 (c3W_ne (c3To x)) fun j ↦ ?_
      fin_cases j <;> simp [c3W, c3To, W] <;> field_simp [show x.1.2.1.1 0 0 ≠ 0 from hW00]
    · symm
      refine P3.eq_proj3_of_col hQ22 (c3Q_ne (c3To x)) fun j ↦ ?_
      fin_cases j <;> simp [c3Q, c3To, hQ12, W, Q] <;> field_simp [show x.1.2.2.1 2 2 ≠ 0 from hQ22]
  right_inv' := fun u _ ↦ by
    ext i
    fin_cases i
    · change proj3Mat (c3Q u) 0 2 / proj3Mat (c3Q u) 2 2 = u 0
      rw [proj3Mat_div_diag (c3Q_ne u) (i := 2) (by simp [c3Q])]; simp [c3Q]
    · change proj3Mat (c3W u) 1 0 / proj3Mat (c3W u) 0 0 = u 1
      rw [proj3Mat_div_diag (c3W_ne u) (i := 0) (by simp [c3W])]; simp [c3W]
    · change proj3Mat (c3W u) 2 0 / proj3Mat (c3W u) 0 0 = u 2
      rw [proj3Mat_div_diag (c3W_ne u) (i := 0) (by simp [c3W])]; simp [c3W]
  open_source := (isOpen_ne_fun (x0_cont_W 0 0) continuous_const).inter
    (isOpen_ne_fun (x0_cont_Q 2 2) continuous_const)
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_fin3
    ((x0_cont_Q 0 2).continuousOn.div (x0_cont_Q 2 2).continuousOn fun _ hx ↦ hx.2)
    ((x0_cont_W 1 0).continuousOn.div (x0_cont_W 0 0).continuousOn fun _ hx ↦ hx.1)
    ((x0_cont_W 2 0).continuousOn.div (x0_cont_W 0 0).continuousOn fun _ hx ↦ hx.1)
  continuousOn_invFun := (continuous_mkX0
    (continuous_fin3 ((continuous_apply 0).mul (continuous_apply 2))
      (((continuous_apply 0).mul (continuous_apply 1)).mul (continuous_apply 2))
      ((continuous_apply 0).mul ((continuous_apply 2).pow 2)))
    (continuous_fin3 continuous_const (continuous_apply 1) (continuous_apply 2))
    (continuous_fin3 (continuous_apply 0)
      ((continuous_apply 0).mul ((continuous_apply 1).pow 2)) continuous_const)
    c3W_ne c3Q_ne (fun u ↦ (c3Inv u).2)).continuousOn

noncomputable def chart4 : OpenPartialHomeomorph X0 (Affine 3) where
  toFun := c4To
  invFun := c4Inv
  source := { x : X0 | x.1.2.1.1 0 0 ≠ 0 ∧ x.1.2.2.1 0 0 ≠ 0 }
  target := Set.univ
  map_source' := fun _ _ ↦ trivial
  map_target' := fun u _ ↦ by
    refine ⟨?_, ?_⟩
    · change proj3Mat (c4W u) 0 0 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c4W_ne u)]; simp [c4W]
    · change proj3Mat (c4Q u) 0 0 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c4Q_ne u)]; simp [c4Q]
  left_inv' := fun x hx ↦ by
    set W := x.1.2.1
    set Q := x.1.2.2
    set z := x.1.1
    have hW00 : W.1 0 0 ≠ 0 := hx.1
    have hQ00 : Q.1 0 0 ≠ 0 := hx.2
    have hW20 : W.1 2 0 = z 0 * (Q.1 2 0 / Q.1 0 0) * W.1 0 0 := by
      have h := x.2.2.2.1 0 0
      field_simp [hQ00]; linear_combination -h
    have hz1 : z 1 = z 0 * (W.1 1 0 / W.1 0 0) := by
      have h := x.2.1 1 0 0
      field_simp [hW00]; linear_combination h
    have hz2 : z 2 = z 0 ^ 2 * (Q.1 2 0 / Q.1 0 0) := by
      have h := x.2.2.2.2.2.1 0
      field_simp [hQ00]; linear_combination h
    have hQ10 : Q.1 1 0 = (W.1 1 0 / W.1 0 0) ^ 2 * Q.1 0 0 := by
      have h := x.2.2.1 0 0
      field_simp [hW00]; linear_combination h
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; fin_cases i <;> simp [c4Inv, mkX0, c4Z, c4To, hz1, hz2, W, Q, z]
    · symm
      refine P3.eq_proj3_of_col hW00 (c4W_ne (c4To x)) fun j ↦ ?_
      fin_cases j <;> simp [c4W, c4To, hW20, W, Q, z] <;> field_simp [show x.1.2.1.1 0 0 ≠ 0 from hW00]
    · symm
      refine P3.eq_proj3_of_col hQ00 (c4Q_ne (c4To x)) fun j ↦ ?_
      fin_cases j <;> simp [c4Q, c4To, hQ10, W, Q] <;> field_simp [show x.1.2.2.1 0 0 ≠ 0 from hQ00]
  right_inv' := fun u _ ↦ by
    ext i
    fin_cases i
    · simp [c4To, c4Inv, mkX0, c4Z]
    · change proj3Mat (c4W u) 1 0 / proj3Mat (c4W u) 0 0 = u 1
      rw [proj3Mat_div_diag (c4W_ne u) (i := 0) (by simp [c4W])]; simp [c4W]
    · change proj3Mat (c4Q u) 2 0 / proj3Mat (c4Q u) 0 0 = u 2
      rw [proj3Mat_div_diag (c4Q_ne u) (i := 0) (by simp [c4Q])]; simp [c4Q]
  open_source := (isOpen_ne_fun (x0_cont_W 0 0) continuous_const).inter
    (isOpen_ne_fun (x0_cont_Q 0 0) continuous_const)
  open_target := isOpen_univ
  continuousOn_toFun := continuousOn_fin3
    (x0_cont_z 0).continuousOn
    ((x0_cont_W 1 0).continuousOn.div (x0_cont_W 0 0).continuousOn fun _ hx ↦ hx.1)
    ((x0_cont_Q 2 0).continuousOn.div (x0_cont_Q 0 0).continuousOn fun _ hx ↦ hx.2)
  continuousOn_invFun := (continuous_mkX0
    (continuous_fin3 (continuous_apply 0) ((continuous_apply 0).mul (continuous_apply 1))
      (((continuous_apply 0).pow 2).mul (continuous_apply 2)))
    (continuous_fin3 continuous_const (continuous_apply 1)
      ((continuous_apply 0).mul (continuous_apply 2)))
    (continuous_fin3 continuous_const ((continuous_apply 1).pow 2) (continuous_apply 2))
    c4W_ne c4Q_ne (fun u ↦ (c4Inv u).2)).continuousOn

noncomputable def x0Charts : Fin 5 → OpenPartialHomeomorph X0 (Affine 3)
  | 0 => chart0
  | 1 => chart1
  | 2 => chart2
  | 3 => chart3
  | 4 => chart4

lemma x0Charts_cover (x : X0) : ∃ k : Fin 5, x ∈ (x0Charts k).source := by
  by_cases hW2 : x.1.2.1.1 2 2 ≠ 0
  · exact ⟨0, hW2⟩
  by_cases hW1 : x.1.2.1.1 1 1 ≠ 0
  · by_cases hQ2 : x.1.2.2.1 2 2 ≠ 0
    · exact ⟨1, hW1, hQ2⟩
    by_cases hQ1 : x.1.2.2.1 1 1 ≠ 0
    · exact ⟨2, hW1, hQ1⟩
    exfalso
    obtain ⟨b, hb⟩ := x.1.2.2.exists_diag_ne_zero
    fin_cases b
    · have h10 : x.1.2.2.1 1 0 = 0 := by
        have hminor := x.1.2.2.2.2.2.2 1 0 1 0
        rw [not_not.mp hQ1, zero_mul, x.1.2.2.2.1 1 0] at hminor
        have : Complex.normSq (x.1.2.2.1 1 0) = 0 := by
          have := congrArg Complex.re hminor
          simpa [Complex.star_def, Complex.mul_conj] using this.symm
        exact Complex.normSq_eq_zero.mp this
      have heq := x.2.2.1 1 0
      rw [h10, mul_zero] at heq
      exact (mul_ne_zero (pow_ne_zero 2 hW1) hb) heq.symm
    · exact hQ1 hb
    · exact hQ2 hb
  · have hW0 : x.1.2.1.1 0 0 ≠ 0 := by
      obtain ⟨a, ha⟩ := x.1.2.1.exists_diag_ne_zero
      fin_cases a
      · exact ha
      · exact (hW1 ha).elim
      · exact (hW2 ha).elim
    by_cases hQ2 : x.1.2.2.1 2 2 ≠ 0
    · exact ⟨3, hW0, hQ2⟩
    by_cases hQ0 : x.1.2.2.1 0 0 ≠ 0
    · exact ⟨4, hW0, hQ0⟩
    exfalso
    obtain ⟨b, hb⟩ := x.1.2.2.exists_diag_ne_zero
    fin_cases b
    · exact hQ0 hb
    · have h01 : x.1.2.2.1 0 1 = 0 := by
        have hminor := x.1.2.2.2.2.2.2 0 1 0 1
        rw [not_not.mp hQ0, zero_mul, x.1.2.2.2.1 0 1] at hminor
        have : Complex.normSq (x.1.2.2.1 0 1) = 0 := by
          have := congrArg Complex.re hminor
          simpa [Complex.star_def, Complex.mul_conj] using this.symm
        exact Complex.normSq_eq_zero.mp this
      have heq := x.2.2.1 0 1
      rw [h01, mul_zero] at heq
      exact (mul_ne_zero (pow_ne_zero 2 hW0) hb) heq
    · exact hQ2 hb

noncomputable instance instChartedSpaceX0 : ChartedSpace (Affine 3) X0 where
  atlas := Set.range x0Charts
  chartAt x := x0Charts (Classical.choose (x0Charts_cover x))
  mem_chart_source x := Classical.choose_spec (x0Charts_cover x)
  chart_mem_atlas x := ⟨_, rfl⟩

lemma contDiffOn_x0Chart_comp_mkX0 (j : Fin 5)
    {z w q : Affine 3 → Affine 3}
    (hz : ContDiff ℂ ω z) (hw : ContDiff ℂ ω w) (hq : ContDiff ℂ ω q)
    (hwne : ∀ u, w u ≠ 0) (hqne : ∀ u, q u ≠ 0)
    (hin : ∀ u, InX0 (z u, proj3 (w u) (hwne u), proj3 (q u) (hqne u))) :
    let F := fun u ↦ mkX0 (z u) (w u) (q u) (hwne u) (hqne u) (hin u)
    ContDiffOn ℂ ω (x0Charts j ∘ F) (F ⁻¹' (x0Charts j).source) := by
  intro F
  have hzi : ∀ i, ContDiffOn ℂ ω (fun u ↦ z u i) (F ⁻¹' (x0Charts j).source) := fun i ↦
    ((contDiff_apply ℂ ℂ i).comp hz).contDiffOn
  have hwi : ∀ i, ContDiffOn ℂ ω (fun u ↦ w u i) (F ⁻¹' (x0Charts j).source) := fun i ↦
    ((contDiff_apply ℂ ℂ i).comp hw).contDiffOn
  have hqi : ∀ i, ContDiffOn ℂ ω (fun u ↦ q u i) (F ⁻¹' (x0Charts j).source) := fun i ↦
    ((contDiff_apply ℂ ℂ i).comp hq).contDiffOn
  fin_cases j
  · have hcongr : Set.EqOn (x0Charts 0 ∘ F) (fun u ↦ ![w u 0 / w u 2, w u 1 / w u 2, z u 2])
        (F ⁻¹' (x0Charts 0).source) := by
      intro u hu
      have hw2 : w u 2 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hwne u) 2).mp hu
      ext k; fin_cases k
      · exact proj3Mat_div_diag (hwne u) hw2 0
      · exact proj3Mat_div_diag (hwne u) hw2 1
      · rfl
    refine (contDiffOn_fin3 ?_ ?_ (hzi 2)).congr hcongr
    · exact (hwi 0).div (hwi 2) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 2).mp hu
    · exact (hwi 1).div (hwi 2) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 2).mp hu
  · have hcongr : Set.EqOn (x0Charts 1 ∘ F) (fun u ↦ ![w u 0 / w u 1, q u 1 / q u 2, w u 2 / w u 1])
        (F ⁻¹' (x0Charts 1).source) := by
      intro u hu
      have hw1 : w u 1 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hwne u) 1).mp hu.1
      have hq2 : q u 2 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hqne u) 2).mp hu.2
      ext k; fin_cases k
      · exact proj3Mat_div_diag (hwne u) hw1 0
      · exact proj3Mat_div_diag (hqne u) hq2 1
      · exact proj3Mat_div_diag (hwne u) hw1 2
    refine (contDiffOn_fin3 ?_ ?_ ?_).congr hcongr
    · exact (hwi 0).div (hwi 1) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 1).mp hu.1
    · exact (hqi 1).div (hqi 2) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hqne u) 2).mp hu.2
    · exact (hwi 2).div (hwi 1) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 1).mp hu.1
  · have hcongr : Set.EqOn (x0Charts 2 ∘ F) (fun u ↦ ![w u 0 / w u 1, z u 1, q u 2 / q u 1])
        (F ⁻¹' (x0Charts 2).source) := by
      intro u hu
      have hw1 : w u 1 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hwne u) 1).mp hu.1
      have hq1 : q u 1 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hqne u) 1).mp hu.2
      ext k; fin_cases k
      · exact proj3Mat_div_diag (hwne u) hw1 0
      · rfl
      · exact proj3Mat_div_diag (hqne u) hq1 2
    refine (contDiffOn_fin3 ?_ (hzi 1) ?_).congr hcongr
    · exact (hwi 0).div (hwi 1) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 1).mp hu.1
    · exact (hqi 2).div (hqi 1) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hqne u) 1).mp hu.2
  · have hcongr : Set.EqOn (x0Charts 3 ∘ F) (fun u ↦ ![q u 0 / q u 2, w u 1 / w u 0, w u 2 / w u 0])
        (F ⁻¹' (x0Charts 3).source) := by
      intro u hu
      have hw0 : w u 0 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hwne u) 0).mp hu.1
      have hq2 : q u 2 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hqne u) 2).mp hu.2
      ext k; fin_cases k
      · exact proj3Mat_div_diag (hqne u) hq2 0
      · exact proj3Mat_div_diag (hwne u) hw0 1
      · exact proj3Mat_div_diag (hwne u) hw0 2
    refine (contDiffOn_fin3 ?_ ?_ ?_).congr hcongr
    · exact (hqi 0).div (hqi 2) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hqne u) 2).mp hu.2
    · exact (hwi 1).div (hwi 0) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 0).mp hu.1
    · exact (hwi 2).div (hwi 0) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 0).mp hu.1
  · have hcongr : Set.EqOn (x0Charts 4 ∘ F) (fun u ↦ ![z u 0, w u 1 / w u 0, q u 2 / q u 0])
        (F ⁻¹' (x0Charts 4).source) := by
      intro u hu
      have hw0 : w u 0 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hwne u) 0).mp hu.1
      have hq0 : q u 0 ≠ 0 := (proj3Mat_diag_ne_zero_iff (hqne u) 0).mp hu.2
      ext k; fin_cases k
      · rfl
      · exact proj3Mat_div_diag (hwne u) hw0 1
      · exact proj3Mat_div_diag (hqne u) hq0 2
    refine (contDiffOn_fin3 (hzi 0) ?_ ?_).congr hcongr
    · exact (hwi 1).div (hwi 0) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hwne u) 0).mp hu.1
    · exact (hqi 2).div (hqi 0) fun u hu ↦ (proj3Mat_diag_ne_zero_iff (hqne u) 0).mp hu.2

lemma contDiff_coord (i : Fin 3) : ContDiff ℂ ω (fun u : Affine 3 ↦ u i) :=
  contDiff_apply ℂ ℂ i

instance instIsManifoldX0 : IsManifold 𝓘(ℂ, Affine 3) ω X0 := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, Affine 3) ω X0 fun e e' he he' ↦ ?_
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  have hdom : (𝓘(ℂ, Affine 3).symm ⁻¹' ((x0Charts i).symm ≫ₕ x0Charts j).source ∩
      Set.range 𝓘(ℂ, Affine 3)) = (x0Charts i).symm ⁻¹' (x0Charts j).source := by
    have ht : (x0Charts i).target = Set.univ := by fin_cases i <;> rfl
    ext u
    simp [OpenPartialHomeomorph.trans_source, ht]
  rw [hdom]
  change ContDiffOn ℂ ω (x0Charts j ∘ (x0Charts i).symm) ((x0Charts i).symm ⁻¹' (x0Charts j).source)
  fin_cases i
  · exact contDiffOn_x0Chart_comp_mkX0 j
      (contDiff_fin3 ((contDiff_coord 0).mul (contDiff_coord 2))
        ((contDiff_coord 1).mul (contDiff_coord 2)) (contDiff_coord 2))
      (contDiff_fin3 (contDiff_coord 0) (contDiff_coord 1) contDiff_const)
      (contDiff_fin3 (((contDiff_coord 0).pow 2).mul (contDiff_coord 2))
        (((contDiff_coord 1).pow 2).mul (contDiff_coord 2)) contDiff_const)
      c0W_ne c0Q_ne (fun u ↦ (c0Inv u).2)
  · exact contDiffOn_x0Chart_comp_mkX0 j
      (contDiff_fin3 (((contDiff_coord 0).mul (contDiff_coord 1)).mul (contDiff_coord 2))
        ((contDiff_coord 1).mul (contDiff_coord 2))
        ((contDiff_coord 1).mul ((contDiff_coord 2).pow 2)))
      (contDiff_fin3 (contDiff_coord 0) contDiff_const (contDiff_coord 2))
      (contDiff_fin3 (((contDiff_coord 0).pow 2).mul (contDiff_coord 1))
        (contDiff_coord 1) contDiff_const)
      c1W_ne c1Q_ne (fun u ↦ (c1Inv u).2)
  · exact contDiffOn_x0Chart_comp_mkX0 j
      (contDiff_fin3 ((contDiff_coord 0).mul (contDiff_coord 1))
        (contDiff_coord 1) (((contDiff_coord 1).pow 2).mul (contDiff_coord 2)))
      (contDiff_fin3 (contDiff_coord 0) contDiff_const
        ((contDiff_coord 1).mul (contDiff_coord 2)))
      (contDiff_fin3 ((contDiff_coord 0).pow 2) contDiff_const (contDiff_coord 2))
      c2W_ne c2Q_ne (fun u ↦ (c2Inv u).2)
  · exact contDiffOn_x0Chart_comp_mkX0 j
      (contDiff_fin3 ((contDiff_coord 0).mul (contDiff_coord 2))
        (((contDiff_coord 0).mul (contDiff_coord 1)).mul (contDiff_coord 2))
        ((contDiff_coord 0).mul ((contDiff_coord 2).pow 2)))
      (contDiff_fin3 contDiff_const (contDiff_coord 1) (contDiff_coord 2))
      (contDiff_fin3 (contDiff_coord 0)
        ((contDiff_coord 0).mul ((contDiff_coord 1).pow 2)) contDiff_const)
      c3W_ne c3Q_ne (fun u ↦ (c3Inv u).2)
  · exact contDiffOn_x0Chart_comp_mkX0 j
      (contDiff_fin3 (contDiff_coord 0) ((contDiff_coord 0).mul (contDiff_coord 1))
        (((contDiff_coord 0).pow 2).mul (contDiff_coord 2)))
      (contDiff_fin3 contDiff_const (contDiff_coord 1)
        ((contDiff_coord 0).mul (contDiff_coord 2)))
      (contDiff_fin3 contDiff_const ((contDiff_coord 1).pow 2) (contDiff_coord 2))
      c4W_ne c4Q_ne (fun u ↦ (c4Inv u).2)

instance instConnectedSpaceX0 : ConnectedSpace X0 := by
  let p1 : X0 := c0Inv ![1, 1, 1]
  have hp1_mem : ∀ k : Fin 5, p1 ∈ (x0Charts k).source := by
    intro k
    fin_cases k
    · change proj3Mat (c0W ![1, 1, 1]) 2 2 ≠ 0
      rw [proj3Mat_diag_ne_zero_iff (c0W_ne _)]; simp [c0W]
    · refine ⟨?_, ?_⟩
      · change proj3Mat (c0W ![1, 1, 1]) 1 1 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0W_ne _)]; simp [c0W]
      · change proj3Mat (c0Q ![1, 1, 1]) 2 2 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0Q_ne _)]; simp [c0Q]
    · refine ⟨?_, ?_⟩
      · change proj3Mat (c0W ![1, 1, 1]) 1 1 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0W_ne _)]; simp [c0W]
      · change proj3Mat (c0Q ![1, 1, 1]) 1 1 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0Q_ne _)]; simp [c0Q]
    · refine ⟨?_, ?_⟩
      · change proj3Mat (c0W ![1, 1, 1]) 0 0 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0W_ne _)]; simp [c0W]
      · change proj3Mat (c0Q ![1, 1, 1]) 2 2 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0Q_ne _)]; simp [c0Q]
    · refine ⟨?_, ?_⟩
      · change proj3Mat (c0W ![1, 1, 1]) 0 0 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0W_ne _)]; simp [c0W]
      · change proj3Mat (c0Q ![1, 1, 1]) 0 0 ≠ 0
        rw [proj3Mat_diag_ne_zero_iff (c0Q_ne _)]; simp [c0Q]
  have hconn : ∀ k : Fin 5, IsConnected (x0Charts k).source := by
    intro k
    refine ⟨⟨p1, hp1_mem k⟩, ?_⟩
    have h2 : (x0Charts k).target = Set.univ := by fin_cases k <;> rfl
    have himg : (x0Charts k).source = (x0Charts k).symm '' Set.univ := by
      have h1 := (x0Charts k).symm_image_target_eq_source
      rw [← h2, h1]
    rw [himg]
    exact isPreconnected_univ.image _ (h2 ▸ (x0Charts k).continuousOn_invFun)
  have hunion : (⋃ k : Fin 5, (x0Charts k).source) = Set.univ := by
    ext x; simp [x0Charts_cover x]
  exact {
    isPreconnected_univ := by
      rw [← hunion]
      exact isPreconnected_iUnion ⟨p1, Set.mem_iInter.mpr hp1_mem⟩ (fun k ↦ (hconn k).isPreconnected)
    toNonempty := ⟨p1⟩
  }

/-! Part 4: IsProperModification and Torus 3 lift on X0 -/

lemma x0Charts_mem_maximalAtlas (k : Fin 5) :
    x0Charts k ∈ maximalAtlas 𝓘(ℂ, Affine 3) ω X0 :=
  subset_maximalAtlas (⟨k, rfl⟩ : x0Charts k ∈ atlas (Affine 3) X0)

lemma contMDiff_f0 : ContMDiff 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω f0 := by
  intro x
  obtain ⟨k, hk⟩ := x0Charts_cover x
  have h1 : ContMDiffOn 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω f0 (x0Charts k).source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (x0Charts_mem_maximalAtlas k)
      (chart_mem_maximalAtlas (0 : Affine 3)) Set.Subset.rfl (fun _ _ ↦ Set.mem_univ _)]
    have hcd : ContDiff ℂ ω (f0 ∘ (x0Charts k).symm) := by
      fin_cases k
      · exact contDiff_fin3 ((contDiff_coord 0).mul (contDiff_coord 2))
          ((contDiff_coord 1).mul (contDiff_coord 2)) (contDiff_coord 2)
      · exact contDiff_fin3 (((contDiff_coord 0).mul (contDiff_coord 1)).mul (contDiff_coord 2))
          ((contDiff_coord 1).mul (contDiff_coord 2))
          ((contDiff_coord 1).mul ((contDiff_coord 2).pow 2))
      · exact contDiff_fin3 ((contDiff_coord 0).mul (contDiff_coord 1))
          (contDiff_coord 1) (((contDiff_coord 1).pow 2).mul (contDiff_coord 2))
      · exact contDiff_fin3 ((contDiff_coord 0).mul (contDiff_coord 2))
          (((contDiff_coord 0).mul (contDiff_coord 1)).mul (contDiff_coord 2))
          ((contDiff_coord 0).mul ((contDiff_coord 2).pow 2))
      · exact contDiff_fin3 (contDiff_coord 0) ((contDiff_coord 0).mul (contDiff_coord 1))
          (((contDiff_coord 0).pow 2).mul (contDiff_coord 2))
    exact hcd.contDiffOn
  exact h1.contMDiffAt ((x0Charts k).open_source.mem_nhds hk)

lemma qVec_ne_zero {w : Affine 3} (hw : w ≠ 0) : (![w 0 ^ 2, w 1 ^ 2, w 2] : Affine 3) ≠ 0 := by
  intro hq0
  apply hw
  ext i
  fin_cases i
  · have := congrFun hq0 0; simpa using this
  · have := congrFun hq0 1; simpa using this
  · have := congrFun hq0 2; simpa using this

noncomputable def g0 (z : Affine 3) : X0 :=
  if hz : z = 0 then c0Inv 0
  else
    let q : Affine 3 := ![z 0 ^ 2, z 1 ^ 2, z 2]
    mkX0 z z q hz (qVec_ne_zero hz) <| by
      refine inX0_of_proj3 hz (qVec_ne_zero hz) ?_ ?_ ?_ ?_ ?_ ?_
      · intro i j; ring
      · simp; ring
      · simp; ring
      · simp; ring
      · simp; ring
      · simp; ring

lemma f0_g0 (z : Affine 3) : f0 (g0 z) = z := by
  by_cases hz : z = 0
  · subst hz; ext i; fin_cases i <;> simp [g0, f0, c0Inv, mkX0, c0Z]
  · simp [g0, hz, f0, mkX0]

lemma surjective_f0 : Function.Surjective f0 := fun z ↦ ⟨g0 z, f0_g0 z⟩

lemma g0_f0_of_ne_zero {x : X0} (hx : f0 x ≠ 0) : g0 (f0 x) = x := by
  have hz : x.1.1 ≠ 0 := hx
  obtain ⟨k, hk⟩ := x0Charts_cover x
  have hleft : g0 (f0 x) = x := by
    -- Compare via x = (x0Charts k).symm (x0Charts k x)
    set u := x0Charts k x
    have hx_eq : x = (x0Charts k).symm u := ((x0Charts k).left_inv hk).symm
    rw [hx_eq]
    have hfu : f0 ((x0Charts k).symm u) ≠ 0 := by rwa [← hx_eq]
    simp only [g0, hfu, ↓reduceDIte]
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · fin_cases k
      · have hu2 : u 2 ≠ 0 := by
          intro h0; apply hfu; change c0Z u = 0; ext i; fin_cases i <;> simp [c0Z, h0]
        apply Subtype.ext
        change proj3Mat (c0Z u) = proj3Mat (c0W u)
        have : c0Z u = u 2 • c0W u := by ext i; fin_cases i <;> simp [c0Z, c0W] <;> ring
        rw [this, proj3Mat_smul hu2]
      · have hu12 : u 1 * u 2 ≠ 0 := by
          intro h0; apply hfu; change c1Z u = 0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · ext i; fin_cases i <;> simp [c1Z, h1]
          · ext i; fin_cases i <;> simp [c1Z, h2]
        apply Subtype.ext
        change proj3Mat (c1Z u) = proj3Mat (c1W u)
        have : c1Z u = (u 1 * u 2) • c1W u := by ext i; fin_cases i <;> simp [c1Z, c1W] <;> ring
        rw [this, proj3Mat_smul hu12]
      · have hu1 : u 1 ≠ 0 := by
          intro h0; apply hfu; change c2Z u = 0; ext i; fin_cases i <;> simp [c2Z, h0]
        apply Subtype.ext
        change proj3Mat (c2Z u) = proj3Mat (c2W u)
        have : c2Z u = u 1 • c2W u := by ext i; fin_cases i <;> simp [c2Z, c2W] <;> ring
        rw [this, proj3Mat_smul hu1]
      · have hu02 : u 0 * u 2 ≠ 0 := by
          intro h0; apply hfu; change c3Z u = 0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · ext i; fin_cases i <;> simp [c3Z, h1]
          · ext i; fin_cases i <;> simp [c3Z, h2]
        apply Subtype.ext
        change proj3Mat (c3Z u) = proj3Mat (c3W u)
        have : c3Z u = (u 0 * u 2) • c3W u := by ext i; fin_cases i <;> simp [c3Z, c3W] <;> ring
        rw [this, proj3Mat_smul hu02]
      · have hu0 : u 0 ≠ 0 := by
          intro h0; apply hfu; change c4Z u = 0; ext i; fin_cases i <;> simp [c4Z, h0]
        apply Subtype.ext
        change proj3Mat (c4Z u) = proj3Mat (c4W u)
        have : c4Z u = u 0 • c4W u := by ext i; fin_cases i <;> simp [c4Z, c4W] <;> ring
        rw [this, proj3Mat_smul hu0]
    · fin_cases k
      · have hu2 : u 2 ≠ 0 := by
          intro h0; apply hfu; change c0Z u = 0; ext i; fin_cases i <;> simp [c0Z, h0]
        apply Subtype.ext
        change proj3Mat ![c0Z u 0 ^ 2, c0Z u 1 ^ 2, c0Z u 2] = proj3Mat (c0Q u)
        have : ![c0Z u 0 ^ 2, c0Z u 1 ^ 2, c0Z u 2] = u 2 • c0Q u := by
          ext i; fin_cases i <;> simp [c0Z, c0Q] <;> ring
        rw [this, proj3Mat_smul hu2]
      · have hu12 : u 1 * u 2 ^ 2 ≠ 0 := by
          intro h0; apply hfu; change c1Z u = 0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · ext i; fin_cases i <;> simp [c1Z, h1]
          · have h2' : u 2 = 0 := eq_zero_of_pow_eq_zero h2
            ext i; fin_cases i <;> simp [c1Z, h2']
        apply Subtype.ext
        change proj3Mat ![c1Z u 0 ^ 2, c1Z u 1 ^ 2, c1Z u 2] = proj3Mat (c1Q u)
        have : ![c1Z u 0 ^ 2, c1Z u 1 ^ 2, c1Z u 2] = (u 1 * u 2 ^ 2) • c1Q u := by
          ext i; fin_cases i <;> simp [c1Z, c1Q] <;> ring
        rw [this, proj3Mat_smul hu12]
      · have hu1 : u 1 ^ 2 ≠ 0 := by
          intro h0; apply hfu; change c2Z u = 0
          have h1 : u 1 = 0 := eq_zero_of_pow_eq_zero h0
          ext i; fin_cases i <;> simp [c2Z, h1]
        apply Subtype.ext
        change proj3Mat ![c2Z u 0 ^ 2, c2Z u 1 ^ 2, c2Z u 2] = proj3Mat (c2Q u)
        have : ![c2Z u 0 ^ 2, c2Z u 1 ^ 2, c2Z u 2] = (u 1 ^ 2) • c2Q u := by
          ext i; fin_cases i <;> simp [c2Z, c2Q] <;> ring
        rw [this, proj3Mat_smul hu1]
      · have hu02 : u 0 * u 2 ^ 2 ≠ 0 := by
          intro h0; apply hfu; change c3Z u = 0
          rcases mul_eq_zero.mp h0 with h1 | h2
          · ext i; fin_cases i <;> simp [c3Z, h1]
          · have h2' : u 2 = 0 := eq_zero_of_pow_eq_zero h2
            ext i; fin_cases i <;> simp [c3Z, h2']
        apply Subtype.ext
        change proj3Mat ![c3Z u 0 ^ 2, c3Z u 1 ^ 2, c3Z u 2] = proj3Mat (c3Q u)
        have : ![c3Z u 0 ^ 2, c3Z u 1 ^ 2, c3Z u 2] = (u 0 * u 2 ^ 2) • c3Q u := by
          ext i; fin_cases i <;> simp [c3Z, c3Q] <;> ring
        rw [this, proj3Mat_smul hu02]
      · have hu0 : u 0 ^ 2 ≠ 0 := by
          intro h0; apply hfu; change c4Z u = 0
          have h1 : u 0 = 0 := eq_zero_of_pow_eq_zero h0
          ext i; fin_cases i <;> simp [c4Z, h1]
        apply Subtype.ext
        change proj3Mat ![c4Z u 0 ^ 2, c4Z u 1 ^ 2, c4Z u 2] = proj3Mat (c4Q u)
        have : ![c4Z u 0 ^ 2, c4Z u 1 ^ 2, c4Z u 2] = (u 0 ^ 2) • c4Q u := by
          ext i; fin_cases i <;> simp [c4Z, c4Q] <;> ring
        rw [this, proj3Mat_smul hu0]
  exact hleft

lemma contMDiffOn_g0 :
    ContMDiffOn 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω g0 ({0} : Set (Affine 3))ᶜ := by
  intro z hz
  have hz_ne : z ≠ 0 := hz
  have hex : ∃ i : Fin 3, z i ≠ 0 := by
    by_contra h; simp only [not_exists, not_ne_iff] at h; apply hz_ne; ext i; exact h i
  obtain ⟨i, hi⟩ := hex
  fin_cases i
  · -- z 0 ≠ 0 -> chart 4
    let U : Set (Affine 3) := { w | w 0 ≠ 0 }
    have hUopen : IsOpen U := isOpen_ne_fun (continuous_apply 0) continuous_const
    have hmaps : Set.MapsTo g0 U (x0Charts 4).source := by
      intro w hw
      have hwne : w ≠ 0 := fun h ↦ hw (congrFun h 0)
      simp only [g0, hwne, ↓reduceDIte, x0Charts, chart4, mkX0, proj3]
      refine ⟨?_, ?_⟩
      · exact (proj3Mat_diag_ne_zero_iff hwne 0).mpr hw
      · refine (proj3Mat_diag_ne_zero_iff (qVec_ne_zero hwne) 0).mpr ?_
        simpa using pow_ne_zero 2 hw
    have hcd : ContMDiffOn 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω g0 U := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (chart_mem_maximalAtlas (0 : Affine 3))
        (x0Charts_mem_maximalAtlas 4) (Set.subset_univ _) hmaps]
      have hcongr : Set.EqOn (x0Charts 4 ∘ g0) (fun w ↦ ![w 0, w 1 / w 0, w 2 / w 0 ^ 2]) U := by
        intro w hw
        have hwne : w ≠ 0 := fun h ↦ hw (congrFun h 0)
        simp only [Function.comp_apply, g0, hwne, ↓reduceDIte, x0Charts, chart4, mkX0, proj3]
        ext k; fin_cases k
        · rfl
        · exact proj3Mat_div_diag hwne hw 1
        · exact proj3Mat_div_diag (qVec_ne_zero hwne) (by simpa using pow_ne_zero 2 hw) 2
      have hcd' : ContDiffOn ℂ ω (fun w : Affine 3 ↦ ![w 0, w 1 / w 0, w 2 / w 0 ^ 2]) U :=
        contDiffOn_fin3 (contDiff_coord 0).contDiffOn
          ((contDiff_coord 1).contDiffOn.div (contDiff_coord 0).contDiffOn fun _ hw ↦ hw)
          ((contDiff_coord 2).contDiffOn.div ((contDiff_coord 0).pow 2).contDiffOn
            fun _ hw ↦ pow_ne_zero 2 hw)
      simpa [chartAt_self_eq] using hcd'.congr hcongr
    exact (hcd.contMDiffAt (hUopen.mem_nhds hi)).contMDiffWithinAt
  · -- z 1 ≠ 0 -> chart 2
    let U : Set (Affine 3) := { w | w 1 ≠ 0 }
    have hUopen : IsOpen U := isOpen_ne_fun (continuous_apply 1) continuous_const
    have hmaps : Set.MapsTo g0 U (x0Charts 2).source := by
      intro w hw
      have hwne : w ≠ 0 := fun h ↦ hw (congrFun h 1)
      simp only [g0, hwne, ↓reduceDIte, x0Charts, chart2, mkX0, proj3]
      refine ⟨?_, ?_⟩
      · exact (proj3Mat_diag_ne_zero_iff hwne 1).mpr hw
      · refine (proj3Mat_diag_ne_zero_iff (qVec_ne_zero hwne) 1).mpr ?_
        simpa using pow_ne_zero 2 hw
    have hcd : ContMDiffOn 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω g0 U := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (chart_mem_maximalAtlas (0 : Affine 3))
        (x0Charts_mem_maximalAtlas 2) (Set.subset_univ _) hmaps]
      have hcongr : Set.EqOn (x0Charts 2 ∘ g0) (fun w ↦ ![w 0 / w 1, w 1, w 2 / w 1 ^ 2]) U := by
        intro w hw
        have hwne : w ≠ 0 := fun h ↦ hw (congrFun h 1)
        simp only [Function.comp_apply, g0, hwne, ↓reduceDIte, x0Charts, chart2, mkX0, proj3]
        ext k; fin_cases k
        · exact proj3Mat_div_diag hwne hw 0
        · rfl
        · exact proj3Mat_div_diag (qVec_ne_zero hwne) (by simpa using pow_ne_zero 2 hw) 2
      have hcd' : ContDiffOn ℂ ω (fun w : Affine 3 ↦ ![w 0 / w 1, w 1, w 2 / w 1 ^ 2]) U :=
        contDiffOn_fin3
          ((contDiff_coord 0).contDiffOn.div (contDiff_coord 1).contDiffOn fun _ hw ↦ hw)
          (contDiff_coord 1).contDiffOn
          ((contDiff_coord 2).contDiffOn.div ((contDiff_coord 1).pow 2).contDiffOn
            fun _ hw ↦ pow_ne_zero 2 hw)
      simpa [chartAt_self_eq] using hcd'.congr hcongr
    exact (hcd.contMDiffAt (hUopen.mem_nhds hi)).contMDiffWithinAt
  · -- z 2 ≠ 0 -> chart 0
    let U : Set (Affine 3) := { w | w 2 ≠ 0 }
    have hUopen : IsOpen U := isOpen_ne_fun (continuous_apply 2) continuous_const
    have hmaps : Set.MapsTo g0 U (x0Charts 0).source := by
      intro w hw
      have hwne : w ≠ 0 := fun h ↦ hw (congrFun h 2)
      simp only [g0, hwne, ↓reduceDIte, x0Charts, chart0, mkX0, proj3]
      exact (proj3Mat_diag_ne_zero_iff hwne 2).mpr hw
    have hcd : ContMDiffOn 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω g0 U := by
      rw [contMDiffOn_iff_of_mem_maximalAtlas' (chart_mem_maximalAtlas (0 : Affine 3))
        (x0Charts_mem_maximalAtlas 0) (Set.subset_univ _) hmaps]
      have hcongr : Set.EqOn (x0Charts 0 ∘ g0) (fun w ↦ ![w 0 / w 2, w 1 / w 2, w 2]) U := by
        intro w hw
        have hwne : w ≠ 0 := fun h ↦ hw (congrFun h 2)
        simp only [Function.comp_apply, g0, hwne, ↓reduceDIte, x0Charts, chart0, mkX0, proj3]
        ext k; fin_cases k
        · exact proj3Mat_div_diag hwne hw 0
        · exact proj3Mat_div_diag hwne hw 1
        · rfl
      have hcd' : ContDiffOn ℂ ω (fun w : Affine 3 ↦ ![w 0 / w 2, w 1 / w 2, w 2]) U :=
        contDiffOn_fin3
          ((contDiff_coord 0).contDiffOn.div (contDiff_coord 2).contDiffOn fun _ hw ↦ hw)
          ((contDiff_coord 1).contDiffOn.div (contDiff_coord 2).contDiffOn fun _ hw ↦ hw)
          (contDiff_coord 2).contDiffOn
      simpa [chartAt_self_eq] using hcd'.congr hcongr
    exact (hcd.contMDiffAt (hUopen.mem_nhds hi)).contMDiffWithinAt

lemma isNowhereDense_zero_fiber : IsNowhereDense (f0 ⁻¹' ({0} : Set (Affine 3))) := by
  have hcl : IsClosed (f0 ⁻¹' ({0} : Set (Affine 3))) :=
    isClosed_singleton.preimage contMDiff_f0.continuous
  change interior (closure (f0 ⁻¹' ({0} : Set (Affine 3)))) = ∅
  rw [hcl.closure_eq, Set.eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨k, hk⟩ := x0Charts_cover x
  have hopen : IsOpen (interior (f0 ⁻¹' ({0} : Set (Affine 3))) ∩ (x0Charts k).source) :=
    isOpen_interior.inter (x0Charts k).open_source
  have hmem : x0Charts k x ∈ (x0Charts k).symm ⁻¹'
      (interior (f0 ⁻¹' ({0} : Set (Affine 3))) ∩ (x0Charts k).source) := by
    simp [(x0Charts k).left_inv hk, hx, hk]
  have hcont_inv : Continuous (x0Charts k).symm := by
    have ht : (x0Charts k).target = Set.univ := by fin_cases k <;> rfl
    exact continuousOn_univ.mp (ht ▸ (x0Charts k).continuousOn_invFun)
  have hnhds : (x0Charts k).symm ⁻¹'
      (interior (f0 ⁻¹' ({0} : Set (Affine 3))) ∩ (x0Charts k).source) ∈ 𝓝 (x0Charts k x) :=
    (hopen.preimage hcont_inv).mem_nhds hmem
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let u := x0Charts k x
  let δ : ℂ := ((ε / 2 : ℝ) : ℂ)
  have hδ_ne : δ ≠ 0 := by
    intro h
    dsimp [δ] at h
    have h0 : (ε / 2 : ℝ) = 0 := by exact_mod_cast h
    linarith
  have hδ_norm : ‖δ‖ < ε := by
    simp only [δ, Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
    linarith
  let u' : Affine 3 := fun i ↦ if u i = 0 then δ else u i
  have hdist : dist u' u < ε := by
    rw [dist_pi_lt_iff hε]
    intro i
    by_cases hi : u i = 0
    · simpa [u', hi, dist_zero_right] using hδ_norm
    · simpa [u', hi] using hε
  have hu'_ne : ∀ i : Fin 3, u' i ≠ 0 := by
    intro i; by_cases hi : u i = 0 <;> simp [u', hi, hδ_ne]
  have hf0_zero : f0 ((x0Charts k).symm u') = 0 := by
    have hmem0 : (x0Charts k).symm u' ∈ f0 ⁻¹' ({0} : Set (Affine 3)) :=
      interior_subset (hball hdist).1
    exact Set.mem_singleton_iff.mp hmem0
  fin_cases k
  · exact hu'_ne 2 (congrFun hf0_zero 2)
  · exact mul_ne_zero (hu'_ne 1) (hu'_ne 2) (congrFun hf0_zero 1)
  · exact hu'_ne 1 (congrFun hf0_zero 1)
  · exact mul_ne_zero (hu'_ne 0) (hu'_ne 2) (congrFun hf0_zero 0)
  · exact hu'_ne 0 (congrFun hf0_zero 0)

-- Torus 3 action on X0
noncomputable def qWeights (t : Torus 3) : Torus 3 := ![t 0 ^ 2, t 1 ^ 2, t 2]

lemma qWeights_0 (t : Torus 3) : ((qWeights t 0 : Circle) : ℂ) = (t 0 : ℂ) ^ 2 := by
  simp [qWeights]

lemma qWeights_1 (t : Torus 3) : ((qWeights t 1 : Circle) : ℂ) = (t 1 : ℂ) ^ 2 := by
  simp [qWeights]

lemma qWeights_2 (t : Torus 3) : ((qWeights t 2 : Circle) : ℂ) = (t 2 : ℂ) := by
  simp [qWeights]

noncomputable def actMat (t : Torus 3) (M : Mat3) : Mat3 :=
  fun i j ↦ (t i : ℂ) * M i j * star (t j : ℂ)

lemma circle_mul_star (c : Circle) : (c : ℂ) * star (c : ℂ) = 1 := by
  have h1 : ‖(c : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp c.2
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]
  simp

lemma circle_coe_ne_zero (c : Circle) : (c : ℂ) ≠ 0 := by
  intro h
  have := circle_mul_star c
  simp [h] at this

lemma circle_star_mul (c : Circle) : star (c : ℂ) * (c : ℂ) = 1 := by
  rw [mul_comm, circle_mul_star]

lemma isProj3_actMat (t : Torus 3) {M : Mat3} (hM : IsProj3 M) : IsProj3 (actMat t M) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    simp only [actMat, star_mul', star_star, hM.1 i j]; ring
  · intro i j
    simp only [actMat]
    have h : ∑ k : Fin 3, (t i : ℂ) * M i k * star (t k : ℂ) * ((t k : ℂ) * M k j * star (t j : ℂ)) =
        (t i : ℂ) * (∑ k : Fin 3, M i k * M k j) * star (t j : ℂ) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hk := circle_star_mul (t k)
      linear_combination ((t i : ℂ) * M i k * M k j * star (t j : ℂ)) * hk
    rw [h, hM.2.1 i j]
  · simp only [actMat]
    have h : ∑ i : Fin 3, (t i : ℂ) * M i i * star (t i : ℂ) = ∑ i : Fin 3, M i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hi := circle_mul_star (t i)
      linear_combination (M i i) * hi
    rw [h, hM.2.2.1]
  · intro i j k l
    simp only [actMat]
    linear_combination
      ((t i : ℂ) * (t j : ℂ) * star (t k : ℂ) * star (t l : ℂ)) * hM.2.2.2 i j k l

noncomputable def actP3 (t : Torus 3) (M : P3) : P3 :=
  ⟨actMat t M.1, isProj3_actMat t M.2⟩

noncomputable def actX0 (t : Torus 3) (x : X0) : X0 :=
  ⟨(fun i ↦ (t i : ℂ) * x.1.1 i, actP3 t x.1.2.1, actP3 (qWeights t) x.1.2.2), by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j a
      simp only [actP3, actMat]
      linear_combination ((t i : ℂ) * (t j : ℂ) * star (t a : ℂ)) * x.2.1 i j a
    · intro a b
      simp only [actP3, actMat, qWeights_0, qWeights_1]
      linear_combination ((t 0 : ℂ) ^ 2 * (t 1 : ℂ) ^ 2 * star (t a : ℂ) ^ 2 *
        star ((qWeights t b : Circle) : ℂ)) * x.2.2.1 a b
    · intro a b
      simp only [actP3, actMat, qWeights_0, qWeights_2]
      linear_combination ((t 0 : ℂ) ^ 2 * (t 2 : ℂ) * star (t a : ℂ) *
        star ((qWeights t b : Circle) : ℂ)) * x.2.2.2.1 a b
    · intro a b
      simp only [actP3, actMat, qWeights_1, qWeights_2]
      linear_combination ((t 1 : ℂ) ^ 2 * (t 2 : ℂ) * star (t a : ℂ) *
        star ((qWeights t b : Circle) : ℂ)) * x.2.2.2.2.1 a b
    · intro b
      simp only [actP3, actMat, qWeights_0, qWeights_2]
      linear_combination ((t 0 : ℂ) ^ 2 * (t 2 : ℂ) *
        star ((qWeights t b : Circle) : ℂ)) * x.2.2.2.2.2.1 b
    · intro b
      simp only [actP3, actMat, qWeights_1, qWeights_2]
      linear_combination ((t 1 : ℂ) ^ 2 * (t 2 : ℂ) *
        star ((qWeights t b : Circle) : ℂ)) * x.2.2.2.2.2.2 b⟩

noncomputable def torusActionX0 : MulAction (Torus 3) X0 where
  smul := actX0
  one_smul x := by
    change actX0 1 x = x
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [actX0]
    · apply Subtype.ext; ext i j; simp [actX0, actP3, actMat]
    · apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;> simp [actX0, actP3, actMat, qWeights_0, qWeights_1, qWeights_2]
  mul_smul t₁ t₂ x := by
    change actX0 (t₁ * t₂) x = actX0 t₁ (actX0 t₂ x)
    apply Subtype.ext
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i; simp [actX0, Pi.mul_apply, mul_assoc]
    · apply Subtype.ext; ext i j; simp [actX0, actP3, actMat, Pi.mul_apply, star_mul']; ring
    · apply Subtype.ext; ext i j
      fin_cases i <;> fin_cases j <;>
        simp [actX0, actP3, actMat, qWeights_0, qWeights_1, qWeights_2,
          Pi.mul_apply, mul_pow, star_mul'] <;> ring

lemma continuousSMul_torusActionX0 :
    letI := torusActionX0
    ContinuousSMul (Torus 3) X0 := by
  let _ := torusActionX0
  refine ⟨?_⟩
  have ht : ∀ i : Fin 3, Continuous (fun p : Torus 3 × X0 ↦ (p.1 i : ℂ)) := fun i ↦
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
  have hqt : ∀ i : Fin 3, Continuous (fun p : Torus 3 × X0 ↦ ((qWeights p.1 i : Circle) : ℂ)) := by
    intro i
    fin_cases i
    · change Continuous (fun p : Torus 3 × X0 ↦ ((qWeights p.1 0 : Circle) : ℂ))
      simp_rw [qWeights_0]; exact (ht 0).pow 2
    · change Continuous (fun p : Torus 3 × X0 ↦ ((qWeights p.1 1 : Circle) : ℂ))
      simp_rw [qWeights_1]; exact (ht 1).pow 2
    · change Continuous (fun p : Torus 3 × X0 ↦ ((qWeights p.1 2 : Circle) : ℂ))
      simp_rw [qWeights_2]; exact ht 2
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · exact continuous_pi fun i ↦ (ht i).mul ((x0_cont_z i).comp continuous_snd)
  · refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((ht i).mul ((x0_cont_W i j).comp continuous_snd)).mul (continuous_star.comp (ht j))
  · refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i ↦ continuous_pi fun j ↦
      ((hqt i).mul ((x0_cont_Q i j).comp continuous_snd)).mul (continuous_star.comp (hqt j))

lemma contMDiff_actX0 (t : Torus 3) :
    ContMDiff 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω (actX0 t) := by
  intro x
  obtain ⟨k, hk⟩ := x0Charts_cover x
  have hmaps : Set.MapsTo (actX0 t) (x0Charts k).source (x0Charts k).source := by
    intro y hy
    have hWdiag : ∀ i, (actX0 t y).1.2.1.1 i i = y.1.2.1.1 i i := fun i ↦ by
      simp only [actX0, actP3, actMat]
      have hi := circle_mul_star (t i)
      linear_combination (y.1.2.1.1 i i) * hi
    have hQdiag : ∀ i, (actX0 t y).1.2.2.1 i i = y.1.2.2.1 i i := fun i ↦ by
      simp only [actX0, actP3, actMat]
      have hi := circle_mul_star (qWeights t i)
      linear_combination (y.1.2.2.1 i i) * hi
    fin_cases k
    · simpa [x0Charts, chart0, hWdiag] using hy
    · simpa [x0Charts, chart1, hWdiag, hQdiag] using hy
    · simpa [x0Charts, chart2, hWdiag, hQdiag] using hy
    · simpa [x0Charts, chart3, hWdiag, hQdiag] using hy
    · simpa [x0Charts, chart4, hWdiag, hQdiag] using hy
  have hcdOn : ContMDiffOn 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω (actX0 t) (x0Charts k).source := by
    rw [contMDiffOn_iff_of_mem_maximalAtlas' (x0Charts_mem_maximalAtlas k)
      (x0Charts_mem_maximalAtlas k) Set.Subset.rfl hmaps]
    have hdivW : ∀ (y : X0) (i j : Fin 3), y.1.2.1.1 j j ≠ 0 →
        (actX0 t y).1.2.1.1 i j / (actX0 t y).1.2.1.1 j j =
          ((t i : ℂ) / (t j : ℂ)) * (y.1.2.1.1 i j / y.1.2.1.1 j j) := by
      intro y i j _
      simp only [actX0, actP3, actMat]
      have hj : (t j : ℂ) ≠ 0 := circle_coe_ne_zero (t j)
      have hjs : star (t j : ℂ) ≠ 0 := by simp [hj]
      field_simp [hj, hjs]
    have hdivQ : ∀ (y : X0) (i j : Fin 3), y.1.2.2.1 j j ≠ 0 →
        (actX0 t y).1.2.2.1 i j / (actX0 t y).1.2.2.1 j j =
          (((qWeights t i : Circle) : ℂ) / ((qWeights t j : Circle) : ℂ)) *
            (y.1.2.2.1 i j / y.1.2.2.1 j j) := by
      intro y i j _
      simp only [actX0, actP3, actMat]
      have hj : ((qWeights t j : Circle) : ℂ) ≠ 0 := circle_coe_ne_zero (qWeights t j)
      have hjs : star ((qWeights t j : Circle) : ℂ) ≠ 0 := by simp [hj]
      field_simp [hj, hjs]
    have hlin : ∀ (a b c : ℂ),
        ContDiff ℂ ω (fun u : Affine 3 ↦ ![a * u 0, b * u 1, c * u 2]) := fun a b c ↦
      contDiff_fin3 (contDiff_const.mul (contDiff_coord 0))
        (contDiff_const.mul (contDiff_coord 1)) (contDiff_const.mul (contDiff_coord 2))
    fin_cases k
    · have heq : (↑(x0Charts 0) ∘ actX0 t ∘ ↑(x0Charts 0).symm) =
          fun u ↦ ![((t 0 : ℂ) / (t 2 : ℂ)) * u 0, ((t 1 : ℂ) / (t 2 : ℂ)) * u 1, (t 2 : ℂ) * u 2] := by
        ext u i
        have hw2 : (c0Inv u).1.2.1.1 2 2 ≠ 0 := (x0Charts 0).map_target (x := u) trivial
        fin_cases i
        · change (actX0 t (c0Inv u)).1.2.1.1 0 2 / (actX0 t (c0Inv u)).1.2.1.1 2 2 = _
          rw [hdivW _ 0 2 hw2]
          change _ * (proj3Mat (c0W u) 0 2 / proj3Mat (c0W u) 2 2) = _
          rw [proj3Mat_div_diag (c0W_ne u) (i := 2) (by simp [c0W]) 0]; simp [c0W]
        · change (actX0 t (c0Inv u)).1.2.1.1 1 2 / (actX0 t (c0Inv u)).1.2.1.1 2 2 = _
          rw [hdivW _ 1 2 hw2]
          change _ * (proj3Mat (c0W u) 1 2 / proj3Mat (c0W u) 2 2) = _
          rw [proj3Mat_div_diag (c0W_ne u) (i := 2) (by simp [c0W]) 1]; simp [c0W]
        · change (t 2 : ℂ) * c0Z u 2 = _; simp [c0Z]
      change ContDiffOn ℂ ω (↑(x0Charts 0) ∘ actX0 t ∘ ↑(x0Charts 0).symm) _
      rw [heq]; exact (hlin _ _ _).contDiffOn
    · have heq : (↑(x0Charts 1) ∘ actX0 t ∘ ↑(x0Charts 1).symm) =
          fun u ↦ ![((t 0 : ℂ) / (t 1 : ℂ)) * u 0,
            (((qWeights t 1 : Circle) : ℂ) / ((qWeights t 2 : Circle) : ℂ)) * u 1,
            ((t 2 : ℂ) / (t 1 : ℂ)) * u 2] := by
        ext u i
        have hsrc : (c1Inv u).1.2.1.1 1 1 ≠ 0 ∧ (c1Inv u).1.2.2.1 2 2 ≠ 0 :=
          (x0Charts 1).map_target (x := u) trivial
        fin_cases i
        · change (actX0 t (c1Inv u)).1.2.1.1 0 1 / (actX0 t (c1Inv u)).1.2.1.1 1 1 = _
          rw [hdivW _ 0 1 hsrc.1]
          change _ * (proj3Mat (c1W u) 0 1 / proj3Mat (c1W u) 1 1) = _
          rw [proj3Mat_div_diag (c1W_ne u) (i := 1) (by simp [c1W]) 0]; simp [c1W]
        · change (actX0 t (c1Inv u)).1.2.2.1 1 2 / (actX0 t (c1Inv u)).1.2.2.1 2 2 = _
          rw [hdivQ _ 1 2 hsrc.2]
          change _ * (proj3Mat (c1Q u) 1 2 / proj3Mat (c1Q u) 2 2) = _
          rw [proj3Mat_div_diag (c1Q_ne u) (i := 2) (by simp [c1Q]) 1]; simp [c1Q]
        · change (actX0 t (c1Inv u)).1.2.1.1 2 1 / (actX0 t (c1Inv u)).1.2.1.1 1 1 = _
          rw [hdivW _ 2 1 hsrc.1]
          change _ * (proj3Mat (c1W u) 2 1 / proj3Mat (c1W u) 1 1) = _
          rw [proj3Mat_div_diag (c1W_ne u) (i := 1) (by simp [c1W]) 2]; simp [c1W]
      change ContDiffOn ℂ ω (↑(x0Charts 1) ∘ actX0 t ∘ ↑(x0Charts 1).symm) _
      rw [heq]; exact (hlin _ _ _).contDiffOn
    · have heq : (↑(x0Charts 2) ∘ actX0 t ∘ ↑(x0Charts 2).symm) =
          fun u ↦ ![((t 0 : ℂ) / (t 1 : ℂ)) * u 0, (t 1 : ℂ) * u 1,
            (((qWeights t 2 : Circle) : ℂ) / ((qWeights t 1 : Circle) : ℂ)) * u 2] := by
        ext u i
        have hsrc : (c2Inv u).1.2.1.1 1 1 ≠ 0 ∧ (c2Inv u).1.2.2.1 1 1 ≠ 0 :=
          (x0Charts 2).map_target (x := u) trivial
        fin_cases i
        · change (actX0 t (c2Inv u)).1.2.1.1 0 1 / (actX0 t (c2Inv u)).1.2.1.1 1 1 = _
          rw [hdivW _ 0 1 hsrc.1]
          change _ * (proj3Mat (c2W u) 0 1 / proj3Mat (c2W u) 1 1) = _
          rw [proj3Mat_div_diag (c2W_ne u) (i := 1) (by simp [c2W]) 0]; simp [c2W]
        · change (t 1 : ℂ) * c2Z u 1 = _; simp [c2Z]
        · change (actX0 t (c2Inv u)).1.2.2.1 2 1 / (actX0 t (c2Inv u)).1.2.2.1 1 1 = _
          rw [hdivQ _ 2 1 hsrc.2]
          change _ * (proj3Mat (c2Q u) 2 1 / proj3Mat (c2Q u) 1 1) = _
          rw [proj3Mat_div_diag (c2Q_ne u) (i := 1) (by simp [c2Q]) 2]; simp [c2Q]
      change ContDiffOn ℂ ω (↑(x0Charts 2) ∘ actX0 t ∘ ↑(x0Charts 2).symm) _
      rw [heq]; exact (hlin _ _ _).contDiffOn
    · have heq : (↑(x0Charts 3) ∘ actX0 t ∘ ↑(x0Charts 3).symm) =
          fun u ↦ ![(((qWeights t 0 : Circle) : ℂ) / ((qWeights t 2 : Circle) : ℂ)) * u 0,
            ((t 1 : ℂ) / (t 0 : ℂ)) * u 1, ((t 2 : ℂ) / (t 0 : ℂ)) * u 2] := by
        ext u i
        have hsrc : (c3Inv u).1.2.1.1 0 0 ≠ 0 ∧ (c3Inv u).1.2.2.1 2 2 ≠ 0 :=
          (x0Charts 3).map_target (x := u) trivial
        fin_cases i
        · change (actX0 t (c3Inv u)).1.2.2.1 0 2 / (actX0 t (c3Inv u)).1.2.2.1 2 2 = _
          rw [hdivQ _ 0 2 hsrc.2]
          change _ * (proj3Mat (c3Q u) 0 2 / proj3Mat (c3Q u) 2 2) = _
          rw [proj3Mat_div_diag (c3Q_ne u) (i := 2) (by simp [c3Q]) 0]; simp [c3Q]
        · change (actX0 t (c3Inv u)).1.2.1.1 1 0 / (actX0 t (c3Inv u)).1.2.1.1 0 0 = _
          rw [hdivW _ 1 0 hsrc.1]
          change _ * (proj3Mat (c3W u) 1 0 / proj3Mat (c3W u) 0 0) = _
          rw [proj3Mat_div_diag (c3W_ne u) (i := 0) (by simp [c3W]) 1]; simp [c3W]
        · change (actX0 t (c3Inv u)).1.2.1.1 2 0 / (actX0 t (c3Inv u)).1.2.1.1 0 0 = _
          rw [hdivW _ 2 0 hsrc.1]
          change _ * (proj3Mat (c3W u) 2 0 / proj3Mat (c3W u) 0 0) = _
          rw [proj3Mat_div_diag (c3W_ne u) (i := 0) (by simp [c3W]) 2]; simp [c3W]
      change ContDiffOn ℂ ω (↑(x0Charts 3) ∘ actX0 t ∘ ↑(x0Charts 3).symm) _
      rw [heq]; exact (hlin _ _ _).contDiffOn
    · have heq : (↑(x0Charts 4) ∘ actX0 t ∘ ↑(x0Charts 4).symm) =
          fun u ↦ ![(t 0 : ℂ) * u 0, ((t 1 : ℂ) / (t 0 : ℂ)) * u 1,
            (((qWeights t 2 : Circle) : ℂ) / ((qWeights t 0 : Circle) : ℂ)) * u 2] := by
        ext u i
        have hsrc : (c4Inv u).1.2.1.1 0 0 ≠ 0 ∧ (c4Inv u).1.2.2.1 0 0 ≠ 0 :=
          (x0Charts 4).map_target (x := u) trivial
        fin_cases i
        · change (t 0 : ℂ) * c4Z u 0 = _; simp [c4Z]
        · change (actX0 t (c4Inv u)).1.2.1.1 1 0 / (actX0 t (c4Inv u)).1.2.1.1 0 0 = _
          rw [hdivW _ 1 0 hsrc.1]
          change _ * (proj3Mat (c4W u) 1 0 / proj3Mat (c4W u) 0 0) = _
          rw [proj3Mat_div_diag (c4W_ne u) (i := 0) (by simp [c4W]) 1]; simp [c4W]
        · change (actX0 t (c4Inv u)).1.2.2.1 2 0 / (actX0 t (c4Inv u)).1.2.2.1 0 0 = _
          rw [hdivQ _ 2 0 hsrc.2]
          change _ * (proj3Mat (c4Q u) 2 0 / proj3Mat (c4Q u) 0 0) = _
          rw [proj3Mat_div_diag (c4Q_ne u) (i := 0) (by simp [c4Q]) 2]; simp [c4Q]
      change ContDiffOn ℂ ω (↑(x0Charts 4) ∘ actX0 t ∘ ↑(x0Charts 4).symm) _
      rw [heq]; exact (hlin _ _ _).contDiffOn
  exact hcdOn.contMDiffAt ((x0Charts k).open_source.mem_nhds hk)

/-! Part 5: Lift X0 to universe u -/

universe u

noncomputable def uliftChart (e : OpenPartialHomeomorph X0 (Affine 3)) :
    OpenPartialHomeomorph (ULift.{u} X0) (Affine 3) :=
  Homeomorph.ulift.toOpenPartialHomeomorph.trans e

noncomputable instance instChartedSpaceULiftX0 : ChartedSpace (Affine 3) (ULift.{u} X0) where
  atlas := Set.range (fun k : Fin 5 ↦ uliftChart.{u} (x0Charts k))
  chartAt x := uliftChart.{u} (chartAt (Affine 3) x.down)
  mem_chart_source x := by
    simp only [uliftChart, OpenPartialHomeomorph.trans_source, Homeomorph.toOpenPartialHomeomorph_source,
      Set.mem_inter_iff, Set.mem_univ, Set.mem_preimage, true_and]
    exact mem_chart_source (Affine 3) x.down
  chart_mem_atlas x := ⟨Classical.choose (x0Charts_cover x.down), rfl⟩

instance instIsManifoldULiftX0 : IsManifold 𝓘(ℂ, Affine 3) ω (ULift.{u} X0) := by
  refine isManifold_of_contDiffOn 𝓘(ℂ, Affine 3) ω (ULift.{u} X0) fun e e' he he' ↦ ?_
  obtain ⟨i, rfl⟩ := he
  obtain ⟨j, rfl⟩ := he'
  have hcompat := HasGroupoid.compatible (G := contDiffGroupoid ω 𝓘(ℂ, Affine 3)) (M := X0)
    (e := x0Charts i) (e' := x0Charts j) ⟨i, rfl⟩ ⟨j, rfl⟩
  have hcd := hcompat.1
  have htrans : (uliftChart.{u} (x0Charts i)).symm ≫ₕ uliftChart.{u} (x0Charts j) =
      (x0Charts i).symm ≫ₕ x0Charts j := by
    ext v
    · rfl
    · rfl
    · simp [uliftChart]
  simpa [contDiffPregroupoid, htrans] using hcd

noncomputable def XManifold : ComplexManifold.{u} 3 where
  carrier := ULift.{u} X0
  topology := inferInstance
  charts := inferInstance
  analytic := inferInstance
  hausdorff := inferInstance
  secondCountable := Homeomorph.ulift.isInducing.secondCountableTopology
  connected := {
    isPreconnected_univ := by
      have h : (Set.univ : Set (ULift.{u} X0)) = Homeomorph.ulift.symm '' Set.univ := by simp
      rw [h]
      exact isPreconnected_univ.image _ Homeomorph.ulift.symm.continuous.continuousOn
    toNonempty := ⟨ULift.up (c0Inv 0)⟩
  }

def fU (x : XManifold.{u}) : Affine 3 := f0 x.down

lemma contMDiff_ulift_down :
    ContMDiff 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω (ULift.down : XManifold.{u} → X0) := by
  intro x
  rw [contMDiffAt_iff_of_mem_source (mem_chart_source _ x) (mem_chart_source _ x.down)]
  refine ⟨continuous_uliftDown.continuousAt, ?_⟩
  have hEq : (extChartAt 𝓘(ℂ, Affine 3) x.down ∘ ULift.down ∘
      (extChartAt 𝓘(ℂ, Affine 3) x).symm) = id := by
    funext v
    change (chartAt (Affine 3) x.down) ((chartAt (Affine 3) x.down).symm v) = v
    have htarget : (chartAt (Affine 3) x.down).target = Set.univ := by
      change (x0Charts _).target = Set.univ
      generalize Classical.choose (x0Charts_cover x.down) = k
      fin_cases k <;> rfl
    exact (chartAt (Affine 3) x.down).right_inv (htarget.symm ▸ trivial)
  rw [hEq]
  exact contDiffWithinAt_id

lemma contMDiff_ulift_up :
    ContMDiff 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω (ULift.up : X0 → XManifold.{u}) := by
  intro x
  rw [contMDiffAt_iff_of_mem_source (mem_chart_source _ x) (mem_chart_source _ (ULift.up x))]
  refine ⟨continuous_uliftUp.continuousAt, ?_⟩
  have hEq : (extChartAt 𝓘(ℂ, Affine 3) (ULift.up x) ∘ ULift.up ∘
      (extChartAt 𝓘(ℂ, Affine 3) x).symm) = id := by
    funext v
    change (chartAt (Affine 3) x) ((chartAt (Affine 3) x).symm v) = v
    have htarget : (chartAt (Affine 3) x).target = Set.univ := by
      change (x0Charts _).target = Set.univ
      generalize Classical.choose (x0Charts_cover x) = k
      fin_cases k <;> rfl
    exact (chartAt (Affine 3) x).right_inv (htarget.symm ▸ trivial)
  rw [hEq]
  exact contDiffWithinAt_id

set_option maxHeartbeats 800000 in
lemma isProperModification_fU : IsProperModification (X := XManifold.{u}) fU := by
  have hf_cont : ContMDiff 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω fU :=
    contMDiff_f0.comp contMDiff_ulift_down
  have hf_prop : IsProperMap fU := isProperMap_f0.comp Homeomorph.ulift.isProperMap
  have hf_surj : Function.Surjective fU := fun z ↦ ⟨ULift.up (g0 z), f0_g0 z⟩
  refine ⟨hf_prop, hf_surj, hf_cont, fU ⁻¹' {0}, {0}, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hf_prop.isCompact_preimage isCompact_singleton
  · change interior (closure (Homeomorph.ulift ⁻¹' (f0 ⁻¹' ({0} : Set (Affine 3))))) = ∅
    have hnd : interior (closure (f0 ⁻¹' ({0} : Set (Affine 3)))) = ∅ := isNowhereDense_zero_fiber
    rw [← Homeomorph.ulift.preimage_closure, ← Homeomorph.ulift.preimage_interior,
      hnd, Set.preimage_empty]
  · intro x
    refine ⟨Set.univ, isOpen_univ, trivial, 3, fun i y ↦ fU y i, ?_, ?_⟩
    · intro i
      exact (((contMDiff_iff_contDiff.mpr (contDiff_coord i)).comp hf_cont)).contMDiffOn
    · intro y _
      simp [funext_iff]
  · exact isCompact_singleton
  · change interior (closure ({0} : Set (Affine 3))) = ∅
    rw [isClosed_singleton.closure_eq, Set.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hz)
    have hz0 : z = 0 := by
      have hz' : z ∈ ({0} : Set (Affine 3)) := interior_subset hz
      exact Set.mem_singleton_iff.mp hz'
    have hmem : (fun _ : Fin 3 ↦ ((ε / 2 : ℝ) : ℂ)) ∈ Metric.ball z ε := by
      subst hz0
      rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hε]
      intro _
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ ε / 2)]
      linarith
    have h0 : (fun _ : Fin 3 ↦ ((ε / 2 : ℝ) : ℂ)) = 0 := by
      have h' : (fun _ : Fin 3 ↦ ((ε / 2 : ℝ) : ℂ)) ∈ ({0} : Set (Affine 3)) :=
        interior_subset (hball hmem)
      exact Set.mem_singleton_iff.mp h'
    have h0' : ((ε / 2 : ℝ) : ℂ) = 0 := congrFun h0 0
    have h0'' : (ε / 2 : ℝ) = 0 := by exact_mod_cast h0'
    linarith
  · intro z
    refine ⟨Set.univ, isOpen_univ, trivial, 3, fun i w ↦ w i, ?_, ?_⟩
    · intro i
      exact (contMDiff_iff_contDiff.mpr (contDiff_coord i)).contMDiffOn
    · intro w _
      simp [funext_iff]
  · intro x hx; exact hx
  · refine ⟨hf_cont.contMDiffOn, ?_, fun z ↦ ULift.up (g0 z), ?_, ?_, ?_⟩
    · refine ⟨fun x hx ↦ hx, ?_, ?_⟩
      · intro x₁ hx₁ x₂ hx₂ heq
        have h1 : g0 (f0 x₁.down) = x₁.down := g0_f0_of_ne_zero hx₁
        have h2 : g0 (f0 x₂.down) = x₂.down := g0_f0_of_ne_zero hx₂
        have hdown : x₁.down = x₂.down := by rw [← h1, ← h2]; exact congrArg g0 heq
        exact ULift.ext _ _ hdown
      · intro z hz
        refine ⟨ULift.up (g0 z), ?_, f0_g0 z⟩
        show f0 (g0 z) ≠ 0
        rw [f0_g0]; exact hz
    · exact contMDiff_ulift_up.comp_contMDiffOn contMDiffOn_g0
    · intro z hz
      show f0 (g0 z) ≠ 0
      rw [f0_g0]; exact hz
    · intro z _
      exact f0_g0 z
  · intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    refine ⟨ULift.up (c2Inv ![0, 0, 0]), ULift.up (c2Inv ![0, 0, 1]), ?_, ?_, ?_⟩
    · ext i; fin_cases i <;> simp [fU, f0, c2Inv, mkX0, c2Z]
    · ext i; fin_cases i <;> simp [fU, f0, c2Inv, mkX0, c2Z]
    · intro heq
      have hdown : c2Inv ![0, 0, 0] = c2Inv ![0, 0, 1] := congrArg ULift.down heq
      have hto : c2To (c2Inv ![0, 0, 0]) = c2To (c2Inv ![0, 0, 1]) := congrArg c2To hdown
      have h0 : c2To (c2Inv ![0, 0, 0]) = ![0, 0, 0] := chart2.right_inv trivial
      have h1 : c2To (c2Inv ![0, 0, 1]) = ![0, 0, 1] := chart2.right_inv trivial
      rw [h0, h1] at hto
      have h2 := congrFun hto 2
      simp at h2

noncomputable def torusActionXU : MulAction (Torus 3) XManifold.{u} where
  smul t x := ULift.up (actX0 t x.down)
  one_smul x := by
    apply ULift.ext
    exact torusActionX0.one_smul x.down
  mul_smul t₁ t₂ x := by
    apply ULift.ext
    exact torusActionX0.mul_smul t₁ t₂ x.down

lemma isLift_fU : IsLift (X := XManifold.{u}) fU torusActionXU := by
  refine ⟨?_, ?_, ?_⟩
  · let _ := torusActionX0
    let _ := torusActionXU
    have hcont : Continuous (fun p : Torus 3 × X0 ↦ p.1 • p.2) :=
      continuousSMul_torusActionX0.continuous_smul
    exact ⟨continuous_uliftUp.comp (hcont.comp (continuous_fst.prodMk
      (continuous_uliftDown.comp continuous_snd)))⟩
  · intro t
    exact contMDiff_ulift_up.comp ((contMDiff_actX0 t).comp contMDiff_ulift_down)
  · intro t x i
    rfl

/-! Part 6: Disproof of IsIteratedPointBlowup for XManifold and fU -/

def HasFiniteMultiFiber {α β : Type*} (g : α → β) : Prop :=
  { y : β | ∃ x₁ x₂ : α, g x₁ = y ∧ g x₂ = y ∧ x₁ ≠ x₂ }.Finite

lemma hasFiniteMultiFiber_comp_pointBlowup {n : ℕ}
    {A B C : ComplexManifold.{u} n} {g : B → C} {q : A → B} {p : B}
    (hg : HasFiniteMultiFiber g) (hq : IsPointBlowup q p) :
    HasFiniteMultiFiber (g ∘ q) := by
  refine (hg.insert (g p)).subset fun y hy ↦ ?_
  obtain ⟨x₁, x₂, h1, h2, hne⟩ := hy
  by_cases hqeq : q x₁ = q x₂
  · left
    have hqp : q x₁ = p := by
      by_contra hne_p
      have hx1 : x₁ ∈ q ⁻¹' ({p} : Set B)ᶜ := hne_p
      have hx2 : x₂ ∈ q ⁻¹' ({p} : Set B)ᶜ := by show q x₂ ≠ p; rw [← hqeq]; exact hne_p
      exact hne (hq.2.1.2.1.injOn hx1 hx2 hqeq)
    rw [← h1, Function.comp_apply, hqp]
  · right
    exact ⟨q x₁, q x₂, h1, h2, hqeq⟩

lemma iteratedPointBlowup_factor {n : ℕ} {X : ComplexManifold.{u} n} {f : X → Affine n}
    (h : IsIteratedPointBlowup X f) :
    BiholomorphicOn (n := n) f Set.univ Set.univ ∨
    ∃ (Y₀ Y₁ : ComplexManifold.{u} n) (f₀ : Y₀ → Affine n) (q₁ : Y₁ → Y₀)
      (p₀ : Y₀) (g : X → Y₁),
      BiholomorphicOn (n := n) f₀ Set.univ Set.univ ∧
      IsPointBlowup q₁ p₀ ∧ f₀ p₀ = 0 ∧
      Continuous g ∧ HasFiniteMultiFiber g ∧ f = f₀ ∘ q₁ ∘ g := by
  induction h with
  | base iso => exact Or.inl iso
  | step prev q p overOrigin _ _ _ blowup ih =>
    rcases ih with iso | ⟨Y₀, Y₁, f₀, q₁, p₀, g, hf₀, hq₁, hp₀, hg_cont, hg_fin, hcomp⟩
    · refine Or.inr ⟨_, _, _, q, p, id, iso, blowup, overOrigin, continuous_id, ?_, rfl⟩
      refine Set.finite_empty.subset ?_
      rintro y ⟨x₁, x₂, h1, h2, hne⟩
      exact hne (h1.trans h2.symm)
    · refine Or.inr ⟨Y₀, Y₁, f₀, q₁, p₀, g ∘ q, hf₀, hq₁, hp₀,
        hg_cont.comp blowup.1.continuous,
        hasFiniteMultiFiber_comp_pointBlowup hg_fin blowup, ?_⟩
      rw [hcomp]; rfl

set_option maxHeartbeats 1600000 in
lemma not_isIteratedPointBlowup_XManifold :
    ¬ IsIteratedPointBlowup (XManifold.{u}) fU := by
  intro hiter
  rcases iteratedPointBlowup_factor hiter with iso |
    ⟨Y₀, Y₁, f₀, q₁, p₀, g, hf₀, hq₁, hp₀, hg_cont, hg_fin, hcomp⟩
  · -- Base case: fU would be injective, contradicting fU (c2Inv ![0,0,0]) = fU (c2Inv ![0,0,1])
    have hinj : Function.Injective fU := fun a b hab ↦ iso.2.1.injOn trivial trivial hab
    have h00 : fU (ULift.up (c2Inv ![0, 0, 0])) = fU (ULift.up (c2Inv ![0, 0, 1])) := by
      ext i; fin_cases i <;> simp [fU, f0, c2Inv, mkX0, c2Z]
    have heq := hinj h00
    have hto : c2To (c2Inv ![0, 0, 0]) = c2To (c2Inv ![0, 0, 1]) :=
      congrArg (fun x : XManifold.{u} ↦ c2To x.down) heq
    have h0 : c2To (c2Inv ![0, 0, 0]) = ![0, 0, 0] := chart2.right_inv trivial
    have h1 : c2To (c2Inv ![0, 0, 1]) = ![0, 0, 1] := chart2.right_inv trivial
    rw [h0, h1] at hto
    have := congrFun hto 2
    simp at this
  · -- Step case: extract inverse of f₀ and differentiate φ = c ∘ f₀⁻¹ - c p₀ at 0
    obtain ⟨f₀_inv, hf₀_inv_cd, _, hf₀_right⟩ := hf₀.2.2
    have hf₀_left : Set.LeftInvOn f₀_inv f₀ Set.univ := fun y _ ↦
      hf₀.2.1.injOn trivial trivial (hf₀_right (hf₀.2.1.mapsTo trivial))
    have hf₀_inv_0 : f₀_inv 0 = p₀ := by
      rw [← hp₀]; exact hf₀_left trivial
    let c := chartAt (Affine 3) p₀
    let φ : Affine 3 → Affine 3 := fun z ↦ c (f₀_inv z) - c p₀
    have hφ_cdAt : ContDiffAt ℂ ω φ 0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω f₀_inv 0 :=
        hf₀_inv_cd.contMDiffAt Filter.univ_mem
      have h2 := (contMDiffAt_iff_of_mem_source (mem_chart_source _ (0 : Affine 3))
        (by rw [hf₀_inv_0]; exact mem_chart_source _ p₀)).mp h1
      have h3 : ContDiffAt ℂ ω (c ∘ f₀_inv) 0 := by
        have h2' := h2.2.contDiffAt (by rw [modelWithCornersSelf_coe, Set.range_id]; exact Filter.univ_mem)
        simpa [extChartAt, chartAt_self_eq, c] using h2'
      exact h3.sub contDiffAt_const
    let D : Affine 3 →L[ℂ] Affine 3 := fderiv ℂ φ 0
    have hφ_deriv : HasFDerivAt φ D 0 :=
      (hφ_cdAt.differentiableAt (by simp)).hasFDerivAt
    -- Prove D is injective via the local inverse ψ z = f₀ (c.symm (z + c p₀))
    let ψ : Affine 3 → Affine 3 := fun w ↦ f₀ (c.symm (w + c p₀))
    have hψ_cdAt : ContDiffAt ℂ ω ψ 0 := by
      have h1 : ContMDiffAt 𝓘(ℂ, Affine 3) 𝓘(ℂ, Affine 3) ω f₀ p₀ :=
        hf₀.1.contMDiffAt Filter.univ_mem
      have h2 := (contMDiffAt_iff_of_mem_source (mem_chart_source _ p₀)
        (mem_chart_source _ (f₀ p₀))).mp h1
      have h3 : ContDiffAt ℂ ω (f₀ ∘ c.symm) (c p₀) := by
        have h2' := h2.2.contDiffAt (by rw [modelWithCornersSelf_coe, Set.range_id]; exact Filter.univ_mem)
        simpa [extChartAt, chartAt_self_eq, c] using h2'
      have h4 : ContDiffAt ℂ ω (fun w : Affine 3 ↦ w + c p₀) 0 :=
        contDiffAt_id.add contDiffAt_const
      exact ContDiffAt.comp (g := f₀ ∘ c.symm) (f := fun w : Affine 3 ↦ w + c p₀) 0
        (by simpa using h3) h4
    have hψ_deriv : HasFDerivAt ψ (fderiv ℂ ψ 0) 0 :=
      (hψ_cdAt.differentiableAt (by simp)).hasFDerivAt
    have hψφ_eq : ψ ∘ φ =ᶠ[𝓝 (0 : Affine 3)] id := by
      have hf₀_inv_cont : ContinuousAt f₀_inv 0 :=
        (hf₀_inv_cd.contMDiffAt Filter.univ_mem).continuousAt
      have hmem : f₀_inv ⁻¹' c.source ∈ 𝓝 (0 : Affine 3) :=
        hf₀_inv_cont.preimage_mem_nhds (c.open_source.mem_nhds (by
          rw [hf₀_inv_0]; exact mem_chart_source _ p₀))
      filter_upwards [hmem] with z hz
      simp only [Function.comp_apply, ψ, φ, id_eq, sub_add_cancel]
      rw [c.left_inv hz]
      exact hf₀_right trivial
    have hcomp_deriv : HasFDerivAt (ψ ∘ φ) ((fderiv ℂ ψ 0).comp D) 0 := by
      have hφ0 : φ 0 = 0 := by simp [φ, hf₀_inv_0]
      have hψ_deriv' : HasFDerivAt ψ (fderiv ℂ ψ 0) (φ 0) := by rw [hφ0]; exact hψ_deriv
      exact hψ_deriv'.comp 0 hφ_deriv
    have hD_left : (fderiv ℂ ψ 0).comp D = ContinuousLinearMap.id ℂ (Affine 3) :=
      (hcomp_deriv.congr_of_eventuallyEq hψφ_eq.symm).unique (hasFDerivAt_id 0)
    have hD_inj : Function.Injective D := by
      intro v₁ v₂ hEq
      have := congrArg (fun L : Affine 3 →L[ℂ] Affine 3 ↦ L v₁) hD_left
      have := congrArg (fun L : Affine 3 →L[ℂ] Affine 3 ↦ L v₂) hD_left
      calc v₁ = (fderiv ℂ ψ 0) (D v₁) := by
              simpa using (congrArg (fun L : Affine 3 →L[ℂ] Affine 3 ↦ L v₁) hD_left).symm
        _ = (fderiv ℂ ψ 0) (D v₂) := by rw [hEq]
        _ = v₂ := by
              simpa using (congrArg (fun L : Affine 3 →L[ℂ] Affine 3 ↦ L v₂) hD_left)
    -- Unpack direction from IsPointBlowup q₁ p₀
    obtain ⟨dir, hdir_prop, hdir_charts⟩ := hq₁.2.2
    -- Main claim: for each u ∈ ℂ, g(c2Inv ![u, 0, 0]) = g(c2Inv ![u, 0, 1]) and direction is ∝ D ![u, 1, 0]
    have hpoint : ∀ u : ℂ,
        g (ULift.up (c2Inv ![u, 0, 0])) = g (ULift.up (c2Inv ![u, 0, 1])) ∧
        ∃ a : ℂ, a ≠ 0 ∧ dir (g (ULift.up (c2Inv ![u, 0, 0]))) = a • D ![u, 1, 0] := by
      intro u
      set d : Affine 3 := D ![u, 1, 0]
      have hd_ne : d ≠ 0 := by
        intro h0
        have h1 : (![u, 1, 0] : Affine 3) = 0 := hD_inj (by simpa [d] using h0)
        have := congrFun h1 1
        simp at this
      have hex_i : ∃ i : Fin 3, d i ≠ 0 := by
        by_contra h; simp only [not_exists, not_ne_iff] at h; apply hd_ne; ext i; exact h i
      obtain ⟨i, hdi⟩ := hex_i
      obtain ⟨hUi_open, hβ_bihol⟩ := hdir_charts i
      let U_i : Set Y₁ := { y | q₁ y ∈ c.source ∧ dir y i ≠ 0 }
      let V_i : Set (Affine 3) := { z | c p₀ + blowupChartProjection i z ∈ c.target }
      let β_i : Y₁ → Affine 3 :=
        fun y j ↦ if j = i then (c (q₁ y) - c p₀) i else dir y j / dir y i
      obtain ⟨β_inv, hβ_inv_cd, hβ_inv_maps, hβ_inv_right⟩ := hβ_bihol.2.2
      have hβ_inv_left : Set.LeftInvOn β_inv β_i U_i := fun y hy ↦
        hβ_bihol.2.1.injOn (hβ_inv_maps (hβ_bihol.2.1.mapsTo hy)) hy
          (hβ_inv_right (hβ_bihol.2.1.mapsTo hy))
      let z₀ : Affine 3 := fun j ↦ if j = i then 0 else d j / d i
      have hz₀_mem : z₀ ∈ V_i := by
        change c p₀ + blowupChartProjection i z₀ ∈ c.target
        have hzero : blowupChartProjection i z₀ = 0 := by
          ext j; by_cases hj : j = i <;> simp [blowupChartProjection, z₀, hj]
        rw [hzero, add_zero]
        exact c.map_source (mem_chart_source _ p₀)
      have hVi_open : IsOpen V_i := by
        refine c.open_target.preimage (continuous_const.add ?_)
        refine continuous_pi fun j ↦ ?_
        by_cases hj : j = i
        · simp only [blowupChartProjection, hj, ↓reduceIte]; exact continuous_apply i
        · simp only [blowupChartProjection, hj, ↓reduceIte]
          exact (continuous_apply i).mul (continuous_apply j)
      have hβ_inv_cont : ContinuousAt β_inv z₀ :=
        (hβ_inv_cd.contMDiffAt (hVi_open.mem_nhds hz₀_mem)).continuousAt
      -- For any w : ℂ, prove g (ULift.up (c2Inv ![u, 0, w])) = β_inv z₀
      have hlim : ∀ w : ℂ, g (ULift.up (c2Inv ![u, 0, w])) = β_inv z₀ := by
        intro w
        let γ : ℂ → Affine 3 := fun v ↦ ![u * v, v, v ^ 2 * w]
        have hγ_deriv : HasDerivAt γ ![u, 1, 0] 0 := by
          rw [hasDerivAt_pi]
          intro j
          fin_cases j
          · simpa [γ] using (hasDerivAt_id (0 : ℂ)).const_mul u
          · change HasDerivAt (fun v : ℂ ↦ v) 1 0
            exact hasDerivAt_id (0 : ℂ)
          · have h1 : HasDerivAt (fun v : ℂ ↦ v ^ 2 * w) ((2 * (0 : ℂ) ^ 1) * w) 0 :=
              ((hasDerivAt_pow 2 (0 : ℂ)).mul_const w)
            simpa [γ] using h1
        have hγ0 : γ 0 = 0 := by ext j; fin_cases j <;> simp [γ]
        have hφγ_deriv : HasDerivAt (φ ∘ γ) d 0 := by
          have hφ_at : HasFDerivAt φ D (γ 0) := by rw [hγ0]; exact hφ_deriv
          exact hφ_at.comp_hasDerivAt 0 hγ_deriv
        have hslopes : Filter.Tendsto (fun v : ℂ ↦ v⁻¹ • φ (γ v)) (𝓝[≠] 0) (𝓝 d) := by
          have h := hasDerivAt_iff_tendsto_slope_zero.mp hφγ_deriv
          have hφγ0 : φ (γ 0) = 0 := by simp [hγ0, φ, hf₀_inv_0]
          simpa [Function.comp_apply, hφγ0] using h
        let path : ℂ → XManifold.{u} := fun v ↦ ULift.up (c2Inv ![u, v, w])
        have hpath_cont : Continuous path :=
          continuous_uliftUp.comp (chart2.continuousOn_invFun.comp_continuous
            (continuous_fin3 continuous_const continuous_id continuous_const) fun _ ↦ trivial)
        have hq₁_path : ∀ v : ℂ, q₁ (g (path v)) = f₀_inv (γ v) := by
          intro v
          have hfv : fU (path v) = γ v := by
            ext j; fin_cases j <;> simp [fU, f0, path, c2Inv, mkX0, c2Z, γ]
          have h1 : f₀ (q₁ (g (path v))) = γ v := by
            rw [← hfv, hcomp]; rfl
          rw [← h1]
          exact (hf₀_left trivial).symm
        have hev_src : ∀ᶠ v : ℂ in 𝓝[≠] 0, q₁ (g (path v)) ∈ c.source := by
          have hcont : ContinuousAt (fun v ↦ f₀_inv (γ v)) 0 :=
            ((hf₀_inv_cd.contMDiffAt Filter.univ_mem).continuousAt).comp
              (by simpa [γ] using hγ_deriv.continuousAt)
          have hmem : ∀ᶠ v : ℂ in 𝓝 (0 : ℂ), f₀_inv (γ v) ∈ c.source := by
            refine hcont.preimage_mem_nhds (c.open_source.mem_nhds ?_)
            rw [hγ0, hf₀_inv_0]; exact mem_chart_source _ p₀
          have hmem2 : ∀ᶠ v : ℂ in 𝓝 (0 : ℂ), q₁ (g (path v)) ∈ c.source := by
            filter_upwards [hmem] with v hv
            rwa [hq₁_path]
          exact hmem2.filter_mono nhdsWithin_le_nhds
        have hev_di : ∀ᶠ v : ℂ in 𝓝[≠] 0, (v⁻¹ • φ (γ v)) i ≠ 0 :=
          ((continuous_apply i).tendsto d |>.comp hslopes).eventually_ne hdi
        have hev_Ui : ∀ᶠ v : ℂ in 𝓝[≠] 0, g (path v) ∈ U_i := by
          filter_upwards [hev_src, hev_di, self_mem_nhdsWithin] with v hv_src hv_di hv_ne
          refine ⟨hv_src, ?_⟩
          obtain ⟨_, a, ha⟩ := hdir_prop (g (path v)) hv_src
          have hφi : φ (γ v) i ≠ 0 := by
            intro h0
            apply hv_di
            simp [h0]
          have hci : (c (q₁ (g (path v))) - c p₀) i = φ (γ v) i := by
            simp [φ, hq₁_path]
          rw [ha, Pi.smul_apply, smul_eq_mul] at hci
          exact right_ne_zero_of_mul (hci.symm ▸ hφi)
        have hβ_tendsto : Filter.Tendsto (fun v : ℂ ↦ β_i (g (path v))) (𝓝[≠] 0) (𝓝 z₀) := by
          rw [tendsto_pi_nhds]
          intro j
          by_cases hj : j = i
          · subst hj
            simp only [z₀, ↓reduceIte]
            have h1 : Filter.Tendsto (fun v : ℂ ↦ φ (γ v) j) (𝓝[≠] 0) (𝓝 0) := by
              have hφγ0 : φ (γ 0) j = 0 := by simp [hγ0, φ, hf₀_inv_0]
              have hcont : ContinuousAt (fun v : ℂ ↦ φ (γ v) j) 0 :=
                (continuous_apply j).continuousAt.comp hφγ_deriv.continuousAt
              have h2 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
              rwa [hφγ0] at h2
            refine h1.congr' ?_
            filter_upwards with v
            simp [β_i, φ, hq₁_path]
          · simp only [z₀, hj, ↓reduceIte]
            have hratio : Filter.Tendsto
                (fun v : ℂ ↦ (v⁻¹ • φ (γ v)) j / (v⁻¹ • φ (γ v)) i) (𝓝[≠] 0) (𝓝 (d j / d i)) :=
              (((continuous_apply j).tendsto d).comp hslopes).div
                (((continuous_apply i).tendsto d).comp hslopes) hdi
            refine hratio.congr' ?_
            filter_upwards [hev_src, hev_di, self_mem_nhdsWithin] with v hv_src hv_di hv_ne
            obtain ⟨_, a, ha⟩ := hdir_prop (g (path v)) hv_src
            have hφ_eq : φ (γ v) = a • dir (g (path v)) := by
              simpa [φ, hq₁_path] using ha
            have ha_ne : a ≠ 0 := by
              intro ha0
              apply hv_di
              simp [hφ_eq, ha0]
            have hdiri : dir (g (path v)) i ≠ 0 := by
              intro h0
              apply hv_di
              simp [hφ_eq, h0]
            have hv0 : v ≠ 0 := hv_ne
            have hinv : v⁻¹ ≠ 0 := inv_ne_zero hv0
            simp only [β_i, hj, ↓reduceIte, hφ_eq, Pi.smul_apply, smul_eq_mul]
            rw [← mul_assoc, ← mul_assoc, mul_div_mul_left _ _ (mul_ne_zero hinv ha_ne)]
        have hlim1 : Filter.Tendsto (fun v : ℂ ↦ g (path v)) (𝓝[≠] 0) (𝓝 (β_inv z₀)) := by
          refine (hβ_inv_cont.tendsto.comp hβ_tendsto).congr' ?_
          filter_upwards [hev_Ui] with v hv
          exact hβ_inv_left hv
        have hlim2 : Filter.Tendsto (fun v : ℂ ↦ g (path v)) (𝓝[≠] 0)
            (𝓝 (g (ULift.up (c2Inv ![u, 0, w])))) :=
          ((hg_cont.comp hpath_cont).tendsto 0).mono_left nhdsWithin_le_nhds
        exact tendsto_nhds_unique hlim2 hlim1
      refine ⟨(hlim 0).trans (hlim 1).symm, ?_⟩
      have hy_mem : g (ULift.up (c2Inv ![u, 0, 0])) ∈ U_i := by
        rw [hlim 0]; exact hβ_inv_maps hz₀_mem
      have hy_β : β_i (g (ULift.up (c2Inv ![u, 0, 0]))) = z₀ := by
        rw [hlim 0]; exact hβ_inv_right hz₀_mem
      have hdiri : dir (g (ULift.up (c2Inv ![u, 0, 0]))) i ≠ 0 := hy_mem.2
      refine ⟨dir (g (ULift.up (c2Inv ![u, 0, 0]))) i / d i, div_ne_zero hdiri hdi, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [div_mul_cancel₀ _ hdi]
      · have hβj := congrFun hy_β j
        simp only [β_i, z₀, hj, ↓reduceIte] at hβj
        simp only [Pi.smul_apply, smul_eq_mul]
        field_simp [hdi, hdiri] at hβj ⊢
        linear_combination hβj
    -- Now the map u ↦ g (ULift.up (c2Inv ![u, 0, 0])) is injective into the finite multi-fiber set!
    let F : ℂ → Y₁ := fun u ↦ g (ULift.up (c2Inv ![u, 0, 0]))
    have hF_inj : Function.Injective F := by
      intro u₁ u₂ hEq
      obtain ⟨_, a₁, ha₁, hdir₁⟩ := hpoint u₁
      obtain ⟨_, a₂, ha₂, hdir₂⟩ := hpoint u₂
      have hdirEq : a₁ • D ![u₁, 1, 0] = a₂ • D ![u₂, 1, 0] := by
        rw [← hdir₁, ← hdir₂]; exact congrArg dir hEq
      have hlin : D (a₁ • ![u₁, 1, 0]) = D (a₂ • ![u₂, 1, 0]) := by
        rw [map_smul, map_smul]; exact hdirEq
      have hvec : a₁ • (![u₁, 1, 0] : Affine 3) = a₂ • ![u₂, 1, 0] := hD_inj hlin
      have h1 : a₁ = a₂ := by
        have := congrFun hvec 1
        simpa using this
      have h0 : a₁ * u₁ = a₂ * u₂ := by
        have := congrFun hvec 0
        simpa using this
      rw [h1] at h0
      exact mul_left_cancel₀ ha₂ h0
    have hF_mem : Set.range F ⊆ { y : Y₁ | ∃ x₁ x₂, g x₁ = y ∧ g x₂ = y ∧ x₁ ≠ x₂ } := by
      rintro y ⟨u, rfl⟩
      refine ⟨ULift.up (c2Inv ![u, 0, 0]), ULift.up (c2Inv ![u, 0, 1]), rfl, (hpoint u).1.symm, ?_⟩
      intro heq
      have hto : c2To (c2Inv ![u, 0, 0]) = c2To (c2Inv ![u, 0, 1]) :=
        congrArg (fun x : XManifold.{u} ↦ c2To x.down) heq
      have h0 : c2To (c2Inv ![u, 0, 0]) = ![u, 0, 0] := chart2.right_inv trivial
      have h1 : c2To (c2Inv ![u, 0, 1]) = ![u, 0, 1] := chart2.right_inv trivial
      rw [h0, h1] at hto
      have := congrFun hto 2
      simp at this
    have hfin : (Set.range F).Finite := hg_fin.subset hF_mem
    have hinf : (Set.range F).Infinite := Set.infinite_range_of_injective hF_inj
    exact hinf hfin

end OMA.P_mo_310039

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_310039.main) := by
  intro hmain
  exact OMA.P_mo_310039.not_isIteratedPointBlowup_XManifold
    (hmain OMA.P_mo_310039.XManifold OMA.P_mo_310039.fU
      OMA.P_mo_310039.isProperModification_fU
      ⟨OMA.P_mo_310039.torusActionXU, OMA.P_mo_310039.isLift_fU⟩)
