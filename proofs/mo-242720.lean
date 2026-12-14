import OMAStatements.S_mo_242720

/-!
# Covariance, Pearson correlation, and preservation of pairwise distances

A nonzero eigenvector is a multiple of a covariance image, which belongs
to the span of the observations. Nested orthogonal projections then give
the distance comparison by Pythagoras. Coordinate standardization changes
the training data before forming the Pearson matrix. In the example,
the opposite training vectors are a multiple of (31,4,...,4) and its
negative. Standardizing each coordinate gives the two opposite all-ones
vectors. The leading correlation direction has inner product 7/11 with
the unit training direction. Six points on the diagonal complete the
example. Two scale parameters independently control the Pearson error on
the entire cloud and the raw-span error on its two outer diagonal points.
-/

open scoped BigOperators Classical RealInnerProductSpace ENNReal
noncomputable section
open OMA.S_mo_242720
namespace PCAStudy

theorem sample_mem {d m : ℕ} (t : Fin m → Space d) (j : Fin m) : t j ∈ sampleSpan t :=
  Submodule.subset_span ⟨j,rfl⟩

theorem cov_mem {d m : ℕ} (t : Fin m → Space d) (x : Space d) : covariance t x ∈ sampleSpan t := by
  have hm : mean t ∈ sampleSpan t :=
    (sampleSpan t).smul_mem _ ((sampleSpan t).sum_mem (fun i _ => sample_mem t i))
  apply (sampleSpan t).smul_mem
  exact (sampleSpan t).sum_mem (fun i _ => (sampleSpan t).smul_mem _ ((sampleSpan t).sub_mem (sample_mem t i) hm))

theorem cov_eigen_span {d m k : ℕ} (t : Fin m → Space d) (v : Fin k → Space d)
    (h : ∀ i, ∃ a : ℝ, a ≠ 0 ∧ covariance t (v i) = a • v i) : pcs v ≤ sampleSpan t := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  obtain ⟨a,ha,he⟩ := h i
  have hv := (sampleSpan t).smul_mem a⁻¹ (cov_mem t (v i))
  simpa [he,smul_smul,ha] using hv

theorem nested {d : ℕ} {U V : Submodule ℝ (Space d)} (h : U ≤ V) (x y : Space d) :
    projected U x y ≤ projected V x y ∧ projected V x y ≤ dist x y ∧
    projected V x y ^ 2 = projected U x y ^ 2 +
      ‖V.starProjection (x-y) - U.starProjection (x-y)‖^2 := by
  have hc : U.starProjection (V.starProjection (x-y)) = U.starProjection (x-y) :=
    DFunLike.congr_fun (Submodule.starProjection_comp_starProjection_of_le h) (x-y)
  simp only [projected,dist_eq_norm,← map_sub]
  refine ⟨?_, V.norm_starProjection_apply_le _,?_⟩
  · simpa only [hc] using U.norm_starProjection_apply_le (V.starProjection (x-y))
  · simpa only [Submodule.starProjection_orthogonal,sub_apply,ContinuousLinearMap.id_apply,hc,add_comm] using U.norm_sq_eq_add_norm_sq_starProjection (V.starProjection (x-y))

theorem vector_inner :
    ⟪direction,direction⟫ = 1 ∧ ⟪diagonal,diagonal⟫ = 1 ∧ ⟪direction,diagonal⟫ = 7/11 := by
  simp only [PiLp.inner_apply,Real.inner_apply,direction,diagonal,WithLp.ofLp_toLp]
  norm_num [Fin.sum_univ_succ]

theorem unit_vectors : ‖direction‖ = 1 ∧ ‖diagonal‖ = 1 := by
  obtain ⟨hu,hv,_⟩ := vector_inner
  rw [real_inner_self_eq_norm_sq] at hu hv
  constructor <;> nlinarith [norm_nonneg direction,norm_nonneg diagonal]

theorem mean_pair {d : ℕ} (v : Space d) : mean (pair v) = 0 := by simp [mean,pair,Fin.sum_univ_two]

theorem covariance_pair {d : ℕ} (v w : Space d) : covariance (pair v) w = ⟪v,w⟫ • v := by
  rw [covariance,mean_pair]
  simp [pair,Fin.sum_univ_two,inner_neg_left]
  module

theorem span_pair {d : ℕ} (v : Space d) : sampleSpan (pair v) = Submodule.span ℝ {v} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hm : v ∈ Submodule.span ℝ {v} := Submodule.subset_span (by simp)
    fin_cases i <;> simp [pair,hm]
  · apply Submodule.span_le.mpr
    simpa [pair] using sample_mem (pair v) 0

theorem sd_pair {d : ℕ} (v : Space d) (j : Fin d) (hv : 0 < v j) : sd (pair v) j = v j := by
  rw [sd,mean_pair,Fin.sum_univ_two]
  change Real.sqrt ((2:ℝ)⁻¹ * ((v j-0)^2 + (-v j-0)^2)) = v j
  rw [show (2:ℝ)⁻¹ * ((v j-0)^2 + (-v j-0)^2) = v j ^ 2 by ring,Real.sqrt_sq hv.le]

theorem standardized_pair (a : ℝ) (ha : 0 < a) : standardized (training a) = pair ((3:ℝ) • diagonal) := by
  have pos (j : Fin 9) : 0 < (a • direction) j := by
    change 0 < a * (if j = 0 then (31:ℝ)/33 else 4/33)
    exact mul_pos ha (by split <;> norm_num)
  funext i
  ext j
  change ((pair (a • direction) i) j - mean (pair (a • direction)) j)/sd (pair (a • direction)) j = _
  rw [mean_pair,sd_pair _ _ (pos j)]
  have hr : a * direction j ≠ 0 := (pos j).ne'
  fin_cases i <;> simp [pair,diagonal,PiLp.smul_apply,PiLp.neg_apply,hr]

theorem correlation_operator (a : ℝ) (ha : 0 < a) (w : Space 9) : pearson (training a) w = (9*⟪diagonal,w⟫) • diagonal := by
  rw [pearson,standardized_pair a ha,covariance_pair,real_inner_smul_left,smul_smul]
  congr 1
  ring

theorem top_direction (a : ℝ) (ha0 : 0 < a) : pearson (training a) diagonal = (9:ℝ) • diagonal ∧
    (∀ (b : ℝ) (w : Space 9), w ≠ 0 → pearson (training a) w = b • w →
      b = 0 ∨ (b = 9 ∧ w ∈ Submodule.span ℝ {diagonal})) := by
  have ht : pearson (training a) diagonal = (9:ℝ) • diagonal := by simp [correlation_operator a ha0,unit_vectors.2]
  refine ⟨ht,?_⟩
  intro b w hw he
  by_cases ha : b = 0
  · exact Or.inl ha
  right
  have hm : b • w ∈ Submodule.span ℝ {diagonal} := by rw [← he,correlation_operator a ha0]; exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have hw' := (Submodule.span ℝ {diagonal}).smul_mem b⁻¹ hm
  have hm' : w ∈ Submodule.span ℝ {diagonal} := by simpa [smul_smul,ha] using hw'
  refine ⟨?_,hm'⟩
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hm'
  have h9 : pearson (training a) (c • diagonal) = (9:ℝ) • (c • diagonal) := by
    simp [correlation_operator a ha0,real_inner_smul_right,unit_vectors.2,smul_smul]
  exact (smul_left_injective ℝ hw) (he.symm.trans h9)

def loss {d : ℕ} (U : Submodule ℝ (Space d)) (x y : Space d) : ℝ :=
  dist x y ^ 2 - projected U x y ^ 2

theorem line_loss {d : ℕ} (u v : Space d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (a b a' b' : ℝ) :
    loss (Submodule.span ℝ {u}) (a • u + b • v) (a' • u + b' • v) =
      (1-⟪u,v⟫^2)*(b-b')^2 := by
  rw [loss,projected,dist_eq_norm,dist_eq_norm,←map_sub,
    Submodule.starProjection_unit_singleton ℝ hu,norm_smul,hu,mul_one,Real.norm_eq_abs,sq_abs,
    ← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left,inner_sub_right,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_eq_abs,hu,hv,mul_one,sq_abs,one_pow,real_inner_comm v u]
  ring

theorem raw_line (a : ℝ) (ha : 0 < a) :
    sampleSpan (training a) = Submodule.span ℝ {direction} := by
  rw [training,span_pair,Submodule.span_singleton_smul_eq ha.ne'.isUnit]

theorem cloud_sample (a L : ℝ) : ∀ i : Fin 2, cloud a L (i.castLE (by decide)) = training a i := by
  intro i
  fin_cases i
  · change cloud a L 0 = a • direction
    rw [cloud,show trainCoeff 0 = 1 by rfl,show testCoeff 0 = 0 by rfl]
    simp
  · change cloud a L 1 = -(a • direction)
    rw [cloud,show trainCoeff 1 = -1 by norm_num [trainCoeff],show testCoeff 1 = 0 by rfl]
    simp

theorem losses (a L : ℝ) (ha : 0 < a) (i j : Fin 8) :
    loss (sampleSpan (training a)) (cloud a L i) (cloud a L j) =
        (72/121) * (L * (testCoeff i-testCoeff j))^2 ∧
    loss corrLine (cloud a L i) (cloud a L j) =
        (72/121) * (a * (trainCoeff i-trainCoeff j))^2 := by
  constructor
  · rw [raw_line a ha,cloud,cloud,line_loss direction diagonal unit_vectors.1 unit_vectors.2,vector_inner.2.2]
    ring
  · unfold corrLine cloud
    rw [add_comm ((a*trainCoeff i) • direction),add_comm ((a*trainCoeff j) • direction),
      line_loss diagonal direction unit_vectors.2 unit_vectors.1,← real_inner_comm diagonal direction,vector_inner.2.2]
    ring

theorem corr_error (a L : ℝ) (ha : 0 < a) (i j : Fin 8) :
    dist (cloud a L i) (cloud a L j) - projected corrLine (cloud a L i) (cloud a L j) ≤ 2*a := by
  have h := (losses a L ha i j).2
  have hc (k : Fin 8) : -1 ≤ trainCoeff k ∧ trainCoeff k ≤ 1 := by
    by_cases h : k = 0 <;> by_cases h' : k = 1 <;> norm_num [trainCoeff,h,h']
  have h1 : -(2*a) ≤ a*(trainCoeff i-trainCoeff j) :=
    by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (hc i).1),mul_nonneg ha.le (sub_nonneg.mpr (hc j).2)]
  have h2 : a*(trainCoeff i-trainCoeff j) ≤ 2*a :=
    by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr (hc i).2),mul_nonneg ha.le (sub_nonneg.mpr (hc j).1)]
  have hb := sq_le_sq' h1 h2
  let x := cloud a L i
  let y := cloud a L j
  have hdist := (nested (U:=corrLine) (V:=corrLine) le_rfl x y).2.1
  have hp : 0 ≤ projected corrLine x y := dist_nonneg
  change dist x y ^ 2 - projected corrLine x y ^ 2 = _ at h
  change dist x y - projected corrLine x y ≤ 2*a
  nlinarith [mul_nonneg hp (sub_nonneg.mpr hdist),sq_nonneg (a*(trainCoeff i-trainCoeff j)),sq_nonneg (dist x y-projected corrLine x y)]

theorem large_error (a L : ℝ) (ha : 0 < a) (hL : 0 < L) :
    dist (cloud a L 6) (cloud a L 7) - projected (sampleSpan (training a)) (cloud a L 6) (cloud a L 7) =
      (32/11)*L := by
  have h6 : cloud a L 6 = (4*L) • diagonal := by
    rw [cloud,show trainCoeff 6 = 0 by rfl,show testCoeff 6 = 4 by rfl]
    simp [mul_comm]
  have h7 : cloud a L 7 = (-4*L) • diagonal := by
    rw [cloud,show trainCoeff 7 = 0 by rfl,show testCoeff 7 = -4 by rfl]
    simp [mul_comm]
  rw [h6,h7,projected,dist_eq_norm,dist_eq_norm,←map_sub,←sub_smul,raw_line a ha,
    Submodule.starProjection_unit_singleton ℝ unit_vectors.1,real_inner_smul_right,vector_inner.2.2]
  simp only [norm_smul,Real.norm_eq_abs,unit_vectors.1,unit_vectors.2,mul_one]
  rw [abs_of_nonneg (by linarith : 0 ≤ 4*L - -4*L), abs_of_nonneg (by nlinarith : 0 ≤ (4*L - -4*L)*(7/11))]
  ring

theorem cloud_injective (a L : ℝ) (ha : 0 < a) (hL : 0 < L) : Function.Injective (cloud a L) := by
  intro i j hij
  have h1 := congrArg (fun v : Space 9 => ⟪direction,v⟫) hij
  have h2 := congrArg (fun v : Space 9 => ⟪diagonal,v⟫) hij
  have hd : ⟪diagonal,direction⟫ = 7/11 := (real_inner_comm direction diagonal).trans vector_inner.2.2
  simp only [cloud,inner_add_right,real_inner_smul_right,vector_inner.1,vector_inner.2.1,vector_inner.2.2,hd,mul_one] at h1 h2
  have hA : a*trainCoeff i = a*trainCoeff j := by linarith
  have hL' : L*testCoeff i = L*testCoeff j := by linarith
  have hpair : (trainCoeff i,testCoeff i) = (trainCoeff j,testCoeff j) :=
    Prod.ext (mul_left_cancel₀ ha.ne' hA) (mul_left_cancel₀ hL.ne' hL')
  have hh : Function.Injective (fun k : Fin 8 => ((![1,-1,0,0,0,0,0,0] : Fin 8 → ℤ) k,
    (![0,0,2,-2,3,-3,4,-4] : Fin 8 → ℤ) k)) := by decide
  apply hh
  have e1 (k : Fin 8) : (((![1,-1,0,0,0,0,0,0] : Fin 8 → ℤ) k : ℤ):ℝ) = trainCoeff k := by
    fin_cases k <;> norm_num [trainCoeff,Fin.ext_iff]
  have e2 (k : Fin 8) : (((![0,0,2,-2,3,-3,4,-4] : Fin 8 → ℤ) k : ℤ):ℝ) = testCoeff k := by
    fin_cases k <;> norm_num [testCoeff]
  apply Prod.ext
  · exact_mod_cast ((e1 i).trans ((congrArg Prod.fst hpair).trans (e1 j).symm))
  · exact_mod_cast ((e2 i).trans ((congrArg Prod.snd hpair).trans (e2 j).symm))

theorem compatible_laws {α : Type*} {m : ℕ} (hm : 0 < m) (x : Fin m → α) (z : α)
    (hz : z ∉ Set.range x) :
    ∃ law : Set.Ioo (0:ℝ) 1 → PMF α, Function.Injective law ∧
      ∀ q, law q z = ENNReal.ofReal q.val ∧ 0 < ∏ i, law q (x i) := by
  let atom : Option (Fin m) → α := fun i => i.elim z x
  let w (q : Set.Ioo (0:ℝ) 1) : Option (Fin m) → ℝ := fun i => i.elim q.val (fun _ => (1-q.val)/m)
  have hd : 0 < (m:ℝ) := by exact_mod_cast hm
  have pos (q : Set.Ioo (0:ℝ) 1) (i : Option (Fin m)) : 0 < w q i := by
    cases i with
    | none => exact q.property.1
    | some j => exact div_pos (sub_pos.mpr q.property.2) hd
  have total (q : Set.Ioo (0:ℝ) 1) : ∑ i, ENNReal.ofReal (w q i) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (pos q i).le)]
    have hs : ∑ i, w q i = 1 := by
      rw [Fintype.sum_option]
      simp [w,hd.ne',mul_div_cancel₀]
    rw [hs,ENNReal.ofReal_one]
  let mass (q : Set.Ioo (0:ℝ) 1) := PMF.ofFintype (fun i => ENNReal.ofReal (w q i)) (total q)
  let law (q : Set.Ioo (0:ℝ) 1) := (mass q).map atom
  have hnone (q : Set.Ioo (0:ℝ) 1) : law q z = ENNReal.ofReal q.val := by
    have hx (i : Fin m) : z ≠ x i := fun h => hz ⟨i,h.symm⟩
    simp [law,PMF.map_apply,tsum_fintype,Fintype.sum_option,atom,hx,mass,w]
  refine ⟨law,?_,?_⟩
  · intro q r h
    have he := (hnone q).symm.trans ((congrArg (fun f : PMF α => f z) h).trans (hnone r))
    exact Subtype.ext (by simpa [q.property.1.le,r.property.1.le] using congrArg ENNReal.toReal he)
  · intro q
    refine ⟨hnone q, pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))⟩
    change x i ∈ (PMF.map atom (mass q)).support
    apply (PMF.mem_support_map_iff atom (mass q) (x i)).mpr
    exact ⟨some i,ENNReal.ofReal_ne_zero_iff.mpr (pos q (some i)),rfl⟩

end PCAStudy

open PCAStudy

theorem OMA.solution : type_of% @OMA.S_mo_242720.main := by
  refine ⟨fun h => nested h,?_,?_,fun hm x z hz => compatible_laws hm x z hz⟩
  · intro d m k t v h
    have hs := cov_eigen_span t v h
    exact ⟨hs,fun x y => (nested hs x y).1⟩
  · intro ε M he hM
    let a := ε/3
    let L := M+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hL : 0 < L := by dsimp [L]; linarith
    have ht := top_direction a ha
    refine ⟨a,L,ha,hL,cloud_injective a L ha hL,cloud_sample a L,unit_vectors.2,ht.1,ht.2,?_,?_⟩
    · intro i j
      refine ⟨sub_nonneg.mpr (nested (U:=corrLine) (V:=corrLine) le_rfl _ _).2.1,?_⟩
      exact (corr_error a L ha i j).trans_lt (by dsimp [a]; linarith)
    · rw [large_error a L ha hL]
      dsimp [L]
      linarith
