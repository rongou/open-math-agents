import OMAStatements.S_mo_457111
import Mathlib
open scoped Matrix.Norms.L2Operator
open Matrix

namespace OMA.Aux457

lemma quad_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    |x ⬝ᵥ M *ᵥ x| ≤ ‖M‖ * (x ⬝ᵥ x) := by
  set X : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x
  have h1 := inner_toEuclideanCLM M X X
  have h2 : (inner ℝ X X) = x ⬝ᵥ x := by
    simp only [X, real_inner_self_eq_norm_sq, EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  have h3 := abs_real_inner_le_norm X (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M X)
  have h4 := (toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M).le_opNorm X
  have h5 : ‖X‖ * ‖X‖ = x ⬝ᵥ x := by rw [← h2, real_inner_self_eq_norm_mul_norm]
  simp only [X] at h1
  rw [h1] at h3
  rw [l2_opNorm_toEuclideanCLM] at h4
  calc |x ⬝ᵥ M *ᵥ x| ≤ ‖X‖ * ‖toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M X‖ := h3
    _ ≤ ‖X‖ * (‖M‖ * ‖X‖) := by gcongr
    _ = ‖M‖ * (x ⬝ᵥ x) := by rw [← h5]; ring

lemma norm_conj_le {n : ℕ} [NeZero n] (U : Matrix (Fin n) (Fin n) ℝ)
    (hU : U ∈ unitaryGroup (Fin n) ℝ) (v : Fin n → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (hv : ∀ i, |v i| ≤ t) : ‖U * diagonal v * star U‖ ≤ t := by
  have hU1 : ‖U‖ = 1 := CStarRing.norm_of_mem_unitary hU
  have hU2 : ‖star U‖ = 1 := CStarRing.norm_of_mem_unitary (Unitary.star_mem hU)
  have hd : ‖(diagonal v : Matrix (Fin n) (Fin n) ℝ)‖ ≤ t := by
    rw [l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg ht).mpr fun i => by simpa using hv i
  calc ‖U * diagonal v * star U‖ ≤ ‖U * diagonal v‖ * ‖star U‖ := l2_opNorm_mul _ _
    _ ≤ ‖U‖ * ‖(diagonal v : Matrix (Fin n) (Fin n) ℝ)‖ * ‖star U‖ := by
        gcongr; exact l2_opNorm_mul _ _
    _ ≤ t := by rw [hU1, hU2]; simpa using hd

lemma cs_abs {n : ℕ} (u v : Fin n → ℝ) : |u ⬝ᵥ v| ≤ Real.sqrt (u ⬝ᵥ u) * Real.sqrt (v ⬝ᵥ v) := by
  rw [← Real.sqrt_mul (by simpa [dotProduct] using Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i)))]
  apply Real.abs_le_sqrt
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  simpa [dotProduct, sq] using this

lemma pair_ineq (p q R : ℝ) (hp : |p| ≤ R) (hq : |q| ≤ R) : |p - q| ≤ R - p * q / R := by
  rcases eq_or_lt_of_le ((abs_nonneg p).trans hp) with h | h
  · subst h
    have : p = 0 := abs_nonpos_iff.mp hp
    have : q = 0 := abs_nonpos_iff.mp hq
    subst_vars; simp
  · rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h]
    rcases abs_le.mp hp with ⟨hp1, hp2⟩
    rcases abs_le.mp hq with ⟨hq1, hq2⟩
    rcases le_total 0 (p - q) with hpq | hpq
    · rw [abs_of_nonneg hpq]; nlinarith [mul_nonneg (sub_nonneg.mpr hp2) (by linarith : (0:ℝ) ≤ R + q)]
    · rw [abs_of_nonpos hpq]; nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ R + p) (sub_nonneg.mpr hq2)]

/-- vector lemma -/
lemma vec_lemma {n K : ℕ} (u v : Fin n → Fin K → ℝ) (h : ∀ i, u i ⬝ᵥ u i = v i ⬝ᵥ v i) :
    ∑ i, ∑ j, |u i ⬝ᵥ u j - v i ⬝ᵥ v j| ≤ n * ∑ i, u i ⬝ᵥ u i := by
  set r : Fin n → ℝ := fun i => Real.sqrt (u i ⬝ᵥ u i)
  have hnn : ∀ i, 0 ≤ u i ⬝ᵥ u i := fun i => by
    simpa [dotProduct] using Finset.sum_nonneg (fun k _ => mul_self_nonneg (u i k))
  have hr2 : ∀ i, r i ^ 2 = u i ⬝ᵥ u i := fun i => Real.sq_sqrt (hnn i)
  have hrv : ∀ i, Real.sqrt (v i ⬝ᵥ v i) = r i := fun i => by simp [r, h i]
  set a : Fin n → Fin K → Fin K → ℝ := fun i k l => u i k * v i l / r i
  have hw : ∀ i j, (u i ⬝ᵥ u j) * (v i ⬝ᵥ v j) / (r i * r j) = ∑ k, ∑ l, a i k l * a j k l := by
    intro i j
    simp only [a, dotProduct, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hpair : ∀ i j, |u i ⬝ᵥ u j - v i ⬝ᵥ v j| ≤ r i * r j - ∑ k, ∑ l, a i k l * a j k l := by
    intro i j
    rw [← hw]
    apply pair_ineq
    · exact cs_abs _ _
    · have := cs_abs (v i) (v j); rwa [hrv, hrv] at this
  have hsum : 0 ≤ ∑ i, ∑ j, ∑ k, ∑ l, a i k l * a j k l := by
    have : ∑ i, ∑ j, ∑ k, ∑ l, a i k l * a j k l = ∑ k, ∑ l, (∑ i, a i k l) ^ 2 := by
      simp only [sq, Finset.sum_mul_sum]
      calc ∑ i, ∑ j, ∑ k, ∑ l, a i k l * a j k l = ∑ i, ∑ k, ∑ j, ∑ l, a i k l * a j k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ i, ∑ k, ∑ l, ∑ j, a i k l * a j k l :=
            Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ l, ∑ j, a i k l * a j k l := Finset.sum_comm
        _ = ∑ k, ∑ l, ∑ i, ∑ j, a i k l * a j k l :=
            Finset.sum_congr rfl fun k _ => Finset.sum_comm
    rw [this]; positivity
  have hcs : (∑ i, r i) ^ 2 ≤ n * ∑ i, r i ^ 2 := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := r)
    simpa using this
  calc ∑ i, ∑ j, |u i ⬝ᵥ u j - v i ⬝ᵥ v j|
      ≤ ∑ i, ∑ j, (r i * r j - ∑ k, ∑ l, a i k l * a j k l) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpair i j
    _ = (∑ i, r i) ^ 2 - ∑ i, ∑ j, ∑ k, ∑ l, a i k l * a j k l := by
        simp only [Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
    _ ≤ (∑ i, r i) ^ 2 := by linarith
    _ ≤ n * ∑ i, r i ^ 2 := hcs
    _ = n * ∑ i, u i ⬝ᵥ u i := by simp [hr2]


lemma sq_dot {n : ℕ} (w : Fin n → ℝ) (hw : ∀ k, 0 ≤ w k) (V : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (fun k => Real.sqrt (w k) * V i k) ⬝ᵥ (fun k => Real.sqrt (w k) * V j k)
      = ∑ k, w k * (V i k * V j k) := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun k _ => ?_
  have := Real.mul_self_sqrt (hw k)
  calc Real.sqrt (w k) * V i k * (Real.sqrt (w k) * V j k)
      = (Real.sqrt (w k) * Real.sqrt (w k)) * (V i k * V j k) := by ring
    _ = _ := by rw [this]

lemma key {n : ℕ} (V : Matrix (Fin n) (Fin n) ℝ) (hV : ∀ k, ∑ i, V i k * V i k = 1)
    (lam : Fin n → ℝ) (hd : ∀ i, ∑ k, V i k * lam k * V i k = 0) :
    ∑ i, ∑ j, |∑ k, V i k * lam k * V j k| ≤ n / 2 * ∑ k, |lam k| := by
  set p : Fin n → ℝ := fun k => max (lam k) 0
  set q : Fin n → ℝ := fun k => max (-lam k) 0
  have hp : ∀ k, 0 ≤ p k := fun k => le_max_right _ _
  have hq : ∀ k, 0 ≤ q k := fun k => le_max_right _ _
  have hpq : ∀ k, p k - q k = lam k := fun k => by
    simp only [p, q]; rcases le_total 0 (lam k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have hpq' : ∀ k, p k + q k = |lam k| := fun k => by
    simp only [p, q]; rcases le_total 0 (lam k) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  set u : Fin n → Fin n → ℝ := fun i k => Real.sqrt (p k) * V i k
  set v : Fin n → Fin n → ℝ := fun i k => Real.sqrt (q k) * V i k
  have hu : ∀ i j, u i ⬝ᵥ u j = ∑ k, p k * (V i k * V j k) := fun i j => sq_dot p hp V i j
  have hv : ∀ i j, v i ⬝ᵥ v j = ∑ k, q k * (V i k * V j k) := fun i j => sq_dot q hq V i j
  have hdiff : ∀ i j, u i ⬝ᵥ u j - v i ⬝ᵥ v j = ∑ k, V i k * lam k * V j k := by
    intro i j; rw [hu, hv, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hpq k]; ring
  have heq : ∀ i, u i ⬝ᵥ u i = v i ⬝ᵥ v i := fun i => by
    have := hdiff i i; rw [hd i] at this; linarith
  have hsu : ∑ i, u i ⬝ᵥ u i = ∑ k, p k := by
    simp only [hu]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hV k, mul_one]
  have hsv : ∑ i, v i ⬝ᵥ v i = ∑ k, q k := by
    simp only [hv]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum, hV k, mul_one]
  have hsum : ∑ k, |lam k| = 2 * ∑ i, u i ⬝ᵥ u i := by
    have h1 : ∑ i, u i ⬝ᵥ u i = ∑ i, v i ⬝ᵥ v i := Finset.sum_congr rfl fun i _ => heq i
    rw [← Finset.sum_congr rfl fun k _ => hpq' k, Finset.sum_add_distrib, ← hsu, ← hsv, ← h1]
    ring
  have := vec_lemma u v heq
  simp only [hdiff] at this
  rw [hsum]; linarith


lemma sum_sym {n : ℕ} (X c : Matrix (Fin n) (Fin n) ℝ) (hX : ∀ i j, X j i = X i j) :
    ∑ i, ∑ j, X i j * c i j = ∑ i, ∑ j, X i j * ((c i j + c j i) / 2) := by
  have : ∑ i, ∑ j, X i j * c j i = ∑ i, ∑ j, X i j * c i j := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX]
  have h2 : ∑ i, ∑ j, X i j * ((c i j + c j i) / 2)
      = (∑ i, ∑ j, X i j * c i j + ∑ i, ∑ j, X i j * c j i) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h2, this]; ring

lemma f_repr {n : ℕ} (f : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ) (X : Matrix (Fin n) (Fin n) ℝ) :
    f X = ∑ i, ∑ j, X i j * f (single i j 1) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show (single i j (X i j) : Matrix (Fin n) (Fin n) ℝ) = X i j • single i j 1 by
    rw [smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

lemma exists_diag {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (m : ℝ)
    (hm0 : 0 ≤ m) (hm : ∀ i j, i ≠ j → |A i j| ≤ m) :
    ∃ d : Fin n → ℝ, ‖A - diagonal d‖ ≤ n / 2 * m := by
  by_contra hcon
  push Not at hcon
  set t : ℝ := n / 2 * m with ht_def
  have ht : 0 ≤ t := by positivity
  have hAs : ∀ i j, A j i = A i j := fun i j => by simpa using hA.apply i j
  have : ProperSpace (Matrix (Fin n) (Fin n) ℝ) := FiniteDimensional.proper_real _
  set S := Metric.closedBall (0 : Matrix (Fin n) (Fin n) ℝ) t
  set T := {X : Matrix (Fin n) (Fin n) ℝ | ∀ i j, i ≠ j → X i j = A i j}
  have hS1 : Convex ℝ S := convex_closedBall _ _
  have hS2 : IsCompact S := isCompact_closedBall _ _
  have hT1 : Convex ℝ T := by
    intro x hx y hy a b ha hb hab i j hij
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hx i j hij, hy i j hij]
    rw [← add_mul, hab, one_mul]
  have hT2 : IsClosed T := by
    have hc : ∀ i j : Fin n, Continuous fun X : Matrix (Fin n) (Fin n) ℝ => X i j := by
      intro i j
      let L : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ℝ :=
        { toFun := fun X => X i j, map_add' := by simp, map_smul' := by simp }
      exact L.continuous_of_finiteDimensional
    simp only [T, Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (hc i j) continuous_const
  have disj : Disjoint S T := by
    rw [Set.disjoint_left]
    intro X hXS hXT
    have hX : X = A - diagonal (fun i => A i i - X i i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [diagonal_apply_ne _ hij, hXT i j hij]
    have := hcon (fun i => A i i - X i i)
    rw [← hX] at this
    have h2 : ‖X‖ ≤ t := by simpa [S] using hXS
    linarith
  obtain ⟨f, u, w, hfS, huw, hfT⟩ := geometric_hahn_banach_compact_closed hS1 hS2 hT1 hT2 disj
  set c : Matrix (Fin n) (Fin n) ℝ := fun i j => f (single i j 1)
  have hf : ∀ X, f X = ∑ i, ∑ j, X i j * c i j := fun X => f_repr (f : _ →ₗ[ℝ] ℝ) X
  have hAT : ∀ d, A - diagonal d ∈ T := fun d i j hij => by simp [diagonal_apply_ne _ hij]
  have hdiag : ∀ i, c i i = 0 := by
    intro i
    by_contra hne
    have h1 := hfT _ (hAT (Pi.single i ((f A - w) / c i i)))
    rw [map_sub] at h1
    have h2 : f (diagonal (Pi.single i ((f A - w) / c i i))) = f A - w := by
      rw [hf]
      simp only [diagonal_apply]
      simp [Pi.single_apply, ite_mul, Finset.sum_ite_eq', Finset.sum_ite_eq]
      field_simp
    linarith
  set Cs : Matrix (Fin n) (Fin n) ℝ := fun i j => (c i j + c j i) / 2
  have hCs : Cs.IsHermitian := by
    ext i j; rw [conjTranspose_apply]; simp [Cs, add_comm]
  have hCd : ∀ i, Cs i i = 0 := fun i => by simp [Cs, hdiag i]
  set U : Matrix (Fin n) (Fin n) ℝ := (hCs.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUmem : U ∈ unitaryGroup (Fin n) ℝ := hCs.eigenvectorUnitary.2
  set lam := hCs.eigenvalues
  have hspec : Cs = U * diagonal lam * star U := by
    have := hCs.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    have e : (RCLike.ofReal ∘ hCs.eigenvalues : Fin n → ℝ) = lam := by funext k; simp [lam]
    rw [e] at this; exact this
  have hUU : star U * U = 1 := Unitary.coe_star_mul_self hCs.eigenvectorUnitary
  have hCe : ∀ i j, Cs i j = ∑ k, U i k * lam k * U j k := by
    intro i j
    rw [hspec]
    simp [mul_apply, diagonal_apply, star_apply]
  have hcol : ∀ k, ∑ i, U i k * U i k = 1 := by
    intro k
    have := congrFun (congrFun hUU k) k
    simpa [mul_apply, star_apply] using this
  have hkey := key U hcol lam (fun i => by rw [← hCe]; exact hCd i)
  simp only [← hCe] at hkey
  set s : Fin n → ℝ := fun k => if 0 ≤ lam k then t else -t
  set X : Matrix (Fin n) (Fin n) ℝ := U * diagonal s * star U
  have hXS : X ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact norm_conj_le U hUmem s t ht fun k => by
      simp only [s]; split_ifs <;> simp [abs_of_nonneg ht]
  have hXsym : ∀ i j, X j i = X i j := by
    intro i j
    simp only [X, mul_apply, diagonal_apply, star_apply, star_trivial]
    simp [mul_comm, mul_left_comm]
  have hfX : f X = t * ∑ k, |lam k| := by
    rw [hf, sum_sym X c hXsym]
    have h1 : ∑ i, ∑ j, X i j * ((c i j + c j i) / 2) = trace (X * Cs) := by
      simp only [trace, mul_apply, diag_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have : Cs j i = Cs i j := by simp [Cs, add_comm]
      rw [this]
    rw [h1, hspec]
    have h2 : X * (U * diagonal lam * star U) = U * (diagonal s * diagonal lam) * star U := by
      simp only [X, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (star U) U, hUU, Matrix.one_mul]
    rw [h2, trace_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul, diagonal_mul_diagonal,
      trace_diagonal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [s]
    split_ifs with h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hfA : f A ≤ t * ∑ k, |lam k| := by
    rw [hf, sum_sym A c hAs]
    calc ∑ i, ∑ j, A i j * ((c i j + c j i) / 2) ≤ ∑ i, ∑ j, m * |Cs i j| := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          change A i j * Cs i j ≤ m * |Cs i j|
          by_cases hij : i = j
          · subst hij; simp [hCd]
          · calc A i j * Cs i j ≤ |A i j * Cs i j| := le_abs_self _
              _ = |A i j| * |Cs i j| := abs_mul _ _
              _ ≤ m * |Cs i j| := by gcongr; exact hm i j hij
      _ = m * ∑ i, ∑ j, |Cs i j| := by simp [Finset.mul_sum]
      _ ≤ m * (n / 2 * ∑ k, |lam k|) := by gcongr
      _ = t * ∑ k, |lam k| := by rw [ht_def]; ring
  have h1 := hfS X hXS
  have h2 := hfT A (by simpa using hAT 0)
  linarith


lemma avg {n : ℕ} (G : Finset (Equiv.Perm (Fin n))) (hmul : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ ∈ G)
    (hinv : ∀ σ ∈ G, σ⁻¹ ∈ G) (htr : ∀ i j, ∃ τ ∈ G, τ j = i) (f : Fin n → ℝ) (i : Fin n) :
    (n : ℝ) * ∑ σ ∈ G, f (σ i) = G.card * ∑ k, f k := by
  have hc : ∀ i j, ∑ σ ∈ G, f (σ i) = ∑ σ ∈ G, f (σ j) := by
    intro i j
    obtain ⟨τ, hτ, hτj⟩ := htr i j
    refine Finset.sum_equiv (Equiv.mulRight τ) (fun σ => ?_) (fun σ _ => ?_)
    · simp only [Equiv.coe_mulRight]
      constructor
      · intro h; exact hmul _ h _ hτ
      · intro h; have := hmul _ h _ (hinv _ hτ); simpa using this
    · simp [hτj]
  calc (n : ℝ) * ∑ σ ∈ G, f (σ i) = ∑ j : Fin n, ∑ σ ∈ G, f (σ j) := by
        rw [Finset.sum_congr rfl fun j _ => hc j i]; simp
    _ = ∑ σ ∈ G, ∑ j, f (σ j) := Finset.sum_comm
    _ = ∑ σ ∈ G, ∑ k, f k := Finset.sum_congr rfl fun σ _ => Equiv.sum_comp σ f
    _ = G.card * ∑ k, f k := by simp

lemma qf_perm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ u v, A (σ u) (σ v) = A u v) (x : Fin n → ℝ) :
    (x ∘ σ) ⬝ᵥ A *ᵥ (x ∘ σ) = x ⬝ᵥ A *ᵥ x := by
  simp only [dotProduct, mulVec, Function.comp]
  have : ∀ i, (∑ j, A i j * x (σ j)) = ∑ j, A (σ i) j * x j := by
    intro i
    rw [← Equiv.sum_comp σ (fun j => A (σ i) j * x j)]
    simp [hσ]
  simp only [this]
  exact Equiv.sum_comp σ (fun i => x i * ∑ j, A i j * x j)

lemma lower {n : ℕ} (hn : 0 < n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hT : ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ ∀ u v, A (σ u) (σ v) = A u v)
    (d : Fin n → ℝ) (x y : Fin n → ℝ) :
    (y ⬝ᵥ y) * (x ⬝ᵥ A *ᵥ x) - (x ⬝ᵥ x) * (y ⬝ᵥ A *ᵥ y)
      ≤ 2 * ‖A - diagonal d‖ * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  classical
  set N := ‖A - diagonal d‖
  set G : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun σ => ∀ u v, A (σ u) (σ v) = A u v
  have hmem : ∀ σ, σ ∈ G ↔ ∀ u v, A (σ u) (σ v) = A u v := fun σ => by simp [G]
  have hmul : ∀ σ ∈ G, ∀ τ ∈ G, σ * τ ∈ G := by
    intro σ hσ τ hτ; rw [hmem] at *; intro u v; simp [hσ, hτ]
  have hinv : ∀ σ ∈ G, σ⁻¹ ∈ G := by
    intro σ hσ; rw [hmem] at *; intro u v
    have := hσ (σ⁻¹ u) (σ⁻¹ v); simp at this; exact this.symm
  have htr : ∀ i j, ∃ τ ∈ G, τ j = i := by
    intro i j; obtain ⟨τ, h1, h2⟩ := hT j i; exact ⟨τ, (hmem τ).2 h2, h1⟩
  have h1G : (1 : Equiv.Perm (Fin n)) ∈ G := (hmem 1).2 fun u v => rfl
  have hGpos : (0 : ℝ) < G.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨1, h1G⟩
  set X := x ⬝ᵥ x
  set Y := y ⬝ᵥ y
  have hX : 0 ≤ X := by simpa [X, dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  have hY : 0 ≤ Y := by simpa [Y, dotProduct] using Finset.sum_nonneg fun i _ => mul_self_nonneg (y i)
  have hnorm : ∀ (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), (z ∘ σ) ⬝ᵥ (z ∘ σ) = z ⬝ᵥ z :=
    fun z σ => by simp only [dotProduct, Function.comp]; exact Equiv.sum_comp σ (fun i => z i * z i)
  have hsplit : ∀ (z : Fin n → ℝ) (σ : Equiv.Perm (Fin n)), σ ∈ G →
      (z ∘ σ) ⬝ᵥ (A - diagonal d) *ᵥ (z ∘ σ) = z ⬝ᵥ A *ᵥ z - ∑ i, d i * (z (σ i) * z (σ i)) := by
    intro z σ hσ
    rw [sub_mulVec, dotProduct_sub, qf_perm A σ ((hmem σ).1 hσ)]
    congr 1
    simp only [dotProduct, mulVec_diagonal, Function.comp]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hper : ∀ σ ∈ G, Y * (x ⬝ᵥ A *ᵥ x) - X * (y ⬝ᵥ A *ᵥ y)
      - ∑ i, d i * (Y * (x (σ i) * x (σ i)) - X * (y (σ i) * y (σ i))) ≤ 2 * N * X * Y := by
    intro σ hσ
    have hx := quad_le (A - diagonal d) (x ∘ σ)
    have hy := quad_le (A - diagonal d) (y ∘ σ)
    rw [hsplit x σ hσ, hnorm] at hx
    rw [hsplit y σ hσ, hnorm] at hy
    have hx' := (abs_le.mp hx).2
    have hy' := (abs_le.mp hy).1
    have e : ∑ i, d i * (Y * (x (σ i) * x (σ i)) - X * (y (σ i) * y (σ i)))
        = Y * ∑ i, d i * (x (σ i) * x (σ i)) - X * ∑ i, d i * (y (σ i) * y (σ i)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hx' hY, mul_le_mul_of_nonneg_left hy' hX]
  have hsum := Finset.sum_le_sum hper
  have hcancel : ∀ i, ∑ σ ∈ G, (Y * (x (σ i) * x (σ i)) - X * (y (σ i) * y (σ i))) = 0 := by
    intro i
    have ax := avg G hmul hinv htr (fun k => x k * x k) i
    have ay := avg G hmul hinv htr (fun k => y k * y k) i
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have : (n : ℝ) * (Y * ∑ σ ∈ G, x (σ i) * x (σ i) - X * ∑ σ ∈ G, y (σ i) * y (σ i)) = 0 := by
      have e1 : (n : ℝ) * (Y * ∑ σ ∈ G, x (σ i) * x (σ i) - X * ∑ σ ∈ G, y (σ i) * y (σ i))
          = Y * ((n : ℝ) * ∑ σ ∈ G, x (σ i) * x (σ i)) - X * ((n : ℝ) * ∑ σ ∈ G, y (σ i) * y (σ i)) := by
        ring
      rw [e1, ax, ay]
      simp only [X, Y, dotProduct]; ring
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact h
  have hdsum : ∑ σ ∈ G, ∑ i, d i * (Y * (x (σ i) * x (σ i)) - X * (y (σ i) * y (σ i))) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.mul_sum, hcancel i, mul_zero]
  simp only [Finset.sum_sub_distrib, hdsum, Finset.sum_const, nsmul_eq_mul, sub_zero] at hsum
  have := le_of_mul_le_mul_left (by linarith : (G.card : ℝ) * (Y * (x ⬝ᵥ A *ᵥ x) - X * (y ⬝ᵥ A *ᵥ y))
      ≤ G.card * (2 * N * X * Y)) hGpos
  linarith


lemma dd_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (t : ℝ)
    (h : ‖A - diagonal d‖ ≤ t) :
    sInf (Set.range fun d : Fin n → ℝ => ‖A - diagonal d‖) ≤ t := by
  have hb : BddBelow (Set.range fun d : Fin n → ℝ => ‖A - diagonal d‖) :=
    ⟨0, by rintro _ ⟨e, rfl⟩; exact norm_nonneg _⟩
  exact (csInf_le hb ⟨d, rfl⟩).trans h

lemma le_dd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (h : ∀ d : Fin n → ℝ, t ≤ ‖A - diagonal d‖) :
    t ≤ sInf (Set.range fun d : Fin n → ℝ => ‖A - diagonal d‖) :=
  le_csInf (Set.range_nonempty _) (by rintro _ ⟨d, rfl⟩; exact h d)

lemma maxoff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ sSup (Set.insert 0 {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}) ∧
    ∀ i j, i ≠ j → |A i j| ≤ sSup (Set.insert 0 {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}) := by
  have hfin : (Set.insert (0 : ℝ) {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}).Finite := by
    have h1 : {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|}.Finite :=
      (Set.finite_range (fun p : Fin n × Fin n => |A p.1 p.2|)).subset
        (by rintro r ⟨i, j, _, rfl⟩; exact ⟨(i, j), rfl⟩)
    exact h1.insert 0
  refine ⟨le_csSup hfin.bddAbove (Set.mem_insert _ _), fun i j hij => ?_⟩
  exact le_csSup hfin.bddAbove (Set.mem_insert_of_mem _ ⟨i, j, hij, rfl⟩)

end OMA.Aux457

theorem OMA.solution : type_of% @OMA.S_mo_457111.main := by
  intro n hn
  have : NeZero n := ⟨by omega⟩
  have hn0 : 0 < n := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro A hA
    obtain ⟨hm0, hm⟩ := OMA.Aux457.maxoff A
    obtain ⟨d, hd⟩ := OMA.Aux457.exists_diag A hA _ hm0 hm
    exact OMA.Aux457.dd_le A d _ hd
  · set A0 : Matrix (Fin n) (Fin n) ℝ := fun i j : Fin n => if i = j then 0 else 1
    set J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => 1
    have hJJ : J * J = (n : ℝ) • J := by
      ext i j; simp [J, Matrix.mul_apply]
    have hM : A0 - Matrix.diagonal (fun _ => (n : ℝ) / 2 - 1) = J - ((n : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; rw [Matrix.sub_apply, Matrix.diagonal_apply_eq]; simp [A0, J]
      · rw [Matrix.sub_apply, Matrix.diagonal_apply_ne _ hij]; simp [A0, J, hij, Matrix.one_apply_ne hij]
    have hup : ‖A0 - Matrix.diagonal (fun _ => (n : ℝ) / 2 - 1)‖ ≤ (n : ℝ) / 2 := by
      rw [hM]
      set M := J - ((n : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ)
      have hMM : Mᴴ * M = ((n : ℝ) / 2) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        have hMt : Mᴴ = M := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [M, J]
          · simp [M, J, Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)]
        rw [hMt]
        simp only [M, sub_mul, mul_sub, hJJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, smul_smul]
        module
      have h1 := Matrix.l2_opNorm_conjTranspose_mul_self M
      rw [hMM, norm_smul, CStarRing.norm_one, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity)] at h1
      have h2 : 0 ≤ ‖M‖ := norm_nonneg _
      rw [← Real.sqrt_mul_self h2, ← h1, Real.sqrt_sq (by positivity)]
    refine le_antisymm (OMA.Aux457.dd_le A0 _ _ hup) (OMA.Aux457.le_dd A0 _ fun d => ?_)
    have hT : ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ ∀ u v, A0 (σ u) (σ v) = A0 u v := by
      intro i j
      refine ⟨Equiv.swap i j, Equiv.swap_apply_left i j, fun u v => ?_⟩
      simp [A0, (Equiv.swap i j).injective.eq_iff]
    set i0 : Fin n := ⟨0, hn0⟩
    set i1 : Fin n := ⟨1, hn⟩
    have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have := OMA.Aux457.lower hn0 A0 hT d (fun _ => 1) (Pi.single i0 1 - Pi.single i1 1)
    have ex : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ (fun _ => (1 : ℝ)) = n := by simp [dotProduct]
    have exA : (fun _ : Fin n => (1 : ℝ)) ⬝ᵥ A0 *ᵥ (fun _ => (1 : ℝ)) = n * n - n := by
      have hrow : ∀ x : Fin n, (∑ y, if x = y then (0:ℝ) else 1) = n - 1 := by
        intro x
        have e : ∀ y, (if x = y then (0:ℝ) else 1) = 1 - if x = y then 1 else 0 := by
          intro y; split_ifs <;> simp
        simp only [e, Finset.sum_sub_distrib, Finset.sum_ite_eq]
        simp
      simp only [dotProduct, Matrix.mulVec, A0, mul_one, one_mul, hrow]
      simp
    have ey : (Pi.single i0 1 - Pi.single i1 1 : Fin n → ℝ) ⬝ᵥ (Pi.single i0 1 - Pi.single i1 1) = 2 := by
      simp [dotProduct_sub, sub_dotProduct, h01, h01.symm]; norm_num
    have eyA : (Pi.single i0 1 - Pi.single i1 1 : Fin n → ℝ) ⬝ᵥ A0 *ᵥ (Pi.single i0 1 - Pi.single i1 1) = -2 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_single_one, Matrix.mulVec_single_one]
      simp [dotProduct_sub, sub_dotProduct, h01, h01.symm]
      simp [Matrix.col, A0, h01, h01.symm]
      norm_num
    rw [ex, exA, ey, eyA] at this
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
    nlinarith
  · intro A h hT
    obtain ⟨i₀, hi₀⟩ := Finite.exists_max h.eigenvalues
    obtain ⟨i₁, hi₁⟩ := Finite.exists_min h.eigenvalues
    have hsup : sSup (Set.range h.eigenvalues) = h.eigenvalues i₀ :=
      IsGreatest.csSup_eq ⟨⟨i₀, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi₀ j⟩
    have hinf : sInf (Set.range h.eigenvalues) = h.eigenvalues i₁ :=
      IsLeast.csInf_eq ⟨⟨i₁, rfl⟩, by rintro _ ⟨j, rfl⟩; exact hi₁ j⟩
    have hsd : OMA.S_mo_457111.spectralDiameter h = h.eigenvalues i₀ - h.eigenvalues i₁ := by
      simp only [OMA.S_mo_457111.spectralDiameter, hsup, hinf]
    rw [hsd]
    set U : Matrix (Fin n) (Fin n) ℝ := (h.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hUmem : U ∈ Matrix.unitaryGroup (Fin n) ℝ := h.eigenvectorUnitary.2
    set lam := h.eigenvalues
    have hspec : A = U * Matrix.diagonal lam * star U := by
      have := h.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at this
      have e : (RCLike.ofReal ∘ h.eigenvalues : Fin n → ℝ) = lam := by funext k; simp [lam]
      rw [e] at this; exact this
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
    set c := (lam i₀ + lam i₁) / 2 with hc
    have hrep : A - Matrix.diagonal (fun _ => c) = U * Matrix.diagonal (fun k => lam k - c) * star U := by
      have e1 : Matrix.diagonal (fun k => lam k - c) = Matrix.diagonal lam - c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply_ne hij]
      have e2 : Matrix.diagonal (fun _ : Fin n => c) = c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j; by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Matrix.one_apply_ne hij]
      rw [e1, e2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
        hUU, ← hspec]
    have hup : ‖A - Matrix.diagonal (fun _ => c)‖ ≤ (lam i₀ - lam i₁) / 2 := by
      rw [hrep]
      refine OMA.Aux457.norm_conj_le U hUmem _ _ (by linarith [hi₀ i₁]) fun k => ?_
      rw [abs_le]; constructor <;> linarith [hi₀ k, hi₁ k, hc]
    refine le_antisymm (OMA.Aux457.dd_le A _ _ hup) (OMA.Aux457.le_dd A _ fun d => ?_)
    have hunit : ∀ k, (⇑(h.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ ⇑(h.eigenvectorBasis k) = 1 := by
      intro k
      have h1 := h.eigenvectorBasis.orthonormal.1 k
      have h2 := EuclideanSpace.norm_sq_eq (h.eigenvectorBasis k)
      rw [h1] at h2
      simp only [dotProduct]
      simp [Real.norm_eq_abs, sq_abs, sq] at h2
      linarith
    have hq : ∀ k, (⇑(h.eigenvectorBasis k) : Fin n → ℝ) ⬝ᵥ A *ᵥ ⇑(h.eigenvectorBasis k) = lam k := by
      intro k
      rw [h.mulVec_eigenvectorBasis k]
      simp [dotProduct_smul, hunit k, lam]
    have := OMA.Aux457.lower hn0 A hT d (⇑(h.eigenvectorBasis i₀)) (⇑(h.eigenvectorBasis i₁))
    rw [hunit, hunit, hq, hq] at this
    linarith

