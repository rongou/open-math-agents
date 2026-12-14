import OMAStatements.S_mo_453111
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Order.Compact

-- Problem: Does the pentagon axiom force the associativity constraint to be a natural isomorphism?
-- Upstream: formal-conjectures statements/mo-453111.lean:0 (declaration OMA.S_mo_453111.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_453111
open scoped Matrix BigOperators

namespace OMA_mo453111

section FusionRingBasic

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : FusionRing ι)

lemma dual_one : R.dual R.one = R.one := by
  have h1 := R.one_mul R.one R.one
  have h2 := R.N_one R.one R.one
  simp only [↓reduceIte] at h1
  rw [h1] at h2
  by_contra hne
  have hne' : R.one ≠ R.dual R.one := Ne.symm hne
  simp [hne'] at h2

lemma N_dual_self_one (i : ι) : R.N (R.dual i) i R.one = 1 := by
  rw [R.N_one, R.dual_dual]
  simp

lemma N_self_dual_one (i : ι) : R.N i (R.dual i) R.one = 1 := by
  rw [R.N_one]
  simp

lemma frobenius_assoc (i j k : ι) : R.N i j (R.dual k) = R.N j k (R.dual i) := by
  have h := R.assoc i j k R.one
  have hl : ∑ m : ι, R.N i j m * R.N m k R.one = R.N i j (R.dual k) := by
    rw [Finset.sum_eq_single (R.dual k)]
    · rw [R.N_one, R.dual_dual]; simp
    · intro m _ hm
      rw [R.N_one]
      have hne : k ≠ R.dual m := by
        intro heq
        apply hm
        rw [heq, R.dual_dual]
      simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  have hr : ∑ n : ι, R.N j k n * R.N i n R.one = R.N j k (R.dual i) := by
    rw [Finset.sum_eq_single (R.dual i)]
    · rw [R.N_one]; simp
    · intro n _ hn
      rw [R.N_one]
      simp [hn]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hl, hr] at h
  exact h

lemma frobenius_left (i u w : ι) : R.N i u w = R.N (R.dual i) w u := by
  rw [R.N_dual i u w, frobenius_assoc R (R.dual u) (R.dual i) w, R.dual_dual]

lemma sum_N_left_pos (v w : ι) : 0 < ∑ x : ι, R.N x v w := by
  have h := R.assoc w (R.dual v) v w
  have hr : 1 ≤ ∑ n : ι, R.N (R.dual v) v n * R.N w n w := by
    calc 1 = R.N (R.dual v) v R.one * R.N w R.one w := by
          rw [N_dual_self_one, R.mul_one]; simp
      _ ≤ ∑ n : ι, R.N (R.dual v) v n * R.N w n w :=
          Finset.single_le_sum (f := fun n => R.N (R.dual v) v n * R.N w n w)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ R.one)
  rw [← h] at hr
  by_contra h0
  push Not at h0
  have hz : ∀ x : ι, R.N x v w = 0 := by
    intro x
    have hx := Finset.single_le_sum (f := fun x => R.N x v w) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ x)
    omega
  have hl0 : ∑ x : ι, R.N w (R.dual v) x * R.N x v w = 0 := by
    simp [hz]
  omega

end FusionRingBasic

section PerronFrobenius

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma exists_pos_eigenvector_unique [Nonempty ι] (T : Matrix ι ι ℝ)
    (hT : ∀ i j, 0 < T i j) :
    ∃ (lam : ℝ) (v : ι → ℝ),
      0 < lam ∧ (∀ i, 0 < v i) ∧ T *ᵥ v = lam • v ∧
      ∀ u : ι → ℝ, T *ᵥ u = lam • u → ∃ c : ℝ, u = c • v := by
  classical
  let Δ : Set (ι → ℝ) := { w | (∀ i, 0 ≤ w i) ∧ ∑ i : ι, w i = 1 }
  have hΔ_sub : Δ ⊆ Set.univ.pi (fun _ : ι => Set.Icc (0 : ℝ) 1) := by
    intro w hw i _
    refine ⟨hw.1 i, ?_⟩
    calc w i ≤ ∑ j : ι, w j := Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2
  have hΔ_closed : IsClosed Δ := by
    have h1 : IsClosed { w : ι → ℝ | ∀ i, 0 ≤ w i } := by
      have : { w : ι → ℝ | ∀ i, 0 ≤ w i } = ⋂ i : ι, { w : ι → ℝ | 0 ≤ w i } := by
        ext w; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    have h2 : IsClosed { w : ι → ℝ | ∑ i : ι, w i = 1 } :=
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
    exact h1.inter h2
  have hΔ_compact : IsCompact Δ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hΔ_closed hΔ_sub
  have hΔ_ne : Δ.Nonempty := by
    obtain ⟨i0⟩ := ‹Nonempty ι›
    refine ⟨fun i => if i = i0 then 1 else 0, ?_, ?_⟩
    · intro i; dsimp only; split_ifs <;> linarith
    · simp
  have hTw_pos : ∀ w ∈ Δ, ∀ i, 0 < (T *ᵥ w) i := by
    intro w hw i
    have hne : ∃ j, 0 < w j := by
      by_contra hall
      push Not at hall
      have hsum : ∑ j : ι, w j ≤ 0 := Finset.sum_nonpos fun j _ => hall j
      linarith [hw.2]
    obtain ⟨j0, hj0⟩ := hne
    calc 0 < T i j0 * w j0 := mul_pos (hT i j0) hj0
      _ ≤ ∑ j : ι, T i j * w j :=
          Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hT i j)) (hw.1 j))
            (Finset.mem_univ j0)
  have hTsum_pos : ∀ w ∈ Δ, 0 < ∑ i : ι, (T *ᵥ w) i := by
    intro w hw
    exact Finset.sum_pos (fun i _ => hTw_pos w hw i) Finset.univ_nonempty
  let g : (ι → ℝ) → (ι → ℝ) := fun w => (∑ i : ι, (T *ᵥ w) i)⁻¹ • (T *ᵥ w)
  have hTmulVec_cont : Continuous (fun w : ι → ℝ => T *ᵥ w) := by
    rw [continuous_pi_iff]
    intro i
    change Continuous (fun w : ι → ℝ => ∑ j : ι, T i j * w j)
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
  have hg_cont : ContinuousOn g Δ := by
    have hinv : ContinuousOn (fun w : ι → ℝ => (∑ i : ι, (T *ᵥ w) i)⁻¹) Δ := by
      refine ContinuousOn.inv₀ ?_ (fun w hw => ne_of_gt (hTsum_pos w hw))
      exact continuousOn_finsetSum _ fun i _ =>
        (continuous_apply i).continuousOn.comp hTmulVec_cont.continuousOn (Set.mapsTo_univ _ _)
    exact hinv.smul hTmulVec_cont.continuousOn
  let K : Set (ι → ℝ) := g '' Δ
  have hK_compact : IsCompact K := hΔ_compact.image_of_continuousOn hg_cont
  have hK_ne : K.Nonempty := hΔ_ne.image g
  have hK_pos : ∀ x ∈ K, ∀ i, 0 < x i := by
    rintro _ ⟨w, hw, rfl⟩ i
    exact mul_pos (inv_pos.mpr (hTsum_pos w hw)) (hTw_pos w hw i)
  have hK_sub : K ⊆ Δ := by
    rintro _ ⟨w, hw, rfl⟩
    refine ⟨fun i => le_of_lt (hK_pos _ ⟨w, hw, rfl⟩ i), ?_⟩
    change ∑ i : ι, (∑ j : ι, (T *ᵥ w) j)⁻¹ * (T *ᵥ w) i = 1
    rw [← Finset.mul_sum, inv_mul_cancel₀ (ne_of_gt (hTsum_pos w hw))]
  let f : (ι → ℝ) → ℝ :=
    fun x => Finset.univ.inf' Finset.univ_nonempty (fun i => (T *ᵥ x) i / x i)
  have hf_cont : ContinuousOn f K := by
    have hcomp : ∀ i ∈ (Finset.univ : Finset ι),
        ContinuousOn (fun x : ι → ℝ => (T *ᵥ x) i / x i) K := by
      intro i _
      exact ((continuous_apply i).continuousOn.comp hTmulVec_cont.continuousOn
        (Set.mapsTo_univ _ _)).div (continuous_apply i).continuousOn
        (fun x hx => ne_of_gt (hK_pos x hx i))
    have hinf : ∀ s : Finset ι, (hs : s.Nonempty) →
        (∀ i ∈ s, ContinuousOn (fun x : ι → ℝ => (T *ᵥ x) i / x i) K) →
        ContinuousOn (fun x => s.inf' hs (fun i => (T *ᵥ x) i / x i)) K := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact (Finset.not_nonempty_empty hs).elim
      | insert a s ha ih =>
        intro hs hc
        by_cases hsne : s.Nonempty
        · have heq : (fun x => (insert a s).inf' hs (fun i => (T *ᵥ x) i / x i)) =
              fun x => (((T *ᵥ x) a / x a + s.inf' hsne (fun i => (T *ᵥ x) i / x i)) -
                |(T *ᵥ x) a / x a - s.inf' hsne (fun i => (T *ᵥ x) i / x i)|) / 2 := by
            ext x
            rw [Finset.inf'_insert hsne]
            change min _ _ = _
            rcases le_total ((T *ᵥ x) a / x a) (s.inf' hsne (fun i => (T *ᵥ x) i / x i)) with h | h
            · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
            · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring
          rw [heq]
          have h1 := hc a (Finset.mem_insert_self _ _)
          have h2 := ih hsne fun i hi => hc i (Finset.mem_insert_of_mem hi)
          exact ((h1.add h2).sub (continuous_abs.comp_continuousOn (h1.sub h2))).div_const 2
        · rw [Finset.not_nonempty_iff_eq_empty] at hsne
          subst hsne
          simpa using hc a (Finset.mem_singleton_self a)
    exact hinf Finset.univ Finset.univ_nonempty hcomp
  obtain ⟨v, hvK, hvMax⟩ := hK_compact.exists_isMaxOn hK_ne hf_cont
  have hv_pos : ∀ i, 0 < v i := hK_pos v hvK
  have hvΔ : v ∈ Δ := hK_sub hvK
  let lam : ℝ := f v
  have hlam_pos : 0 < lam := by
    rw [Finset.lt_inf'_iff]
    intro i _
    exact div_pos (hTw_pos v hvΔ i) (hv_pos i)
  have hTv_ge : ∀ i, lam * v i ≤ (T *ᵥ v) i := by
    intro i
    have hle : lam ≤ (T *ᵥ v) i / v i := Finset.inf'_le _ (Finset.mem_univ i)
    exact (le_div_iff₀ (hv_pos i)).mp hle
  have hTv_eq : T *ᵥ v = lam • v := by
    by_contra hne
    have hex : ∃ j0, lam * v j0 < (T *ᵥ v) j0 := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      exact le_antisymm (hall i) (hTv_ge i)
    obtain ⟨j0, hj0⟩ := hex
    have hdiff_nonneg : ∀ j, 0 ≤ (T *ᵥ v - lam • v) j := by
      intro j
      change 0 ≤ (T *ᵥ v) j - lam * v j
      linarith [hTv_ge j]
    have hTdiff_pos : ∀ i, 0 < (T *ᵥ (T *ᵥ v - lam • v)) i := by
      intro i
      have hposj0 : 0 < (T *ᵥ v - lam • v) j0 := by
        change 0 < (T *ᵥ v) j0 - lam * v j0; linarith
      calc 0 < T i j0 * (T *ᵥ v - lam • v) j0 := mul_pos (hT i j0) hposj0
        _ ≤ ∑ j : ι, T i j * (T *ᵥ v - lam • v) j :=
            Finset.single_le_sum (fun j _ => mul_nonneg (le_of_lt (hT i j)) (hdiff_nonneg j))
              (Finset.mem_univ j0)
    have hTTv_gt : ∀ i, lam * (T *ᵥ v) i < (T *ᵥ (T *ᵥ v)) i := by
      intro i
      have h1 := hTdiff_pos i
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul] at h1
      change 0 < (T *ᵥ (T *ᵥ v)) i - lam * (T *ᵥ v) i at h1
      linarith
    have hgvK : g v ∈ K := ⟨v, hvΔ, rfl⟩
    have hfgv : lam < f (g v) := by
      rw [Finset.lt_inf'_iff]
      intro i _
      have hcpos : 0 < (∑ j : ι, (T *ᵥ v) j)⁻¹ := inv_pos.mpr (hTsum_pos v hvΔ)
      have hnum : (T *ᵥ g v) i = (∑ j : ι, (T *ᵥ v) j)⁻¹ * (T *ᵥ (T *ᵥ v)) i := by
        change (T *ᵥ ((∑ j : ι, (T *ᵥ v) j)⁻¹ • (T *ᵥ v))) i = _
        rw [Matrix.mulVec_smul]; rfl
      have hden : g v i = (∑ j : ι, (T *ᵥ v) j)⁻¹ * (T *ᵥ v) i := rfl
      rw [hnum, hden, mul_div_mul_left _ _ (ne_of_gt hcpos)]
      exact (lt_div_iff₀ (hTw_pos v hvΔ i)).mpr (hTTv_gt i)
    have hle : f (g v) ≤ lam := hvMax hgvK
    linarith
  refine ⟨lam, v, hlam_pos, hv_pos, hTv_eq, ?_⟩
  intro u hu
  let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => u i / v i)
  obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => u i / v i)
  let z : ι → ℝ := u - c • v
  have hz_nonneg : ∀ j, 0 ≤ z j := by
    intro j
    have hle : c ≤ u j / v j := Finset.inf'_le _ (Finset.mem_univ j)
    have hmul : c * v j ≤ u j := (le_div_iff₀ (hv_pos j)).mp hle
    change 0 ≤ u j - c * v j
    linarith
  have hzi0 : z i0 = 0 := by
    change u i0 - c * v i0 = 0
    have heq : c = u i0 / v i0 := hi0
    rw [heq, div_mul_cancel₀ _ (ne_of_gt (hv_pos i0)), sub_self]
  have hTz : T *ᵥ z = lam • z := by
    change T *ᵥ (u - c • v) = lam • (u - c • v)
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hu, hTv_eq, smul_sub, smul_comm]
  have hsum0 : ∑ j : ι, T i0 j * z j = 0 := by
    have h := congr_fun hTz i0
    change ∑ j : ι, T i0 j * z j = lam * z i0 at h
    rw [hzi0, mul_zero] at h
    exact h
  have hz0 : ∀ j, z j = 0 := by
    intro j
    have hterm : T i0 j * z j = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => mul_nonneg (le_of_lt (hT i0 k)) (hz_nonneg k))).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hT i0 j))
  refine ⟨c, ?_⟩
  ext j
  have hzj := hz0 j
  change u j - c * v j = 0 at hzj
  change u j = c * v j
  linarith

lemma exists_fpdim (R : FusionRing ι) :
    ∃ d : ι → ℝ, (∀ i, 0 < d i) ∧ d R.one = 1 ∧
      ∀ u v : ι, ∑ w : ι, (R.N u v w : ℝ) * d w = d u * d v := by
  haveI : Nonempty ι := ⟨R.one⟩
  let Lmat : ι → Matrix ι ι ℝ := fun x u w => (R.N x u w : ℝ)
  let Rmat : ι → Matrix ι ι ℝ := fun y u w => (R.N u y w : ℝ)
  let T : Matrix ι ι ℝ := ∑ x : ι, Lmat x
  have hT_pos : ∀ u w, 0 < T u w := by
    intro u w
    have hTeq : T u w = ∑ x : ι, (R.N x u w : ℝ) := by
      change (∑ x : ι, Lmat x) u w = _
      rw [Matrix.sum_apply]
    rw [hTeq]
    have hnat := sum_N_left_pos R u w
    exact_mod_cast hnat
  have hcomm : ∀ y : ι, T * Rmat y = Rmat y * T := by
    intro y
    ext u w
    have hLR : ∀ x : ι, (Lmat x * Rmat y) u w = (Rmat y * Lmat x) u w := by
      intro x
      rw [Matrix.mul_apply, Matrix.mul_apply]
      simp only [Lmat, Rmat]
      have ha := R.assoc x u y w
      exact_mod_cast ha
    rw [Finset.sum_mul, Finset.mul_sum]
    simp only [Matrix.sum_apply, hLR]
  obtain ⟨lam, v, _, hv_pos, hTv, huniq⟩ := exists_pos_eigenvector_unique T hT_pos
  let d : ι → ℝ := (v R.one)⁻¹ • v
  have hd_pos : ∀ i, 0 < d i := fun i => mul_pos (inv_pos.mpr (hv_pos R.one)) (hv_pos i)
  have hd_one : d R.one = 1 := inv_mul_cancel₀ (ne_of_gt (hv_pos R.one))
  have hTd : T *ᵥ d = lam • d := by
    change T *ᵥ ((v R.one)⁻¹ • v) = lam • ((v R.one)⁻¹ • v)
    rw [Matrix.mulVec_smul, hTv, smul_comm]
  refine ⟨d, hd_pos, hd_one, ?_⟩
  intro u y
  have hTeig : T *ᵥ (Rmat y *ᵥ d) = lam • (Rmat y *ᵥ d) := by
    rw [Matrix.mulVec_mulVec, hcomm y, ← Matrix.mulVec_mulVec, hTd, Matrix.mulVec_smul]
  obtain ⟨c0, hc0⟩ := huniq (Rmat y *ᵥ d) hTeig
  have hc : ∃ c : ℝ, Rmat y *ᵥ d = c • d := by
    refine ⟨c0 * v R.one, ?_⟩
    rw [hc0]
    ext i
    simp only [d, Pi.smul_apply, smul_eq_mul]
    field_simp [ne_of_gt (hv_pos R.one)]
  obtain ⟨c, hc⟩ := hc
  have hc_eq : c = d y := by
    have h1 := congr_fun hc R.one
    simp only [Pi.smul_apply, smul_eq_mul, hd_one, mul_one] at h1
    have h2 : (Rmat y *ᵥ d) R.one = d y := by
      simp only [Matrix.mulVec, dotProduct, Rmat]
      rw [Finset.sum_eq_single y]
      · rw [R.one_mul]; simp
      · intro w _ hw
        rw [R.one_mul]
        have hw' : y ≠ w := Ne.symm hw
        simp [hw']
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    linarith
  have hu := congr_fun hc u
  simp only [Matrix.mulVec, dotProduct, Rmat, Pi.smul_apply, smul_eq_mul, hc_eq] at hu
  linarith

end PerronFrobenius

section BlockRank

lemma rank_blockDiagonal' {κ : Type} [Fintype κ] [DecidableEq κ]
    {m n : κ → Type} [∀ k, Fintype (m k)] [∀ k, Fintype (n k)]
    (A : ∀ k, Matrix (m k) (n k) ℂ) :
    (Matrix.blockDiagonal' A).rank = ∑ k : κ, (A k).rank := by
  let eM : ((Σ k, m k) → ℂ) ≃ₗ[ℂ] (∀ k, m k → ℂ) :=
    { toFun := fun f k x => f ⟨k, x⟩
      invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hrange : LinearMap.range (eM.toLinearMap.comp (Matrix.blockDiagonal' A).mulVecLin) =
      Submodule.pi Set.univ (fun k => LinearMap.range (A k).mulVecLin) := by
    ext w
    simp only [LinearMap.mem_range, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Submodule.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨v, rfl⟩ k
      refine ⟨fun y => v ⟨k, y⟩, ?_⟩
      ext x
      simp only [eM, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single k]
      · simp [Matrix.blockDiagonal'_apply]
      · intro k' _ hk'
        apply Finset.sum_eq_zero
        intro y _
        have hne : k ≠ k' := Ne.symm hk'
        simp [Matrix.blockDiagonal'_apply, hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro hw
      choose u hu using hw
      refine ⟨fun p => u p.1 p.2, ?_⟩
      ext k x
      simp only [eM, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
      rw [Finset.sum_eq_single k]
      · simp only [Matrix.blockDiagonal'_apply, ↓reduceDIte]
        have h := congr_fun (hu k) x
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] using h
      · intro k' _ hk'
        apply Finset.sum_eq_zero
        intro y _
        have hne : k ≠ k' := Ne.symm hk'
        simp [Matrix.blockDiagonal'_apply, hne]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  let ePi : Submodule.pi Set.univ (fun k => LinearMap.range (A k).mulVecLin) ≃ₗ[ℂ]
      (∀ k, LinearMap.range (A k).mulVecLin) :=
    { toFun := fun w k => ⟨w.1 k, w.2 k trivial⟩
      invFun := fun f => ⟨fun k => (f k).1, fun k _ => (f k).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h1 : (Matrix.blockDiagonal' A).rank =
      Module.finrank ℂ (LinearMap.range (eM.toLinearMap.comp (Matrix.blockDiagonal' A).mulVecLin)) := by
    unfold Matrix.rank
    rw [LinearMap.range_comp]
    exact LinearEquiv.finrank_eq
      (eM.submoduleMap (LinearMap.range (Matrix.blockDiagonal' A).mulVecLin))
  rw [h1, hrange, LinearEquiv.finrank_eq ePi, Module.finrank_pi_fintype]
  rfl

lemma exists_two_sided_inv_of_rank_eq {m n : Type} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℂ)
    (hcard : Fintype.card n = Fintype.card m) (hrank : A.rank = Fintype.card m) :
    ∃ G : Matrix n m ℂ, A * G = 1 ∧ G * A = 1 := by
  have hfin_n : Module.finrank ℂ (n → ℂ) = Fintype.card n := Module.finrank_pi ℂ
  have hfin_m : Module.finrank ℂ (m → ℂ) = Fintype.card m := Module.finrank_pi ℂ
  have hsurj : Function.Surjective A.toLin' := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    rw [hfin_m]
    exact hrank
  have hinj : Function.Injective A.toLin' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [hfin_n, hfin_m, hcard])).mpr hsurj
  let e : (n → ℂ) ≃ₗ[ℂ] (m → ℂ) := LinearEquiv.ofBijective A.toLin' ⟨hinj, hsurj⟩
  let G : Matrix n m ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  refine ⟨G, ?_, ?_⟩
  · have hcomp : A.toLin'.comp e.symm.toLinearMap = LinearMap.id :=
      LinearMap.ext fun v => e.apply_symm_apply v
    calc A * G = LinearMap.toMatrix' A.toLin' * LinearMap.toMatrix' e.symm.toLinearMap := by
          rw [LinearMap.toMatrix'_toLin']
      _ = LinearMap.toMatrix' (A.toLin'.comp e.symm.toLinearMap) :=
          (LinearMap.toMatrix'_comp _ _).symm
      _ = LinearMap.toMatrix' (LinearMap.id : (m → ℂ) →ₗ[ℂ] (m → ℂ)) := by rw [hcomp]
      _ = 1 := LinearMap.toMatrix'_id
  · have hcomp : e.symm.toLinearMap.comp A.toLin' = LinearMap.id :=
      LinearMap.ext fun v => e.symm_apply_apply v
    calc G * A = LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' A.toLin' := by
          rw [LinearMap.toMatrix'_toLin']
      _ = LinearMap.toMatrix' (e.symm.toLinearMap.comp A.toLin') :=
          (LinearMap.toMatrix'_comp _ _).symm
      _ = LinearMap.toMatrix' (LinearMap.id : (n → ℂ) →ₗ[ℂ] (n → ℂ)) := by rw [hcomp]
      _ = 1 := LinearMap.toMatrix'_id

end BlockRank

section MainProof

variable {ι : Type} [Fintype ι] [DecidableEq ι] (R : FusionRing ι)
  (F : FSymbols R ℂ)

def Mmat (i u w : ι) : Matrix (Fin (R.N (R.dual i) w u)) (Fin (R.N i u w)) ℂ :=
  fun β α =>
    F (R.dual i) i u u ⟨w, (α, β)⟩
      ⟨R.one, (⟨0, by rw [N_dual_self_one]; omega⟩, ⟨0, by rw [R.one_mul]; simp⟩)⟩

lemma Mmat_rank_le (i u w : ι) : (Mmat R F i u w).rank ≤ R.N i u w := by
  simpa using Matrix.rank_le_card_width (Mmat R F i u w)

lemma Mmat_rank_one (hU : IsUnitNormalized F) (i w : ι) :
    (Mmat R F i R.one w).rank = R.N i R.one w := by
  by_cases hwi : i = w
  · subst hwi
    have h1 : R.N i R.one i = 1 := by rw [R.mul_one]; simp
    have h2 : R.N (R.dual i) i R.one = 1 := N_dual_self_one R i
    have hentry : Mmat R F i R.one i ⟨0, by omega⟩ ⟨0, by omega⟩ = 1 := by
      unfold Mmat
      rw [hU.2.2 (R.dual i) i R.one]
      simp
    have hne : Mmat R F i R.one i ≠ 0 := by
      intro h0
      have h00 : Mmat R F i R.one i ⟨0, by omega⟩ ⟨0, by omega⟩ = 0 := by rw [h0]; rfl
      rw [hentry] at h00
      exact one_ne_zero h00
    have hpos : 0 < (Mmat R F i R.one i).rank := by
      by_contra hle0
      have hr0 : (Mmat R F i R.one i).rank = 0 := by omega
      apply hne
      ext β α
      have hsub : LinearMap.range (Mmat R F i R.one i).mulVecLin = ⊥ :=
        Submodule.finrank_eq_zero.mp hr0
      have hmem : (Mmat R F i R.one i).mulVecLin (Pi.single α 1) ∈ (⊥ : Submodule ℂ _) := by
        rw [← hsub]; exact LinearMap.mem_range_self _ _
      rw [Submodule.mem_bot] at hmem
      have hβ := congr_fun hmem β
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using hβ
    have hle := Mmat_rank_le R F i R.one i
    omega
  · have h0 : R.N i R.one w = 0 := by rw [R.mul_one]; simp [hwi]
    have hle := Mmat_rank_le R F i R.one w
    omega

lemma block_factorization (hU : IsUnitNormalized F) (hP : Pentagon F) (i u v s : ι) :
    let BIdx := (w : ι) × Fin (R.N u v w)
    let CIdx := (n : ι) × Fin (R.N n v s)
    let IdxB := (b : BIdx) × Fin (R.N (R.dual i) s b.1)
    let IdxA := (b : BIdx) × Fin (R.N i b.1 s)
    let IdxD := (c : CIdx) × Fin (R.N (R.dual i) c.1 u)
    let IdxC := (c : CIdx) × Fin (R.N i u c.1)
    let calM : Matrix IdxB IdxA ℂ := Matrix.blockDiagonal' (fun b : BIdx => Mmat R F i b.1 s)
    let T2 : Matrix IdxD IdxC ℂ := Matrix.blockDiagonal' (fun c : CIdx => Mmat R F i u c.1)
    let T1 : Matrix IdxC IdxA ℂ := fun ⟨⟨n, σ⟩, ρ1⟩ ⟨⟨q, ν1⟩, ν2⟩ =>
      F i u v s ⟨q, (ν1, ν2)⟩ ⟨n, (ρ1, σ)⟩
    let T3 : Matrix IdxB IdxD ℂ := fun ⟨⟨w, μ3⟩, ν3⟩ ⟨⟨n, σ⟩, ρ2⟩ =>
      F (R.dual i) n v w ⟨s, (σ, ν3)⟩ ⟨u, (ρ2, μ3)⟩
    calM = T3 * T2 * T1 := by
  intro BIdx CIdx IdxB IdxA IdxD IdxC calM T2 T1 T3
  ext ⟨⟨w, μ3⟩, ν3⟩ ⟨⟨q, ν1⟩, ν2⟩
  have hμ1 : 0 < R.N (R.dual i) i R.one := by rw [N_dual_self_one]; omega
  have hμ2 : 0 < R.N R.one u u := by rw [R.one_mul]; simp
  have hpent := hP (R.dual i) i u v w R.one u q s ⟨0, hμ1⟩ ⟨0, hμ2⟩ μ3 ν1 ν2 ν3
  -- Evaluate LHS of hpent to calM entry
  have hlhs : ∑ γ : Fin (R.N R.one q w),
      F (R.dual i) i q w ⟨s, (ν2, ν3)⟩ ⟨R.one, (⟨0, hμ1⟩, γ)⟩ *
        F R.one u v w ⟨q, (ν1, γ)⟩ ⟨u, (⟨0, hμ2⟩, μ3)⟩ =
      calM ⟨⟨w, μ3⟩, ν3⟩ ⟨⟨q, ν1⟩, ν2⟩ := by
    by_cases hqw : q = w
    · subst hqw
      have h1qq : R.N R.one q q = 1 := by rw [R.one_mul]; simp
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (R.N R.one q q))]
      · rw [hU.1 u v q ⟨u, (⟨0, hμ2⟩, μ3)⟩ ⟨q, (ν1, ⟨0, by omega⟩)⟩]
        simp only [true_and, calM, Matrix.blockDiagonal'_apply]
        by_cases hν : ν1 = μ3
        · subst hν
          simp [Mmat]
        · have hne : (ν1 : ℕ) ≠ (μ3 : ℕ) := fun h => hν (Fin.ext h)
          have hpair : (⟨q, μ3⟩ : BIdx) ≠ ⟨q, ν1⟩ := by
            intro heq
            have h2 := Sigma.mk.inj_iff.mp heq
            have h3 : μ3 = ν1 := eq_of_heq h2.2
            exact hν h3.symm
          simp [hne, hpair]
      · intro γ _ hγ
        exfalso
        apply hγ
        ext
        have := γ.2
        omega
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have h0 : R.N R.one q w = 0 := by rw [R.one_mul]; simp [hqw]
      have hemp : IsEmpty (Fin (R.N R.one q w)) := by rw [h0]; infer_instance
      have hpair : (⟨w, μ3⟩ : BIdx) ≠ ⟨q, ν1⟩ := fun heq => hqw (congr_arg Sigma.fst heq).symm
      simp [calM, Matrix.blockDiagonal'_apply, hpair]
  -- Evaluate (T3 * T2 * T1) entry to RHS of hpent
  have hrhs : (T3 * T2 * T1) ⟨⟨w, μ3⟩, ν3⟩ ⟨⟨q, ν1⟩, ν2⟩ =
      ∑ n : ι, ∑ ρ1 : Fin (R.N i u n), ∑ ρ2 : Fin (R.N (R.dual i) n u),
        ∑ σ : Fin (R.N n v s),
          F i u v s ⟨q, (ν1, ν2)⟩ ⟨n, (ρ1, σ)⟩ *
            F (R.dual i) n v w ⟨s, (σ, ν3)⟩ ⟨u, (ρ2, μ3)⟩ *
            F (R.dual i) i u u ⟨n, (ρ1, ρ2)⟩ ⟨R.one, (⟨0, hμ1⟩, ⟨0, hμ2⟩)⟩ := by
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    change ∑ p : (c : CIdx) × Fin (R.N i u c.1),
        ∑ p' : (d : CIdx) × Fin (R.N (R.dual i) d.1 u),
          T3 ⟨⟨w, μ3⟩, ν3⟩ p' * T2 p' p * T1 p ⟨⟨q, ν1⟩, ν2⟩ = _
    simp only [Fintype.sum_sigma]
    have hcollapse : ∀ (c : CIdx) (ρ1 : Fin (R.N i u c.1)),
        ∑ d : CIdx, ∑ ρ2 : Fin (R.N (R.dual i) d.1 u),
          T3 ⟨⟨w, μ3⟩, ν3⟩ ⟨d, ρ2⟩ * T2 ⟨d, ρ2⟩ ⟨c, ρ1⟩ * T1 ⟨c, ρ1⟩ ⟨⟨q, ν1⟩, ν2⟩ =
        ∑ ρ2 : Fin (R.N (R.dual i) c.1 u),
          F i u v s ⟨q, (ν1, ν2)⟩ ⟨c.1, (ρ1, c.2)⟩ *
            F (R.dual i) c.1 v w ⟨s, (c.2, ν3)⟩ ⟨u, (ρ2, μ3)⟩ *
            F (R.dual i) i u u ⟨c.1, (ρ1, ρ2)⟩ ⟨R.one, (⟨0, hμ1⟩, ⟨0, hμ2⟩)⟩ := by
      intro ⟨n, σ⟩ ρ1
      rw [Finset.sum_eq_single (⟨n, σ⟩ : CIdx)]
      · refine Finset.sum_congr rfl fun ρ2 _ => ?_
        simp only [T3, T2, T1, Matrix.blockDiagonal'_apply, ↓reduceDIte, Mmat, cast_eq]
        ring
      · intro d _ hd
        apply Finset.sum_eq_zero
        intro ρ2 _
        simp [T2, Matrix.blockDiagonal'_apply, hd]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    calc ∑ c : CIdx, ∑ ρ1 : Fin (R.N i u c.1),
            ∑ d : CIdx, ∑ ρ2 : Fin (R.N (R.dual i) d.1 u),
              T3 ⟨⟨w, μ3⟩, ν3⟩ ⟨d, ρ2⟩ * T2 ⟨d, ρ2⟩ ⟨c, ρ1⟩ * T1 ⟨c, ρ1⟩ ⟨⟨q, ν1⟩, ν2⟩
        = ∑ c : CIdx, ∑ ρ1 : Fin (R.N i u c.1), ∑ ρ2 : Fin (R.N (R.dual i) c.1 u),
            F i u v s ⟨q, (ν1, ν2)⟩ ⟨c.1, (ρ1, c.2)⟩ *
              F (R.dual i) c.1 v w ⟨s, (c.2, ν3)⟩ ⟨u, (ρ2, μ3)⟩ *
              F (R.dual i) i u u ⟨c.1, (ρ1, ρ2)⟩ ⟨R.one, (⟨0, hμ1⟩, ⟨0, hμ2⟩)⟩ := by
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun ρ1 _ => hcollapse c ρ1
      _ = ∑ n : ι, ∑ σ : Fin (R.N n v s), ∑ ρ1 : Fin (R.N i u n),
            ∑ ρ2 : Fin (R.N (R.dual i) n u),
              F i u v s ⟨q, (ν1, ν2)⟩ ⟨n, (ρ1, σ)⟩ *
                F (R.dual i) n v w ⟨s, (σ, ν3)⟩ ⟨u, (ρ2, μ3)⟩ *
                F (R.dual i) i u u ⟨n, (ρ1, ρ2)⟩ ⟨R.one, (⟨0, hμ1⟩, ⟨0, hμ2⟩)⟩ := by
          rw [Fintype.sum_sigma]
      _ = ∑ n : ι, ∑ ρ1 : Fin (R.N i u n), ∑ ρ2 : Fin (R.N (R.dual i) n u),
            ∑ σ : Fin (R.N n v s),
              F i u v s ⟨q, (ν1, ν2)⟩ ⟨n, (ρ1, σ)⟩ *
                F (R.dual i) n v w ⟨s, (σ, ν3)⟩ ⟨u, (ρ2, μ3)⟩ *
                F (R.dual i) i u u ⟨n, (ρ1, ρ2)⟩ ⟨R.one, (⟨0, hμ1⟩, ⟨0, hμ2⟩)⟩ := by
          refine Finset.sum_congr rfl fun n _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ1 _ => ?_
          rw [Finset.sum_comm]
  rw [← hlhs, hpent, ← hrhs]

lemma rank_ineq (hU : IsUnitNormalized F) (hP : Pentagon F) (i u v s : ι) :
    ∑ w : ι, R.N u v w * (Mmat R F i w s).rank ≤
      ∑ n : ι, (Mmat R F i u n).rank * R.N n v s := by
  have hfac := block_factorization R F hU hP i u v s
  dsimp only at hfac
  set BIdx := (w : ι) × Fin (R.N u v w)
  set CIdx := (n : ι) × Fin (R.N n v s)
  set calM := Matrix.blockDiagonal' (fun b : BIdx => Mmat R F i b.1 s)
  set T2 := Matrix.blockDiagonal' (fun c : CIdx => Mmat R F i u c.1)
  have hle : calM.rank ≤ T2.rank := by
    rw [show calM = _ from hfac]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have hcalM : calM.rank = ∑ w : ι, R.N u v w * (Mmat R F i w s).rank := by
    rw [rank_blockDiagonal', Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    trans (∑ _ : Fin (R.N u v w), (Mmat R F i w s).rank)
    · exact Finset.sum_congr rfl fun _ _ => rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hT2 : T2.rank = ∑ n : ι, (Mmat R F i u n).rank * R.N n v s := by
    rw [rank_blockDiagonal', Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun n _ => ?_
    trans (∑ _ : Fin (R.N n v s), (Mmat R F i u n).rank)
    · exact Finset.sum_congr rfl fun _ _ => rfl
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
  rw [hcalM, hT2] at hle
  exact hle

lemma Mmat_full_rank (hU : IsUnitNormalized F) (hP : Pentagon F) (i u s : ι) :
    (Mmat R F i u s).rank = R.N i u s := by
  obtain ⟨d, hd_pos, hd_one, hd_mul⟩ := exists_fpdim R
  let S : ι → ℝ := fun u => ∑ s : ι, ((Mmat R F i u s).rank : ℝ) * d s
  let ρ : ι → ℝ := fun u => S u / (d i * d u)
  have hS_le : ∀ u : ι, S u ≤ d i * d u := by
    intro u
    calc S u = ∑ s : ι, ((Mmat R F i u s).rank : ℝ) * d s := rfl
      _ ≤ ∑ s : ι, (R.N i u s : ℝ) * d s := by
          refine Finset.sum_le_sum fun s _ => ?_
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Mmat_rank_le R F i u s))
            (le_of_lt (hd_pos s))
      _ = d i * d u := hd_mul i u
  have hρ_le : ∀ u : ι, ρ u ≤ 1 := by
    intro u
    exact (div_le_one (mul_pos (hd_pos i) (hd_pos u))).mpr (hS_le u)
  have hρ_one : ρ R.one = 1 := by
    have hS1 : S R.one = d i := by
      simp only [S, Mmat_rank_one R F hU]
      rw [hd_mul i R.one, hd_one, mul_one]
    simp only [ρ, hS1, hd_one, mul_one]
    exact div_self (ne_of_gt (hd_pos i))
  have hS_ineq : ∀ u v : ι, ∑ w : ι, (R.N u v w : ℝ) * S w ≤ S u * d v := by
    intro u v
    calc ∑ w : ι, (R.N u v w : ℝ) * S w
        = ∑ w : ι, ∑ s : ι, (R.N u v w : ℝ) * (((Mmat R F i w s).rank : ℝ) * d s) := by
            refine Finset.sum_congr rfl fun w _ => by rw [Finset.mul_sum]
      _ = ∑ s : ι, (∑ w : ι, (R.N u v w : ℝ) * ((Mmat R F i w s).rank : ℝ)) * d s := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun w _ => by ring
      _ ≤ ∑ s : ι, (∑ n : ι, ((Mmat R F i u n).rank : ℝ) * (R.N n v s : ℝ)) * d s := by
            refine Finset.sum_le_sum fun s _ => ?_
            have hnat := rank_ineq R F hU hP i u v s
            have hreal : ∑ w : ι, (R.N u v w : ℝ) * ((Mmat R F i w s).rank : ℝ) ≤
                ∑ n : ι, ((Mmat R F i u n).rank : ℝ) * (R.N n v s : ℝ) := by
              exact_mod_cast hnat
            exact mul_le_mul_of_nonneg_right hreal (le_of_lt (hd_pos s))
      _ = ∑ n : ι, ((Mmat R F i u n).rank : ℝ) * (∑ s : ι, (R.N n v s : ℝ) * d s) := by
            have h1 : ∀ s : ι,
                (∑ n : ι, ((Mmat R F i u n).rank : ℝ) * (R.N n v s : ℝ)) * d s =
                ∑ n : ι, ((Mmat R F i u n).rank : ℝ) * ((R.N n v s : ℝ) * d s) := by
              intro s
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun n _ => by ring
            simp_rw [h1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => by rw [← Finset.mul_sum]
      _ = ∑ n : ι, ((Mmat R F i u n).rank : ℝ) * (d n * d v) := by
            refine Finset.sum_congr rfl fun n _ => by rw [hd_mul n v]
      _ = S u * d v := by
            simp only [S, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ => by ring
  haveI : Nonempty ι := ⟨R.one⟩
  obtain ⟨u0, _, hu0_min⟩ := Finset.exists_min_image Finset.univ ρ Finset.univ_nonempty
  have hρ_u0 : ρ u0 = 1 := by
    have hineq := hS_ineq u0 (R.dual u0)
    have hS_eq : ∀ w : ι, S w = ρ w * (d i * d w) := by
      intro w
      simp only [ρ]
      rw [div_mul_cancel₀ _ (ne_of_gt (mul_pos (hd_pos i) (hd_pos w)))]
    have hsum_diff :
        ∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * (d i * d w) * (ρ w - ρ u0) ≤ 0 := by
      have hexp :
          ∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * (d i * d w) * (ρ w - ρ u0) =
          (∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * S w) - S u0 * d (R.dual u0) := by
        have h1 : ∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * (d i * d w) * (ρ w - ρ u0) =
            (∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * (ρ w * (d i * d w))) -
            ρ u0 * d i * (∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * d w) := by
          rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun w _ => by ring
        rw [h1, hd_mul u0 (R.dual u0)]
        have h2 : ∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * (ρ w * (d i * d w)) =
            ∑ w : ι, (R.N u0 (R.dual u0) w : ℝ) * S w := by
          refine Finset.sum_congr rfl fun w _ => by rw [hS_eq w]
        rw [h2]
        have h3 : ρ u0 * d i * (d u0 * d (R.dual u0)) = S u0 * d (R.dual u0) := by
          rw [hS_eq u0]; ring
        rw [h3]
      linarith
    have hnonneg : ∀ w ∈ (Finset.univ : Finset ι),
        0 ≤ (R.N u0 (R.dual u0) w : ℝ) * (d i * d w) * (ρ w - ρ u0) := by
      intro w _
      have hw : ρ u0 ≤ ρ w := hu0_min w (Finset.mem_univ w)
      exact mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (le_of_lt (mul_pos (hd_pos i) (hd_pos w))))
        (sub_nonneg.mpr hw)
    have hterm1 : (R.N u0 (R.dual u0) R.one : ℝ) * (d i * d R.one) * (ρ R.one - ρ u0) ≤ 0 :=
      le_trans (Finset.single_le_sum hnonneg (Finset.mem_univ R.one)) hsum_diff
    rw [N_self_dual_one R u0, Nat.cast_one, one_mul, hd_one, mul_one, hρ_one] at hterm1
    have h1le : 1 - ρ u0 ≤ 0 := nonpos_of_mul_nonpos_right hterm1 (hd_pos i)
    linarith [hρ_le u0]
  have hρ_u : ρ u = 1 := le_antisymm (hρ_le u) (hρ_u0 ▸ hu0_min u (Finset.mem_univ u))
  have hSu : S u = d i * d u := by
    have h := hρ_u
    simp only [ρ] at h
    exact (div_eq_one_iff_eq (ne_of_gt (mul_pos (hd_pos i) (hd_pos u)))).mp h
  have hdiff0 : ∑ t : ι, ((R.N i u t : ℝ) - ((Mmat R F i u t).rank : ℝ)) * d t = 0 := by
    have h1 : ∑ t : ι, ((R.N i u t : ℝ) - ((Mmat R F i u t).rank : ℝ)) * d t =
        (∑ t : ι, (R.N i u t : ℝ) * d t) - S u := by
      simp only [S, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ => by ring
    rw [h1, hd_mul i u, hSu, sub_self]
  have hterm_s : ((R.N i u s : ℝ) - ((Mmat R F i u s).rank : ℝ)) * d s = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
      mul_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr (Mmat_rank_le R F i u t)))
        (le_of_lt (hd_pos t))).mp hdiff0 s (Finset.mem_univ s)
  have hsub0 : (R.N i u s : ℝ) - ((Mmat R F i u s).rank : ℝ) = 0 :=
    (mul_eq_zero.mp hterm_s).resolve_right (ne_of_gt (hd_pos s))
  have heq_real : ((Mmat R F i u s).rank : ℝ) = (R.N i u s : ℝ) := by linarith
  exact_mod_cast heq_real

end MainProof

end OMA_mo453111

/-- Core open step: every F-block of a unit-normalized pentagon solution has a two-sided
inverse. This is the open MathOverflow question 453111 itself. -/
theorem OMA.F_block_invertible (ι : Type) [Fintype ι] [DecidableEq ι] (R : FusionRing ι)
    (F : FSymbols R ℂ) (hU : IsUnitNormalized F) (hP : Pentagon F) (i j k l : ι) :
    ∃ G : Matrix (LeftTree R i j k l) (RightTree R i j k l) ℂ,
      F i j k l * G = 1 ∧ G * F i j k l = 1 := by
  have hfac := OMA_mo453111.block_factorization R F hU hP i j k l
  dsimp only at hfac
  set BIdx := (w : ι) × Fin (R.N j k w)
  set CIdx := (n : ι) × Fin (R.N n k l)
  set IdxA := (b : BIdx) × Fin (R.N i b.1 l)
  set IdxC := (c : CIdx) × Fin (R.N i j c.1)
  set calM := Matrix.blockDiagonal' (fun b : BIdx => OMA_mo453111.Mmat R F i b.1 l)
  set T1 : Matrix IdxC IdxA ℂ := fun ⟨⟨n, σ⟩, ρ1⟩ ⟨⟨q, ν1⟩, ν2⟩ =>
    F i j k l ⟨q, (ν1, ν2)⟩ ⟨n, (ρ1, σ)⟩
  have hcalM_rank : calM.rank = Fintype.card (RightTree R i j k l) := by
    rw [OMA_mo453111.rank_blockDiagonal', Fintype.sum_sigma]
    have h1 : ∀ w : ι, ∑ _ : Fin (R.N j k w), (OMA_mo453111.Mmat R F i w l).rank =
        R.N j k w * R.N i w l := by
      intro w
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
        OMA_mo453111.Mmat_full_rank R F hU hP i w l]
    simp_rw [h1]
    simp only [RightTree, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
  have hle_T1 : calM.rank ≤ T1.rank := by
    rw [show calM = _ from hfac]
    exact Matrix.rank_mul_le_right _ _
  let eL : IdxC ≃ LeftTree R i j k l :=
    { toFun := fun ⟨⟨n, σ⟩, ρ1⟩ => ⟨n, (ρ1, σ)⟩
      invFun := fun ⟨n, (ρ1, σ)⟩ => ⟨⟨n, σ⟩, ρ1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eR : IdxA ≃ RightTree R i j k l :=
    { toFun := fun ⟨⟨q, ν1⟩, ν2⟩ => ⟨q, (ν1, ν2)⟩
      invFun := fun ⟨q, (ν1, ν2)⟩ => ⟨⟨q, ν1⟩, ν2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hT1_sub : T1 = (F i j k l)ᵀ.submatrix eL eR := by
    ext ⟨⟨n, σ⟩, ρ1⟩ ⟨⟨q, ν1⟩, ν2⟩
    rfl
  have hT1_rank : T1.rank = (F i j k l).rank := by
    rw [hT1_sub, Matrix.rank_submatrix _ eL eR, Matrix.rank_transpose]
  have hF_rank_ge : Fintype.card (RightTree R i j k l) ≤ (F i j k l).rank := by
    rw [← hcalM_rank, ← hT1_rank]
    exact hle_T1
  have hF_rank_le : (F i j k l).rank ≤ Fintype.card (RightTree R i j k l) :=
    Matrix.rank_le_card_height (F i j k l)
  have hF_rank : (F i j k l).rank = Fintype.card (RightTree R i j k l) :=
    le_antisymm hF_rank_le hF_rank_ge
  have hcard : Fintype.card (LeftTree R i j k l) = Fintype.card (RightTree R i j k l) := by
    simp only [LeftTree, RightTree, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact R.assoc i j k l
  exact OMA_mo453111.exists_two_sided_inv_of_rank_eq (F i j k l) hcard hF_rank

theorem OMA.solution : type_of% @OMA.S_mo_453111.main := by
  intro ι _ _ R F hU hP i j k l
  exact OMA.F_block_invertible ι R F hU hP i j k l
