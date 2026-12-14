import OMAStatements.S_mo_206289

/- Crux. For every finite type I, finite dimensional complex normed space E,
   topological space T, point s : T, and family f : T → I → Module.Dual ℂ E
   such that (t, x) ↦ f t i x is continuous for every i, assume that on a
   neighborhood of s, for every subset B of I the rows of f t indexed by B
   are independent exactly when the rows of f s indexed by B are independent.
   Then for every real ε > 0 there is a neighborhood of s on which, for every
   t, there are continuous maps F and G from the homogeneous complements of
   f s and f t respectively into E, such that for all i and all x in the
   complement of f s, ‖f t i (F x) - f s i x‖ ≤ ε * ‖f s i x‖, and for all
   i and all y in the complement of f t, ‖f s i (G y) - f t i y‖ ≤ ε * ‖f t i y‖.
   This gives local transport on the affine slice by including the infinity row.
-/

open scoped BigOperators Matrix
open Set Filter Topology

namespace OMA.S_mo_206289

private theorem weighted_independent_rows {I V : Type*} [AddCommGroup V] [Module ℂ V]
    (v : I → V) (w : I → ℝ) (S : Finset I) :
    ∃ B : Finset I, B ⊆ S ∧ LinearIndepOn ℂ v (B : Set I) ∧
      ∀ i ∈ S, v i ∈ Submodule.span ℂ (v '' {j ∈ (B : Set I) | w j ≤ w i}) := by
  classical
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hS : S.Nonempty
    · obtain ⟨a, ha, hamax⟩ := S.exists_max_image w hS
      have hlt : (S.erase a).card < n := hcard ▸ Finset.card_erase_lt_of_mem ha
      obtain ⟨B, hB, hind, hspan⟩ := ih _ hlt (S.erase a) rfl
      have hBS : B ⊆ S := hB.trans (Finset.erase_subset _ _)
      have haB : a ∉ (B : Set I) := fun h => (Finset.mem_erase.mp (hB h)).1 rfl
      have hmaxB : ∀ j ∈ (B : Set I), w j ≤ w a := fun j hj => hamax j (hBS hj)
      by_cases hmem : v a ∈ Submodule.span ℂ (v '' (B : Set I))
      · refine ⟨B, hBS, hind, fun i hi => ?_⟩
        by_cases hia : i = a
        · subst i
          apply Submodule.span_mono (Set.image_mono ?_) hmem
          intro j hj
          exact ⟨hj, hmaxB j hj⟩
        · exact hspan _ (Finset.mem_erase.mpr ⟨hia, hi⟩)
      · refine ⟨insert a B, Finset.insert_subset ha hBS, ?_, fun i hi => ?_⟩
        · rw [Finset.coe_insert, linearIndepOn_insert haB]
          exact ⟨hind, hmem⟩
        · by_cases hia : i = a
          · subst i
            exact Submodule.subset_span ⟨a, ⟨Finset.mem_insert_self _ _, le_rfl⟩, rfl⟩
          · apply Submodule.span_mono (Set.image_mono ?_)
              (hspan _ (Finset.mem_erase.mpr ⟨hia, hi⟩))
            intro j hj
            exact ⟨Finset.mem_insert_of_mem hj.1, hj.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
      simp

private theorem rows_independent_iff_surjective {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℂ E] (f : I → Module.Dual ℂ E) :
    LinearIndependent ℂ f ↔ Function.Surjective (fun x i => f i x) := by
  classical
  let A : E →ₗ[ℂ] (I → ℂ) := LinearMap.pi f
  let b := (Pi.basisFun ℂ I).dualBasis
  have hb (i : I) : A.dualMap (b i) = f i := by
    ext x
    change ((Pi.basisFun ℂ I).dualBasis i) (A x) = f i x
    rw [Module.Basis.dualBasis_apply, Pi.basisFun_repr]
    rfl
  have hcomb : (Fintype.linearCombination ℂ f : (I → ℂ) →ₗ[ℂ] _) =
      A.dualMap.comp b.equivFun.symm.toLinearMap := by
    apply LinearMap.ext
    intro c
    change (∑ i, c i • f i) = A.dualMap (b.equivFun.symm c)
    rw [Module.Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, hb]
  rw [linearIndependent_iff_injective_fintypeLinearCombination, hcomb]
  change Function.Injective (A.dualMap ∘ b.equivFun.symm) ↔ Function.Surjective A
  rw [← LinearMap.dualMap_injective_iff]
  constructor
  · intro hinj x y hxy
    obtain ⟨u, rfl⟩ := b.equivFun.symm.surjective x
    obtain ⟨v, rfl⟩ := b.equivFun.symm.surjective y
    exact congrArg b.equivFun.symm (hinj hxy)
  · exact fun hinj => hinj.comp b.equivFun.symm.injective

private theorem local_row_frame {I E T : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace T]
    (f : T → I → Module.Dual ℂ E) (s : T)
    (hc : ∀ i x, Continuous (fun t => f t i x))
    (hind : LinearIndependent ℂ (f s)) :
    ∃ R : T → (I → ℂ) →ₗ[ℂ] E,
      (∀ y, ContinuousAt (fun t => R t y) s) ∧
      ∀ᶠ t in 𝓝 s, ∀ y i, f t i (R t y) = y i := by
  classical
  have hsurj := (rows_independent_iff_surjective (f s)).mp hind
  choose v hv using fun j : I => hsurj (Pi.single j 1)
  let M : T → Matrix I I ℂ := fun t => Matrix.of fun i j => f t i (v j)
  have hMs : M s = 1 := by
    ext i j
    change f s i (v j) = (1 : Matrix I I ℂ) i j
    have hvji := congrFun (hv j) i
    simpa [Pi.single_apply, Matrix.one_apply, eq_comm] using hvji
  have hM : Continuous M := continuous_matrix fun i j => hc i (v j)
  have hdet : (M s).det ≠ 0 := by simp [hMs]
  have hdetInv : ContinuousAt (Ring.inverse : ℂ → ℂ) (M s).det := by
    rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
    exact continuousAt_inv₀ hdet
  have hInv : ContinuousAt (fun t => (M t)⁻¹) s :=
    (continuousAt_matrix_inv (M s) hdetInv).comp hM.continuousAt
  let R : T → (I → ℂ) →ₗ[ℂ] E := fun t =>
    (Fintype.linearCombination ℂ v).comp (Matrix.mulVecLin (M t)⁻¹)
  refine ⟨R, fun y => ?_, ?_⟩
  · simp only [R, LinearMap.comp_apply, Matrix.mulVecLin_apply, Fintype.linearCombination_apply]
    have hpol : Continuous (fun A : Matrix I I ℂ => ∑ j, (A *ᵥ y) j • v j) := by
      apply continuous_finset_sum
      intro j _
      apply Continuous.smul _ continuous_const
      change Continuous (fun A : Matrix I I ℂ => ∑ k, A j k * y k)
      exact continuous_finset_sum _ fun k _ =>
        (continuous_id.matrix_elem j k).mul continuous_const
    exact hpol.continuousAt.comp hInv
  · filter_upwards [hM.matrix_det.continuousAt.eventually_ne hdet] with t ht
    intro y i
    have hmul (z : I → ℂ) :
        f t i (Fintype.linearCombination ℂ v z) = (M t *ᵥ z) i := by
      simp [Fintype.linearCombination_apply, map_sum, Matrix.mulVec, dotProduct, M, mul_comm]
    simp only [R, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ht),
      Matrix.one_mulVec]

private theorem span_rows_agree {I E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : I → Module.Dual ℂ E) {S : Set I} {l : Module.Dual ℂ E} {x y : E}
    (hl : l ∈ Submodule.span ℂ (f '' S)) (h : ∀ j ∈ S, f j x = f j y) :
    l x = l y := by
  let L : Module.Dual ℂ E →ₗ[ℂ] ℂ := Module.Dual.eval ℂ E x - Module.Dual.eval ℂ E y
  have hL : Submodule.span ℂ (f '' S) ≤ LinearMap.ker L :=
    Submodule.span_le.mpr (by
      rintro _ ⟨j, hj, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h j hj)))
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hL hl))

private theorem glue_row_charts {I K X E : Type*} [Fintype K] [TopologicalSpace X]
    [NormalSpace X] [ParacompactSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
    (U : K → Set X) (hUo : ∀ k, IsOpen (U k)) (hU : ∀ x, ∃ k, x ∈ U k)
    (P : K → C(X, E)) (g : I → Module.Dual ℂ E) (r : X → I → ℂ) (ε : ℝ)
    (hP : ∀ k x, x ∈ U k → ∀ i, ‖g i (P k x) - r x i‖ ≤ ε * ‖r x i‖) :
    ∃ F : C(X, E), ∀ x i, ‖g i (F x) - r x i‖ ≤ ε * ‖r x i‖ := by
  classical
  obtain ⟨p, hp⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U hUo
    (fun x _ => Set.mem_iUnion.mpr (hU x))
  let F : C(X, E) := ⟨fun x => ∑ k, (p k x : ℂ) • P k x,
    continuous_finset_sum _ fun k _ => (Complex.continuous_ofReal.comp (p k).continuous).smul
      (P k).continuous⟩
  refine ⟨F, fun x i => ?_⟩
  have hsum : ∑ k, p k x = 1 := by
    simpa only [finsum_eq_sum_of_fintype] using p.sum_eq_one (Set.mem_univ x)
  have hsumC : ∑ k, (p k x : ℂ) = 1 := by exact_mod_cast hsum
  have heq : g i (F x) - r x i = ∑ k, (p k x : ℂ) * (g i (P k x) - r x i) := by
    simp only [F, ContinuousMap.coe_mk, map_sum, map_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hsumC, one_mul]
  rw [heq]
  calc
    _ ≤ ∑ k, ‖(p k x : ℂ) * (g i (P k x) - r x i)‖ := norm_sum_le _ _
    _ ≤ ∑ k, p k x * (ε * ‖r x i‖) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (p.nonneg k x)]
      by_cases hk : p k x = 0
      · simp [hk]
      · exact mul_le_mul_of_nonneg_left
          (hP k x (hp k (subset_tsupport _ hk)) i) (p.nonneg k x)
    _ = ε * ‖r x i‖ := by rw [← Finset.sum_mul, hsum, one_mul]

private theorem row_coefficient_zero {I E : Type*} [AddCommGroup E] [Module ℂ E]
    {B S : Set I} [DecidableEq B] (hSB : S ⊆ B)
    (f : I → Module.Dual ℂ E) {l : Module.Dual ℂ E}
    (hspan : l ∈ Submodule.span ℂ (f '' S))
    (R : (B → ℂ) →ₗ[ℂ] E) (hR : ∀ y (j : B), f j (R y) = y j)
    (j : B) (hj : (j : I) ∉ S) : l (R (Pi.single j 1)) = 0 := by
  rw [← map_zero l]
  apply span_rows_agree f hspan
  intro k hk
  let k' : B := ⟨k, hSB hk⟩
  have hne : j ≠ k' := fun he => hj (by
    rw [show (j : I) = k from congrArg Subtype.val he]
    exact hk)
  change f k' (R (Pi.single j 1)) = f k' 0
  rw [hR, map_zero]
  simp [Pi.single_apply, hne, Ne.symm hne]

private theorem row_chart_error {I E : Type*} [Fintype I] [AddCommGroup E] [Module ℂ E]
    {B : Set I} [Fintype B] [DecidableEq B] {S : Set I} (hSB : S ⊆ B)
    (f g : I → Module.Dual ℂ E) (Rf Rg : (B → ℂ) →ₗ[ℂ] E)
    (hf : ∀ y (j : B), f j (Rf y) = y j) (hg : ∀ y (j : B), g j (Rg y) = y j)
    (i : I) (hfs : f i ∈ Submodule.span ℂ (f '' S)) (hgs : g i ∈ Submodule.span ℂ (g '' S))
    (x : E) (δ : ℝ) (hδ : 0 ≤ δ)
    (hclose : ∀ j : B, ‖g i (Rg (Pi.single j 1)) - f i (Rf (Pi.single j 1))‖ ≤ δ)
    (hx : ∀ j ∈ S, ‖f j x‖ < 2 * ‖f i x‖) :
    ‖g i (Rg (fun j : B => f j x)) - f i x‖ ≤
      (2 * (Fintype.card I : ℝ) * δ) * ‖f i x‖ := by
  let y : B → ℂ := fun j => f j x
  have hy : f i (Rf y) = f i x := by
    apply span_rows_agree f hfs
    intro j hj
    exact hf y ⟨j, hSB hj⟩
  have hsum : ∑ j : B, y j • Pi.single j (1 : ℂ) = y := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ B).sum_repr y
  have hexpand (l : Module.Dual ℂ E) (R : (B → ℂ) →ₗ[ℂ] E) :
      l (R y) = ∑ j : B, y j * l (R (Pi.single j 1)) := by
    nth_rw 1 [← hsum]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hdiff : g i (Rg y) - f i x =
      ∑ j : B, y j * (g i (Rg (Pi.single j 1)) - f i (Rf (Pi.single j 1))) := by
    rw [← hy, hexpand (g i) Rg, hexpand (f i) Rf, ← Finset.sum_sub_distrib]
    simp only [← mul_sub]
  change ‖g i (Rg y) - f i x‖ ≤ _
  rw [hdiff]
  have hcard : (Fintype.card B : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  calc
    _ ≤ ∑ j : B, ‖y j * (g i (Rg (Pi.single j 1)) - f i (Rf (Pi.single j 1)))‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : B, (2 * ‖f i x‖) * δ := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : (j : I) ∈ S
      · rw [norm_mul]
        exact mul_le_mul (le_of_lt (hx j hj)) (hclose j) (norm_nonneg _) (by positivity)
      · rw [row_coefficient_zero hSB g hgs Rg hg j hj,
          row_coefficient_zero hSB f hfs Rf hf j hj]
        simp only [sub_self, mul_zero, norm_zero]
        positivity
    _ = (Fintype.card B : ℝ) * ((2 * ‖f i x‖) * δ) := by simp [nsmul_eq_mul]
    _ ≤ (Fintype.card I : ℝ) * ((2 * ‖f i x‖) * δ) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = (2 * (Fintype.card I : ℝ) * δ) * ‖f i x‖ := by ring

private def row_complement {I E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : I → Module.Dual ℂ E) : Set E := {x | ∀ i, f i x ≠ 0}

private theorem local_row_transport {I E T : Type*} [Fintype I] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [TopologicalSpace T]
    (f : T → I → Module.Dual ℂ E) (s : T)
    (hc : ∀ i, Continuous (fun p : T × E => f p.1 i p.2))
    (hind : ∀ᶠ t in 𝓝 s, ∀ B : Set I, LinearIndepOn ℂ (f s) B ↔ LinearIndepOn ℂ (f t) B)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s,
      (∃ F : C(row_complement (f s), E),
        ∀ x i, ‖f t i (F x) - f s i x‖ ≤ ε * ‖f s i x‖) ∧
      (∃ G : C(row_complement (f t), E),
        ∀ x i, ‖f s i (G x) - f t i x‖ ≤ ε * ‖f t i x‖) := by
  classical
  let K := {B : Set I × (I → Set I) // LinearIndepOn ℂ (f s) B.1 ∧
    ∀ i, B.2 i ⊆ B.1 ∧ f s i ∈ Submodule.span ℂ (f s '' B.2 i)}
  letI : Fintype K := Fintype.ofFinite K
  have hframe (k : K) := local_row_frame
    (fun t (j : k.1.1) => f t j) s
    (fun j x => (hc j).comp (continuous_id.prodMk continuous_const)) k.2.1
  choose R hRc hRt using hframe
  have hR : ∀ᶠ t in 𝓝 s, ∀ (k : K) y (j : k.1.1), f t j (R k t y) = y j :=
    eventually_all.mpr hRt
  let δ : ℝ := ε / (2 * (Fintype.card I + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hfactor : 2 * (Fintype.card I : ℝ) * δ ≤ ε := by
    dsimp [δ]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  have hclose : ∀ᶠ t in 𝓝 s, ∀ (k : K) i (j : k.1.1),
      ‖f t i (R k t (Pi.single j 1)) - f s i (R k s (Pi.single j 1))‖ ≤ δ := by
    apply eventually_all.mpr
    intro k
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hct := (hc i).continuousAt.comp
      (continuousAt_id.prodMk (hRc k (Pi.single j 1)))
    have hnorm : ContinuousAt (fun t =>
        ‖f t i (R k t (Pi.single j 1)) - f s i (R k s (Pi.single j 1))‖) s :=
      (hct.sub continuousAt_const).norm
    exact (hnorm.eventually_lt continuousAt_const (by simpa using hδ)).mono
      (fun _ h => le_of_lt h)
  have hspan : ∀ᶠ t in 𝓝 s, ∀ (k : K) i,
      f t i ∈ Submodule.span ℂ (f t '' k.1.2 i) := by
    filter_upwards [hind] with t ht
    intro k i
    have hi := k.2.1.mono (k.2.2 i).1
    rw [((ht _).mp hi).mem_span_iff, ← ht _, ← hi.mem_span_iff]
    exact (k.2.2 i).2
  have one_way (u v : T)
      (hu : ∀ (k : K) y (j : k.1.1), f u j (R k u y) = y j)
      (hv : ∀ (k : K) y (j : k.1.1), f v j (R k v y) = y j)
      (hus : ∀ (k : K) i, f u i ∈ Submodule.span ℂ (f u '' k.1.2 i))
      (hvs : ∀ (k : K) i, f v i ∈ Submodule.span ℂ (f v '' k.1.2 i))
      (hcv : ∀ (k : K) i (j : k.1.1),
        ‖f v i (R k v (Pi.single j 1)) - f u i (R k u (Pi.single j 1))‖ ≤ δ) :
      ∃ F : C(row_complement (f u), E), ∀ x i,
        ‖f v i (F x) - f u i x‖ ≤ ε * ‖f u i x‖ := by
    let U (k : K) : Set (row_complement (f u)) :=
      {x | ∀ i (j : k.1.2 i), ‖f u j x‖ < 2 * ‖f u i x‖}
    have hUo (k : K) : IsOpen (U k) := by
      rw [show U k = ⋂ i, ⋂ j : k.1.2 i, {x : row_complement (f u) |
        ‖f u j x‖ < 2 * ‖f u i x‖} by ext x; simp [U]]
      apply isOpen_iInter_of_finite
      intro i
      apply isOpen_iInter_of_finite
      intro j
      exact isOpen_lt ((f u j).continuous_of_finiteDimensional.comp continuous_subtype_val).norm
        (continuous_const.mul ((f u i).continuous_of_finiteDimensional.comp
          continuous_subtype_val).norm)
    have hU x : ∃ k, x ∈ U k := by
      let w (i : I) := ‖f u i x‖
      obtain ⟨B, _, hi, hb⟩ := weighted_independent_rows (f s) w Finset.univ
      let k : K := ⟨⟨B, fun i => {j ∈ (B : Set I) | w j ≤ w i}⟩,
        hi, fun i => ⟨fun _ hj => hj.1, hb i (Finset.mem_univ i)⟩⟩
      refine ⟨k, fun i j => ?_⟩
      have hji : w j ≤ w i := j.2.2
      have hi : 0 < w i := norm_pos_iff.mpr (x.property i)
      change w j < 2 * w i
      linarith
    let P (k : K) : C(row_complement (f u), E) :=
      ⟨fun x => R k v (fun j : k.1.1 => f u j x),
        (R k v).continuous_of_finiteDimensional.comp (continuous_pi fun j =>
          (f u j).continuous_of_finiteDimensional.comp continuous_subtype_val)⟩
    refine glue_row_charts U hUo hU P (f v) (fun x i => f u i x) ε ?_
    intro k x hx i
    exact (row_chart_error (k.2.2 i).1 (f u) (f v) (R k u) (R k v) (hu k) (hv k)
      i (hus k i) (hvs k i) x δ hδ.le (hcv k i) (fun j hj => hx i ⟨j, hj⟩)).trans
        (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))
  filter_upwards [hR, hspan, hclose] with t hRt' hst hct
  refine ⟨one_way s t hR.self_of_nhds hRt' hspan.self_of_nhds hst hct,
    one_way t s hRt' hR.self_of_nhds hst hspan.self_of_nhds ?_⟩
  intro k i j
  rw [norm_sub_rev]
  exact hct k i j

private theorem finite_pattern_eventual {T I : Type*} [TopologicalSpace T] [Fintype I]
    (P : T → I → Prop) (s : T) (hopen : ∀ i, IsOpen {t | P t i})
    (hcard : ∀ t, Nonempty ({i // P s i} ≃ {i // P t i})) :
    ∀ᶠ t in 𝓝 s, ∀ i, P s i ↔ P t i := by
  classical
  let A (t : T) := Finset.univ.filter (P t)
  have hA (t : T) : (A t).card = Fintype.card {i // P t i} := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp [A])
  have hforward : ∀ᶠ t in 𝓝 s, ∀ i, P s i → P t i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : P s i
    · have hn : ∀ᶠ t in 𝓝 s, P t i := (hopen i).mem_nhds hi
      exact hn.mono (fun _ ht _ => ht)
    · exact Eventually.of_forall fun _ h => (hi h).elim
  filter_upwards [hforward] with t ht
  have hle : A s ⊆ A t := by simpa [A, Finset.subset_iff] using ht
  have heq : A s = A t := by
    apply Finset.eq_of_subset_of_card_le hle
    rw [hA, hA, Fintype.card_congr (hcard t).some]
  intro i
  simpa [A] using (show i ∈ A s ↔ i ∈ A t by rw [heq])

private theorem independent_rows_open {I E T : Type*} [Fintype I]
    [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace T]
    (f : T → I → Module.Dual ℂ E) (hc : ∀ i, Continuous (fun p : T × E => f p.1 i p.2))
    (S : Set I) : IsOpen {t | LinearIndepOn ℂ (f t) S} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro s hs
  obtain ⟨R, _, hR⟩ := local_row_frame (fun t (j : S) => f t j) s
    (fun j x => (hc j).comp (continuous_id.prodMk continuous_const)) hs
  filter_upwards [hR] with t ht
  exact (rows_independent_iff_surjective fun j : S => f t j).mpr
    (fun y => ⟨R t y, funext (ht y)⟩)

private theorem connected_homotopy_family {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (X : T → Type*) [∀ t, TopologicalSpace (X t)]
    (h : ∀ s, ∀ᶠ t in 𝓝 s, Nonempty (ContinuousMap.HomotopyEquiv (X s) (X t)))
    (s t : T) : Nonempty (ContinuousMap.HomotopyEquiv (X s) (X t)) := by
  let U : Set T := {t | Nonempty (ContinuousMap.HomotopyEquiv (X s) (X t))}
  have hs : s ∈ U := ⟨ContinuousMap.HomotopyEquiv.refl (X s)⟩
  have ho : IsOpen U := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    filter_upwards [h r] with q hq
    exact ⟨hr.some.trans hq.some⟩
  have hc : IsOpen Uᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro r hr
    filter_upwards [h r] with q hq
    exact fun hq' => hr ⟨hq'.some.trans hq.some.symm⟩
  have hclosed : IsClosed U := by simpa only [compl_compl] using hc.isClosed_compl
  have hu : U = univ := (isClopen_iff.mp ⟨hclosed, ho⟩).resolve_left
    (Set.nonempty_iff_ne_empty.mp ⟨s, hs⟩)
  exact show t ∈ U by rw [hu]; exact Set.mem_univ _

private def linear_row {d : ℕ} (a : Ambient d) : Module.Dual ℂ (Ambient d) where
  toFun x := ∑ j, a j * x j
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum, mul_left_comm]

private def affine_value {d n : ℕ} (a : Fin n → Ambient d) (b : Fin n → ℂ) (i : Fin n)
    (x : Ambient d) : ℂ := linear_row (a i) x - b i

private def lifted_rows {d n : ℕ} (a : Fin n → Ambient d) (b : Fin n → ℂ) :
    Option (Fin n) → Module.Dual ℂ (Ambient d × ℂ)
  | none => LinearMap.snd ℂ _ _
  | some i => (linear_row (a i)).comp (LinearMap.fst ℂ _ _) - b i • LinearMap.snd ℂ _ _

private theorem lifted_rows_apply {d n : ℕ} (a : Fin n → Ambient d) (b : Fin n → ℂ)
    (i : Fin n) (p : Ambient d × ℂ) :
    lifted_rows a b (some i) p = linear_row (a i) p.1 - b i * p.2 := rfl

private theorem affine_value_ne_zero {d n : ℕ} (a : Fin n → Ambient d) (b : Fin n → ℂ)
    (x : Ambient d) : (∀ i, affine_value a b i x ≠ 0) ↔
      x ∈ complement (fun i => hyperplane (a i) (b i)) := by
  simp only [complement, Set.mem_setOf_eq, affine_value, sub_ne_zero]
  rfl

private theorem projected_row_transport {d n : ℕ} (a a' : Fin n → Ambient d)
    (b b' : Fin n → ℂ)
    (F : C(row_complement (lifted_rows a b), Ambient d × ℂ))
    (hF : ∀ x i, ‖lifted_rows a' b' i (F x) - lifted_rows a b i x‖ ≤
      (1 / 16 : ℝ) * ‖lifted_rows a b i x‖) :
    ∃ G : C(complement (fun i => hyperplane (a i) (b i)),
        complement (fun i => hyperplane (a' i) (b' i))),
      ∀ x i, ‖affine_value a' b' i (G x) - affine_value a b i x‖ ≤
        (1 / 4 : ℝ) * ‖affine_value a b i x‖ := by
  let X := complement (fun i => hyperplane (a i) (b i))
  let lift : C(X, row_complement (lifted_rows a b)) := by
    refine ⟨fun x => ⟨(x.1, 1), ?_⟩, ?_⟩
    · intro i
      cases i with
      | none => exact one_ne_zero
      | some i =>
        rw [lifted_rows_apply, mul_one]
        exact (affine_value_ne_zero a b x).mpr x.2 i
    · exact (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  let P := F.comp lift
  let c (x : X) : ℂ := (P x).2
  have hc (x : X) : ‖c x - 1‖ ≤ (1 / 16 : ℝ) := by
    have h := hF (lift x) none
    change ‖c x - 1‖ ≤ (1 / 16 : ℝ) * ‖(1 : ℂ)‖ at h
    simpa using h
  have hc_norm (x : X) : (15 / 16 : ℝ) ≤ ‖c x‖ := by
    have h := norm_sub_norm_le (1 : ℂ) (c x)
    rw [norm_one, norm_sub_rev] at h
    linarith [hc x]
  have hc0 (x : X) : c x ≠ 0 := by
    intro hz
    have h := hc_norm x
    rw [hz, norm_zero] at h
    norm_num at h
  let q (x : X) : Ambient d := (c x)⁻¹ • (P x).1
  have hq (x : X) (i : Fin n) : ‖affine_value a' b' i (q x) - affine_value a b i x‖ ≤
      (1 / 4 : ℝ) * ‖affine_value a b i x‖ := by
    let e := lifted_rows a' b' (some i) (P x) - affine_value a b i x
    let r := affine_value a b i x
    let z := affine_value a' b' i (q x) - r
    have he : ‖e‖ ≤ (1 / 16 : ℝ) * ‖r‖ := by
      have h := hF (lift x) (some i)
      change ‖lifted_rows a' b' (some i) (P x) - lifted_rows a b (some i) (x.1, 1)‖ ≤
        (1 / 16 : ℝ) * ‖lifted_rows a b (some i) (x.1, 1)‖ at h
      simpa [e, r, affine_value, lifted_rows_apply] using h
    have hz : c x * z = e - (c x - 1) * r := by
      dsimp only [z, q, e, r, affine_value]
      rw [lifted_rows_apply, map_smul, smul_eq_mul]
      change c x * ( (c x)⁻¹ * linear_row (a' i) (P x).1 - b' i -
        (linear_row (a i) x - b i)) =
          linear_row (a' i) (P x).1 - b' i * c x - (linear_row (a i) x - b i) -
            (c x - 1) * (linear_row (a i) x - b i)
      field_simp [hc0 x]
      ring
    have hb : ‖c x‖ * ‖z‖ ≤ (1 / 8 : ℝ) * ‖r‖ := by
      rw [← norm_mul, hz]
      calc
        _ ≤ ‖e‖ + ‖(c x - 1) * r‖ := norm_sub_le _ _
        _ ≤ _ := by
          rw [norm_mul]
          linarith [mul_le_mul_of_nonneg_right (hc x) (norm_nonneg r)]
    change ‖z‖ ≤ (1 / 4 : ℝ) * ‖r‖
    have hl := mul_le_mul_of_nonneg_right (hc_norm x) (norm_nonneg z)
    linarith [norm_nonneg r]
  have hq_mem (x : X) : q x ∈ complement (fun i => hyperplane (a' i) (b' i)) := by
    apply (affine_value_ne_zero a' b' _).mp
    intro i hz
    have h := hq x i
    rw [hz, zero_sub, norm_neg] at h
    have hpos := norm_pos_iff.mpr ((affine_value_ne_zero a b x).mpr x.2 i)
    linarith
  have hq_cont : Continuous q :=
    ((continuous_snd.comp P.continuous).inv₀ hc0).smul (continuous_fst.comp P.continuous)
  exact ⟨⟨fun x => ⟨q x, hq_mem x⟩, hq_cont.subtype_mk _⟩, hq⟩

private theorem affine_close_homotopy {d n : ℕ} (a : Fin n → Ambient d) (b : Fin n → ℂ)
    (M : C(complement (fun i => hyperplane (a i) (b i)),
      complement (fun i => hyperplane (a i) (b i))))
    (hM : ∀ x i, ‖affine_value a b i (M x) - affine_value a b i x‖ < ‖affine_value a b i x‖) :
    M.Homotopic (ContinuousMap.id _) := by
  let X := complement (fun i => hyperplane (a i) (b i))
  let z (p : unitInterval × X) : Ambient d := p.2.1 +
    ((p.1 : ℝ) : ℂ) • ((M p.2 : Ambient d) - p.2.1)
  have hz (p : unitInterval × X) : z p ∈ X := by
    apply (affine_value_ne_zero a b _).mp
    intro i hz'
    let r := affine_value a b i p.2
    let e := affine_value a b i (M p.2) - r
    have hval : affine_value a b i (z p) = r + ((p.1 : ℝ) : ℂ) * e := by
      simp only [affine_value, z, r, e, map_add, map_smul, map_sub, smul_eq_mul]
      ring
    have hr : r = -(((p.1 : ℝ) : ℂ) * e) := by rw [hval] at hz'; exact eq_neg_of_add_eq_zero_left hz'
    have hscalar : ‖((p.1 : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg p.1.2.1]
      exact p.1.2.2
    have hnorm : ‖r‖ = ‖((p.1 : ℝ) : ℂ)‖ * ‖e‖ := by
      rw [hr, norm_neg, norm_mul]
    have he : ‖e‖ < ‖r‖ := hM p.2 i
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_right hscalar (norm_nonneg e)).trans_eq
      (one_mul _))) (hnorm ▸ he)
  have hz_cont : Continuous z := by
    exact (continuous_subtype_val.comp continuous_snd).add
      ((Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).smul
        (((continuous_subtype_val.comp M.continuous).comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_snd)))
  apply ContinuousMap.Homotopic.symm
  refine ⟨⟨⟨fun p => ⟨z p, hz p⟩, hz_cont.subtype_mk _⟩, ?_, ?_⟩⟩
  · intro x
    apply Subtype.ext
    simp [z]
  · intro x
    apply Subtype.ext
    simp [z, add_sub_cancel]

private theorem compose_relative_error {p q r : ℂ}
    (hp : p ≠ 0) (h₁ : ‖q - p‖ ≤ (1 / 4 : ℝ) * ‖p‖)
    (h₂ : ‖r - q‖ ≤ (1 / 4 : ℝ) * ‖q‖) : ‖r - p‖ < ‖p‖ := by
  have hq : ‖q‖ ≤ ‖q - p‖ + ‖p‖ := by simpa only [sub_add_cancel] using norm_add_le (q - p) p
  have hr : ‖r - p‖ ≤ ‖r - q‖ + ‖q - p‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (r - q) (q - p)
  linarith [norm_pos_iff.mpr hp]

private theorem transported_homotopy_equiv {d n : ℕ} (a a' : Fin n → Ambient d)
    (b b' : Fin n → ℂ)
    (hF : ∃ F : C(row_complement (lifted_rows a b), Ambient d × ℂ),
        ∀ x i, ‖lifted_rows a' b' i (F x) - lifted_rows a b i x‖ ≤
          (1 / 16 : ℝ) * ‖lifted_rows a b i x‖)
    (hG : ∃ G : C(row_complement (lifted_rows a' b'), Ambient d × ℂ),
        ∀ x i, ‖lifted_rows a b i (G x) - lifted_rows a' b' i x‖ ≤
          (1 / 16 : ℝ) * ‖lifted_rows a' b' i x‖) :
    Nonempty (ContinuousMap.HomotopyEquiv
      (complement (fun i => hyperplane (a i) (b i)))
      (complement (fun i => hyperplane (a' i) (b' i)))) := by
  obtain ⟨F, hF⟩ := hF
  obtain ⟨G, hG⟩ := hG
  obtain ⟨f, hf⟩ := projected_row_transport a a' b b' F hF
  obtain ⟨g, hg⟩ := projected_row_transport a' a b' b G hG
  refine ⟨⟨f, g, affine_close_homotopy a b _ ?_, affine_close_homotopy a' b' _ ?_⟩⟩
  · intro x i
    exact compose_relative_error ((affine_value_ne_zero a b x).mpr x.property i) (hf x i) (hg (f x) i)
  · intro x i
    exact compose_relative_error ((affine_value_ne_zero a' b' x).mpr x.property i) (hg x i) (hf (g x) i)

private theorem lifted_rows_continuous {d n : ℕ} (a : Time → Fin n → Ambient d)
    (b : Time → Fin n → ℂ) (ha : Continuous a) (hb : Continuous b) (i : Option (Fin n)) :
    Continuous (fun p : Time × (Ambient d × ℂ) => lifted_rows (a p.1) (b p.1) i p.2) := by
  cases i with
  | none => exact continuous_snd.comp continuous_snd
  | some i =>
    change Continuous (fun p : Time × (Ambient d × ℂ) =>
      (∑ j, a p.1 i j * p.2.1 j) - b p.1 i * p.2.2)
    apply Continuous.sub
    · exact continuous_finset_sum _ fun j _ =>
        ((continuous_apply j).comp ((continuous_apply i).comp (ha.comp continuous_fst))).mul
          ((continuous_apply j).comp (continuous_fst.comp continuous_snd))
    · exact ((continuous_apply i).comp (hb.comp continuous_fst)).mul
        (continuous_snd.comp continuous_snd)

private def augment_rows {I E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : I → Module.Dual ℂ E) (b : I → ℂ) (i : I) : Module.Dual ℂ (E × ℂ) :=
  (f i).comp (LinearMap.fst ℂ _ _) - b i • (LinearMap.snd ℂ _ _)

private theorem augmented_independence_iff {I E : Type*} [Fintype I]
    [AddCommGroup E] [Module ℂ E] (f : I → Module.Dual ℂ E) (b : I → ℂ) :
    LinearIndependent ℂ (augment_rows f b) ↔ LinearIndependent ℂ f ∨
      (¬ (∃ x, ∀ i, f i x = b i)) ∧ ∃ i, LinearIndepOn ℂ f {j | j ≠ i} := by
  classical
  rw [rows_independent_iff_surjective (augment_rows f b), rows_independent_iff_surjective f]
  change (∀ y : I → ℂ, ∃ x : E × ℂ, (fun i => f i x.1 - b i * x.2) = y) ↔ _
  constructor
  · intro h
    by_cases hs : Function.Surjective (fun x i => f i x)
    · exact Or.inl hs
    right
    constructor
    · rintro ⟨z, hz⟩
      apply hs
      intro y
      obtain ⟨⟨x, c⟩, hx⟩ := h y
      refine ⟨x - c • z, funext fun i => ?_⟩
      have hxi : f i x - b i * c = y i := congrFun hx i
      change f i (x - c • z) = y i
      rwa [map_sub, map_smul, smul_eq_mul, hz, mul_comm c]
    · have hp : ∃ i, ¬ ∃ x, (fun j => f j x) = Pi.single i (1 : ℂ) := by
        by_contra! hall
        choose x hx using hall
        apply hs
        intro y
        refine ⟨∑ i, y i • x i, funext fun j => ?_⟩
        have hsum : ∑ i, y i • Pi.single i (1 : ℂ) = y := by
          simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ I).sum_repr y
        simp only [map_sum, map_smul, smul_eq_mul]
        have hj (i : I) : f j (x i) = (Pi.single i (1 : ℂ) : I → ℂ) j :=
          congrFun (hx i) j
        simp_rw [hj]
        simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum j
      obtain ⟨i, hi⟩ := hp
      refine ⟨i, (rows_independent_iff_surjective _).mpr ?_⟩
      obtain ⟨⟨x, c⟩, hx⟩ := h (Pi.single i 1)
      have hc : c ≠ 0 := by
        intro hz
        apply hi
        refine ⟨x, funext fun j => ?_⟩
        have hxi : f j x - b j * c = (Pi.single i (1 : ℂ) : I → ℂ) j := congrFun hx j
        simpa [hz] using hxi
      intro y
      obtain ⟨⟨z, e⟩, hz⟩ := h (fun j => if hj : j ≠ i then y ⟨j, hj⟩ else 0)
      refine ⟨z - (e / c) • x, funext fun j => ?_⟩
      have hxi : f j x - b j * c = 0 := by
        have hji : (j : I) ≠ i := j.property
        simpa [Pi.single_apply, hji, Ne.symm hji] using congrFun hx j
      have hzj : f j z - b j * e = y j := by
        have hji : (j : I) ≠ i := j.property
        simpa [hji] using congrFun hz j
      have hmul : (e / c) * (b j * c) = b j * e := by field_simp <;> ring
      change f j (z - (e / c) • x) = y j
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero.mp hxi, hmul]
      exact hzj
  · rintro (hs | ⟨hinc, i, hi⟩) y
    · obtain ⟨x, hx⟩ := hs y
      exact ⟨(x, 0), by simpa using hx⟩
    · have hsurj := (rows_independent_iff_surjective _).mp hi
      obtain ⟨x, hx⟩ := hsurj (fun j => b j)
      obtain ⟨z, hz⟩ := hsurj (fun j => y j)
      have hne : f i x - b i ≠ 0 := by
        intro he
        apply hinc
        refine ⟨x, fun j => ?_⟩
        by_cases hj : j = i
        · subst j
          exact sub_eq_zero.mp he
        · exact congrFun hx ⟨j, hj⟩
      let c := (y i - f i z) / (f i x - b i)
      refine ⟨(z + c • x, c), funext fun j => ?_⟩
      change f j (z + c • x) - b j * c = y j
      rw [map_add, map_smul, smul_eq_mul]
      by_cases hj : j = i
      · subst j
        have hfrac : c * (f i x - b i) = y i - f i z := div_mul_cancel₀ _ hne
        linear_combination hfrac
      · have hxj : f j x = b j := congrFun hx ⟨j, hj⟩
        have hzj : f j z = y j := congrFun hz ⟨j, hj⟩
        rw [hxj, hzj]
        ring

private abbrev ArrangementOrder {d n : ℕ} (H : Fin n → Set (Ambient d)) :=
  (IntersectionLattice H)ᵒᵈ

private def arrangement_whole {d n : ℕ} (H : Fin n → Set (Ambient d)) : ArrangementOrder H :=
  OrderDual.toDual ⟨univ, Set.univ_nonempty, ∅, by ext; simp [intersection]⟩

private def arrangement_hyperplane {d n : ℕ} (H : Fin n → Set (Ambient d))
    (h : ∀ i, (H i).Nonempty) (i : Fin n) : ArrangementOrder H :=
  OrderDual.toDual ⟨H i, h i, {i}, by ext; simp [intersection]⟩

private theorem arrangement_whole_le {d n : ℕ} {H : Fin n → Set (Ambient d)}
    (X : ArrangementOrder H) : arrangement_whole H ≤ X := Set.subset_univ _

private theorem arrangement_hyperplane_below {d n : ℕ} {H : Fin n → Set (Ambient d)}
    (h : ∀ i, (H i).Nonempty) (X : ArrangementOrder H) (hX : X ≠ arrangement_whole H) :
    ∃ i, arrangement_hyperplane H h i ≤ X := by
  obtain ⟨S, hS⟩ := (OrderDual.ofDual X).property.2
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi⟩ := hn
    refine ⟨i, ?_⟩
    change (OrderDual.ofDual X).val ⊆ H i
    rw [hS]
    exact fun _ hx => hx i hi
  · exfalso
    apply hX
    change OrderDual.ofDual X = OrderDual.ofDual (arrangement_whole H)
    apply Subtype.ext
    change (OrderDual.ofDual X).val = univ
    rw [hS, Set.not_nonempty_iff_eq_empty.mp hn]
    ext
    simp [intersection, arrangement_whole]

private theorem arrangement_atoms {d n : ℕ} {H : Fin n → Set (Ambient d)}
    (h : ∀ i, (H i).Nonempty) (hp : ∀ i, H i ≠ univ)
    (ha : ∀ i j, H i ⊆ H j → H i = H j) (X : ArrangementOrder H) :
    (X ≠ arrangement_whole H ∧ ∀ Y ≤ X, Y ≠ arrangement_whole H → Y = X) ↔
      ∃ i, arrangement_hyperplane H h i = X := by
  constructor
  · rintro ⟨hn, hmin⟩
    obtain ⟨i, hi⟩ := arrangement_hyperplane_below h X hn
    exact ⟨i, hmin _ hi (fun he => hp i (congrArg (fun Z : ArrangementOrder H =>
      (OrderDual.ofDual Z).val) he))⟩
  · rintro ⟨i, rfl⟩
    refine ⟨(fun he => hp i (congrArg (fun Z : ArrangementOrder H =>
      (OrderDual.ofDual Z).val) he)), fun Y hY hn => ?_⟩
    obtain ⟨j, hj⟩ := arrangement_hyperplane_below h Y hn
    have he : H i = H j := ha i j (hj.trans hY)
    apply le_antisymm hY
    change (OrderDual.ofDual Y).val ⊆ H i
    rw [he]
    exact hj

private theorem arrangement_label_equiv {d n : ℕ} {H G : Fin n → Set (Ambient d)}
    (hH : ∀ i, (H i).Nonempty) (hG : ∀ i, (G i).Nonempty)
    (hpH : ∀ i, H i ≠ univ) (hpG : ∀ i, G i ≠ univ)
    (haH : ∀ i j, H i ⊆ H j → H i = H j) (haG : ∀ i j, G i ⊆ G j → G i = G j)
    (hiH : Function.Injective H) (e : ArrangementOrder H ≃o ArrangementOrder G) :
    ∃ p : Fin n ≃ Fin n,
      ∀ i, arrangement_hyperplane G hG (p i) = e (arrangement_hyperplane H hH i) := by
  have he : e (arrangement_whole H) = arrangement_whole G := by
    apply le_antisymm _ (arrangement_whole_le _)
    rw [← e.apply_symm_apply (arrangement_whole G)]
    exact e.monotone (arrangement_whole_le _)
  have hex (i : Fin n) : ∃ j, arrangement_hyperplane G hG j =
      e (arrangement_hyperplane H hH i) := by
    let X := arrangement_hyperplane H hH i
    have hX := (arrangement_atoms hH hpH haH X).mpr ⟨i, rfl⟩
    apply (arrangement_atoms hG hpG haG (e X)).mp
    refine ⟨fun h => hX.1 (e.injective (h.trans he.symm)), fun Y hY hn => ?_⟩
    have hy : e.symm Y ≤ X := by simpa using e.symm.monotone hY
    have hy' : e.symm Y ≠ arrangement_whole H := fun h => hn
      ((e.apply_symm_apply Y).symm.trans ((congrArg e h).trans he))
    rw [← hX.2 _ hy hy', e.apply_symm_apply]
  choose p hp using hex
  have hpi : Function.Injective p := by
    intro i j hij
    apply hiH
    have heq : arrangement_hyperplane H hH i = arrangement_hyperplane H hH j := by
      apply e.injective
      rw [← hp, ← hp, hij]
    exact congrArg (fun Z : ArrangementOrder H => (OrderDual.ofDual Z).val) heq
  exact ⟨Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩, hp⟩

private theorem linear_row_ne_zero {d : ℕ} {a : Ambient d} (ha : a ≠ 0) :
    linear_row a ≠ 0 := by
  intro hz
  apply ha
  ext j
  have h := congrArg (fun l : Module.Dual ℂ (Ambient d) => l (Pi.single j 1)) hz
  simpa [linear_row, Pi.single_apply, mul_ite] using h

private theorem affine_hyperplane_nonempty {d : ℕ} {a : Ambient d} (ha : a ≠ 0) (b : ℂ) :
    (hyperplane a b).Nonempty :=
  (linear_row a).surjective_of_ne_zero (linear_row_ne_zero ha) b

private theorem affine_hyperplane_proper {d : ℕ} {a : Ambient d} (ha : a ≠ 0) (b : ℂ) :
    hyperplane a b ≠ univ := by
  intro h
  obtain ⟨x, hx⟩ := (linear_row a).surjective_of_ne_zero (linear_row_ne_zero ha) (b + 1)
  have hx' : x ∈ hyperplane a b := h.symm ▸ Set.mem_univ x
  change linear_row a x = b at hx'
  exact one_ne_zero (add_left_cancel (hx.symm.trans (hx'.trans (add_zero b).symm)))

private theorem affine_hyperplane_antichain {d : ℕ} {a a' : Ambient d} {b b' : ℂ}
    (ha : a ≠ 0) (ha' : a' ≠ 0) (h : hyperplane a b ⊆ hyperplane a' b') :
    hyperplane a b = hyperplane a' b' := by
  obtain ⟨x, hx⟩ := affine_hyperplane_nonempty ha b
  have hx' := h hx
  change linear_row a x = b at hx
  change linear_row a' x = b' at hx'
  have hk (z : Ambient d) (hz : linear_row a z = 0) : linear_row a' z = 0 := by
    have hm : x + z ∈ hyperplane a b := by
      change linear_row a (x + z) = b
      rw [map_add, hx, hz, add_zero]
    have hm' : linear_row a' (x + z) = b' := h hm
    rw [map_add, hx'] at hm'
    exact add_left_cancel (hm'.trans (add_zero b').symm)
  obtain ⟨v, hv⟩ := (linear_row a).surjective_of_ne_zero (linear_row_ne_zero ha) 1
  have hfac (z : Ambient d) : linear_row a' z = linear_row a z * linear_row a' v := by
    apply sub_eq_zero.mp
    rw [← smul_eq_mul, ← map_smul, ← map_sub]
    apply hk
    rw [map_sub, map_smul, smul_eq_mul, hv, mul_one, sub_self]
  have hn : linear_row a' v ≠ 0 := fun he => linear_row_ne_zero ha' (by
    apply LinearMap.ext
    intro z
    change linear_row a' z = 0
    rw [hfac z, he, mul_zero])
  apply Set.Subset.antisymm h
  intro y hy
  change linear_row a' y = b' at hy
  change linear_row a y = b
  have hd : linear_row a' (y - x) = 0 := by rw [map_sub, hy, hx', sub_self]
  rw [hfac] at hd
  have he := (mul_eq_zero.mp hd).resolve_right hn
  rwa [map_sub, hx, sub_eq_zero] at he

private theorem arrangement_has_intersection {d n : ℕ} {H : Fin n → Set (Ambient d)}
    (h : ∀ i, (H i).Nonempty) (S : Set (Fin n)) :
    (intersection H S).Nonempty ↔
      ∃ X : ArrangementOrder H, ∀ i ∈ S, arrangement_hyperplane H h i ≤ X := by
  constructor
  · intro hx
    refine ⟨OrderDual.toDual ⟨intersection H S, hx, S, rfl⟩, fun i hi x hx' => ?_⟩
    exact hx' i hi
  · rintro ⟨X, hX⟩
    obtain ⟨x, hx⟩ := (OrderDual.ofDual X).property.1
    exact ⟨x, fun i hi => hX i hi hx⟩

private theorem arrangement_has_separator {d n : ℕ} {H : Fin n → Set (Ambient d)}
    (h : ∀ i, (H i).Nonempty) (S : Set (Fin n)) (i : Fin n) :
    (∃ x ∈ intersection H S, x ∉ H i) ↔
      ∃ X : ArrangementOrder H, (∀ j ∈ S, arrangement_hyperplane H h j ≤ X) ∧
        ¬ arrangement_hyperplane H h i ≤ X := by
  constructor
  · rintro ⟨x, hx, hxi⟩
    refine ⟨OrderDual.toDual ⟨intersection H S, ⟨x, hx⟩, S, rfl⟩,
      fun j hj y hy => hy j hj, fun hsub => hxi (hsub hx)⟩
  · rintro ⟨X, hX, hXi⟩
    obtain ⟨x, hx, hxi⟩ := Set.not_subset.mp (show ¬ (OrderDual.ofDual X).val ⊆ H i from hXi)
    exact ⟨x, fun j hj => hX j hj hx, hxi⟩

private theorem affine_independent_iff {d n : ℕ} (a : Fin n → Ambient d)
    (b : Fin n → ℂ) (S : Set (Fin n)) :
    LinearIndepOn ℂ (fun i => linear_row (a i)) S ↔
      (intersection (fun i => hyperplane (a i) (b i)) S).Nonempty ∧
      ∀ i ∈ S, ∃ x ∈ intersection (fun i => hyperplane (a i) (b i)) (S \ {i}),
        x ∉ hyperplane (a i) (b i) := by
  classical
  let H := fun i => hyperplane (a i) (b i)
  let f := fun j : S => linear_row (a j)
  change LinearIndependent ℂ f ↔ _
  rw [rows_independent_iff_surjective f]
  constructor
  · intro hs
    constructor
    · obtain ⟨x, hx⟩ := hs (fun j => b j)
      exact ⟨x, fun j hj => congrFun hx ⟨j, hj⟩⟩
    · intro i hi
      let i' : S := ⟨i, hi⟩
      obtain ⟨x, hx⟩ := hs (fun j => b j + (Pi.single i' (1 : ℂ) : S → ℂ) j)
      refine ⟨x, ?_, ?_⟩
      · intro j hj
        have hji : (⟨j, hj.1⟩ : S) ≠ i' := fun he => hj.2 (congrArg Subtype.val he)
        have h := congrFun hx (⟨j, hj.1⟩ : S)
        change linear_row (a j) x = b j
        simpa [f, Pi.single_apply, hji, Ne.symm hji] using h
      · have h := congrFun hx i'
        change linear_row (a i) x ≠ b i
        have he : linear_row (a i) x = b i + 1 := by simpa [f, i'] using h
        exact he.trans_ne (by simp)
  · rintro ⟨⟨o, ho⟩, hsep⟩
    have hsingle (i : S) : ∃ x, (fun j => f j x) = Pi.single i (1 : ℂ) := by
      obtain ⟨x, hx, hxi⟩ := hsep i i.property
      have hi : f i (x - o) ≠ 0 := by
        change linear_row (a i) x ≠ b i at hxi
        have hoi : f i o = b i := ho i i.property
        rw [map_sub, hoi, sub_ne_zero]
        exact hxi
      refine ⟨(f i (x - o))⁻¹ • (x - o), funext fun j => ?_⟩
      change f j ((f i (x - o))⁻¹ • (x - o)) = _
      rw [map_smul, smul_eq_mul]
      by_cases hji : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact inv_mul_cancel₀ hi
      · have hj' : (j : Fin n) ≠ i := fun h => hji (Subtype.ext h)
        have hxj : f j x = b j := hx j ⟨j.property, hj'⟩
        have hoj : f j o = b j := ho j j.property
        have he : f j (x - o) = 0 := by rw [map_sub, hxj, hoj, sub_self]
        rw [he, mul_zero]
        simp [Pi.single_apply, hji, Ne.symm hji]
    choose x hx using hsingle
    intro y
    refine ⟨∑ i, y i • x i, funext fun j => ?_⟩
    change f j (∑ i, y i • x i) = y j
    simp only [map_sum, map_smul, smul_eq_mul]
    have hj (i : S) : f j (x i) = (Pi.single i (1 : ℂ) : S → ℂ) j := congrFun (hx i) j
    simp_rw [hj]
    have hsum : ∑ i, y i • Pi.single i (1 : ℂ) = y := by
      simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ S).sum_repr y
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hsum j

private theorem reindex_independent {I J E : Type*} [Fintype I] [Fintype J]
    [AddCommGroup E] [Module ℂ E] (f : I → Module.Dual ℂ E) (g : J → Module.Dual ℂ E)
    (e : I ≃ J) (he : ∀ i, f i = g (e i)) :
    LinearIndependent ℂ f ↔ LinearIndependent ℂ g := by
  rw [rows_independent_iff_surjective f, rows_independent_iff_surjective g]
  constructor
  · intro hf y
    obtain ⟨x, hx⟩ := hf (y ∘ e)
    refine ⟨x, funext fun j => ?_⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    change g (e i) x = y (e i)
    rw [← he]
    exact congrFun hx i
  · intro hg y
    obtain ⟨x, hx⟩ := hg (y ∘ e.symm)
    refine ⟨x, funext fun i => ?_⟩
    have h := congrFun hx (e i)
    simpa [Function.comp_apply, ← he i] using h

private theorem lifted_independence_iff {d n : ℕ} (a : Fin n → Ambient d) (b : Fin n → ℂ)
    (B : Set (Option (Fin n))) :
    let S := some ⁻¹' B
    LinearIndepOn ℂ (lifted_rows a b) B ↔
      LinearIndepOn ℂ (fun i => linear_row (a i)) S ∨
      (none ∉ B ∧ ¬ (intersection (fun i => hyperplane (a i) (b i)) S).Nonempty ∧
        ∃ i ∈ S, LinearIndepOn ℂ (fun j => linear_row (a j)) (S \ {i})) := by
  classical
  let S : Set (Fin n) := some ⁻¹' B
  let f := fun j : S => linear_row (a j)
  change LinearIndependent ℂ (fun j : B => lifted_rows a b j) ↔
    LinearIndependent ℂ f ∨
    (none ∉ B ∧ ¬ (intersection (fun i => hyperplane (a i) (b i)) S).Nonempty ∧
      ∃ i ∈ S, LinearIndepOn ℂ (fun j => linear_row (a j)) (S \ {i}))
  by_cases hn : none ∈ B
  · simp only [hn, not_true_eq_false, false_and, or_false]
    rw [rows_independent_iff_surjective, rows_independent_iff_surjective]
    constructor
    · intro hf y
      let z : ∀ j : Option (Fin n), j ∈ B → ℂ
        | none, _ => 0
        | some j, hj => y ⟨j, hj⟩
      obtain ⟨⟨x, c⟩, hx⟩ := hf (fun j => z j j.property)
      have hc : c = 0 := congrFun hx ⟨none, hn⟩
      refine ⟨x, funext fun j => ?_⟩
      have hj : linear_row (a j) x - b j * c = y j :=
        congrFun hx ⟨some (j : Fin n), j.property⟩
      simpa [f, hc] using hj
    · intro hf y
      let c := y ⟨none, hn⟩
      obtain ⟨x, hx⟩ := hf (fun j => y ⟨some (j : Fin n), j.property⟩ + b j * c)
      refine ⟨(x, c), funext fun ⟨j, hj⟩ => ?_⟩
      cases j with
      | none => rfl
      | some j =>
        change linear_row (a j) x - b j * c = y ⟨some j, hj⟩
        exact sub_eq_of_eq_add (congrFun hx ⟨j, hj⟩)
  · simp only [hn, not_false_eq_true, true_and]
    let k (j : S) : B := ⟨some j.1, j.2⟩
    have hki : Function.Injective k := by
      intro i j h
      apply Subtype.ext
      exact Option.some.inj (congrArg Subtype.val h)
    have hks : Function.Surjective k := by
      rintro ⟨j, hj⟩
      cases j with
      | none => exact (hn hj).elim
      | some i => exact ⟨⟨i, hj⟩, rfl⟩
    let e := Equiv.ofBijective k ⟨hki, hks⟩
    rw [← reindex_independent (augment_rows f fun j => b j) _ e (fun _ => rfl),
      augmented_independence_iff]
    have hcons : (∃ x, ∀ j : S, f j x = b j) ↔
        (intersection (fun i => hyperplane (a i) (b i)) S).Nonempty := by
      exact ⟨fun ⟨x, hx⟩ => ⟨x, fun i hi => hx ⟨i, hi⟩⟩,
        fun ⟨x, hx⟩ => ⟨x, fun j => hx j j.property⟩⟩
    rw [hcons]
    have hdel (i : S) : LinearIndepOn ℂ f {j | j ≠ i} ↔
        LinearIndepOn ℂ (fun j => linear_row (a j)) (S \ {(i : Fin n)}) := by
      let e' : {j : S // j ≠ i} ≃ ↥(S \ {(i : Fin n)}) :=
        { toFun := fun j => ⟨j.1, j.1.property, fun h => j.2 (Subtype.ext h)⟩
          invFun := fun j => ⟨⟨j.1, j.2.1⟩, fun h => j.2.2 (congrArg Subtype.val h)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact reindex_independent _ _ e' (fun _ => rfl)
    refine or_congr Iff.rfl (and_congr Iff.rfl ?_)
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i, i.property, (hdel i).mp hi⟩
    · rintro ⟨i, hi, h⟩
      exact ⟨⟨i, hi⟩, (hdel ⟨i, hi⟩).mpr h⟩

private theorem affine_lattice_label_invariants {d n : ℕ} (a a' : Fin n → Ambient d)
    (b b' : Fin n → ℂ) (ha : ∀ i, a i ≠ 0) (ha' : ∀ i, a' i ≠ 0)
    (hinj : Function.Injective (fun i => hyperplane (a i) (b i)))
    (e : ArrangementOrder (fun i => hyperplane (a i) (b i)) ≃o
      ArrangementOrder (fun i => hyperplane (a' i) (b' i))) :
    ∃ p : Fin n ≃ Fin n,
      (∀ S : Set (Fin n), (intersection (fun i => hyperplane (a i) (b i)) S).Nonempty ↔
        (intersection (fun i => hyperplane (a' i) (b' i)) (p '' S)).Nonempty) ∧
      ∀ S : Set (Fin n), LinearIndepOn ℂ (fun i => linear_row (a i)) S ↔
        LinearIndepOn ℂ (fun i => linear_row (a' i)) (p '' S) := by
  let H := fun i => hyperplane (a i) (b i)
  let G := fun i => hyperplane (a' i) (b' i)
  let hH : ∀ i, (H i).Nonempty := fun i => affine_hyperplane_nonempty (ha i) (b i)
  let hG : ∀ i, (G i).Nonempty := fun i => affine_hyperplane_nonempty (ha' i) (b' i)
  obtain ⟨p, hp⟩ := arrangement_label_equiv hH hG
    (fun i => affine_hyperplane_proper (ha i) (b i))
    (fun i => affine_hyperplane_proper (ha' i) (b' i))
    (fun i j => affine_hyperplane_antichain (ha i) (ha j))
    (fun i j => affine_hyperplane_antichain (ha' i) (ha' j)) hinj e
  have hcover (X : ArrangementOrder H) (S : Set (Fin n)) :
      (∀ i ∈ S, arrangement_hyperplane H hH i ≤ X) ↔
        ∀ j ∈ p '' S, arrangement_hyperplane G hG j ≤ e X := by
    constructor
    · rintro h _ ⟨i, hi, rfl⟩
      rw [hp]
      exact e.monotone (h i hi)
    · intro h i hi
      apply e.le_iff_le.mp
      rw [← hp]
      exact h _ (Set.mem_image_of_mem p hi)
  have hcons (S : Set (Fin n)) :
      (intersection H S).Nonempty ↔ (intersection G (p '' S)).Nonempty := by
    rw [arrangement_has_intersection hH, arrangement_has_intersection hG]
    constructor
    · rintro ⟨X, hX⟩
      exact ⟨e X, (hcover X S).mp hX⟩
    · rintro ⟨Y, hY⟩
      exact ⟨e.symm Y, (hcover (e.symm Y) S).mpr (by simpa using hY)⟩
  have hsep (S : Set (Fin n)) (i : Fin n) :
      (∃ x ∈ intersection H S, x ∉ H i) ↔
        ∃ x ∈ intersection G (p '' S), x ∉ G (p i) := by
    rw [arrangement_has_separator hH, arrangement_has_separator hG]
    have hneg (X : ArrangementOrder H) : (¬ arrangement_hyperplane H hH i ≤ X) ↔
        ¬ arrangement_hyperplane G hG (p i) ≤ e X := by
      rw [hp, e.le_iff_le]
    constructor
    · rintro ⟨X, hX, hXi⟩
      exact ⟨e X, (hcover X S).mp hX, (hneg X).mp hXi⟩
    · rintro ⟨Y, hY, hYi⟩
      exact ⟨e.symm Y, (hcover (e.symm Y) S).mpr (by simpa using hY),
        (hneg (e.symm Y)).mpr (by simpa using hYi)⟩
  refine ⟨p, hcons, fun S => ?_⟩
  rw [affine_independent_iff, affine_independent_iff]
  refine and_congr (hcons S) ?_
  have hdiff (i : Fin n) : p '' (S \ {i}) = p '' S \ {p i} := by
    ext j
    constructor
    · rintro ⟨k, hk, rfl⟩
      exact ⟨Set.mem_image_of_mem p hk.1, fun h => hk.2 (p.injective h)⟩
    · rintro ⟨⟨k, hk, rfl⟩, h⟩
      exact ⟨k, ⟨hk, fun hki => h (congrArg p hki)⟩, rfl⟩
  constructor
  · rintro h _ ⟨i, hi, rfl⟩
    rw [← hdiff]
    exact (hsep (S \ {i}) i).mp (h i hi)
  · intro h i hi
    apply (hsep (S \ {i}) i).mpr
    rw [hdiff]
    exact h _ (Set.mem_image_of_mem p hi)

private theorem lifted_independence_eventually {d n : ℕ} (a : Time → Fin n → Ambient d)
    (b : Time → Fin n → ℂ) (ha : Continuous a) (hb : Continuous b)
    (han : ∀ t i, a t i ≠ 0)
    (hinj : ∀ t, Function.Injective (fun i => hyperplane (a t i) (b t i)))
    (hL : ∀ s t, Nonempty
      ((IntersectionLattice (fun i => hyperplane (a s i) (b s i)))ᵒᵈ ≃o
        (IntersectionLattice (fun i => hyperplane (a t i) (b t i)))ᵒᵈ))
    (s : Time) :
    ∀ᶠ t in 𝓝 s, ∀ B : Set (Option (Fin n)),
      LinearIndepOn ℂ (lifted_rows (a s) (b s)) B ↔
      LinearIndepOn ℂ (lifted_rows (a t) (b t)) B := by
  classical
  let f := fun t => lifted_rows (a t) (b t)
  refine finite_pattern_eventual (fun t B => LinearIndepOn ℂ (f t) B) s ?_ ?_
  · exact independent_rows_open (E := Ambient d × ℂ) f (lifted_rows_continuous a b ha hb)
  · intro t
    obtain ⟨p, hcons, hind⟩ := affine_lattice_label_invariants (a s) (a t) (b s) (b t)
      (han s) (han t) (hinj s) (hL s t).some
    let q := p.optionCongr
    let Q : Set (Option (Fin n)) ≃ Set (Option (Fin n)) :=
      { toFun := fun B => q '' B
        invFun := fun B => q.symm '' B
        left_inv := fun B => by
          change q.symm '' (q '' B) = B
          ext x
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩
            rw [q.symm_apply_apply] at h
            rwa [← h]
          · intro hx
            exact ⟨q x, ⟨x, hx, rfl⟩, q.symm_apply_apply x⟩
        right_inv := fun B => by
          change q '' (q.symm '' B) = B
          ext x
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, h⟩
            rw [q.apply_symm_apply] at h
            rwa [← h]
          · intro hx
            exact ⟨q.symm x, ⟨x, hx, rfl⟩, q.apply_symm_apply x⟩ }
    refine ⟨Equiv.subtypeEquiv Q fun B => ?_⟩
    change LinearIndepOn ℂ (lifted_rows (a s) (b s)) B ↔
      LinearIndepOn ℂ (lifted_rows (a t) (b t)) (q '' B)
    have hmem (i : Option (Fin n)) : q i ∈ q '' B ↔ i ∈ B := by
      constructor
      · rintro ⟨j, hj, hji⟩
        rwa [q.injective hji] at hj
      · exact Set.mem_image_of_mem q
    have hn : none ∈ q '' B ↔ none ∈ B := hmem none
    let S : Set (Fin n) := some ⁻¹' B
    have hS : some ⁻¹' (q '' B) = p '' S := by
      ext j
      obtain ⟨i, rfl⟩ := p.surjective j
      change some (p i) ∈ q '' B ↔ p i ∈ p '' S
      rw [show some (p i) = q (some i) from rfl, hmem]
      constructor
      · intro hi
        exact Set.mem_image_of_mem p (show i ∈ S from hi)
      · rintro ⟨j, hj, hji⟩
        rwa [p.injective hji] at hj
    simp only [lifted_independence_iff]
    change _ ↔ LinearIndepOn ℂ (fun i => linear_row (a t i)) (some ⁻¹' (q '' B)) ∨ _
    rw [hS]
    refine or_congr (hind S) (and_congr (not_congr hn.symm) (and_congr (not_congr (hcons S)) ?_))
    have hdiff (i : Fin n) : p '' (S \ {i}) = p '' S \ {p i} := by
      ext j
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨Set.mem_image_of_mem p hk.1, fun h => hk.2 (p.injective h)⟩
      · rintro ⟨⟨k, hk, rfl⟩, h⟩
        exact ⟨k, ⟨hk, fun hki => h (congrArg p hki)⟩, rfl⟩
    constructor
    · rintro ⟨i, hi, hI⟩
      exact ⟨p i, Set.mem_image_of_mem p hi, (hdiff i) ▸ (hind _).mp hI⟩
    · rintro ⟨_, ⟨i, hi, rfl⟩, hI⟩
      exact ⟨i, hi, (hind _).mpr ((hdiff i).symm ▸ hI)⟩

end OMA.S_mo_206289

theorem OMA.solution : type_of% @OMA.S_mo_206289.main := by
  intro d n a b ha hb han hinj hL
  apply OMA.S_mo_206289.connected_homotopy_family
    (fun t => OMA.S_mo_206289.complement (fun i => OMA.S_mo_206289.hyperplane (a t i) (b t i)))
  intro s
  let f := fun t => OMA.S_mo_206289.lifted_rows (a t) (b t)
  have ht := OMA.S_mo_206289.local_row_transport f s
    (OMA.S_mo_206289.lifted_rows_continuous a b ha hb)
    (OMA.S_mo_206289.lifted_independence_eventually a b ha hb han hinj hL s)
    (1 / 16) (by norm_num)
  filter_upwards [ht] with t h
  exact OMA.S_mo_206289.transported_homotopy_equiv (a s) (a t) (b s) (b t) h.1 h.2
