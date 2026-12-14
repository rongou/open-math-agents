import OMAStatements.S_mo_134030

/-
Crux. Let G be the free group on sixteen generators. For every encoding of G and every
sequence of finite groups Q n and surjective homomorphisms q n : G → Q n
with ∀ g h : G, g ≠ h → ∃ N : ℕ, ∀ n ≥ N, q n g ≠ q n h, form the group
bundle over the one-point compactification of ℕ. The fiber at 2*n is
Q (2*n), and the odd fibers and the limit fiber are G. Each g in G defines
a section by projection onto these fibers. The restrictions of these
sections to open subsets of the base have images that form a basis for
the arrow topology. There exists a function a : Arrow → ℂ such that
  ∀ ε : ℝ, 0 < ε → ∃ p : Arrow → ℂ, p is continuous and compactly supported
    and reducedNorm (a - p) < ENNReal.ofReal ε,
  ∀ odd n : ℕ, ∀ g : G, a (n, g) = 0,
  ∀ n : ℕ, ∑ h : Q (2*n), a (2*n, h) = 1.
The construction uses the continuous cutoff t ↦ max 0 (2*t - 1)
of the symmetrized regular averaging operator.
-/

namespace OMA.Mo134030

open FreeGroup

variable {A : Type}

private noncomputable def finiteTranslation (S : Finset (FreeGroup A)) (a : A) :
    Equiv.Perm ↥S := by
  classical
  let p (x : ↥S) := of a * x.1 ∈ S
  let q (x : ↥S) := (of a)⁻¹ * x.1 ∈ S
  let e : {x // p x} ≃ {x // q x} :=
    { toFun := fun x => ⟨⟨of a * x.1.1, x.2⟩, by simpa [q] using x.1.2⟩
      invFun := fun y => ⟨⟨(of a)⁻¹ * y.1.1, y.2⟩, by simpa [p] using y.1.2⟩
      left_inv := by intro x; apply Subtype.ext; apply Subtype.ext; simp
      right_inv := by intro y; apply Subtype.ext; apply Subtype.ext; simp }
  exact e.extendSubtype

private theorem finiteTranslation_apply (S : Finset (FreeGroup A)) (a : A)
    (x : ↥S) (hx : of a * x.1 ∈ S) :
    (finiteTranslation S a x).1 = of a * x.1 := by
  classical
  unfold finiteTranslation
  exact congrArg Subtype.val (Equiv.extendSubtype_apply_of_mem _ x hx)

private theorem finiteTranslation_inv_apply (S : Finset (FreeGroup A)) (a : A)
    (x : ↥S) (hx : (of a)⁻¹ * x.1 ∈ S) :
    ((finiteTranslation S a)⁻¹ x).1 = (of a)⁻¹ * x.1 := by
  let y : ↥S := ⟨(of a)⁻¹ * x.1, hx⟩
  suffices hy : finiteTranslation S a y = x by
    have h := (Equiv.Perm.inv_def (finiteTranslation S a)) ▸
      (finiteTranslation S a).symm_apply_eq.mpr hy.symm
    exact congrArg Subtype.val h
  apply Subtype.ext
  rw [finiteTranslation_apply S a y (by simpa [y] using x.2)]
  simp [y]

private theorem mk_cons_eq_letter (a : A) (b : Bool) (w : List (A × Bool)) :
    mk ((a,b) :: w) = (if b then of a else (of a)⁻¹) * mk w := by
  cases b <;> simp [of, inv_mk, invRev, mul_mk]

private noncomputable def wordPath [DecidableEq (FreeGroup A)] :
    List (A × Bool) → Finset (FreeGroup A)
  | [] => {1}
  | l :: w => insert (mk (l :: w)) (wordPath w)

private theorem mk_mem_wordPath [DecidableEq (FreeGroup A)] (w : List (A × Bool)) :
    mk w ∈ wordPath w := by
  cases w with
  | nil => change (1 : FreeGroup A) ∈ {1}; simp
  | cons l w => simp [wordPath]

private theorem one_mem_wordPath [DecidableEq (FreeGroup A)] (w : List (A × Bool)) :
    (1 : FreeGroup A) ∈ wordPath w := by
  induction w with
  | nil => simp [wordPath]
  | cons l w ih => exact Finset.mem_insert_of_mem ih

private theorem lift_finiteTranslation [DecidableEq (FreeGroup A)]
    (S : Finset (FreeGroup A)) (w : List (A × Bool)) (hS : wordPath w ⊆ S) :
    ((FreeGroup.lift (finiteTranslation S) (mk w)) ⟨1, hS (one_mem_wordPath w)⟩).1 = mk w := by
  induction w with
  | nil => change ((FreeGroup.lift (finiteTranslation S) 1) _).1 = 1; simp
  | cons l w ih =>
    obtain ⟨a,b⟩ := l
    have hw : wordPath w ⊆ S := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have hv := ih hw
    have hc := hS (mk_mem_wordPath ((a,b) :: w))
    cases b <;> rw [mk_cons_eq_letter] at hc ⊢ <;>
      simp only [Bool.false_eq_true, if_false, if_true, _root_.map_mul, _root_.map_inv,
        lift_apply_of, Equiv.Perm.mul_apply] <;>
      first
      | rw [finiteTranslation_inv_apply, hv]
        simpa only [hv, Bool.false_eq_true, if_false] using hc
      | rw [finiteTranslation_apply, hv]
        simpa only [hv, if_true] using hc

private theorem freeGroup_residuallyFinite (A : Type) : Group.ResiduallyFinite (FreeGroup A) := by
  classical
  apply Group.residuallyFinite_of_forall_exists_finite_monoidHom
  intro g hg
  let w := g.toWord
  let S := wordPath w
  refine ⟨Equiv.Perm ↥S, inferInstance, inferInstance, FreeGroup.lift (finiteTranslation S), ?_⟩
  intro h
  have hmk : mk w = g := mk_toWord
  have hv := lift_finiteTranslation S w (Finset.Subset.refl S)
  rw [hmk, h] at hv
  exact hg hv.symm

end OMA.Mo134030
open CategoryTheory Filter Set Topology
open scoped OnePoint ENNReal InnerProductSpace Polynomial

namespace OMA.Mo134030

section Spectral



private def cutoff (t : ℝ) : ℝ := max 0 (2 * t - 1)

private theorem cutoff_continuous : Continuous cutoff := by
  unfold cutoff
  fun_prop

private theorem cutoff_eq_zero {t : ℝ} (ht : ‖t‖ ≤ 1 / 2) : cutoff t = 0 := by
  unfold cutoff
  rw [max_eq_left]
  have := (Real.le_norm_self t).trans ht
  linarith

private theorem cutoff_one : cutoff 1 = 1 := by norm_num [cutoff]

private theorem exists_cutoff_poly {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ[X], ∀ t : ℝ, ‖t‖ ≤ 1 → ‖cutoff t - p.eval t‖ < δ := by
  let K : Set ℝ := Icc (-1) 1
  letI : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
  let f : C(K, ℝ) := ⟨cutoff ∘ Subtype.val, cutoff_continuous.comp continuous_subtype_val⟩
  have h : f ∈ closure (polynomialFunctions K : Set C(K, ℝ)) := by
    change f ∈ (polynomialFunctions K).topologicalClosure
    rw [polynomialFunctions.topologicalClosure]
    trivial
  obtain ⟨g, hg, hdist⟩ := Metric.mem_closure_iff.mp h δ hδ
  obtain ⟨p, _, rfl⟩ := hg
  refine ⟨p, fun t ht => ?_⟩
  let t' : K := ⟨t, abs_le.mp ht⟩
  have h1 := ContinuousMap.dist_apply_le_dist (f := f)
    (g := Polynomial.toContinuousMapOnAlgHom K p) t'
  rw [dist_eq_norm] at h1
  exact h1.trans_lt hdist

private noncomputable abbrev spectralCutoff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] (T : H →L[ℂ] H) :=
  cfc cutoff T

private theorem cutoff_aeval_norm_sub {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : H →L[ℂ] H) (hT : IsSelfAdjoint T) (hT1 : ‖T‖ ≤ 1)
    (p : ℝ[X]) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : ∀ t : ℝ, ‖t‖ ≤ 1 → ‖cutoff t - p.eval t‖ ≤ δ) :
    ‖cfc cutoff T - Polynomial.aeval T p‖ ≤ δ := by
  rw [← cfc_polynomial p T hT, ← cfc_sub cutoff (fun x => p.eval x) T
    cutoff_continuous.continuousOn p.continuous.continuousOn]
  exact norm_cfc_le hδ fun t ht => hp t ((spectrum.norm_le_norm_of_mem ht).trans hT1)

private theorem cutoff_operator_eq_zero {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1 / 2) : cfc cutoff T = 0 := by
  calc
    cfc cutoff T = cfc (fun _ : ℝ => 0) T := cfc_congr fun t ht =>
      cutoff_eq_zero ((spectrum.norm_le_norm_of_mem ht).trans hT)
    _ = 0 := cfc_zero ℝ T


end Spectral

section Hilbert



private noncomputable abbrev Hilb (I : Type*) := lp (fun _ : I => ℂ) 2

private theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

private noncomputable def reindex {I : Type*} (e : Equiv.Perm I) :
    Hilb I ≃ₗᵢ[ℂ] Hilb I where
  toFun x := ⟨fun i => x (e.symm i),
    memℓp_gen (e.symm.summable_iff.mpr (x.2.summable two_toReal_pos))⟩
  invFun x := ⟨fun i => x (e i),
    memℓp_gen (e.summable_iff.mpr (x.2.summable two_toReal_pos))⟩
  left_inv x := by ext i; exact congrArg (fun j => x j) (e.symm_apply_apply i)
  right_inv x := by ext i; exact congrArg (fun j => x j) (e.apply_symm_apply i)
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl
  norm_map' x := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact e.symm.tsum_eq (fun i => ‖x i‖ ^ (2 : ℝ≥0∞).toReal)

private noncomputable def translation {G : Type*} [Group G] (g : G) :
    Hilb G →L[ℂ] Hilb G :=
  (reindex (Equiv.mulLeft g)).toLinearIsometry.toContinuousLinearMap

private theorem translation_apply {G : Type*} [Group G] (g : G) (x : Hilb G) (i : G) :
    translation g x i = x (g⁻¹ * i) := rfl

private theorem translation_norm_map {G : Type*} [Group G] (g : G) (x : Hilb G) :
    ‖translation g x‖ = ‖x‖ := (reindex (Equiv.mulLeft g)).norm_map x

private theorem translation_star {G : Type*} [Group G] (g : G) :
    star (translation g) = translation g⁻¹ := by
  change (reindex (Equiv.mulLeft g) : Hilb G →L[ℂ] Hilb G).adjoint = _
  rw [LinearIsometryEquiv.adjoint_eq_symm]
  apply ContinuousLinearMap.ext
  intro x
  apply lp.ext
  funext i
  simp only [translation_apply, inv_inv]
  rfl

private noncomputable def cut {I : Type*} (A : Set I) (x : Hilb I) : Hilb I := by
  classical
  exact ⟨A.indicator (fun i => x i), x.2.norm.mono fun i => by
    by_cases hi : i ∈ A <;> simp [Set.indicator, hi]⟩

private theorem cut_apply {I : Type*} (A : Set I) (x : Hilb I) (i : I) :
    cut A x i = A.indicator (fun j => x j) i := rfl

private theorem cut_norm_le {I : Type*} (A : Set I) (x : Hilb I) :
    ‖cut A x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  intro i
  classical
  by_cases hi : i ∈ A <;> simp [cut_apply, Set.indicator, hi]

private theorem cut_add_cut_compl {I : Type*} (A : Set I) (x : Hilb I) :
    cut A x + cut Aᶜ x = x := by
  apply lp.ext
  funext i
  classical
  by_cases hi : i ∈ A <;> simp [cut_apply, Set.indicator, hi]

private theorem l2_norm_sum_sq {I J : Type*} [Fintype J] (v : J → Hilb I)
    (h : Pairwise fun j k => Disjoint (Function.support (v j)) (Function.support (v k))) :
    ‖∑ j, v j‖ ^ 2 = ∑ j, ‖v j‖ ^ 2 := by
  classical
  have hp : ∀ j k, j ≠ k → ⟪v j, v k⟫_ℂ = 0 := by
    intro j k hjk
    rw [lp.inner_eq_tsum]
    have hh : ∀ i, ⟪v j i, v k i⟫_ℂ = 0 := by
      intro i
      by_cases hi : v j i = 0
      · simp [hi]
      · have hk : v k i = 0 := by
          by_contra hk
          exact (Set.disjoint_left.mp (h hjk)) hi hk
        simp [hk]
    rw [tsum_congr hh, tsum_zero]
  have he : ⟪∑ j, v j, ∑ j, v j⟫_ℂ = ∑ j, ⟪v j, v j⟫_ℂ := by
    simp only [sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun j hj => Finset.sum_eq_single_of_mem j hj
      fun k hk hkj => hp k j hkj
  have hh (z : Hilb I) : ⟪z, z⟫_ℂ = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]
    exact inner_self_eq_norm_sq_to_K z
  simp only [hh] at he
  exact_mod_cast he

private theorem norm_sum_le_four {E : Type*} [NormedAddCommGroup E]
    (v : Fin 16 → E) {r : ℝ} (hr : 0 ≤ r) (h : ∑ j, ‖v j‖ ^ 2 ≤ r ^ 2) :
    ‖∑ j, v j‖ ≤ 4 * r := by
  have hs : (∑ j, ‖v j‖) ^ 2 ≤ 16 * r ^ 2 := by
    have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (1 : ℝ))
      (fun j : Fin 16 => ‖v j‖)
    simp at hc
    exact hc.trans (by gcongr)
  have hsum : 0 ≤ ∑ j, ‖v j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hl : ∑ j, ‖v j‖ ≤ 4 * r := by nlinarith
  exact (norm_sum_le _ _).trans hl

private abbrev Free := FreeGroup (Fin 16)

private noncomputable def freeAverage : Hilb Free →L[ℂ] Hilb Free :=
  (1 / 16 : ℝ) • ∑ j : Fin 16, translation (FreeGroup.of j)

private theorem freeAverage_gap : ‖freeAverage‖ ≤ 1 / 2 := by
  classical
  let A (j : Fin 16) := FreeGroup.startsWith (j, false)
  let B (j : Fin 16) := FreeGroup.startsWith (j, true)
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  let a (j : Fin 16) := translation (FreeGroup.of j) (cut (A j) x)
  let b (j : Fin 16) := translation (FreeGroup.of j) (cut (A j)ᶜ x)
  have hA (j : Fin 16) : Function.support (cut (A j) x) ⊆ A j := by
    intro i hi
    by_contra hni
    exact hi (by simp [cut_apply, hni])
  have hB (j : Fin 16) : Function.support (b j) ⊆ B j := by
    intro i hi
    change cut (A j)ᶜ x ((FreeGroup.of j)⁻¹ * i) ≠ 0 at hi
    rw [cut_apply] at hi
    have hpre : (FreeGroup.of j)⁻¹ * i ∉ A j := by
      intro hc
      exact hi (Set.indicator_of_notMem (by simpa using hc) _)
    have hword := FreeGroup.startsWith_mk_mul (w := (j, true)) ((FreeGroup.of j)⁻¹ * i) hpre
    change FreeGroup.of j * ((FreeGroup.of j)⁻¹ * i) ∈ B j at hword
    simpa only [mul_inv_cancel_left] using hword
  have hAd {j k : Fin 16} (hjk : j ≠ k) : Disjoint (A j) (A k) :=
    FreeGroup.startsWith.disjoint_iff_ne.mpr (fun h => hjk (congrArg Prod.fst h))
  have hBd {j k : Fin 16} (hjk : j ≠ k) : Disjoint (B j) (B k) :=
    FreeGroup.startsWith.disjoint_iff_ne.mpr (fun h => hjk (congrArg Prod.fst h))
  have ha : Pairwise fun j k => Disjoint (Function.support (cut (A j) x))
      (Function.support (cut (A k) x)) := fun j k hjk => (hAd hjk).mono (hA j) (hA k)
  have hb : Pairwise fun j k => Disjoint (Function.support (b j)) (Function.support (b k)) :=
    fun j k hjk => (hBd hjk).mono (hB j) (hB k)
  have ha_bound : ‖∑ j, a j‖ ≤ 4 * ‖x‖ := by
    apply norm_sum_le_four _ (norm_nonneg _)
    change (∑ j, ‖translation (FreeGroup.of j) (cut (A j) x)‖ ^ 2) ≤ ‖x‖ ^ 2
    simp only [translation_norm_map, ← l2_norm_sum_sq _ ha]
    gcongr
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro i
    simp only [lp.coeFn_sum, Finset.sum_apply, cut_apply]
    by_cases he : ∃ j, i ∈ A j
    · obtain ⟨j, hj⟩ := he
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (fun k _ hkj => by
        exact Set.indicator_of_notMem
          ((hAd hkj).notMem_of_mem_right hj) _)]
      simp [hj]
    · push_neg at he
      simp [Set.indicator_of_notMem (he _), he]
  have hb_bound : ‖∑ j, b j‖ ≤ 4 * ‖x‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (∑ j, b j)), l2_norm_sum_sq _ hb]
    apply (Real.sqrt_le_iff).2
    refine ⟨by positivity, ?_⟩
    calc
      ∑ j, ‖b j‖ ^ 2 ≤ ∑ _j : Fin 16, ‖x‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        change ‖translation (FreeGroup.of j) (cut (A j)ᶜ x)‖ ^ 2 ≤ ‖x‖ ^ 2
        rw [translation_norm_map]
        gcongr
        exact cut_norm_le _ _
      _ = (4 * ‖x‖) ^ 2 := by simp; ring
  have hsum : (∑ j : Fin 16, translation (FreeGroup.of j) x) = (∑ j, a j) + ∑ j, b j := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    change translation (FreeGroup.of j) x =
      translation (FreeGroup.of j) (cut (A j) x) + translation (FreeGroup.of j) (cut (A j)ᶜ x)
    rw [← map_add, cut_add_cut_compl]
  simp only [freeAverage, ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs]
  norm_num
  rw [hsum]
  have h := (norm_add_le (∑ j, a j) (∑ j, b j)).trans (add_le_add ha_bound hb_bound)
  linarith


end Hilbert

section FiniteModels



private structure QuotientSequence (G : Type) [Group G] where
  carrier : ℕ → Type
  [group : ∀ n, Group (carrier n)]
  finite : ∀ n, Finite (carrier n)
  q : ∀ n, G →* carrier n
  onto : ∀ n, Function.Surjective (q n)
  separates : ∀ g h : G, g ≠ h → ∀ᶠ n : ℕ in atTop, q n g ≠ q n h

section Quotients
variable {G : Type} [Group G] [Encodable G] [Group.ResiduallyFinite G]

private noncomputable def separate (g : G) : FiniteIndexNormalSubgroup G :=
  by
    classical
    exact if h : g = 1 then FiniteIndexNormalSubgroup.ofSubgroup (⊤ : Subgroup G)
      else (Group.exists_finiteIndexNormalSubgroup_notMem g h).choose

private theorem separate_notMem (g : G) (h : g ≠ 1) : g ∉ separate g := by
  unfold separate
  rw [dif_neg h]
  exact (Group.exists_finiteIndexNormalSubgroup_notMem g h).choose_spec

private noncomputable def inputAt (G : Type) [Group G] [Encodable G] (n : ℕ) : G :=
  (Encodable.decode n).getD 1

private noncomputable def normalAt (G : Type) [Group G] [Encodable G]
    [Group.ResiduallyFinite G] (n : ℕ) : FiniteIndexNormalSubgroup G :=
  separate (inputAt G n)

private noncomputable def tupleProjection (G : Type) [Group G] [Encodable G]
    [Group.ResiduallyFinite G] (n : ℕ) :
    G →* (∀ i : Fin n, G ⧸ (normalAt G i).toSubgroup) where
  toFun g i := QuotientGroup.mk' _ g
  map_one' := funext fun i => map_one (QuotientGroup.mk' (normalAt G i).toSubgroup)
  map_mul' x y := funext fun i => map_mul (QuotientGroup.mk' (normalAt G i).toSubgroup) x y

private noncomputable def quotientSequence (G : Type) [Group G] [Encodable G]
    [Group.ResiduallyFinite G] : QuotientSequence G where
  carrier n := (tupleProjection G n).range
  group _ := inferInstance
  finite _ := inferInstance
  q n := (tupleProjection G n).rangeRestrict
  onto n := by
    rintro ⟨y,g,hg⟩
    exact ⟨g, Subtype.ext hg⟩
  separates g h hgh := by
    have hne : g * h⁻¹ ≠ 1 := fun heq => hgh (mul_inv_eq_one.mp heq)
    filter_upwards [eventually_gt_atTop (Encodable.encode (g * h⁻¹))] with n hn heq
    let i : Fin n := ⟨Encodable.encode (g * h⁻¹), hn⟩
    have hh := congrArg (fun z : (tupleProjection G n).range => z.1 i) heq
    change QuotientGroup.mk' (normalAt G i).toSubgroup g =
      QuotientGroup.mk' (normalAt G i).toSubgroup h at hh
    have h1 : QuotientGroup.mk' (normalAt G i).toSubgroup (g * h⁻¹) = 1 := by
      rw [map_mul, map_inv, hh, mul_inv_cancel]
    have hm : g * h⁻¹ ∈ (normalAt G i).toSubgroup := QuotientGroup.eq_one_iff _ |>.mp h1
    have he : inputAt G i = g * h⁻¹ := by simp [inputAt, i]
    have hm' : g * h⁻¹ ∈ (separate (g * h⁻¹)).toSubgroup := by
      simpa only [normalAt, he] using hm
    exact separate_notMem _ hne hm'

end Quotients

section Representatives
variable {G H : Type} [Group G] [Group H] [Encodable G]

private theorem exists_encoded_preimage (q : G →* H) (ho : Function.Surjective q) (a : H) :
    ∃ n : ℕ, ∃ g : G, Encodable.encode g = n ∧ q g = a := by
  obtain ⟨g, hg⟩ := ho a
  exact ⟨Encodable.encode g, g, rfl, hg⟩

private noncomputable def representative (q : G →* H) (ho : Function.Surjective q) (a : H) : G := by
  classical
  exact (Nat.find_spec (exists_encoded_preimage q ho a)).choose

private theorem representative_spec (q : G →* H) (ho : Function.Surjective q) (a : H) :
    q (representative q ho a) = a ∧
      ∀ g : G, q g = a → Encodable.encode (representative q ho a) ≤ Encodable.encode g := by
  classical
  have hs := (Nat.find_spec (exists_encoded_preimage q ho a)).choose_spec
  change Encodable.encode (representative q ho a) = _ ∧
    q (representative q ho a) = a at hs
  refine ⟨hs.2, fun g hg => ?_⟩
  rw [hs.1]
  exact Nat.find_min' (exists_encoded_preimage q ho a) ⟨g, rfl, hg⟩

end Representatives

section Bundle
variable {G : Type} [Group G] [Encodable G] (Q : QuotientSequence G)
local instance (n : ℕ) : Group (Q.carrier n) := Q.group n

private structure FiberModel (G : Type) [Group G] where
  carrier : Type
  [group : Group carrier]
  proj : G →* carrier
  onto : Function.Surjective proj

private def identityModel (G : Type) [Group G] : FiberModel G :=
  { carrier := G, group := inferInstance, proj := MonoidHom.id G, onto := Function.surjective_id }

private def quotientModel (n : ℕ) : FiberModel G :=
  { carrier := Q.carrier n, group := Q.group n, proj := Q.q n, onto := Q.onto n }

private def mixedData : OnePoint ℕ → FiberModel G
  | OnePoint.infty => identityModel G
  | OnePoint.some n => if n % 2 = 0 then quotientModel Q n else identityModel G

private theorem mixedData_even {n : ℕ} (hn : n % 2 = 0) :
    mixedData Q (n : OnePoint ℕ) = quotientModel Q n := if_pos hn

private theorem mixedData_odd {n : ℕ} (hn : n % 2 ≠ 0) :
    mixedData Q (n : OnePoint ℕ) = identityModel G := if_neg hn

private abbrev mixedFiber (x : OnePoint ℕ) := (mixedData Q x).carrier

local instance (x : OnePoint ℕ) : Group (mixedFiber Q x) := (mixedData Q x).group

private abbrev mixedProj (x : OnePoint ℕ) : G →* mixedFiber Q x := (mixedData Q x).proj

private theorem mixedProj_onto (x : OnePoint ℕ) : Function.Surjective (mixedProj Q x) :=
  (mixedData Q x).onto

private theorem mixedProj_separates (g h : G) (hne : g ≠ h) :
    ∀ᶠ n : ℕ in atTop, mixedProj Q n g ≠ mixedProj Q n h := by
  filter_upwards [Q.separates g h hne] with n hQ
  let P (W : FiberModel G) := W.proj g ≠ W.proj h
  change P (mixedData Q n)
  by_cases hn : n % 2 = 0
  · rw [mixedData_even Q hn]
    exact hQ
  · rw [mixedData_odd Q hn]
    exact hne

private theorem representative_eventually (g : G) :
    ∀ᶠ n : ℕ in atTop, representative (mixedProj Q n) (mixedProj_onto Q n) (mixedProj Q n g) = g := by
  let S := {h : G | Encodable.encode h ≤ Encodable.encode g}
  have hS : S.Finite := (Set.finite_Iic _).preimage Encodable.encode_injective.injOn
  have hsep : ∀ h ∈ S, ∀ᶠ n : ℕ in atTop, mixedProj Q n h = mixedProj Q n g → h = g := by
    intro h _
    by_cases he : h = g
    · exact Eventually.of_forall (fun _ _ => he)
    · filter_upwards [mixedProj_separates Q h g he] with n hn hng
      exact (hn hng).elim
  filter_upwards [hS.eventually_all.mpr hsep] with n hn
  have hs := representative_spec (mixedProj Q n) (mixedProj_onto Q n) (mixedProj Q n g)
  exact hn _ (hs.2 g rfl) hs.1

private theorem representative_id (g : G) :
    representative (MonoidHom.id G) Function.surjective_id g = g :=
  (representative_spec (MonoidHom.id G) Function.surjective_id g).1

end Bundle


end FiniteModels



open OMA.S_mo_134030

section CoefficientLimits

variable {X : Type*} [Groupoid X]

private noncomputable def matrixEntry
    (f : OMA.S_mo_134030.Arrow X → ℂ) (x : X)
    (ξ η : FiniteUnitBall (SourceFiber x)) : ℂ :=
  η.1.sum (fun g a => ξ.1.sum (fun h b =>
    star a * f ⟨h.1, g.1, Groupoid.inv h.2 ≫ g.2⟩ * b))

private theorem matrixEntry_le (f : OMA.S_mo_134030.Arrow X → ℂ) (x : X)
    (ξ η : FiniteUnitBall (SourceFiber x)) :
    (↑‖matrixEntry f x ξ η‖₊ : ℝ≥0∞) ≤ reducedNorm f := by
  unfold reducedNorm
  exact le_iSup_of_le x (le_iSup_of_le ξ (le_iSup_of_le η le_rfl))

private theorem coefficient_le (f : OMA.S_mo_134030.Arrow X → ℂ) (g : OMA.S_mo_134030.Arrow X) :
    (↑‖f g‖₊ : ℝ≥0∞) ≤ reducedNorm f := by
  classical
  let unit (h : SourceFiber g.1) : FiniteUnitBall (SourceFiber g.1) :=
    ⟨Finsupp.single h 1, by simp [Finsupp.sum_single_index]⟩
  have h := matrixEntry_le f g.1 (unit ⟨g.1, 𝟙 g.1⟩) (unit g.2)
  simpa [matrixEntry, unit, Finsupp.sum_single_index, Groupoid.inv_eq_inv, IsIso.inv_id] using h

private theorem matrixEntry_tendsto {f : ℕ → OMA.S_mo_134030.Arrow X → ℂ}
    {a : OMA.S_mo_134030.Arrow X → ℂ} (h : ∀ g, Tendsto (fun n => f n g) atTop (𝓝 (a g)))
    (x : X) (ξ η : FiniteUnitBall (SourceFiber x)) :
    Tendsto (fun n => matrixEntry (f n) x ξ η) atTop (𝓝 (matrixEntry a x ξ η)) := by
  unfold matrixEntry Finsupp.sum
  exact tendsto_finset_sum _ fun g _ => tendsto_finset_sum _ fun k _ =>
    (tendsto_const_nhds.mul (h _)).mul tendsto_const_nhds

private theorem pointwiseLimit_mem_reducedCStar [TopologicalSpace (OMA.S_mo_134030.Arrow X)]
    (s : ℕ → OMA.S_mo_134030.Arrow X → ℂ) (d : ℕ → ℝ)
    (hd : ∀ n, 0 ≤ d n) (hdl : Tendsto d atTop (𝓝 0))
    (hs : ∀ n, compactlySupportedContinuous (s n))
    (hC : ∀ m n, reducedNorm (s m - s n) ≤ ENNReal.ofReal (d m + d n)) :
    ∃ a : ReducedCStar X, ∀ g, Tendsto (fun n => s n g) atTop (𝓝 (a.1 g)) := by
  classical
  have hc (g : OMA.S_mo_134030.Arrow X) : CauchySeq (fun n => s n g) := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    have hl : ∀ᶠ n in atTop, d n < ε / 2 := hdl.eventually (gt_mem_nhds (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hl
    refine ⟨N, fun n hn => ?_⟩
    have hh := (coefficient_le (s n - s N) g).trans (hC n N)
    rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_le_ofReal_iff (add_nonneg (hd n) (hd N))] at hh
    rw [dist_eq_norm]
    change ‖s n g - s N g‖ ≤ _ at hh
    linarith [hN n hn, hN N le_rfl]
  choose a ha using fun g => cauchySeq_tendsto_of_complete (hc g)
  refine ⟨⟨a, ?_⟩, ha⟩
  intro ε hε
  obtain ⟨n, hn⟩ := (hdl.eventually (gt_mem_nhds hε)).exists
  refine ⟨s n, hs n, lt_of_le_of_lt ?_ ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hn)⟩
  unfold reducedNorm
  refine iSup_le fun x => iSup_le fun ξ => iSup_le fun η => ?_
  change (↑‖matrixEntry (a - s n) x ξ η‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal (d n)
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_le_ofReal_iff (hd n)]
  have ht := (matrixEntry_tendsto (f := fun m => s m - s n) (a := a - s n)
    (fun g => (ha g).sub tendsto_const_nhds) x ξ η).norm
  have hdlim : Tendsto (fun m => d m + d n) atTop (𝓝 (d n)) := by
    simpa only [zero_add] using hdl.add (tendsto_const_nhds (x := d n))
  apply le_of_tendsto_of_tendsto' ht hdlim
  · intro m
    have h := (matrixEntry_le (s m - s n) x ξ η).trans (hC m n)
    rwa [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_le_ofReal_iff (add_nonneg (hd m) (hd n))] at h

end CoefficientLimits

private structure BundleData (G : Type) [Group G] where
  fiber : OnePoint ℕ → Type
  [fiberGroup : ∀ x, Group (fiber x)]
  proj : ∀ x, G →* fiber x
  rep : ∀ x, fiber x → G
  proj_rep : ∀ x h, proj x (rep x h) = h
  rep_proj_infty : ∀ g, rep OnePoint.infty (proj OnePoint.infty g) = g
  rep_proj_eventually : ∀ g, ∀ᶠ n : ℕ in atTop, rep n (proj n g) = g

variable {G : Type} [Group G] (D : BundleData G)

local instance (x : OnePoint ℕ) : Group (D.fiber x) := D.fiberGroup x

private abbrev BundleUnit (_ : BundleData G) := OnePoint ℕ

local instance bundleGroupoid : Groupoid (BundleUnit D) where
  Hom x y := {a : D.fiber x // x = y}
  id x := ⟨1, rfl⟩
  comp f g := ⟨f.2.symm ▸ g.1 * f.1, f.2.trans g.2⟩
  id_comp := by
    intro x y f
    apply Subtype.ext
    simp
  comp_id := by
    intro x y f
    obtain ⟨f, rfl⟩ := f
    apply Subtype.ext
    simp
  assoc := by
    intro x y z w f g h
    obtain ⟨f, rfl⟩ := f
    obtain ⟨g, rfl⟩ := g
    obtain ⟨h, rfl⟩ := h
    apply Subtype.ext
    exact (mul_assoc h g f).symm
  inv f := ⟨f.2 ▸ f.1⁻¹, f.2.symm⟩
  inv_comp := by
    intro x y f
    obtain ⟨f, rfl⟩ := f
    apply Subtype.ext
    exact mul_inv_cancel f
  comp_inv := by
    intro x y f
    obtain ⟨f, rfl⟩ := f
    apply Subtype.ext
    exact inv_mul_cancel f

private def mkArrow (x : BundleUnit D) (g : D.fiber x) : OMA.S_mo_134030.Arrow (BundleUnit D) :=
  ⟨x, x, ⟨g, rfl⟩⟩

private def label (a : OMA.S_mo_134030.Arrow (BundleUnit D)) : G :=
  D.rep a.1 a.2.2.1

private def plot (a : OMA.S_mo_134030.Arrow (BundleUnit D)) : OnePoint ℕ × ULift.{0} G :=
  (a.1, ULift.up (label D a))

private theorem plot_injective : Function.Injective (plot D) := by
  rintro ⟨x,y,g,h⟩ ⟨x',y',g',h'⟩ hp
  subst y
  subst y'
  have hxx : x = x' := congrArg Prod.fst hp
  subst x'
  have he := congrArg (fun z : OnePoint ℕ × ULift.{0} G => D.proj x z.2.down) hp
  change D.proj x (D.rep x g) = D.proj x (D.rep x g') at he
  rw [D.proj_rep, D.proj_rep] at he
  have hgg : g = g' := he
  subst g'
  rfl

local instance : TopologicalSpace (ULift.{0} G) := ⊥
local instance : DiscreteTopology (ULift.{0} G) := ⟨rfl⟩
local instance bundleTopology : TopologicalSpace (OMA.S_mo_134030.Arrow (BundleUnit D)) := TopologicalSpace.induced (plot D) inferInstance

private theorem plot_embedding : IsEmbedding (plot D) :=
  ⟨⟨rfl⟩, plot_injective D⟩

private theorem mem_range_plot (x : OnePoint ℕ) (g : G) :
    (x,ULift.up g) ∈ range (plot D) ↔ D.rep x (D.proj x g) = g := by
  constructor
  · rintro ⟨⟨y,z,h,e⟩, hp⟩
    have hy : y = (show BundleUnit D from x) := congrArg Prod.fst hp
    cases e
    subst y
    have hh : D.rep x h = g := congrArg (fun p : OnePoint ℕ × ULift.{0} G => p.2.down) hp
    rw [← hh, D.proj_rep]
  · intro h
    exact ⟨mkArrow D x (D.proj x g), Prod.ext rfl (congrArg ULift.up h)⟩

private theorem open_rep_proj (g : G) : IsOpen {x | D.rep x (D.proj x g) = g} := by
  let f : OnePoint ℕ → ULift.{0} G := fun x => ULift.up (D.rep x (D.proj x g))
  have hf : Continuous f := by
    apply (OnePoint.continuous_iff_from_nat _).mpr
    rw [show f OnePoint.infty = ULift.up g from congrArg ULift.up (D.rep_proj_infty g)]
    exact (tendsto_congr' ((D.rep_proj_eventually g).mono (fun _ h => congrArg ULift.up h))).mpr
      tendsto_const_nhds
  convert (isOpen_discrete {ULift.up g}).preimage hf using 1
  ext x
  simp [f]

private theorem plot_openEmbedding : IsOpenEmbedding (plot D) := by
  refine ⟨plot_embedding D, ?_⟩
  have hr : range (plot D) = ⋃ g : G, ({x | D.rep x (D.proj x g) = g} ×ˢ {ULift.up g}) := by
    ext ⟨x,⟨g⟩⟩
    rw [mem_range_plot]
    simp
  rw [hr]
  exact isOpen_iUnion fun g => (open_rep_proj D g).prod (isOpen_discrete {ULift.up g})

private theorem plot_openRange_locallyCompact : LocallyCompactSpace (OMA.S_mo_134030.Arrow (BundleUnit D)) :=
  (plot_openEmbedding D).locallyCompactSpace

private theorem plot_t2 : T2Space (OMA.S_mo_134030.Arrow (BundleUnit D)) :=
  (plot_embedding D).t2Space

private def sectionArrow (g : G) (x : OnePoint ℕ) : OMA.S_mo_134030.Arrow (BundleUnit D) :=
  mkArrow D x (D.proj x g)

private theorem sectionArrow_label (a : OMA.S_mo_134030.Arrow (BundleUnit D)) :
    sectionArrow D (label D a) a.1 = a := by
  obtain ⟨x,y,g,h⟩ := a
  subst y
  change mkArrow D x (D.proj x (D.rep x g)) = _
  rw [D.proj_rep]
  rfl

private theorem sectionArrow_continuous (g : G) : Continuous (sectionArrow D g) := by
  apply (plot_embedding D).continuous_iff.mpr
  apply continuous_id.prodMk
  apply (OnePoint.continuous_iff_from_nat _).mpr
  change Tendsto (fun n : ℕ => ULift.up (D.rep n (D.proj n g))) atTop
    (𝓝 (ULift.up (D.rep OnePoint.infty (D.proj OnePoint.infty g))))
  rw [D.rep_proj_infty]
  exact (tendsto_congr' ((D.rep_proj_eventually g).mono (fun _ h => congrArg ULift.up h))).mpr
    tendsto_const_nhds

private theorem source_local : IsLocalHomeomorph (fun a : OMA.S_mo_134030.Arrow (BundleUnit D) => a.1) := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro a
  let U := (fun b => (plot D b).2) ⁻¹' {(plot D a).2}
  have hopen : IsOpen U := (isOpen_discrete _).preimage
    (continuous_snd.comp (plot_embedding D).continuous)
  refine ⟨U, hopen.mem_nhds rfl, ?_⟩
  let e : U ≃ₜ {x : OnePoint ℕ // D.rep x (D.proj x (label D a)) = label D a} :=
    { toFun := fun b => ⟨b.1.1, by
        have hb : label D b.1 = label D a := ULift.up.inj b.2
        change label D (sectionArrow D (label D a) b.1.1) = label D a
        rw [← hb, sectionArrow_label]⟩
      invFun := fun x => ⟨sectionArrow D (label D a) x, congrArg ULift.up x.2⟩
      left_inv := fun b => Subtype.ext (by
        have hb : label D b.1 = label D a := ULift.up.inj b.2
        change sectionArrow D (label D a) b.1.1 = b.1
        rw [← hb, sectionArrow_label])
      right_inv := fun x => Subtype.ext rfl
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact (continuous_fst.comp (plot_embedding D).continuous).comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact (sectionArrow_continuous D _).comp continuous_subtype_val }
  exact ((open_rep_proj D (label D a)).isOpenEmbedding_subtypeVal).comp e.isOpenEmbedding

private theorem label_continuous : Continuous (fun a => ULift.up (label D a)) :=
  continuous_snd.comp (plot_embedding D).continuous

private theorem label_eventually (a : OMA.S_mo_134030.Arrow (BundleUnit D)) :
    ∀ᶠ b in 𝓝 a, label D b = label D a :=
  ((label_continuous D).continuousAt.eventually
    ((isOpen_discrete {ULift.up (label D a)}).mem_nhds rfl)).mono
      (fun _ h => ULift.up.inj h)

private theorem arrowInv_as_section (a : OMA.S_mo_134030.Arrow (BundleUnit D)) :
    arrowInv a = sectionArrow D (label D a)⁻¹ a.1 := by
  rcases a with ⟨x, y, g, e⟩
  subst y
  change mkArrow D x g⁻¹ = mkArrow D x (D.proj x (D.rep x g)⁻¹)
  rw [map_inv, D.proj_rep]

private theorem arrowComp_as_section
    (p : {p : OMA.S_mo_134030.Arrow (BundleUnit D) ×
      OMA.S_mo_134030.Arrow (BundleUnit D) // p.1.2.1 = p.2.1}) :
    arrowComp p = sectionArrow D (label D p.1.2 * label D p.1.1) p.1.1.1 := by
  rcases p with ⟨⟨⟨x, y, g, hg⟩, ⟨z, w, h, hh⟩⟩, he⟩
  change y = z at he
  subst y
  subst w
  subst z
  simp only [arrowComp, eqToHom_refl, Category.id_comp, Category.comp_id]
  change mkArrow D x (h * g) = mkArrow D x (D.proj x (D.rep x h * D.rep x g))
  rw [map_mul, D.proj_rep, D.proj_rep]

private theorem bundle_etale : Etale (BundleUnit D) where
  source_localHomeomorph := source_local D
  unit_continuous := by
    have heq : arrowId (X := BundleUnit D) = sectionArrow D (1 : G) := by
      funext x
      change mkArrow D x 1 = mkArrow D x (D.proj x 1)
      rw [map_one]
    rw [heq]
    exact sectionArrow_continuous D _
  inverse_continuous := by
    rw [continuous_iff_continuousAt]
    intro a
    have hc := (sectionArrow_continuous D (label D a)⁻¹).comp
      (continuous_fst.comp (plot_embedding D).continuous)
    apply hc.continuousAt.congr
    filter_upwards [label_eventually D a] with b hb
    rw [arrowInv_as_section, hb]
    rfl
  composition_continuous := by
    rw [continuous_iff_continuousAt]
    intro p
    have hfst : Continuous (fun q : {p : OMA.S_mo_134030.Arrow (BundleUnit D) ×
        OMA.S_mo_134030.Arrow (BundleUnit D) // p.1.2.1 = p.2.1} => q.1.1) :=
      continuous_fst.comp continuous_subtype_val
    have hsnd : Continuous (fun q : {p : OMA.S_mo_134030.Arrow (BundleUnit D) ×
        OMA.S_mo_134030.Arrow (BundleUnit D) // p.1.2.1 = p.2.1} => q.1.2) :=
      continuous_snd.comp continuous_subtype_val
    have hc := (sectionArrow_continuous D (label D p.1.2 * label D p.1.1)).comp
      ((continuous_fst.comp (plot_embedding D).continuous).comp hfst)
    apply hc.continuousAt.congr
    filter_upwards [hfst.continuousAt.eventually (label_eventually D p.1.1),
      hsnd.continuousAt.eventually (label_eventually D p.1.2)] with q hq₁ hq₂
    rw [arrowComp_as_section, hq₁, hq₂]
    rfl



private def sourceFiberEquiv (x : BundleUnit D) : SourceFiber x ≃ D.fiber x where
  toFun g := g.2.1
  invFun g := ⟨x, ⟨g, rfl⟩⟩
  left_inv := by
    rintro ⟨y,g,h⟩
    subst y
    rfl
  right_inv _ := rfl

private theorem regular_coefficient (f : OMA.S_mo_134030.Arrow (BundleUnit D) → ℂ)
    (x : BundleUnit D) (g h : SourceFiber x) :
    f ⟨h.1, g.1, Groupoid.inv h.2 ≫ g.2⟩ =
      f (mkArrow D x (sourceFiberEquiv D x g * (sourceFiberEquiv D x h)⁻¹)) := by
  rcases g with ⟨y,g,hy⟩
  rcases h with ⟨z,h,hz⟩
  subst y
  subst z
  rfl

private theorem augmentation_le_reducedNorm
    (f : OMA.S_mo_134030.Arrow (BundleUnit D) → ℂ) (x : BundleUnit D)
    [Fintype (D.fiber x)] :
    (↑‖∑ h : D.fiber x, f (mkArrow D x h)‖₊ : ℝ≥0∞) ≤ reducedNorm f := by
  classical
  let e := sourceFiberEquiv D x
  letI : Fintype (SourceFiber x) := Fintype.ofEquiv (D.fiber x) e.symm
  let N := Fintype.card (SourceFiber x)
  have hN : 0 < (N : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨e.symm 1⟩)
  let r := (Real.sqrt (N : ℝ))⁻¹
  have hr : 0 ≤ r := by positivity
  have hr2 : (N : ℝ) * r ^ 2 = 1 := by
    dsimp [r]
    rw [inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  let c : ℂ := r
  let v : SourceFiber x →₀ ℂ := Finsupp.equivFunOnFinite.symm (fun _ => c)
  have hv : ∀ i, v i = c := fun _ => rfl
  let u : FiniteUnitBall (SourceFiber x) := ⟨v, by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [hv, c, Complex.norm_real, Real.norm_of_nonneg hr]
    simpa [N, nsmul_eq_mul] using hr2.le⟩
  let coeff (g h : SourceFiber x) := f ⟨h.1, g.1, Groupoid.inv h.2 ≫ g.2⟩
  have hk (g : SourceFiber x) : ∑ h, coeff g h = ∑ h : D.fiber x, f (mkArrow D x h) := by
    let p := e.trans ((Equiv.inv (D.fiber x)).trans (Equiv.mulLeft (e g)))
    have he := p.sum_comp (fun h => f (mkArrow D x h))
    simp only [p, Equiv.trans_apply, Equiv.inv_apply] at he
    change (∑ h : SourceFiber x, f (mkArrow D x (e g * (e h)⁻¹))) = _ at he
    simpa only [e, coeff, regular_coefficient] using he
  have hu : (u.1.sum (fun g a => u.1.sum (fun h b => star a * coeff g h * b))) =
      ∑ h : D.fiber x, f (mkArrow D x h) := by
    dsimp only [u]
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [hv, show star c = c by simp [c]]
    have he (g : SourceFiber x) :
        v.sum (fun h b => c * coeff g h * b) =
          c * (∑ h : D.fiber x, f (mkArrow D x h)) * c := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [hv, ← Finset.mul_sum, ← Finset.sum_mul, hk]
    simp_rw [he]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc : (N : ℂ) * c ^ 2 = 1 := by
      have he := congrArg (fun t : ℝ => (t : ℂ)) hr2
      push_cast at he
      exact he
    linear_combination hc * (∑ h : D.fiber x, f (mkArrow D x h))
  have hn : (↑‖u.1.sum (fun g a => u.1.sum (fun h b => star a * coeff g h * b))‖₊ : ℝ≥0∞) ≤
      reducedNorm f := by
    unfold reducedNorm
    exact le_iSup_of_le x (le_iSup_of_le u (le_iSup_of_le u le_rfl))
  rwa [hu] at hn


private theorem support_obstruction
    (finite : ∀ n : ℕ, Fintype (D.fiber ((2*n : ℕ) : OnePoint ℕ)))
    (a : ReducedCStar (BundleUnit D))
    (odd_zero : ∀ n : ℕ, ∀ h : D.fiber ((2*n+1 : ℕ) : OnePoint ℕ),
      a.1 (mkArrow D ((2*n+1 : ℕ) : OnePoint ℕ) h) = 0)
    (even_sum : ∀ n : ℕ, letI := finite n
      (∑ h, a.1 (mkArrow D ((2*n : ℕ) : OnePoint ℕ) h) : ℂ) = 1) :
    ∀ s : OMA.S_mo_134030.Arrow (BundleUnit D) → ℂ,
      compactlySupportedContinuous s → tsupport s ⊆ tsupport a.1 →
      ENNReal.ofReal (1/2) ≤ reducedNorm (a.1 - s) := by
  classical
  intro s hs hsub
  have hodd (n : ℕ) (g : G) : s (sectionArrow D g ((2*n+1 : ℕ) : OnePoint ℕ)) = 0 := by
    let U := (fun b : OMA.S_mo_134030.Arrow (BundleUnit D) => b.1) ⁻¹'
      {((2*n+1 : ℕ) : OnePoint ℕ)}
    have hU : IsOpen U := by
      apply IsOpen.preimage (continuous_fst.comp (plot_embedding D).continuous)
      simpa only [image_singleton] using (OnePoint.isOpenMap_coe ({2*n+1} : Set ℕ) (isOpen_discrete _))
    have hAc : Function.support a.1 ⊆ Uᶜ := by
      intro b hb hbu
      have he : b.1 = ((2*n+1 : ℕ) : OnePoint ℕ) := hbu
      have heq := sectionArrow_label D b
      rw [he] at heq
      exact hb (heq ▸ odd_zero n (D.proj _ (label D b)))
    have hcc : tsupport a.1 ⊆ Uᶜ := closure_minimal hAc hU.isClosed_compl
    by_contra hn
    have hb : sectionArrow D g ((2*n+1 : ℕ) : OnePoint ℕ) ∈ tsupport s :=
      subset_closure hn
    exact hcc (hsub hb) rfl
  have hlim (g : G) : Tendsto (fun n : ℕ => s (sectionArrow D g n)) atTop (𝓝 0) := by
    have hc := (OnePoint.continuous_iff_from_nat _).mp
      (hs.1.comp (sectionArrow_continuous D g))
    have ht : Tendsto (fun n : ℕ => 2*n+1) atTop atTop := by
      apply tendsto_atTop_mono (fun n => ?_) tendsto_id
      change n ≤ 2*n+1
      omega
    have hconst : Tendsto (fun n : ℕ => s (sectionArrow D g ((2*n+1 : ℕ) : OnePoint ℕ)))
        atTop (𝓝 (0 : ℂ)) := by
      simpa only [hodd] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℂ)) atTop (𝓝 0))
    have hz := tendsto_nhds_unique (hc.comp ht) hconst
    change s (sectionArrow D g OnePoint.infty) = 0 at hz
    simpa only [Function.comp_apply, hz] using hc
  let L := (((hs.2.image (label_continuous D)).finite_of_discrete).image ULift.down).toFinset
  have hsum := tendsto_finset_sum L
    (fun g _ => (by simpa only [norm_zero] using (hlim g).norm :
      Tendsto (fun n : ℕ => ‖s (sectionArrow D g n)‖) atTop (𝓝 0)))
  have hsmall : ∀ᶠ n : ℕ in atTop, ∑ g ∈ L, ‖s (sectionArrow D g n)‖ < (1/2 : ℝ) := by
    simp only [Finset.sum_const_zero] at hsum
    exact hsum.eventually (gt_mem_nhds (by norm_num))
  obtain ⟨N,hN⟩ := eventually_atTop.mp hsmall
  let x : BundleUnit D := ((2*N : ℕ) : OnePoint ℕ)
  letI : Fintype (D.fiber x) := finite N
  let U : Finset (D.fiber x) := Finset.univ.filter fun h => s (mkArrow D x h) ≠ 0
  have hrep : Function.Injective (D.rep x) := fun h k he => by
    have hh := congrArg (D.proj x) he
    simpa only [D.proj_rep] using hh
  have hUL : U.image (D.rep x) ⊆ L := by
    intro g hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    have hh' : mkArrow D x h ∈ tsupport s := subset_closure (Finset.mem_filter.mp hh).2
    change _ ∈ (((hs.2.image (label_continuous D)).finite_of_discrete).image ULift.down).toFinset
    rw [Set.Finite.mem_toFinset]
    exact ⟨ULift.up (D.rep x h), ⟨mkArrow D x h, hh', rfl⟩, rfl⟩
  have hb : ‖∑ h : D.fiber x, s (mkArrow D x h)‖ < (1/2 : ℝ) := calc
    _ ≤ ∑ h : D.fiber x, ‖s (mkArrow D x h)‖ := norm_sum_le _ _
    _ = ∑ h ∈ U, ‖s (mkArrow D x h)‖ := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro h _ hn
      simp only [U, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hn
      rw [hn, norm_zero]
    _ = ∑ g ∈ U.image (D.rep x), ‖s (sectionArrow D g x)‖ := by
      rw [Finset.sum_image hrep.injOn]
      apply Finset.sum_congr rfl
      intro h _
      change ‖s (mkArrow D x h)‖ = ‖s (mkArrow D x (D.proj x (D.rep x h)))‖
      rw [D.proj_rep]
    _ ≤ ∑ g ∈ L, ‖s (sectionArrow D g x)‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hUL (fun _ _ _ => norm_nonneg _)
    _ < _ := hN _ (by omega)
  have ha : (∑ h : D.fiber x, a.1 (mkArrow D x h)) = 1 := even_sum N
  have he : ‖(∑ h : D.fiber x, (a.1 - s) (mkArrow D x h))‖ ≥ (1/2 : ℝ) := by
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, ha]
    have hh := norm_sub_norm_le (1 : ℂ) (∑ h : D.fiber x, s (mkArrow D x h))
    rw [norm_one] at hh
    linarith
  exact (ENNReal.ofReal_le_ofReal he).trans (by
    have h := augmentation_le_reducedNorm D (a.1 - s) x
    simpa only [← ENNReal.ofReal_coe_nnreal, coe_nnnorm] using h)

open OMA.S_mo_134030


section MixedExample

variable {G : Type} [Group G] [Encodable G] (Q : QuotientSequence G)

private noncomputable def mixedBundle : BundleData G where
  fiber := mixedFiber Q
  fiberGroup x := (mixedData Q x).group
  proj := mixedProj Q
  rep x := @representative G (mixedFiber Q x) _ (mixedData Q x).group _
    (mixedProj Q x) (mixedProj_onto Q x)
  proj_rep x h := (@representative_spec G (mixedFiber Q x) _ (mixedData Q x).group _
    (mixedProj Q x) (mixedProj_onto Q x) h).1
  rep_proj_infty := representative_id
  rep_proj_eventually := representative_eventually Q

private noncomputable def evenFintype (n : ℕ) :
    Fintype ((mixedBundle Q).fiber ((2*n : ℕ) : OnePoint ℕ)) := by
  classical
  haveI : Finite (Q.carrier (2*n)) := Q.finite _
  change Fintype ((mixedData Q ((2*n : ℕ) : OnePoint ℕ)).carrier)
  rw [mixedData_even Q (by omega)]
  exact @Fintype.ofFinite (Q.carrier (2*n)) (Q.finite _)

end MixedExample


open OMA.S_mo_134030

private noncomputable def translationHom (H : Type*) [Group H] :
    H →* (Hilb H →L[ℂ] Hilb H) where
  toFun := translation
  map_one' := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change x ((1 : H)⁻¹ * i) = x i
    simp
  map_mul' g h := by
    apply ContinuousLinearMap.ext
    intro x
    apply lp.ext
    funext i
    change x ((g*h)⁻¹ * i) = x (h⁻¹ * (g⁻¹ * i))
    simp [mul_assoc]


private noncomputable def fiberOperator (x : BundleUnit D) :
    MonoidAlgebra ℝ G →ₐ[ℝ] (Hilb (D.fiber x) →L[ℂ] Hilb (D.fiber x)) :=
  MonoidAlgebra.lift ℝ _ G ((translationHom (D.fiber x)).comp (D.proj x))

private noncomputable def bundleCoefficient (z : MonoidAlgebra ℝ G)
    (a : OMA.S_mo_134030.Arrow (BundleUnit D)) : ℂ :=
  ((MonoidAlgebra.mapDomain (D.proj a.1) z).coeff a.2.2.1 : ℝ)

private theorem bundleCoefficient_single_eq (g : G) (c : ℝ) :
    bundleCoefficient D (MonoidAlgebra.single g c) =
      (Set.range (sectionArrow D g)).indicator (fun _ => (c : ℂ)) := by
  classical
  funext a
  rcases a with ⟨x,y,h,e⟩
  subst y
  have he : mkArrow D x h ∈ Set.range (sectionArrow D g) ↔ D.proj x g = h := by
    constructor
    · rintro ⟨z,hz⟩
      have hx : z = x := congrArg Sigma.fst hz
      subst z
      have hp := congrArg (D.proj x) (congrArg (label D) hz)
      simpa only [sectionArrow, mkArrow, label, D.proj_rep] using hp
    · intro hh
      exact ⟨x, congrArg (mkArrow D x) hh⟩
  change bundleCoefficient D (MonoidAlgebra.single g c) (mkArrow D x h) = _
  unfold bundleCoefficient
  change (((MonoidAlgebra.mapDomain (D.proj x) (MonoidAlgebra.single g c)).coeff h : ℝ) : ℂ) =
    (Set.range (sectionArrow D g)).indicator (fun _ => (c : ℂ)) (mkArrow D x h)
  rw [MonoidAlgebra.mapDomain_single]
  by_cases hh : D.proj x g = h
  · rw [hh, MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Set.indicator_of_mem (he.mpr hh)]
  · rw [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne (Ne.symm hh), Complex.ofReal_zero,
      Set.indicator_of_notMem (fun hm => hh (he.mp hm))]

private theorem sectionArrow_openRange (g : G) : IsOpen (Set.range (sectionArrow D g)) := by
  rw [isOpen_iff_mem_nhds]
  rintro a ⟨x,rfl⟩
  cases x with
  | infty =>
    filter_upwards [label_eventually D (sectionArrow D g OnePoint.infty)] with b hb
    refine ⟨b.1, ?_⟩
    change label D b = D.rep OnePoint.infty (D.proj OnePoint.infty g) at hb
    rw [D.rep_proj_infty] at hb
    rw [← hb, sectionArrow_label]
  | coe n =>
    have ho : IsOpen {(n : OnePoint ℕ)} := by
      simpa only [Set.image_singleton] using OnePoint.isOpenMap_coe ({n} : Set ℕ) (isOpen_discrete _)
    have hc : Continuous (fun b : OMA.S_mo_134030.Arrow (BundleUnit D) => b.1) :=
      continuous_fst.comp (plot_embedding D).continuous
    have hs : ∀ᶠ b in 𝓝 (sectionArrow D g n), b.1 = (n : OnePoint ℕ) :=
      hc.continuousAt.eventually (ho.mem_nhds (by rfl))
    filter_upwards [hs, label_eventually D (sectionArrow D g n)] with b hsrc hlabel
    refine ⟨n, ?_⟩
    calc
      sectionArrow D g n = sectionArrow D (label D (sectionArrow D g n)) n :=
        (sectionArrow_label D (sectionArrow D g n)).symm
      _ = sectionArrow D (label D b) b.1 := by rw [hsrc, hlabel]
      _ = b := sectionArrow_label D b

private theorem bundleCoefficient_compact (z : MonoidAlgebra ℝ G) :
    compactlySupportedContinuous (bundleCoefficient D z) := by
  letI := plot_t2 D
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    change compactlySupportedContinuous (bundleCoefficient D (MonoidAlgebra.single g 1))
    rw [bundleCoefficient_single_eq]
    have hc := isCompact_range (sectionArrow_continuous D g)
    have ho := sectionArrow_openRange D g
    refine ⟨(show IsClopen _ from ⟨hc.isClosed, ho⟩).continuous_indicator continuous_const, ?_⟩
    exact hc.of_isClosed_subset isClosed_closure
      (closure_minimal Set.support_indicator_subset hc.isClosed)
  | add a b ha hb =>
    have he : bundleCoefficient D (a + b) = bundleCoefficient D a + bundleCoefficient D b := by
      funext x
      simp [bundleCoefficient, MonoidAlgebra.mapDomain_add]
    rw [he]
    exact ⟨ha.1.add hb.1, ha.2.add hb.2⟩
  | smul r a ha =>
    have he : bundleCoefficient D (r • a) = (r : ℂ) • bundleCoefficient D a := by
      funext x
      change (((MonoidAlgebra.mapDomain (D.proj x.1) (r • a)).coeff x.2.2.1 : ℝ) : ℂ) = _
      rw [show MonoidAlgebra.mapDomain (D.proj x.1) (r • a) =
          r • MonoidAlgebra.mapDomain (D.proj x.1) a from
        map_smul (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (D.proj x.1)) r a]
      simp [bundleCoefficient, smul_eq_mul]
    rw [he]
    exact ⟨ha.1.const_smul _, ha.2.smul_left⟩

private theorem fiberOperator_single (z : MonoidAlgebra ℝ G) (x : BundleUnit D)
    [DecidableEq (D.fiber x)] (h g : D.fiber x) :
    fiberOperator D x z (lp.single 2 h 1) g =
      bundleCoefficient D z (mkArrow D x (g * h⁻¹)) := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of k =>
    change fiberOperator D x (MonoidAlgebra.single k 1) (lp.single 2 h 1) g =
      bundleCoefficient D (MonoidAlgebra.single k 1) (mkArrow D x (g * h⁻¹))
    rw [bundleCoefficient_single_eq]
    have hL : D.proj x k = g * h⁻¹ ↔ (D.proj x k)⁻¹ * g = h := by
      constructor
      · intro he
        rw [he, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      · intro he
        rw [← he, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
    have he : mkArrow D x (g * h⁻¹) ∈ Set.range (sectionArrow D k) ↔
        D.proj x k = g * h⁻¹ := by
      constructor
      · rintro ⟨y,hy⟩
        have hh : y = x := congrArg Sigma.fst hy
        subst y
        have hp := congrArg (D.proj x) (congrArg (label D) hy)
        simpa only [sectionArrow, mkArrow, label, D.proj_rep] using hp
      · intro he
        exact ⟨x, congrArg (mkArrow D x) he⟩
    change fiberOperator D x (MonoidAlgebra.single k 1) (lp.single 2 h 1) g = _
    rw [fiberOperator, MonoidAlgebra.lift_single, one_smul]
    change (lp.single 2 h (1 : ℂ) : Hilb (D.fiber x)) ((D.proj x k)⁻¹ * g) = _
    simp [lp.single_apply, Pi.single, Function.update_apply, Set.indicator, he, hL]
  | add a b ha hb =>
    simp [map_add, ContinuousLinearMap.add_apply, lp.coeFn_add, bundleCoefficient,
      MonoidAlgebra.mapDomain_add] at ha hb ⊢
    rw [ha, hb]
  | smul r a ha =>
    rw [map_smul]
    change (r : ℂ) * fiberOperator D x a (lp.single 2 h 1) g = _
    rw [ha]
    change (r : ℂ) * (((MonoidAlgebra.mapDomain (D.proj x) a).coeff (g * h⁻¹) : ℝ) : ℂ) =
      (((MonoidAlgebra.mapDomain (D.proj x) (r • a)).coeff (g * h⁻¹) : ℝ) : ℂ)
    rw [show MonoidAlgebra.mapDomain (D.proj x) (r • a) =
        r • MonoidAlgebra.mapDomain (D.proj x) a from
      map_smul (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (D.proj x)) r a]
    simp [smul_eq_mul]



private theorem bundleCoefficient_sub (a b : MonoidAlgebra ℝ G) :
    bundleCoefficient D (a - b) = bundleCoefficient D a - bundleCoefficient D b := by
  funext x
  change (((MonoidAlgebra.mapDomainAlgHom ℝ ℝ (D.proj x.1)) (a - b)).coeff x.2.2.1 : ℂ) = _
  rw [map_sub]
  simp [bundleCoefficient, MonoidAlgebra.mapDomainAlgHom]

private noncomputable def finiteVector (x : BundleUnit D) (u : SourceFiber x →₀ ℂ) :
    Hilb (D.fiber x) := by
  classical
  exact u.sum (fun g c => lp.single 2 (sourceFiberEquiv D x g) c)

private theorem finiteVector_norm (x : BundleUnit D) (u : SourceFiber x →₀ ℂ) :
    ‖finiteVector D x u‖ ^ 2 = u.sum (fun _ c => ‖c‖ ^ 2) := by
  classical
  have hu (h : SourceFiber x) : finiteVector D x u (sourceFiberEquiv D x h) = u h := by
    simp only [finiteVector, Finsupp.sum, lp.coeFn_sum, Finset.sum_apply, lp.single_apply,
      Equiv.apply_eq_iff_eq]
    rw [Finset.sum_eq_single h]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hh
      simp [Finsupp.notMem_support_iff.mp hh]
  have h := lp.norm_rpow_eq_tsum two_toReal_pos (finiteVector D x u)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
  trans ∑' i : D.fiber x, ‖finiteVector D x u i‖ ^ 2
  · exact h
  rw [← (sourceFiberEquiv D x).tsum_eq]
  simp only [hu, Finsupp.sum]
  exact tsum_eq_sum fun g hg => by simp [Finsupp.notMem_support_iff.mp hg]

private theorem reducedNorm_bundleCoefficient_le (z : MonoidAlgebra ℝ G) {r : ℝ}
    (hr : 0 ≤ r) (hz : ∀ x : BundleUnit D, ‖fiberOperator D x z‖ ≤ r) :
    reducedNorm (bundleCoefficient D z) ≤ ENNReal.ofReal r := by
  classical
  unfold reducedNorm
  refine iSup_le fun x => iSup_le fun ξ => iSup_le fun η => ?_
  let u := finiteVector D x ξ.1
  let v := finiteVector D x η.1
  let T := fiberOperator D x z
  have hUnit (q : FiniteUnitBall (SourceFiber x)) : ‖finiteVector D x q.1‖ ≤ 1 := by
    have hq := q.2
    rw [← finiteVector_norm D x] at hq
    nlinarith [norm_nonneg (finiteVector D x q.1)]
  have hv : ⟪v, T u⟫_ℂ = matrixEntry (bundleCoefficient D z) x ξ η := by
    dsimp only [u, v, finiteVector]
    simp only [Finsupp.sum, map_sum, sum_inner, inner_sum, lp.inner_single_left,
      RCLike.inner_apply, matrixEntry, regular_coefficient]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro g _
    apply Finset.sum_congr rfl
    intro h _
    have hs : (lp.single 2 (sourceFiberEquiv D x h) (ξ.1 h) : Hilb (D.fiber x)) =
        ξ.1 h • lp.single 2 (sourceFiberEquiv D x h) (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hs, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, fiberOperator_single,
      starRingEnd_apply]
    ring
  change (↑‖matrixEntry (bundleCoefficient D z) x ξ η‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal r
  rw [← hv, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, ENNReal.ofReal_le_ofReal_iff hr]
  calc
    _ ≤ ‖v‖ * ‖T u‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖T‖ * ‖u‖) := mul_le_mul_of_nonneg_left (T.le_opNorm u) (norm_nonneg _)
    _ ≤ 1 * (r * 1) := by gcongr; exact hUnit η; exact hz x; exact hUnit ξ
    _ = r := by ring


private noncomputable def groupRingAverage : MonoidAlgebra ℝ Free :=
  (1 / 32 : ℝ) • ∑ j : Fin 16,
    (MonoidAlgebra.of ℝ Free (FreeGroup.of j) +
      MonoidAlgebra.of ℝ Free (FreeGroup.of j)⁻¹)

private noncomputable def projectedAverage {H : Type} [Group H] (q : Free →* H) :
    Hilb H →L[ℂ] Hilb H :=
  (1 / 32 : ℝ) • ∑ j : Fin 16,
    (translation (q (FreeGroup.of j)) + translation (q (FreeGroup.of j)⁻¹))

private theorem fiberOperator_average (D : BundleData Free) (x : BundleUnit D) :
    fiberOperator D x groupRingAverage = projectedAverage (D.proj x) := by
  simp only [fiberOperator, groupRingAverage, projectedAverage, map_smul, map_sum,
    map_add, MonoidAlgebra.lift_of, MonoidHom.comp_apply]
  rfl

private theorem star_real_smul_operator {H : Type} [Group H]
    (r : ℝ) (A : Hilb H →L[ℂ] Hilb H) : star (r • A) = r • star A := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ) r A,
    RCLike.real_smul_eq_coe_smul (K := ℂ) r (star A), star_smul]
  simp

private theorem projectedAverage_selfAdjoint {H : Type} [Group H] (q : Free →* H) :
    IsSelfAdjoint (projectedAverage q) := by
  unfold IsSelfAdjoint projectedAverage
  simp only [star_real_smul_operator, star_sum, star_add, translation_star, ← map_inv, inv_inv]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => add_comm _ _)

private theorem projectedAverage_norm_le_one {H : Type} [Group H] (q : Free →* H) :
    ‖projectedAverage q‖ ≤ 1 := by
  have ht (h : H) : ‖translation h‖ ≤ 1 :=
    (translation h).opNorm_le_bound zero_le_one (fun x => by rw [translation_norm_map, one_mul])
  unfold projectedAverage
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/32)]
  have hs : ‖∑ j : Fin 16, (translation (q (FreeGroup.of j)) +
      translation (q (FreeGroup.of j)⁻¹))‖ ≤ 16 * (1 + 1) :=
    (norm_sum_le _ _).trans (by
      calc
        _ ≤ ∑ _ : Fin 16, (1 + 1 : ℝ) := Finset.sum_le_sum fun j _ =>
          (norm_add_le _ _).trans (add_le_add (ht _) (ht _))
        _ = _ := by norm_num)
  linarith

private theorem projectedAverage_id_gap :
    ‖projectedAverage (MonoidHom.id Free)‖ ≤ 1/2 := by
  have hsym : projectedAverage (MonoidHom.id Free) =
      (1 / 2 : ℝ) • (freeAverage + star freeAverage) := by
    unfold projectedAverage freeAverage
    simp only [MonoidHom.id_apply, star_real_smul_operator, star_sum, translation_star,
      Finset.sum_add_distrib, ← smul_add, smul_smul]
    norm_num
  rw [hsym, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
  have h := norm_add_le freeAverage (star freeAverage)
  have hstar : ‖star freeAverage‖ = ‖freeAverage‖ :=
    ContinuousLinearMap.adjoint.norm_map _
  rw [hstar] at h
  linarith [freeAverage_gap]

private noncomputable def ringAugmentation (G : Type) [Group G] :
    MonoidAlgebra ℝ G →ₐ[ℝ] ℝ :=
  MonoidAlgebra.lift ℝ ℝ G (1 : G →* ℝ)

private theorem sum_bundleCoefficient {G : Type} [Group G] (D : BundleData G)
    (x : BundleUnit D) [Fintype (D.fiber x)] (z : MonoidAlgebra ℝ G) :
    (∑ h : D.fiber x, bundleCoefficient D z (mkArrow D x h)) =
      (ringAugmentation G z : ℂ) := by
  classical
  induction z using MonoidAlgebra.induction_on with
  | of g =>
    change (∑ h : D.fiber x, (((MonoidAlgebra.mapDomain (D.proj x)
      (MonoidAlgebra.single g 1)).coeff h : ℝ) : ℂ)) =
      (ringAugmentation G (MonoidAlgebra.single g 1) : ℂ)
    rw [MonoidAlgebra.mapDomain_single, ← Complex.ofReal_sum]
    simp [ringAugmentation, MonoidAlgebra.coeff_single, Finsupp.single_apply]
  | add a b ha hb =>
    simp [bundleCoefficient, MonoidAlgebra.mapDomain_add, Finset.sum_add_distrib] at ha hb ⊢
    rw [ha, hb]
  | smul r a ha =>
    have he : bundleCoefficient D (r • a) = (r : ℂ) • bundleCoefficient D a := by
      funext y
      unfold bundleCoefficient
      rw [show MonoidAlgebra.mapDomain (D.proj y.1) (r • a) =
          r • MonoidAlgebra.mapDomain (D.proj y.1) a from
        map_smul (MonoidAlgebra.mapDomainAlgHom ℝ ℝ (D.proj y.1)) r a]
      simp [smul_eq_mul]
    simp only [he, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ha, map_smul, Complex.ofReal_mul]

private theorem ringAugmentation_average : ringAugmentation Free groupRingAverage = 1 := by
  simp [groupRingAverage, ringAugmentation, MonoidAlgebra.lift_of]
  norm_num

private theorem hilbertNontrivial {I : Type*} (i : I) : Nontrivial (Hilb I) := by
  classical
  refine ⟨⟨lp.single 2 i (1 : ℂ), 0, fun h => ?_⟩⟩
  have he := congrArg (fun v : Hilb I => v i) h
  simpa using he

private noncomputable abbrev hilbertCutoff {I : Type*} (i : I) (T : Hilb I →L[ℂ] Hilb I) :
    Hilb I →L[ℂ] Hilb I :=
  @spectralCutoff (Hilb I) _ _ _ (hilbertNontrivial i) T

set_option maxHeartbeats 500000 in
private theorem mixed_bundle_ghost [Encodable Free] (Q : QuotientSequence Free) :
    let D := mixedBundle Q
    ∃ a : ReducedCStar (BundleUnit D),
      (∀ n : ℕ, ∀ h : D.fiber ((2*n+1 : ℕ) : OnePoint ℕ),
        a.1 (mkArrow D ((2*n+1 : ℕ) : OnePoint ℕ) h) = 0) ∧
      (∀ n : ℕ, letI := evenFintype Q n
        (∑ h, a.1 (mkArrow D ((2*n : ℕ) : OnePoint ℕ) h) : ℂ) = 1) := by
  classical
  let δ (n : ℕ) : ℝ := 1 / (n + 1)
  have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun n => exists_cutoff_poly (hδ n)
  let z (n : ℕ) : MonoidAlgebra ℝ Free := Polynomial.aeval groupRingAverage (p n)
  let D := mixedBundle Q
  let T (x : BundleUnit D) := projectedAverage (D.proj x)
  have hpoly (n : ℕ) (x : BundleUnit D) :
      fiberOperator D x (z n) = Polynomial.aeval (T x) (p n) := by
    dsimp only [z]
    rw [← Polynomial.aeval_algHom_apply, fiberOperator_average]
  have hcut (n : ℕ) (x : BundleUnit D) :
      ‖fiberOperator D x (z n) - hilbertCutoff 1 (T x)‖ ≤ δ n := by
    letI := hilbertNontrivial (1 : D.fiber x)
    rw [hpoly, norm_sub_rev]
    exact cutoff_aeval_norm_sub (T x) (projectedAverage_selfAdjoint (D.proj x))
      (projectedAverage_norm_le_one (D.proj x)) (p n) (hδ n).le (fun t ht => (hp n t ht).le)
  have hc (m n : ℕ) :
      reducedNorm (bundleCoefficient D (z m) - bundleCoefficient D (z n)) ≤
        ENNReal.ofReal (δ m + δ n) := by
    rw [← bundleCoefficient_sub]
    apply reducedNorm_bundleCoefficient_le D _ (add_nonneg (hδ m).le (hδ n).le)
    intro x
    rw [map_sub]
    have h := norm_sub_le (fiberOperator D x (z m) - hilbertCutoff 1 (T x))
      (fiberOperator D x (z n) - hilbertCutoff 1 (T x))
    rw [sub_sub_sub_cancel_right] at h
    exact h.trans (add_le_add (hcut m x) (hcut n x))
  obtain ⟨a, ha⟩ := pointwiseLimit_mem_reducedCStar (fun n => bundleCoefficient D (z n)) δ
    (fun n => (hδ n).le) hδlim (fun n => bundleCoefficient_compact _ _) hc
  refine ⟨a, ?_, ?_⟩
  · intro n h
    let x : BundleUnit D := ((2*n+1 : ℕ) : OnePoint ℕ)
    have hT : ‖T x‖ ≤ 1/2 := by
      let P (F : FiberModel Free) := @projectedAverage F.carrier F.group F.proj |> fun A => ‖A‖ ≤ 1/2
      change P (mixedData Q x)
      rw [mixedData_odd Q (by dsimp [x]; omega)]
      exact projectedAverage_id_gap
    have hcfc : hilbertCutoff 1 (T x) = 0 := by
      letI := hilbertNontrivial (1 : D.fiber x)
      exact cutoff_operator_eq_zero (T x) hT
    have hb (k : ℕ) : ‖bundleCoefficient D (z k) (mkArrow D x h)‖ ≤ δ k := by
      have hbound := hcut k x
      rw [hcfc, sub_zero] at hbound
      have he := fiberOperator_single D (z k) x 1 h
      simp only [inv_one, mul_one] at he
      rw [← he]
      exact (lp.norm_apply_le_norm (by norm_num) _ _).trans
        ((ContinuousLinearMap.le_opNorm _ _).trans (by
          rw [lp.norm_single (by norm_num), norm_one, mul_one]
          exact hbound))
    have hnorm := le_of_tendsto_of_tendsto' (ha (mkArrow D x h)).norm hδlim hb
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
  · intro n
    letI := evenFintype Q n
    let x : BundleUnit D := ((2*n : ℕ) : OnePoint ℕ)
    have hsum := tendsto_finset_sum (Finset.univ : Finset (D.fiber x))
      (fun h _ => ha (mkArrow D x h))
    have hf (k : ℕ) : (∑ h : D.fiber x, bundleCoefficient D (z k) (mkArrow D x h)) =
        Complex.ofReal ((p k).eval 1) := by
      rw [sum_bundleCoefficient]
      dsimp only [z]
      rw [← Polynomial.aeval_algHom_apply, ringAugmentation_average]
      rfl
    have hp1 (k : ℕ) : dist ((p k).eval 1) 1 ≤ δ k := by
      have h := hp k 1 (by norm_num)
      rw [cutoff_one, norm_sub_rev] at h
      simpa only [dist_eq_norm] using h.le
    have hpconv : Tendsto (fun k => (p k).eval 1) atTop (𝓝 1) :=
      tendsto_iff_dist_tendsto_zero.mpr
        (squeeze_zero (fun _ => dist_nonneg) hp1 hδlim)
    have hcoe : Tendsto Complex.ofReal (𝓝 (1 : ℝ)) (𝓝 (1 : ℂ)) := by
      rw [← Complex.ofReal_one]
      exact Complex.continuous_ofReal.continuousAt
    have hconv : Tendsto (fun k : ℕ => Complex.ofReal ((p k).eval 1)) atTop (𝓝 (1 : ℂ)) :=
      hcoe.comp hpconv
    simp_rw [← hf] at hconv
    exact tendsto_nhds_unique hsum hconv

end OMA.Mo134030

open OMA.Mo134030 OMA.S_mo_134030

private theorem smallBundle_disproof : ¬ (type_of% @OMA.S_mo_134030.main.{0, 0}) := by
  intro hmain
  letI : Countable Free := FreeGroup.toWord_injective.countable
  letI : Encodable Free := Encodable.ofCountable _
  letI : Group.ResiduallyFinite Free := freeGroup_residuallyFinite _
  let Q := quotientSequence Free
  let D := mixedBundle Q
  letI := bundleGroupoid D
  letI := bundleTopology D
  letI : LocallyCompactSpace (OMA.S_mo_134030.Arrow (BundleUnit D)) :=
    plot_openRange_locallyCompact D
  letI : T2Space (OMA.S_mo_134030.Arrow (BundleUnit D)) := plot_t2 D
  obtain ⟨a, hodd, heven⟩ := mixed_bundle_ghost Q
  obtain ⟨s, hs, hlt, hsub⟩ := hmain (BundleUnit D) (bundle_etale D) a (1/2) (by norm_num)
  exact (not_lt_of_ge (support_obstruction D (evenFintype Q) a hodd heven s hs hsub)) hlt

namespace OMA.Mo134030

universe u v

private def Lifted (X : Type) := ULift.{u} X

private def liftUnitEquiv (X : Type) : Lifted.{u} X ≃ X := Equiv.ulift

section Lift
variable {X : Type} [Groupoid.{0} X] [TopologicalSpace X] [TopologicalSpace (OMA.S_mo_134030.Arrow X)]

private def liftedGroupoid (X : Type) [Groupoid.{0} X] :
    Groupoid.{v} (Lifted.{u} X) where
  Hom x y := ULift.{v} (liftUnitEquiv X x ⟶ liftUnitEquiv X y)
  id x := ⟨𝟙 (liftUnitEquiv X x)⟩
  comp f g := ⟨f.down ≫ g.down⟩
  id_comp f := ULift.ext _ _ (Category.id_comp f.down)
  comp_id f := ULift.ext _ _ (Category.comp_id f.down)
  assoc f g h := ULift.ext _ _ (Category.assoc f.down g.down h.down)
  inv f := ⟨Groupoid.inv f.down⟩
  inv_comp f := ULift.ext _ _ (Groupoid.inv_comp f.down)
  comp_inv f := ULift.ext _ _ (Groupoid.comp_inv f.down)

private abbrev LiftArrow (X : Type) [Groupoid.{0} X] :=
  @OMA.S_mo_134030.Arrow (Lifted.{u} X) (liftedGroupoid.{u,v} X)

private def liftArrowEquiv : LiftArrow.{u,v} X ≃ OMA.S_mo_134030.Arrow X where
  toFun a := ⟨liftUnitEquiv X a.1, liftUnitEquiv X a.2.1, (show ULift.{v} (liftUnitEquiv X a.1 ⟶ liftUnitEquiv X a.2.1) from a.2.2).down⟩
  invFun a := ⟨(liftUnitEquiv X).symm a.1, (liftUnitEquiv X).symm a.2.1, ULift.up a.2.2⟩
  left_inv := by rintro ⟨x,y,f⟩; rfl
  right_inv := by rintro ⟨x,y,f⟩; rfl

local instance : TopologicalSpace (Lifted.{u} X) :=
  TopologicalSpace.induced (liftUnitEquiv X) inferInstance

local instance : TopologicalSpace (LiftArrow.{u,v} X) :=
  TopologicalSpace.induced (liftArrowEquiv (X := X)) inferInstance

private def liftUnitHomeomorph : Lifted.{u} X ≃ₜ X :=
  (liftUnitEquiv X).toHomeomorphOfIsInducing ⟨rfl⟩

private def liftArrowHomeomorph : LiftArrow.{u,v} X ≃ₜ OMA.S_mo_134030.Arrow X :=
  (liftArrowEquiv (X := X)).toHomeomorphOfIsInducing ⟨rfl⟩

private def liftFiberEquiv (x : Lifted.{u} X) :
    @SourceFiber _ (liftedGroupoid.{u,v} X) x ≃ SourceFiber (liftUnitEquiv X x) where
  toFun h := ⟨liftUnitEquiv X h.1, (show ULift.{v} (liftUnitEquiv X x ⟶ liftUnitEquiv X h.1) from h.2).down⟩
  invFun h := ⟨(liftUnitEquiv X).symm h.1, ULift.up h.2⟩
  left_inv := by rintro ⟨y,f⟩; rfl
  right_inv := by rintro ⟨y,f⟩; rfl

private noncomputable def liftFiniteUnitBall (e : I ≃ J) : FiniteUnitBall I ≃ FiniteUnitBall J where
  toFun a := ⟨a.1.embDomain e.toEmbedding, by rw [Finsupp.sum_embDomain]; exact a.2⟩
  invFun a := ⟨a.1.embDomain e.symm.toEmbedding, by rw [Finsupp.sum_embDomain]; exact a.2⟩
  left_inv a := by
    apply Subtype.ext
    ext i
    change ((a.1.embDomain e.toEmbedding).embDomain e.symm.toEmbedding) i = a.1 i
    calc
      _ = ((a.1.embDomain e.toEmbedding).embDomain e.symm.toEmbedding)
          (e.symm.toEmbedding (e.toEmbedding i)) :=
        congrArg _ (e.symm_apply_apply i).symm
      _ = _ := by rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]
  right_inv a := by
    apply Subtype.ext
    ext i
    change ((a.1.embDomain e.symm.toEmbedding).embDomain e.toEmbedding) i = a.1 i
    calc
      _ = ((a.1.embDomain e.symm.toEmbedding).embDomain e.toEmbedding)
          (e.toEmbedding (e.symm.toEmbedding i)) :=
        congrArg _ (e.apply_symm_apply i).symm
      _ = _ := by rw [Finsupp.embDomain_apply_self, Finsupp.embDomain_apply_self]

private theorem liftReducedNorm (f : OMA.S_mo_134030.Arrow X → ℂ) :
    @reducedNorm (Lifted.{u} X) (liftedGroupoid.{u,v} X) (f ∘ liftArrowEquiv) =
      reducedNorm f := by
  unfold reducedNorm
  rw [← (liftUnitEquiv X).iSup_comp]
  apply iSup_congr
  intro x
  let e := liftFiniteUnitBall (liftFiberEquiv.{u,v} x)
  rw [← e.iSup_comp]
  apply iSup_congr
  intro ξ
  rw [← e.iSup_comp]
  apply iSup_congr
  intro η
  simp only [e, liftFiniteUnitBall, Equiv.coe_fn_mk, Finsupp.sum_embDomain]
  rfl

private theorem lifted_etale (h : Etale X) :
    @Etale (Lifted.{u} X) (liftedGroupoid.{u,v} X) _ _ := by
  letI := liftedGroupoid.{u,v} X
  let E := liftArrowHomeomorph (X := X)
  let U := liftUnitHomeomorph (X := X)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact U.symm.isLocalHomeomorph.comp (h.source_localHomeomorph.comp E.isLocalHomeomorph)
  · change Continuous (E.symm ∘ arrowId ∘ U)
    exact E.symm.continuous.comp (h.unit_continuous.comp U.continuous)
  · change Continuous (E.symm ∘ arrowInv ∘ E)
    exact E.symm.continuous.comp (h.inverse_continuous.comp E.continuous)
  · let project (p : {p : LiftArrow.{u,v} X × LiftArrow.{u,v} X // p.1.2.1 = p.2.1}) :
        {p : OMA.S_mo_134030.Arrow X × OMA.S_mo_134030.Arrow X // p.1.2.1 = p.2.1} :=
        ⟨(E p.1.1, E p.1.2), congrArg U p.2⟩
    have hc : Continuous project := by
      apply Continuous.subtype_mk
      exact (E.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (E.continuous.comp (continuous_snd.comp continuous_subtype_val))
    have he : arrowComp (X := Lifted.{u} X) = E.symm ∘ arrowComp ∘ project := by
      funext p
      rcases p with ⟨⟨⟨x,y,f⟩,⟨z,w,g⟩⟩, hp⟩
      change y = z at hp
      subst z
      rfl
    rw [he]
    exact E.symm.continuous.comp (h.composition_continuous.comp hc)

private theorem restrict_groupoid_universes :
    (type_of% @OMA.S_mo_134030.main.{u, v}) →
      (type_of% @OMA.S_mo_134030.main.{0, 0}) := by
  intro h X _ _ _ _ _ hE a ε hε
  letI := liftedGroupoid.{u,v} X
  let E := liftArrowHomeomorph (X := X)
  letI : LocallyCompactSpace (LiftArrow.{u,v} X) := E.isOpenEmbedding.locallyCompactSpace
  letI : T2Space (LiftArrow.{u,v} X) := E.symm.t2Space
  let b : ReducedCStar (Lifted.{u} X) := ⟨a.1 ∘ E, by
    intro δ hδ
    obtain ⟨s, hs, hb⟩ := a.2 δ hδ
    refine ⟨s ∘ E, ⟨hs.1.comp E.continuous, hs.2.comp_homeomorph E⟩, ?_⟩
    change reducedNorm ((a.1 - s) ∘ liftArrowEquiv) < _
    rwa [liftReducedNorm]⟩
  obtain ⟨s, hs, hn, hsub⟩ := h (Lifted.{u} X) (lifted_etale hE) b ε hε
  refine ⟨s ∘ E.symm, ⟨hs.1.comp E.symm.continuous, hs.2.comp_homeomorph E.symm⟩, ?_, ?_⟩
  · rw [← liftReducedNorm.{u,v} (a.1 - s ∘ E.symm)]
    convert hn using 1
    congr 1
  · rw [tsupport_comp_eq_preimage]
    intro x hx
    have hh := hsub hx
    change E.symm x ∈ tsupport (a.1 ∘ E) at hh
    rw [tsupport_comp_eq_preimage] at hh
    simpa using hh

end Lift
end OMA.Mo134030

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_134030.main) := by
  intro h
  exact smallBundle_disproof (restrict_groupoid_universes h)
