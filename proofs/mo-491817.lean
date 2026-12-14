import OMAStatements.S_mo_491817
import Mathlib

open MeasureTheory CompactlySupported CompactlySupportedContinuousMap Set Function
open scoped BigOperators

namespace OMA.Mo491817

variable {X : Type*} [TopologicalSpace X]

private theorem cutoff_exists [T2Space X] [LocallyCompactSpace X]
    {K : Set X} (hK : IsCompact K) :
    ∃ e : C_c(X, ℝ), 0 ≤ e ∧ K ⊆ interior {x | e x = 1} := by
  obtain ⟨L, hL, -, hKL, -⟩ :=
    exists_compact_closed_between hK isOpen_univ (subset_univ K)
  obtain ⟨e, he, -, hec, he01⟩ :=
    exists_continuous_one_zero_of_isCompact hL isClosed_empty (disjoint_empty L)
  refine ⟨⟨e, hec⟩, fun x ↦ (he01 x).1, hKL.trans (interior_mono ?_)⟩
  intro x hx
  exact he hx

variable (B : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ)
  (hpos : ∀ u v : C_c(X, ℝ), 0 ≤ u → 0 ≤ v → 0 ≤ B u v)
  (hloc : ∀ u v : C_c(X, ℝ), Disjoint (tsupport u) (tsupport v) → B u v = 0)

private theorem monotone_of_positive (L : C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hL : ∀ f, 0 ≤ f → 0 ≤ L f) : Monotone L := by
  intro f g hfg
  simpa only [map_sub, sub_nonneg] using hL (g - f) (fun x ↦ sub_nonneg.mpr (hfg x))

include hloc in
private theorem local_congr {f g h : C_c(X, ℝ)} {W : Set X}
    (hW : IsOpen W) (hf : tsupport f ⊆ W) (hgh : EqOn g h W) : B f g = B f h := by
  have hs : tsupport (g - h) ⊆ Wᶜ := by
    refine closure_minimal (fun x hx hxW ↦ ?_) hW.isClosed_compl
    exact hx (sub_eq_zero.mpr (hgh hxW))
  have hz := hloc f (g - h) (disjoint_left.mpr fun x hx hy ↦ hs hy (hf hx))
  exact sub_eq_zero.mp (by simpa only [map_sub] using hz)

include hloc in
private theorem cutoff_congr {f e d : C_c(X, ℝ)}
    (he : tsupport f ⊆ interior {x | e x = 1})
    (hd : tsupport f ⊆ interior {x | d x = 1}) : B f e = B f d := by
  refine local_congr B hloc (isOpen_interior.inter isOpen_interior)
    (subset_inter he hd) ?_
  intro x hx
  have he' := interior_subset (s := {y | e y = 1}) hx.1
  have hd' := interior_subset (s := {y | d y = 1}) hx.2
  exact he'.trans hd'.symm

include hpos hloc in
/-- On one piece, clipping the second argument to a narrow interval preserves the pairing. -/
private theorem oscillation_bound {p v e : C_c(X, ℝ)} (hp : 0 ≤ p) (he : 0 ≤ e)
    {W : Set X} (hW : IsOpen W) (hpW : tsupport p ⊆ W) (heW : EqOn e 1 W)
    {a b : ℝ} (hab : a ≤ b) (hvW : ∀ x ∈ W, a ≤ v x ∧ v x ≤ b) :
    |B p v - B (p * v) e| ≤ (b - a) * B p e := by
  let v' := (v ⊔ a • e) ⊓ b • e
  have hclip : EqOn v v' W := by
    intro x hx
    change v x = min (max (v x) (a * e x)) (b * e x)
    rw [show e x = 1 from heW hx, mul_one, mul_one,
      max_eq_left (hvW x hx).1, min_eq_left (hvW x hx).2]
  have hlow : a • e ≤ v' :=
    le_inf le_sup_right (fun x ↦ mul_le_mul_of_nonneg_right hab (he x))
  have hhigh : v' ≤ b • e := inf_le_right
  have hmono := monotone_of_positive (B p) (fun f hf ↦ hpos p f hp hf)
  have hlo : a * B p e ≤ B p v := by
    rw [local_congr B hloc hW hpW hclip]
    simpa only [map_smul, smul_eq_mul] using hmono hlow
  have hhi : B p v ≤ b * B p e := by
    rw [local_congr B hloc hW hpW hclip]
    simpa only [map_smul, smul_eq_mul] using hmono hhigh
  have hprod (x : X) : (a • p) x ≤ (p * v) x ∧ (p * v) x ≤ (b • p) x := by
    by_cases hx : x ∈ tsupport p
    · change a * p x ≤ p x * v x ∧ p x * v x ≤ b * p x
      rw [mul_comm (p x) (v x)]
      exact ⟨mul_le_mul_of_nonneg_right (hvW x (hpW hx)).1 (hp x),
        mul_le_mul_of_nonneg_right (hvW x (hpW hx)).2 (hp x)⟩
    · simp [CompactlySupportedContinuousMap.smul_apply, mul_apply, image_eq_zero_of_notMem_tsupport hx]
  have hmono' := monotone_of_positive (B.flip e) (fun f hf ↦ hpos f e hf he)
  have hlo' : a * B p e ≤ B (p * v) e := by
    simpa only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      using hmono' (show a • p ≤ p * v from fun x ↦ (hprod x).1)
  have hhi' : B (p * v) e ≤ b * B p e := by
    simpa only [LinearMap.flip_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
      using hmono' (show p * v ≤ b • p from fun x ↦ (hprod x).2)
  rw [abs_le]
  constructor <;> linarith only [hlo, hhi, hlo', hhi', sub_mul b a (B p e)]

include hpos hloc in
/-- A partition of unity splits the first argument into pieces on whose supports the second
argument has arbitrarily small oscillation. -/
private theorem pairing_mul [NormalSpace X] [ParacompactSpace X]
    {u v e : C_c(X, ℝ)} (hu : 0 ≤ u) (he : 0 ≤ e)
    (hue : tsupport u ⊆ interior {x | e x = 1}) : B u v = B (u * v) e := by
  classical
  have bound (ε : ℝ) (hε : 0 < ε) : |B u v - B (u * v) e| ≤ 2 * ε * B u e := by
    let W := interior {x | e x = 1}
    let U (i : X) := W ∩ v ⁻¹' Ioo (v i - ε) (v i + ε)
    have hU (i : X) : IsOpen (U i) :=
      isOpen_interior.inter (isOpen_Ioo.preimage v.continuous)
    have hcover : tsupport u ⊆ ⋃ i, U i := by
      intro x hx
      exact mem_iUnion.mpr ⟨x, hue hx, sub_lt_self _ hε, lt_add_of_pos_right _ hε⟩
    obtain ⟨ρ, hρ⟩ :=
      PartitionOfUnity.exists_isSubordinate (isClosed_tsupport u) U hU hcover
    let p : X → C_c(X, ℝ) := fun i ↦ ρ i • u
    let s := (ρ.locallyFinite.finite_nonempty_inter_compact u.hasCompactSupport).toFinset
    have hsum : ∑ i ∈ s, p i = u := by
      ext x
      rw [CompactlySupportedContinuousMap.sum_apply]
      change ∑ i ∈ s, ρ i x * u x = u x
      by_cases hx : x ∈ tsupport u
      · rw [← Finset.sum_mul, ρ.sum_finsupport' hx, one_mul]
        intro i hi
        exact (Finite.mem_toFinset _).mpr ⟨x, (ρ.mem_finsupport x).mp hi, hx⟩
      · simp [image_eq_zero_of_notMem_tsupport hx]
    have hpiece (i : X) : |B (p i) v - B (p i * v) e| ≤ 2 * ε * B (p i) e := by
      have hp : 0 ≤ p i := fun x ↦ mul_nonneg (ρ.nonneg i x) (hu x)
      have hpU : tsupport (p i) ⊆ U i :=
        (tsupport_smul_subset_left (ρ i : X → ℝ) (u : X → ℝ)).trans (hρ i)
      have heU : EqOn e 1 (U i) := by
        intro x hx
        exact interior_subset (s := {y | e y = 1}) hx.1
      have hvU : ∀ x ∈ U i, v i - ε ≤ v x ∧ v x ≤ v i + ε :=
        fun _ hx ↦ ⟨hx.2.1.le, hx.2.2.le⟩
      have h := oscillation_bound B hpos hloc hp he (hU i) hpU heU (by linarith) hvU
      rwa [show v i + ε - (v i - ε) = 2 * ε by ring] at h
    calc
      |B u v - B (u * v) e| = |∑ i ∈ s, (B (p i) v - B (p i * v) e)| := by
        rw [← hsum]
        simp only [Finset.sum_mul, map_sum, LinearMap.sum_apply, Finset.sum_sub_distrib]
      _ ≤ ∑ i ∈ s, |B (p i) v - B (p i * v) e| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ s, 2 * ε * B (p i) e := Finset.sum_le_sum fun i _ ↦ hpiece i
      _ = 2 * ε * B u e := by
        rw [← Finset.mul_sum, ← hsum]
        simp only [map_sum, LinearMap.sum_apply]
  have hz : |B u v - B (u * v) e| ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
    have hBu := hpos u e hu he
    have hc : 0 < 2 * (B u e + 1) := by positivity
    let ε := δ / (2 * (B u e + 1))
    have hε : 0 < ε := div_pos hδ hc
    rw [zero_add]
    calc
      |B u v - B (u * v) e| ≤ 2 * ε * B u e := bound ε hε
      _ ≤ 2 * ε * (B u e + 1) := by gcongr; linarith
      _ = δ := by
        rw [show 2 * ε * (B u e + 1) = ε * (2 * (B u e + 1)) by ring]
        exact div_mul_cancel₀ _ hc.ne'
  exact sub_eq_zero.mp (abs_eq_zero.mp (hz.antisymm (abs_nonneg _)))

include hpos hloc in
private theorem representation [T2Space X] [LocallyCompactSpace X]
    [NormalSpace X] [ParacompactSpace X] :
    ∃ Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ, ∀ u v : C_c(X, ℝ), B u v = Λ (u * v) := by
  classical
  let e (f : C_c(X, ℝ)) : C_c(X, ℝ) := (cutoff_exists f.hasCompactSupport).choose
  have he (f : C_c(X, ℝ)) : 0 ≤ e f ∧ tsupport f ⊆ interior {x | e f x = 1} :=
    (cutoff_exists f.hasCompactSupport).choose_spec
  let F (f : C_c(X, ℝ)) := B f (e f)
  have hF {f d : C_c(X, ℝ)} (hd : tsupport f ⊆ interior {x | d x = 1}) :
      F f = B f d := cutoff_congr B hloc (he f).2 hd
  let L : C_c(X, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := F
      map_add' := by
        intro f g
        obtain ⟨d, -, hd⟩ := cutoff_exists (f.hasCompactSupport.union g.hasCompactSupport)
        have hfg : tsupport (f + g) ⊆ tsupport f ∪ tsupport g :=
          tsupport_add (f : X → ℝ) (g : X → ℝ)
        rw [hF (hfg.trans hd), hF (subset_union_left.trans hd),
          hF (subset_union_right.trans hd), map_add, LinearMap.add_apply]
      map_smul' := by
        intro c f
        have hcf : tsupport (c • f) ⊆ tsupport f :=
          tsupport_smul_subset_right (fun _ : X ↦ c) (f : X → ℝ)
        rw [hF (hcf.trans (he f).2)]
        simp [F] }
  have hL : Monotone L :=
    monotone_of_positive L fun f hf ↦ hpos f (e f) hf (he f).1
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := ⟨L, hL⟩
  have hnonneg (u v : C_c(X, ℝ)) (hu : 0 ≤ u) : B u v = Λ (u * v) := by
    have huv : tsupport (u * v) ⊆ tsupport u := tsupport_mul_subset_left
    change B u v = F (u * v)
    rw [hF (huv.trans (he u).2)]
    exact pairing_mul B hpos hloc hu (he u).1 (he u).2
  refine ⟨Λ, fun u v ↦ ?_⟩
  calc
    B u v = B (u⁺ - u⁻) v := by rw [posPart_sub_negPart]
    _ = Λ (u⁺ * v) - Λ (u⁻ * v) := by
      rw [map_sub, LinearMap.sub_apply, hnonneg _ _ (posPart_nonneg _),
        hnonneg _ _ (negPart_nonneg _)]
    _ = Λ (u * v) := by rw [← map_sub, ← sub_mul, posPart_sub_negPart]

end OMA.Mo491817

theorem OMA.solution : type_of% @OMA.S_mo_491817.main := by
  intro N Ω hΩ B hpos hloc
  let _ : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  obtain ⟨Λ, hΛ⟩ := OMA.Mo491817.representation B hpos hloc
  exact ⟨RealRMK.rieszMeasure Λ, inferInstance, fun u v ↦
    (hΛ u v).trans (RealRMK.integral_rieszMeasure Λ (u * v)).symm⟩
