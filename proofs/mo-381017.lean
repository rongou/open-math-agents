import OMAStatements.S_mo_381017

-- Problem: The projectivity of a Kähler fiber space over a projective manifold
-- Upstream: statements/mo-381017.lean
-- Credit: @TeranUpchurch

namespace MO381017

open OMA.S_mo_381017
open Set

theorem kahler_fibration_projective
    {X ι H2X H2B H02X Form11X Form11B : Type*}
    [TopologicalSpace X] [CompactSpace X] [Fintype ι]
    [AddCommGroup H2X] [Module ℝ H2X]
    [AddCommGroup H2B] [Module ℝ H2B]
    [AddCommGroup H02X] [Module ℝ H02X]
    [AddCommGroup Form11X] [Module ℝ Form11X]
    [AddCommGroup Form11B] [Module ℝ Form11B]
    (D : KahlerFibrationData X ι H2X H2B H02X Form11X Form11B) :
    IsProjective D := by
  obtain ⟨η, hη_VQ, hη_pos⟩ := D.hFiberForm
  obtain ⟨ωB, hωB_Q, hωB_pos⟩ := D.hBaseHodge
  let πωB : Form11X := D.pullbackForm ωB
  have hπωB_nonneg : ∀ (i : ι) (x : D.K i) (v : Fin D.n → ℝ), 0 ≤ D.evalX πωB i x v := by
    intro i x v
    rw [D.hEvalPullback]
    by_cases h0 : D.dπ i x v = 0
    · rw [h0, D.hEvalZeroB]
    · exact le_of_lt (hωB_pos i x (D.dπ i x v) h0)
  have hLocalN : ∀ i : ι, ∃ N : ℕ,
      ∀ (x : D.K i) (v : Fin D.n → ℝ), v ≠ 0 →
        0 < D.evalX η i x v + (N : ℝ) * D.evalX πωB i x v := by
    intro i
    have : CompactSpace (D.K i) := isCompact_iff_compactSpace.mp (D.hK_compact i)
    let S : Set (Fin D.n → ℝ) := Metric.sphere (0 : Fin D.n → ℝ) 1
    have hComp : IsCompact ((Set.univ : Set (D.K i)) ×ˢ S) :=
      isCompact_univ.prod (isCompact_sphere (0 : Fin D.n → ℝ) 1)
    let U : ℕ → Set (D.K i × (Fin D.n → ℝ)) :=
      fun N => {p | 0 < D.evalX η i p.1 p.2 + (N : ℝ) * D.evalX πωB i p.1 p.2}
    have hU_open : ∀ N : ℕ, IsOpen (U N) := by
      intro N
      have hcont : Continuous (fun p : D.K i × (Fin D.n → ℝ) =>
          D.evalX η i p.1 p.2 + (N : ℝ) * D.evalX πωB i p.1 p.2) :=
        (D.hEvalContX η i).add (continuous_const.mul (D.hEvalContX πωB i))
      exact isOpen_Ioi.preimage hcont
    have hU_cov : (Set.univ : Set (D.K i)) ×ˢ S ⊆ ⋃ N : ℕ, U N := by
      intro p hp
      rcases p with ⟨x, v⟩
      have hv_norm : ‖v‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hp.2
      have hv_ne : v ≠ 0 := by
        intro hv0
        rw [hv0, norm_zero] at hv_norm
        norm_num at hv_norm
      by_cases h0 : D.dπ i x v = 0
      · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
        change 0 < D.evalX η i x v + ((0 : ℕ) : ℝ) * D.evalX πωB i x v
        simp only [Nat.cast_zero, zero_mul, add_zero]
        exact hη_pos i x v hv_ne h0
      · have hposB : 0 < D.evalX πωB i x v := by
          rw [D.hEvalPullback]
          exact hωB_pos i x (D.dπ i x v) h0
        obtain ⟨N, hN⟩ := exists_nat_gt (-D.evalX η i x v / D.evalX πωB i x v)
        refine Set.mem_iUnion.mpr ⟨N, ?_⟩
        change 0 < D.evalX η i x v + (N : ℝ) * D.evalX πωB i x v
        have h1 : -D.evalX η i x v < (N : ℝ) * D.evalX πωB i x v :=
          (div_lt_iff₀ hposB).mp hN
        linarith
    obtain ⟨t, ht⟩ := hComp.elim_finite_subcover U hU_open hU_cov
    refine ⟨t.sup id, ?_⟩
    intro x v hv
    let c : ℝ := ‖v‖
    have hc_pos : 0 < c := norm_pos_iff.mpr hv
    let u : Fin D.n → ℝ := c⁻¹ • v
    have hu_mem : u ∈ S := by
      simp only [S, Metric.mem_sphere, dist_zero_right, u, norm_smul, norm_inv,
        Real.norm_of_nonneg (le_of_lt hc_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hc_pos)
    have hxu : (x, u) ∈ (Set.univ : Set (D.K i)) ×ˢ S := ⟨Set.mem_univ x, hu_mem⟩
    obtain ⟨M, hMt, hxM⟩ := Set.mem_iUnion₂.mp (ht hxu)
    have hMN : M ≤ t.sup id := Finset.le_sup (f := id) hMt
    have hMN_real : (M : ℝ) ≤ ((t.sup id : ℕ) : ℝ) := Nat.cast_le.mpr hMN
    have hnonneg_u : 0 ≤ D.evalX πωB i x u := hπωB_nonneg i x u
    have hpos_u : 0 < D.evalX η i x u + ((t.sup id : ℕ) : ℝ) * D.evalX πωB i x u := by
      have hM_pos : 0 < D.evalX η i x u + (M : ℝ) * D.evalX πωB i x u := hxM
      have hmul : (M : ℝ) * D.evalX πωB i x u ≤ ((t.sup id : ℕ) : ℝ) * D.evalX πωB i x u :=
        mul_le_mul_of_nonneg_right hMN_real hnonneg_u
      linarith
    have hv_eq : v = c • u := by
      simp only [u, smul_smul, mul_inv_cancel₀ (ne_of_gt hc_pos), one_smul]
    rw [hv_eq, D.hEvalHomog η i x c u, D.hEvalHomog πωB i x c u]
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc_pos
    calc
      0 < c ^ 2 * (D.evalX η i x u + ((t.sup id : ℕ) : ℝ) * D.evalX πωB i x u) :=
        mul_pos hc2 hpos_u
      _ = c ^ 2 * D.evalX η i x u + ((t.sup id : ℕ) : ℝ) * (c ^ 2 * D.evalX πωB i x u) := by
        ring
  choose N_of hN_of using hLocalN
  let N : ℕ := Finset.univ.sup N_of
  let ω : Form11X := η + (N : ℝ) • πωB
  refine ⟨ω, ?_, D.hClass11 ω, ?_⟩
  · have hclass : D.classOfX ω = D.classOfX η + N • D.pullback (D.classOfB ωB) := by
      simp only [ω, map_add, Nat.cast_smul_eq_nsmul, map_nsmul, πωB, D.hClassPullback]
    rw [hclass]
    exact D.H2XQ.add_mem (D.hVQ_sub hη_VQ) (D.H2XQ.nsmul_mem (D.hPullbackQ _ hωB_Q) N)
  · intro i x v hv
    have hNi : N_of i ≤ N := Finset.le_sup (Finset.mem_univ i)
    have hNi_real : (N_of i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hNi
    have hpos_i := hN_of i x v hv
    have hnonneg_v : 0 ≤ D.evalX πωB i x v := hπωB_nonneg i x v
    have hmul : (N_of i : ℝ) * D.evalX πωB i x v ≤ (N : ℝ) * D.evalX πωB i x v :=
      mul_le_mul_of_nonneg_right hNi_real hnonneg_v
    rw [D.hEvalAdd, D.hEvalSmul]
    linarith

end MO381017

theorem OMA.solution : type_of% @OMA.S_mo_381017.main :=
  fun D => MO381017.kahler_fibration_projective D
