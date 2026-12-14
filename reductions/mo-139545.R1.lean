import OMAStatements.S_mo_139545

/-!
# A trace obstruction for a full group C*-algebra

Credit: @UlteriorAI. The obstruction is Grothendieck's trace criterion, as
discussed in Section 1 of Andrzej Szankowski's "B(H) does not have the
approximation property" (https://doi.org/10.1007/BF02392870).

We use the free group on two generators, a candidate proposed by Narutaka
Ozawa in the source discussion (https://mathoverflow.net/questions/139545).
The vanishing test only involves the canonical group unitaries. Their linear
span is dense, so the operator encoded by the absolutely convergent series
vanishes everywhere although the sum of the diagonal evaluations is nonzero.
-/

namespace OMA.R_mo_139545_R1

open OMA.S_mo_139545
open Filter Topology

/-- Construct the full C*-algebra of the free group on two generators. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : CStarAlgebra A) (u : FreeGroup (Fin 2) →* unitary A),
    IsFullGroupCStarAlgebra (FreeGroup (Fin 2)) A u

/-- Find a trace obstruction in the full C*-algebra of the free group on two generators. -/
def H2 : Prop :=
  ∀ (A : Type) [CStarAlgebra A] (u : FreeGroup (Fin 2) →* unitary A),
    IsFullGroupCStarAlgebra (FreeGroup (Fin 2)) A u →
      ∃ (x : ℕ → A) (f : ℕ → A →L[ℂ] ℂ),
        Tendsto x atTop (𝓝 0) ∧ Summable (fun n => ‖f n‖) ∧
        (∀ g, (∑' n, f n (u g : A) • x n) = 0) ∧
        (∑' n, f n (x n)) ≠ 0

section
variable {A : Type} [CStarAlgebra A]

private theorem annihilates_group_span {G : Type} [Group G] {u : G →* unitary A}
    (hu : IsFullGroupCStarAlgebra G A u) (F : A →L[ℂ] A)
    (hF : ∀ g, F (u g : A) = 0) : F = 0 := by
  let v : G →* A := (unitary A).subtype.comp u
  have hstar : star (Set.range v) ⊆ Set.range v := by
    rw [← Set.image_star]
    rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    change ↑(u g⁻¹) = star (↑(u g) : A)
    rw [map_inv, ← Unitary.star_eq_inv]
    rfl
  have hspan : Dense (Submodule.span ℂ (Set.range v) : Set A) := by
    have hd := hu.1
    change Dense (StarAlgebra.adjoin ℂ (Set.range v) : Set A) at hd
    rw [← show (StarAlgebra.adjoin ℂ (Set.range v) : Set A) =
        (Submodule.span ℂ (Set.range v) : Set A) from by
      change ((StarAlgebra.adjoin ℂ (Set.range v)).toSubalgebra.toSubmodule : Set A) = _
      rw [StarAlgebra.adjoin_eq_span, Set.union_eq_left.mpr hstar]
      have hc : Submonoid.closure (Set.range v) = MonoidHom.mrange v :=
        Submonoid.closure_eq (MonoidHom.mrange v)
      rw [hc]
      rfl]
    exact hd
  have hker : Submodule.span ℂ (Set.range v) ≤ F.toLinearMap.ker :=
    Submodule.span_le.mpr (by rintro _ ⟨g, rfl⟩; exact hF g)
  ext a
  have hall := closure_minimal
    (show (Submodule.span ℂ (Set.range v) : Set A) ⊆ {a | F a = 0} from hker)
    (isClosed_eq F.continuous continuous_const)
  exact hall (hspan a)

private theorem rank_trace_zero
    (trace : (A →L[ℂ] A) →ₗ[ℂ] ℂ)
    (htrace : ∀ (f : A →L[ℂ] ℂ) (y : A), trace (f.smulRight y) = 0)
    (T : A →L[ℂ] A) [FiniteDimensional ℂ (LinearMap.range T.toLinearMap)] :
    trace T = 0 := by
  let R := LinearMap.range T.toLinearMap
  let b := Module.finBasis ℂ R
  let T' : A →L[ℂ] R := T.codRestrict R (fun a => ⟨a, rfl⟩)
  let coord (i : Fin (Module.finrank ℂ R)) : A →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap (b.coord i)).comp T'
  have hdecomp : T = ∑ i, (coord i).smulRight (b i : A) := by
    ext a
    have hb := congrArg R.subtype (b.sum_repr (T' a))
    rw [map_sum] at hb
    change _ = T a at hb
    simpa [coord, Module.Basis.coord_apply] using hb.symm
  rw [hdecomp, map_sum]
  exact Finset.sum_eq_zero fun i _ => htrace (coord i) (b i : A)

private theorem trace_obstruction {G : Type} [Group G] {u : G →* unitary A}
    (hu : IsFullGroupCStarAlgebra G A u)
    (x : ℕ → A) (f : ℕ → A →L[ℂ] ℂ) (hx : Tendsto x atTop (𝓝 0))
    (hf : Summable (fun n => ‖f n‖))
    (hzero : ∀ g, (∑' n, f n (u g : A) • x n) = 0)
    (hnz : (∑' n, f n (x n)) ≠ 0) :
    ¬ HasApproximationProperty A := by
  intro hap
  let K := insert 0 (Set.range x)
  have hK : IsCompact K := hx.isCompact_insert_range
  obtain ⟨C, hC⟩ := (Metric.isBounded_iff_subset_ball (0 : A)).mp hK.isBounded
  have hbound (n : ℕ) : ‖x n‖ ≤ C :=
    (by simpa only [Metric.mem_ball, dist_zero_right] using
      hC (Set.mem_insert_of_mem _ (Set.mem_range_self n)) : ‖x n‖ < C).le
  let nuclear : A →L[ℂ] A := ∑' n, (f n).smulRight (x n)
  have hN : Summable (fun n => (f n).smulRight (x n)) :=
    Summable.of_norm_bounded (hf.mul_right C) fun n =>
      (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans
        (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg _))
  have hNx (a : A) : nuclear a = ∑' n, f n a • x n := by
    change ContinuousLinearMap.apply ℂ A a (∑' n, (f n).smulRight (x n)) = _
    rw [ContinuousLinearMap.map_tsum _ hN]
    rfl
  have hNzero : nuclear = 0 :=
    annihilates_group_span hu nuclear fun g => (hNx (u g : A)).trans (hzero g)
  have hpoint (T : A →L[ℂ] A) : Summable (fun n => f n (T (x n))) := by
    refine Summable.of_norm_bounded (E := ℂ) (hf.mul_right (‖T‖ * C)) ?_
    intro n
    refine ((f n).le_opNorm (T (x n))).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg (f n))
    exact (T.le_opNorm (x n)).trans
      (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg T))
  let trace : (A →L[ℂ] A) →ₗ[ℂ] ℂ :=
    { toFun := fun T => ∑' n, f n (T (x n))
      map_add' := fun T S => by
        simp only [add_apply, map_add]
        exact (hpoint T).tsum_add (hpoint S)
      map_smul' := fun c T => by
        simp only [smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        exact tsum_mul_left }
  have htrace (T : A →L[ℂ] A) : trace T = ∑' n, f n (T (x n)) := rfl
  have hrank (l : A →L[ℂ] ℂ) (a : A) : trace (l.smulRight a) = 0 := by
    rw [htrace]
    have hs : Summable (fun n => f n a • x n) := by
      exact (hN.hasSum.mapL (ContinuousLinearMap.apply ℂ A a)).summable
    have hzero' : l (nuclear a) = 0 := by rw [hNzero]; simp
    rw [hNx, l.map_tsum hs] at hzero'
    rw [← hzero']
    apply tsum_congr
    intro n
    simp [smul_eq_mul, mul_comm]
  let I : A →L[ℂ] A := ContinuousLinearMap.id ℂ A
  have hI : trace I ≠ 0 := by simpa [htrace, I] using hnz
  let M : ℝ := ∑' n, ‖f n‖
  have hM : 0 ≤ M := tsum_nonneg fun n => norm_nonneg _
  let ε : ℝ := ‖trace I‖ / (M + 1)
  have hε : 0 < ε := div_pos (norm_pos_iff.mpr hI) (by linarith)
  obtain ⟨T, hfin, hclose⟩ := hap K hK ε hε
  have hT := @rank_trace_zero A _ trace hrank T hfin
  have hle (n : ℕ) : ‖f n ((I - T) (x n))‖ ≤ ‖f n‖ * ε := by
    apply ((f n).le_opNorm _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa [I, norm_sub_rev] using (hclose (x n) (Set.mem_insert_of_mem _ (Set.mem_range_self n))).le
  have hs := Summable.of_nonneg_of_le (fun n => norm_nonneg (f n ((I - T) (x n)))) hle (hf.mul_right ε)
  have ht := norm_tsum_le_tsum_norm hs
  rw [← htrace, map_sub, hT, sub_zero] at ht
  have hb := ht.trans (Summable.tsum_le_tsum hle hs (hf.mul_right ε))
  rw [tsum_mul_right] at hb
  have hstrict : M * ε < ‖trace I‖ := by
    calc
      M * ε < (M + 1) * ε := by gcongr; linarith
      _ = ‖trace I‖ := by
        dsimp [ε]
        rw [mul_div_cancel₀ _ (by linarith : M + 1 ≠ 0)]
  exact (not_lt_of_ge hb) hstrict

end

theorem main : H1 → H2 → type_of% @OMA.S_mo_139545.main := by
  rintro ⟨A, instA, u, hu⟩ h
  obtain ⟨x, f, hx, hf, hzero, hnz⟩ := h A u hu
  exact ⟨FreeGroup (Fin 2), inferInstance, A, instA, u, hu,
    trace_obstruction hu x f hx hf hzero hnz⟩

end OMA.R_mo_139545_R1
