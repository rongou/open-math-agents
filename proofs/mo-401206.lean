import OMAStatements.S_mo_401206

/-!
The morphism `(x,y) ↦ [1:x]` sends each line `x = a` to a different
point of the projective line. In the standard projective closure of the affine plane,
all these lines pass through `[0:0:1]`.
-/

namespace OMA.P_mo_401206

open OMA.S_mo_401206
open MvPolynomial

private theorem affinePlane : affineVariety (Set.univ : Set (Affine ℂ 2)) := by
  refine ⟨⟨∅, by simp⟩, ⟨0, Set.mem_univ _⟩, ?_⟩
  intro p q h
  have hpq : p * q = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [map_mul, map_zero]
    exact mul_eq_zero.mpr (h (Set.mem_univ x))
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · left
    intro x _
    exact map_zero (eval x)
  · right
    intro x _
    exact map_zero (eval x)

private theorem projectiveLine : projectiveVariety (Set.univ : Set (Proj ℂ 1)) := by
  refine ⟨⟨∅, by simp, by simp⟩, ⟨chart 0, Set.mem_univ _⟩, ?_⟩
  intro p q _ _ _ _ h
  have hpq : p * q = 0 := by
    apply MvPolynomial.funext_set (fun _ => ({0}ᶜ : Set ℂ))
      (fun _ => by
        simpa [Set.compl_eq_univ_sdiff] using
          Set.infinite_univ.sdiff (Set.finite_singleton (0 : ℂ)))
    intro v hv
    have hv0 : v ≠ 0 := by
      intro heq
      have h0 := hv (0 : Fin 2) (Set.mem_univ _)
      simp [heq] at h0
    have hz := h (Set.mem_univ (Projectivization.mk ℂ v hv0))
    rw [map_mul, map_zero]
    rcases hz with hp | hq
    · exact mul_eq_zero.mpr (Or.inl (hp v hv0 rfl))
    · exact mul_eq_zero.mpr (Or.inr (hq v hv0 rfl))
  rcases mul_eq_zero.mp hpq with rfl | rfl
  · exact Or.inl (fun _ _ v _ _ => map_zero (eval v))
  · exact Or.inr (fun _ _ v _ _ => map_zero (eval v))

private noncomputable def projection (x : Affine ℂ 2) : Proj ℂ 1 := chart ![x 0]

private theorem projection_regular :
    affineRegularOn (Set.univ : Set (Affine ℂ 2)) projection := by
  intro x _
  refine ⟨1, ![1, X 0], by simp, ?_⟩
  intro y _ _
  have hvec : (fun i => eval y (![1, X 0] i)) = chartVector ![y 0] := by
    funext i
    fin_cases i <;> simp [chartVector]
  unfold projection chart
  rw [hvec]
  exact ⟨_, rfl⟩

private def curve (a t : ℂ) : Affine ℂ 3 := ![t, a * t, 1]

private theorem curve_ne (a t : ℂ) : curve a t ≠ 0 := by
  intro h
  have hcoord := congrFun h (2 : Fin 3)
  simp [curve] at hcoord

private theorem curve_continuous (a : ℂ) : Continuous (curve a) := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_id
  · exact continuous_const.mul continuous_id
  · exact continuous_const

private theorem curve_zero (a : ℂ) : curve a 0 = curve 0 0 := by
  funext i
  fin_cases i <;> simp [curve]

private theorem curve_eq_chart (a t : ℂ) (ht : t ≠ 0) :
    Projectivization.mk ℂ (curve a t) (curve_ne a t) = chart ![a, t⁻¹] := by
  unfold chart
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  refine ⟨t, ?_⟩
  funext i
  fin_cases i <;> simp [curve, chartVector, Pi.smul_apply, smul_eq_mul, mul_comm, ht]

private theorem zero_at_zero {g : ℂ → ℂ} (hg : Continuous g)
    (h : ∀ t ≠ 0, g t = 0) : g 0 = 0 := by
  have hclosed : IsClosed {t | g t = 0} := isClosed_eq hg continuous_const
  have hsub : ({0}ᶜ : Set ℂ) ⊆ {t | g t = 0} := fun t ht => h t ht
  have hmem : (0 : ℂ) ∈ closure ({0}ᶜ : Set ℂ) := dense_compl_singleton 0 0
  exact hclosed.closure_subset (closure_mono hsub hmem)

private theorem chart_mem_closure {n : ℕ} {S : Set (Affine ℂ n)}
    {x : Affine ℂ n} (hx : x ∈ S) : chart x ∈ projectiveClosure S :=
  fun _ _ _ h => h ⟨x, hx, rfl⟩

private theorem infinity_mem :
    Projectivization.mk ℂ (curve 0 0) (curve_ne 0 0) ∈
      projectiveClosure (Set.univ : Set (Affine ℂ 2)) := by
  intro q _ _ h p hp heq
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mp heq
  rw [← hc]
  apply zero_at_zero
    ((MvPolynomial.continuous_eval (p := q)).comp ((curve_continuous 0).const_smul c))
  intro t ht
  have hv : c • curve 0 t ≠ 0 := smul_ne_zero (Units.ne_zero c) (curve_ne 0 t)
  have hm : Projectivization.mk ℂ (c • curve 0 t) hv =
      Projectivization.mk ℂ (curve 0 t) (curve_ne 0 t) :=
    (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).2 ⟨c, rfl⟩
  exact h ⟨![0, t⁻¹], Set.mem_univ _, rfl⟩ _ hv (hm.trans (curve_eq_chart 0 t ht))

private theorem coord_relation (v : Affine ℂ 2) (hv : v ≠ 0) (a : ℂ)
    (h : Projectivization.mk ℂ v hv = chart ![a]) : v 1 = a * v 0 := by
  unfold chart at h
  obtain ⟨c, rfl⟩ := (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mp h
  simp [chartVector, Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem projection_no_extension (F : Proj ℂ 2 → Proj ℂ 1)
    (hF : projectiveRegularOn (projectiveClosure (Set.univ : Set (Affine ℂ 2))) F)
    (hAgree : ∀ x : Affine ℂ 2, F (chart x) = projection x) : False := by
  obtain ⟨q, _, _, P, _, _, hq, hrepr⟩ := hF _ (curve_ne 0 0) infinity_mem
  have hrelation (a : ℂ) :
      eval (curve 0 0) (P 1) = a * eval (curve 0 0) (P 0) := by
    have heval (r : MvPolynomial (Fin 3) ℂ) :
        Continuous (fun t => eval (curve a t) r) :=
      (MvPolynomial.continuous_eval (p := r)).comp (curve_continuous a)
    have hvanish :
        eval (curve a 0) q *
            (eval (curve a 0) (P 1) - a * eval (curve a 0) (P 0)) = 0 := by
      apply zero_at_zero ((heval q).mul ((heval (P 1)).sub (continuous_const.mul (heval (P 0)))))
      intro t ht
      change eval (curve a t) q * (eval (curve a t) (P 1) - a * eval (curve a t) (P 0)) = 0
      by_cases hqt : eval (curve a t) q = 0
      · simp [hqt]
      have heq := curve_eq_chart a t ht
      have hm : Projectivization.mk ℂ (curve a t) (curve_ne a t) ∈
          projectiveClosure (Set.univ : Set (Affine ℂ 2)) :=
        heq ▸ chart_mem_closure (Set.mem_univ ![a, t⁻¹])
      obtain ⟨hv, hval⟩ := hrepr _ (curve_ne a t) hm hqt
      rw [heq, hAgree] at hval
      have hcoords := coord_relation _ hv a (by simpa [projection] using hval)
      rw [sub_eq_zero.mpr hcoords, mul_zero]
    rw [curve_zero] at hvanish
    exact sub_eq_zero.mp ((mul_eq_zero.mp hvanish).resolve_left hq)
  obtain ⟨hv, _⟩ := hrepr _ (curve_ne 0 0) infinity_mem hq
  have h1 : eval (curve 0 0) (P 1) = 0 := by simpa using hrelation 0
  have h0 : eval (curve 0 0) (P 0) = 0 := by simpa [h1] using (hrelation 1).symm
  apply hv
  funext i
  fin_cases i
  · exact h0
  · exact h1

theorem main : ¬ (type_of% @OMA.S_mo_401206.main) := by
  intro h
  obtain ⟨F, _, hF, hAgree⟩ :=
    h ℂ 2 1 Set.univ Set.univ projection affinePlane projectiveLine
      (fun _ _ => Set.mem_univ _) projection_regular
  exact projection_no_extension F hF (fun x => hAgree x (Set.mem_univ x))

end OMA.P_mo_401206

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_401206.main) := OMA.P_mo_401206.main
