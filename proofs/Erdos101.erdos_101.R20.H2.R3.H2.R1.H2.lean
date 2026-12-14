import OMAReductions.R_Erdos101_erdos_101_R20_H2_R3_H2_R1

open Filter Topology

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R20_H2_R3_H2_R1.H2 := by
  intro T x k v c hx hv hT hdet
  classical
  let z0 : T → ℝ := fun p => x p
  let M : (T → ℝ) → Matrix (Fin k) (Fin k) ℝ := fun z r s => ∑ i : Fin 4,
    if v r i = c s then
      (∏ j ∈ Finset.univ.erase i, (z ⟨v r i, hT r i⟩ - z ⟨v r j, hT r j⟩))⁻¹ else 0
  have hM : ContinuousAt M z0 := by
    refine continuousAt_pi.2 fun r => continuousAt_pi.2 fun s => ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases h : v r i = c s
    · simp only [if_pos h]
      refine ContinuousAt.inv₀ ?_ ?_
      · exact (continuous_finsetProd _ fun j _ =>
          (continuous_apply (⟨v r i, hT r i⟩ : T)).sub
            (continuous_apply (⟨v r j, hT r j⟩ : T))).continuousAt
      · refine Finset.prod_ne_zero_iff.2 fun j hj => sub_ne_zero.2 ?_
        intro he
        have := hx (hT r i) (hT r j) he
        exact (Finset.mem_erase.1 hj).1 ((hv r) this).symm
    · simp only [if_neg h]
      exact continuousAt_const
  have hF : ContinuousAt (fun z => (M z).det) z0 :=
    (continuous_id.matrix_det).continuousAt.comp hM
  have e1 : ∀ᶠ z in 𝓝 z0, (M z).det ≠ 0 := hF.eventually_ne hdet
  have e2 : ∀ᶠ z in 𝓝 z0, ∀ p q : T, p ≠ q → z p ≠ z q := by
    refine Filter.eventually_all.2 fun p => Filter.eventually_all.2 fun q => ?_
    by_cases hpq : p = q
    · exact Filter.Eventually.of_forall fun z h => absurd hpq h
    · have hne : z0 p - z0 q ≠ 0 := by
        refine sub_ne_zero.2 fun he => hpq (Subtype.ext (hx p.2 q.2 he))
      have hc : Continuous fun z : T → ℝ => z p - z q :=
        (continuous_apply p).sub (continuous_apply q)
      have := hc.continuousAt.eventually_ne (x := z0) hne
      exact this.mono fun z hz _ he => hz (sub_eq_zero.2 he)
  obtain ⟨ε, pos, ball⟩ := Metric.eventually_nhds_iff.1 (e1.and e2)
  refine ⟨ε, pos, fun y hy => ?_⟩
  let z : T → ℝ := fun p => y p
  have hd : dist z z0 < ε := by
    refine (dist_pi_lt_iff pos).2 fun p => ?_
    rw [Real.dist_eq]
    exact hy p p.2
  obtain ⟨h1, h2⟩ := ball hd
  refine ⟨?_, h1⟩
  intro p hp q hq he
  by_contra hne
  exact h2 ⟨p, hp⟩ ⟨q, hq⟩ (fun h => hne (congrArg Subtype.val h)) he
