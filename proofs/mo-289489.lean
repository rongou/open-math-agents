import OMAStatements.S_mo_289489

section

open Polynomial

private lemma hasDerivAt_log_ratio_add_poly (P : ℝ[X]) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ => Real.log (t / (1 - t)) + P.eval t)
      ((1 + x * (1 - x) * P.derivative.eval x) / (x * (1 - x))) x := by
  have h1mx : 0 < 1 - x := sub_pos.mpr hx1
  have hdiv : HasDerivAt (fun t : ℝ => t / (1 - t)) ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ => t) 1 x := hasDerivAt_id x
    have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
      simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id x)
    exact hnum.fun_div hden (ne_of_gt h1mx)
  have hlog : HasDerivAt (fun t : ℝ => Real.log (t / (1 - t)))
      (((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) / (x / (1 - x))) x :=
    hdiv.log (ne_of_gt (div_pos hx0 h1mx))
  have hpoly : HasDerivAt (fun t : ℝ => P.eval t) (P.derivative.eval x) x :=
    P.hasDerivAt x
  have hsum := hlog.fun_add hpoly
  have hx0' : x ≠ 0 := ne_of_gt hx0
  have h1mx' : 1 - x ≠ 0 := ne_of_gt h1mx
  have heq : ((1 * (1 - x) - x * (-1)) / (1 - x) ^ 2) / (x / (1 - x)) + P.derivative.eval x =
      (1 + x * (1 - x) * P.derivative.eval x) / (x * (1 - x)) := by
    field_simp
    ring
  rw [← heq]
  exact hsum

end

theorem OMA.solution : type_of% @OMA.S_mo_289489.main := by
  intro P
  let f : ℝ → ℝ := fun x => Real.log (x / (1 - x)) + Polynomial.eval x P
  let Q : Polynomial ℝ := 1 + Polynomial.X * (1 - Polynomial.X) * Polynomial.derivative P
  have hQ_ne : Q ≠ 0 := by
    intro h0
    have h1 : Q.eval 0 = 0 := by rw [h0]; simp
    simp [Q] at h1
  let R : Finset ℝ := Q.roots.toFinset
  by_contra hinf
  have hinf' : Set.Infinite {x : ℝ | 0 < x ∧ x < 1 ∧ f x = 0} := hinf
  obtain ⟨T, hT_sub, hT_card⟩ := hinf'.exists_subset_card_eq (R.card + 2)
  let e : Fin (R.card + 2) ↪o ℝ := T.orderEmbOfFin hT_card
  have he_mem : ∀ i : Fin (R.card + 2), 0 < e i ∧ e i < 1 ∧ f (e i) = 0 := fun i =>
    hT_sub (T.orderEmbOfFin_mem hT_card i)
  have hrolle : ∀ i : Fin (R.card + 1),
      ∃ c : ℝ, e i.castSucc < c ∧ c < e i.succ ∧ c ∈ R := by
    intro i
    have hlt : e i.castSucc < e i.succ := e.strictMono Fin.castSucc_lt_succ
    have hcont : ContinuousOn f (Set.Icc (e i.castSucc) (e i.succ)) := by
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (he_mem i.castSucc).1 hx.1
      have hx1 : x < 1 := lt_of_le_of_lt hx.2 (he_mem i.succ).2.1
      exact (hasDerivAt_log_ratio_add_poly P hx0 hx1).continuousAt.continuousWithinAt
    have heq : f (e i.castSucc) = f (e i.succ) := by
      rw [(he_mem i.castSucc).2.2, (he_mem i.succ).2.2]
    obtain ⟨c, ⟨hc1, hc2⟩, hderiv⟩ := exists_deriv_eq_zero hlt hcont heq
    have hc0 : 0 < c := lt_trans (he_mem i.castSucc).1 hc1
    have hc1' : c < 1 := lt_trans hc2 (he_mem i.succ).2.1
    have hfc : deriv f c = (1 + c * (1 - c) * P.derivative.eval c) / (c * (1 - c)) :=
      (hasDerivAt_log_ratio_add_poly P hc0 hc1').deriv
    rw [hfc] at hderiv
    have hden_ne : c * (1 - c) ≠ 0 := mul_ne_zero (ne_of_gt hc0) (ne_of_gt (sub_pos.mpr hc1'))
    have hnum_zero : 1 + c * (1 - c) * P.derivative.eval c = 0 :=
      (div_eq_zero_iff.mp hderiv).resolve_right hden_ne
    have hQc : Q.eval c = 0 := by
      simp [Q, hnum_zero]
    refine ⟨c, hc1, hc2, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne]
    exact hQc
  choose g hg using hrolle
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : e i.succ ≤ e j.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
      have h2 : g i < g j := lt_trans (hg i).2.1 (lt_of_le_of_lt h1 (hg j).1)
      exact ne_of_lt h2 hij
    · have h1 : e j.succ ≤ e i.castSucc := e.monotone (Fin.succ_le_castSucc_iff.mpr hgt)
      have h2 : g j < g i := lt_trans (hg j).2.1 (lt_of_le_of_lt h1 (hg i).1)
      exact ne_of_gt h2 hij
  have hcard : Fintype.card (Fin (R.card + 1)) ≤ R.card := by
    have hsub : Finset.image g Finset.univ ⊆ R := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact (hg i).2.2
    calc
      Fintype.card (Fin (R.card + 1)) = (Finset.image g Finset.univ).card := by
        rw [Finset.card_image_of_injective _ hg_inj, Finset.card_univ]
      _ ≤ R.card := Finset.card_le_card hsub
  simp at hcard
