import OMAStatements.S_mo_270394
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

theorem OMA.solution : type_of% @OMA.S_mo_270394.main := by
  classical
  intro K _ n k hk f a hfa
  set I : Ideal (MvPowerSeries (Fin n) K) := Ideal.span (Set.range f)
  have hXk_mem : ∀ i : Fin n, (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ k ∈ I := by
    intro i
    rw [← hfa i]
    refine I.sum_mem fun j _ => I.mul_mem_left (a i j) ?_
    exact Ideal.subset_span ⟨j, rfl⟩
  let toExp : (Fin n → Fin k) → (Fin n →₀ ℕ) :=
    fun e => Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))
  let S : Finset (MvPowerSeries (Fin n) K ⧸ I) :=
    Finset.univ.image (fun e : Fin n → Fin k =>
      Ideal.Quotient.mk I (MvPowerSeries.monomial (toExp e) (1 : K)))
  rw [Module.finite_def]
  refine ⟨S, ?_⟩
  rw [eq_top_iff]
  intro q _
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
  let p : MvPowerSeries (Fin n) K :=
    ∑ e : Fin n → Fin k,
      (MvPowerSeries.coeff (toExp e) r) • MvPowerSeries.monomial (toExp e) (1 : K)
  have hp_mem : Ideal.Quotient.mk I p ∈ Submodule.span K (S : Set (MvPowerSeries (Fin n) K ⧸ I)) := by
    rw [map_sum]
    refine Submodule.sum_mem _ fun e _ => ?_
    have hsmul : Ideal.Quotient.mk I
        ((MvPowerSeries.coeff (toExp e) r) • MvPowerSeries.monomial (toExp e) (1 : K)) =
        (MvPowerSeries.coeff (toExp e) r) •
          Ideal.Quotient.mk I (MvPowerSeries.monomial (toExp e) (1 : K)) :=
      map_smul (Ideal.Quotient.mkₐ K I) _ _
    rw [hsmul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ e))
  have hsub_mem : r - p ∈ I := by
    set h : MvPowerSeries (Fin n) K := r - p
    have hh_zero : ∀ d : Fin n →₀ ℕ, (∀ i : Fin n, d i < k) → MvPowerSeries.coeff d h = 0 := by
      intro d hd
      simp only [h, map_sub, p, map_sum, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
      let e₀ : Fin n → Fin k := fun i => ⟨d i, hd i⟩
      have he₀ : toExp e₀ = d := by
        ext i
        simp [toExp, e₀]
      rw [Finset.sum_eq_single e₀]
      · simp [he₀]
      · intro e _ hne
        have hne' : toExp e ≠ d := by
          intro heq
          apply hne
          ext i
          have := congrArg (fun m : Fin n →₀ ℕ => m i) (heq.trans he₀.symm)
          simpa [toExp, e₀] using this
        simp [hne'.symm]
      · intro hmem
        exact absurd (Finset.mem_univ e₀) hmem
    let g : Fin n → MvPowerSeries (Fin n) K := fun i =>
      fun d => if ∀ j : Fin n, j < i → d j < k then MvPowerSeries.coeff (d + Finsupp.single i k) h else 0
    have hXpow : ∀ i : Fin n,
        (MvPowerSeries.X i : MvPowerSeries (Fin n) K) ^ k =
          MvPowerSeries.monomial (Finsupp.single i k) (1 : K) := by
      intro i
      ext d
      rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_monomial]
    have hcoeff_mul : ∀ (i : Fin n) (d : Fin n →₀ ℕ),
        MvPowerSeries.coeff d ((MvPowerSeries.X i) ^ k * g i) =
          if k ≤ d i ∧ ∀ j : Fin n, j < i → d j < k then MvPowerSeries.coeff d h else 0 := by
      intro i d
      rw [hXpow i, MvPowerSeries.coeff_monomial_mul]
      have hle : Finsupp.single i k ≤ d ↔ k ≤ d i := by
        rw [Finsupp.single_le_iff]
      by_cases hki : k ≤ d i
      · have hle' : Finsupp.single i k ≤ d := hle.mpr hki
        rw [if_pos hle', one_mul]
        change (if ∀ j : Fin n, j < i → (d - Finsupp.single i k) j < k
          then MvPowerSeries.coeff ((d - Finsupp.single i k) + Finsupp.single i k) h else 0) = _
        have hadd : (d - Finsupp.single i k) + Finsupp.single i k = d :=
          tsub_add_cancel_of_le hle'
        have hlt_iff : (∀ j : Fin n, j < i → (d - Finsupp.single i k) j < k) ↔
            (∀ j : Fin n, j < i → d j < k) := by
          constructor <;> intro H j hj
          · have hne : j ≠ i := ne_of_lt hj
            simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne] using H j hj
          · have hne : j ≠ i := ne_of_lt hj
            simpa [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hne] using H j hj
        rw [hadd]
        by_cases hall : ∀ j : Fin n, j < i → d j < k
        · rw [if_pos (hlt_iff.mpr hall), if_pos ⟨hki, hall⟩]
        · rw [if_neg (fun h' => hall (hlt_iff.mp h')), if_neg (fun h' => hall h'.2)]
      · have hle' : ¬ Finsupp.single i k ≤ d := fun h' => hki (hle.mp h')
        rw [if_neg hle', if_neg (fun h' => hki h'.1)]
    have hh_eq : h = ∑ i : Fin n, (MvPowerSeries.X i) ^ k * g i := by
      ext d
      rw [map_sum]
      simp_rw [hcoeff_mul]
      by_cases hex : ∃ i : Fin n, k ≤ d i
      · let T : Finset (Fin n) := Finset.univ.filter (fun i => k ≤ d i)
        have hT : T.Nonempty := by
          obtain ⟨i, hi⟩ := hex
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
        let i₀ : Fin n := T.min' hT
        have hi₀_mem : i₀ ∈ T := Finset.min'_mem T hT
        have hi₀_le : k ≤ d i₀ := (Finset.mem_filter.mp hi₀_mem).2
        have hi₀_min : ∀ j : Fin n, j < i₀ → d j < k := by
          intro j hj
          by_contra hge
          push Not at hge
          have hj_mem : j ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hge⟩
          exact not_le_of_gt hj (Finset.min'_le T j hj_mem)
        rw [Finset.sum_eq_single i₀]
        · rw [if_pos ⟨hi₀_le, hi₀_min⟩]
        · intro i _ hne
          rw [if_neg]
          rintro ⟨hki, hmin⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact not_lt_of_ge hki (hi₀_min i hlt)
          · exact not_lt_of_ge hi₀_le (hmin i₀ hgt)
        · intro hmem
          exact absurd (Finset.mem_univ i₀) hmem
      · push Not at hex
        rw [hh_zero d hex, Finset.sum_eq_zero]
        intro i _
        rw [if_neg]
        rintro ⟨hki, _⟩
        exact not_lt_of_ge hki (hex i)
    rw [hh_eq]
    exact I.sum_mem fun i _ => I.mul_mem_right (g i) (hXk_mem i)
  have hmk : Ideal.Quotient.mk I r = Ideal.Quotient.mk I p := by
    rw [Ideal.Quotient.eq]
    exact hsub_mem
  rw [hmk]
  exact hp_mem
