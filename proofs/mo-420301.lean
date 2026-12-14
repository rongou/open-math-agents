import OMAStatements.S_mo_420301
-- Credit: @dynamicwebpaige
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

theorem OMA.solution : type_of% @OMA.S_mo_420301.main := by
  intro n d k L G hreg _hk3 _hkn hnkL _hLn
  classical
  have h_prod_rankCount : ∀ (S : Finset (Fin n)) (π : Equiv.Perm (Fin n)),
      ∏ v ∈ S, (S.filter (fun u => π v ≤ π u)).card = S.card.factorial := by
    intro S
    induction hcard : S.card generalizing S with
    | zero =>
      intro π
      rw [Finset.card_eq_zero.mp hcard]
      simp
    | succ m ih =>
      intro π
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀S, hv₀min⟩ := Finset.exists_min_image S π hne
      rw [← Finset.mul_prod_erase S _ hv₀S]
      have hv₀_filter : S.filter (fun u => π v₀ ≤ π u) = S := by
        ext u
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        exact hv₀min u
      rw [hv₀_filter, hcard, Nat.factorial_succ]
      congr 1
      have h_rest : ∀ v ∈ S.erase v₀,
          S.filter (fun u => π v ≤ π u) = (S.erase v₀).filter (fun u => π v ≤ π u) := by
        intro v hv
        have hvv₀ : v ≠ v₀ := (Finset.mem_erase.mp hv).1
        have hvS : v ∈ S := (Finset.mem_erase.mp hv).2
        have hlt : π v₀ < π v :=
          lt_of_le_of_ne (hv₀min v hvS) (fun h => hvv₀ (π.injective h.symm))
        ext u
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨huS, hle⟩
          refine ⟨⟨?_, huS⟩, hle⟩
          rintro rfl
          exact not_lt_of_ge hle hlt
        · rintro ⟨⟨_, huS⟩, hle⟩
          exact ⟨huS, hle⟩
      rw [Finset.prod_congr rfl (fun v hv => congrArg Finset.card (h_rest v hv))]
      exact ih (S.erase v₀) (by rw [Finset.card_erase_of_mem hv₀S, hcard]; simp) π
  have h_perm_bound : ∀ (B : Fin n → Finset (Fin n)),
      ((Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => ∀ i, σ i ∈ B i)).card : ℝ) ≤
        ∏ i : Fin n, OMA.S_mo_420301.rowFactor (B i).card := by
    intro B
    let P : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (fun σ => ∀ i, σ i ∈ B i)
    change (P.card : ℝ) ≤ ∏ i : Fin n, OMA.S_mo_420301.rowFactor (B i).card
    by_cases hP : P.Nonempty
    · have hP_pos : (0 : ℝ) < (P.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hP)
      let N : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Fin n → Finset (Fin n) :=
        fun π σ i => (B i).filter (fun j => ∀ i' : Fin n, π i' < π i → j ≠ σ i')
      let c : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Fin n → ℕ :=
        fun π σ i => (N π σ i).card
      have hc_pos : ∀ π, ∀ σ ∈ P, ∀ i, 0 < c π σ i := by
        intro π σ hσ i
        refine Finset.card_pos.mpr ⟨σ i, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσ).2 i, ?_⟩⟩
        intro i' hi' heq
        have : i = i' := σ.injective heq
        subst this
        exact lt_irrefl _ hi'
      have h_prob_le_one : ∀ π : Equiv.Perm (Fin n),
          ∑ σ ∈ P, ∏ i : Fin n, ((c π σ i : ℝ)⁻¹) ≤ 1 := by
        intro π
        let Pt : ℕ → (Fin n → Fin n) → Finset (Equiv.Perm (Fin n)) :=
          fun t g => P.filter (fun σ => ∀ i : Fin n, (π i : ℕ) < t → σ i = g i)
        let W : ℕ → (Fin n → Fin n) → ℝ :=
          fun t g =>
            ∑ σ ∈ Pt t g, ∏ i ∈ Finset.univ.filter (fun i => t ≤ (π i : ℕ)), ((c π σ i : ℝ)⁻¹)
        have hW : ∀ k : ℕ, k ≤ n → ∀ g : Fin n → Fin n, W (n - k) g ≤ 1 := by
          intro k
          induction k with
          | zero =>
            intro _ g
            simp only [Nat.sub_zero, W]
            have hfilt : Finset.univ.filter (fun i : Fin n => n ≤ (π i : ℕ)) = ∅ := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, not_le]
              exact (π i).isLt
            simp only [hfilt, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard_le : (Pt n g).card ≤ 1 := by
              refine Finset.card_le_one.mpr ?_
              intro σ₁ hσ₁ σ₂ hσ₂
              refine Equiv.ext fun i => ?_
              have h1 := (Finset.mem_filter.mp hσ₁).2 i (π i).isLt
              have h2 := (Finset.mem_filter.mp hσ₂).2 i (π i).isLt
              exact h1.trans h2.symm
            exact_mod_cast hcard_le
          | succ k ih =>
            intro hk g
            set t : ℕ := n - (k + 1)
            have ht : t < n := by omega
            have ht1 : t + 1 = n - k := by omega
            let v : Fin n := π.symm ⟨t, ht⟩
            have hπv : (π v : ℕ) = t := by simp [v]
            let A : Finset (Fin n) :=
              (B v).filter (fun j => ∀ i' : Fin n, (π i' : ℕ) < t → j ≠ g i')
            by_cases hA : A.Nonempty
            · have h_maps : ∀ σ ∈ Pt t g, σ v ∈ A := by
                intro σ hσ
                have hσP : σ ∈ P := (Finset.mem_filter.mp hσ).1
                have hσg : ∀ i', (π i' : ℕ) < t → σ i' = g i' := (Finset.mem_filter.mp hσ).2
                refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσP).2 v, ?_⟩
                intro i' hi' heq
                rw [← hσg i' hi'] at heq
                have : v = i' := σ.injective heq
                subst this
                omega
              have h_c_eq : ∀ σ ∈ Pt t g, c π σ v = A.card := by
                intro σ hσ
                have hσg : ∀ i', (π i' : ℕ) < t → σ i' = g i' := (Finset.mem_filter.mp hσ).2
                dsimp only [c, N, A]
                congr 1
                ext j
                simp only [Finset.mem_filter]
                refine and_congr_right fun _ => ?_
                constructor
                · intro h i' hi'
                  rw [← hσg i' hi']
                  exact h i' (by change (π i' : ℕ) < (π v : ℕ); omega)
                · intro h i' hi'
                  have hi't : (π i' : ℕ) < t := by
                    have : (π i' : ℕ) < (π v : ℕ) := hi'
                    omega
                  rw [hσg i' hi't]
                  exact h i' hi't
              have h_filt_split :
                  Finset.univ.filter (fun i : Fin n => t ≤ (π i : ℕ)) =
                  insert v (Finset.univ.filter (fun i : Fin n => t + 1 ≤ (π i : ℕ))) := by
                ext i
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
                constructor
                · intro hi
                  by_cases hEq : (π i : ℕ) = t
                  · left
                    apply π.injective
                    exact Fin.ext (by omega)
                  · right; omega
                · rintro (rfl | hi) <;> omega
              have hv_notMem : v ∉ Finset.univ.filter (fun i : Fin n => t + 1 ≤ (π i : ℕ)) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
                omega
              have h_fiber : ∀ j ∈ A,
                  (Pt t g).filter (fun σ => σ v = j) = Pt (t + 1) (Function.update g v j) := by
                intro j _
                ext σ
                simp only [Finset.mem_filter, Pt]
                constructor
                · rintro ⟨⟨hσP, hσg⟩, hσv⟩
                  refine ⟨hσP, ?_⟩
                  intro i hi
                  by_cases hiv : i = v
                  · subst hiv
                    simp [hσv]
                  · have hi' : (π i : ℕ) < t := by
                      have hne : (π i : ℕ) ≠ t := by
                        intro heq
                        apply hiv
                        apply π.injective
                        exact Fin.ext (by omega)
                      omega
                    simp [Function.update_of_ne hiv, hσg i hi']
                · rintro ⟨hσP, hσu⟩
                  refine ⟨⟨hσP, ?_⟩, ?_⟩
                  · intro i hi
                    have hiv : i ≠ v := by
                      rintro rfl
                      omega
                    have := hσu i (by omega)
                    simpa [Function.update_of_ne hiv] using this
                  · have := hσu v (by omega)
                    simpa using this
              calc W t g
                  = ∑ σ ∈ Pt t g, ((A.card : ℝ)⁻¹) *
                      ∏ i ∈ Finset.univ.filter (fun i => t + 1 ≤ (π i : ℕ)),
                        ((c π σ i : ℝ)⁻¹) := by
                    refine Finset.sum_congr rfl fun σ hσ => ?_
                    rw [h_filt_split, Finset.prod_insert hv_notMem, h_c_eq σ hσ]
                _ = ((A.card : ℝ)⁻¹) *
                      ∑ σ ∈ Pt t g,
                        ∏ i ∈ Finset.univ.filter (fun i => t + 1 ≤ (π i : ℕ)),
                          ((c π σ i : ℝ)⁻¹) := by
                    rw [← Finset.mul_sum]
                _ = ((A.card : ℝ)⁻¹) *
                      ∑ j ∈ A, ∑ σ ∈ (Pt t g).filter (fun σ => σ v = j),
                        ∏ i ∈ Finset.univ.filter (fun i => t + 1 ≤ (π i : ℕ)),
                          ((c π σ i : ℝ)⁻¹) := by
                    rw [Finset.sum_fiberwise_of_maps_to h_maps]
                _ = ((A.card : ℝ)⁻¹) * ∑ j ∈ A, W (t + 1) (Function.update g v j) := by
                    congr 1
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [h_fiber j hj]
                _ ≤ ((A.card : ℝ)⁻¹) * ∑ _j ∈ A, (1 : ℝ) := by
                    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
                    refine Finset.sum_le_sum fun j _ => ?_
                    rw [ht1]
                    exact ih (by omega) (Function.update g v j)
                _ = 1 := by
                    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
                    have hApos : (A.card : ℝ) ≠ 0 :=
                      Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
                    exact inv_mul_cancel₀ hApos
            · have hPt_empty : Pt t g = ∅ := by
                rw [Finset.eq_empty_iff_forall_notMem]
                intro σ hσ
                have hσP : σ ∈ P := (Finset.mem_filter.mp hσ).1
                have hσg : ∀ i', (π i' : ℕ) < t → σ i' = g i' := (Finset.mem_filter.mp hσ).2
                have hmem : σ v ∈ A := by
                  refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hσP).2 v, ?_⟩
                  intro i' hi' heq
                  rw [← hσg i' hi'] at heq
                  have : v = i' := σ.injective heq
                  subst this
                  omega
                exact hA ⟨σ v, hmem⟩
              simp [W, hPt_empty]
        have h0 := hW n (le_refl n) id
        rw [Nat.sub_self] at h0
        have hPt0 : Pt 0 id = P := by
          ext σ
          simp [Pt]
        have hfilt0 : Finset.univ.filter (fun i : Fin n => 0 ≤ (π i : ℕ)) = Finset.univ := by
          ext i
          simp
        simpa only [W, hPt0, hfilt0] using h0
      have h_log_per_pi : ∀ π : Equiv.Perm (Fin n),
          (P.card : ℝ) * Real.log (P.card : ℝ) ≤
            ∑ σ ∈ P, ∑ i : Fin n, Real.log (c π σ i : ℝ) := by
        intro π
        have hstep : ∀ σ ∈ P,
            Real.log (P.card : ℝ) - ∑ i : Fin n, Real.log (c π σ i : ℝ) ≤
              (P.card : ℝ) * (∏ i : Fin n, ((c π σ i : ℝ)⁻¹)) - 1 := by
          intro σ hσ
          have hprod_pos : (0 : ℝ) < ∏ i : Fin n, ((c π σ i : ℝ)⁻¹) :=
            Finset.prod_pos fun i _ => inv_pos.mpr (Nat.cast_pos.mpr (hc_pos π σ hσ i))
          have h1 := Real.log_le_sub_one_of_pos (mul_pos hP_pos hprod_pos)
          rw [Real.log_mul hP_pos.ne' hprod_pos.ne',
            Real.log_prod (fun i _ => (inv_pos.mpr (Nat.cast_pos.mpr (hc_pos π σ hσ i))).ne')] at h1
          have h2 : ∑ i : Fin n, Real.log ((c π σ i : ℝ)⁻¹) =
              - ∑ i : Fin n, Real.log (c π σ i : ℝ) := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => Real.log_inv _
          linarith
        have hsum := Finset.sum_le_sum hstep
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
        have hprob := h_prob_le_one π
        nlinarith
      have h_avg_c : ∀ σ ∈ P, ∀ i : Fin n,
          ∑ π : Equiv.Perm (Fin n), Real.log (c π σ i : ℝ) =
            (n.factorial : ℝ) * (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) := by
        intro σ hσ i
        let S : Finset (Fin n) := (B i).map σ.symm.toEmbedding
        have hScard : S.card = (B i).card := Finset.card_map _
        have hiS : i ∈ S := by
          refine Finset.mem_map.mpr ⟨σ i, (Finset.mem_filter.mp hσ).2 i, by simp⟩
        have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, hiS⟩)
        let rc : Equiv.Perm (Fin n) → Fin n → ℕ :=
          fun π v => (S.filter (fun u => π v ≤ π u)).card
        have hc_eq_rc : ∀ π : Equiv.Perm (Fin n), c π σ i = rc π i := by
          intro π
          dsimp only [c, N, rc]
          refine Finset.card_bij (fun j _ => σ.symm j) ?_ ?_ ?_
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjB, hlt⟩
            refine Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨j, hjB, rfl⟩, ?_⟩
            by_contra hnot
            have hlt' : π (σ.symm j) < π i := lt_of_not_ge hnot
            exact hlt (σ.symm j) hlt' (by simp)
          · intro j₁ _ j₂ _ h
            exact σ.symm.injective h
          · intro u hu
            rcases Finset.mem_filter.mp hu with ⟨huS, hle⟩
            rcases Finset.mem_map.mp huS with ⟨j, hjB, rfl⟩
            refine ⟨j, Finset.mem_filter.mpr ⟨hjB, ?_⟩, rfl⟩
            intro i' hi' heq
            subst heq
            simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] at hle
            exact not_lt_of_ge hle hi'
        have h_swap : ∀ v ∈ S,
            ∑ π : Equiv.Perm (Fin n), Real.log (rc π v : ℝ) =
              ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) := by
          intro v hvS
          let sw : Equiv.Perm (Fin n) := Equiv.swap i v
          rw [← Equiv.sum_comp (Equiv.mulRight sw)]
          refine Finset.sum_congr rfl fun π _ => ?_
          congr 1
          have hrc_eq : rc (π * sw) v = rc π i := by
            dsimp only [rc]
            refine Finset.card_bij (fun u _ => sw u) ?_ ?_ ?_
            · intro u hu
              rcases Finset.mem_filter.mp hu with ⟨huS, hle⟩
              have hswuS : sw u ∈ S := by
                by_cases h1 : u = i
                · subst h1; simpa [sw] using hvS
                · by_cases h2 : u = v
                  · subst h2; simpa [sw] using hiS
                  · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using huS
              refine Finset.mem_filter.mpr ⟨hswuS, ?_⟩
              simpa [Equiv.Perm.mul_apply, sw] using hle
            · intro u₁ _ u₂ _ h
              exact sw.injective h
            · intro w hw
              rcases Finset.mem_filter.mp hw with ⟨hwS, hle⟩
              have hswwS : sw w ∈ S := by
                by_cases h1 : w = i
                · subst h1; simpa [sw] using hvS
                · by_cases h2 : w = v
                  · subst h2; simpa [sw] using hiS
                  · simpa [sw, Equiv.swap_apply_of_ne_of_ne h1 h2] using hwS
              refine ⟨sw w, Finset.mem_filter.mpr ⟨hswwS, ?_⟩, by simp [sw]⟩
              simpa [Equiv.Perm.mul_apply, sw] using hle
          exact congrArg Nat.cast hrc_eq
        have h_log_sum : ∀ π : Equiv.Perm (Fin n),
            ∑ v ∈ S, Real.log (rc π v : ℝ) = Real.log (S.card.factorial : ℝ) := by
          intro π
          have hrc_ne : ∀ v ∈ S, (rc π v : ℝ) ≠ 0 := by
            intro v hvS
            dsimp only [rc]
            exact Nat.cast_ne_zero.mpr
              (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvS, le_refl (π v)⟩⟩).ne'
          rw [← Real.log_prod hrc_ne]
          congr 1
          have hnat := h_prod_rankCount S π
          exact_mod_cast hnat
        have h_total :
            (S.card : ℝ) * ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) =
              (n.factorial : ℝ) * Real.log (S.card.factorial : ℝ) := by
          calc (S.card : ℝ) * ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ)
              = ∑ _v ∈ S, ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ∑ v ∈ S, ∑ π : Equiv.Perm (Fin n), Real.log (rc π v : ℝ) := by
                refine Finset.sum_congr rfl fun v hvS => (h_swap v hvS).symm
            _ = ∑ π : Equiv.Perm (Fin n), ∑ v ∈ S, Real.log (rc π v : ℝ) := Finset.sum_comm
            _ = ∑ _π : Equiv.Perm (Fin n), Real.log (S.card.factorial : ℝ) := by
                refine Finset.sum_congr rfl fun π _ => h_log_sum π
            _ = (n.factorial : ℝ) * Real.log (S.card.factorial : ℝ) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                  nsmul_eq_mul]
        have h_div :
            ∑ π : Equiv.Perm (Fin n), Real.log (rc π i : ℝ) =
              (n.factorial : ℝ) * (Real.log (S.card.factorial : ℝ) / (S.card : ℝ)) := by
          have hS_ne : (S.card : ℝ) ≠ 0 := hSpos.ne'
          rw [← mul_div_assoc, eq_div_iff hS_ne, mul_comm]
          exact h_total
        rw [Finset.sum_congr rfl (fun π _ => congrArg (fun m : ℕ => Real.log (m : ℝ)) (hc_eq_rc π))]
        rw [h_div, hScard]
      have h_sum_all :
          (n.factorial : ℝ) * ((P.card : ℝ) * Real.log (P.card : ℝ)) ≤
            (n.factorial : ℝ) * ((P.card : ℝ) *
              ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ))) := by
        calc (n.factorial : ℝ) * ((P.card : ℝ) * Real.log (P.card : ℝ))
            = ∑ _π : Equiv.Perm (Fin n), (P.card : ℝ) * Real.log (P.card : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
                nsmul_eq_mul]
          _ ≤ ∑ π : Equiv.Perm (Fin n), ∑ σ ∈ P, ∑ i : Fin n, Real.log (c π σ i : ℝ) :=
              Finset.sum_le_sum fun π _ => h_log_per_pi π
          _ = ∑ σ ∈ P, ∑ π : Equiv.Perm (Fin n), ∑ i : Fin n, Real.log (c π σ i : ℝ) :=
              Finset.sum_comm
          _ = ∑ σ ∈ P, ∑ i : Fin n, ∑ π : Equiv.Perm (Fin n), Real.log (c π σ i : ℝ) := by
              refine Finset.sum_congr rfl fun σ _ => Finset.sum_comm
          _ = ∑ _σ ∈ P, ∑ i : Fin n,
                (n.factorial : ℝ) * (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) := by
              refine Finset.sum_congr rfl fun σ hσ => Finset.sum_congr rfl fun i _ =>
                h_avg_c σ hσ i
          _ = (n.factorial : ℝ) * ((P.card : ℝ) *
                ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ))) := by
              simp only [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h_log_le :
          Real.log (P.card : ℝ) ≤
            ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) := by
        have hpos : (0 : ℝ) < (n.factorial : ℝ) * (P.card : ℝ) := mul_pos hfac_pos hP_pos
        nlinarith
      have h_rf_pos : ∀ m : ℕ, (0 : ℝ) < OMA.S_mo_420301.rowFactor m := fun m =>
        Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m)) _
      have h_rhs_log :
          ∑ i : Fin n, (Real.log ((B i).card.factorial : ℝ) / ((B i).card : ℝ)) =
            Real.log (∏ i : Fin n, OMA.S_mo_420301.rowFactor (B i).card) := by
        rw [Real.log_prod (fun i _ => (h_rf_pos (B i).card).ne')]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [OMA.S_mo_420301.rowFactor]
        rw [Real.log_rpow (Nat.cast_pos.mpr (Nat.factorial_pos (B i).card)), div_eq_inv_mul]
      rw [h_rhs_log] at h_log_le
      exact (Real.log_le_log_iff hP_pos (Finset.prod_pos fun i _ => h_rf_pos (B i).card)).mp h_log_le
    · rw [Finset.not_nonempty_iff_eq_empty.mp hP, Finset.card_empty, Nat.cast_zero]
      exact Finset.prod_nonneg fun i _ => Real.rpow_nonneg (Nat.cast_nonneg _) _
  let adj : Fin n → Finset (Fin n) := fun v => Finset.univ.filter (G.Adj v)
  have hadj_card : ∀ v : Fin n, (adj v).card = d := fun v => by convert hreg v
  let BS : Finset (Fin n) → Fin n → Finset (Fin n) :=
    fun S v => if v ∈ S then insert v (adj v) else adj v
  let PS : Finset (Fin n) → Finset (Equiv.Perm (Fin n)) :=
    fun S => Finset.univ.filter (fun σ => ∀ v, σ v ∈ BS S v)
  have hBS_card : ∀ S v, (BS S v).card = if v ∈ S then d + 1 else d := by
    intro S v
    dsimp only [BS]
    split_ifs with hv
    · have hv_not : v ∉ adj v := by simp [adj]
      rw [Finset.card_insert_of_notMem hv_not, hadj_card v]
    · exact hadj_card v
  have h_prod_BS : ∀ S : Finset (Fin n), S.card = L →
      ∏ v : Fin n, OMA.S_mo_420301.rowFactor (BS S v).card =
        OMA.S_mo_420301.rowFactor d ^ (n - L) * OMA.S_mo_420301.rowFactor (d + 1) ^ L := by
    intro S hSL
    calc ∏ v : Fin n, OMA.S_mo_420301.rowFactor (BS S v).card
        = ∏ v : Fin n,
            (if v ∈ S then OMA.S_mo_420301.rowFactor (d + 1) else OMA.S_mo_420301.rowFactor d) := by
          refine Finset.prod_congr rfl fun v _ => ?_
          rw [hBS_card S v]
          split_ifs <;> rfl
      _ = (∏ _v ∈ Finset.univ.filter (· ∈ S), OMA.S_mo_420301.rowFactor (d + 1)) *
          (∏ _v ∈ Finset.univ.filter (· ∉ S), OMA.S_mo_420301.rowFactor d) := by
          rw [Finset.prod_ite]
      _ = OMA.S_mo_420301.rowFactor (d + 1) ^ (Finset.univ.filter (· ∈ S)).card *
          OMA.S_mo_420301.rowFactor d ^ (Finset.univ.filter (· ∉ S)).card := by
          rw [Finset.prod_const, Finset.prod_const]
      _ = OMA.S_mo_420301.rowFactor d ^ (n - L) * OMA.S_mo_420301.rowFactor (d + 1) ^ L := by
          have h1 : Finset.univ.filter (fun v : Fin n => v ∈ S) = S := by ext v; simp
          have h2 : Finset.univ.filter (fun v : Fin n => v ∉ S) = Finset.univ \ S := by
            ext v; simp
          rw [h1, h2, hSL, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
            Fintype.card_fin, hSL, mul_comm]
  let U : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard L
  have h_count_per_cycle : ∀ π ∈ OMA.S_mo_420301.cycles G k,
      k.choose (L - (n - k)) ≤ (U.filter (fun S => π ∈ PS S)).card := by
    intro π hπ
    have hπ' := (Finset.mem_filter.mp hπ).2
    have hsupp_card : π.support.card = k := hπ'.2.1
    have hπ_adj : ∀ v ∈ π.support, G.Adj v (π v) := hπ'.2.2
    let F : Finset (Fin n) := Finset.univ \ π.support
    have hF_card : F.card = n - k := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
        Fintype.card_fin, hsupp_card]
    have h_card_pc : (π.support.powersetCard (L - (n - k))).card = k.choose (L - (n - k)) := by
      rw [Finset.card_powersetCard, hsupp_card]
    rw [← h_card_pc]
    refine Finset.card_le_card_of_injOn (fun T => F ∪ T) ?_ ?_
    · intro T hT
      rcases Finset.mem_powersetCard.mp hT with ⟨hTsub, hTcard⟩
      have hdisj : Disjoint F T :=
        Finset.disjoint_left.mpr fun x hxF hxT => (Finset.mem_sdiff.mp hxF).2 (hTsub hxT)
      have hcard_union : (F ∪ T).card = L := by
        rw [Finset.card_union_of_disjoint hdisj, hF_card, hTcard, Nat.add_sub_of_le hnkL]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard_union⟩, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro v
      dsimp only [BS]
      by_cases hv : v ∈ π.support
      · have hmem_adj : π v ∈ adj v := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ_adj v hv⟩
        split_ifs
        · exact Finset.mem_insert_of_mem hmem_adj
        · exact hmem_adj
      · have hvF : v ∈ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩
        have hvFT : v ∈ F ∪ T := Finset.mem_union_left T hvF
        rw [if_pos hvFT, Equiv.Perm.notMem_support.mp hv]
        exact Finset.mem_insert_self v _
    · intro T₁ hT₁ T₂ hT₂ heq
      dsimp only at heq
      have hT₁sub : T₁ ⊆ π.support := (Finset.mem_powersetCard.mp hT₁).1
      have hT₂sub : T₂ ⊆ π.support := (Finset.mem_powersetCard.mp hT₂).1
      ext x
      constructor
      · intro hx
        have hxFT : x ∈ F ∪ T₂ := heq ▸ Finset.mem_union_right F hx
        rcases Finset.mem_union.mp hxFT with hxF | hxT₂
        · exact absurd (hT₁sub hx) (Finset.mem_sdiff.mp hxF).2
        · exact hxT₂
      · intro hx
        have hxFT : x ∈ F ∪ T₁ := heq.symm ▸ Finset.mem_union_right F hx
        rcases Finset.mem_union.mp hxFT with hxF | hxT₁
        · exact absurd (hT₂sub hx) (Finset.mem_sdiff.mp hxF).2
        · exact hxT₁
  have h_nat_double :
      (OMA.S_mo_420301.cycles G k).card * k.choose (L - (n - k)) ≤ ∑ S ∈ U, (PS S).card := by
    calc (OMA.S_mo_420301.cycles G k).card * k.choose (L - (n - k))
        = ∑ _π ∈ OMA.S_mo_420301.cycles G k, k.choose (L - (n - k)) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ π ∈ OMA.S_mo_420301.cycles G k, (U.filter (fun S => π ∈ PS S)).card :=
          Finset.sum_le_sum h_count_per_cycle
      _ = ∑ π ∈ OMA.S_mo_420301.cycles G k, ∑ S ∈ U, (if π ∈ PS S then 1 else 0) := by
          refine Finset.sum_congr rfl fun π _ => ?_
          rw [Finset.card_filter]
      _ = ∑ S ∈ U, ∑ π ∈ OMA.S_mo_420301.cycles G k, (if π ∈ PS S then 1 else 0) :=
          Finset.sum_comm
      _ = ∑ S ∈ U, ((OMA.S_mo_420301.cycles G k).filter (fun π => π ∈ PS S)).card := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [Finset.card_filter]
      _ ≤ ∑ S ∈ U, (PS S).card := by
          refine Finset.sum_le_sum fun S _ => Finset.card_le_card ?_
          intro π hπ
          exact (Finset.mem_filter.mp hπ).2
  have h_real_double :
      ((OMA.S_mo_420301.cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ) ≤
        ∑ S ∈ U, ((PS S).card : ℝ) := by
    exact_mod_cast h_nat_double
  calc ((OMA.S_mo_420301.cycles G k).card : ℝ) * (k.choose (L - (n - k)) : ℝ)
      ≤ ∑ S ∈ U, ((PS S).card : ℝ) := h_real_double
    _ ≤ ∑ S ∈ U, ∏ v : Fin n, OMA.S_mo_420301.rowFactor (BS S v).card :=
        Finset.sum_le_sum fun S _ => h_perm_bound (BS S)
    _ = ∑ _S ∈ U, (OMA.S_mo_420301.rowFactor d ^ (n - L) *
          OMA.S_mo_420301.rowFactor (d + 1) ^ L) := by
        refine Finset.sum_congr rfl fun S hS => h_prod_BS S (Finset.mem_powersetCard.mp hS).2
    _ = (U.card : ℝ) * (OMA.S_mo_420301.rowFactor d ^ (n - L) *
          OMA.S_mo_420301.rowFactor (d + 1) ^ L) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (n.choose L : ℝ) * OMA.S_mo_420301.rowFactor d ^ (n - L) *
          OMA.S_mo_420301.rowFactor (d + 1) ^ L := by
        have hUcard : U.card = n.choose L := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        rw [hUcard, mul_assoc]
