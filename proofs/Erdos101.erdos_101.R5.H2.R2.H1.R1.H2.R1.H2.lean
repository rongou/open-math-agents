import OMAReductions.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1

/-! Counting samples of linear functionals with a nontrivial common kernel. -/

open scoped BigOperators Classical

private lemma count_kernel_samples {E A : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (S : Finset A) (v : A → E →ₗ[ℝ] ℝ)
    (q : ℝ) (hq : 0 ≤ q)
    (hz : ∀ x : E, x ≠ 0 → ((S.filter (fun a => v a x = 0)).card : ℝ) ≤ q * S.card)
    (k : ℕ) (U : Submodule ℝ E) (hd : Module.finrank ℝ U ≤ k) :
    (∑ u : Fin (k+1) → ↥S, if ∃ x ∈ U, x ≠ 0 ∧ ∀ j, v (u j).val x = 0
      then (1 : ℝ) else 0) ≤ k * q * (S.card : ℝ) ^ (k+1) := by
  classical
  induction k generalizing U with
  | zero =>
    have h := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hd)
    simp [h]
  | succ k ih =>
    by_cases hU : U = ⊥
    · simp [hU]
      positivity
    obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
    let B (u : Fin (k+2) → ↥S) : ℝ :=
      if ∃ y ∈ U, y ≠ 0 ∧ ∀ j, v (u j).val y = 0 then 1 else 0
    let N : ℝ := S.card
    let T := N ^ (k+1)
    change (∑ u, B u) ≤ _
    rw [← (Fin.consEquiv (fun _ : Fin (k+2) => ↥S)).sum_comp B, Fintype.sum_prod_type]
    calc
      _ ≤ ∑ a : ↥S, ((if v a.val x = 0 then (1 : ℝ) else 0) * T + k*q*T) := by
        apply Finset.sum_le_sum
        intro a _
        by_cases ha : v a.val x = 0
        · simp only [ha, if_true, one_mul]
          apply le_add_of_le_of_nonneg _ (by dsimp [T,N]; positivity)
          calc
            _ ≤ ∑ _u : Fin (k+1) → ↥S, (1 : ℝ) := by
              apply Finset.sum_le_sum
              intro u _
              dsimp only [B]
              split <;> norm_num
            _ = T := by simp [T,N]
        · simp only [ha, if_false, zero_mul, zero_add]
          let W := U ⊓ LinearMap.ker (v a.val)
          have hlt : W < U := lt_of_le_of_ne inf_le_left (by
            intro e
            have hw : x ∈ W := e.symm ▸ hx
            exact ha hw.2)
          have hr := Submodule.finrank_lt_finrank_of_lt hlt
          apply le_trans _ (ih W (by omega))
          apply Finset.sum_le_sum
          intro u _
          change B (Fin.cons a u) ≤ _
          unfold B
          split
          · rename_i ht
            obtain ⟨y, hy, hy0, hall⟩ := ht
            have hmem : y ∈ W := ⟨hy, by simpa using hall 0⟩
            simp [show ∃ y ∈ W, y ≠ 0 ∧ ∀ j, v (u j).val y = 0 from
              ⟨y, hmem, hy0, fun j => by simpa using hall j.succ⟩]
          · split <;> norm_num
      _ = ((S.filter (fun a => v a x = 0)).card : ℝ) * T + N * (k*q*T) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        rw [Finset.card_filter]
        push_cast
        simp [N, ← Finset.sum_attach S]
      _ ≤ (q*N)*T + N*(k*q*T) := by
        gcongr
        exact hz x hx0
      _ = _ := by dsimp [T,N]; push_cast; rw [pow_succ (↑S.card : ℝ) (k+1)]; ring

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R2_H1_R1_H2_R1.H2 := by
  classical
  intro E _ _ _ A S v c hc hs m h
  let d := Module.finrank ℝ E
  let q := c / (m : ℝ)
  have hm : (0 : ℝ) < m := by dsimp [m]; positivity
  have hq : 0 < q := div_pos hc hm
  by_contra! hn
  have hub := count_kernel_samples S v q hq.le (fun x hx => (hn x hx).le) d ⊤
    (by simp [d])
  have he (u : Fin m → ↥S) :
      (¬ Function.Injective (fun x : E => fun j => v (u j).val x)) ↔
        ∃ x ∈ (⊤ : Submodule ℝ E), x ≠ 0 ∧ ∀ j, v (u j).val x = 0 := by
    constructor
    · intro H
      simp only [Function.Injective, not_forall] at H
      obtain ⟨x,y,hxy⟩ := H
      push Not at hxy
      exact ⟨x-y, trivial, sub_ne_zero.mpr hxy.2, fun j => by
        rw [map_sub, sub_eq_zero]; exact congrFun hxy.1 j⟩
    · rintro ⟨x, _, hx, hv⟩ inj
      exact hx (inj (a₁ := x) (a₂ := 0) (funext fun j => by simp [hv]))
  rw [Finset.card_filter] at h
  push_cast at h
  simp_rw [he] at h
  have hN : (0 : ℝ) < S.card := by exact_mod_cast hs.card_pos
  have hcoef : (d : ℝ)*q < c := by
    have hh : q * (m : ℝ) = c := div_mul_cancel₀ _ hm.ne'
    dsimp [m] at hh
    push_cast at hh
    dsimp [d]
    linarith
  exact (not_lt_of_ge (h.trans hub)) (mul_lt_mul_of_pos_right hcoef (pow_pos hN m))
