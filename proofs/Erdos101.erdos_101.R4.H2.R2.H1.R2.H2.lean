import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H1_R2

/-! Counting independent representatives by successive row replacements. -/

open scoped BigOperators Classical
open Finset

private lemma average_update {I D : Type} [Fintype I] [DecidableEq I] [Fintype D]
    (i : I) (f : (I → D) → ℕ) :
    ∑ t : I → D, ∑ b : D, f (Function.update t i b) =
      (∑ t : I → D, f t) * Fintype.card D := by
  classical
  let e : ((I → D) × D) ≃ ((I → D) × D) :=
    { toFun := fun x => (Function.update x.1 i x.2, x.1 i)
      invFun := fun x => (Function.update x.1 i x.2, x.1 i)
      left_inv := by intro x; ext <;> simp
      right_inv := by intro x; ext <;> simp }
  have h := e.sum_comp (fun x => f x.1)
  simpa [Fintype.sum_prod_type, e, Finset.sum_mul, Nat.mul_comm] using h

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H1_R2.H2 := by
  classical
  intro I α β _ _ _ B allowed v ρ hρ hbad
  let trapped (w : I → ℝ) := B.filter (fun b => ∀ p, allowed b p → ∑ j, w j * v p j = 0)
  let S := B.powerset.filter (fun T => ∃ w ≠ (0 : I → ℝ), T = trapped w)
  have memS (w : I → ℝ) (hw : w ≠ 0) : trapped w ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (filter_subset ..), w, hw, rfl⟩
  obtain ⟨T, hT, hmax⟩ := S.exists_max_image Finset.card ⟨_, memS 1 one_ne_zero⟩
  obtain ⟨w, hw, rfl⟩ := (mem_filter.mp hT).2
  refine ⟨w, hw, ?_⟩
  let C := (trapped w).card
  by_cases hB : B.card = 0
  · simp [hB]
  let good (s : Finset I) (t : I → ↥B) := ∃ M : Matrix I I ℝ, M.det ≠ 0 ∧
    ∀ i ∈ s, ∃ p, allowed (t i).val p ∧ M i = v p
  let bad (s : Finset I) (t : I → ↥B) : ℕ := if good s t then 0 else 1
  have bound (s : Finset I) :
      (∑ t, bad s t) * B.card ≤ s.card * C * Fintype.card (I → ↥B) := by
    induction s using Finset.induction_on with
    | empty =>
      have hg (t : I → ↥B) : good ∅ t := ⟨1, by simp, by simp⟩
      simp [bad, hg]
    | @insert i s hi ih =>
      have fiber (t : I → ↥B) :
          ∑ b : ↥B, bad (insert i s) (Function.update t i b) ≤ bad s t * B.card + C := by
        by_cases hg : good s t
        · obtain ⟨M, hM, hrows⟩ := hg
          let u := M.transpose.adjugate i
          have detrow (r : I → ℝ) : (M.updateRow i r).det = ∑ j, u j * r j := by
            rw [← Matrix.cramer_transpose_apply, Matrix.cramer_eq_adjugate_mulVec]
            rfl
          have hu : u ≠ 0 := by
            intro hz
            have H := detrow (M i)
            simp [hz] at H
            exact hM H
          have hf (b : ↥B) : bad (insert i s) (Function.update t i b) ≤
              if b.val ∈ trapped u then 1 else 0 := by
            split_ifs with hb
            · simp [bad]; split <;> omega
            · have hn : ¬ ∀ p, allowed b.val p → ∑ j, u j * v p j = 0 := by
                intro h
                exact hb (mem_filter.mpr ⟨b.property, h⟩)
              push Not at hn
              obtain ⟨p, hp, hdet⟩ := hn
              have he : good (insert i s) (Function.update t i b) := by
                refine ⟨M.updateRow i (v p), by rwa [detrow], ?_⟩
                intro j hj
                rcases mem_insert.mp hj with rfl | hjs
                · exact ⟨p, by simpa using hp, by simp⟩
                · have hji : j ≠ i := by grind
                  simpa only [Matrix.updateRow_ne hji, Function.update_of_ne hji] using hrows j hjs
              simp [bad, he]
          calc
            _ ≤ _ := sum_le_sum fun b _ => hf b
            _ = (trapped u).card := by
              rw [sum_boole]
              exact Finset.card_bij (fun (b : ↥B) _ => b.val)
                (by intro b hb; exact (mem_filter.mp hb).2) (by intro a _ b _ h; exact Subtype.ext h) (by
                  intro b hb
                  exact ⟨⟨b, filter_subset _ _ hb⟩, by simpa using hb, rfl⟩)
            _ ≤ _ := (hmax _ (memS u hu)).trans (Nat.le_add_left ..)
        · have hle (b : ↥B) : bad (insert i s) (Function.update t i b) ≤ 1 := by
            simp [bad]; split <;> omega
          exact (sum_le_sum fun b _ => hle b).trans (by simp [bad, hg])
      have H := sum_le_sum (s := univ) fun t _ => fiber t
      rw [average_update] at H
      simp only [Fintype.card_coe, sum_add_distrib, ← sum_mul, sum_const, card_univ,
        nsmul_eq_mul] at H
      rw [card_insert_of_notMem hi]
      nlinarith only [H, ih]
  have compare : (univ.filter (fun t : I → ↥B => ∀ p : I → β,
      (∀ i, allowed (t i).val (p i)) → ¬ LinearIndependent ℝ (fun i => v (p i)))).card ≤
      ∑ t, bad univ t := by
    rw [Finset.card_filter]
    apply sum_le_sum
    intro t _
    unfold bad
    split_ifs with ht hg hg
    · obtain ⟨M, hM, hr⟩ := hg
      choose p hp he using fun i => hr i (mem_univ i)
      have hm : LinearIndependent ℝ (fun i => M i) :=
        Matrix.linearIndependent_rows_iff_isUnit.mpr (M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hM))
      exact False.elim (ht p hp (by simpa only [he] using hm))
    all_goals omega
  have H := (Nat.mul_le_mul_right B.card compare).trans (bound univ)
  simp only [card_univ, Fintype.card_fun, Fintype.card_coe] at H
  have HR := Nat.cast_le (α := ℝ) |>.mpr H
  push_cast at HR
  have hpos : (0 : ℝ) < B.card := by exact_mod_cast Nat.pos_of_ne_zero hB
  have hd : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  change ρ / _ * _ ≤ (C : ℝ)
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  apply le_of_mul_le_mul_right (a := (B.card : ℝ) ^ Fintype.card I) _ (by positivity)
  nlinarith only [HR, mul_le_mul_of_nonneg_right hbad hpos.le]
