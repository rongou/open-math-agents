import OMAStatements.S_oeis_a315738

namespace OMA.S_oeis_a315738_Proof

open OMA.S_oeis_a315738
open PowerSeries

private def c_mn : Fin 12 → ℤ := fun s => match s.val with | 0 => 4 | 1 => 3 | 2 => 2 | 3 => -4 | 4 => 1 | 5 => -3 | 6 => 1 | 7 => -2 | 8 => -1 | 9 => 0 | 10 => -1 | _ => 0
private def c_mp : Fin 12 → ℤ := fun s => match s.val with | 0 => -3 | 1 => -2 | 2 => -1 | 3 => 4 | 4 => -1 | 5 => 3 | 6 => 0 | 7 => 2 | 8 => 2 | 9 => 0 | 10 => 1 | _ => 1
private def c_0n : Fin 12 → ℤ := fun s => match s.val with | 0 => 5 | 1 => 4 | 2 => 3 | 3 => -6 | 4 => 2 | 5 => -5 | 6 => 1 | 7 => -4 | 8 => -3 | 9 => 0 | 10 => -2 | _ => -1
private def c_0p : Fin 12 → ℤ := fun s => match s.val with | 0 => -5 | 1 => -4 | 2 => -3 | 3 => 6 | 4 => -2 | 5 => 5 | 6 => -1 | 7 => 4 | 8 => 3 | 9 => 0 | 10 => 2 | _ => 1
private def c_pn : Fin 12 → ℤ := fun s => match s.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => -4 | 4 => 1 | 5 => -3 | 6 => 0 | 7 => -2 | 8 => -2 | 9 => 0 | 10 => -1 | _ => -1
private def c_pp : Fin 12 → ℤ := fun s => match s.val with | 0 => -4 | 1 => -3 | 2 => -2 | 3 => 4 | 4 => -1 | 5 => 3 | 6 => -1 | 7 => 2 | 8 => 1 | 9 => 0 | 10 => 1 | _ => 0

private def imax (a b : ℤ) : ℤ := if a ≤ b then b else a

private lemma imax_le_iff {a b c : ℤ} : imax a b ≤ c ↔ a ≤ c ∧ b ≤ c := by unfold imax; split_ifs <;> omega

private def Ap (y : ℤ) (s : Fin 12) : ℤ := imax (8 * y + c_pp s) (-8 * y + c_pn s)
private def Am (y : ℤ) (s : Fin 12) : ℤ := imax (8 * y + c_mp s) (-8 * y + c_mn s)
private def B0 (y : ℤ) (s : Fin 12) : ℤ := imax (12 * y + c_0p s) (-12 * y + c_0n s)

private def distF (v : ℤ × ℤ × Fin 12) : ℤ :=
  imax (v.1 + Ap v.2.1 v.2.2) (imax (-v.1 + Am v.2.1 v.2.2) (B0 v.2.1 v.2.2))

private lemma distF_v0 : distF v0 = 0 := by decide

private lemma distF_eval_0 (x y : ℤ) : distF (x, y, 0) = imax (x + imax (8 * y + (-4)) (-8 * y + (3))) (imax (-x + imax (8 * y + (-3)) (-8 * y + (4))) (imax (12 * y + (-5)) (-12 * y + (5)))) := rfl
private lemma distF_eval_1 (x y : ℤ) : distF (x, y, 1) = imax (x + imax (8 * y + (-3)) (-8 * y + (2))) (imax (-x + imax (8 * y + (-2)) (-8 * y + (3))) (imax (12 * y + (-4)) (-12 * y + (4)))) := rfl
private lemma distF_eval_2 (x y : ℤ) : distF (x, y, 2) = imax (x + imax (8 * y + (-2)) (-8 * y + (1))) (imax (-x + imax (8 * y + (-1)) (-8 * y + (2))) (imax (12 * y + (-3)) (-12 * y + (3)))) := rfl
private lemma distF_eval_3 (x y : ℤ) : distF (x, y, 3) = imax (x + imax (8 * y + (4)) (-8 * y + (-4))) (imax (-x + imax (8 * y + (4)) (-8 * y + (-4))) (imax (12 * y + (6)) (-12 * y + (-6)))) := rfl
private lemma distF_eval_4 (x y : ℤ) : distF (x, y, 4) = imax (x + imax (8 * y + (-1)) (-8 * y + (1))) (imax (-x + imax (8 * y + (-1)) (-8 * y + (1))) (imax (12 * y + (-2)) (-12 * y + (2)))) := rfl
private lemma distF_eval_5 (x y : ℤ) : distF (x, y, 5) = imax (x + imax (8 * y + (3)) (-8 * y + (-3))) (imax (-x + imax (8 * y + (3)) (-8 * y + (-3))) (imax (12 * y + (5)) (-12 * y + (-5)))) := rfl
private lemma distF_eval_6 (x y : ℤ) : distF (x, y, 6) = imax (x + imax (8 * y + (-1)) (-8 * y + (0))) (imax (-x + imax (8 * y + (0)) (-8 * y + (1))) (imax (12 * y + (-1)) (-12 * y + (1)))) := rfl
private lemma distF_eval_7 (x y : ℤ) : distF (x, y, 7) = imax (x + imax (8 * y + (2)) (-8 * y + (-2))) (imax (-x + imax (8 * y + (2)) (-8 * y + (-2))) (imax (12 * y + (4)) (-12 * y + (-4)))) := rfl
private lemma distF_eval_8 (x y : ℤ) : distF (x, y, 8) = imax (x + imax (8 * y + (1)) (-8 * y + (-2))) (imax (-x + imax (8 * y + (2)) (-8 * y + (-1))) (imax (12 * y + (3)) (-12 * y + (-3)))) := rfl
private lemma distF_eval_9 (x y : ℤ) : distF (x, y, 9) = imax (x + imax (8 * y + (0)) (-8 * y + (0))) (imax (-x + imax (8 * y + (0)) (-8 * y + (0))) (imax (12 * y + (0)) (-12 * y + (0)))) := rfl
private lemma distF_eval_10 (x y : ℤ) : distF (x, y, 10) = imax (x + imax (8 * y + (1)) (-8 * y + (-1))) (imax (-x + imax (8 * y + (1)) (-8 * y + (-1))) (imax (12 * y + (2)) (-12 * y + (-2)))) := rfl
private lemma distF_eval_11 (x y : ℤ) : distF (x, y, 11) = imax (x + imax (8 * y + (0)) (-8 * y + (-1))) (imax (-x + imax (8 * y + (1)) (-8 * y + (0))) (imax (12 * y + (1)) (-12 * y + (-1)))) := rfl

private lemma fin_cases_K (s : Fin 12) : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 7 ∨ s = 8 ∨ s = 9 ∨ s = 10 ∨ s = 11 := by revert s; decide

private lemma distF_nonneg (v : ℤ × ℤ × Fin 12) : 0 ≤ distF v := by
  rcases v with ⟨x, y, s⟩
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [distF_eval_0]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_1]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_2]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_3]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_4]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_5]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_6]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_7]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_8]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_9]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_10]; unfold imax; split_ifs <;> omega
  · rw [distF_eval_11]; unfold imax; split_ifs <;> omega

private lemma distF_eq_zero_iff (v : ℤ × ℤ × Fin 12) : distF v = 0 ↔ v = v0 := by
  constructor
  · rcases v with ⟨x, y, s⟩
    intro h
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [distF_eval_0] at h; unfold imax at h; omega
    · rw [distF_eval_1] at h; unfold imax at h; omega
    · rw [distF_eval_2] at h; unfold imax at h; omega
    · rw [distF_eval_3] at h; unfold imax at h; omega
    · rw [distF_eval_4] at h; unfold imax at h; omega
    · rw [distF_eval_5] at h; unfold imax at h; omega
    · rw [distF_eval_6] at h; unfold imax at h; omega
    · rw [distF_eval_7] at h; unfold imax at h; omega
    · rw [distF_eval_8] at h; unfold imax at h; omega
    · rw [distF_eval_9] at h; unfold imax at h; have hx : x = 0 := by omega
      have hy : y = 0 := by omega
      subst hx; subst hy; rfl
    · rw [distF_eval_10] at h; unfold imax at h; omega
    · rw [distF_eval_11] at h; unfold imax at h; omega
  · rintro rfl; exact distF_v0

private lemma lip_edges : E.all (fun e => decide (
    (-e.2.2.1 - 8 * e.2.2.2 + c_mn e.2.1 ≤ c_mn e.1 + 1) ∧
    (-e.2.2.1 + 8 * e.2.2.2 + c_mp e.2.1 ≤ c_mp e.1 + 1) ∧
    (-12 * e.2.2.2 + c_0n e.2.1 ≤ c_0n e.1 + 1) ∧
    (12 * e.2.2.2 + c_0p e.2.1 ≤ c_0p e.1 + 1) ∧
    (e.2.2.1 - 8 * e.2.2.2 + c_pn e.2.1 ≤ c_pn e.1 + 1) ∧
    (e.2.2.1 + 8 * e.2.2.2 + c_pp e.2.1 ≤ c_pp e.1 + 1) ∧
    (e.2.2.1 + 8 * e.2.2.2 + c_mn e.1 ≤ c_mn e.2.1 + 1) ∧
    (e.2.2.1 - 8 * e.2.2.2 + c_mp e.1 ≤ c_mp e.2.1 + 1) ∧
    (12 * e.2.2.2 + c_0n e.1 ≤ c_0n e.2.1 + 1) ∧
    (-12 * e.2.2.2 + c_0p e.1 ≤ c_0p e.2.1 + 1) ∧
    (-e.2.2.1 + 8 * e.2.2.2 + c_pn e.1 ≤ c_pn e.2.1 + 1) ∧
    (-e.2.2.1 - 8 * e.2.2.2 + c_pp e.1 ≤ c_pp e.2.1 + 1))) = true := by decide

private lemma distF_adj_le {u v : ℤ × ℤ × Fin 12} (h : G.Adj u v) : distF v ≤ distF u + 1 := by
  have hstep : ∀ (x y : ℤ) (s s' : Fin 12) (dx dy : ℤ),
      (-dx - 8 * dy + c_mn s' ≤ c_mn s + 1) →
      (-dx + 8 * dy + c_mp s' ≤ c_mp s + 1) →
      (-12 * dy + c_0n s' ≤ c_0n s + 1) →
      (12 * dy + c_0p s' ≤ c_0p s + 1) →
      (dx - 8 * dy + c_pn s' ≤ c_pn s + 1) →
      (dx + 8 * dy + c_pp s' ≤ c_pp s + 1) →
      distF (x + dx, y + dy, s') ≤ distF (x, y, s) + 1 := by
    intro x y s s' dx dy h1 h2 h3 h4 h5 h6
    have hu1 : -x - 8 * y + c_mn s ≤ distF (x, y, s) := by unfold distF Ap Am B0 imax; dsimp only; split_ifs <;> omega
    have hu2 : -x + 8 * y + c_mp s ≤ distF (x, y, s) := by unfold distF Ap Am B0 imax; dsimp only; split_ifs <;> omega
    have hu3 : -12 * y + c_0n s ≤ distF (x, y, s) := by unfold distF Ap Am B0 imax; dsimp only; split_ifs <;> omega
    have hu4 : 12 * y + c_0p s ≤ distF (x, y, s) := by unfold distF Ap Am B0 imax; dsimp only; split_ifs <;> omega
    have hu5 : x - 8 * y + c_pn s ≤ distF (x, y, s) := by unfold distF Ap Am B0 imax; dsimp only; split_ifs <;> omega
    have hu6 : x + 8 * y + c_pp s ≤ distF (x, y, s) := by unfold distF Ap Am B0 imax; dsimp only; split_ifs <;> omega
    change imax (x + dx + Ap (y + dy) s') (imax (-(x + dx) + Am (y + dy) s') (B0 (y + dy) s')) ≤ distF (x, y, s) + 1
    rw [imax_le_iff, imax_le_iff]; refine ⟨?_, ?_, ?_⟩
    · unfold Ap imax; split_ifs <;> omega
    · unfold Am imax; split_ifs <;> omega
    · unfold B0 imax; split_ifs <;> omega
  rcases h with ⟨_, hR | hR⟩
  · rcases hR with ⟨e, he, hs1, hs2, hx, hy⟩
    have hlip := of_decide_eq_true (List.all_eq_true.mp lip_edges e he)
    rcases u with ⟨ux, uy, us⟩; rcases v with ⟨vx, vy, vs⟩
    dsimp only at hs1 hs2 hx hy; subst hs1; subst hs2; subst hx; subst hy
    exact hstep ux uy e.1 e.2.1 e.2.2.1 e.2.2.2 hlip.1 hlip.2.1 hlip.2.2.1 hlip.2.2.2.1 hlip.2.2.2.2.1 hlip.2.2.2.2.2.1
  · rcases hR with ⟨e, he, hs1, hs2, hx, hy⟩
    have hlip := of_decide_eq_true (List.all_eq_true.mp lip_edges e he)
    rcases u with ⟨ux, uy, us⟩; rcases v with ⟨vx, vy, vs⟩
    dsimp only at hs1 hs2 hx hy; subst hs1; subst hs2; subst hx; subst hy
    have h := hstep (vx + e.2.2.1) (vy + e.2.2.2) e.2.1 e.1 (-e.2.2.1) (-e.2.2.2)
      (by linarith [hlip.2.2.2.2.2.2.1]) (by linarith [hlip.2.2.2.2.2.2.2.1])
      (by linarith [hlip.2.2.2.2.2.2.2.2.1]) (by linarith [hlip.2.2.2.2.2.2.2.2.2.1])
      (by linarith [hlip.2.2.2.2.2.2.2.2.2.2.1]) (by linarith [hlip.2.2.2.2.2.2.2.2.2.2.2])
    simpa [add_neg_cancel_right] using h

private lemma distF_walk_le {u v : ℤ × ℤ × Fin 12} (p : G.Walk u v) :
    distF v ≤ distF u + (p.length : ℤ) := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have h1 := distF_adj_le hab
    simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
    omega

private lemma adj_of_mem_E {x y : ℤ} {s s' : Fin 12} {dx dy : ℤ}
    (hmem : (s, s', dx, dy) ∈ E) (hne : (s', dx, dy) ≠ (s, 0, 0)) :
    G.Adj (x, y, s) (x + dx, y + dy, s') := by
  refine ⟨?_, Or.inl ⟨(s, s', dx, dy), hmem, rfl, rfl, rfl, rfl⟩⟩
  intro heq; apply hne
  have h1 : x = x + dx := congrArg Prod.fst heq
  have h2 : y = y + dy := congrArg (fun p => p.2.1) heq
  have h3 : s = s' := congrArg (fun p => p.2.2) heq
  simp only [Prod.mk.injEq]; exact ⟨h3.symm, by omega, by omega⟩

private lemma step (dx dy : ℤ) (s s' : Fin 12) {x y : ℤ}
    (hd : distF (x + dx, y + dy, s') + 1 = distF (x, y, s))
    (hmem : (s, s', dx, dy) ∈ E := by decide)
    (hne : (s', dx, dy) ≠ (s, 0, 0) := by decide) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, s) u ∧ distF u + 1 = distF (x, y, s) :=
  ⟨(x + dx, y + dy, s'), adj_of_mem_E hmem hne, hd⟩

private lemma descent_0 (x y : ℤ) (hpos : 0 < distF (x, y, 0)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 0) u ∧ distF u + 1 = distF (x, y, 0) := by
  rw [distF_eval_0] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + -3) - (12 * y + -5)
    set hi : ℤ := (12 * y + -5) - (8 * y + -4)
    by_cases h_0 : hi < x
    · exact step (-1) 0 0 0 (by rw [distF_eval_0, distF_eval_0]; unfold imax; omega)
    ·
      by_cases h_1 : x < lo
      · exact step 1 0 0 0 (by rw [distF_eval_0, distF_eval_0]; unfold imax; omega)
      ·
        by_cases h_2 : x = lo
        · exact step 0 (-1) 0 3 (by rw [distF_eval_3, distF_eval_0]; unfold imax; omega)
        ·
          exact step (-1) (-1) 0 3 (by rw [distF_eval_3, distF_eval_0]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 4) - (-12 * y + 5)
      set hi : ℤ := (-12 * y + 5) - (-8 * y + 3)
      by_cases h_0 : hi < x
      · exact step (-1) 0 0 0 (by rw [distF_eval_0, distF_eval_0]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 0 0 (by rw [distF_eval_0, distF_eval_0]; unfold imax; omega)
        ·
          exact step 0 0 0 1 (by rw [distF_eval_1, distF_eval_0]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -1
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 0 0 (by rw [distF_eval_0, distF_eval_0]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 0 0 (by rw [distF_eval_0, distF_eval_0]; unfold imax; omega)
        ·
          exact step 0 0 0 1 (by rw [distF_eval_1, distF_eval_0]; unfold imax; omega)

private lemma descent_1 (x y : ℤ) (hpos : 0 < distF (x, y, 1)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 1) u ∧ distF u + 1 = distF (x, y, 1) := by
  rw [distF_eval_1] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + -2) - (12 * y + -4)
    set hi : ℤ := (12 * y + -4) - (8 * y + -3)
    exact step 0 0 1 0 (by rw [distF_eval_0, distF_eval_1]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 3) - (-12 * y + 4)
      set hi : ℤ := (-12 * y + 4) - (-8 * y + 2)
      by_cases h_0 : hi < x
      · exact step (-1) 0 1 1 (by rw [distF_eval_1, distF_eval_1]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 1 1 (by rw [distF_eval_1, distF_eval_1]; unfold imax; omega)
        ·
          exact step 0 0 1 2 (by rw [distF_eval_2, distF_eval_1]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -1
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 1 1 (by rw [distF_eval_1, distF_eval_1]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 1 1 (by rw [distF_eval_1, distF_eval_1]; unfold imax; omega)
        ·
          exact step 0 0 1 2 (by rw [distF_eval_2, distF_eval_1]; unfold imax; omega)

private lemma descent_2 (x y : ℤ) (hpos : 0 < distF (x, y, 2)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 2) u ∧ distF u + 1 = distF (x, y, 2) := by
  rw [distF_eval_2] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + -1) - (12 * y + -3)
    set hi : ℤ := (12 * y + -3) - (8 * y + -2)
    exact step 0 0 2 1 (by rw [distF_eval_1, distF_eval_2]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 2) - (-12 * y + 3)
      set hi : ℤ := (-12 * y + 3) - (-8 * y + 1)
      by_cases h_0 : hi < x
      · exact step (-1) 0 2 2 (by rw [distF_eval_2, distF_eval_2]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 2 2 (by rw [distF_eval_2, distF_eval_2]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 0 0 2 4 (by rw [distF_eval_4, distF_eval_2]; unfold imax; omega)
          ·
            exact step (-1) 0 2 4 (by rw [distF_eval_4, distF_eval_2]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -1
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 2 2 (by rw [distF_eval_2, distF_eval_2]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 2 2 (by rw [distF_eval_2, distF_eval_2]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 0 0 2 4 (by rw [distF_eval_4, distF_eval_2]; unfold imax; omega)
          ·
            exact step (-1) 0 2 4 (by rw [distF_eval_4, distF_eval_2]; unfold imax; omega)

private lemma descent_3 (x y : ℤ) (hpos : 0 < distF (x, y, 3)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 3) u ∧ distF u + 1 = distF (x, y, 3) := by
  rw [distF_eval_3] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 4) - (12 * y + 6)
    set hi : ℤ := (12 * y + 6) - (8 * y + 4)
    by_cases h_0 : hi < x
    · exact step (-1) 0 3 3 (by rw [distF_eval_3, distF_eval_3]; unfold imax; omega)
    ·
      by_cases h_1 : x < lo
      · exact step 1 0 3 3 (by rw [distF_eval_3, distF_eval_3]; unfold imax; omega)
      ·
        exact step 0 0 3 5 (by rw [distF_eval_5, distF_eval_3]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + -4) - (-12 * y + -6)
      set hi : ℤ := (-12 * y + -6) - (-8 * y + -4)
      by_cases h_0 : x < lo
      · exact step 1 1 3 0 (by rw [distF_eval_0, distF_eval_3]; unfold imax; omega)
      ·
        by_cases h_1 : x = lo
        · exact step 1 1 3 0 (by rw [distF_eval_0, distF_eval_3]; unfold imax; omega)
        ·
          exact step 0 1 3 0 (by rw [distF_eval_0, distF_eval_3]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -2
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 3 3 (by rw [distF_eval_3, distF_eval_3]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 3 3 (by rw [distF_eval_3, distF_eval_3]; unfold imax; omega)
        ·
          exact step 0 0 3 5 (by rw [distF_eval_5, distF_eval_3]; unfold imax; omega)

private lemma descent_4 (x y : ℤ) (hpos : 0 < distF (x, y, 4)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 4) u ∧ distF u + 1 = distF (x, y, 4) := by
  rw [distF_eval_4] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + -1) - (12 * y + -2)
    set hi : ℤ := (12 * y + -2) - (8 * y + -1)
    by_cases h_0 : x < lo
    · exact step 1 0 4 2 (by rw [distF_eval_2, distF_eval_4]; unfold imax; omega)
    ·
      by_cases h_1 : x = lo
      · exact step 1 0 4 2 (by rw [distF_eval_2, distF_eval_4]; unfold imax; omega)
      ·
        exact step 0 0 4 2 (by rw [distF_eval_2, distF_eval_4]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 1) - (-12 * y + 2)
      set hi : ℤ := (-12 * y + 2) - (-8 * y + 1)
      by_cases h_0 : hi < x
      · exact step (-1) 0 4 4 (by rw [distF_eval_4, distF_eval_4]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 4 4 (by rw [distF_eval_4, distF_eval_4]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 1 0 4 6 (by rw [distF_eval_6, distF_eval_4]; unfold imax; omega)
          ·
            exact step 0 0 4 6 (by rw [distF_eval_6, distF_eval_4]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -1
      set hi : ℤ := 1
      by_cases h_0 : hi < x
      · exact step (-1) 0 4 4 (by rw [distF_eval_4, distF_eval_4]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 4 4 (by rw [distF_eval_4, distF_eval_4]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 1 0 4 6 (by rw [distF_eval_6, distF_eval_4]; unfold imax; omega)
          ·
            exact step 0 0 4 6 (by rw [distF_eval_6, distF_eval_4]; unfold imax; omega)

private lemma descent_5 (x y : ℤ) (hpos : 0 < distF (x, y, 5)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 5) u ∧ distF u + 1 = distF (x, y, 5) := by
  rw [distF_eval_5] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 3) - (12 * y + 5)
    set hi : ℤ := (12 * y + 5) - (8 * y + 3)
    by_cases h_0 : hi < x
    · exact step (-1) 0 5 5 (by rw [distF_eval_5, distF_eval_5]; unfold imax; omega)
    ·
      by_cases h_1 : x < lo
      · exact step 1 0 5 5 (by rw [distF_eval_5, distF_eval_5]; unfold imax; omega)
      ·
        exact step 0 0 5 7 (by rw [distF_eval_7, distF_eval_5]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + -3) - (-12 * y + -5)
      set hi : ℤ := (-12 * y + -5) - (-8 * y + -3)
      exact step 0 0 5 3 (by rw [distF_eval_3, distF_eval_5]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -2
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 5 5 (by rw [distF_eval_5, distF_eval_5]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 5 5 (by rw [distF_eval_5, distF_eval_5]; unfold imax; omega)
        ·
          exact step 0 0 5 7 (by rw [distF_eval_7, distF_eval_5]; unfold imax; omega)

private lemma descent_6 (x y : ℤ) (hpos : 0 < distF (x, y, 6)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 6) u ∧ distF u + 1 = distF (x, y, 6) := by
  rw [distF_eval_6] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 0) - (12 * y + -1)
    set hi : ℤ := (12 * y + -1) - (8 * y + -1)
    by_cases h_0 : x < lo
    · exact step 0 0 6 4 (by rw [distF_eval_4, distF_eval_6]; unfold imax; omega)
    ·
      by_cases h_1 : x = lo
      · exact step 0 0 6 4 (by rw [distF_eval_4, distF_eval_6]; unfold imax; omega)
      ·
        exact step (-1) 0 6 4 (by rw [distF_eval_4, distF_eval_6]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 1) - (-12 * y + 1)
      set hi : ℤ := (-12 * y + 1) - (-8 * y + 0)
      by_cases h_0 : hi < x
      · exact step (-1) 0 6 6 (by rw [distF_eval_6, distF_eval_6]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 6 6 (by rw [distF_eval_6, distF_eval_6]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 0 0 6 9 (by rw [distF_eval_9, distF_eval_6]; unfold imax; omega)
          ·
            exact step (-1) 0 6 9 (by rw [distF_eval_9, distF_eval_6]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := 0
      set hi : ℤ := 1
      by_cases h_0 : hi < x
      · exact step (-1) 0 6 6 (by rw [distF_eval_6, distF_eval_6]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 6 6 (by rw [distF_eval_6, distF_eval_6]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 0 0 6 9 (by rw [distF_eval_9, distF_eval_6]; unfold imax; omega)
          ·
            exact step (-1) 0 6 9 (by rw [distF_eval_9, distF_eval_6]; unfold imax; omega)

private lemma descent_7 (x y : ℤ) (hpos : 0 < distF (x, y, 7)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 7) u ∧ distF u + 1 = distF (x, y, 7) := by
  rw [distF_eval_7] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 2) - (12 * y + 4)
    set hi : ℤ := (12 * y + 4) - (8 * y + 2)
    by_cases h_0 : hi < x
    · exact step (-1) 0 7 7 (by rw [distF_eval_7, distF_eval_7]; unfold imax; omega)
    ·
      by_cases h_1 : x < lo
      · exact step 1 0 7 7 (by rw [distF_eval_7, distF_eval_7]; unfold imax; omega)
      ·
        by_cases h_2 : x = lo
        · exact step 1 0 7 8 (by rw [distF_eval_8, distF_eval_7]; unfold imax; omega)
        ·
          exact step 0 0 7 8 (by rw [distF_eval_8, distF_eval_7]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + -2) - (-12 * y + -4)
      set hi : ℤ := (-12 * y + -4) - (-8 * y + -2)
      exact step 0 0 7 5 (by rw [distF_eval_5, distF_eval_7]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -2
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 7 7 (by rw [distF_eval_7, distF_eval_7]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 7 7 (by rw [distF_eval_7, distF_eval_7]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 1 0 7 8 (by rw [distF_eval_8, distF_eval_7]; unfold imax; omega)
          ·
            exact step 0 0 7 8 (by rw [distF_eval_8, distF_eval_7]; unfold imax; omega)

private lemma descent_8 (x y : ℤ) (hpos : 0 < distF (x, y, 8)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 8) u ∧ distF u + 1 = distF (x, y, 8) := by
  rw [distF_eval_8] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 2) - (12 * y + 3)
    set hi : ℤ := (12 * y + 3) - (8 * y + 1)
    by_cases h_0 : hi < x
    · exact step (-1) 0 8 8 (by rw [distF_eval_8, distF_eval_8]; unfold imax; omega)
    ·
      by_cases h_1 : x < lo
      · exact step 1 0 8 8 (by rw [distF_eval_8, distF_eval_8]; unfold imax; omega)
      ·
        by_cases h_2 : x = lo
        · exact step 0 0 8 10 (by rw [distF_eval_10, distF_eval_8]; unfold imax; omega)
        ·
          exact step (-1) 0 8 10 (by rw [distF_eval_10, distF_eval_8]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + -1) - (-12 * y + -3)
      set hi : ℤ := (-12 * y + -3) - (-8 * y + -2)
      by_cases h_0 : x < lo
      · exact step 0 0 8 7 (by rw [distF_eval_7, distF_eval_8]; unfold imax; omega)
      ·
        by_cases h_1 : x = lo
        · exact step 0 0 8 7 (by rw [distF_eval_7, distF_eval_8]; unfold imax; omega)
        ·
          exact step (-1) 0 8 7 (by rw [distF_eval_7, distF_eval_8]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -1
      set hi : ℤ := 2
      by_cases h_0 : hi < x
      · exact step (-1) 0 8 8 (by rw [distF_eval_8, distF_eval_8]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 8 8 (by rw [distF_eval_8, distF_eval_8]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 0 0 8 10 (by rw [distF_eval_10, distF_eval_8]; unfold imax; omega)
          ·
            exact step (-1) 0 8 10 (by rw [distF_eval_10, distF_eval_8]; unfold imax; omega)

private lemma descent_9 (x y : ℤ) (hpos : 0 < distF (x, y, 9)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 9) u ∧ distF u + 1 = distF (x, y, 9) := by
  rw [distF_eval_9] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 0) - (12 * y + 0)
    set hi : ℤ := (12 * y + 0) - (8 * y + 0)
    by_cases h_0 : x < lo
    · exact step 1 0 9 6 (by rw [distF_eval_6, distF_eval_9]; unfold imax; omega)
    ·
      by_cases h_1 : x = lo
      · exact step 1 0 9 6 (by rw [distF_eval_6, distF_eval_9]; unfold imax; omega)
      ·
        exact step 0 0 9 6 (by rw [distF_eval_6, distF_eval_9]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 0) - (-12 * y + 0)
      set hi : ℤ := (-12 * y + 0) - (-8 * y + 0)
      by_cases h_0 : hi < x
      · exact step (-1) 0 9 9 (by rw [distF_eval_9, distF_eval_9]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 9 9 (by rw [distF_eval_9, distF_eval_9]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 1 0 9 11 (by rw [distF_eval_11, distF_eval_9]; unfold imax; omega)
          ·
            exact step 0 0 9 11 (by rw [distF_eval_11, distF_eval_9]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := 0
      set hi : ℤ := 0
      by_cases h_0 : x < lo
      · exact step 1 0 9 9 (by rw [distF_eval_9, distF_eval_9]; unfold imax; omega)
      ·
        exact step (-1) 0 9 9 (by rw [distF_eval_9, distF_eval_9]; unfold imax; omega)

private lemma descent_10 (x y : ℤ) (hpos : 0 < distF (x, y, 10)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 10) u ∧ distF u + 1 = distF (x, y, 10) := by
  rw [distF_eval_10] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 1) - (12 * y + 2)
    set hi : ℤ := (12 * y + 2) - (8 * y + 1)
    by_cases h_0 : hi < x
    · exact step (-1) 0 10 10 (by rw [distF_eval_10, distF_eval_10]; unfold imax; omega)
    ·
      by_cases h_1 : x < lo
      · exact step 1 0 10 10 (by rw [distF_eval_10, distF_eval_10]; unfold imax; omega)
      ·
        by_cases h_2 : x = lo
        · exact step 1 0 10 11 (by rw [distF_eval_11, distF_eval_10]; unfold imax; omega)
        ·
          exact step 0 0 10 11 (by rw [distF_eval_11, distF_eval_10]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + -1) - (-12 * y + -2)
      set hi : ℤ := (-12 * y + -2) - (-8 * y + -1)
      by_cases h_0 : x < lo
      · exact step 1 0 10 8 (by rw [distF_eval_8, distF_eval_10]; unfold imax; omega)
      ·
        by_cases h_1 : x = lo
        · exact step 1 0 10 8 (by rw [distF_eval_8, distF_eval_10]; unfold imax; omega)
        ·
          exact step 0 0 10 8 (by rw [distF_eval_8, distF_eval_10]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := -1
      set hi : ℤ := 1
      by_cases h_0 : hi < x
      · exact step (-1) 0 10 10 (by rw [distF_eval_10, distF_eval_10]; unfold imax; omega)
      ·
        by_cases h_1 : x < lo
        · exact step 1 0 10 10 (by rw [distF_eval_10, distF_eval_10]; unfold imax; omega)
        ·
          by_cases h_2 : x = lo
          · exact step 1 0 10 11 (by rw [distF_eval_11, distF_eval_10]; unfold imax; omega)
          ·
            exact step 0 0 10 11 (by rw [distF_eval_11, distF_eval_10]; unfold imax; omega)

private lemma descent_11 (x y : ℤ) (hpos : 0 < distF (x, y, 11)) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj (x, y, 11) u ∧ distF u + 1 = distF (x, y, 11) := by
  rw [distF_eval_11] at hpos; unfold imax at hpos
  by_cases hy_pos : 1 ≤ y
  · set lo : ℤ := (8 * y + 1) - (12 * y + 1)
    set hi : ℤ := (12 * y + 1) - (8 * y + 0)
    by_cases h_0 : x < lo
    · exact step 0 0 11 9 (by rw [distF_eval_9, distF_eval_11]; unfold imax; omega)
    ·
      by_cases h_1 : x = lo
      · exact step 0 0 11 9 (by rw [distF_eval_9, distF_eval_11]; unfold imax; omega)
      ·
        exact step (-1) 0 11 9 (by rw [distF_eval_9, distF_eval_11]; unfold imax; omega)
  · by_cases hy_neg : y ≤ -1
    · set lo : ℤ := (-8 * y + 0) - (-12 * y + -1)
      set hi : ℤ := (-12 * y + -1) - (-8 * y + -1)
      by_cases h_0 : x < lo
      · exact step 0 0 11 10 (by rw [distF_eval_10, distF_eval_11]; unfold imax; omega)
      ·
        by_cases h_1 : x = lo
        · exact step 0 0 11 10 (by rw [distF_eval_10, distF_eval_11]; unfold imax; omega)
        ·
          exact step (-1) 0 11 10 (by rw [distF_eval_10, distF_eval_11]; unfold imax; omega)
    · have hy0 : y = 0 := by omega
      set lo : ℤ := 0
      set hi : ℤ := 1
      by_cases h_0 : x < lo
      · exact step 0 0 11 9 (by rw [distF_eval_9, distF_eval_11]; unfold imax; omega)
      ·
        by_cases h_1 : x = lo
        · exact step 0 0 11 9 (by rw [distF_eval_9, distF_eval_11]; unfold imax; omega)
        ·
          exact step (-1) 0 11 9 (by rw [distF_eval_9, distF_eval_11]; unfold imax; omega)

private lemma exists_descent (v : ℤ × ℤ × Fin 12) (hpos : 0 < distF v) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj v u ∧ distF u + 1 = distF v := by
  rcases v with ⟨x, y, s⟩
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact descent_0 x y hpos
  · exact descent_1 x y hpos
  · exact descent_2 x y hpos
  · exact descent_3 x y hpos
  · exact descent_4 x y hpos
  · exact descent_5 x y hpos
  · exact descent_6 x y hpos
  · exact descent_7 x y hpos
  · exact descent_8 x y hpos
  · exact descent_9 x y hpos
  · exact descent_10 x y hpos
  · exact descent_11 x y hpos

private lemma exists_walk_of_distF (n : ℕ) :
    ∀ v : ℤ × ℤ × Fin 12, distF v = (n : ℤ) → ∃ p : G.Walk v0 v, p.length = n := by
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = v0 := (distF_eq_zero_iff v).mp (by simpa using hv)
    subst hv0; exact ⟨.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hpos : 0 < distF v := by omega
    rcases exists_descent v hpos with ⟨u, hadj, hu⟩
    rcases ih u (by omega) with ⟨p, hp⟩
    exact ⟨p.append (.cons hadj.symm .nil), by simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil, hp]⟩

private lemma dist_eq_distF (v : ℤ × ℤ × Fin 12) : (G.dist v0 v : ℤ) = distF v := by
  have hnn := distF_nonneg v
  set n := (distF v).toNat
  have hn : distF v = (n : ℤ) := by omega
  rcases exists_walk_of_distF n v hn with ⟨p, hp⟩
  have hle : G.dist v0 v ≤ n := hp ▸ G.dist_le p
  have hreach : G.Reachable v0 v := ⟨p⟩
  rcases hreach.exists_walk_length_eq_dist with ⟨q, hq⟩
  have hge := distF_walk_le q
  rw [distF_v0, hq] at hge
  omega

private def rowCount (n : ℕ) (s : Fin 12) (y : ℤ) : ℕ :=
  if B0 y s ≤ (n : ℤ) then (2 * (n : ℤ) + 1 - Ap y s - Am y s).toNat else 0

private def diffRow (n : ℕ) (s : Fin 12) (y : ℤ) : ℕ :=
  rowCount n s y - rowCount (n - 1) s y

private noncomputable def ballFinset (n : ℕ) : Finset (ℤ × ℤ × Fin 12) :=
  ((Finset.univ : Finset (Fin 12)).sigma fun s =>
    (Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1)).sigma fun y =>
      if B0 y s ≤ (n : ℤ) then Finset.Icc (Am y s - (n : ℤ)) ((n : ℤ) - Ap y s) else ∅).image
    (fun t => (t.2.2, t.2.1, t.1))

private lemma B0_bound_y (n : ℕ) (s : Fin 12) (y : ℤ) (h : B0 y s ≤ (n : ℤ)) :
    -(n : ℤ) - 1 ≤ y ∧ y ≤ (n : ℤ) + 1 := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold B0 imax at h; simp only [c_0p, c_0n] at h; norm_num at h <;> omega)

private lemma mem_ballFinset (n : ℕ) (v : ℤ × ℤ × Fin 12) :
    v ∈ ballFinset n ↔ distF v ≤ (n : ℤ) := by
  rcases v with ⟨x, y, s⟩
  simp only [ballFinset, Finset.mem_image, Finset.mem_sigma, Finset.mem_univ, true_and,
    Finset.mem_Icc, Prod.mk.injEq, Sigma.exists]
  constructor
  · rintro ⟨s', y', x', ⟨_, hx⟩, rfl, rfl, rfl⟩
    split_ifs at hx with hb
    · simp only [Finset.mem_Icc] at hx
      simp only [distF, imax]; split_ifs <;> omega
    · simp at hx
  · intro h
    simp only [distF, imax_le_iff] at h
    have hb : B0 y s ≤ (n : ℤ) := by omega
    have hy := B0_bound_y n s y hb
    refine ⟨s, y, x, ⟨hy, ?_⟩, rfl, rfl, rfl⟩
    simp only [hb, ↓reduceIte, Finset.mem_Icc]; omega

private noncomputable def S (n : ℕ) : ℕ :=
  ∑ s : Fin 12, ∑ y ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), rowCount n s y

private lemma ballFinset_card (n : ℕ) : (ballFinset n).card = S n := by
  unfold ballFinset S
  rw [Finset.card_image_of_injective]
  · rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.card_sigma]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold rowCount
    split_ifs with hb
    · rw [Int.card_Icc]; congr 1; ring
    · simp
  · rintro ⟨s1, y1, x1⟩ ⟨s2, y2, x2⟩ h
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩; rfl

private lemma a_zero : a 0 = 1 := by
  have hset : {v : ℤ × ℤ × Fin 12 | G.dist v0 v = 0} = ({v0} : Finset (ℤ × ℤ × Fin 12)) := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.coe_singleton, Set.mem_singleton_iff]
    rw [← distF_eq_zero_iff, ← dist_eq_distF]; exact Int.natCast_eq_zero.symm
  unfold a; rw [hset, Set.ncard_coe_finset]; simp

private lemma S_add_a (n : ℕ) (hn : 1 ≤ n) : S (n - 1) + a n = S n := by
  let sph := (ballFinset n).filter (fun v => distF v = (n : ℤ))
  have hset : {v : ℤ × ℤ × Fin 12 | G.dist v0 v = n} = (sph : Set (ℤ × ℤ × Fin 12)) := by
    ext v; simp only [Set.mem_ofPred_eq, Finset.mem_coe, sph, Finset.mem_filter, mem_ballFinset]
    constructor
    · intro h; have hd := dist_eq_distF v; rw [h] at hd; exact ⟨by omega, hd.symm⟩
    · intro h; have hd := dist_eq_distF v; omega
  have ha : a n = sph.card := by unfold a; rw [hset, Set.ncard_coe_finset]
  have hunion : ballFinset (n - 1) ∪ sph = ballFinset n := by
    ext v; simp only [Finset.mem_union, sph, Finset.mem_filter, mem_ballFinset]; omega
  have hdisj : Disjoint (ballFinset (n - 1)) sph := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    simp only [sph, Finset.mem_filter, mem_ballFinset] at hv1 hv2; omega
  rw [← ballFinset_card (n - 1), ← ballFinset_card n, ha, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma rowCount_mono (n : ℕ) (hn : 1 ≤ n) (s : Fin 12) (y : ℤ) :
    rowCount (n - 1) s y ≤ rowCount n s y := by
  unfold rowCount
  split_ifs with h1 h2 h2 <;> omega

private lemma rowCount_zero_of_abs_gt (n : ℕ) (s : Fin 12) (y : ℤ) (hy : (n : ℤ) + 1 < |y|) :
    rowCount n s y = 0 := by
  unfold rowCount
  have hnb : ¬ (B0 y s ≤ (n : ℤ)) := by
    intro hb; have := B0_bound_y n s y hb; cases abs_cases y <;> omega
  simp [hnb]

private noncomputable def aEval (n : ℕ) : ℕ :=
  if n = 0 then 1 else ∑ s : Fin 12, ∑ y ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), diffRow n s y

private lemma a_eq_aEval (n : ℕ) : a n = aEval n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [aEval, a_zero]
  · have hne : n ≠ 0 := by omega
    simp only [aEval, hne, ↓reduceIte]
    have hSa := S_add_a n hn
    have hSprev : S (n - 1) = ∑ s : Fin 12, ∑ y ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), rowCount (n - 1) s y := by
      unfold S
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_subset (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega) ?_
      intro y hy hnot
      simp only [Finset.mem_Icc] at hy hnot
      apply rowCount_zero_of_abs_gt
      cases abs_cases y <;> omega
    have hsum_add : S (n - 1) + ∑ s : Fin 12, ∑ y ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1), diffRow n s y = S n := by
      rw [hSprev]; unfold S
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold diffRow; have := rowCount_mono n hn s y; omega
    omega

private lemma Icc_split (M : ℤ) (hM : 1 ≤ M) :
    Finset.Icc (-M) M = Finset.Icc (-M) (-1) ∪ (insert (0 : ℤ) (Finset.Icc 1 M)) := by
  ext y; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega

private lemma diffRow_zero_pos (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) :
    diffRow (m + 12) s 0 = diffRow m s 0 := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold diffRow rowCount B0 Ap Am imax; simp only [c_mn, c_mp, c_0n, c_0p, c_pn, c_pp]; norm_num; split_ifs <;> omega)

private lemma diffRow_one (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) :
    diffRow (m + 12) s 1 = 2 := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold diffRow rowCount B0 Ap Am imax; simp only [c_mn, c_mp, c_0n, c_0p, c_pn, c_pp]; norm_num; split_ifs <;> omega)

private lemma diffRow_neg_one (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) :
    diffRow (m + 12) s (-1) = 2 := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold diffRow rowCount B0 Ap Am imax; simp only [c_mn, c_mp, c_0n, c_0p, c_pn, c_pp]; norm_num; split_ifs <;> omega)

private lemma Ap_pos (s : Fin 12) {y : ℤ} (hy : 1 ≤ y) : Ap y s = 8 * y + c_pp s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold Ap imax; simp only [c_pp, c_pn]; norm_num <;> omega)

private lemma Am_pos (s : Fin 12) {y : ℤ} (hy : 1 ≤ y) : Am y s = 8 * y + c_mp s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold Am imax; simp only [c_mp, c_mn]; norm_num <;> omega)

private lemma B0_pos (s : Fin 12) {y : ℤ} (hy : 1 ≤ y) : B0 y s = 12 * y + c_0p s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold B0 imax; simp only [c_0p, c_0n]; norm_num <;> omega)

private lemma Ap_neg (s : Fin 12) {y : ℤ} (hy : y ≤ -1) : Ap y s = -8 * y + c_pn s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold Ap imax; simp only [c_pp, c_pn]; norm_num <;> omega)

private lemma Am_neg (s : Fin 12) {y : ℤ} (hy : y ≤ -1) : Am y s = -8 * y + c_mn s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold Am imax; simp only [c_mp, c_mn]; norm_num <;> omega)

private lemma B0_neg (s : Fin 12) {y : ℤ} (hy : y ≤ -1) : B0 y s = -12 * y + c_0n s := by
  rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals (unfold B0 imax; simp only [c_0p, c_0n]; norm_num <;> omega)

private lemma diffRow_shift_pos (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) (y : ℤ) (hy : 1 ≤ y) :
    diffRow (m + 12) s (y + 1) = diffRow m s y + if 12 * y + c_0p s = (m : ℤ) then 8 else 0 := by
  unfold diffRow rowCount
  rw [Ap_pos s (by omega), Am_pos s (by omega), B0_pos s (by omega), Ap_pos s hy, Am_pos s hy, B0_pos s hy]
  have hslack : 1 ≤ 2 * (12 * y + c_0p s) + 1 - (8 * y + c_pp s) - (8 * y + c_mp s) := by
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp only [c_0p, c_pp, c_mp]; norm_num <;> omega)
  split_ifs <;> omega

private lemma diffRow_shift_neg (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) (y : ℤ) (hy : y ≤ -1) :
    diffRow (m + 12) s (y - 1) = diffRow m s y + if -12 * y + c_0n s = (m : ℤ) then 8 else 0 := by
  unfold diffRow rowCount
  rw [Ap_neg s (by omega), Am_neg s (by omega), B0_neg s (by omega), Ap_neg s hy, Am_neg s hy, B0_neg s hy]
  have hslack : 1 ≤ 2 * (-12 * y + c_0n s) + 1 - (-8 * y + c_pn s) - (-8 * y + c_mn s) := by
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp only [c_0n, c_pn, c_mn]; norm_num <;> omega)
  split_ifs <;> omega

private lemma diffRow_zero_outside (m : ℕ) (hm : 1 ≤ m) (s : Fin 12) (y : ℤ) (hy : (m : ℤ) + 1 < |y|) :
    diffRow m s y = 0 := by
  unfold diffRow
  rw [rowCount_zero_of_abs_gt m s y hy, rowCount_zero_of_abs_gt (m - 1) s y (by omega)]

private lemma sum_hit_pos (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) :
    ∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 12), (if 12 * y + c_0p s = (m : ℤ) then 8 else 0) =
      if (m : ℤ) % 12 = c_0p s % 12 then 8 else 0 := by
  have hc_le : c_0p s < (m : ℤ) := by
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp only [c_0p]; norm_num <;> omega)
  have hc_ge : -12 ≤ c_0p s := by
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp only [c_0p]; norm_num <;> omega)
  split_ifs with hmod
  · set y0 : ℤ := ((m : ℤ) - c_0p s) / 12
    have hy0_eq : 12 * y0 + c_0p s = (m : ℤ) := by omega
    have hy0_mem : y0 ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 12) := by simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single y0]
    · rw [if_pos (by omega)]
    · intro y _ hne; split_ifs with h
      · exfalso; apply hne; omega
      · rfl
    · intro h; exact absurd hy0_mem h
  · refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · exfalso; apply hmod; omega
    · rfl

private lemma sum_hit_neg (m : ℕ) (hm : 7 ≤ m) (s : Fin 12) :
    ∑ y ∈ Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ), (if -12 * y + c_0n s = (m : ℤ) then 8 else 0) =
      if (m : ℤ) % 12 = c_0n s % 12 then 8 else 0 := by
  have hc_le : c_0n s < (m : ℤ) := by
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp only [c_0n]; norm_num <;> omega)
  have hc_ge : -12 ≤ c_0n s := by
    rcases fin_cases_K s with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals (simp only [c_0n]; norm_num <;> omega)
  split_ifs with hmod
  · set y0 : ℤ := -(((m : ℤ) - c_0n s) / 12)
    have hy0_eq : -12 * y0 + c_0n s = (m : ℤ) := by omega
    have hy0_mem : y0 ∈ Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ) := by simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single y0]
    · rw [if_pos (by omega)]
    · intro y _ hne; split_ifs with h
      · exfalso; apply hne; omega
      · rfl
    · intro h; exact absurd hy0_mem h
  · refine Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h
    · exfalso; apply hmod; omega
    · rfl

private def stepMod (r : ℤ) : ℕ :=
  ∑ s : Fin 12, (4 + (if r = c_0p s % 12 then 8 else 0) + (if r = c_0n s % 12 then 8 else 0))

private lemma aEval_step (m : ℕ) (hm : 7 ≤ m) :
    aEval (m + 12) = aEval m + stepMod ((m : ℤ) % 12) := by
  have hm1 : m ≠ 0 := by omega
  have hm2 : m + 12 ≠ 0 := by omega
  simp only [aEval, hm1, hm2, ↓reduceIte, stepMod, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hsp1 := Icc_split (((m + 12 : ℕ) : ℤ) + 1) (by omega)
  have hsp2 := Icc_split ((m : ℤ) + 1) (by omega)
  have hneg1 : -(((m + 12 : ℕ) : ℤ) + 1) = -((m + 12 : ℕ) : ℤ) - 1 := by ring
  have hneg2 : -((m : ℤ) + 1) = -(m : ℤ) - 1 := by ring
  rw [← hneg1, ← hneg2, hsp1, hsp2]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc, Finset.mem_insert] at hy1 hy2; omega)]
  rw [Finset.sum_union (by rw [Finset.disjoint_left]; intro y hy1 hy2; simp only [Finset.mem_Icc, Finset.mem_insert] at hy1 hy2; omega)]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  rw [diffRow_zero_pos m hm s]
  have hpos_set : Finset.Icc (1 : ℤ) (((m + 12 : ℕ) : ℤ) + 1) = insert (1 : ℤ) ((Finset.Icc (1 : ℤ) ((m : ℤ) + 12)).image (· + 1)) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hy; by_cases h1 : y = 1; exact Or.inl h1; exact Or.inr ⟨y - 1, by omega, by ring⟩
    · rintro (rfl | ⟨z, hz, rfl⟩) <;> omega
  have hpos_sum :
      ∑ y ∈ Finset.Icc (1 : ℤ) (((m + 12 : ℕ) : ℤ) + 1), diffRow (m + 12) s y =
      (∑ y ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 1), diffRow m s y) + 2 + (if (m : ℤ) % 12 = c_0p s % 12 then 8 else 0) := by
    rw [hpos_set, Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨z, hz, h⟩; omega)]
    rw [diffRow_one m hm s, Finset.sum_image (by intro u _ v _ h; dsimp only at h; omega)]
    have hcongr : ∑ x ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 12), diffRow (m + 12) s (x + 1) =
        (∑ x ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 12), diffRow m s x) + ∑ x ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 12), (if 12 * x + c_0p s = (m : ℤ) then 8 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => diffRow_shift_pos m hm s y (Finset.mem_Icc.mp hy).1
    have htrim : ∑ x ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 12), diffRow m s x = ∑ x ∈ Finset.Icc (1 : ℤ) ((m : ℤ) + 1), diffRow m s x := by
      symm; refine Finset.sum_subset (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega) ?_
      intro y hy hnot; simp only [Finset.mem_Icc] at hy hnot
      exact diffRow_zero_outside m (by omega) s y (by cases abs_cases y <;> omega)
    rw [hcongr, htrim, sum_hit_pos m hm s]; omega
  have hneg_set : Finset.Icc (-(((m + 12 : ℕ) : ℤ) + 1)) (-1 : ℤ) = insert (-1 : ℤ) ((Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ)).image (· - 1)) := by
    ext y; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hy; by_cases h1 : y = -1; exact Or.inl h1; exact Or.inr ⟨y + 1, by omega, by ring⟩
    · rintro (rfl | ⟨z, hz, rfl⟩) <;> omega
  have hneg_sum :
      ∑ y ∈ Finset.Icc (-(((m + 12 : ℕ) : ℤ) + 1)) (-1 : ℤ), diffRow (m + 12) s y =
      (∑ y ∈ Finset.Icc (-((m : ℤ) + 1)) (-1 : ℤ), diffRow m s y) + 2 + (if (m : ℤ) % 12 = c_0n s % 12 then 8 else 0) := by
    rw [hneg_set, Finset.sum_insert (by simp only [Finset.mem_image, Finset.mem_Icc]; rintro ⟨z, hz, h⟩; omega)]
    rw [diffRow_neg_one m hm s, Finset.sum_image (by intro u _ v _ h; dsimp only at h; omega)]
    have hcongr : ∑ x ∈ Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ), diffRow (m + 12) s (x - 1) =
        (∑ x ∈ Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ), diffRow m s x) + ∑ x ∈ Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ), (if -12 * x + c_0n s = (m : ℤ) then 8 else 0) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun y hy => diffRow_shift_neg m hm s y (Finset.mem_Icc.mp hy).2
    have htrim : ∑ x ∈ Finset.Icc (-(m : ℤ) - 12) (-1 : ℤ), diffRow m s x = ∑ x ∈ Finset.Icc (-((m : ℤ) + 1)) (-1 : ℤ), diffRow m s x := by
      symm; refine Finset.sum_subset (fun y hy => by simp only [Finset.mem_Icc] at hy ⊢; omega) ?_
      intro y hy hnot; simp only [Finset.mem_Icc] at hy hnot
      exact diffRow_zero_outside m (by omega) s y (by cases abs_cases y <;> omega)
    rw [hcongr, htrim, sum_hit_neg m hm s]; omega
  rw [hpos_sum, hneg_sum]; omega

private def sumY (n : ℕ) (s : Fin 12) : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, y => diffRow n s y + sumY n s k (y + 1)

private lemma sumY_eq_Icc (n : ℕ) (s : Fin 12) (k : ℕ) (y0 : ℤ) :
    sumY n s k y0 = ∑ y ∈ Finset.Icc y0 (y0 + (k : ℤ) - 1), diffRow n s y := by
  induction k generalizing y0 with
  | zero =>
    have hemp : Finset.Icc y0 (y0 + (0 : ℕ) - 1) = ∅ := by ext y; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
    rw [hemp]; simp [sumY]
  | succ k ih =>
    simp only [sumY]
    have hins : Finset.Icc y0 (y0 + ((k + 1 : ℕ) : ℤ) - 1) = insert y0 (Finset.Icc (y0 + 1) ((y0 + 1) + (k : ℤ) - 1)) := by
      ext y; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hins, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih (y0 + 1)]

private def aComp (n : ℕ) : ℕ :=
  if n = 0 then 1 else ((List.finRange 12).map (fun s => sumY n s (2 * n + 3) (-(n : ℤ) - 1))).sum

private lemma aEval_eq_aComp (n : ℕ) : aEval n = aComp n := by
  unfold aEval aComp
  split_ifs with h0
  · rfl
  · rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [sumY_eq_Icc]
    congr 1; ext y; simp only [Finset.mem_Icc]; omega

private def smallVals : List ℕ := [1, 6, 12, 18, 23, 27, 32, 37, 41, 46, 52, 58, 64, 70, 76, 82, 87, 91, 96, 101, 105, 110, 116, 122, 128, 134, 140, 146, 151, 155, 160, 165, 169, 174, 180, 186, 192, 198, 204, 210, 215, 219, 224, 229, 233, 238, 244, 250, 256, 262]

private lemma aComp_chk_0 : (List.range 16).all (fun i => decide (aComp (0 + i) = smallVals.getD (0 + i) 0)) = true := by decide
private lemma aComp_chk_16 : (List.range 13).all (fun i => decide (aComp (16 + i) = smallVals.getD (16 + i) 0)) = true := by decide
set_option maxRecDepth 10000 in
private lemma aComp_chk_29 : (List.range 21).all (fun i => decide (aComp (29 + i) = smallVals.getD (29 + i) 0)) = true := by decide

private lemma a_small (n : ℕ) (hn : n < 50) : a n = smallVals.getD n 0 := by
  rw [a_eq_aEval, aEval_eq_aComp]
  by_cases hc_0 : n < 16
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_0 (n - 0) (List.mem_range.mpr (by omega)))
    rwa [show 0 + (n - 0) = n by omega] at h
  by_cases hc_16 : n < 29
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_16 (n - 16) (List.mem_range.mpr (by omega)))
    rwa [show 16 + (n - 16) = n by omega] at h
  · have h := of_decide_eq_true (List.all_eq_true.mp aComp_chk_29 (n - 29) (List.mem_range.mpr (by omega)))
    rwa [show 29 + (n - 29) = n by omega] at h

private lemma stepMod_const (r : ℤ) (hr0 : 0 ≤ r) (hr1 : r < 12) : stepMod r = 64 := by
  interval_cases r <;> decide

private lemma a_step_const (m : ℕ) (hm : 7 ≤ m) : (a (m + 12) : ℤ) = (a m : ℤ) + 64 := by
  rw [a_eq_aEval, a_eq_aEval, aEval_step m hm, stepMod_const ((m : ℤ) % 12) (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ (by omega))]
  push_cast; rfl

private lemma a_den_zero (n : ℕ) (hn : 10 < n) :
    (1 : ℤ) * (a n : ℤ) + (-1 : ℤ) * (a (n - 1) : ℤ) + (-1 : ℤ) * (a (n - 3) : ℤ) + (1 : ℤ) * (a (n - 4) : ℤ) + (1 : ℤ) * (a (n - 6) : ℤ) + (-1 : ℤ) * (a (n - 7) : ℤ) + (-1 : ℤ) * (a (n - 9) : ℤ) + (1 : ℤ) * (a (n - 10) : ℤ) = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsm : n < 29
    · interval_cases n <;> (repeat rw [a_small _ (by decide)]) <;> decide
    · have hih := ih (n - 12) (by omega) (by omega)
      have hs_0 : (a n : ℤ) = (a (n - 12) : ℤ) + 64 := by
        have h := a_step_const (n - 12) (by omega); rwa [show n - 12 + 12 = n by omega] at h
      have hs_1 : (a (n - 1) : ℤ) = (a (n - 12 - 1) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 1) (by omega); rwa [show n - 12 - 1 + 12 = n - 1 by omega] at h
      have hs_3 : (a (n - 3) : ℤ) = (a (n - 12 - 3) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 3) (by omega); rwa [show n - 12 - 3 + 12 = n - 3 by omega] at h
      have hs_4 : (a (n - 4) : ℤ) = (a (n - 12 - 4) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 4) (by omega); rwa [show n - 12 - 4 + 12 = n - 4 by omega] at h
      have hs_6 : (a (n - 6) : ℤ) = (a (n - 12 - 6) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 6) (by omega); rwa [show n - 12 - 6 + 12 = n - 6 by omega] at h
      have hs_7 : (a (n - 7) : ℤ) = (a (n - 12 - 7) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 7) (by omega); rwa [show n - 12 - 7 + 12 = n - 7 by omega] at h
      have hs_9 : (a (n - 9) : ℤ) = (a (n - 12 - 9) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 9) (by omega); rwa [show n - 12 - 9 + 12 = n - 9 by omega] at h
      have hs_10 : (a (n - 10) : ℤ) = (a (n - 12 - 10) : ℤ) + 64 := by
        have h := a_step_const (n - 12 - 10) (by omega); rwa [show n - 12 - 10 + 12 = n - 10 by omega] at h
      linarith

private lemma coeff_mul_X_pow_rat (f : PowerSeries ℚ) (k n : ℕ) :
    (PowerSeries.coeff n) (f * X ^ k) = if k ≤ n then (PowerSeries.coeff (n - k)) f else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkn : k ≤ n
  · simp only [hkn, ↓reduceIte]
    rw [Finset.sum_eq_single (n - k, k)]
    · simp only [PowerSeries.coeff_X_pow, ↓reduceIte, mul_one]
    · intro p hp hne
      have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      have hp2 : p.2 ≠ k := by intro h; apply hne; exact Prod.ext (by omega) h
      simp only [PowerSeries.coeff_X_pow, hp2, ↓reduceIte, mul_zero]
    · intro hnot; exfalso; apply hnot
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr (by omega)
  · simp only [hkn, ↓reduceIte]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hp2 : p.2 ≠ k := by omega
    simp only [PowerSeries.coeff_X_pow, hp2, ↓reduceIte, mul_zero]

private lemma gf_proved :
    PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) =
      X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 5 * X ^ 7 - 2 * X ^ 5 + 5 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 := by
  ext n
  set A : PowerSeries ℚ := PowerSeries.mk (fun n => (a n : ℚ))
  have hlhs_rw : A * (X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) = PowerSeries.C (1 : ℚ) * (A * X ^ 0) + PowerSeries.C (-1 : ℚ) * (A * X ^ 1) + PowerSeries.C (-1 : ℚ) * (A * X ^ 3) + PowerSeries.C (1 : ℚ) * (A * X ^ 4) + PowerSeries.C (1 : ℚ) * (A * X ^ 6) + PowerSeries.C (-1 : ℚ) * (A * X ^ 7) + PowerSeries.C (-1 : ℚ) * (A * X ^ 9) + PowerSeries.C (1 : ℚ) * (A * X ^ 10) := by
    simp only [map_neg, map_one]; ring
  have hrhs_rw : (X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 5 * X ^ 7 - 2 * X ^ 5 + 5 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 : PowerSeries ℚ) = PowerSeries.C (1 : ℚ) * X ^ 0 + PowerSeries.C (5 : ℚ) * X ^ 1 + PowerSeries.C (6 : ℚ) * X ^ 2 + PowerSeries.C (5 : ℚ) * X ^ 3 + PowerSeries.C (-2 : ℚ) * X ^ 5 + PowerSeries.C (5 : ℚ) * X ^ 7 + PowerSeries.C (6 : ℚ) * X ^ 8 + PowerSeries.C (5 : ℚ) * X ^ 9 + PowerSeries.C (1 : ℚ) * X ^ 10 := by
    simp only [map_neg, map_one, map_ofNat]; ring
  rw [hlhs_rw, hrhs_rw]
  simp only [map_add, PowerSeries.coeff_C_mul, coeff_mul_X_pow_rat, PowerSeries.coeff_X_pow, A, PowerSeries.coeff_mk]
  by_cases hn : n ≤ 10
  · interval_cases n <;> (repeat rw [a_small _ (by decide)]) <;> norm_num [smallVals]
  · have hgt : 10 < n := by omega
    have hzero := a_den_zero n hgt
    have hzeroQ : ((1 : ℤ) * (a n : ℤ) + (-1 : ℤ) * (a (n - 1) : ℤ) + (-1 : ℤ) * (a (n - 3) : ℤ) + (1 : ℤ) * (a (n - 4) : ℤ) + (1 : ℤ) * (a (n - 6) : ℤ) + (-1 : ℤ) * (a (n - 7) : ℤ) + (-1 : ℤ) * (a (n - 9) : ℤ) + (1 : ℤ) * (a (n - 10) : ℤ) : ℚ) = 0 := by exact_mod_cast hzero
    push_cast at hzeroQ
    have hle_0 : 0 ≤ n := by omega
    have hle_1 : 1 ≤ n := by omega
    have hle_3 : 3 ≤ n := by omega
    have hle_4 : 4 ≤ n := by omega
    have hle_6 : 6 ≤ n := by omega
    have hle_7 : 7 ≤ n := by omega
    have hle_9 : 9 ≤ n := by omega
    have hle_10 : 10 ≤ n := by omega
    have hne_0 : n ≠ 0 := by omega
    have hne_1 : n ≠ 1 := by omega
    have hne_2 : n ≠ 2 := by omega
    have hne_3 : n ≠ 3 := by omega
    have hne_5 : n ≠ 5 := by omega
    have hne_7 : n ≠ 7 := by omega
    have hne_8 : n ≠ 8 := by omega
    have hne_9 : n ≠ 9 := by omega
    have hne_10 : n ≠ 10 := by omega
    simp only [hle_0, hle_1, hle_3, hle_4, hle_6, hle_7, hle_9, hle_10, hne_0, hne_1, hne_2, hne_3, hne_5, hne_7, hne_8, hne_9, hne_10, ↓reduceIte, mul_zero, add_zero, Nat.sub_zero]
    linarith

private lemma rec_proved :
    ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) - a (n - 6) + a (n - 7) + a (n - 9) - a (n - 10) := by
  intro n hn
  have h := a_den_zero n hn
  linarith

private lemma main_proved : PowerSeries.mk (fun n => (a n : ℚ)) * (X ^ 10 - X ^ 9 - X ^ 7 + X ^ 6 + X ^ 4 - X ^ 3 - X + 1) =
      X ^ 10 + 5 * X ^ 9 + 6 * X ^ 8 + 5 * X ^ 7 - 2 * X ^ 5 + 5 * X ^ 3 + 6 * X ^ 2 + 5 * X + 1 ∧
    ∀ n : ℕ, 10 < n → (a n : ℤ) = a (n - 1) + a (n - 3) - a (n - 4) - a (n - 6) + a (n - 7) + a (n - 9) - a (n - 10) :=
  ⟨gf_proved, rec_proved⟩

end OMA.S_oeis_a315738_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a315738.main :=
  OMA.S_oeis_a315738_Proof.main_proved
