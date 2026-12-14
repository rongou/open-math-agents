import OMAStatements.S_arxiv_1803_06728
import Mathlib

/-!
# Proof of arXiv:1803.06728: Hemmer–Hemmer trapping theorem on the Manhattan lattice

On the Manhattan lattice, every site `p = (x, y)` has two outgoing neighbors `hstep p` and
`vstep p`, and because orientations alternate along adjacent lines, both `hstep p` and `vstep p`
share the exact same pair of incoming neighbors: `p` itself and the diagonally opposite corner
`r = (x + hdir y, y + vdir x)` of the unit square. If a self-avoiding walk `ω(0), …, ω(n)` is
trapped at `ω(n)` and neither `hstep (ω n)` nor `vstep (ω n)` equals `ω 0`, then both were entered
at positive times `i, j < n` from a site different from `ω n`; hence both must be preceded by `r`,
contradicting injectivity of `ω` since `hstep (ω n) ≠ vstep (ω n)`.
-/

-- Credit: @Oceanswave

open OMA.S_arxiv_1803_06728

private lemma pred_hstep {a p : ℤ × ℤ} (h : hstep p = hstep a ∨ hstep p = vstep a) :
    a = p ∨ a = (p.1 + hdir p.2, p.2 + vdir p.1) := by
  rcases a with ⟨u, v⟩
  rcases p with ⟨x, y⟩
  simp only [hstep, vstep, hdir, vdir, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; split_ifs at h1 <;> exact ⟨by omega, by omega⟩
  · right; split_ifs at h1 h2 ⊢ <;> exact ⟨by omega, by omega⟩

private lemma pred_vstep {a p : ℤ × ℤ} (h : vstep p = hstep a ∨ vstep p = vstep a) :
    a = p ∨ a = (p.1 + hdir p.2, p.2 + vdir p.1) := by
  rcases a with ⟨u, v⟩
  rcases p with ⟨x, y⟩
  simp only [hstep, vstep, hdir, vdir, Prod.mk.injEq] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · right; split_ifs at h1 h2 ⊢ <;> exact ⟨by omega, by omega⟩
  · left; split_ifs at h2 <;> exact ⟨by omega, by omega⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_06728.main := by
  intro n ω hwalk hinj ⟨i, hi, hwi⟩ ⟨j, hj, hwj⟩
  have hfirst : hstep (ω n) = ω 0 ∨ vstep (ω n) = ω 0 := by
    by_cases hi0 : i = 0
    · left; rw [← hwi, hi0]
    · by_cases hj0 : j = 0
      · right; rw [← hwj, hj0]
      · exfalso
        obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hi_step := hwalk i' (by omega)
        rw [hwi] at hi_step
        have hj_step := hwalk j' (by omega)
        rw [hwj] at hj_step
        have hri : ω i' = ((ω n).1 + hdir (ω n).2, (ω n).2 + vdir (ω n).1) := by
          rcases pred_hstep hi_step with hEq | hEq
          · have : i' = n := hinj i' (by omega) n le_rfl hEq
            omega
          · exact hEq
        have hrj : ω j' = ((ω n).1 + hdir (ω n).2, (ω n).2 + vdir (ω n).1) := by
          rcases pred_vstep hj_step with hEq | hEq
          · have : j' = n := hinj j' (by omega) n le_rfl hEq
            omega
          · exact hEq
        have hij' : i' = j' := hinj i' (by omega) j' (by omega) (hri.trans hrj.symm)
        have hhv : hstep (ω n) = vstep (ω n) := by rw [← hwi, ← hwj, hij']
        have h2 := congrArg Prod.snd hhv
        simp only [hstep, vstep, vdir] at h2
        split_ifs at h2 <;> omega
  refine ⟨hfirst, ?_⟩
  rcases hfirst with h | h
  · rw [← h]
    simp only [hstep, hdir]
    split_ifs <;> (ring_nf; norm_num)
  · rw [← h]
    simp only [vstep, vdir]
    split_ifs <;> (ring_nf; norm_num)
