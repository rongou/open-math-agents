import OMAReductions.R_OeisA234246_conjecture_1_R1

open Finset

theorem W {j} (k r) (h : 1 ≤ k) (hj : 0 < j) (hr : r * r = k * j.totient + 1) : 0 < OeisA234246.a (j + k) :=
  sum_pos' (fun _ _ => Nat.zero_le _) ⟨k, mem_Ico.2 ⟨h, by omega⟩, by simp; rw [if_pos ⟨r, hr ▸ Nat.le_mul_self r, hr⟩]; norm_num⟩

theorem OMA.solution : OMA.R_OeisA234246_conjecture_1_R1.H1 := fun j c hj hc => by
  refine ⟨W _ (c * j.totient + 1) (by nlinarith) hj ?_, fun h => W _ (c * j.totient - 1) (by omega) hj ?_⟩
  · ring
  generalize j.totient = f at h ⊢
  zify [h.le, (by nlinarith : 1 ≤ c * f)]
  ring

