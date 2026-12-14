-- Credit: @zhibuzhibu
import OMAStatements.S_arxiv_2503_18574

namespace OMA.Work

open OMA.S_arxiv_2503_18574

private theorem countUpTo_even (m n : ℕ) (hn : 0 < n) :
    (2 : ℤ) ∣ countUpTo m n := by
  induction m with
  | zero =>
      simp [countUpTo, Nat.ne_of_gt hn]
  | succ m ih =>
      rw [countUpTo]
      split
      · exact dvd_add ih ⟨_, rfl⟩
      · exact ih

private theorem congruence_impossible (a b c : ℤ)
    (ha : (2 : ℤ) ∣ a)
    (hc : Int.ModEq 8 c 0)
    (h : Int.ModEq (2 ^ 19) (a - c * b + c - 1) 0) :
    False := by
  have ha2 : a % 2 = 0 := by
    obtain ⟨d, hd⟩ := ha
    omega
  have hc2 : c % 2 = 0 := by
    change c % 8 = 0 % 8 at hc
    omega
  have hcb2 : (c * b) % 2 = 0 := by
    rw [Int.mul_emod, hc2]
    simp
  change (a - c * b + c - 1) % 524288 = 0 % 524288 at h
  omega

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2503_18574.main) := by
  intro h
  obtain ⟨c, _, hc8, hcongr⟩ := h 1 (by decide)
  exact OMA.Work.congruence_impossible
    (OMA.S_arxiv_2503_18574.overpartitionCount 32)
    (OMA.S_arxiv_2503_18574.overpartitionCount 16) c
    (OMA.Work.countUpTo_even 32 32 (by decide))
    hc8 (hcongr 1)
