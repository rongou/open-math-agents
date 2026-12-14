import FormalConjectures.ErdosProblems.«359»

/-!
Shorter version of the proof by Riccardo Trezzi with OpenAI Codex (original proof
credit to carl2sheriff), also using the compact prefix certificate of MMexicann's
pull request 94853. Adapted by @science-prince from @PianothShaveck's proof on main.
The same bounded enumeration uses default synthesis limits.
-/

open Finset
private def B (i : ℕ) : ℕ := [1,2,4,5,8,10,14,15].getD i 0

private lemma P : ∀ j < 7, B j < B (j+1) ∧
    (∀ a ≤ j, ∀ b ≤ j, B (j+1) ≠ ∑ i ∈ Icc a b, B i) ∧
    ∀ m < B (j+1), B j < m → ∃ a ≤ j, ∃ b ≤ j, m = ∑ i ∈ Icc a b, B i := by
  decide
theorem OMA.solution : type_of% @Erdos359.erdos_359.variants.isGoodFor_1_low_values := by
  intro A hA
  have H (i) : i ≤ 7 → A i = B i := by
    induction i using Nat.case_strong_induction_on
    case _ => exact fun _ => hA.1
    case _ j ih =>
      intro hj
      obtain ⟨p,q,r⟩ := P j hj
      have h i (hi : i ≤ j) := ih i hi (by omega)
      have k a b (s : Icc a b ⊆ Iic j) : ∑ i ∈ Icc a b, A i = ∑ i ∈ Icc a b, B i :=
        sum_congr rfl fun i hi => h i (mem_Iic.mp (s hi))
      refine (hA.2.2 j).unique ⟨⟨h j le_rfl ▸ p, fun a b s => ?_⟩, fun m ⟨hm,t⟩ => not_lt.1 fun l => ?_⟩
      · rw [k a b s]
        rcases le_or_gt a b with h | h
        · grind [right_mem_Icc]
        · simp [Icc_eq_empty_of_lt h]; omega
      · obtain ⟨a,_,b,hb,e⟩ := r m l (h j le_rfl ▸ hm)
        exact t a b (by grind) (k a b (by grind) ▸ e)
  rw [show Set.Iic 7 = {0, 1, 2, 3, 4, 5, 6, 7} by ext; simp; omega]
  simp [Set.image_insert_eq, H, B]
