import OMAStatements.S_mo_361197

open OMA.S_mo_361197

namespace OMA.P_mo_361197

lemma key {L R : Type*} [Fintype L] [Fintype R] (w : L → R → ℝ) (p : L → ℝ) (q : R → ℝ)
    (M : L ≃ R) : cost (reduced w p q) M = cost w M - (∑ l, p l) - (∑ r, q r) := by
  unfold cost reduced
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  exact Equiv.sum_comp M q

end OMA.P_mo_361197

theorem OMA.solution : type_of% @OMA.S_mo_361197.main := by
  intro L R _ _ E w p q
  refine ⟨fun M => OMA.P_mo_361197.key w p q M, ?_⟩
  intro hnn ⟨M₀, hM₀E, hM₀z⟩ M hME
  have hk := OMA.P_mo_361197.key w p q
  have nonneg : ∀ N : L ≃ R, allowed E N → 0 ≤ cost (reduced w p q) N := by
    intro N hN
    unfold cost
    exact Finset.sum_nonneg (fun l _ => hnn l (N l) (hN l))
  have z0 : cost (reduced w p q) M₀ = 0 := by
    unfold cost
    exact Finset.sum_eq_zero (fun l _ => hM₀z l)
  constructor
  · intro hopt
    have h1 := hopt M₀ hM₀E
    have h2 := hk M
    have h3 := hk M₀
    have hle : cost (reduced w p q) M ≤ 0 := by linarith
    have heq : cost (reduced w p q) M = 0 := le_antisymm hle (nonneg M hME)
    unfold cost at heq
    have := (Finset.sum_eq_zero_iff_of_nonneg
      (fun l _ => hnn l (M l) (hME l))).mp heq
    intro l
    exact this l (Finset.mem_univ l)
  · intro hz N hN
    have h0 : cost (reduced w p q) M = 0 := by
      unfold cost
      exact Finset.sum_eq_zero (fun l _ => hz l)
    have h1 := nonneg N hN
    have h2 := hk M
    have h3 := hk N
    linarith
