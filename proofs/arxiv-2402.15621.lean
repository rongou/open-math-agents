import OMAStatements.S_arxiv_2402_15621
import Mathlib

private lemma cutDistance_sub {E V K : Type} [Fintype E] [CommRing K] {k : ℕ}
    (c : E → V → Bool) (e : E) (u w v : V)
    (h_ne : c e u ≠ c e w) (h_eq : ∀ f : E, f ≠ e → c f u = c f w)
    (z : Fin k → V) :
    OMA.S_arxiv_2402_15621.cutDistance c u v z - OMA.S_arxiv_2402_15621.cutDistance c w v z =
      if (∀ i, c e (z i) = c e v) then (if c e u = c e v then (-1 : K) else 1) else 0 := by
  unfold OMA.S_arxiv_2402_15621.cutDistance
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single e]
  · by_cases hz : ∀ i, c e (z i) = c e v
    · simp only [hz]
      cases hcu : c e u <;> cases hcw : c e w <;> cases hcv : c e v <;> simp_all
    · simp [hz]
  · intro f _ hf
    simp [h_eq f hf]
  · intro he
    exact absurd (Finset.mem_univ e) he

theorem OMA.solution : type_of% @OMA.S_arxiv_2402_15621.main := by
  intro E V K _ _ _ k c x e u w h_ne h_eq v
  unfold OMA.S_arxiv_2402_15621.contracted
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul, cutDistance_sub c e u w v h_ne h_eq]
  have h_prod : ∀ z : Fin k → V,
      (if (∀ i, c e (z i) = c e v) then (if c e u = c e v then (-1 : K) else 1) else 0) * ∏ i, x (z i) =
      (if c e u = c e v then (-1 : K) else 1) * ∏ i : Fin k, (if c e (z i) = c e v then x (z i) else 0) := by
    intro z
    by_cases hz : ∀ i, c e (z i) = c e v
    · rw [if_pos hz]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      rw [if_pos (hz i)]
    · rw [if_neg hz, zero_mul]
      obtain ⟨i, hi⟩ := not_forall.mp hz
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  simp_rw [h_prod]
  rw [← Finset.mul_sum]
  congr 1
  symm
  exact Fintype.sum_pow (fun a => if c e a = c e v then x a else 0) k
