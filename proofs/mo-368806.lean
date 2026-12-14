import OMAStatements.S_mo_368806
import Mathlib

namespace Mo368806

open Finset OMA.S_mo_368806

theorem main' {A : Type} [Fintype A] [DecidableEq A] (p : A → ℝ) (n l : ℕ) (w : Fin l → A) :
    (∑ x ∈ univ.filter (fun x : Fin n → A =>
      ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i),
      ∏ j, p (x j)) =
    ∑ S ∈ (starts n l).powerset.filter (·.Nonempty),
      (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a := by
  obtain ⟨E, hE⟩ : ∃ E : ℕ → Finset (Fin n → A), E = fun k => univ.filter
      (fun x : Fin n → A => ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i) := ⟨_, rfl⟩
  have hset : univ.filter (fun x : Fin n → A =>
      ∃ k ∈ starts n l, ∀ j : Fin n, ∀ i : Fin l, k + (i : ℕ) = j → x j = w i)
      = (starts n l).biUnion E := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, hE]
  have hinf : ∀ (t : Finset ℕ) (ht : t.Nonempty),
      t.inf' ht E = Fintype.piFinset (fun j : Fin n => allowed w t j) := by
    intro t ht
    ext x
    simp only [mem_inf', Fintype.mem_piFinset, hE, mem_filter, mem_univ, true_and, allowed]
    constructor
    · intro h j k hk i hij
      exact h k hk j i hij
    · intro h k hk j i hij
      exact h j k hk i hij
  rw [hset, inclusion_exclusion_sum_biUnion]
  have hterm : ∀ t : ((starts n l).powerset.filter (·.Nonempty)),
      (-1 : ℤ) ^ (#t.1 + 1) • ∑ a ∈ t.1.inf' (mem_filter.1 t.2).2 E, ∏ j, p (a j)
      = (fun S : Finset ℕ =>
          (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a) t.1 := by
    intro t
    rw [hinf, ← prod_univ_sum (fun j : Fin n => allowed w t.1 j) (fun _ a => p a)]
    simp [zsmul_eq_mul]
  refine (Finset.sum_congr rfl (fun t _ => hterm t)).trans ?_
  exact Finset.sum_coe_sort ((starts n l).powerset.filter (·.Nonempty))
    (fun S : Finset ℕ => (-1 : ℝ) ^ (S.card + 1) * ∏ j : Fin n, ∑ a ∈ allowed w S j, p a)

end Mo368806

theorem OMA.solution : type_of% @OMA.S_mo_368806.main := fun p _ _ n l w => Mo368806.main' p n l w
