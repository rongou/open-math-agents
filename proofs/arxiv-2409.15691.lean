import OMAStatements.S_arxiv_2409_15691
import Mathlib

open OMA.S_arxiv_2409_15691

private lemma perms : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by
  norm_cast
private lemma mv (k : ℕ) : m (Fin.cons k (fun _ : Fin 1 => 1)) (fun _ => 1) = if k = 1 then 1 else 2 := by
  classical
  rw [m, perms]
  by_cases h : k = 1
  · subst k
    have e : Fin.cons 1 (fun _ : Fin 1 => 1) = fun _ => 1 := by funext i; fin_cases i <;> rfl
    simp [e, Function.comp_def]
  · have ne : (Fin.cons k (fun _ : Fin 1 => 1) ∘ ⇑(1 : Equiv.Perm (Fin 2))) ≠ Fin.cons k (fun _ : Fin 1 => 1) ∘ ⇑(Equiv.swap 0 1) := by
      intro eq
      apply h
      simpa [Function.comp_apply] using congrFun eq 0
    simp [h, Finset.image_insert, ne, Function.comp_def] at *
    by_contra h_c; push_neg at h_c
    simp_all

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2409_15691.main) := by
  intro H
  have h := H 1 (fun _ => 1) (fun _ _ _ => le_rfl) (fun _ => 1)
  norm_num [Finset.sum_range_succ, mv, MvPolynomial.esymm, MvPolynomial.eval_sum, MvPolynomial.eval_prod, Finset.card_powersetCard] at h
