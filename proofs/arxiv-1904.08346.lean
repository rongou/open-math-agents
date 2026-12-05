import OMAStatements.S_arxiv_1904_08346
import Mathlib

namespace OMA.S_arxiv_1904_08346

theorem gen_sq {n : ℕ} (i : Fin n) :
    generator i * generator i =
      -(2 * ((∑ j ∈ Finset.univ.filter (· < i), generator j) * generator i)) := by
  have h : Ideal.Quotient.mk (relations n) (MvPolynomial.X i ^ 2 + 2 * MvPolynomial.X i *
      ∑ j ∈ Finset.univ.filter (· < i), MvPolynomial.X j) = 0 := by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨i, rfl⟩
  simp only [map_add, map_mul, map_pow, map_sum, map_ofNat] at h
  change generator i ^ 2 + 2 * generator i *
    ∑ j ∈ Finset.univ.filter (· < i), generator j = 0 at h
  linear_combination h

theorem gen_mul_mem {n : ℕ} (i : Fin n) :
    ∀ y ∈ Submodule.span ℂ (Set.range (squarefree (n := n))),
      generator i * y ∈ Submodule.span ℂ (Set.range (squarefree (n := n))) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      by_cases his : i ∈ s
      · have h1 : squarefree s = generator i * squarefree (s.erase i) := by
          unfold squarefree
          exact (Finset.mul_prod_erase s generator his).symm
        have h2 : generator i * squarefree s =
            -(2 * ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s) := by
          rw [← Finset.sum_mul]
          conv_lhs => rw [h1, ← mul_assoc, gen_sq]
          rw [h1]
          ring
        rw [h2]
        apply Submodule.neg_mem
        rw [two_mul]
        have h3 : ∑ j ∈ Finset.univ.filter (· < i), generator j * squarefree s ∈
            Submodule.span ℂ (Set.range (squarefree (n := n))) := by
          apply Submodule.sum_mem
          intro j hj
          exact ih j (Finset.mem_filter.mp hj).2 _ (Submodule.subset_span ⟨s, rfl⟩)
        exact Submodule.add_mem _ h3 h3
      · have h1 : generator i * squarefree s = squarefree (insert i s) := by
          unfold squarefree
          exact (Finset.prod_insert his).symm
        rw [h1]
        exact Submodule.subset_span ⟨_, rfl⟩
    | zero => simp
    | add x y _ _ hx hy =>
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
    | smul a x _ hx =>
      rw [mul_smul_comm]
      exact Submodule.smul_mem _ a hx

theorem span_eq_top (n : ℕ) :
    Submodule.span ℂ (Set.range (squarefree (n := n))) = ⊤ := by
  rw [eq_top_iff]
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (MvPolynomial.C a : MvPolynomial (Fin n) ℂ) = a • 1 := by
      rw [MvPolynomial.smul_eq_C_mul, mul_one]
    have h2 : Ideal.Quotient.mk (relations n) (MvPolynomial.C a) =
        a • squarefree (∅ : Finset (Fin n)) := by
      rw [h1, ← Ideal.Quotient.mkₐ_eq_mk ℂ, map_smul, map_one]
      simp [squarefree]
    rw [h2]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_, rfl⟩)
  | add p q hp hq =>
    rw [map_add]
    exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul, mul_comm]
    exact gen_mul_mem i _ hp

end OMA.S_arxiv_1904_08346

open OMA.S_arxiv_1904_08346 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_08346.main := by
  intro n _
  have hspan := span_eq_top n
  refine ⟨hspan, ?_⟩
  have h := finrank_range_le_card (R := ℂ) (squarefree (n := n))
  rw [Set.finrank, hspan, finrank_top] at h
  simpa using h
