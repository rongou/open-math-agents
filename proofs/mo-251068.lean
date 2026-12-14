import OMAStatements.S_mo_251068
import Mathlib

namespace OMA.W213

lemma deg_sum {ι : Type*} (s : Finset ι) (a b : ι → ℕ) :
    ∑ i ∈ s, OMA.S_mo_251068.degree (a i) (b i) =
      OMA.S_mo_251068.degree (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  ext i
  fin_cases i <;> simp [OMA.S_mo_251068.degree, Finsupp.finsetSum_apply]

lemma deg_eq (a b c e : ℕ) :
    OMA.S_mo_251068.degree a b = OMA.S_mo_251068.degree c e ↔ a = c ∧ b = e := by
  constructor
  · intro h
    have h0 := DFunLike.congr_fun h 0
    have h1 := DFunLike.congr_fun h 1
    simp [OMA.S_mo_251068.degree] at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩; rfl

end OMA.W213

theorem OMA.solution : type_of% @OMA.S_mo_251068.main := by
  intro n d
  unfold OMA.S_mo_251068.factor
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp_rw [← MvPolynomial.monomial_sum_prod, OMA.W213.deg_sum, MvPolynomial.coeff_sum,
    MvPolynomial.coeff_monomial, OMA.W213.deg_eq]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
