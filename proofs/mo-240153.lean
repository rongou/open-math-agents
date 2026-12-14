import OMAStatements.S_mo_240153

open OMA.S_mo_240153

open Polynomial

lemma diag {K : Type} [Field K] (a n : ℕ) (h : Polynomial K) :
  (euler a h).coeff n = (↑n - ↑a)*h.coeff n := by
  cases n <;> simp [euler, coeff_X_mul, coeff_derivative] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_240153.main := by
  intro K _ _ a p
  constructor
  · rintro ⟨h,rfl⟩; simp [diag]
  · intro hp
    let h : Polynomial K := ∑ j ∈ p.support, monomial j (p.coeff j / (↑j - ↑a))
    refine ⟨h,?_⟩
    ext n
    rw [diag]
    by_cases hn : n=a
    · simp [hn,hp]
    · have hna : (↑n - ↑a : K) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
      by_cases hm : n ∈ p.support
      · have hv : h.coeff n = p.coeff n / (↑n - ↑a) := by
          simp [h,coeff_monomial,Finset.sum_ite_eq',hm]
        rw [hv]; field_simp
      · have hp0 : p.coeff n = 0 := by simpa using hm
        simp [h,coeff_monomial,Finset.sum_ite_eq',hm,hp0]
