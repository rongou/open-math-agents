import OMAStatements.S_arxiv_2203_12077

open OMA.S_arxiv_2203_12077

namespace OMA.P_arxiv_2203_12077

lemma theta_eq {R : Type*} [CommSemiring R] (s : Point → Bool) (θ₀ θ₁ : R)
    (M : Multiset ℕ) (hM : (Finset.univ : Finset (Bool × Point)).val.map (weight s) = M) :
    thetaOfTranslate s θ₀ θ₁ = (M.map fun w ↦ θ₀ ^ (16 - w) * θ₁ ^ w).sum := by
  rw [← hM, Multiset.map_map]
  rfl

lemma m0 : (Finset.univ : Finset (Bool × Point)).val.map (weight fun _ ↦ false) =
    Multiset.replicate 1 0 + Multiset.replicate 30 8 + Multiset.replicate 1 16 := by
  decide

lemma m1 : (Finset.univ : Finset (Bool × Point)).val.map (weight plane₁) =
    Multiset.replicate 4 4 + Multiset.replicate 24 8 + Multiset.replicate 4 12 := by
  decide

lemma m2 : (Finset.univ : Finset (Bool × Point)).val.map (weight fun p ↦ plane₁ p ^^ plane₂ p) =
    Multiset.replicate 16 6 + Multiset.replicate 16 10 := by
  decide

end OMA.P_arxiv_2203_12077

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_12077.main := by
  intro R _ θ₀ θ₁
  refine ⟨?_, ?_⟩
  · rw [OMA.P_arxiv_2203_12077.theta_eq _ θ₀ θ₁ _ OMA.P_arxiv_2203_12077.m0]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, nsmul_eq_mul]
    norm_num
    ring
  · rw [OMA.P_arxiv_2203_12077.theta_eq _ θ₀ θ₁ _ OMA.P_arxiv_2203_12077.m1,
      OMA.P_arxiv_2203_12077.theta_eq _ θ₀ θ₁ _ OMA.P_arxiv_2203_12077.m2]
    simp only [Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
      Multiset.sum_replicate, nsmul_eq_mul]
    norm_num
    ring
