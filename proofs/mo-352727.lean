import OMAStatements.S_mo_352727

namespace OMA.Helper
open OMA.S_mo_352727 Set Module MvPolynomial
open scoped Matrix InnerProductSpace

lemma polyKey {k l : ℕ} (p : MvPolynomial (Fin k × Fin l) ℂ) (A : Matrix (Fin l) (Fin k) ℂ) :
    eval (fun ij => (-Aᴴ) ij.1 ij.2) p = star (eval (fun ij => A ij.1 ij.2)
      (bind₁ (fun ij : Fin k × Fin l => -X (ij.2, ij.1)) (map (starRingEnd ℂ) p))) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp => simp at hp ⊢; simp [hp]

lemma orth {n k l : ℕ} (e : Fin k ⊕ Fin l ≃ Fin n) (A : Matrix (Fin l) (Fin k) ℂ)
    (x : Fin k → ℂ) (z : Fin l → ℂ) :
    ⟪graphMap e A x, graphMap ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) z⟫_ℂ = 0 := by
  simp only [graphMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Function.comp_apply]
  rw [← Equiv.sum_comp e]
  simp only [Equiv.symm_apply_apply, Equiv.symm_trans_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Equiv.sumComm_symm, Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul, map_sum]
  rw [Finset.sum_comm]
  rw [neg_add_eq_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma perpChart {n k l : ℕ} (h : k + l = n) (e : Fin k ⊕ Fin l ≃ Fin n)
    (A : Matrix (Fin l) (Fin k) ℂ) :
    perp h (graphChart e A) = graphChart ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ) := by
  apply Subtype.ext
  symm
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨z, rfl⟩
    show _ ∈ (graphMap e A).rangeᗮ
    rw [Submodule.mem_orthogonal]
    rintro _ ⟨x, rfl⟩
    exact orth e A x z
  · exact (graphChart ((Equiv.sumComm (Fin l) (Fin k)).trans e) (-Aᴴ)).2.trans
      (perp h (graphChart e A)).2.symm

lemma pre {n k l : ℕ} (h : k + l = n) (Z : Set (Grass n l)) (hZ : chartClosed (l := k) Z) :
    chartClosed (l := l) (perp h ⁻¹' Z) := by
  intro e
  obtain ⟨eqs, heqs⟩ := hZ ((Equiv.sumComm (Fin l) (Fin k)).trans e)
  refine ⟨(fun p => bind₁ (fun ij : Fin k × Fin l => -X (ij.2, ij.1)) (map (starRingEnd ℂ) p)) '' eqs,
    fun A => ?_⟩
  rw [Set.mem_preimage, perpChart, heqs]
  simp only [Set.forall_mem_image, polyKey, star_eq_zero]

lemma perp_perp {n k l : ℕ} (h : k + l = n) (h' : l + k = n) (V : Grass n k) :
    perp h' (perp h V) = V := by
  apply Subtype.ext
  exact Submodule.orthogonal_orthogonal V.1

end OMA.Helper

open OMA.S_mo_352727 Set in
theorem OMA.solution : type_of% @OMA.S_mo_352727.main := by
  intro n k l h U ⟨hc, hd⟩
  have h' : l + k = n := by omega
  have himg : perp h '' U = perp h' ⁻¹' U := by
    ext W; constructor
    · rintro ⟨V, hV, rfl⟩
      show perp h' (perp h V) ∈ U
      rw [OMA.Helper.perp_perp]; exact hV
    · intro hW; exact ⟨_, hW, OMA.Helper.perp_perp h' h W⟩
  refine ⟨?_, ?_⟩
  · rw [himg, ← Set.preimage_compl]; exact OMA.Helper.pre h' _ hc
  · intro Z hZ hUZ
    have hu := hd _ (OMA.Helper.pre h Z hZ) (by rintro V hV; exact hUZ ⟨V, hV, rfl⟩)
    ext W; simp only [mem_univ, iff_true]
    have : perp h' W ∈ perp h ⁻¹' Z := by rw [hu]; trivial
    simpa [OMA.Helper.perp_perp] using this
