import OMAStatements.S_mo_226289
import Mathlib

namespace OMA.W251

/-- evaluation of an elementary symmetric polynomial -/
theorem eval₂_esymm {n : ℕ} (φ : Polynomial ℂ →+* ℂ) (b : Fin n → ℂ) (k : ℕ) :
    MvPolynomial.eval₂ φ b (MvPolynomial.esymm (Fin n) (Polynomial ℂ) k) =
      ∑ t ∈ Finset.univ.powersetCard k, ∏ i ∈ t, b i := by
  simp [MvPolynomial.esymm, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_prod]

theorem compl_eval {n : ℕ} (x : Fin (n + 1) → ℂ) (σ : Equiv.Perm (Fin (n + 1))) (k : Fin n) :
    Polynomial.eval (x (σ 0)) (OMA.S_mo_226289.complementCoeffs x k) =
      ∑ t ∈ (Finset.univ : Finset (Fin n)).powersetCard (k.val + 1), ∏ i ∈ t, x (σ i.succ) := by
  set a := x (σ 0)
  set φ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom a
  have hmon : (Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℂ)).Monic :=
    Polynomial.monic_X_add_C _
  have hF : (∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i)))).map φ =
      (Polynomial.X + Polynomial.C a) *
        ∏ i : Fin n, (Polynomial.X + Polynomial.C (x (σ i.succ))) := by
    rw [Polynomial.map_prod]
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]
    rw [← Equiv.prod_comp σ, Fin.prod_univ_succ]
    simp [φ, a]
  have hD : (Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℂ)).map φ =
      Polynomial.X + Polynomial.C a := by
    simp [φ]
  show Polynomial.eval a (((∏ i : Fin (n + 1), (Polynomial.X + Polynomial.C (Polynomial.C (x i))))
      /ₘ (Polynomial.X + Polynomial.C (Polynomial.X : Polynomial ℂ))).coeff (n - (k.val + 1))) = _
  rw [← Polynomial.coe_evalRingHom, ← Polynomial.coeff_map, Polynomial.map_divByMonic _ hmon, hF, hD,
    Polynomial.mul_divByMonic_cancel_left _ (Polynomial.monic_X_add_C a),
    Finset.prod_X_add_C_coeff _ _ (by simp)]
  congr 1
  simp only [Finset.card_univ, Fintype.card_fin]
  have := k.isLt
  congr 1
  omega

end OMA.W251

theorem OMA.solution : type_of% @OMA.S_mo_226289.main := by
  intro n p hp
  obtain ⟨q, hq⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (Polynomial ℂ)
    (n := n) (by simp) ⟨p, hp⟩
  have hq' : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) (Polynomial ℂ) (i + 1)) q
      = p := by
    rw [← MvPolynomial.esymmAlgHom_apply, hq]
  refine ⟨q, fun x => ?_⟩
  set g := MvPolynomial.eval (OMA.S_mo_226289.complementCoeffs x) q with hg
  have key : ∀ σ : Equiv.Perm (Fin (n + 1)),
      Polynomial.eval (x (σ 0))
        (MvPolynomial.aeval (fun i : Fin n => Polynomial.C (x (σ i.succ))) p) =
      Polynomial.eval (x (σ 0)) g := by
    intro σ
    set φ : Polynomial ℂ →+* ℂ := Polynomial.evalRingHom (x (σ 0)) with hφ
    have e1 : ∀ r, Polynomial.eval (x (σ 0)) r = φ r := fun r => rfl
    rw [e1, e1, ← hq']
    have hb : ∀ k : Fin n, MvPolynomial.eval₂Hom φ (fun i : Fin n => x (σ i.succ))
        (MvPolynomial.esymm (Fin n) (Polynomial ℂ) (k + 1)) = φ (OMA.S_mo_226289.complementCoeffs x k) := by
      intro k
      rw [MvPolynomial.coe_eval₂Hom, OMA.W251.eval₂_esymm, ← e1, OMA.W251.compl_eval x σ k]
    have hR : φ g = MvPolynomial.eval₂ φ (φ ∘ OMA.S_mo_226289.complementCoeffs x) q := by
      have := MvPolynomial.eval₂_comp_left φ (RingHom.id _) (OMA.S_mo_226289.complementCoeffs x) q
      rw [RingHom.comp_id] at this
      exact this
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def,
      Algebra.algebraMap_self, RingHom.comp_id]
    have hfun : (⇑φ ∘ fun i : Fin n => Polynomial.C (x (σ i.succ))) = fun i => x (σ i.succ) := by
      funext i; simp [φ]
    rw [hfun, ← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_comp_left, MvPolynomial.algebraMap_eq, MvPolynomial.eval₂Hom_comp_C,
      hR]
    congr 1
    funext k
    exact hb k
  simp_rw [key]
  clear_value g
  constructor
  · intro h
    apply Finset.prod_dvd_of_coprime
    · intro z _ w _ hzw
      exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 hzw).isUnit
    · intro z hz
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      rw [Polynomial.dvd_iff_isRoot]
      have := h (Equiv.swap 0 j)
      simpa using this
  · intro h σ
    have : Polynomial.X - Polynomial.C (x (σ 0)) ∣ g :=
      dvd_trans (Finset.dvd_prod_of_mem (fun z : ℂ => Polynomial.X - Polynomial.C z)
        (Finset.mem_image_of_mem x (Finset.mem_univ (σ 0)))) h
    exact Polynomial.dvd_iff_isRoot.1 this
