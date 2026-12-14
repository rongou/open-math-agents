import OMAStatements.S_mo_59245

open OMA.S_mo_59245

namespace OMA.P_mo_59245
open UpperHalfPlane ModularForm

lemma lin (k : ℤ) (g : GL (Fin 2) ℝ) (hg : 0 < (Matrix.GeneralLinearGroup.det g : ℝ))
    (n : ℕ) (f : Fin n → ℍ → ℂ) (c : Fin n → ℂ) :
    sl k g (∑ i, c i • f i) = ∑ i, c i • sl k g (f i) := by
  unfold sl
  rw [SlashAction.sum_slash]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ModularForm.smul_slash]
  congr 1
  have hg' : 0 < (g : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rwa [Matrix.GeneralLinearGroup.val_det_apply] at hg
  simp [UpperHalfPlane.σ, hg']

end OMA.P_mo_59245

theorem OMA.solution : type_of% @OMA.S_mo_59245.main := by
  intro H K hHK hdet R hRK hcov k n f hf c
  have hH : ∀ h ∈ H, 0 < (Matrix.GeneralLinearGroup.det h : ℝ) := fun h hh => hdet h (hHK.le hh)
  constructor
  · intro hK r hr
    have e := hK r (hRK r hr)
    rw [OMA.P_mo_59245.lin k r (hdet r (hRK r hr))] at e
    simp only [smul_sub, Finset.sum_sub_distrib, e, sub_self]
  · intro hR g hg
    obtain ⟨h, hh, r, hr, rfl⟩ := hcov g hg
    have eH : sl k h (∑ i, c i • f i) = ∑ i, c i • f i := by
      rw [OMA.P_mo_59245.lin k h (hH h hh)]
      exact Finset.sum_congr rfl fun i _ => by rw [hf i h hh]
    have eR : sl k r (∑ i, c i • f i) = ∑ i, c i • f i := by
      rw [OMA.P_mo_59245.lin k r (hdet r (hRK r hr))]
      have := hR r hr
      simp only [smul_sub, Finset.sum_sub_distrib, sub_eq_zero] at this
      exact this
    unfold sl at eH eR ⊢
    rw [SlashAction.slash_mul, eH, eR]
