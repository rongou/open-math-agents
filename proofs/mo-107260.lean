import OMAStatements.S_mo_107260
import Mathlib
-- Credit: @pankajarm

namespace X199w8D

lemma scalar_val {F : Type} [Field F] (n : ℕ) (c : Fˣ) :
    (Matrix.GeneralLinearGroup.scalar (Fin n) c).1 = (c : F) • (1 : Matrix (Fin n) (Fin n) F) := by
  simp [Matrix.GeneralLinearGroup.scalar, Matrix.smul_one_eq_diagonal]

lemma scalar_inj {F : Type} [Field F] (n : ℕ) (hn : 1 ≤ n) :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin n) (R := F)) := by
  intro a b h
  have h1 := congrArg (fun g : Matrix.GeneralLinearGroup (Fin n) F => g.1 ⟨0, hn⟩ ⟨0, hn⟩) h
  simp only [scalar_val, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at h1
  exact Units.ext h1

end X199w8D

theorem OMA.solution : type_of% @OMA.S_mo_107260.main := by
  intro F _ n hn
  have hc := Matrix.GeneralLinearGroup.center_eq_range_scalar (n := Fin n) (R := F)
  refine ⟨?_, ?_⟩
  · intro A
    rw [hc, MonoidHom.mem_range]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, X199w8D.scalar_val n c⟩
    · rintro ⟨c, hc'⟩
      refine ⟨c, ?_⟩
      apply Units.ext
      rw [X199w8D.scalar_val, hc']
  · exact ⟨(MulEquiv.subgroupCongr hc).trans (MonoidHom.ofInjective (X199w8D.scalar_inj (F := F) n hn)).symm⟩
