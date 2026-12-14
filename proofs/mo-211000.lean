import OMAStatements.S_mo_211000
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_211000.main := by
  intro G _ _
  refine ⟨fun h χ => MonoidHom.ext fun x => ?_, fun h => eq_top_iff.2 fun g _ => ?_⟩
  · exact Abelianization.commutator_subset_ker χ (h ▸ Subgroup.mem_top x)
  · by_contra hg
    have : NeZero ((Monoid.exponent (Abelianization G) : ℕ) : ℂ) :=
      ⟨Nat.cast_ne_zero.2 Monoid.exponent_ne_zero_of_finite⟩
    obtain ⟨φ, hφ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Abelianization G) ℂ
      (a := Abelianization.of g) (by rwa [ne_eq, ← MonoidHom.mem_ker, Abelianization.ker_of])
    exact hφ (DFunLike.congr_fun (h (φ.comp Abelianization.of)) g)
