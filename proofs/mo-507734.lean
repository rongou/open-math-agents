import OMAStatements.S_mo_507734
import Mathlib
open OMA.S_mo_507734 Coalgebra
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_507734.main := by
  intro R K _ _ _ _ _
  let u : ModuleAlgAction R R K := {
    rep := Algebra.lsmul R R K
    unit_law := by intro h; rfl
    mul_law := by intro h a b; simp [CommSemiring.comul_apply, Algebra.smul_def]; ring }
  refine ⟨u, ?_⟩
  intro H _ _ v
  have law (h : H) (a : K) : v.rep h a = counit (R := R) h • a := by
    obtain ⟨x, hx⟩ := IsLocalization.surj (nonZeroDivisors R) a
    have hn : algebraMap R K (x.2 : R) ≠ 0 := fun e => (nonZeroDivisors.ne_zero x.2.property) ((IsFractionRing.injective R K) (by simpa using e : algebraMap R K (x.2 : R) = algebraMap R K 0))
    have eqn : (x.2 : R) • a = x.1 • (1 : K) := by simpa [Algebra.smul_def, mul_comm] using hx
    have e := congrArg (v.rep h) eqn
    rw [map_smul, map_smul, v.unit_law] at e
    apply mul_left_cancel₀ hn
    simp only [Algebra.smul_def, mul_one] at e eqn ⊢
    rw [e, ← eqn]; ring
  refine ⟨Bialgebra.counitBialgHom R H, law, ?_⟩
  intro f hf
  apply BialgHom.ext
  intro h
  have e := (hf h 1).symm.trans (law h 1)
  change f h • (1 : K) = counit (R := R) h • 1 at e
  apply IsFractionRing.injective R K
  simpa [Algebra.smul_def] using e
