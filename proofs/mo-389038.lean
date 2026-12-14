import OMAStatements.S_mo_389038
import Mathlib
open OMA.S_mo_389038

theorem OMA.solution : type_of% @OMA.S_mo_389038.main := by
  intro G _ _ _ _ _ N _ _ _
  let q := QuotientGroup.mk' N
  have h : chars (G ⧸ N) ≤ (chars G).comap (pull q) := by
    apply Subring.closure_le.mpr
    rintro f ⟨n, ρ, hc, rfl⟩
    apply Subring.subset_closure
    exact ⟨n, ρ.comp q, hc.comp continuous_quotient_mk', rfl⟩
  let i := ((pull q).comp (chars (G ⧸ N)).subtype).codRestrict (chars G) (fun f => h f.property)
  refine ⟨i, ?_, fun _ => rfl⟩
  intro f g he
  apply Subtype.ext
  funext x
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective N x
  exact congrArg (fun z : chars G => z.val a) he
