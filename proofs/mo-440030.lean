import OMAStatements.S_mo_440030

namespace OMA.Helper
open OMA.S_mo_440030

lemma addition_mk (L : AddSubgroup (ℂ × ℂ)) (a b : ℂ) :
    addition L ((a : ℂ ⧸ P L), (b : ℂ ⧸ Q L)) = (((a, b) : ℂ × ℂ) : (ℂ × ℂ) ⧸ L) := by
  have h : ((a, b) : ℂ × ℂ) = (a, 0) + (0, b) := by simp
  rw [h, QuotientAddGroup.mk_add]
  rfl

noncomputable def f (L : AddSubgroup (ℂ × ℂ)) : L →+ (ℂ ⧸ P L) × (ℂ ⧸ Q L) :=
  ((QuotientAddGroup.mk' (P L)).comp ((AddMonoidHom.fst ℂ ℂ).comp L.subtype)).prod
    ((QuotientAddGroup.mk' (Q L)).comp ((AddMonoidHom.snd ℂ ℂ).comp L.subtype))

lemma ker_f (L : AddSubgroup (ℂ × ℂ)) : (f L).ker = splitPeriods L := by
  ext ⟨⟨a, b⟩, h⟩
  rw [AddMonoidHom.mem_ker, splitPeriods, AddSubgroup.mem_comap]
  simp only [f, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      AddSubgroup.coe_subtype, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd, Prod.mk_eq_zero,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_prod]

lemma range_f (L : AddSubgroup (ℂ × ℂ)) : (f L).range = (addition L).ker := by
  ext ⟨u, v⟩
  induction u using QuotientAddGroup.induction_on with
  | H x =>
  induction v using QuotientAddGroup.induction_on with
  | H y =>
  constructor
  · rintro ⟨⟨⟨a, b⟩, h⟩, hf⟩
    rw [AddMonoidHom.mem_ker, ← hf]
    simp only [f, AddMonoidHom.prod_apply, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
      AddSubgroup.coe_subtype, AddMonoidHom.coe_fst, AddMonoidHom.coe_snd]
    rw [addition_mk, QuotientAddGroup.eq_zero_iff]
    exact h
  · intro h
    rw [AddMonoidHom.mem_ker, addition_mk, QuotientAddGroup.eq_zero_iff] at h
    exact ⟨⟨(x, y), h⟩, rfl⟩

noncomputable def iso (L : AddSubgroup (ℂ × ℂ)) : (addition L).ker ≃+ (L ⧸ splitPeriods L) :=
  ((QuotientAddGroup.quotientAddEquivOfEq (ker_f L)).symm.trans
    ((QuotientAddGroup.quotientKerEquivRange (f L)).trans
      (AddEquiv.addSubgroupCongr (range_f L)))).symm

end OMA.Helper

open OMA.S_mo_440030 in
theorem OMA.solution : type_of% @OMA.S_mo_440030.main := by
  intro L
  refine ⟨?_, ⟨OMA.Helper.iso L⟩, ?_⟩
  · rintro z
    induction z using QuotientAddGroup.induction_on with
    | H z =>
    exact ⟨((z.1 : ℂ ⧸ P L), (z.2 : ℂ ⧸ Q L)), OMA.Helper.addition_mk L z.1 z.2⟩
  · intro d
    rw [Nat.card_congr (OMA.Helper.iso L).toEquiv, AddSubgroup.index]
