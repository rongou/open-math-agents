import OMAStatements.S_mo_410079
import Mathlib
open OMA.S_mo_410079 Polynomial
private def vals (x : V) := Finset.univ.val.map x
private lemma ident (x : V) : ((vals x).map (fun r => X - C r)).prod = X^4 - C (E x 0)*X^3 + C (E x 1)*X^2 - C (E x 2)*X + C (E x 3) := by
  change (Finset.univ.val.map x |>.map _).prod = _
  rw [Multiset.map_map]
  change (∏ i, (X - C (x i))) = _
  rw [Fin.prod_univ_four]
  change _ = X^4 - C (x 0+x 1+x 2+x 3)*X^3 + C (x 0*x 1+x 0*x 2+x 0*x 3+x 1*x 2+x 1*x 3+x 2*x 3)*X^2 - C (x 0*x 1*x 2+x 0*x 1*x 3+x 0*x 2*x 3+x 1*x 2*x 3)*X + C (x 0*x 1*x 2*x 3)
  simp only [map_add,map_mul]; ring
private lemma sep {x y : V} (h : E x = E y) : ∃ p : Equiv.Perm (Fin 4), x ∘ p = y := by
  classical
  have eqv : vals x = vals y := by
    rw [← roots_multiset_prod_X_sub_C (vals x), ← roots_multiset_prod_X_sub_C (vals y), ident, ident, h]
  have ec (r : ℝ) : Fintype.card {i // y i = r} = Fintype.card {i // x i = r} := by
    have z := congrArg (Multiset.count r) eqv
    simpa only [vals, Multiset.count_map, Fintype.card_subtype, Finset.card, Finset.filter_val, eq_comm] using z.symm
  let e := fun r => Fintype.equivOfCardEq (ec r)
  refine ⟨Equiv.ofFiberEquiv e, funext fun i => ?_⟩
  exact (e (y i) ⟨i,rfl⟩).property
theorem OMA.solution : type_of% @OMA.S_mo_410079.main := by
  classical
  intro f hf hp K hk
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let q : K → E '' K := fun x => ⟨E x,Set.mem_image_of_mem E x.property⟩
  have ce : Continuous E := by
    apply continuous_pi
    intro i
    fin_cases i <;> change Continuous (fun x : V => _) <;> unfold E <;> simp [Matrix.cons_val] <;> fun_prop
  have cq : Continuous q := (ce.comp continuous_subtype_val).subtype_mk _
  have sq : Function.Surjective q := by
    rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩
  let g := fun z => f (sq.hasRightInverse.choose z).val
  have hg (x : K) : g (q x) = f x := by
    have hh := sq.hasRightInverse.choose_spec (q x)
    obtain ⟨p,hp'⟩ := sep (congrArg Subtype.val hh)
    exact (hp p _).symm.trans (congrArg f hp')
  refine ⟨g, ?_, fun x hx => hg ⟨x,hx⟩⟩
  apply (cq.isClosedMap.isQuotientMap cq sq).continuous_iff.mpr
  simpa only [Function.comp_def,hg] using (hf.comp continuous_subtype_val : Continuous (f ∘ Subtype.val : K → ℝ))
