import OMAStatements.S_mo_212004
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_212004.main := by
  intro X A _ _ _ _ r s t he hr hs ht
  let q := Quotient.mk r
  refine ⟨Quotient r, _, q, continuous_quot_mk, ?_, Quotient.mk_surjective, ?_⟩
  · intro U hU
    apply isOpen_coinduced.mpr
    change IsOpen (q ⁻¹' (q '' U))
    have eqn : q ⁻¹' (q '' U) = t '' (s ⁻¹' U) := by
      ext y
      constructor
      · rintro ⟨x,hx,hxy⟩
        obtain ⟨a,rfl,hb⟩ := (hr x y).mp (Quotient.exact hxy)
        exact ⟨a,hx,hb⟩
      · rintro ⟨a,ha,rfl⟩
        exact ⟨s a,ha,Quotient.sound ((hr _ _).mpr ⟨a,rfl,rfl⟩)⟩
    rw [eqn]
    exact ht _ (hU.preimage (continuous_fst.comp he.continuous))
  · let f : A → {p : X × X // q p.1 = q p.2} := fun a => ⟨(s a,t a),Quotient.sound ((hr _ _).mpr ⟨a,rfl,rfl⟩)⟩
    have hf : Topology.IsEmbedding f := (Topology.IsEmbedding.of_comp_iff .subtypeVal).mp he
    have hsur : Function.Surjective f := by
      rintro ⟨⟨x,y⟩,h⟩
      obtain ⟨a,ha,hb⟩ := (hr x y).mp (Quotient.exact h)
      exact ⟨a,Subtype.ext (Prod.ext ha hb)⟩
    exact ⟨hf.toHomeomorphOfSurjective hsur,fun _ => rfl⟩
