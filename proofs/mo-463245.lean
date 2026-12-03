import OMAStatements.S_mo_463245
import Mathlib
open OMA.S_mo_463245
private theorem descent {X B C : Type*} [TopologicalSpace X] [TopologicalSpace B] [TopologicalSpace C] {p : X → B} {q : X → C} (hp : Topology.IsQuotientMap p) (hq : Topology.IsQuotientMap q) (r : ∀ x y, p x = p y ↔ q x = q y) : ∃ k : B ≃ₜ C, ∀ x, k (p x) = q x := by
  let f := q ∘ Function.surjInv hp.surjective
  let j := p ∘ Function.surjInv hq.surjective
  have F (x) : f (p x) = q x := (r _ _).mp (Function.rightInverse_surjInv hp.surjective _)
  have J (x) : j (q x) = p x := (r _ _).mpr (Function.rightInverse_surjInv hq.surjective _)
  refine ⟨{ toFun := f, invFun := j, left_inv := ?_, right_inv := ?_, continuous_toFun := ?_, continuous_invFun := ?_ },F⟩
  · intro b; obtain ⟨x,rfl⟩ := hp.surjective b; rw [F,J]
  · intro c; obtain ⟨x,rfl⟩ := hq.surjective c; rw [J,F]
  · apply hp.continuous_iff.mpr; simpa only [show f ∘ p = q from funext F] using hq.continuous
  · apply hq.continuous_iff.mpr; simpa only [show j ∘ q = p from funext J] using hp.continuous
theorem OMA.solution : type_of% @OMA.S_mo_463245.main := by
  intro G E _ _ _ _
  constructor
  · intro a
    constructor
    · rintro ⟨P,rfl⟩
      letI := P.top
      let q := Quotient.mk (Orb P.act)
      have hq : Topology.IsQuotientMap q := isQuotientMap_quot_mk
      have r : ∀ x y, P.p x = P.p y ↔ q x = q y := fun x y => (P.fibers x y).trans Quotient.eq.symm
      obtain ⟨k,H⟩ := descent P.quot hq r
      intro b
      obtain ⟨U,hu,hb,h,h1,h2⟩ := P.charts (k.symm b)
      let V := k.symm ⁻¹' U
      have e : q ⁻¹' V = P.p ⁻¹' U := by ext x; change k.symm (q x) ∈ U ↔ _; rw [← H x]; simp
      let l : U ≃ₜ V := k.subtype (fun x => by simp [V])
      let t := Homeomorph.setCongr e
      refine ⟨V,k.symm.continuous.isOpen_preimage _ hu,hb,t.trans (h.trans (l.prodCongr (Homeomorph.refl G))),?_,?_⟩
      · intro x
        change k ((h (t x)).1 : P.B) = q x
        rw [h1]; exact H _
      · intro g x hx
        exact h2 g (t x) ((t ⟨_,hx⟩).property)
    · intro hc
      exact ⟨⟨a,Base a,inferInstance,Quotient.mk _,isQuotientMap_quot_mk,fun _ _ => Quotient.eq,hc⟩,rfl⟩
  · intro P Q h
    letI := P.top
    letI := Q.top
    refine ⟨fun hc => ⟨hc,?_⟩,And.left⟩
    have r : ∀ x y, P.p x = P.p y ↔ (Q.p ∘ h) x = (Q.p ∘ h) y := by
      intro x y
      rw [P.fibers,Function.comp_apply,Function.comp_apply,Q.fibers]
      constructor
      · rintro ⟨g,hg⟩
        exact ⟨g,(hc g y).symm.trans (congrArg h hg)⟩
      · rintro ⟨g,hg⟩
        exact ⟨g,h.injective ((hc g y).trans hg)⟩
    exact descent P.quot (Q.quot.comp h.isQuotientMap) r
