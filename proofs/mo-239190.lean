import OMAStatements.S_mo_239190
import Mathlib

open OMA.S_mo_239190 OMA.S_mo_239190.GroupoidData

private lemma criterion {X A G : Type} [Group G] [MulAction Gᵐᵒᵖ X] [MulAction Gᵐᵒᵖ A] (D : GroupoidData A X) (hP : D.Principal) : (semidirect G D).Principal ↔ ∀ g : G, g ≠ 1 → ∀ a, D.r a ≠ MulOpposite.op g • D.s a := by
  constructor
  · intro h g hg a he
    exact hg (congrArg Prod.snd (h (a,g) he))
  · rintro h ⟨a,g⟩ he
    have hg : g = 1 := by by_contra hn; exact h g hn a he
    subst g
    change D.r a = MulOpposite.op (1 : G) • D.s a at he
    simp at he
    exact Prod.ext (hP a he) rfl

 theorem OMA.solution : type_of% @OMA.S_mo_239190.main := by
  constructor
  · let G := Multiplicative ℤ
    let X := Gᵐᵒᵖ
    letI : TopologicalSpace X := ⊥
    letI : DiscreteTopology X := ⟨rfl⟩
    let D : GroupoidData X X := ⟨id,id,id,fun a _ => a,id⟩
    have hp : D.Principal := fun _ _ => rfl
    have hf : FreeAction G X := by
      intro g x h
      change MulOpposite.op g * x = x at h
      simp_all
    have hs := (criterion (G := G) D hp).2 (fun g hg a he => hg (hf g a he.symm))
    refine ⟨X,X,G,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,D,inferInstance,?_,inferInstance,inferInstance,hp,hf,?_,hs,?_⟩
    · refine ⟨?_, continuous_id, continuous_id, continuous_id, Topology.IsEmbedding.id, continuous_fst.continuousOn, Topology.IsOpenEmbedding.id.isLocalHomeomorph⟩
      dsimp [IsGroupoid,D]
      aesop
    · intro g
      exact ⟨continuous_of_discreteTopology, continuous_of_discreteTopology, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩
    · intro F _ _ x hx
      apply subset_closure
      refine ⟨hx, ?_⟩
      intro a ha hb
      subst x
      exact hs a hb.symm
  · intro X A G _ _ _ _ _ D _ _ hp _ _
    exact criterion D hp
