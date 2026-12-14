import OMAStatements.S_mo_469845
import Mathlib

namespace OMA.P_mo_469845
open SimpleGraph

theorem inl_of_mem {V : Type} {n : ℕ} (G : SimpleGraph V) :
    ∀ {u v : V ⊕ Fin n} (p : (G.map (Sum.inl : V → V ⊕ Fin n)).Walk u v), ¬ p.Nil →
      ∀ x ∈ p.support, x.isLeft := by
  intro u v p
  induction p with
  | nil => intro h; exact absurd Walk.Nil.nil h
  | @cons a b c h p ih =>
    intro _ x hx
    obtain ⟨a', b', -, ha, hb⟩ := (SimpleGraph.map_adj ⟨Sum.inl, Sum.inl_injective⟩ _ _ _).mp h
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [← ha]; rfl
    · rw [Walk.support_eq_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · rw [← hb]; rfl
      · have hp : ¬ p.Nil := by
          intro hn
          rw [Walk.nil_iff_support_eq.mp hn] at hx
          simp at hx
        exact ih hp x (List.mem_of_mem_tail hx)

theorem map_filterMap {V W : Type} : ∀ l : List (V ⊕ W), (∀ x ∈ l, x.isLeft) →
    (l.filterMap Sum.getLeft?).map Sum.inl = l
  | [], _ => rfl
  | x :: l, h => by
    obtain ⟨a, rfl⟩ : ∃ a, x = Sum.inl a := by
      have := h x (List.mem_cons_self ..)
      cases x with
      | inl a => exact ⟨a, rfl⟩
      | inr b => simp at this
    simp only [List.filterMap_cons, Sum.getLeft?_inl, List.map_cons]
    rw [map_filterMap l (fun y hy => h y (List.mem_cons_of_mem _ hy))]

end OMA.P_mo_469845

open SimpleGraph OMA.S_mo_469845 in
theorem OMA.solution : type_of% @OMA.S_mo_469845.main := by
  intro V _ _ G
  classical
  let S : Set (List V) := {l | l.length ≤ Fintype.card V + 1}
  haveI : Finite S := (List.finite_length_le (α := V) (Fintype.card V + 1)).to_subtype
  let K := Nat.card S
  let H := G.map (Sum.inl : V → V ⊕ Fin K)
  refine ⟨K, H, ⟨SimpleGraph.Embedding.map ⟨Sum.inl, Sum.inl_injective⟩ G⟩, ?_⟩
  have hleft : ∀ c : RootedCycles H, ∀ x ∈ c.2.1.support, x.isLeft := fun c =>
    OMA.P_mo_469845.inl_of_mem G c.2.1 c.2.2.not_nil
  have hmap : ∀ c : RootedCycles H,
      (c.2.1.support.filterMap Sum.getLeft?).map Sum.inl = c.2.1.support := fun c =>
    OMA.P_mo_469845.map_filterMap _ (hleft c)
  have hlen : ∀ c : RootedCycles H,
      (c.2.1.support.filterMap Sum.getLeft?).length ≤ Fintype.card V + 1 := by
    intro c
    set l := c.2.1.support.filterMap Sum.getLeft?
    have h1 := hmap c
    have htail : l.tail.map Sum.inl = c.2.1.support.tail := by
      rw [← h1, ← List.map_tail]
    have hnd : l.tail.Nodup := by
      have := c.2.2.support_nodup
      rw [← htail] at this
      exact this.of_map _
    have h2 := hnd.length_le_card
    rw [List.length_tail] at h2
    omega
  let f : RootedCycles H → S := fun c => ⟨c.2.1.support.filterMap Sum.getLeft?, hlen c⟩
  have hf : Function.Injective f := by
    rintro ⟨v1, w1, h1⟩ ⟨v2, w2, h2⟩ he
    have hl := congrArg (fun z : S => z.1.map (Sum.inl : V → V ⊕ Fin K)) he
    simp only [f] at hl
    rw [hmap ⟨v1, w1, h1⟩, hmap ⟨v2, w2, h2⟩] at hl
    have hv : v1 = v2 := by
      have e1 := w1.support_eq_cons
      have e2 := w2.support_eq_cons
      simp only at hl
      rw [e1, e2] at hl
      exact (List.cons.inj hl).1
    subst hv
    have : w1 = w2 := Walk.ext_support hl
    subst this
    rfl
  have h1 : Nat.card (RootedCycles H) ≤ K := Nat.card_le_card_of_injective f hf
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega
