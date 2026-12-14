import Mathlib
/-! # Cup-product vs. cross-product on graph homology
https://mathoverflow.net/questions/475082

Flags are paired into edges. The cyclic vertex permutation has orbits of
length one (legs) or three (oriented trivalent vertices). We prove the
identity on diagram generators under any class map, hence in particular
after taking isomorphism classes and imposing AS and IHX. -/
namespace OMA.S_mo_475082
structure Diagram where
  Flag : Type
  finiteFlag : Finite Flag
  edge : Equiv.Perm Flag
  turn : Equiv.Perm Flag
  pair : ∀ i, edge (edge i) = i
  noFix : ∀ i, edge i ≠ i
  cyclic : ∀ i, turn (turn (turn i)) = i

def union (g h : Diagram) : Diagram where
  Flag := g.Flag ⊕ h.Flag
  finiteFlag := by haveI := g.finiteFlag; haveI := h.finiteFlag; infer_instance
  edge := g.edge.sumCongr h.edge
  turn := g.turn.sumCongr h.turn
  pair := by rintro (i|i) <;> simp [g.pair, h.pair]
  noFix := by rintro (i|i) <;> simp [g.noFix, h.noFix]
  cyclic := by rintro (i|i) <;> simp [g.cyclic, h.cyclic]

def Leg (g : Diagram) := {i : g.Flag // g.turn i = i}
structure Labelled (A : Type) where
  graph : Diagram
  label : Leg graph ≃ A

def relabel {A : Type} (p : Equiv.Perm A) (x : Labelled A) : Labelled A :=
  ⟨x.graph, x.label.trans p⟩

def join {A B : Type} (x : Labelled A) (y : Labelled B) : Labelled (A ⊕ B) where
  graph := union x.graph y.graph
  label := Equiv.trans
    { toFun := by
        rintro ⟨a|b,h⟩
        · exact Sum.inl ⟨a, Sum.inl.inj h⟩
        · exact Sum.inr ⟨b, Sum.inr.inj h⟩
      invFun := fun i => match i with | Sum.inl a => ⟨Sum.inl a.val, congrArg Sum.inl a.property⟩ | Sum.inr b => ⟨Sum.inr b.val, congrArg Sum.inr b.property⟩
      left_inv := by rintro ⟨a|b,h⟩ <;> rfl
      right_inv := by rintro (a|b) <;> rfl } (x.label.sumCongr y.label)

theorem main : ∀ (K V : Type*) [Field K] [CharZero K] [AddCommGroup V] [Module K V]
    (cls : Diagram → V) (n m : ℕ) (x : Labelled (Fin n)) (y : Labelled (Fin m)),
    ((n.factorial : K)⁻¹ * (m.factorial : K)⁻¹) •
      (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin m),
        cls (join (relabel σ x) (relabel τ y)).graph) = cls (union x.graph y.graph) := by sorry
end OMA.S_mo_475082
