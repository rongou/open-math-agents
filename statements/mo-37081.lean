import Mathlib

/-! # What categorical mathematical structure(s) best describe the space of "localized events" in "relational quantum mechanics"?
Source: https://mathoverflow.net/questions/37081

A report-based model of the coherence in the question, using the standard
sheaf of local sections subject to local constraints. A position indexes a
report relative to an observer and measurement (including a later observation
of an earlier apparatus); it does not index an observer-independent outcome.
A context is a collection of report positions accessible for comparison.
`rule T` is the predicate of allowed joint reports on `T`; in particular it
can impose agreement when an observer reads an earlier apparatus in a setup
where the reports should agree. It need not impose agreement in other setups.
A valid context record has to pass each comparison available in that context.
Passing to a smaller context forgets positions and cannot introduce a new
comparison. Covers for gluing must cover the positions AND witness all the
comparisons, not just cover the positions. The theorem proves both coherent
forgetting and unique gluing for such covers, without assuming any global
record exists or specifying quantum probabilities.
-/

namespace OMA.S_mo_37081
universe u v w

def Record {P : Type u} (O : P → Type v) (rule : (T : Set P) → ((p : T) → O p) → Prop)
    (U : Set P) := {r : (p : U) → O p // ∀ (T : Set P) (h : T ⊆ U),
      rule T (fun p => r ⟨p, h p.property⟩)}

def forget {P : Type u} {O : P → Type v} {rule : (T : Set P) → ((p : T) → O p) → Prop}
    {U V : Set P} (h : U ⊆ V) (r : Record O rule V) : Record O rule U :=
  ⟨fun p => r.val ⟨p, h p.property⟩, fun T k => r.property T (k.trans h)⟩

theorem main : ∀ (P : Type u) (O : P → Type v)
    (rule : (T : Set P) → ((p : T) → O p) → Prop),
    (∀ (U : Set P) (r : Record O rule U), forget (Set.Subset.rfl) r = r) ∧
    (∀ {U V W : Set P} (h : U ⊆ V) (k : V ⊆ W) (r : Record O rule W),
      forget h (forget k r) = forget (h.trans k) r) ∧
    (∀ (I : Type w) (U : Set P) (V : I → Set P) (h : ∀ i, V i ⊆ U),
      (∀ p ∈ U, ∃ i, p ∈ V i) →
      (∀ T ⊆ U, (∃ r, ¬rule T r) → ∃ i, T ⊆ V i) →
      ∀ (r : ∀ i, Record O rule (V i)),
        (∀ i j, forget (Set.inter_subset_left (s := V i) (t := V j)) (r i) =
          forget Set.inter_subset_right (r j)) →
        ∃! s : Record O rule U, ∀ i, forget (h i) s = r i) := by sorry

end OMA.S_mo_37081
