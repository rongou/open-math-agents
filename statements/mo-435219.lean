import Mathlib

/-! # Genus of polyhedron
https://mathoverflow.net/questions/435219

Use the uncontracted graph: the two sets of polygon corners are matched
by bridges. A closed cellular embedding is described by polygonal boundary
walks in this graph, each edge supporting two face sides (not necessarily
with opposite orientations). The original triangle and polygon boundaries
are included explicitly. No plane unbounded face is added.
-/
namespace OMA.S_mo_435219

abbrev T (n : ℕ) := Fin (n.choose 3) × Fin 3
abbrev P (n : ℕ) := Fin (n.choose 2) × Fin (n-2)
abbrev V (n : ℕ) := T n ⊕ P n
abbrev E (n : ℕ) := V n ⊕ T n

structure Wiring (n : ℕ) where
  wire : T n ≃ P n
  distinctP : ∀ t, Function.Injective (fun i => (wire (t,i)).1)
  distinctT : ∀ p, Function.Injective (fun j => (wire.symm (p,j)).1)

def ends {n : ℕ} (w : Wiring n) : E n → V n × V n
  | .inl (.inl (t,i)) => (.inl (t,i), .inl (t,finRotate 3 i))
  | .inl (.inr (p,j)) => (.inr (p,j), .inr (p,finRotate (n-2) j))
  | .inr c => (.inl c, .inr (w.wire c))

def joins {n : ℕ} (w : Wiring n) (e : E n) (u v : V n) : Prop :=
  ends w e = (u,v) ∨ ends w e = (v,u)

/-- D labels the dodecagons claimed in the question; X allows any proposed
additional faces. A perimeter edge already has one side used by its polygon.
At the trivalent vertices, simple face boundaries and two sides per edge
give triangular vertex links. -/
structure Embedding (n : ℕ) (D X : Type) extends Wiring n where
  connected : (SimpleGraph.fromRel (fun u v => ∃ e, joins toWiring e u v)).Connected
  size : X → ℕ
  positive : ∀ x, 0 < size x
  cornerD : D → Fin 12 → V n
  simpleD : ∀ d, Function.Injective (cornerD d)
  cornerX : ∀ x, Fin (size x) → V n
  simpleX : ∀ x, Function.Injective (cornerX x)
  side : (V n ⊕ ((D × Fin 12) ⊕ (Σ x, Fin (size x)))) ≃ E n × Fin 2
  perimeter : ∀ c, (side (.inl c)).1 = .inl c
  walkD : ∀ d i, joins toWiring (side (.inr (.inl (d,i)))).1 (cornerD d i) (cornerD d (finRotate 12 i))
  walkX : ∀ x j, joins toWiring (side (.inr (.inr ⟨x,j⟩))).1 (cornerX x j) (cornerX x (finRotate (size x) j))

noncomputable def chi (n : ℕ) (D X : Type) [Fintype D] [Fintype X] : ℤ :=
  (Fintype.card (V n) : ℤ) - Fintype.card (E n) +
    (n.choose 3 + n.choose 2 + Fintype.card D + Fintype.card X : ℕ)

theorem main : ∀ (n : ℕ), n = 6 ∨ n = 7 → ∀ (D X : Type) [Fintype D] [Fintype X],
    Nonempty (Embedding n D X) →
    (Fintype.card D = n.choose 3 ↔ IsEmpty X) ∧
    (IsEmpty X →
      (n = 6 → chi n D X = -5 ∧ ¬ ∃ g : ℕ, chi n D X = 2 - 2*(g : ℤ)) ∧
      (n = 7 → chi n D X = -14 ∧ ∀ g : ℕ, chi n D X = 2 - 2*(g : ℤ) ↔ g = 8)) := by sorry

end OMA.S_mo_435219
