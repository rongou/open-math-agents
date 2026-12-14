import Mathlib

/-! # A sufficient condition for equality on homotopy groups to imply homotopy

Source: https://mathoverflow.net/questions/446913

A sufficient condition is that the domain is an n-sphere (n ≥ 1).
Here `q` presents X as the quotient of the n-cube by its boundary.
For based maps f,g : X → Y, equality of their induced maps on π_n
already suffices. `induced` is postcomposition on based n-loop classes.
-/
namespace OMA.S_mo_446913

noncomputable def induced {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (x : X) (y : Y) (f : C(X, Y)) (hf : f x = y) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y y :=
  Quotient.map
    (fun p => ⟨f.comp p.val, by
      intro z hz
      change f (p.val z) = y
      rw [p.property z hz, hf]⟩)
    (by
      intro a b hab
      obtain ⟨H⟩ := hab
      exact ⟨H.compContinuousMap f⟩)

theorem main : ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (n : ℕ) (_hn : 1 ≤ n) (x : X) (y : Y)
    (q : C((Fin n → ↑unitInterval), X))
    (_hq : Topology.IsQuotientMap q)
    (_hb : ∀ z ∈ Cube.boundary (Fin n), q z = x)
    (_hfib : ∀ a b, q a = q b →
      a = b ∨ (a ∈ Cube.boundary (Fin n) ∧ b ∈ Cube.boundary (Fin n)))
    (f g : C(X, Y)) (hf : f x = y) (hg : g x = y),
    induced n x y f hf = induced n x y g hg → f.Homotopic g := by sorry

end OMA.S_mo_446913
