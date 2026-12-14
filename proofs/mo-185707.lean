import OMAStatements.S_mo_185707
import Mathlib

/-!
Every part is a direct algebraic computation. Part 1 rewrites each `d`-expression
as `pair w (...)` and uses non-degeneracy; Part 2 expands the linear maps, all terms
involving `v0` vanish; Part 3 is componentwise on `V × R × R`; Part 4 expands the
transported product and uses `m1 ∘ m1 = 0`, `ε ∘ ε = id`, `m1 ∘ ε = -ε ∘ m1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_185707.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R V W _ _ _ pair hnd ε m1 m2 m3 d1 d2 d3 h1 h2 h3
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro H x
      apply hnd
      intro w
      have e := H w x
      rw [h1, h1] at e
      exact e
    · intro H w x
      rw [h1, h1, H, map_zero]
    · intro H x y
      apply hnd
      intro w
      have e := H w x y
      rw [h2, h2, h2, h1] at e
      rw [map_sub, map_sub]
      exact e
    · intro H w x y
      have e := congrArg (pair w) (H x y)
      rw [map_sub, map_sub, map_zero] at e
      rw [h2, h2, h2, h1]
      exact e
    · intro H x y z
      apply hnd
      intro w
      have e := H w x y z
      rw [h2, h2, h3, h3, h3, h3, h1] at e
      simp only [map_add, map_sub]
      exact e
    · intro H w x y z
      have e := congrArg (pair w) (H x y z)
      simp only [map_add, map_sub, map_zero] at e
      rw [h2, h2, h3, h3, h3, h3, h1]
      exact e
  · intro R V _ _ _ v0 α1 α2 α3 ha1 ha2 ha2' ha3 ha3' ha3''
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      simp [ha1]
    · intro x y
      simp [ha1, ha2, ha2']
    · intro x y z
      simp [ha1, ha2, ha2', ha3, ha3', ha3'']
    · intro x
      simp [ha1]
    · intro x y
      simp [ha1, ha2, ha2']
    · intro x y z
      simp [ha1, ha2, ha2', ha3, ha3', ha3'']
  · intro R V _ _ ε m1 m2 m3 hm1 hm2 hm3 εS m1S m2S m3S ι π h
    refine ⟨fun p => Prod.ext (hm1 p.1) rfl, fun p q => ⟨hm2 p.1 q.1, rfl⟩,
      fun p q r => hm3 p.1 q.1 r.1, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, ?_,
      fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
    intro p
    show (p.1 - p.1, p.2.1 - 0, p.2.2 - 0) = (m1 0 + 0, p.2.1 + 0, 0 + p.2.2)
    simp
  · intro V _ ε m1 m2 f2 _ hm1 hmε hL m2'
    refine ⟨?_, ?_, ?_⟩
    · intro x y
      show m1 (m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) =
        (m2 (m1 x) y + m1 (f2 (m1 x) y) + f2 (m1 (m1 x)) y + f2 (ε (m1 x)) (m1 y)) +
        (m2 (ε x) (m1 y) + m1 (f2 (ε x) (m1 y)) + f2 (m1 (ε x)) (m1 y) +
          f2 (ε (ε x)) (m1 (m1 y)))
      have a1 : f2 (m1 (m1 x)) y = 0 := by rw [hm1, map_zero, AddMonoidHom.zero_apply]
      have a2 : f2 (ε (ε x)) (m1 (m1 y)) = 0 := by rw [hm1, map_zero]
      have a3 : f2 (m1 (ε x)) (m1 y) = -(f2 (ε (m1 x)) (m1 y)) := by
        rw [hmε, map_neg, AddMonoidHom.neg_apply]
      have a4 : m1 (m1 (f2 x y)) = 0 := hm1 _
      rw [map_add, map_add, map_add, hL, a1, a2, a3, a4]
      abel
    · intro x y
      show (m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) - m2 x y = _
      abel
    · intro x y
      show m2 x y - (m2 x y + m1 (f2 x y) + f2 (m1 x) y + f2 (ε x) (m1 y)) = _
      rw [map_neg]
      abel
