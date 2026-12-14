import OMAStatements.S_mo_509903
import Mathlib
open OMA.S_mo_509903 Submodule

theorem OMA.solution : type_of% @OMA.S_mo_509903.main := by
  intro K V W _ _ _ _ _ F G _ _ _ d c
  classical
  let e (f : {f : V →ₗ[K] W // ∀ n, ∃ i, F i ≤ (G n).comap f}) : Data F G d :=
    ⟨fun n => (G n).mkQ.comp f.val, fun n x => rfl, by
      intro n
      obtain ⟨i,p⟩ := f.property n
      let g := (G n).mkQ.comp f.val
      have h : F i ≤ LinearMap.ker g := by
        intro x hx
        change (G n).mkQ (f.val x) = 0
        exact (Quotient.mk_eq_zero _).mpr (p hx)
      exact ⟨i,(F i).liftQ g h, by ext; rfl⟩⟩
  have s {x y : W} (h : ∀ n, (G n).mkQ x = (G n).mkQ y) : x = y := c.injective (Subtype.ext (funext h))
  refine ⟨Equiv.ofBijective e ⟨?_, ?_⟩, fun _ _ _ => rfl⟩
  · intro a b hab
    apply Subtype.ext
    ext x
    exact s (fun n => congrArg (fun z => z.val n x) hab)
  · intro a
    let t (x) : Tower G d := ⟨fun n => a.val n x, fun n => a.property.1 n x⟩
    let f (x) := (c.surjective (t x)).choose
    have l (x) (n) : (G n).mkQ (f x) = a.val n x := congrArg (fun z => z.val n) (c.surjective (t x)).choose_spec
    let g : V →ₗ[K] W := { toFun := f, map_add' := fun x y => s (fun n => by rw [map_add, l, l, l, map_add]), map_smul' := fun c x => s (fun n => by simp only [map_smul, l, RingHom.id_apply]) }
    have m : ∀ n, ∃ i, F i ≤ (G n).comap g := by
      intro n
      obtain ⟨i,b,hb⟩ := a.property.2 n
      refine ⟨i, fun x hx => ?_⟩
      change f x ∈ G n
      apply (Quotient.mk_eq_zero _).mp
      change (G n).mkQ (f x) = 0
      rw [l,hb,LinearMap.comp_apply]
      have o : (F i).mkQ x = 0 := (Quotient.mk_eq_zero _).mpr hx
      rw [o,map_zero]
    refine ⟨⟨g,m⟩, Subtype.ext ?_⟩
    funext n
    ext x
    exact l x n
