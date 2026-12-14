import OMAStatements.S_mo_371607
import Mathlib

open OMA.S_mo_371607

theorem OMA.solution : type_of% @OMA.S_mo_371607.main := by
  intro Γ _ G _ a f e sur q hq
  classical
  let R (i : ℕ) := {x : Z (a i) // Quotient.mk (rel (a i)) x = q i}
  have step (i : ℕ) (x : R i) : ∃ y : R (i+1), downZ a f e i y.1 = x.1 := by
    obtain ⟨w,hw⟩ := Quotient.exists_rep (q (i+1))
    have heq : Quotient.mk (rel (a i)) (downZ a f e i w) = Quotient.mk _ x.1 := by
      rw [x.2, ← hq i, ← hw]; rfl
    obtain ⟨b,hb⟩ := Quotient.exact heq
    obtain ⟨c,hc⟩ := sur i b
    let v : Z (a (i+1)) := ⟨fun s => c⁻¹ * w.1 s * a (i+1) s c, by
      intro s t
      dsimp only
      rw [w.2, map_mul (a (i+1))]; simp only [MulAut.mul_apply, map_mul, map_inv]; group⟩
    have hv : Quotient.mk (rel (a (i+1))) w = Quotient.mk _ v := Quotient.sound ⟨c, fun _ => rfl⟩
    refine ⟨⟨v,hv.symm.trans hw⟩, Subtype.ext (funext fun s => ?_)⟩
    change f i (c⁻¹ * w.1 s * a (i+1) s c) = x.1.1 s
    rw [map_mul,map_mul,map_inv,e,hc]; exact (hb s).symm
  let xs : ∀ i, R i := fun i => Nat.rec (motive := R) ⟨(q 0).out, Quotient.out_eq _⟩ (fun j r => (step j r).choose) i
  have hx (i : ℕ) : downZ a f e i (xs (i+1)).1 = (xs i).1 := (step i (xs i)).choose_spec
  refine ⟨fun s => ⟨fun i => (xs i).1.1 s, fun i => congrArg (fun u : Z (a i) => u.1 s) (hx i)⟩, ?_, ?_⟩
  · intro i s t; exact (xs i).1.2 s t
  · intro i; exact (xs i).2
