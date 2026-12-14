import OMAStatements.S_mo_455424

open OMA.S_mo_455424

namespace OMA.P_mo_455424

def mkF (X : Type) (act : (ℕ → ℕ) → X → X) (x0 : X) :
    (A B : Obj) → (source A → source B) → target X A → target X B
  | .unit, .unit => fun _ x => x
  | .unit, .nat => fun f _ => act (fun _ => f ()) x0
  | .nat, .unit => fun _ _ => ()
  | .nat, .nat => fun f => act f

end OMA.P_mo_455424

open OMA.P_mo_455424

theorem OMA.solution : type_of% @OMA.S_mo_455424.main := by
  intro X act
  constructor
  · rintro ⟨G, ⟨⟨hid, hcomp, hbij⟩, hGa⟩, _⟩
    subst hGa
    exact ⟨⟨G (A := .unit) (B := .nat) (fun _ => 0) ()⟩, hid .nat,
      fun f g => hcomp .nat .nat .nat f g, hbij⟩
  · rintro ⟨⟨x0⟩, hid, hcomp, hbij⟩
    have hconst : ∀ n x y, act (fun _ => n) x = act (fun _ => n) y := by
      intro n x y
      obtain ⟨z, hz⟩ := hbij.2 (x, y)
      simp only [Prod.mk.injEq] at hz
      obtain ⟨rfl, rfl⟩ := hz
      have h1 := congrFun (hcomp fstCode (fun _ => n)) z
      have h2 := congrFun (hcomp sndCode (fun _ => n)) z
      simp only [Function.comp_def] at h1 h2
      rw [← h1, ← h2]
    refine ⟨fun {A B} => mkF X act x0 A B, ⟨⟨?_, ?_, ?_⟩, rfl⟩, ?_⟩
    · intro A
      cases A <;> funext x <;> simp [mkF, hid]
    · intro A B C f g
      cases A <;> cases B <;> cases C <;> funext x
      · rfl
      · rfl
      · rfl
      · show act (fun _ => g (f ())) x0 = act g (act (fun _ => f ()) x0)
        rw [← Function.comp_apply (f := act g), ← hcomp]
        rfl
      · rfl
      · show act (fun _ => g ()) x = act (fun _ => g ()) x0
        exact hconst _ _ _
      · rfl
      · show act (g ∘ f) x = act g (act f x)
        rw [hcomp]
        rfl
    · exact hbij
    · rintro G ⟨⟨hid', hcomp', hbij'⟩, hGa⟩
      funext A B f x
      cases A <;> cases B
      · rfl
      · show G f x = act (fun _ => f ()) x0
        have h : G (A := .unit) (B := .nat) f x =
            act (fun _ => f ()) (G (A := .unit) (B := .nat) f x) := by
          have := congrFun (hcomp' .unit .nat .nat f (fun _ => f ())) x
          subst hGa
          exact this
        rw [h]
        exact hconst _ _ _
      · rfl
      · show G f x = act f x
        rw [hGa]
