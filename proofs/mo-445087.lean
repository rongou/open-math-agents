import OMAStatements.S_mo_445087
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_445087

/-- The commutative monoid structure carried by the hypotheses. -/
def acmOf {H : Type} (addH : H → H → H) (zeroH : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x) : AddCommMonoid H where
  add := addH
  zero := zeroH
  add_assoc := hassoc
  zero_add := fun x => by
    show addH zeroH x = x
    rw [hcomm, hzero]
  add_zero := hzero
  add_comm := hcomm
  nsmul := fun n x => Nat.rec zeroH (fun _ acc => addH acc x) n
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl

theorem foldl_shift_aux {H : Type} (addH : H → H → H) (zeroH : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x) :
    ∀ (l : List H) (a : H), l.foldl addH a = addH a (l.foldl addH zeroH) := by
  intro l
  induction l with
  | nil => intro a; simp [hzero]
  | cons x l ih =>
    intro a
    simp only [List.foldl_cons]
    rw [ih (addH a x), ih (addH zeroH x), hassoc, hcomm zeroH x, hzero]

theorem parity_succ_aux (n : Nat) : parityBool (n + 1) = !parityBool n := by
  unfold parityBool
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h, Nat.add_mod]

theorem parity_add_aux (m n : Nat) :
    parityBool (m + n) = xor (parityBool m) (parityBool n) := by
  unfold parityBool
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one m with h' | h' <;> simp [h, h', Nat.add_mod]

theorem lift_facts {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH) :
    (∀ (x : H) (l : List H), johnsonLift addH zeroH z (x :: l) =
        addH (addH x z) (johnsonLift addH zeroH z l)) ∧
    (∀ L₁ L₂ : List H, johnsonLift addH zeroH z (L₁ ++ L₂) =
          addH (johnsonLift addH zeroH z L₁) (johnsonLift addH zeroH z L₂)) := by
  have hz0 : ∀ x, addH zeroH x = x := fun x => by rw [hcomm, hzero]
  have hs := foldl_shift_aux addH zeroH hassoc hcomm hzero
  letI G : AddCommMonoid H := acmOf addH zeroH hassoc hcomm hzero
  have e1 : ∀ x y : H, addH x y = x + y := fun _ _ => rfl
  have I : ∀ n : Nat, (if parityBool (n + 1) then z else zeroH) =
      addH z (if parityBool n then z else zeroH) := by
    intro n
    rw [parity_succ_aux]
    cases parityBool n <;> simp [hzero, hself]
  have Iadd : ∀ m n : Nat, (if parityBool (m + n) then z else zeroH) =
      addH (if parityBool m then z else zeroH) (if parityBool n then z else zeroH) := by
    intro m n
    rw [parity_add_aux]
    cases parityBool m <;> cases parityBool n <;> simp [hzero, hself, hz0]
  refine ⟨?_, ?_⟩
  · intro x l
    unfold johnsonLift
    simp only [List.foldl_cons, List.length_cons]
    rw [hs l (addH zeroH x), hz0, I]
    simp only [e1]
    abel
  · intro L₁ L₂
    unfold johnsonLift
    rw [List.foldl_append, hs L₂, List.length_append, Iadd]
    simp only [e1]
    abel

theorem band_aux {H : Type} (addH : H → H → H) (zeroH z : H)
    (hassoc : ∀ x y z', addH (addH x y) z' = addH x (addH y z'))
    (hcomm : ∀ x y, addH x y = addH y x)
    (hzero : ∀ x, addH x zeroH = x)
    (hself : ∀ x, addH x x = zeroH) (u v t : H) (ht : addH t (addH u v) = z)
    (rest : List H) :
    johnsonLift addH zeroH z (u :: v :: rest) = johnsonLift addH zeroH z (t :: rest) := by
  obtain ⟨hcons, -⟩ := lift_facts addH zeroH z hassoc hcomm hzero hself
  rw [hcons, hcons, hcons]
  have : t = addH z (addH u v) := by rw [← ht, hassoc, hself, hzero]
  subst this
  letI G : AddCommMonoid H := acmOf addH zeroH hassoc hcomm hzero
  have e1 : ∀ x y : H, addH x y = x + y := fun _ _ => rfl
  simp only [e1]
  abel

theorem chain_aux {H : Type} (addH : H → H → H) (zeroH z : H)
    (hmove : ∀ L₁ L₂ : List H, johnsonMove addH zeroH z L₁ L₂ →
        johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂) :
    ∀ (chain : List (List H)) (L₁ L₂ : List H),
        chain.head? = some L₁ → chain.getLast? = some L₂ →
        isMoveChain addH zeroH z chain →
        johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
  intro chain
  induction chain with
  | nil => intro L₁ L₂ h; simp at h
  | cons A tl ih =>
    intro L₁ L₂ h1 h2 hc
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases tl with
    | nil =>
      simp at h2
      rw [h2]
    | cons B rest =>
      obtain ⟨hm, hc'⟩ := hc
      rw [hmove _ _ hm]
      exact ih B L₂ rfl (by simpa [List.getLast?_cons_cons] using h2) hc'

end OMA.S_mo_445087

open OMA.S_mo_445087 in
theorem OMA.solution : type_of% @OMA.S_mo_445087.main := by
  refine ⟨?_, by decide⟩
  intro H addH zeroH z hassoc hcomm hzero hself
  obtain ⟨hcons, happ⟩ := lift_facts addH zeroH z hassoc hcomm hzero hself
  have band := band_aux addH zeroH z hassoc hcomm hzero hself
  have hmove : ∀ L₁ L₂ : List H, johnsonMove addH zeroH z L₁ L₂ →
      johnsonLift addH zeroH z L₁ = johnsonLift addH zeroH z L₂ := by
    intro L₁ L₂ h
    rcases h with ⟨hl, hf⟩ | ⟨rest, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨u, v, t, rest, ht, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · unfold johnsonLift
      rw [hl, hf]
    · subst h1 h2
      rw [hcons, hself, hcomm, hzero]
    · subst h1 h2
      rw [hcons, hself, hcomm, hzero]
    · subst h1 h2
      exact band u v t ht rest
    · subst h1 h2
      exact (band u v t ht rest).symm
  refine ⟨?_, hmove, chain_aux addH zeroH z hmove, happ, ?_, ?_⟩
  · intro u v t ht
    apply band u v t _ []
    rw [ht, hassoc, hcomm, hassoc, hself, hzero]
  · intro ξ hξ hξ0 hξz
    refine ⟨?_, ?_⟩
    · intro L₁ L₂
      unfold spinQuad
      rw [happ, hξ]
    · intro L₁ L₂ L₃ k h
      unfold spinQuad
      rw [h, hξ, hξ]
      cases parityBool k <;> simp [hξ0, hξz]
  · intro ξ₁ ξ₂ _ _ h1 h2
    refine ⟨?_, fun L => rfl⟩
    rw [h1, h2]
    rfl
