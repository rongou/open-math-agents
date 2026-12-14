import OMAStatements.S_mo_171438

open OMA.S_mo_171438

namespace OMA.P_mo_171438

theorem roundFunctor {M : MonoidStruct} {C : SmallCat}
    (F : CatFunctor (deloopingCat M) C) :
    flowToFunctor (functorToFlow F) = F := by
  cases F
  rfl

theorem roundNat {M : MonoidStruct} {C : SmallCat}
    {F G : CatFunctor (deloopingCat M) C} (α : NatTrans F G) :
    HEq (flowHomToNatTrans (natTransToFlowHom α)) α := by
  cases F
  cases G
  cases α
  rfl

theorem flow_unique (A : Type) (step : A → A)
    (X : MonoidFlow natAddMonoid setCat)
    (h : X.obj = A) (hs : HEq (X.act (1 : Nat)) step) :
    X = iterFlow A step := by
  cases X with
  | mk obj act act_one act_mul =>
    change obj = A at h
    subst A
    have hg : act (1 : Nat) = step := eq_of_heq hs
    have ha : act = (iterFlow obj step).act := by
      funext n
      induction n with
      | zero => exact act_one
      | succ n ih =>
        have hmul := act_mul n (1 : Nat)
        change act (n + 1) = setCat.comp (act n) (act (1 : Nat)) at hmul
        rw [hmul, hg, ih]
        rfl
    cases ha
    rfl

theorem not_commutes (n : Nat) :
    setCat.comp (boolNotFlow.act n) not =
      setCat.comp not (boolNotFlow.act n) := by
  funext x
  change not (boolNotFlow.act n x) = boolNotFlow.act n (not x)
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg not ih

end OMA.P_mo_171438

open OMA.P_mo_171438

theorem OMA.solution : type_of% @OMA.S_mo_171438.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M C
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro X
      cases X
      rfl
    · exact roundFunctor
    · intros
      rfl
    · intros
      rfl
    · intro X Y φ
      cases φ
      rfl
    · intros
      apply roundNat
  · intro A step
    exact ⟨rfl, flow_unique A step⟩
  · exact ⟨⟨not, not_commutes⟩, rfl⟩
  · rintro ⟨φ, hφ⟩
    have h := φ.equivariant (1 : Nat)
    rw [hφ] at h
    have hh := congrFun h false
    change false = true at hh
    contradiction
