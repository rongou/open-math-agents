import OMAStatements.S_mo_356907

open OMA.S_mo_356907

namespace OMA.P_mo_356907

lemma retract (S : A1Site) (F : NisRepresentable S) (X : S.Obj) (x : F.sec X) :
    F.pull (S.zeroSec X) (F.pull (S.pr X) x) = x := by
  rw [← F.pull_comp, S.pr_zeroSec, F.pull_id]

lemma charLocal (S : A1Site) (F : NisRepresentable S) :
    IsA1Local F ↔ ∀ X (y : F.sec (S.A1 X)), F.pull (S.pr X) (F.pull (S.zeroSec X) y) = y := by
  constructor
  · intro h X y
    obtain ⟨x, rfl⟩ := (h X).2 y
    rw [retract]
  · intro h X
    constructor
    · intro x y e
      have q := congrArg (F.pull (S.zeroSec X)) e
      simpa only [retract] using q
    · intro y
      exact ⟨F.pull (S.zeroSec X) y, h X y⟩

lemma gen (S : A1Site) (F : NisRepresentable S) (h : IsA1Local F)
    {X Y : S.Obj} (f : S.Hom X Y) (hf : A1GenEquiv S f) :
    IsBijective (F.pull f) := by
  induction hf with
  | id X =>
    constructor
    · intro x y e
      simpa only [F.pull_id] using e
    · intro y
      exact ⟨y, F.pull_id y⟩
  | pr X => exact h X
  | zeroSec X =>
    constructor
    · intro x y e
      have q := congrArg (F.pull (S.pr X)) e
      simpa only [(charLocal S F).mp h X] using q
    · intro y
      exact ⟨F.pull (S.pr X) y, retract S F X y⟩
  | comp hf hg ihf ihg =>
    constructor
    · intro x y e
      simp only [F.pull_comp] at e
      exact ihg.1 x y (ihf.1 _ _ e)
    · intro y
      obtain ⟨x, hx⟩ := ihf.2 y
      obtain ⟨z, hz⟩ := ihg.2 x
      exact ⟨z, by rw [F.pull_comp, hz, hx]⟩

lemma allLocal (S : A1Site) (A : Type) (a0 : A) (C : ConstantSheafCohomology S A a0)
    (hp : Pi0A1Invariant C) (hv : SmoothWeightZeroVanishing C) :
    ∀ n, IsA1Local (C.H n) := by
  intro n
  apply (charLocal S (C.H n)).2
  intro X y
  cases n with
  | zero =>
    apply (C.h0_iso (S.A1 X)).injective
    funext c
    rw [C.h0_nat, C.h0_nat]
    have e : C.pi0Map (S.zeroSec X) (C.pi0Map (S.pr X) c) = c := by
      apply (hp X).1
      rw [← C.pi0Map_comp, S.pr_zeroSec, C.pi0Map_id]
    rw [e]
  | succ n =>
    exact (hv n (S.A1 X) _).trans (hv n (S.A1 X) y).symm

def site : A1Site where
  Obj := Unit
  Hom _ _ := Nat → Nat
  id _ := fun x => x
  comp f g := fun x => g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl
  A1 _ := ()
  pr _ := Nat.pred
  zeroSec _ := Nat.succ
  pr_zeroSec _ := rfl

def constF (T : Type) (t : T) : NisRepresentable site where
  sec _ := T
  base _ := t
  pull _ x := x
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_base _ := rfl

lemma constLocal (T : Type) (t : T) : IsA1Local (constF T t) :=
  fun _ => ⟨fun _ _ e => e, fun y => ⟨y, rfl⟩⟩

def cohorts (Htail : Nat → NisRepresentable site) :
    ConstantSheafCohomology site Int 0 where
  H
    | 0 => constF (Unit → Int) (fun _ => 0)
    | n + 1 => Htail n
  pi0 _ := Unit
  pi0Map _ x := x
  pi0Map_id _ := rfl
  pi0Map_comp _ _ _ := rfl
  h0_iso _ := Equiv.refl _
  h0_nat _ _ _ := rfl
  h0_base _ _ := rfl

def smoothC : ConstantSheafCohomology site Int 0 :=
  cohorts (fun _ => constF Unit ())

def singularC : ConstantSheafCohomology site Int 0 :=
  cohorts (fun _ => constF (Unit → Int) (fun _ => 0))

def badF : NisRepresentable site where
  sec _ := Nat → Bool
  base _ := fun _ => false
  pull f s := fun x => s (f x)
  pull_id _ := rfl
  pull_comp _ _ _ := rfl
  pull_base _ := rfl

end OMA.P_mo_356907

open OMA.P_mo_356907

theorem OMA.solution : type_of% @OMA.S_mo_356907.main := by
  refine ⟨charLocal, @gen, allLocal, ?_, ?_, ?_⟩
  · have hpi : Pi0A1Invariant smoothC := fun _ => ⟨fun _ _ e => e, fun y => ⟨y, rfl⟩⟩
    have hv : SmoothWeightZeroVanishing smoothC := fun _ _ x => by cases x; rfl
    refine ⟨site, smoothC, hpi, hv, allLocal site Int 0 smoothC hpi hv, (), fun _ => 1, ?_⟩
    intro e
    have q := congrFun e ()
    change (1 : Int) = 0 at q
    cases q
  · have hnon : ∃ X, ∃ x : (singularC.H 1).sec X, x ≠ (singularC.H 1).base X := by
      refine ⟨(), fun _ => 1, ?_⟩
      intro e
      have q := congrFun e ()
      change (1 : Int) = 0 at q
      cases q
    refine ⟨site, singularC, (fun n => by cases n <;> exact constLocal _ _), ?_, hnon⟩
    intro h
    obtain ⟨X, x, hx⟩ := hnon
    exact hx (h 0 X x)
  · refine ⟨site, badF, ?_⟩
    intro h
    have q := (charLocal site badF).mp h () (fun n => n == 0)
    have e := congrFun q 0
    change false = true at e
    cases e
