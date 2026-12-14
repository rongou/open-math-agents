import OMAStatements.S_mo_284899

open OMA.S_mo_284899

namespace OMA.P_mo_284899

theorem iterSet (M : NFUModel) (x : M.U) (hx : M.isSet x) (n : Nat) :
    M.isSet (iterP M n x) := by
  induction n with
  | zero => exact hx
  | succ n ih => exact M.pow_isSet _ ih

theorem monot (M : NFUModel) (x : M.U) (hx : M.isSet x)
    (hc : Subset M (M.pow x) x) (n : Nat) :
    Subset M (iterP M (n+1) x) (iterP M n x) := by
  induction n with
  | zero => exact hc
  | succ n ih =>
    intro y hy
    have h := (M.pow_mem _ (iterSet M x hx (n+1)) y).mp hy
    exact (M.pow_mem _ (iterSet M x hx n) y).mpr
      ⟨h.1, fun z hz => ih z (h.2 z hz)⟩

theorem pureIff (M : NFUModel) (y : M.U) :
    IsPure M y ↔ M.isSet y ∧ ∀ z, M.mem z y → IsPure M z := by
  constructor
  · intro h
    refine ⟨((M.pow_mem _ M.V_isSet y).mp (h 1)).1, ?_⟩
    intro z hz n
    exact ((M.pow_mem _ (iterSet M M.V M.V_isSet n) y).mp (h (n+1))).2 z hz
  · rintro ⟨hy, hs⟩ n
    cases n with
    | zero => exact M.V_mem y
    | succ n =>
      exact (M.pow_mem _ (iterSet M M.V M.V_isSet n) y).mpr
        ⟨hy, fun z hz => hs z hz n⟩

theorem coind (M : NFUModel) (Q : M.U → Prop)
    (hq : ∀ y, Q y → M.isSet y ∧ ∀ z, M.mem z y → Q z) :
    ∀ y, Q y → IsPure M y := by
  have aux : ∀ n y, Q y → M.mem y (iterP M n M.V) := by
    intro n
    induction n with
    | zero => exact fun y _ => M.V_mem y
    | succ n ih =>
      intro y hy
      exact (M.pow_mem _ (iterSet M M.V M.V_isSet n) y).mpr
        ⟨(hq y hy).1, fun z hz => ih z ((hq y hy).2 z hz)⟩
  exact fun y hy n => aux n y hy

theorem pureIter (k n : Nat) :
    iterP pureInterModel n (.level k) = .level (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => change pureChainPow (iterP pureInterModel n (.level k)) = _; rw [ih]; rfl

theorem topIter (n : Nat) :
    iterP pureInterModel n .pureTop = .pureTop := by
  induction n with
  | zero => rfl
  | succ n ih => change pureChainPow (iterP pureInterModel n .pureTop) = _; rw [ih]; rfl

theorem noIter (k n : Nat) :
    iterP noIterInterModel n (some k) = some (k+n) := by
  induction n with
  | zero => rfl
  | succ n ih => change noIterPow (iterP noIterInterModel n (some k)) = _; rw [ih]; rfl

end OMA.P_mo_284899

open OMA.P_mo_284899

theorem OMA.solution : type_of% @OMA.S_mo_284899.main := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rintro n m hne ⟨ty, tx, h1, h2⟩
    unfold IterMemStratified at h1 h2
    omega
  · intro M
    exact ⟨monot M, monot M M.V M.V_isSet (fun z _ => M.V_mem z),
      pureIff M, coind M⟩
  · intro M W hw hmem
    have wp : IsPure M W := (pureIff M W).mpr ⟨hw, fun z hz => (hmem z).mp hz⟩
    have ww := (hmem W).mpr wp
    have eq : M.pow W = W := M.ext _ _ (M.pow_isSet W hw) hw (fun y => by
      rw [M.pow_mem W hw y, hmem y, pureIff M y]
      exact and_congr_right fun _ => forall_congr' fun z => imp_congr_right fun _ => hmem z)
    have ps (a : {y : M.U // M.mem y W}) := (pureIff M a.val).mp ((hmem a.val).mp a.property)
    have pp (a : {y : M.U // M.mem y W}) : M.mem (M.pow a.val) W := by
      apply (hmem _).mpr
      apply (pureIff M _).mpr
      refine ⟨M.pow_isSet _ (ps a).1, ?_⟩
      intro z hz
      have h := (M.pow_mem _ (ps a).1 z).mp hz
      exact (pureIff M z).mpr ⟨h.1, fun u hu => (ps a).2 u (h.2 u hu)⟩
    let P : PureExtModel :=
      { U := {y : M.U // M.mem y W}
        mem := fun a b => M.mem a.val b.val
        ext := fun a b h => Subtype.ext (M.ext _ _ (ps a).1 (ps b).1 (fun z => by
          constructor
          · intro hz
            exact (h ⟨z, (hmem z).mpr ((ps a).2 z hz)⟩).mp hz
          · intro hz
            exact (h ⟨z, (hmem z).mpr ((ps b).2 z hz)⟩).mpr hz))
        V := ⟨W, ww⟩
        V_mem := fun a => a.property
        pow := fun a => ⟨M.pow a.val, pp a⟩
        pow_mem := fun a b => by
          change M.mem b.val (M.pow a.val) ↔ _
          rw [M.pow_mem _ (ps a).1]
          constructor
          · exact fun h z hz => h.2 z.val hz
          · intro h
            exact ⟨(ps b).1, fun z hz => h ⟨z, (hmem z).mpr ((ps b).2 z hz)⟩ hz⟩ }
    exact ⟨ww, eq, P, Equiv.refl _, fun _ _ => Iff.rfl, rfl, fun _ => rfl⟩
  · intro n f
    refine ⟨fun x => !(f x x), fun x h => ?_⟩
    have hh := congrFun h x
    cases he : f x x <;> simp [he] at hh
  · refine ⟨⟨PureChainU.urelem, id⟩, ?_, ?_, trivial, rfl⟩
    · intro n
      change StrictSubset pureInterModel (iterP pureInterModel (n+1) (.level 0)) (iterP pureInterModel n (.level 0))
      rw [pureIter, pureIter, Nat.zero_add, Nat.zero_add]
      constructor
      · intro y hy
        cases y <;> simp_all [pureInterModel, pureChainMem] <;> omega
      · cases n with
        | zero => exact ⟨.urelem, rfl, Nat.succ_ne_zero 0⟩
        | succ n => exact ⟨.level n, Nat.le_refl _, Nat.not_succ_le_self _⟩
    · intro x hx
      refine ⟨.pureTop, trivial, fun y => ?_⟩
      cases x with
      | urelem => exact False.elim hx
      | pureTop => unfold InIterPInter; simp only [topIter]; exact ⟨fun h _ => h, fun h => h 0⟩
      | level k =>
        unfold InIterPInter
        simp only [pureIter]
        cases y with
        | urelem => exact ⟨False.elim, fun h => by have hh : k+1 = 0 := h 1; omega⟩
        | level m => exact ⟨False.elim, fun h => by have hh : k+(m+2) ≤ m+1 := h (m+2); omega⟩
        | pureTop => exact ⟨fun _ _ => trivial, fun _ => trivial⟩
  · have neg (x : noIterInterModel.U) (hx : noIterInterModel.isSet x) :
        ¬ HasIterPInter noIterInterModel x := by
      rintro ⟨w, hw, h⟩
      cases x with
      | none => exact hx
      | some k =>
        cases w with
        | none => exact hw
        | some m =>
          have hh := (h (some m)).mp (Nat.le_succ m) (m+2)
          rw [noIter] at hh
          change k+(m+2) ≤ m+1 at hh
          omega
    refine ⟨⟨none, id⟩, ?_, neg, neg _ trivial⟩
    intro n
    change StrictSubset noIterInterModel (iterP noIterInterModel (n+1) (some 0)) (iterP noIterInterModel n (some 0))
    rw [noIter, noIter, Nat.zero_add, Nat.zero_add]
    constructor
    · intro y hy
      cases y <;> simp_all [noIterInterModel, noIterMem] <;> omega
    · cases n with
      | zero => exact ⟨none, rfl, Nat.succ_ne_zero 0⟩
      | succ n => exact ⟨some n, Nat.le_refl _, Nat.not_succ_le_self _⟩
