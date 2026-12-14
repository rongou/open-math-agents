import OMAStatements.S_mo_423423

namespace OMA.P_mo_423423

open OMA.S_mo_423423

/-! ### Auxiliary power-series and finite-sum identities -/

private theorem sumFin_zero :
    ∀ (n : Nat) (h : Fin n → Int), (∀ i, h i = 0) → sumFin n h = 0
  | 0, _, _ => rfl
  | n + 1, h, hh => by
    dsimp [sumFin]
    rw [hh 0, sumFin_zero n _ (fun i => hh ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.add_zero]

private theorem sumFin_neg :
    ∀ (n : Nat) (h : Fin n → Int), sumFin n (fun i => -h i) = -sumFin n h
  | 0, _ => rfl
  | n + 1, h => by
    dsimp [sumFin]
    rw [sumFin_neg n (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.neg_add]

private theorem sumFin_snoc :
    ∀ (k : Nat) (h : Fin (k + 1) → Int),
      sumFin (k + 1) h =
        sumFin k (fun i => h ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) + h ⟨k, Nat.lt_succ_self k⟩
  | 0, h => by
    dsimp [sumFin]
    rw [Int.add_zero, Int.zero_add]
  | k + 1, h => by
    change h 0 + sumFin (k + 1) (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) =
      (h 0 + sumFin k (fun i => h ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt i.isLt)⟩)) +
        h ⟨k + 1, Nat.lt_succ_self (k + 1)⟩
    rw [sumFin_snoc k (fun i => h ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), Int.add_assoc]

private theorem sumFin_congr :
    ∀ (n : Nat) (f g : Fin n → Int), (∀ i, f i = g i) → sumFin n f = sumFin n g
  | 0, _, _, _ => rfl
  | n + 1, f, g, hfg => by
    dsimp [sumFin]
    rw [hfg 0, sumFin_congr n _ _ (fun i => hfg ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)]

private theorem series_shift_mul (f g : Series) :
    Series.shift (Series.mul f g) =
      Series.add (Series.smul (g 0) (Series.shift f)) (Series.mul f (Series.shift g)) := by
  funext n
  dsimp [Series.shift, Series.mul, Series.add, Series.smul]
  rw [sumFin_snoc (n + 1) (fun i => f i.val * g (n + 1 - i.val))]
  have hlast : f (n + 1) * g (n + 1 - (n + 1)) = g 0 * f (n + 1) := by
    have h0 : n + 1 - (n + 1) = 0 := Nat.sub_self (n + 1)
    rw [h0, Int.mul_comm]
  have hhead :
      sumFin (n + 1) (fun i => f i.val * g (n + 1 - i.val)) =
        sumFin (n + 1) (fun i => f i.val * g (n - i.val + 1)) := by
    apply sumFin_congr
    intro i
    have hi : n + 1 - i.val = n - i.val + 1 := by omega
    rw [hi]
  rw [hlast, hhead, Int.add_comm]

private theorem series_mul_neg_right (f g : Series) :
    Series.mul f (Series.neg g) = Series.neg (Series.mul f g) := by
  funext n
  dsimp [Series.mul, Series.neg]
  have hfun : (fun i : Fin (n + 1) => f i.val * -g (n - i.val)) =
      (fun i : Fin (n + 1) => -(f i.val * g (n - i.val))) := by
    funext i
    exact Int.mul_neg (f i.val) (g (n - i.val))
  rw [hfun, sumFin_neg]

private theorem series_cons_shift (f : Series) :
    Series.cons (f 0) (Series.shift f) = f := by
  funext n
  cases n with
  | zero => rfl
  | succ k => rfl

private theorem series_neg_neg (f : Series) :
    Series.neg (Series.neg f) = f := by
  funext n
  dsimp [Series.neg]
  exact Int.neg_neg (f n)

/-! ### Part 1: Nodal coordinate ring relation `x · y = 0` -/

private theorem nodal_xy_eq_zero :
    (∀ n : Nat, (NodalRing.mul NodalRing.xGen NodalRing.yGen).p n = 0) ∧
    (∀ n : Nat, (NodalRing.mul NodalRing.xGen NodalRing.yGen).q n = 0) := by
  refine ⟨fun n => ?_, fun n => ?_⟩
  · dsimp [NodalRing.mul, NodalRing.xGen, NodalRing.yGen, Series.mul]
    exact sumFin_zero (n + 1) _ (fun i => Int.mul_zero _)
  · dsimp [NodalRing.mul, NodalRing.xGen, NodalRing.yGen, Series.mul]
    exact sumFin_zero (n + 1) _ (fun i => Int.zero_mul _)

/-! ### Part 2: Local Poincaré residue differential-form identities -/

private theorem wedge_identities (x y : Int) :
    wedge2 1 0 y x = x ∧ wedge2 0 1 y x = -y := by
  unfold wedge2
  refine ⟨?_, ?_⟩
  · rw [Int.one_mul, Int.zero_mul, Int.sub_zero]
  · rw [Int.zero_mul, Int.one_mul, Int.zero_sub]

/-! ### Part 3: Poincaré residue `A`-module isomorphism `ω_X ≅ ω^Ros_X` -/

private theorem poincareRes_hom (a b : NodalRing) :
    poincareRes (NodalRing.add a b) = RosenlichtForm.add (poincareRes a) (poincareRes b) ∧
    poincareRes (NodalRing.mul a b) = RosenlichtForm.smul a (poincareRes b) := by
  refine ⟨?_, ?_⟩
  · cases a with | mk ap aq ag =>
    cases b with | mk bp bq bg =>
    dsimp [poincareRes, NodalRing.add, RosenlichtForm.add]
    congr 1
    · dsimp [Series.add]; exact Int.neg_add
    · funext n; dsimp [Series.neg, Series.shift, Series.add]; exact Int.neg_add
  · cases a with | mk ap aq ag =>
    cases b with | mk bp bq bg =>
    dsimp [poincareRes, NodalRing.mul, RosenlichtForm.smul]
    congr 1
    · dsimp [Series.mul, sumFin]; rw [Int.add_zero]
    · exact series_shift_mul ap bp
    · dsimp [Series.mul, sumFin]; rw [Int.add_zero, Int.mul_neg]
    · rw [series_shift_mul aq bq, series_mul_neg_right]
      funext n
      dsimp [Series.neg, Series.add, Series.smul]
      rw [Int.neg_add, Int.neg_mul]

private theorem poincareRes_one :
    (poincareRes NodalRing.one).res1 = 1 ∧
    (poincareRes NodalRing.one).res2 = -1 ∧
    (∀ n : Nat, (poincareRes NodalRing.one).reg1 n = 0) ∧
    (∀ n : Nat, (poincareRes NodalRing.one).reg2 n = 0) := by
  refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

private theorem poincareRes_iso :
    (∀ a : NodalRing, poincareResInv (poincareRes a) = a) ∧
    (∀ ω : RosenlichtForm, poincareRes (poincareResInv ω) = ω) := by
  refine ⟨fun a => ?_, fun ω => ?_⟩
  · cases a with | mk ap aq ag =>
    dsimp [poincareResInv, poincareRes]
    congr 1
    · exact series_cons_shift ap
    · rw [Int.neg_neg, series_neg_neg, series_cons_shift aq]
  · cases ω with | mk r1 α r2 β hsum =>
    dsimp [poincareRes, poincareResInv]
    congr 1
    · dsimp [Series.cons]; exact Int.neg_neg r2
    · funext n; dsimp [Series.neg, Series.shift, Series.cons]; exact Int.neg_neg (β n)

/-! ### Part 4: Exact residue sequence `0 → ν_* Ω^1_{X~} → ω^Ros_X → Z → 0` -/

private theorem residue_exact_sequence :
    (∀ α1 β1 α2 β2 : Series, regularForm α1 β1 = regularForm α2 β2 → α1 = α2 ∧ β1 = β2) ∧
    (∀ ω : RosenlichtForm, ω.res1 = 0 ↔ ∃ α β : Series, ω = regularForm α β) ∧
    (∀ r : Int, ∃ ω : RosenlichtForm, ω.res1 = r) ∧
    (∀ a : NodalRing, a.p 0 = 0 ↔ ∃ α β : Series, poincareRes a = regularForm α β) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α1 β1 α2 β2 h
    exact ⟨congrArg RosenlichtForm.reg1 h, congrArg RosenlichtForm.reg2 h⟩
  · intro ω
    constructor
    · intro hr1
      refine ⟨ω.reg1, ω.reg2, ?_⟩
      cases ω with | mk r1 α r2 β hsum =>
      dsimp at hr1
      have hr2 : r2 = 0 := by omega
      subst hr1
      subst hr2
      rfl
    · rintro ⟨α, β, h⟩
      rw [h]
      rfl
  · intro r
    exact ⟨⟨r, fun _ => 0, -r, fun _ => 0, by omega⟩, rfl⟩
  · intro a
    constructor
    · intro ha0
      refine ⟨Series.shift a.p, Series.neg (Series.shift a.q), ?_⟩
      cases a with | mk ap aq ag =>
      dsimp at ha0
      have hq0 : aq 0 = 0 := by omega
      dsimp [poincareRes, regularForm]
      congr 1
      rw [hq0]
      rfl
    · rintro ⟨α, β, h⟩
      exact congrArg RosenlichtForm.res1 h

end OMA.P_mo_423423

open OMA.S_mo_423423 OMA.P_mo_423423 in
theorem OMA.solution : type_of% @OMA.S_mo_423423.main :=
  ⟨nodal_xy_eq_zero,
   wedge_identities,
   poincareRes_hom,
   poincareRes_one,
   poincareRes_iso,
   residue_exact_sequence⟩
