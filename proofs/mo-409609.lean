import OMAStatements.S_mo_409609

namespace OMA.P_mo_409609

open OMA.S_mo_409609

/-! ### 1. Shift invariance of `HomZero` and `ExtRetractClosure` orthogonality -/

private theorem homZero_of_shift (C : TriangulatedCat) (X Y : C.Obj)
    (h : HomZero C (C.shift X) (C.shift Y)) : HomZero C X Y := fun f =>
  C.shiftMap_inj_zero f (h (C.shiftMap f))

private theorem homZero_of_invShift (C : TriangulatedCat) (X Y : C.Obj)
    (h : HomZero C (C.invShift X) (C.invShift Y)) : HomZero C X Y := fun f =>
  C.invShiftMap_inj_zero f (h (C.invShiftMap f))

private theorem homZero_shift (C : TriangulatedCat) (X Y : C.Obj)
    (h : HomZero C X Y) : HomZero C (C.shift X) (C.shift Y) := by
  apply homZero_of_invShift
  rw [C.invShift_shift, C.invShift_shift]
  exact h

private theorem homZero_invShift (C : TriangulatedCat) (X Y : C.Obj)
    (h : HomZero C X Y) : HomZero C (C.invShift X) (C.invShift Y) := by
  apply homZero_of_shift
  rw [C.shift_invShift, C.shift_invShift]
  exact h

private theorem homZero_shiftNat_invShiftNat (C : TriangulatedCat)
    (X Y : C.Obj) (k m : Nat)
    (h : HomZero C X (invShiftNat C (k + m + 1) Y)) :
    HomZero C (shiftNat C k X) (C.invShift (invShiftNat C m Y)) := by
  induction k generalizing m with
  | zero =>
    simpa [shiftNat, invShiftNat] using h
  | succ k ih =>
    have hstep : HomZero C (shiftNat C k X) (C.invShift (invShiftNat C (m + 1) Y)) := by
      apply ih (m + 1)
      have heq : k + (m + 1) + 1 = (k + 1) + m + 1 := by omega
      rw [heq]
      exact h
    have hs := homZero_shift C (shiftNat C k X) (C.invShift (invShiftNat C (m + 1) Y)) hstep
    simpa [shiftNat, invShiftNat, C.shift_invShift] using hs

private theorem homZero_extRetract_left (C : TriangulatedCat) (P : C.Obj → Prop) (W : C.Obj)
    (hbase : ∀ X, P X → HomZero C X W) :
    ∀ X, ExtRetractClosure C P X → HomZero C X W := by
  intro X hX
  induction hX with
  | base hP => exact hbase _ hP
  | @ext X0 Y0 Z0 f g h hdt _ _ ihX ihZ =>
    intro k
    have hkf : C.comp k f = C.zeroHom X0 W := ihX (C.comp k f)
    rcases C.hom_exact_left hdt W k hkf with ⟨k', hk'⟩
    rw [← hk', ihZ k', C.zero_comp]
  | retract _ hret ihA =>
    rcases hret with ⟨f, s, hfs⟩
    intro k
    have hkf : C.comp k f = C.zeroHom _ W := ihA (C.comp k f)
    rw [← C.comp_id k, ← hfs, C.comp_assoc, hkf, C.zero_comp]

private theorem homZero_extRetract_right (C : TriangulatedCat) (Q : C.Obj → Prop) (W : C.Obj)
    (hbase : ∀ Y, Q Y → HomZero C W Y) :
    ∀ Y, ExtRetractClosure C Q Y → HomZero C W Y := by
  intro Y hY
  induction hY with
  | base hQ => exact hbase _ hQ
  | @ext X0 Y0 Z0 f g h hdt _ _ ihX ihZ =>
    intro k
    have hgk : C.comp g k = C.zeroHom W Z0 := ihZ (C.comp g k)
    rcases C.hom_exact_right hdt W k hgk with ⟨k', hk'⟩
    rw [← hk', ihX k', C.comp_zero]
  | retract _ hret ihA =>
    rcases hret with ⟨f, s, hfs⟩
    intro k
    have hsk : C.comp s k = C.zeroHom W _ := ihA (C.comp s k)
    rw [← C.id_comp k, ← hfs, ← C.comp_assoc, hsk, C.comp_zero]

private theorem isRetract_shift (C : TriangulatedCat) {X A : C.Obj}
    (h : IsRetract C X A) : IsRetract C (C.shift X) (C.shift A) := by
  rcases h with ⟨f, s, hfs⟩
  exact ⟨C.shiftMap f, C.shiftMap s, by rw [← C.shiftMap_comp, hfs, C.shiftMap_id]⟩

private theorem isRetract_invShift (C : TriangulatedCat) {X A : C.Obj}
    (h : IsRetract C X A) : IsRetract C (C.invShift X) (C.invShift A) := by
  rcases h with ⟨f, s, hfs⟩
  exact ⟨C.invShiftMap f, C.invShiftMap s, by rw [← C.invShiftMap_comp, hfs, C.invShiftMap_id]⟩

/-! ### 2. `TStructure` orthogonality characterization and necessity (Conjunct 1) -/

private theorem le0_iff_homZero (C : TriangulatedCat) (T : TStructure C) (X : C.Obj) :
    T.le0 X ↔ ∀ Y, T.ge0 Y → HomZero C X (C.invShift Y) := by
  constructor
  · intro hX Y hY
    exact T.orthog X Y hX hY
  · intro horth
    rcases T.trunc X with ⟨A, B, f, g, h, hA, hB, hdt⟩
    have hg0 : g = C.zeroHom X (C.invShift B) := horth B hB g
    have hgid : C.comp g (C.id X) = C.zeroHom X (C.invShift B) := by
      rw [hg0, C.zero_comp]
    rcases C.hom_exact_right hdt X (C.id X) hgid with ⟨s, hfs⟩
    exact T.retract_le0 hA ⟨f, s, hfs⟩

private theorem ge0_iff_homZero (C : TriangulatedCat) (T : TStructure C) (Y : C.Obj) :
    T.ge0 Y ↔ ∀ X, T.le0 X → HomZero C X (C.invShift Y) := by
  constructor
  · intro hY X hX
    exact T.orthog X Y hX hY
  · intro horth
    rcases T.trunc (C.invShift Y) with ⟨A, B, f, g, h, hA, hB, hdt⟩
    have hf0 : f = C.zeroHom A (C.invShift Y) := horth A hA f
    have hidf : C.comp (C.id (C.invShift Y)) f = C.zeroHom A (C.invShift Y) := by
      rw [hf0, C.comp_zero]
    rcases C.hom_exact_left hdt (C.invShift Y) (C.id (C.invShift Y)) hidf with ⟨r, hrg⟩
    have hret_inv : IsRetract C (C.invShift Y) (C.invShift B) := ⟨r, g, hrg⟩
    have hret_sh : IsRetract C (C.shift (C.invShift Y)) (C.shift (C.invShift B)) :=
      isRetract_shift C hret_inv
    rw [C.shift_invShift, C.shift_invShift] at hret_sh
    exact T.retract_ge0 hB hret_sh

private theorem tstruct_le0_extClosed (C : TriangulatedCat) (T : TStructure C) :
    IsExtClosed C T.le0 := by
  intro X Y Z f g h hdt hX hZ
  rw [le0_iff_homZero]
  intro W hW k
  have hkf : C.comp k f = C.zeroHom X (C.invShift W) := T.orthog X W hX hW (C.comp k f)
  rcases C.hom_exact_left hdt (C.invShift W) k hkf with ⟨k', hk'⟩
  rw [← hk', T.orthog Z W hZ hW k', C.zero_comp]

private theorem tstruct_ge0_extClosed (C : TriangulatedCat) (T : TStructure C) :
    IsExtClosed C T.ge0 := by
  intro X Y Z f g h hdt hX hZ
  rw [ge0_iff_homZero]
  intro W hW
  rcases C.dist_triangle_invShift hdt with ⟨h', hdt'⟩
  intro k
  have hgk : C.comp (C.invShiftMap g) k = C.zeroHom W (C.invShift Z) :=
    T.orthog W Z hW hZ (C.comp (C.invShiftMap g) k)
  rcases C.hom_exact_right hdt' W k hgk with ⟨k', hk'⟩
  rw [← hk', T.orthog W X hW hX k', C.comp_zero]

private theorem tstruct_invShiftNat_ge0 (C : TriangulatedCat) (T : TStructure C)
    (Y : C.Obj) (hY : T.ge0 Y) (n : Nat) : T.ge0 (invShiftNat C n Y) := by
  induction n with
  | zero => exact hY
  | succ n ih => exact T.invShift_ge0 _ ih

private theorem tstruct_shiftNat_le0 (C : TriangulatedCat) (T : TStructure C)
    (X : C.Obj) (hX : T.le0 X) (n : Nat) : T.le0 (shiftNat C n X) := by
  induction n with
  | zero => exact hX
  | succ n ih => exact T.shift_le0 _ ih

private theorem tstruct_heart_negExt (C : TriangulatedCat) (T : TStructure C) :
    HasNegExtVanishing C (Heart T) := by
  intro X Y hX hY n hn
  cases n with
  | zero => exact absurd hn (by decide)
  | succ m =>
    exact T.orthog X (invShiftNat C m Y) hX.1 (tstruct_invShiftNat_ge0 C T Y hY.2 m)

private theorem genAisle_subset_le0 (C : TriangulatedCat) (T : TStructure C)
    (A : C.Obj → Prop) (hA : ∀ X, A X → T.le0 X) :
    ∀ X, GenAisle C A X → T.le0 X := by
  intro X hX
  induction hX with
  | base hb =>
    rcases hb with ⟨k, Y, hAY, rfl⟩
    exact tstruct_shiftNat_le0 C T Y (hA Y hAY) k
  | ext hdt _ _ ihX ihZ =>
    exact tstruct_le0_extClosed C T hdt ihX ihZ
  | retract _ hret ihA =>
    exact T.retract_le0 ihA hret

private theorem genCoAisle_subset_ge0 (C : TriangulatedCat) (T : TStructure C)
    (A : C.Obj → Prop) (hA : ∀ Y, A Y → T.ge0 Y) :
    ∀ Y, GenCoAisle C A Y → T.ge0 Y := by
  intro Y hY
  induction hY with
  | base hb =>
    rcases hb with ⟨k, Z, hAZ, rfl⟩
    exact tstruct_invShiftNat_ge0 C T Z (hA Z hAZ) k
  | ext hdt _ _ ihX ihZ =>
    exact tstruct_ge0_extClosed C T hdt ihX ihZ
  | retract _ hret ihA =>
    exact T.retract_ge0 ihA hret

/-! ### 3. Constructive aisle/co-aisle generation and uniqueness (Conjunct 2) -/

private theorem genAisle_shift (C : TriangulatedCat) (A : C.Obj → Prop) :
    ∀ X, GenAisle C A X → GenAisle C A (C.shift X) := by
  intro X hX
  induction hX with
  | base hb =>
    rcases hb with ⟨k, Y, hAY, rfl⟩
    exact ExtRetractClosure.base ⟨k + 1, Y, hAY, rfl⟩
  | ext hdt _ _ ihX ihZ =>
    rcases C.dist_triangle_shift hdt with ⟨h', hdt'⟩
    exact ExtRetractClosure.ext hdt' ihX ihZ
  | retract _ hret ihA =>
    exact ExtRetractClosure.retract ihA (isRetract_shift C hret)

private theorem genCoAisle_invShift (C : TriangulatedCat) (A : C.Obj → Prop) :
    ∀ Y, GenCoAisle C A Y → GenCoAisle C A (C.invShift Y) := by
  intro Y hY
  induction hY with
  | base hb =>
    rcases hb with ⟨k, Z, hAZ, rfl⟩
    exact ExtRetractClosure.base ⟨k + 1, Z, hAZ, rfl⟩
  | ext hdt _ _ ihX ihZ =>
    rcases C.dist_triangle_invShift hdt with ⟨h', hdt'⟩
    exact ExtRetractClosure.ext hdt' ihX ihZ
  | retract _ hret ihA =>
    exact ExtRetractClosure.retract ihA (isRetract_invShift C hret)

private theorem genAisle_genCoAisle_orthog (C : TriangulatedCat) (A : C.Obj → Prop)
    (hneg : HasNegExtVanishing C A) :
    ∀ X Y, GenAisle C A X → GenCoAisle C A Y → HomZero C X (C.invShift Y) := by
  intro X Y hX hY
  apply homZero_extRetract_left C _ (C.invShift Y) _ X hX
  intro X0 hX0
  rcases hX0 with ⟨k, X', hAX', rfl⟩
  have hshiftY : HomZero C (C.shift (shiftNat C k X')) Y := by
    apply homZero_extRetract_right C _ (C.shift (shiftNat C k X')) _ Y hY
    intro Y0 hY0
    rcases hY0 with ⟨m, Y', hAY', rfl⟩
    have h0 := homZero_shiftNat_invShiftNat C X' Y' k m (hneg X' Y' hAX' hAY' (k + m + 1) (by omega))
    have h1 := homZero_shift C _ _ h0
    rw [C.shift_invShift] at h1
    exact h1
  have h2 := homZero_invShift C _ _ hshiftY
  rw [C.invShift_shift] at h2
  exact h2

/-! ### 4. Positive witness in `BoundedGradedF2` (Conjunct 3) -/

private theorem bgHom_ext {X Y : BoundedGradedF2.Obj}
    {f g : BoundedGradedF2.Hom X Y} (h : ∀ n, f.fn n = g.fn n) : f = g := by
  cases f; cases g
  congr 1
  funext n
  exact h n

private theorem bg_shiftNat_supp (X : BoundedGradedF2.Obj) (k : Nat) (n : Int) :
    (shiftNat BoundedGradedF2 k X).supp n = X.supp (n + k) := by
  induction k generalizing n with
  | zero => simp [shiftNat]
  | succ k ih =>
    change (shiftNat BoundedGradedF2 k X).supp (n + 1) = X.supp (n + (k + 1 : Nat))
    rw [ih (n + 1)]
    have heq : n + 1 + (k : Int) = n + ((k + 1 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.add_assoc, Int.add_comm (1 : Int) (k : Int)]
    rw [heq]

private theorem bg_invShiftNat_supp (X : BoundedGradedF2.Obj) (k : Nat) (n : Int) :
    (invShiftNat BoundedGradedF2 k X).supp n = X.supp (n - k) := by
  induction k generalizing n with
  | zero => simp [invShiftNat]
  | succ k ih =>
    change (invShiftNat BoundedGradedF2 k X).supp (n - 1) = X.supp (n - (k + 1 : Nat))
    rw [ih (n - 1)]
    have heq : n - 1 - (k : Int) = n - ((k + 1 : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_one, Int.sub_sub, Int.add_comm (1 : Int) (k : Int)]
    rw [heq]

private theorem deg0_negExt : HasNegExtVanishing BoundedGradedF2 deg0Subcat := by
  intro X Y hX hY n hn f
  apply bgHom_ext
  intro m
  cases hfm : f.fn m with
  | false => rfl
  | true =>
    exfalso
    have hv := f.valid m hfm
    have hm0 : m = 0 := hX m hv.1
    have hY0 : (invShiftNat BoundedGradedF2 n Y).supp m = true := hv.2
    rw [bg_invShiftNat_supp] at hY0
    have hmn0 : m - n = 0 := hY (m - n) hY0
    rw [hm0, Int.zero_sub] at hmn0
    have hn0 : (n : Int) = 0 := by
      have h1 := congrArg Neg.neg hmn0
      rw [Int.neg_neg, Int.neg_zero] at h1
      exact h1
    have hnat : n = 0 := Int.ofNat.inj hn0
    rw [hnat] at hn
    exact Nat.lt_irrefl 0 hn

private def bgIsLe0 (X : BoundedGradedObj) : Prop :=
  ∀ n : Int, X.supp n = true → n ≤ 0

private def bgIsGe0 (X : BoundedGradedObj) : Prop :=
  ∀ n : Int, X.supp n = true → 0 ≤ n

private theorem bg_genAisle_implies_le0 :
    ∀ X, GenAisle BoundedGradedF2 deg0Subcat X → bgIsLe0 X := by
  intro X hX
  induction hX with
  | base hb =>
    rcases hb with ⟨k, Y, hY, rfl⟩
    intro n hn
    rw [bg_shiftNat_supp] at hn
    have h0 : n + k = 0 := hY (n + k) hn
    have hle : n ≤ n + k := Int.le_add_of_nonneg_right (Int.natCast_nonneg k)
    rw [h0] at hle
    exact hle
  | @ext X0 Y0 Z0 f g h hdt _ _ ihX ihZ =>
    intro n hn
    cases hf : f.fn n with
    | true => exact ihX n (f.valid n hf).1
    | false =>
      have hg := (hdt n).2.1 hn hf
      exact ihZ n (g.valid n hg).2
  | @retract X0 A0 _ hret ihA =>
    rcases hret with ⟨f, s, hfs⟩
    intro n hn
    have h1 := congrFun (congrArg BoundedGradedHom.fn hfs) n
    change (s.fn n && f.fn n) = X0.supp n at h1
    rw [hn] at h1
    have hsn : s.fn n = true := by
      cases hs : s.fn n with
      | true => rfl
      | false => rw [hs] at h1; cases h1
    exact ihA n (s.valid n hsn).2

private theorem bg_genCoAisle_implies_ge0 :
    ∀ Y, GenCoAisle BoundedGradedF2 deg0Subcat Y → bgIsGe0 Y := by
  intro Y hY
  induction hY with
  | base hb =>
    rcases hb with ⟨k, Z, hZ, rfl⟩
    intro n hn
    rw [bg_invShiftNat_supp] at hn
    have h0 : n - k = 0 := hZ (n - k) hn
    have h1 : n = (k : Int) := by
      have h2 := congrArg (· + (k : Int)) h0
      simpa [Int.sub_add_cancel] using h2
    rw [h1]
    exact Int.natCast_nonneg k
  | @ext X0 Y0 Z0 f g h hdt _ _ ihX ihZ =>
    intro n hn
    cases hf : f.fn n with
    | true => exact ihX n (f.valid n hf).1
    | false =>
      have hg := (hdt n).2.1 hn hf
      exact ihZ n (g.valid n hg).2
  | @retract X0 A0 _ hret ihA =>
    rcases hret with ⟨f, s, hfs⟩
    intro n hn
    have h1 := congrFun (congrArg BoundedGradedHom.fn hfs) n
    change (s.fn n && f.fn n) = X0.supp n at h1
    rw [hn] at h1
    have hsn : s.fn n = true := by
      cases hs : s.fn n with
      | true => rfl
      | false => rw [hs] at h1; cases h1
    exact ihA n (s.valid n hsn).2

private def bgSplitAt (X : BoundedGradedObj) (p : Int → Bool) :
    BoundedGradedObj × BoundedGradedObj :=
  (⟨fun n => p n && X.supp n, X.lo, X.hi, fun n hn => by
      have hx : X.supp n = true := by
        cases hp : p n with
        | false => rw [hp] at hn; cases hn
        | true => rw [hp] at hn; exact hn
      exact X.bounded n hx⟩,
   ⟨fun n => (!p n) && X.supp n, X.lo, X.hi, fun n hn => by
      have hx : X.supp n = true := by
        cases hp : p n with
        | true => rw [hp] at hn; cases hn
        | false => rw [hp] at hn; exact hn
      exact X.bounded n hx⟩)

private theorem bg_split_distTriangle (X : BoundedGradedObj) (p : Int → Bool) :
    let pair := bgSplitAt X p
    ∃ (f : BoundedGradedF2.Hom pair.1 X)
      (g : BoundedGradedF2.Hom X pair.2)
      (h : BoundedGradedF2.Hom pair.2 (BoundedGradedF2.shift pair.1)),
      BoundedGradedF2.IsDistTriangle f g h := by
  intro pair
  refine ⟨⟨fun n => p n && X.supp n, fun n hn => ?_⟩,
          ⟨fun n => (!p n) && X.supp n, fun n hn => ?_⟩,
          BoundedGradedF2.zeroHom _ _, ?_⟩
  · refine ⟨hn, ?_⟩
    cases hp : p n with
    | false => rw [hp] at hn; cases hn
    | true => rw [hp] at hn; exact hn
  · refine ⟨?_, hn⟩
    cases hp : p n with
    | true => rw [hp] at hn; cases hn
    | false => rw [hp] at hn; exact hn
  · intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      cases p n <;> cases X.supp n <;> rfl
    · intro hx hf
      dsimp only at hf ⊢
      cases hp : p n with
      | false => simp [hx]
      | true => simp [hp, hx] at hf
    · intro hx hg
      dsimp only at hg ⊢
      cases hp : p n with
      | true => simp [hx]
      | false => simp [hp, hx] at hg
    · dsimp only
      cases p n <;> cases X.supp n <;> rfl

private theorem bg_le0_implies_genAisle_aux (m : Nat) :
    ∀ X : BoundedGradedObj,
      (∀ n : Int, X.supp n = true → -(m : Int) ≤ n ∧ n ≤ 0) →
      GenAisle BoundedGradedF2 deg0Subcat X := by
  induction m with
  | zero =>
    intro X hX
    apply ExtRetractClosure.base
    refine ⟨0, X, ?_, rfl⟩
    intro n hn
    have h := hX n hn
    exact Int.le_antisymm h.2 (by simpa using h.1)
  | succ m ih =>
    intro X hX
    let p : Int → Bool := fun n => decide (n = -((m + 1 : Nat) : Int))
    rcases bg_split_distTriangle X p with ⟨f, g, h, hdt⟩
    have h1 : GenAisle BoundedGradedF2 deg0Subcat (bgSplitAt X p).1 := by
      let Y : BoundedGradedF2.Obj :=
        ⟨fun n => decide (n = 0) && X.supp (-((m + 1 : Nat) : Int)), 0, 0, fun n hn => by
          cases h0 : decide (n = 0) with
          | false => rw [h0] at hn; cases hn
          | true =>
            have hne : n = 0 := of_decide_eq_true h0
            rw [hne]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩⟩
      have hY : deg0Subcat Y := by
        intro n hn
        change (decide (n = 0) && X.supp (-((m + 1 : Nat) : Int))) = true at hn
        cases h0 : decide (n = 0) with
        | false => rw [h0] at hn; cases hn
        | true => exact of_decide_eq_true h0
      have hsh : GenAisle BoundedGradedF2 deg0Subcat (shiftNat BoundedGradedF2 (m + 1) Y) :=
        ExtRetractClosure.base ⟨m + 1, Y, hY, rfl⟩
      apply ExtRetractClosure.retract hsh
      refine ⟨⟨fun n => (bgSplitAt X p).1.supp n, fun n hn => ?_⟩,
              ⟨fun n => (bgSplitAt X p).1.supp n, fun n hn => ?_⟩, ?_⟩
      · refine ⟨?_, hn⟩
        rw [bg_shiftNat_supp]
        change (p n && X.supp n) = true at hn
        cases hp : p n with
        | false => rw [hp] at hn; cases hn
        | true =>
          have hne : n = -((m + 1 : Nat) : Int) := of_decide_eq_true hp
          rw [hp] at hn
          have hadd : n + ((m + 1 : Nat) : Int) = 0 := by rw [hne, Int.add_left_neg]
          change (decide (n + ((m + 1 : Nat) : Int) = 0) && X.supp (-((m + 1 : Nat) : Int))) = true
          rw [hadd, ← hne]
          simpa using hn
      · refine ⟨hn, ?_⟩
        rw [bg_shiftNat_supp]
        change (p n && X.supp n) = true at hn
        cases hp : p n with
        | false => rw [hp] at hn; cases hn
        | true =>
          have hne : n = -((m + 1 : Nat) : Int) := of_decide_eq_true hp
          rw [hp] at hn
          have hadd : n + ((m + 1 : Nat) : Int) = 0 := by rw [hne, Int.add_left_neg]
          change (decide (n + ((m + 1 : Nat) : Int) = 0) && X.supp (-((m + 1 : Nat) : Int))) = true
          rw [hadd, ← hne]
          simpa using hn
      · apply bgHom_ext
        intro n
        change ((bgSplitAt X p).1.supp n && (bgSplitAt X p).1.supp n) = (bgSplitAt X p).1.supp n
        cases (bgSplitAt X p).1.supp n <;> rfl
    have h2 : GenAisle BoundedGradedF2 deg0Subcat (bgSplitAt X p).2 := by
      apply ih
      intro n hn
      change ((!p n) && X.supp n) = true at hn
      cases hp : p n with
      | true => rw [hp] at hn; cases hn
      | false =>
        rw [hp] at hn
        have hx : X.supp n = true := hn
        have hbd := hX n hx
        have hne : n ≠ -((m + 1 : Nat) : Int) := of_decide_eq_false hp
        have hlt : -((m + 1 : Nat) : Int) < n := Int.lt_iff_le_and_ne.mpr ⟨hbd.1, fun h => hne h.symm⟩
        have hle1 : -((m + 1 : Nat) : Int) + 1 ≤ n := Int.add_one_le_iff.mpr hlt
        have heq : -((m + 1 : Nat) : Int) + 1 = -(m : Int) := by
          rw [Int.natCast_add, Int.natCast_one, Int.neg_add, Int.add_assoc, Int.add_left_neg, Int.add_zero]
        rw [heq] at hle1
        exact ⟨hle1, hbd.2⟩
    exact ExtRetractClosure.ext hdt h1 h2

private theorem bg_le0_implies_genAisle (X : BoundedGradedObj) (hX : bgIsLe0 X) :
    GenAisle BoundedGradedF2 deg0Subcat X := by
  apply bg_le0_implies_genAisle_aux (Int.toNat (-X.lo)) X
  intro n hn
  have h1 := X.bounded n hn
  have h2 := hX n hn
  have hlo0 : X.lo ≤ 0 := Int.le_trans h1.1 h2
  have hneg : 0 ≤ -X.lo := Int.neg_nonneg.mpr hlo0
  have hto : ((Int.toNat (-X.lo) : Nat) : Int) = -X.lo := Int.toNat_of_nonneg hneg
  have hlo : -((Int.toNat (-X.lo) : Nat) : Int) = X.lo := by rw [hto, Int.neg_neg]
  rw [hlo]
  exact ⟨h1.1, h2⟩

private theorem bg_ge0_implies_genCoAisle_aux (m : Nat) :
    ∀ X : BoundedGradedObj,
      (∀ n : Int, X.supp n = true → 0 ≤ n ∧ n ≤ (m : Int)) →
      GenCoAisle BoundedGradedF2 deg0Subcat X := by
  induction m with
  | zero =>
    intro X hX
    apply ExtRetractClosure.base
    refine ⟨0, X, ?_, rfl⟩
    intro n hn
    have h := hX n hn
    exact Int.le_antisymm h.2 (by simpa using h.1)
  | succ m ih =>
    intro X hX
    let p : Int → Bool := fun n => decide (n = ((m + 1 : Nat) : Int))
    rcases bg_split_distTriangle X p with ⟨f, g, h, hdt⟩
    have h1 : GenCoAisle BoundedGradedF2 deg0Subcat (bgSplitAt X p).1 := by
      let Y : BoundedGradedF2.Obj :=
        ⟨fun n => decide (n = 0) && X.supp ((m + 1 : Nat) : Int), 0, 0, fun n hn => by
          cases h0 : decide (n = 0) with
          | false => rw [h0] at hn; cases hn
          | true =>
            have hne : n = 0 := of_decide_eq_true h0
            rw [hne]; exact ⟨Int.le_refl 0, Int.le_refl 0⟩⟩
      have hY : deg0Subcat Y := by
        intro n hn
        change (decide (n = 0) && X.supp ((m + 1 : Nat) : Int)) = true at hn
        cases h0 : decide (n = 0) with
        | false => rw [h0] at hn; cases hn
        | true => exact of_decide_eq_true h0
      have hsh : GenCoAisle BoundedGradedF2 deg0Subcat (invShiftNat BoundedGradedF2 (m + 1) Y) :=
        ExtRetractClosure.base ⟨m + 1, Y, hY, rfl⟩
      apply ExtRetractClosure.retract hsh
      refine ⟨⟨fun n => (bgSplitAt X p).1.supp n, fun n hn => ?_⟩,
              ⟨fun n => (bgSplitAt X p).1.supp n, fun n hn => ?_⟩, ?_⟩
      · refine ⟨?_, hn⟩
        rw [bg_invShiftNat_supp]
        change (p n && X.supp n) = true at hn
        cases hp : p n with
        | false => rw [hp] at hn; cases hn
        | true =>
          have hne : n = ((m + 1 : Nat) : Int) := of_decide_eq_true hp
          rw [hp] at hn
          have hsub : n - ((m + 1 : Nat) : Int) = 0 := by rw [hne, Int.sub_self]
          change (decide (n - ((m + 1 : Nat) : Int) = 0) && X.supp ((m + 1 : Nat) : Int)) = true
          rw [hsub, ← hne]
          simpa using hn
      · refine ⟨hn, ?_⟩
        rw [bg_invShiftNat_supp]
        change (p n && X.supp n) = true at hn
        cases hp : p n with
        | false => rw [hp] at hn; cases hn
        | true =>
          have hne : n = ((m + 1 : Nat) : Int) := of_decide_eq_true hp
          rw [hp] at hn
          have hsub : n - ((m + 1 : Nat) : Int) = 0 := by rw [hne, Int.sub_self]
          change (decide (n - ((m + 1 : Nat) : Int) = 0) && X.supp ((m + 1 : Nat) : Int)) = true
          rw [hsub, ← hne]
          simpa using hn
      · apply bgHom_ext
        intro n
        change ((bgSplitAt X p).1.supp n && (bgSplitAt X p).1.supp n) = (bgSplitAt X p).1.supp n
        cases (bgSplitAt X p).1.supp n <;> rfl
    have h2 : GenCoAisle BoundedGradedF2 deg0Subcat (bgSplitAt X p).2 := by
      apply ih
      intro n hn
      change ((!p n) && X.supp n) = true at hn
      cases hp : p n with
      | true => rw [hp] at hn; cases hn
      | false =>
        rw [hp] at hn
        have hx : X.supp n = true := hn
        have hbd := hX n hx
        have hne : n ≠ ((m + 1 : Nat) : Int) := of_decide_eq_false hp
        have hlt : n < ((m + 1 : Nat) : Int) := Int.lt_iff_le_and_ne.mpr ⟨hbd.2, hne⟩
        have hle1 : n + 1 ≤ ((m + 1 : Nat) : Int) := Int.add_one_le_iff.mpr hlt
        rw [Int.natCast_add, Int.natCast_one] at hle1
        exact ⟨hbd.1, Int.le_of_add_le_add_right hle1⟩
    exact ExtRetractClosure.ext hdt h1 h2

private theorem bg_ge0_implies_genCoAisle (X : BoundedGradedObj) (hX : bgIsGe0 X) :
    GenCoAisle BoundedGradedF2 deg0Subcat X := by
  apply bg_ge0_implies_genCoAisle_aux (Int.toNat X.hi) X
  intro n hn
  have h1 := X.bounded n hn
  have h2 := hX n hn
  have hhi0 : 0 ≤ X.hi := Int.le_trans h2 h1.2
  have hto : ((Int.toNat X.hi : Nat) : Int) = X.hi := Int.toNat_of_nonneg hhi0
  rw [hto]
  exact ⟨h2, h1.2⟩

private theorem bg_deg0_hasTruncations :
    HasTruncations BoundedGradedF2
      (GenAisle BoundedGradedF2 deg0Subcat)
      (GenCoAisle BoundedGradedF2 deg0Subcat) := by
  intro X
  let A : BoundedGradedObj :=
    ⟨fun n => decide (n ≤ 0) && X.supp n, X.lo, X.hi, fun n hn => by
      cases hle : decide (n ≤ 0) with
      | false => rw [hle] at hn; cases hn
      | true => rw [hle] at hn; exact X.bounded n hn⟩
  let B : BoundedGradedObj :=
    ⟨fun n => decide (0 ≤ n) && X.supp (n + 1), X.lo - 1, X.hi - 1, fun n hn => by
      cases hge : decide (0 ≤ n) with
      | false => rw [hge] at hn; cases hn
      | true =>
        rw [hge] at hn
        have h := X.bounded (n + 1) hn
        exact ⟨by simpa [Int.add_sub_cancel] using Int.sub_le_sub_right h.1 1,
               by simpa [Int.add_sub_cancel] using Int.sub_le_sub_right h.2 1⟩⟩
  have hA : GenAisle BoundedGradedF2 deg0Subcat A := by
    apply bg_le0_implies_genAisle
    intro n hn
    change (decide (n ≤ 0) && X.supp n) = true at hn
    cases hle : decide (n ≤ 0) with
    | false => rw [hle] at hn; cases hn
    | true => exact of_decide_eq_true hle
  have hB : GenCoAisle BoundedGradedF2 deg0Subcat B := by
    apply bg_ge0_implies_genCoAisle
    intro n hn
    change (decide (0 ≤ n) && X.supp (n + 1)) = true at hn
    cases hge : decide (0 ≤ n) with
    | false => rw [hge] at hn; cases hn
    | true => exact of_decide_eq_true hge
  refine ⟨A, B,
    ⟨fun n => decide (n ≤ 0) && X.supp n, fun n hn => ?_⟩,
    ⟨fun n => decide (0 < n) && X.supp n, fun n hn => ?_⟩,
    BoundedGradedF2.zeroHom _ _, hA, hB, ?_⟩
  · refine ⟨hn, ?_⟩
    cases hle : decide (n ≤ 0) with
    | false => rw [hle] at hn; cases hn
    | true => rw [hle] at hn; exact hn
  · refine ⟨?_, ?_⟩
    · cases hgt : decide (0 < n) with
      | false => rw [hgt] at hn; cases hn
      | true => rw [hgt] at hn; exact hn
    · cases hgt : decide (0 < n) with
      | false => rw [hgt] at hn; cases hn
      | true =>
        rw [hgt] at hn
        have h0n : 0 < n := of_decide_eq_true hgt
        change (decide (0 ≤ n - 1) && X.supp (n - 1 + 1)) = true
        have hge : 0 ≤ n - 1 := by
          have h1 : (0 : Int) + 1 ≤ n := Int.add_one_le_iff.mpr h0n
          simpa [Int.add_sub_cancel] using Int.sub_le_sub_right h1 1
        have heq : n - 1 + 1 = n := Int.sub_add_cancel n 1
        rw [decide_eq_true hge, heq]
        exact hn
  · intro n
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only
      cases hle : decide (n ≤ 0) with
      | false => rfl
      | true =>
        have h1 : n ≤ 0 := of_decide_eq_true hle
        have h2 : ¬ (0 < n) := Int.not_lt.mpr h1
        rw [decide_eq_false h2]
        cases X.supp n <;> rfl
    · intro hx hf
      dsimp only at hf ⊢
      cases hle : decide (n ≤ 0) with
      | true => simp [hle, hx] at hf
      | false =>
        have h1 : ¬ (n ≤ 0) := of_decide_eq_false hle
        have h2 : 0 < n := Int.lt_of_not_ge h1
        simp [decide_eq_true h2, hx]
    · intro hx hg
      dsimp only at hg ⊢
      cases hgt : decide (0 < n) with
      | true => simp [hgt, hx] at hg
      | false =>
        have h1 : ¬ (0 < n) := of_decide_eq_false hgt
        have h2 : n ≤ 0 := Int.not_lt.mp h1
        simp [decide_eq_true h2, hx]
    · dsimp only
      cases decide (0 < n) <;> cases X.supp n <;> rfl

/-! ### 5. Counterexamples in `BoundedGradedF2` (Conjunct 4) -/

private theorem zeroSubcat_closed_aisle :
    ∀ X, GenAisle BoundedGradedF2 zeroSubcat X → zeroSubcat X := by
  intro X hX
  induction hX with
  | base hb =>
    rcases hb with ⟨k, Y, hY, rfl⟩
    intro n
    rw [bg_shiftNat_supp]
    exact hY (n + k)
  | @ext X0 Y0 Z0 f g h hdt _ _ ihX ihZ =>
    intro n
    cases hy : Y0.supp n with
    | false => rfl
    | true =>
      exfalso
      cases hf : f.fn n with
      | true =>
        have hx := (f.valid n hf).1
        rw [ihX n] at hx
        cases hx
      | false =>
        have hg := (hdt n).2.1 hy hf
        have hz := (g.valid n hg).2
        rw [ihZ n] at hz
        cases hz
  | @retract X0 A0 _ hret ihA =>
    rcases hret with ⟨f, s, hfs⟩
    intro n
    cases hx : X0.supp n with
    | false => rfl
    | true =>
      exfalso
      have h1 := congrFun (congrArg BoundedGradedHom.fn hfs) n
      change (s.fn n && f.fn n) = X0.supp n at h1
      rw [hx] at h1
      have hsn : s.fn n = true := by
        cases hs : s.fn n with
        | true => rfl
        | false => rw [hs] at h1; cases h1
      have ha := (s.valid n hsn).2
      rw [ihA n] at ha
      cases ha

private theorem zeroSubcat_closed_coAisle :
    ∀ Y, GenCoAisle BoundedGradedF2 zeroSubcat Y → zeroSubcat Y := by
  intro Y hY
  induction hY with
  | base hb =>
    rcases hb with ⟨k, Z, hZ, rfl⟩
    intro n
    rw [bg_invShiftNat_supp]
    exact hZ (n - k)
  | @ext X0 Y0 Z0 f g h hdt _ _ ihX ihZ =>
    intro n
    cases hy : Y0.supp n with
    | false => rfl
    | true =>
      exfalso
      cases hf : f.fn n with
      | true =>
        have hx := (f.valid n hf).1
        rw [ihX n] at hx
        cases hx
      | false =>
        have hg := (hdt n).2.1 hy hf
        have hz := (g.valid n hg).2
        rw [ihZ n] at hz
        cases hz
  | @retract X0 A0 _ hret ihA =>
    rcases hret with ⟨f, s, hfs⟩
    intro n
    cases hy : X0.supp n with
    | false => rfl
    | true =>
      exfalso
      have h1 := congrFun (congrArg BoundedGradedHom.fn hfs) n
      change (s.fn n && f.fn n) = X0.supp n at h1
      rw [hy] at h1
      have hsn : s.fn n = true := by
        cases hs : s.fn n with
        | true => rfl
        | false => rw [hs] at h1; cases h1
      have ha := (s.valid n hsn).2
      rw [ihA n] at ha
      cases ha

end OMA.P_mo_409609

theorem OMA.solution : type_of% @OMA.S_mo_409609.main := by
  open OMA.S_mo_409609 OMA.P_mo_409609 in
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Conjunct 1: Necessity
    intro C T A
    have hle : IsExtClosed C T.le0 := tstruct_le0_extClosed C T
    have hge : IsExtClosed C T.ge0 := tstruct_ge0_extClosed C T
    have hheart_ext : IsExtClosed C (Heart T) := fun hdt hX hZ => ⟨hle hdt hX.1 hZ.1, hge hdt hX.2 hZ.2⟩
    have hheart_neg := tstruct_heart_negExt C T
    refine ⟨hle, hge, hheart_ext, hheart_neg, ?_⟩
    intro hA
    refine ⟨?_, ?_, ?_⟩
    · intro X Y hX hY n hn
      exact hheart_neg X Y (hA X hX) (hA Y hY) n hn
    · exact genAisle_subset_le0 C T A (fun X hX => (hA X hX).1)
    · exact genCoAisle_subset_ge0 C T A (fun Y hY => (hA Y hY).2)
  · -- Conjunct 2: Sufficiency & uniqueness
    intro C A hneg
    have hsh := genAisle_shift C A
    have hish := genCoAisle_invShift C A
    have horth := genAisle_genCoAisle_orthog C A hneg
    have hmem : ∀ X, A X → GenAisle C A X ∧ GenCoAisle C A X := fun X hX =>
      ⟨ExtRetractClosure.base ⟨0, X, hX, rfl⟩, ExtRetractClosure.base ⟨0, X, hX, rfl⟩⟩
    refine ⟨hsh, hish, horth, hmem, ?_⟩
    intro htrunc
    let T : TStructure C :=
      { le0 := GenAisle C A
        ge0 := GenCoAisle C A
        shift_le0 := hsh
        invShift_ge0 := hish
        orthog := horth
        trunc := htrunc
        retract_le0 := fun hA hret => ExtRetractClosure.retract hA hret
        retract_ge0 := fun hA hret => ExtRetractClosure.retract hA hret }
    refine ⟨⟨T, fun _ => Iff.rfl, fun _ => Iff.rfl, hmem⟩, ?_⟩
    intro T' hT'
    have hsub_le : ∀ X, GenAisle C A X → T'.le0 X :=
      genAisle_subset_le0 C T' A (fun X hX => (hT' X hX).1)
    have hsub_ge : ∀ Y, GenCoAisle C A Y → T'.ge0 Y :=
      genCoAisle_subset_ge0 C T' A (fun Y hY => (hT' Y hY).2)
    constructor
    · intro X
      constructor
      · intro hX
        exact (le0_iff_homZero C T X).mpr (fun Y hY => T'.orthog X Y hX (hsub_ge Y hY))
      · exact hsub_le X
    · intro Y
      constructor
      · intro hY
        exact (ge0_iff_homZero C T Y).mpr (fun X hX => T'.orthog X Y (hsub_le X hX) hY)
      · exact hsub_ge Y
  · -- Conjunct 3: Positive witness in BoundedGradedF2
    refine ⟨deg0_negExt, bg_deg0_hasTruncations, ?_⟩
    intro X
    constructor
    · intro ⟨hle, hge⟩ n hn
      have h1 := bg_genAisle_implies_le0 X hle n hn
      have h2 := bg_genCoAisle_implies_ge0 X hge n hn
      exact Int.le_antisymm h1 h2
    · intro hX
      exact ⟨ExtRetractClosure.base ⟨0, X, hX, rfl⟩,
             ExtRetractClosure.base ⟨0, X, hX, rfl⟩⟩
  · -- Conjunct 4: Counterexamples
    have hnot_neg : ¬ HasNegExtVanishing BoundedGradedF2 badTwoDegSubcat := by
      intro hneg
      have h0 : HomZero BoundedGradedF2 simpleDeg0
          (invShiftNat BoundedGradedF2 1 (BoundedGradedF2.shift simpleDeg0)) :=
        hneg simpleDeg0 (BoundedGradedF2.shift simpleDeg0) (Or.inl rfl) (Or.inr rfl) 1 (by decide)
      have hsh : invShiftNat BoundedGradedF2 1 (BoundedGradedF2.shift simpleDeg0) = simpleDeg0 :=
        BoundedGradedF2.invShift_shift simpleDeg0
      rw [hsh] at h0
      have hid := h0 (BoundedGradedF2.id simpleDeg0)
      have hfn0 := congrFun (congrArg BoundedGradedHom.fn hid) 0
      cases hfn0
    refine ⟨hnot_neg, ?_, ?_, ?_⟩
    · intro T hT
      apply hnot_neg
      intro X Y hX hY n hn
      exact tstruct_heart_negExt BoundedGradedF2 T X Y (hT X hX) (hT Y hY) n hn
    · intro X Y hX _ _ _ f
      apply bgHom_ext
      intro n
      cases hfn : f.fn n with
      | false => rfl
      | true =>
        exfalso
        have hx := (f.valid n hfn).1
        rw [hX n] at hx
        cases hx
    · intro htr
      rcases htr simpleDeg0 with ⟨A, B, f, g, h, hA, hB, hdt⟩
      have hAz := zeroSubcat_closed_aisle A hA
      have hBz := zeroSubcat_closed_coAisle B hB
      have hs0 : simpleDeg0.supp 0 = true := rfl
      cases hf0 : f.fn 0 with
      | true =>
        have ha0 := (f.valid 0 hf0).1
        rw [hAz 0] at ha0
        cases ha0
      | false =>
        have hg0 := (hdt 0).2.1 hs0 hf0
        have hb0 := (g.valid 0 hg0).2
        change B.supp (0 - 1) = true at hb0
        rw [hBz (0 - 1)] at hb0
        cases hb0
