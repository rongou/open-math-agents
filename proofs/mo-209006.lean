import OMAStatements.S_mo_209006

namespace OMA.P_mo_209006

open OMA.S_mo_209006

/-! ## Abelian Group Helpers -/

private theorem ab_add_right_neg (A : AbGroup) (a : A.Carrier) :
    A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private theorem ab_sub_eq_zero_iff (A : AbGroup) (a b : A.Carrier) :
    A.add a (A.neg b) = A.zero ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun t => A.add t b) h
    rw [A.zero_add, A.add_assoc, A.add_left_neg, A.add_zero] at h1
    exact h1
  · rintro rfl
    exact ab_add_right_neg A a

private theorem ab_add_sub_cancel (A : AbGroup) (a b : A.Carrier) :
    A.add a (A.add b (A.neg a)) = b := by
  rw [A.add_comm b (A.neg a), ← A.add_assoc, ab_add_right_neg, A.zero_add]

/-! ## Part 1: Algebraic Five Lemma for Abelian Groups -/

private theorem four_lemma_inj
    {A1 A2 A3 A4 B1 B2 B3 B4 : AbGroup}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4)
    (α1 : AbHom A1 B1) (α2 : AbHom A2 B2) (α3 : AbHom A3 B3) (α4 : AbHom A4 B4)
    (hf12 : ExactAt f1 f2) (hf23 : ExactAt f2 f3)
    (hg12 : ExactAt g1 g2)
    (hc1 : CommSquare f1 α1 α2 g1) (hc2 : CommSquare f2 α2 α3 g2) (hc3 : CommSquare f3 α3 α4 g3)
    (h1_surj : Function.Surjective α1.toFun)
    (h2_inj : Function.Injective α2.toFun)
    (h4_inj : Function.Injective α4.toFun) :
    Function.Injective α3.toFun := by
  intro x y hxy
  let z := A3.add x (A3.neg y)
  have hα3z : α3.toFun z = B3.zero := by
    dsimp only [z]
    rw [α3.map_add, α3.map_neg, hxy, ab_add_right_neg]
  have hf3z : f3.toFun z = A4.zero := by
    apply h4_inj
    rw [hc3 z, hα3z, g3.map_zero, α4.map_zero]
  rcases (hf23 z).mp hf3z with ⟨a2, ha2⟩
  have hg2 : g2.toFun (α2.toFun a2) = B3.zero := by
    rw [← hc2 a2, ha2, hα3z]
  rcases (hg12 (α2.toFun a2)).mp hg2 with ⟨b1, hb1⟩
  rcases h1_surj b1 with ⟨a1, ha1⟩
  have ha2_eq : f1.toFun a1 = a2 := by
    apply h2_inj
    rw [hc1 a1, ha1, hb1]
  have hz0 : z = A3.zero := by
    rw [← ha2, ← ha2_eq]
    exact (hf12 (f1.toFun a1)).mpr ⟨a1, rfl⟩
  exact (ab_sub_eq_zero_iff A3 x y).mp hz0

private theorem four_lemma_surj
    {A2 A3 A4 A5 B2 B3 B4 B5 : AbGroup}
    (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (α2 : AbHom A2 B2) (α3 : AbHom A3 B3) (α4 : AbHom A4 B4) (α5 : AbHom A5 B5)
    (hf34 : ExactAt f3 f4)
    (hg23 : ExactAt g2 g3) (hg34 : ExactAt g3 g4)
    (hc2 : CommSquare f2 α2 α3 g2) (hc3 : CommSquare f3 α3 α4 g3) (hc4 : CommSquare f4 α4 α5 g4)
    (h2_surj : Function.Surjective α2.toFun)
    (h4_surj : Function.Surjective α4.toFun)
    (h5_inj : Function.Injective α5.toFun) :
    Function.Surjective α3.toFun := by
  intro b3
  rcases h4_surj (g3.toFun b3) with ⟨a4, ha4⟩
  have hf4a4 : f4.toFun a4 = A5.zero := by
    apply h5_inj
    rw [hc4 a4, ha4, α5.map_zero]
    exact (hg34 (g3.toFun b3)).mpr ⟨b3, rfl⟩
  rcases (hf34 a4).mp hf4a4 with ⟨a3, ha3⟩
  let b3' := B3.add b3 (B3.neg (α3.toFun a3))
  have hg3b3' : g3.toFun b3' = B4.zero := by
    dsimp only [b3']
    rw [g3.map_add, g3.map_neg, ← hc3 a3, ha3, ha4, ab_add_right_neg]
  rcases (hg23 b3').mp hg3b3' with ⟨b2, hb2⟩
  rcases h2_surj b2 with ⟨a2, ha2⟩
  refine ⟨A3.add a3 (f2.toFun a2), ?_⟩
  rw [α3.map_add, hc2 a2, ha2, hb2]
  exact ab_add_sub_cancel B3 (α3.toFun a3) b3

private theorem five_lemma
    {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (α1 : AbHom A1 B1) (α2 : AbHom A2 B2) (α3 : AbHom A3 B3) (α4 : AbHom A4 B4) (α5 : AbHom A5 B5)
    (hf12 : ExactAt f1 f2) (hf23 : ExactAt f2 f3) (hf34 : ExactAt f3 f4)
    (hg12 : ExactAt g1 g2) (hg23 : ExactAt g2 g3) (hg34 : ExactAt g3 g4)
    (hc1 : CommSquare f1 α1 α2 g1) (hc2 : CommSquare f2 α2 α3 g2)
    (hc3 : CommSquare f3 α3 α4 g3) (hc4 : CommSquare f4 α4 α5 g4)
    (h1 : Function.Bijective α1.toFun) (h2 : Function.Bijective α2.toFun)
    (h4 : Function.Bijective α4.toFun) (h5 : Function.Bijective α5.toFun) :
    Function.Bijective α3.toFun :=
  ⟨four_lemma_inj f1 f2 f3 g1 g2 g3 α1 α2 α3 α4 hf12 hf23 hg12 hc1 hc2 hc3 h1.2 h2.1 h4.1,
   four_lemma_surj f2 f3 f4 g2 g3 g4 α2 α3 α4 α5 hf34 hg23 hg34 hc2 hc3 hc4 h2.2 h4.2 h5.1⟩

/-! ## Part 2: Shift Stability and Triangle Stability of `FullFaithfulPair` -/

private theorem ff_shift_right {T1 T2 : TriCat} (F : ExactFunctor T1 T2)
    {X Y : T1.Obj} (h : FullFaithfulPair F X Y) (k : Int) :
    FullFaithfulPair F X (T1.shift k Y) := by
  intro n
  rw [T1.shift_add]
  exact h (n + k)

private theorem ff_shift_left {T1 T2 : TriCat} (F : ExactFunctor T1 T2)
    {X Y : T1.Obj} (h : FullFaithfulPair F X Y) (k : Int) :
    FullFaithfulPair F (T1.shift k X) Y := by
  intro n
  have h1 := (F.shift_bij_iff X (T1.shift (n - k) Y) k).mpr (h (n - k))
  rw [T1.shift_add] at h1
  have hkn : k + (n - k) = n := by omega
  rw [hkn] at h1
  exact h1

private theorem ff_left_tri {T1 T2 : TriCat} (F : ExactFunctor T1 T2)
    {X' X X'' Y : T1.Obj} (htri : T1.DistTri X' X X'')
    (hX' : FullFaithfulPair F X' Y) (hX'' : FullFaithfulPair F X'' Y) :
    FullFaithfulPair F X Y := by
  intro n
  rcases F.contra_ladder (Y := T1.shift n Y) htri with
    ⟨f1, f2, f3, f4, g1, g2, g3, g4,
     hf12, hf23, hf34, hg12, hg23, hg34, hc1, hc2, hc3, hc4⟩
  exact five_lemma f1 f2 f3 f4 g1 g2 g3 g4 _ _ _ _ _
    hf12 hf23 hf34 hg12 hg23 hg34 hc1 hc2 hc3 hc4
    (ff_shift_left F hX' 1 n)
    (hX'' n)
    (hX' n)
    (ff_shift_left F hX'' (-1) n)

private theorem ff_right_tri {T1 T2 : TriCat} (F : ExactFunctor T1 T2)
    {X Y' Y Y'' : T1.Obj} (htri : T1.DistTri Y' Y Y'')
    (hY' : FullFaithfulPair F X Y') (hY'' : FullFaithfulPair F X Y'') :
    FullFaithfulPair F X Y := by
  intro n
  have htri_n := T1.tri_shift n htri
  rcases F.cov_ladder (X := X) htri_n with
    ⟨f1, f2, f3, f4, g1, g2, g3, g4,
     hf12, hf23, hf34, hg12, hg23, hg34, hc1, hc2, hc3, hc4⟩
  exact five_lemma f1 f2 f3 f4 g1 g2 g3 g4 _ _ _ _ _
    hf12 hf23 hf34 hg12 hg23 hg34 hc1 hc2 hc3 hc4
    (by rw [T1.shift_add]; exact hY'' (-1 + n))
    (hY' n)
    (hY'' n)
    (by rw [T1.shift_add]; exact hY' (1 + n))

/-! ## Part 3: Happel–Reiten–Smalø Four-Stage Induction Theorem -/

private theorem ff_zero_left {T1 T2 : TriCat} (F : ExactFunctor T1 T2)
    {X Y : T1.Obj} (hX : T1.IsZero X) : FullFaithfulPair F X Y := by
  intro n
  constructor
  · intro f g _
    rw [T1.zero_hom_left hX f, T1.zero_hom_left hX g]
  · intro g
    refine ⟨(T1.Hom X (T1.shift n Y)).zero, ?_⟩
    rw [(F.mapHom X (T1.shift n Y)).map_zero, T2.zero_hom_left (F.obj_zero hX) g]

private theorem ff_zero_right {T1 T2 : TriCat} (F : ExactFunctor T1 T2)
    {X Y : T1.Obj} (hY : T1.IsZero Y) : FullFaithfulPair F X Y := by
  intro n
  have hYn : T1.IsZero (T1.shift n Y) := T1.zero_shift n hY
  constructor
  · intro f g _
    rw [T1.zero_hom_right hYn f, T1.zero_hom_right hYn g]
  · intro g
    refine ⟨(T1.Hom X (T1.shift n Y)).zero, ?_⟩
    rw [(F.mapHom X (T1.shift n Y)).map_zero, T2.zero_hom_right (F.obj_zero hYn) g]

private theorem hrs_stage2_stalk_Y {T1 T2 : TriCat} (S : HRSSetup T1) (F : ExactFunctor T1 T2)
    (hbase : ∀ M N, S.YClass M → S.YClass N → FullFaithfulPair F M N)
    {X N : T1.Obj} (hX : S.ell X = 1) (hN : S.YClass N) :
    FullFaithfulPair F X N := by
  rcases S.stalk_res X hX with ⟨X', P, k, hX', hP, htri⟩
  have hrot := T1.tri_rotate htri
  exact ff_left_tri F hrot
    (ff_shift_left F (hbase P N hP hN) k)
    (ff_shift_left F (ff_shift_left F (hbase X' N hX' hN) k) 1)

private theorem hrs_stage2_stalk_stalk {T1 T2 : TriCat} (S : HRSSetup T1) (F : ExactFunctor T1 T2)
    (hbase : ∀ M N, S.YClass M → S.YClass N → FullFaithfulPair F M N)
    {X Y : T1.Obj} (hX : S.ell X = 1) (hY : S.ell Y = 1) :
    FullFaithfulPair F X Y := by
  rcases S.stalk_res Y hY with ⟨Y', Q, k, hY', hQ, htri⟩
  have hrot := T1.tri_rotate htri
  exact ff_right_tri F hrot
    (ff_shift_right F (hrs_stage2_stalk_Y S F hbase hX hQ) k)
    (ff_shift_right F (ff_shift_right F (hrs_stage2_stalk_Y S F hbase hX hY') k) 1)

private theorem hrs_stage3_all_stalk {T1 T2 : TriCat} (S : HRSSetup T1) (F : ExactFunctor T1 T2)
    (hbase : ∀ M N, S.YClass M → S.YClass N → FullFaithfulPair F M N)
    (m : Nat) : ∀ {X Y : T1.Obj}, S.ell X = m → S.ell Y = 1 → FullFaithfulPair F X Y := by
  induction m with
  | zero =>
    intro X Y hX _
    exact ff_zero_left F (S.zero_of_ell_zero X hX)
  | succ k ih =>
    cases k with
    | zero =>
      intro X Y hX hY
      exact hrs_stage2_stalk_stalk S F hbase hX hY
    | succ n =>
      intro X Y hX hY
      rcases S.len_decomp X n hX with ⟨X', X'', hX', hX'', htri⟩
      exact ff_left_tri F htri (ih hX' hY) (hrs_stage2_stalk_stalk S F hbase hX'' hY)

private theorem hrs_stage4_all_all {T1 T2 : TriCat} (S : HRSSetup T1) (F : ExactFunctor T1 T2)
    (hbase : ∀ M N, S.YClass M → S.YClass N → FullFaithfulPair F M N)
    (m : Nat) : ∀ {X Y : T1.Obj}, S.ell Y = m → FullFaithfulPair F X Y := by
  induction m with
  | zero =>
    intro X Y hY
    exact ff_zero_right F (S.zero_of_ell_zero Y hY)
  | succ k ih =>
    cases k with
    | zero =>
      intro X Y hY
      exact hrs_stage3_all_stalk S F hbase (S.ell X) rfl hY
    | succ n =>
      intro X Y hY
      rcases S.len_decomp Y n hY with ⟨Y', Y'', hY', hY'', htri⟩
      exact ff_right_tri F htri (ih hY') (hrs_stage3_all_stalk S F hbase (S.ell X) rfl hY'')

/-! ## Part 4 & 5: Graded Free `ℤ`-Module Witnesses -/

private def abZeroHom (A B : AbGroup) : AbHom A B where
  toFun _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.zero_add B.zero).symm
  map_neg _ := by
    have h := B.add_left_neg B.zero
    rw [B.add_zero] at h
    exact h.symm

private def abIdHom (A : AbGroup) : AbHom A A where
  toFun x := x
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private def abFstHom (A B : AbGroup) : AbHom (prodAbGroup A B) A where
  toFun x := x.1
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

/-- Covariant inclusion `Hom(Z, A) → Hom(Z, B)` for `B = A + C`. -/
private def covInl {Z A B C : Int → Nat} (_ : GradedSplitTri A B C) :
    AbHom (gradedHomGroup Z A) (gradedHomGroup Z B) where
  toFun f n k j := if hlt : j.1 < A n then f n k ⟨j.1, hlt⟩ else 0
  map_zero := funext fun n => funext fun k => funext fun j => by
    dsimp [gradedHomGroup]; split <;> rfl
  map_add f g := funext fun n => funext fun k => funext fun j => by
    dsimp [gradedHomGroup]; split <;> omega
  map_neg f := funext fun n => funext fun k => funext fun j => by
    dsimp [gradedHomGroup]; split <;> omega

/-- Covariant projection `Hom(Z, B) → Hom(Z, C)` for `B = A + C`. -/
private def covProj {Z A B C : Int → Nat} (h : GradedSplitTri A B C) :
    AbHom (gradedHomGroup Z B) (gradedHomGroup Z C) where
  toFun g n k j := g n k ⟨A n + j.1, by have := h n; omega⟩
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private theorem covInl_exact_zero {Z A B C : Int → Nat} (h : GradedSplitTri A B C) :
    ExactAt (abZeroHom (gradedHomGroup Z C) (gradedHomGroup Z A)) (covInl h) := by
  intro f
  constructor
  · intro hf
    refine ⟨(gradedHomGroup Z C).zero, ?_⟩
    funext n k j
    have h1 := congrFun (congrFun (congrFun hf n) k) ⟨j.1, by have := h n; omega⟩
    dsimp [covInl, gradedHomGroup, abZeroHom] at h1 ⊢
    rw [if_pos j.isLt] at h1
    exact h1.symm
  · rintro ⟨_, rfl⟩
    exact (covInl h).map_zero

private theorem covInl_covProj_exact {Z A B C : Int → Nat} (h : GradedSplitTri A B C) :
    ExactAt (covInl (Z := Z) h) (covProj (Z := Z) h) := by
  intro g
  constructor
  · intro hg
    refine ⟨fun n k j => g n k ⟨j.1, by have := h n; omega⟩, ?_⟩
    funext n k j
    dsimp [covInl]
    by_cases hlt : j.1 < A n
    · rw [if_pos hlt]
    · rw [if_neg hlt]
      have h1 := congrFun (congrFun (congrFun hg n) k) ⟨j.1 - A n, by have := h n; omega⟩
      dsimp [covProj, gradedHomGroup] at h1
      have hidx : (⟨A n + (j.1 - A n), by have := h n; omega⟩ : Fin (B n)) = j :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at h1
      exact h1.symm
  · rintro ⟨f, rfl⟩
    funext n k j
    dsimp [covProj, covInl, gradedHomGroup]
    have hnot : ¬ (A n + j.1 < A n) := by omega
    rw [dif_neg hnot]

private theorem covProj_exact_zero {Z A B C : Int → Nat} (h : GradedSplitTri A B C) :
    ExactAt (covProj h) (abZeroHom (gradedHomGroup Z C) (gradedHomGroup Z A)) := by
  intro f
  constructor
  · intro _
    refine ⟨fun n k j => if hlt : j.1 < A n then 0 else f n k ⟨j.1 - A n, by have := h n; omega⟩, ?_⟩
    funext n k j
    dsimp [covProj]
    have hnot : ¬ (A n + j.1 < A n) := by omega
    rw [dif_neg hnot]
    have hidx : (⟨A n + j.1 - A n, by have := h n; omega⟩ : Fin (C n)) = j := Fin.ext (by dsimp; omega)
    rw [hidx]
  · intro _; rfl

/-- Contravariant inclusion `Hom(C, Z) → Hom(B, Z)` for `B = A + C`. -/
private def contraInl {A B C Z : Int → Nat} (h : GradedSplitTri A B C) :
    AbHom (gradedHomGroup C Z) (gradedHomGroup B Z) where
  toFun f n i j := if hlt : i.1 < A n then 0 else f n ⟨i.1 - A n, by have := h n; omega⟩ j
  map_zero := funext fun n => funext fun i => funext fun j => by
    dsimp [gradedHomGroup]; split <;> rfl
  map_add f g := funext fun n => funext fun i => funext fun j => by
    dsimp [gradedHomGroup]; split <;> omega
  map_neg f := funext fun n => funext fun i => funext fun j => by
    dsimp [gradedHomGroup]; split <;> omega

/-- Contravariant projection `Hom(B, Z) → Hom(A, Z)` for `B = A + C`. -/
private def contraProj {A B C Z : Int → Nat} (h : GradedSplitTri A B C) :
    AbHom (gradedHomGroup B Z) (gradedHomGroup A Z) where
  toFun g n i j := g n ⟨i.1, by have := h n; omega⟩ j
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

private theorem contraInl_exact_zero {A B C Z : Int → Nat} (h : GradedSplitTri A B C) :
    ExactAt (abZeroHom (gradedHomGroup A Z) (gradedHomGroup C Z)) (contraInl h) := by
  intro f
  constructor
  · intro hf
    refine ⟨(gradedHomGroup A Z).zero, ?_⟩
    funext n i j
    have h1 := congrFun (congrFun (congrFun hf n) ⟨A n + i.1, by have := h n; omega⟩) j
    dsimp [contraInl, gradedHomGroup, abZeroHom] at h1 ⊢
    have hnot : ¬ (A n + i.1 < A n) := by omega
    rw [dif_neg hnot] at h1
    have hidx : (⟨A n + i.1 - A n, by have := h n; omega⟩ : Fin (C n)) = i := Fin.ext (by dsimp; omega)
    rw [hidx] at h1
    exact h1.symm
  · rintro ⟨_, rfl⟩
    exact (contraInl h).map_zero

private theorem contraInl_contraProj_exact {A B C Z : Int → Nat} (h : GradedSplitTri A B C) :
    ExactAt (contraInl (Z := Z) h) (contraProj (Z := Z) h) := by
  intro g
  constructor
  · intro hg
    refine ⟨fun n i j => g n ⟨A n + i.1, by have := h n; omega⟩ j, ?_⟩
    funext n i j
    dsimp [contraInl]
    by_cases hlt : i.1 < A n
    · rw [dif_pos hlt]
      have h1 := congrFun (congrFun (congrFun hg n) ⟨i.1, hlt⟩) j
      dsimp [contraProj, gradedHomGroup] at h1
      exact h1.symm
    · rw [dif_neg hlt]
      have hidx : (⟨A n + (i.1 - A n), by have := h n; omega⟩ : Fin (B n)) = i :=
        Fin.ext (by dsimp; omega)
      rw [hidx]
  · rintro ⟨f, rfl⟩
    funext n i j
    dsimp [contraProj, contraInl, gradedHomGroup]
    rw [dif_pos i.isLt]

private theorem contraProj_exact_zero {A B C Z : Int → Nat} (h : GradedSplitTri A B C) :
    ExactAt (contraProj h) (abZeroHom (gradedHomGroup A Z) (gradedHomGroup C Z)) := by
  intro f
  constructor
  · intro _
    refine ⟨fun n i j => if hlt : i.1 < A n then f n ⟨i.1, hlt⟩ j else 0, ?_⟩
    funext n i j
    dsimp [contraProj]
    rw [if_pos i.isLt]
  · intro _; rfl

private theorem exact_zero_right_of_surj {A B C D : AbGroup}
    (f : AbHom A B) (hf : ExactAt f (abZeroHom B C)) :
    ExactAt f (abZeroHom B D) := by
  intro b
  exact ⟨fun _ => (hf b).mp rfl, fun _ => rfl⟩

private theorem exact_zero_left_of_inj {A B C D : AbGroup}
    (g : AbHom B C) (hg : ExactAt (abZeroHom A B) g) :
    ExactAt (abZeroHom D B) g := by
  intro b
  constructor
  · intro hgb
    rcases (hg b).mp hgb with ⟨_, rfl⟩
    exact ⟨D.zero, rfl⟩
  · rintro ⟨_, rfl⟩
    exact g.map_zero

private theorem graded_contra_seq {X' X X'' Y : gradedTriCat.Obj}
    (htri : gradedTriCat.DistTri X' X X'') :
    ∃ (f1 : AbHom (gradedTriCat.Hom (gradedTriCat.shift 1 X') Y) (gradedTriCat.Hom X'' Y))
      (f2 : AbHom (gradedTriCat.Hom X'' Y) (gradedTriCat.Hom X Y))
      (f3 : AbHom (gradedTriCat.Hom X Y) (gradedTriCat.Hom X' Y))
      (f4 : AbHom (gradedTriCat.Hom X' Y) (gradedTriCat.Hom (gradedTriCat.shift (-1) X'') Y)),
      ExactAt f1 f2 ∧ ExactAt f2 f3 ∧ ExactAt f3 f4 := by
  rcases htri with h1 | h2 | h3
  · -- X = X' + X''
    exact ⟨abZeroHom _ _, contraInl h1, contraProj h1, abZeroHom _ _,
      exact_zero_left_of_inj _ (contraInl_exact_zero h1),
      contraInl_contraProj_exact h1,
      exact_zero_right_of_surj _ (contraProj_exact_zero h1)⟩
  · -- X' = X''[-1] + X, so X'[1] = X'' + X[1]
    have h2' : GradedSplitTri X'' (gradedTriCat.shift 1 X') (gradedTriCat.shift 1 X) := by
      intro n
      have := h2 (n + 1)
      dsimp [gradedTriCat] at this ⊢
      have hn : n + 1 - 1 = n := by omega
      rw [hn] at this
      exact this
    have h2'' : GradedSplitTri (gradedTriCat.shift (-1) X'') X' X := by
      intro n
      have := h2 n
      dsimp [gradedTriCat] at this ⊢
      have hn : n + -1 = n - 1 := by omega
      rw [hn]
      exact this
    exact ⟨contraProj h2', abZeroHom _ _, contraInl h2'', contraProj h2'',
      exact_zero_right_of_surj _ (contraProj_exact_zero h2'),
      exact_zero_left_of_inj _ (contraInl_exact_zero h2''),
      contraInl_contraProj_exact h2''⟩
  · -- X'' = X + X'[1], so X''[-1] = X[-1] + X'
    have h3' : GradedSplitTri X X'' (gradedTriCat.shift 1 X') := h3
    have h3'' : GradedSplitTri (gradedTriCat.shift (-1) X) (gradedTriCat.shift (-1) X'') X' := by
      intro n
      have := h3 (n - 1)
      dsimp [gradedTriCat] at this ⊢
      have hn1 : n + -1 = n - 1 := by omega
      have hn2 : n - 1 + 1 = n := by omega
      rw [hn2] at this
      rw [hn1]
      exact this
    exact ⟨contraInl h3', contraProj h3', abZeroHom _ _, contraInl h3'',
      contraInl_contraProj_exact h3',
      exact_zero_right_of_surj _ (contraProj_exact_zero h3'),
      exact_zero_left_of_inj _ (contraInl_exact_zero h3'')⟩

private theorem graded_cov_seq {X Y' Y Y'' : gradedTriCat.Obj}
    (htri : gradedTriCat.DistTri Y' Y Y'') :
    ∃ (f1 : AbHom (gradedTriCat.Hom X (gradedTriCat.shift (-1) Y'')) (gradedTriCat.Hom X Y'))
      (f2 : AbHom (gradedTriCat.Hom X Y') (gradedTriCat.Hom X Y))
      (f3 : AbHom (gradedTriCat.Hom X Y) (gradedTriCat.Hom X Y''))
      (f4 : AbHom (gradedTriCat.Hom X Y'') (gradedTriCat.Hom X (gradedTriCat.shift 1 Y'))),
      ExactAt f1 f2 ∧ ExactAt f2 f3 ∧ ExactAt f3 f4 := by
  rcases htri with h1 | h2 | h3
  · -- Y = Y' + Y''
    exact ⟨abZeroHom _ _, covInl h1, covProj h1, abZeroHom _ _,
      exact_zero_left_of_inj _ (covInl_exact_zero h1),
      covInl_covProj_exact h1,
      exact_zero_right_of_surj _ (covProj_exact_zero h1)⟩
  · -- Y' = Y''[-1] + Y, so Y'[1] = Y'' + Y[1]
    have h2' : GradedSplitTri (gradedTriCat.shift (-1) Y'') Y' Y := by
      intro n
      have := h2 n
      dsimp [gradedTriCat] at this ⊢
      have hn : n + -1 = n - 1 := by omega
      rw [hn]; exact this
    have h2'' : GradedSplitTri Y'' (gradedTriCat.shift 1 Y') (gradedTriCat.shift 1 Y) := by
      intro n
      have := h2 (n + 1)
      dsimp [gradedTriCat] at this ⊢
      have hn : n + 1 - 1 = n := by omega
      rw [hn] at this; exact this
    exact ⟨covInl h2', covProj h2', abZeroHom _ _, covInl h2'',
      covInl_covProj_exact h2',
      exact_zero_right_of_surj _ (covProj_exact_zero h2'),
      exact_zero_left_of_inj _ (covInl_exact_zero h2'')⟩
  · -- Y'' = Y + Y'[1], so Y''[-1] = Y[-1] + Y'
    have h3' : GradedSplitTri (gradedTriCat.shift (-1) Y) (gradedTriCat.shift (-1) Y'') Y' := by
      intro n
      have := h3 (n - 1)
      dsimp [gradedTriCat] at this ⊢
      have hn1 : n + -1 = n - 1 := by omega
      have hn2 : n - 1 + 1 = n := by omega
      rw [hn2] at this
      rw [hn1]
      exact this
    have h3'' : GradedSplitTri Y Y'' (gradedTriCat.shift 1 Y') := h3
    exact ⟨covProj h3', abZeroHom _ _, covInl h3'', covProj h3'',
      exact_zero_right_of_surj _ (covProj_exact_zero h3'),
      exact_zero_left_of_inj _ (covInl_exact_zero h3''),
      covInl_covProj_exact h3''⟩

private def idGradedFunctor : ExactFunctor gradedTriCat gradedTriCat where
  obj X := X
  obj_shift _ _ := rfl
  obj_zero h := h
  mapHom X Y := abIdHom (gradedTriCat.Hom X Y)
  shift_bij_iff _ _ _ := ⟨fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩,
    fun _ => ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩⟩
  contra_ladder htri := by
    rcases graded_contra_seq htri with ⟨f1, f2, f3, f4, h12, h23, h34⟩
    exact ⟨f1, f2, f3, f4, f1, f2, f3, f4, h12, h23, h34, h12, h23, h34,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  cov_ladder htri := by
    rcases graded_cov_seq htri with ⟨f1, f2, f3, f4, h12, h23, h34⟩
    exact ⟨f1, f2, f3, f4, f1, f2, f3, f4, h12, h23, h34, h12, h23, h34,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private def prodAbHom {A1 A2 B1 B2 : AbGroup} (f1 : AbHom A1 B1) (f2 : AbHom A2 B2) :
    AbHom (prodAbGroup A1 A2) (prodAbGroup B1 B2) where
  toFun x := (f1.toFun x.1, f2.toFun x.2)
  map_zero := Prod.ext f1.map_zero f2.map_zero
  map_add x y := Prod.ext (f1.map_add x.1 y.1) (f2.map_add x.2 y.2)
  map_neg x := Prod.ext (f1.map_neg x.1) (f2.map_neg x.2)

private theorem prodAbHom_exact {A1 A2 B1 B2 C1 C2 : AbGroup}
    {f1 : AbHom A1 B1} {g1 : AbHom B1 C1} (h1 : ExactAt f1 g1)
    {f2 : AbHom A2 B2} {g2 : AbHom B2 C2} (h2 : ExactAt f2 g2) :
    ExactAt (prodAbHom f1 f2) (prodAbHom g1 g2) := by
  rintro ⟨b1, b2⟩
  constructor
  · intro h
    have h1' : g1.toFun b1 = C1.zero := congrArg Prod.fst h
    have h2' : g2.toFun b2 = C2.zero := congrArg Prod.snd h
    rcases (h1 b1).mp h1' with ⟨a1, ha1⟩
    rcases (h2 b2).mp h2' with ⟨a2, ha2⟩
    exact ⟨(a1, a2), Prod.ext ha1 ha2⟩
  · rintro ⟨⟨a1, a2⟩, h⟩
    have h1' : f1.toFun a1 = b1 := congrArg Prod.fst h
    have h2' : f2.toFun a2 = b2 := congrArg Prod.snd h
    exact Prod.ext ((h1 b1).mpr ⟨a1, h1'⟩) ((h2 b2).mpr ⟨a2, h2'⟩)

private def fstGradedFunctor :
    ExactFunctor (prodTriCat gradedTriCat gradedTriCat) gradedTriCat where
  obj X := X.1
  obj_shift _ _ := rfl
  obj_zero h := h.1
  mapHom X Y := abFstHom (gradedTriCat.Hom X.1 Y.1) (gradedTriCat.Hom X.2 Y.2)
  shift_bij_iff X Y k := by
    rcases X with ⟨X1, X2⟩
    rcases Y with ⟨Y1, Y2⟩
    have hiff : ∀ (A B : AbGroup),
        Function.Bijective (abFstHom A B).toFun ↔ ∀ y : B.Carrier, y = B.zero := by
      intro A B
      constructor
      · intro hbij y
        have h1 : (abFstHom A B).toFun (A.zero, y) = (abFstHom A B).toFun (A.zero, B.zero) := rfl
        exact congrArg Prod.snd (hbij.1 h1)
      · intro hsub
        exact ⟨fun x y h => Prod.ext h ((hsub x.2).trans (hsub y.2).symm),
               fun a => ⟨(a, B.zero), rfl⟩⟩
    have hzero_iff : ∀ (A B : gradedTriCat.Obj),
        (∀ f : (gradedHomGroup A B).Carrier, f = (gradedHomGroup A B).zero) ↔
        ∀ n : Int, A n = 0 ∨ B n = 0 := by
      intro A B
      constructor
      · intro hall n
        by_cases hA : A n = 0
        · exact Or.inl hA
        · by_cases hB : B n = 0
          · exact Or.inr hB
          · exfalso
            let f : (gradedHomGroup A B).Carrier := fun m _ _ => if m = n then 1 else 0
            have hf := congrFun (congrFun (congrFun (hall f) n) ⟨0, by omega⟩) ⟨0, by omega⟩
            dsimp [f, gradedHomGroup] at hf
            rw [if_pos rfl] at hf
            omega
      · intro hor f
        funext n i j
        rcases hor n with hA | hB
        · exact absurd i.isLt (by omega)
        · exact absurd j.isLt (by omega)
    change Function.Bijective (abFstHom (gradedHomGroup (fun n => X1 (n + k)) (fun n => Y1 (n + k))) (gradedHomGroup (fun n => X2 (n + k)) (fun n => Y2 (n + k)))).toFun ↔ Function.Bijective (abFstHom (gradedHomGroup X1 Y1) (gradedHomGroup X2 Y2)).toFun
    rw [hiff, hiff]
    have hmid : (∀ n : Int, X2 (n + k) = 0 ∨ Y2 (n + k) = 0) ↔ ∀ n : Int, X2 n = 0 ∨ Y2 n = 0 := by
      constructor
      · intro h n
        have h1 := h (n - k)
        have hnk : n - k + k = n := by omega
        rw [hnk] at h1; exact h1
      · intro h n; exact h (n + k)
    exact (hzero_iff (fun n => X2 (n + k)) (fun n => Y2 (n + k))).trans (hmid.trans (hzero_iff X2 Y2).symm)

  contra_ladder htri := by
    rcases graded_contra_seq htri.1 with ⟨f1, f2, f3, f4, h12, h23, h34⟩
    rcases graded_contra_seq htri.2 with ⟨f1', f2', f3', f4', h12', h23', h34'⟩
    exact ⟨prodAbHom f1 f1', prodAbHom f2 f2', prodAbHom f3 f3', prodAbHom f4 f4',
      f1, f2, f3, f4,
      prodAbHom_exact h12 h12', prodAbHom_exact h23 h23', prodAbHom_exact h34 h34',
      h12, h23, h34,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  cov_ladder htri := by
    rcases graded_cov_seq htri.1 with ⟨f1, f2, f3, f4, h12, h23, h34⟩
    rcases graded_cov_seq htri.2 with ⟨f1', f2', f3', f4', h12', h23', h34'⟩
    exact ⟨prodAbHom f1 f1', prodAbHom f2 f2', prodAbHom f3 f3', prodAbHom f4 f4',
      f1, f2, f3, f4,
      prodAbHom_exact h12 h12', prodAbHom_exact h23 h23', prodAbHom_exact h34 h34',
      h12, h23, h34,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

private theorem stalkZero_hom_nonzero :
    ∃ f : (gradedTriCat.Hom stalkZero stalkZero).Carrier,
      f ≠ (gradedTriCat.Hom stalkZero stalkZero).zero := by
  refine ⟨fun n _ _ => if n = 0 then 1 else 0, ?_⟩
  intro h
  have h1 := congrFun (congrFun (congrFun h 0) ⟨0, by dsimp [stalkZero]; omega⟩)
    ⟨0, by dsimp [stalkZero]; omega⟩
  dsimp [gradedTriCat, gradedHomGroup] at h1
  omega

private theorem main_proof : type_of% @OMA.S_mo_209006.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 f1 f2 f3 f4 g1 g2 g3 g4 α1 α2 α3 α4 α5
      hf12 hf23 hf34 hg12 hg23 hg34 hc1 hc2 hc3 hc4 h1 h2 h4 h5
    exact five_lemma f1 f2 f3 f4 g1 g2 g3 g4 α1 α2 α3 α4 α5
      hf12 hf23 hf34 hg12 hg23 hg34 hc1 hc2 hc3 hc4 h1 h2 h4 h5
  · intro T1 T2 F
    exact ⟨fun htri h1 h2 => ff_left_tri F htri h1 h2,
           fun htri h1 h2 => ff_right_tri F htri h1 h2⟩
  · intro T1 T2 S F hbase X Y
    exact hrs_stage4_all_all S F hbase (S.ell Y) rfl
  · refine ⟨idGradedFunctor, stalkZero_hom_nonzero, ?_⟩
    intro n
    exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · refine ⟨fstGradedFunctor, fun X => X.2 = zeroObj, rfl, ?_, ?_⟩
    · intro M N hM hN n
      constructor
      · intro f g hfg
        refine Prod.ext hfg ?_
        have hNz : gradedTriCat.IsZero (gradedTriCat.shift n N.2) := by
          rw [hN]; intro m; rfl
        rw [gradedTriCat.zero_hom_right hNz f.2, gradedTriCat.zero_hom_right hNz g.2]
      · intro a
        exact ⟨(a, (gradedTriCat.Hom M.2 (gradedTriCat.shift n N.2)).zero), rfl⟩
    · intro hbij
      rcases stalkZero_hom_nonzero with ⟨f, hf⟩
      have heq : (fstGradedFunctor.mapHom (zeroObj, stalkZero) (zeroObj, stalkZero)).toFun
          ((gradedTriCat.Hom zeroObj zeroObj).zero, f) =
        (fstGradedFunctor.mapHom (zeroObj, stalkZero) (zeroObj, stalkZero)).toFun
          ((gradedTriCat.Hom zeroObj zeroObj).zero, (gradedTriCat.Hom stalkZero stalkZero).zero) := rfl
      exact hf (congrArg Prod.snd (hbij.1 heq))

end OMA.P_mo_209006

theorem OMA.solution : type_of% @OMA.S_mo_209006.main :=
  OMA.P_mo_209006.main_proof
