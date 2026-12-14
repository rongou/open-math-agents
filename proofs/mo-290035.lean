import OMAStatements.S_mo_290035

namespace OMA.P_mo_290035

open OMA.S_mo_290035

/-!
# Proof of MO 290035: Bar Construction and the Barr–Beck Theorem

Self-contained proof (zero extra imports beyond
`OMAStatements.S_mo_290035`) of all four parts of `OMA.S_mo_290035.main`.
-/

/-! ## Section 1: Transport & Left-Tensored Action Helpers -/

private theorem cat_eqToHom_symm_right {C : Cat} {a b : C.Obj} (h : a = b) :
    C.comp (Cat.eqToHom h) (Cat.eqToHom h.symm) = C.id b := by
  cases h; exact C.id_comp _

private theorem cat_heq_to_eqToHom {C : Cat} {a1 a2 b1 b2 : C.Obj}
    {f : C.Hom a1 b1} {g : C.Hom a2 b2} (h1 : a1 = a2) (h2 : b1 = b2) (h : HEq f g) :
    C.comp (Cat.eqToHom h2) f = C.comp g (Cat.eqToHom h1) := by
  cases h1; cases h2; cases eq_of_heq h; dsimp only [Cat.eqToHom]; rw [C.id_comp, C.comp_id]

private theorem cat_heq_sandwich {C : Cat} {a1 a2 a3 b1 b2 : C.Obj}
    {f : C.Hom a1 b1} {g : C.Hom a2 b2} (h : HEq f g)
    (h1 : a3 = a1) (h2 : b2 = b1) (h3 : a3 = a2) :
    C.comp f (Cat.eqToHom h1) = C.comp (Cat.eqToHom h2) (C.comp g (Cat.eqToHom h3)) := by
  cases h1; cases h2; cases h3; cases eq_of_heq h
  dsimp only [Cat.eqToHom]; rw [C.id_comp, C.comp_id]

private theorem func_eq {C D : Cat} {F G : Func C D}
    (ho : F.onObj = G.onObj)
    (hh : ∀ {x y : C.Obj} (f : C.Hom x y), HEq (F.onHom f) (G.onHom f)) : F = G := by
  cases F; cases G
  dsimp only at ho hh
  subst ho
  congr 1
  funext x y f
  exact eq_of_heq (hh f)

private theorem lmodHom_ext {A : StrictMonCat} {L : LeftTensored A} {T : AlgObj A}
    {M N : LModObj L T} {f g : LModHom M N} (h : f.hom = g.hom) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private theorem actHom_eqToHom_left {A : StrictMonCat} (L : LeftTensored A)
    {a1 a2 : A.cat.Obj} (h : a1 = a2) (X : L.cat.Obj) :
    L.actHom (Cat.eqToHom h) (L.cat.id X) = Cat.eqToHom (congrArg (fun a => L.actObj a X) h) := by
  cases h; exact L.act_id _ _

private theorem actHom_eqToHom_right {A : StrictMonCat} (L : LeftTensored A)
    (a : A.cat.Obj) {x1 x2 : L.cat.Obj} (h : x1 = x2) :
    L.actHom (A.cat.id a) (Cat.eqToHom h) = Cat.eqToHom (congrArg (L.actObj a) h) := by
  cases h; exact L.act_id _ _

private theorem actHom_id_comp_right {A : StrictMonCat} (L : LeftTensored A)
    (a : A.cat.Obj) {x y z : L.cat.Obj} (g : L.cat.Hom y z) (f : L.cat.Hom x y) :
    L.actHom (A.cat.id a) (L.cat.comp g f) =
      L.cat.comp (L.actHom (A.cat.id a) g) (L.actHom (A.cat.id a) f) := by
  rw [← L.act_comp, A.cat.id_comp]

private theorem actHom_comp_eq {A : StrictMonCat} (L : LeftTensored A) (a : A.cat.Obj)
    {x y1 y2 z : L.cat.Obj} {g1 : L.cat.Hom y1 z} {f1 : L.cat.Hom x y1}
    {g2 : L.cat.Hom y2 z} {f2 : L.cat.Hom x y2}
    (h : L.cat.comp g1 f1 = L.cat.comp g2 f2) :
    L.cat.comp (L.actHom (A.cat.id a) g1) (L.actHom (A.cat.id a) f1) =
      L.cat.comp (L.actHom (A.cat.id a) g2) (L.actHom (A.cat.id a) f2) := by
  rw [← actHom_id_comp_right, ← actHom_id_comp_right, h]

private theorem actHom_comp_id_eq {A : StrictMonCat} (L : LeftTensored A) (a : A.cat.Obj)
    {x y : L.cat.Obj} {g : L.cat.Hom y x} {f : L.cat.Hom x y}
    (h : L.cat.comp g f = L.cat.id x) :
    L.cat.comp (L.actHom (A.cat.id a) g) (L.actHom (A.cat.id a) f) =
      L.cat.id (L.actObj a x) := by
  rw [← actHom_id_comp_right, h, L.act_id]

private theorem actHom_exchange {A : StrictMonCat} (L : LeftTensored A)
    {a1 a2 : A.cat.Obj} {x1 x2 : L.cat.Obj}
    (f : A.cat.Hom a1 a2) (g : L.cat.Hom x1 x2) :
    L.cat.comp (L.actHom f (L.cat.id x2)) (L.actHom (A.cat.id a1) g) =
      L.cat.comp (L.actHom (A.cat.id a2) g) (L.actHom f (L.cat.id x1)) := by
  rw [← L.act_comp, ← L.act_comp, A.cat.comp_id, A.cat.id_comp, L.cat.id_comp, L.cat.comp_id]

/-! ## Section 2: Elementary Bar Operations `mulOp` and `unitOp` -/

/-- Canonical multiplication `T ▷ (T ▷ X) → T ▷ X` (definitionally `(freeLMod L T X).act`). -/
private def mulOp {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (X : L.cat.Obj) :
    L.cat.Hom (L.actObj T.carrier (L.actObj T.carrier X)) (L.actObj T.carrier X) :=
  L.cat.comp (L.actHom T.μ (L.cat.id X)) (Cat.eqToHom (L.act_assoc T.carrier T.carrier X).symm)

/-- Canonical unit insertion `X → T ▷ X`. -/
private def unitOp {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (X : L.cat.Obj) :
    L.cat.Hom X (L.actObj T.carrier X) :=
  L.cat.comp (L.actHom T.η (L.cat.id X)) (Cat.eqToHom (L.act_unit X).symm)

private theorem mulOp_nat {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A)
    {X Y : L.cat.Obj} (f : L.cat.Hom X Y) :
    L.cat.comp (mulOp L T Y) (L.actHom (A.cat.id T.carrier) (L.actHom (A.cat.id T.carrier) f)) =
      L.cat.comp (L.actHom (A.cat.id T.carrier) f) (mulOp L T X) := by
  dsimp only [mulOp]
  have hheq := L.actHom_assoc (A.cat.id T.carrier) (A.cat.id T.carrier) f
  rw [A.tensor_id] at hheq
  have hcomm := cat_heq_to_eqToHom
    (L.act_assoc T.carrier T.carrier X).symm
    (L.act_assoc T.carrier T.carrier Y).symm hheq.symm
  rw [← L.cat.comp_assoc, hcomm, L.cat.comp_assoc, actHom_exchange, ← L.cat.comp_assoc]

private theorem unitOp_nat {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A)
    {X Y : L.cat.Obj} (f : L.cat.Hom X Y) :
    L.cat.comp (L.actHom (A.cat.id T.carrier) f) (unitOp L T X) =
      L.cat.comp (unitOp L T Y) f := by
  dsimp only [unitOp]
  have hheq := L.actHom_unit f
  have hcomm := cat_heq_to_eqToHom (L.act_unit X).symm (L.act_unit Y).symm hheq.symm
  rw [L.cat.comp_assoc, ← actHom_exchange, ← L.cat.comp_assoc, ← hcomm, L.cat.comp_assoc]

private theorem mulOp_assoc {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (X : L.cat.Obj) :
    L.cat.comp (mulOp L T X) (mulOp L T (L.actObj T.carrier X)) =
      L.cat.comp (mulOp L T X) (L.actHom (A.cat.id T.carrier) (mulOp L T X)) := by
  have ha :
      L.cat.comp (mulOp L T X) (L.actHom T.μ (L.cat.id (L.actObj T.carrier X))) =
        L.cat.comp (mulOp L T X)
          (L.cat.comp (L.actHom (A.cat.id T.carrier) (mulOp L T X))
            (Cat.eqToHom (L.act_assoc T.carrier T.carrier (L.actObj T.carrier X)))) :=
    (freeLMod L T X).act_assoc
  have hstep := congrArg
    (fun u => L.cat.comp u (Cat.eqToHom (L.act_assoc T.carrier T.carrier (L.actObj T.carrier X)).symm))
    ha
  rw [← L.cat.comp_assoc, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
      cat_eqToHom_symm_right, L.cat.comp_id] at hstep
  exact hstep

private theorem mulOp_unitOp_left {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (X : L.cat.Obj) :
    L.cat.comp (mulOp L T X) (unitOp L T (L.actObj T.carrier X)) =
      L.cat.id (L.actObj T.carrier X) := by
  have hu :
      L.cat.comp (mulOp L T X) (L.actHom T.η (L.cat.id (L.actObj T.carrier X))) =
        Cat.eqToHom (L.act_unit (L.actObj T.carrier X)) :=
    (freeLMod L T X).act_unit
  have hstep := congrArg (fun u => L.cat.comp u (Cat.eqToHom (L.act_unit (L.actObj T.carrier X)).symm)) hu
  rw [← L.cat.comp_assoc, cat_eqToHom_symm_right] at hstep
  exact hstep

private theorem mulOp_unitOp_right {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (X : L.cat.Obj) :
    L.cat.comp (mulOp L T X) (L.actHom (A.cat.id T.carrier) (unitOp L T X)) =
      L.cat.id (L.actObj T.carrier X) := by
  dsimp only [mulOp, unitOp]
  rw [actHom_id_comp_right, actHom_eqToHom_right]
  have hr := congrArg (fun u => L.actHom u (L.cat.id X)) T.unit_right
  have h1 : L.actHom (A.cat.comp T.μ (A.tensorHom (A.cat.id T.carrier) T.η)) (L.cat.id X) =
      L.cat.comp (L.actHom T.μ (L.cat.id X))
        (L.actHom (A.tensorHom (A.cat.id T.carrier) T.η) (L.cat.id X)) := by
    rw [← L.act_comp, L.cat.id_comp]
  rw [h1, actHom_eqToHom_left] at hr
  have hheq := L.actHom_assoc (A.cat.id T.carrier) T.η (L.cat.id X)
  have hsand := cat_heq_sandwich hheq
    (congrArg (fun a => L.actObj a X) (A.unit_right T.carrier).symm)
    (L.act_assoc T.carrier T.carrier X).symm
    (congrArg (L.actObj T.carrier) (L.act_unit X).symm)
  rw [← L.cat.comp_assoc (L.actHom T.μ (L.cat.id X)),
      ← hsand, L.cat.comp_assoc, hr, cat_eqToHom_symm_right]

private theorem mAct_mulOp {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    L.cat.comp M.act (mulOp L T M.carrier) =
      L.cat.comp M.act (L.actHom (A.cat.id T.carrier) M.act) := by
  have ha := M.act_assoc
  have hstep := congrArg (fun u => L.cat.comp u (Cat.eqToHom (L.act_assoc T.carrier T.carrier M.carrier).symm)) ha
  rw [← L.cat.comp_assoc, ← L.cat.comp_assoc, ← L.cat.comp_assoc,
      cat_eqToHom_symm_right, L.cat.comp_id] at hstep
  exact hstep

private theorem mAct_unitOp {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    L.cat.comp M.act (unitOp L T M.carrier) = L.cat.id M.carrier := by
  have hu := M.act_unit
  have hstep := congrArg (fun u => L.cat.comp u (Cat.eqToHom (L.act_unit M.carrier).symm)) hu
  rw [← L.cat.comp_assoc, cat_eqToHom_symm_right] at hstep
  exact hstep

/-! ## Section 3: Part 1 — Isomorphism `BMod_{T, *}(leftToBitensored L) ≅ LMod_T(L)` -/

private def lmodToBModTerm {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A)
    (M : LModObj L T) : BModObj (leftToBitensored L) T termAlg where
  lmod := M
  ract := L.cat.id M.carrier
  ract_assoc := by
    change L.cat.comp (L.cat.id M.carrier) (L.cat.id M.carrier) =
      L.cat.comp (L.cat.id M.carrier) (L.cat.comp (L.cat.id M.carrier) (L.cat.id M.carrier))
    rw [L.cat.id_comp, L.cat.id_comp]
  ract_unit := by
    change L.cat.comp (L.cat.id M.carrier) (L.cat.id M.carrier) = L.cat.id M.carrier
    exact L.cat.id_comp _
  bimod_compat := by
    change L.cat.comp (L.cat.id M.carrier) M.act =
      L.cat.comp M.act (L.cat.comp (L.actHom (A.cat.id T.carrier) (L.cat.id M.carrier))
        (L.cat.id (L.actObj T.carrier M.carrier)))
    rw [L.act_id, L.cat.id_comp, L.cat.id_comp, L.cat.comp_id]

private theorem bmodTerm_ract_eq_id {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A)
    (M : BModObj (leftToBitensored L) T termAlg) :
    M.ract = L.cat.id M.lmod.carrier :=
  (L.cat.comp_id M.ract).symm.trans M.ract_unit

private theorem lmodToBModTerm_inv {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A)
    (M : BModObj (leftToBitensored L) T termAlg) :
    lmodToBModTerm L T M.lmod = M := by
  have hra : M.ract = L.cat.id M.lmod.carrier := bmodTerm_ract_eq_id L T M
  cases M with
  | mk lm ra ra_a ra_u bc =>
    dsimp only at hra
    subst hra
    rfl

private def bmodTermIso {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) :
    CatIso (BModCat (leftToBitensored L) T termAlg) (LModCat L T) where
  toFunc := {
    onObj := fun M => M.lmod
    onHom := fun f => f.lhom
    onId := fun _ => rfl
    onComp := fun _ _ => rfl
  }
  invFunc := {
    onObj := fun (M : LModObj L T) => lmodToBModTerm L T M
    onHom := fun {M N : LModObj L T} (f : LModHom M N) => {
      lhom := f
      rcomm := (L.cat.comp_id f.hom).trans (L.cat.id_comp f.hom).symm
    }
    onId := fun _ => rfl
    onComp := fun _ _ => rfl
  }
  left_inv := by
    apply func_eq
    · exact funext (lmodToBModTerm_inv L T)
    · intro M N f
      have hM : M.ract = L.cat.id M.lmod.carrier := bmodTerm_ract_eq_id L T M
      have hN : N.ract = L.cat.id N.lmod.carrier := bmodTerm_ract_eq_id L T N
      cases M with | mk lmM raM _ _ _ =>
      cases N with | mk lmN raN _ _ _ =>
      dsimp only at hM hN
      subst hM; subst hN
      cases f
      exact HEq.rfl
  right_inv := rfl

private theorem part1_bmod_iso :
    ∀ (A : StrictMonCat) (L : LeftTensored A) (T : AlgObj A),
      ∃ iso : CatIso (BModCat (leftToBitensored L) T termAlg) (LModCat L T),
        Func.comp (forgetLMod L T) iso.toFunc = forgetBMod (leftToBitensored L) T termAlg := by
  intro A L T
  exact ⟨bmodTermIso L T, rfl⟩

/-! ## Section 4: Part 2 — Operadic Retraction `fRetract` (HA Example 4.4.2.12) -/

private theorem part2_retraction :
    (∀ c : BMColor, fRetract (iSection c) = c) ∧
    (∀ (cs : List BarColor) (c : BarColor),
      BarActive cs c → BMActive (cs.map fRetract) (fRetract c)) ∧
    (∀ n : Nat, (barProfile n).map fRetract = List.replicate (n + 2) BMColor.m) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c; cases c <;> rfl
  · intro cs c h
    cases c with
    | a0 =>
      dsimp only [fRetract, BMActive]
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [h x hx]; rfl
    | a2 =>
      dsimp only [fRetract, BMActive]
      intro y hy
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      rw [h x hx]; rfl
    | a1 =>
      dsimp only [BarActive] at h
      dsimp only [fRetract, BMActive]
      refine ⟨[], cs.map fRetract, [], ?_, ?_, ?_, ?_, ?_⟩
      · simp
      · intro hnil
        exact h.1 (List.map_eq_nil_iff.mp hnil)
      · intro y hy; cases hy
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rw [h.2 x hx]; rfl
      · intro y hy; cases hy
    | m01 =>
      rcases h with ⟨pre, post, rfl, hpre, hpost⟩
      dsimp only [fRetract, BMActive]
      refine ⟨pre.map fRetract, ([BarColor.m01] ++ post).map fRetract, [], ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.map_append]
      · simp
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rw [hpre x hx]; rfl
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases List.mem_append.mp hx with hx1 | hx2
        · rcases List.mem_singleton.mp hx1 with rfl; rfl
        · rw [hpost x hx2]; rfl
      · intro y hy; cases hy
    | m12 =>
      rcases h with ⟨pre, post, rfl, hpre, hpost⟩
      dsimp only [fRetract, BMActive]
      refine ⟨[], (pre ++ [BarColor.m12]).map fRetract, post.map fRetract, ?_, ?_, ?_, ?_, ?_⟩
      · simp [List.map_append]
      · simp
      · intro y hy; cases hy
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rcases List.mem_append.mp hx with hx1 | hx2
        · rw [hpre x hx1]; rfl
        · rcases List.mem_singleton.mp hx2 with rfl; rfl
      · intro y hy
        rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
        rw [hpost x hx]; rfl
  · intro n
    dsimp only [barProfile]
    rw [List.map_append, List.map_append, List.map_replicate]
    dsimp only [List.map, fRetract]
    induction n with
    | zero => rfl
    | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, List.nil_append] at ih ⊢
      congr 1

/-! ## Section 5: Part 3 — Two-Sided Bar Resolution `Bar_T(T, M)_•`, Splitting & Colimit -/

/-- Underlying face morphism `d_i : T^{n+2} ▷ M → T^{n+1} ▷ M` of `Bar_T(T, M)_•`. -/
private def barFaceAux {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i : Nat), i ≤ n + 1 →
      L.cat.Hom (iterAct L T (n + 2) M.carrier) (iterAct L T (n + 1) M.carrier)
  | 0, 0, _ => mulOp L T M.carrier
  | 0, 1, _ => L.actHom (A.cat.id T.carrier) M.act
  | n + 1, 0, _ => mulOp L T (iterAct L T (n + 1) M.carrier)
  | n + 1, i + 1, h => L.actHom (A.cat.id T.carrier) (barFaceAux L T M n i (by omega))

/-- Underlying degeneracy morphism `s_i : T^{n+1} ▷ M → T^{n+2} ▷ M` of `Bar_T(T, M)_•`. -/
private def barDegenAux {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i : Nat), i ≤ n →
      L.cat.Hom (iterAct L T (n + 1) M.carrier) (iterAct L T (n + 2) M.carrier)
  | 0, 0, _ => L.actHom (A.cat.id T.carrier) (unitOp L T M.carrier)
  | n + 1, 0, _ => L.actHom (A.cat.id T.carrier) (unitOp L T (iterAct L T (n + 1) M.carrier))
  | n + 1, i + 1, h => L.actHom (A.cat.id T.carrier) (barDegenAux L T M n i (by omega))

private theorem barFaceAux_comm {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i : Nat) (h : i ≤ n + 1),
      L.cat.comp (barFaceAux L T M n i h) (mulOp L T (iterAct L T (n + 1) M.carrier)) =
        L.cat.comp (mulOp L T (iterAct L T n M.carrier))
          (L.actHom (A.cat.id T.carrier) (barFaceAux L T M n i h))
  | 0, 0, _ => mulOp_assoc L T M.carrier
  | 0, 1, _ => (mulOp_nat L T M.act).symm
  | n + 1, 0, _ => mulOp_assoc L T (iterAct L T (n + 1) M.carrier)
  | n + 1, i + 1, h => (mulOp_nat L T (barFaceAux L T M n i (by omega))).symm

private theorem barDegenAux_comm {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i : Nat) (h : i ≤ n),
      L.cat.comp (barDegenAux L T M n i h) (mulOp L T (iterAct L T n M.carrier)) =
        L.cat.comp (mulOp L T (iterAct L T (n + 1) M.carrier))
          (L.actHom (A.cat.id T.carrier) (barDegenAux L T M n i h))
  | 0, 0, _ => (mulOp_nat L T (unitOp L T M.carrier)).symm
  | n + 1, 0, _ => (mulOp_nat L T (unitOp L T (iterAct L T (n + 1) M.carrier))).symm
  | n + 1, i + 1, h => (mulOp_nat L T (barDegenAux L T M n i (by omega))).symm

private theorem barFaceAux_dd {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i j : Nat) (hi : i ≤ n + 1) (hj : j ≤ n + 2) (hij : i < j),
      L.cat.comp (barFaceAux L T M n i hi) (barFaceAux L T M (n + 1) j hj) =
        L.cat.comp (barFaceAux L T M n (j - 1) (by omega))
          (barFaceAux L T M (n + 1) i (by omega))
  | 0, 0, 1, _, _, _ => (mulOp_assoc L T M.carrier).symm
  | 0, 0, 2, _, _, _ => mulOp_nat L T M.act
  | 0, 1, 2, _, _, _ => actHom_comp_eq L T.carrier (mAct_mulOp L T M).symm
  | n + 1, 0, 1, _, _, _ => (mulOp_assoc L T (iterAct L T (n + 1) M.carrier)).symm
  | n + 1, 0, j + 2, _, hj, _ => mulOp_nat L T (barFaceAux L T M n j (by omega))
  | n + 1, i + 1, j + 1, hi, hj, hij => by
      cases j with
      | zero => omega
      | succ k =>
        exact actHom_comp_eq L T.carrier (barFaceAux_dd L T M n i (k + 1) (by omega) (by omega) (by omega))

private theorem barDegenAux_ss {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i j : Nat) (hi : i ≤ n) (hj : j ≤ n), i ≤ j →
      L.cat.comp (barDegenAux L T M (n + 1) (j + 1) (by omega)) (barDegenAux L T M n i hi) =
        L.cat.comp (barDegenAux L T M (n + 1) i (by omega)) (barDegenAux L T M n j hj)
  | 0, 0, 0, _, _, _ => actHom_comp_eq L T.carrier (unitOp_nat L T (unitOp L T M.carrier))
  | n + 1, 0, 0, _, _, _ =>
      actHom_comp_eq L T.carrier (unitOp_nat L T (unitOp L T (iterAct L T (n + 1) M.carrier)))
  | n + 1, 0, j + 1, _, hj, _ =>
      actHom_comp_eq L T.carrier (unitOp_nat L T (barDegenAux L T M n j (by omega)))
  | n + 1, i + 1, j + 1, hi, hj, hij =>
      actHom_comp_eq L T.carrier (barDegenAux_ss L T M n i j (by omega) (by omega) (by omega))

private theorem bar_ds_lt {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i j : Nat) (hi : i ≤ n + 2) (hj : j ≤ n + 1) (hij : i < j),
      L.cat.comp (barFaceAux L T M (n + 1) i hi) (barDegenAux L T M (n + 1) j hj) =
        L.cat.comp (barDegenAux L T M n (j - 1) (by omega))
          (barFaceAux L T M n i (by omega))
  | 0, 0, 1, _, _, _ => mulOp_nat L T (unitOp L T M.carrier)
  | 0, i + 1, j, hi, hj, hij => by omega
  | n + 1, 0, 1, _, _, _ => mulOp_nat L T (unitOp L T (iterAct L T (n + 1) M.carrier))
  | n + 1, 0, j + 2, _, hj, _ => mulOp_nat L T (barDegenAux L T M n j (by omega))
  | n + 1, i + 1, j + 1, hi, hj, hij => by
      cases j with
      | zero => omega
      | succ k =>
        exact actHom_comp_eq L T.carrier (bar_ds_lt L T M n i (k + 1) (by omega) (by omega) (by omega))

private theorem bar_ds_eq {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i : Nat) (hi : i ≤ n),
      L.cat.comp (barFaceAux L T M n i (by omega)) (barDegenAux L T M n i hi) =
        L.cat.id (iterAct L T (n + 1) M.carrier)
  | 0, 0, _ => mulOp_unitOp_right L T M.carrier
  | n + 1, 0, _ => mulOp_unitOp_right L T (iterAct L T (n + 1) M.carrier)
  | n + 1, i + 1, hi =>
      actHom_comp_id_eq L T.carrier (bar_ds_eq L T M n i (by omega))

private theorem bar_ds_succ {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i : Nat) (hi : i ≤ n),
      L.cat.comp (barFaceAux L T M n (i + 1) (by omega)) (barDegenAux L T M n i hi) =
        L.cat.id (iterAct L T (n + 1) M.carrier)
  | 0, 0, _ => actHom_comp_id_eq L T.carrier (mAct_unitOp L T M)
  | n + 1, 0, _ => by
      cases n with
      | zero => exact actHom_comp_id_eq L T.carrier (mulOp_unitOp_left L T M.carrier)
      | succ k => exact actHom_comp_id_eq L T.carrier (mulOp_unitOp_left L T (iterAct L T (k + 1) M.carrier))
  | n + 1, i + 1, hi =>
      actHom_comp_id_eq L T.carrier (bar_ds_succ L T M n i (by omega))

private theorem bar_ds_gt {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    ∀ (n i j : Nat) (hi : i ≤ n + 2) (hj : j ≤ n + 1) (hij : j + 1 < i),
      L.cat.comp (barFaceAux L T M (n + 1) i hi) (barDegenAux L T M (n + 1) j hj) =
        L.cat.comp (barDegenAux L T M n j (by omega))
          (barFaceAux L T M n (i - 1) (by omega))
  | 0, 2, 0, _, _, _ => actHom_comp_eq L T.carrier (unitOp_nat L T M.act)
  | n + 1, 2, 0, _, _, _ =>
      actHom_comp_eq L T.carrier (unitOp_nat L T (barFaceAux L T M n 0 (by omega)))
  | n + 1, i + 3, 0, hi, _, _ =>
      actHom_comp_eq L T.carrier (unitOp_nat L T (barFaceAux L T M n (i + 1) (by omega)))
  | n + 1, i + 1, j + 1, hi, hj, hij => by
      cases i with
      | zero => omega
      | succ k =>
        exact actHom_comp_eq L T.carrier (bar_ds_gt L T M n (k + 1) j (by omega) (by omega) (by omega))

/-- The two-sided bar resolution `Bar_T(T, M)_• → M` strictly inside `LModCat L T`. -/
private def barTM {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    AugSimpObj (LModCat L T) where
  X := {
    obj := fun n => freeLMod L T (iterAct L T n M.carrier)
    d := fun n i => {
      hom := barFaceAux L T M n i.val (by omega)
      comm := barFaceAux_comm L T M n i.val (by omega)
    }
    s := fun n i => {
      hom := barDegenAux L T M n i.val (by omega)
      comm := barDegenAux_comm L T M n i.val (by omega)
    }
    dd := fun n i j h => lmodHom_ext (barFaceAux_dd L T M n i.val j.val (by omega) (by omega) h)
    ss := fun n i j h => lmodHom_ext (barDegenAux_ss L T M n i.val j.val (by omega) (by omega) h)
    ds_lt := fun n i j h => lmodHom_ext (bar_ds_lt L T M n i.val j.val (by omega) (by omega) h)
    ds_eq := fun n i => lmodHom_ext (bar_ds_eq L T M n i.val (by omega))
    ds_succ := fun n i => lmodHom_ext (bar_ds_succ L T M n i.val (by omega))
    ds_gt := fun n i j h => lmodHom_ext (bar_ds_gt L T M n i.val j.val (by omega) (by omega) h)
  }
  augObj := M
  ε := {
    hom := M.act
    comm := mAct_mulOp L T M
  }
  aug_eq := lmodHom_ext (mAct_mulOp L T M)

/-- The canonical splitting (extra degeneracy `s_{-1} = η ▷ id`) of `U(Bar_T(T, M)_•) → U(M)`
    in `L.cat`. -/
private def barTM_split {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    SplitAugSimp ((barTM L T M).map (forgetLMod L T)) where
  sExtraAug := unitOp L T M.carrier
  sExtra := fun n => unitOp L T (iterAct L T (n + 1) M.carrier)
  eps_sExtraAug := mAct_unitOp L T M
  d0_sExtra := fun n => by
    cases n with
    | zero => exact mulOp_unitOp_left L T M.carrier
    | succ k => exact mulOp_unitOp_left L T (iterAct L T (k + 1) M.carrier)
  d1_sExtra0 := unitOp_nat L T M.act
  d_succ_sExtra := fun n i => unitOp_nat L T (barFaceAux L T M n i.val (by omega))

/-- Every functor preserves a splitting of an augmented simplicial object. -/
private def splitAugSimp_map {C D : Cat} {A : AugSimpObj C}
    (S : SplitAugSimp A) (F : Func C D) : SplitAugSimp (A.map F) where
  sExtraAug := F.onHom S.sExtraAug
  sExtra := fun n => F.onHom (S.sExtra n)
  eps_sExtraAug := by dsimp only [AugSimpObj.map, SimpObj.map]; rw [← F.onComp, S.eps_sExtraAug, F.onId]
  d0_sExtra := fun n => by dsimp only [AugSimpObj.map, SimpObj.map]; rw [← F.onComp, S.d0_sExtra, F.onId]
  d1_sExtra0 := by dsimp only [AugSimpObj.map, SimpObj.map]; rw [← F.onComp, S.d1_sExtra0, F.onComp]
  d_succ_sExtra := fun n i => by
    dsimp only [AugSimpObj.map, SimpObj.map]
    rw [← F.onComp, S.d_succ_sExtra, F.onComp]

/-- Any split augmented simplicial object is a simplicial colimit. -/
private theorem split_isSimpColimit {C : Cat} {A : AugSimpObj C} (S : SplitAugSimp A) :
    IsSimpColimit A := by
  intro Y κ
  refine ⟨C.comp (κ.leg 0) S.sExtraAug, ?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      dsimp only [AugSimpObj.leg]
      rw [← C.comp_assoc, ← S.d1_sExtra0, C.comp_assoc, κ.comm_d 0 ⟨1, by omega⟩,
          ← κ.comm_d 0 ⟨0, by omega⟩, ← C.comp_assoc, S.d0_sExtra 0, C.comp_id]
    | succ k ih =>
      dsimp only [AugSimpObj.leg]
      rw [C.comp_assoc, ih, κ.comm_d k ⟨0, by omega⟩]
  · intro u' hu'
    have h0 := hu' 0
    dsimp only [AugSimpObj.leg] at h0
    rw [← C.comp_id u', ← S.eps_sExtraAug, C.comp_assoc, h0]

/-- `Bar_T(T, M)_• → M` is a simplicial colimit in `LModCat L T` itself (HA Lemma 4.7.3.13). -/
private theorem barTM_isSimpColimit {A : StrictMonCat} (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T) :
    IsSimpColimit (barTM L T M) := by
  intro N κ
  let N' : LModObj L T := N
  let k0 : L.cat.Hom (L.actObj T.carrier M.carrier) N'.carrier := (κ.leg 0).hom
  let k1 : L.cat.Hom (L.actObj T.carrier (L.actObj T.carrier M.carrier)) N'.carrier := (κ.leg 1).hom
  let uHom : L.cat.Hom M.carrier N'.carrier := L.cat.comp k0 (unitOp L T M.carrier)
  have hu0 : L.cat.comp uHom M.act = k0 := by
    dsimp only [uHom]
    have h1 : L.cat.comp k0 (L.actHom (A.cat.id T.carrier) M.act) = k1 :=
      congrArg LModHom.hom (κ.comm_d 0 ⟨1, by omega⟩)
    have h0 : L.cat.comp k0 (mulOp L T M.carrier) = k1 :=
      congrArg LModHom.hom (κ.comm_d 0 ⟨0, by omega⟩)
    have hd1 : L.cat.comp (L.actHom (A.cat.id T.carrier) M.act) (unitOp L T (L.actObj T.carrier M.carrier)) =
        L.cat.comp (unitOp L T M.carrier) M.act := unitOp_nat L T M.act
    have hd0 : L.cat.comp (mulOp L T M.carrier) (unitOp L T (L.actObj T.carrier M.carrier)) =
        L.cat.id (L.actObj T.carrier M.carrier) := mulOp_unitOp_left L T M.carrier
    rw [← L.cat.comp_assoc, ← hd1, L.cat.comp_assoc, h1, ← h0, ← L.cat.comp_assoc, hd0, L.cat.comp_id]
  have hk0Comm : L.cat.comp k0 (mulOp L T M.carrier) =
      L.cat.comp N'.act (L.actHom (A.cat.id T.carrier) k0) := (κ.leg 0).comm
  have huComm : L.cat.comp uHom M.act = L.cat.comp N'.act (L.actHom (A.cat.id T.carrier) uHom) := by
    rw [hu0]
    dsimp only [uHom]
    rw [actHom_id_comp_right, L.cat.comp_assoc, ← hk0Comm, ← L.cat.comp_assoc,
        mulOp_unitOp_right, L.cat.comp_id]
  let u : (LModCat L T).Hom (barTM L T M).augObj N := { hom := uHom, comm := huComm }
  refine ⟨u, ?_, ?_⟩
  · intro n
    induction n with
    | zero => exact lmodHom_ext hu0
    | succ k ih =>
      dsimp only [AugSimpObj.leg]
      rw [(LModCat L T).comp_assoc, ih, κ.comm_d k ⟨0, by omega⟩]
  · intro u' hu'
    let h' : L.cat.Hom M.carrier N'.carrier := u'.hom
    have h0 : L.cat.comp h' M.act = k0 := congrArg LModHom.hom (hu' 0)
    apply lmodHom_ext
    change h' = uHom
    dsimp only [uHom]
    rw [← L.cat.comp_id h', ← mAct_unitOp L T M, L.cat.comp_assoc, h0]

private theorem part3_bar_resolution :
    ∀ (A : StrictMonCat) (L : LeftTensored A) (T : AlgObj A) (M : LModObj L T),
      ∃ B : AugSimpObj (LModCat L T),
        B.augObj = M ∧
        (∀ n : Nat, B.X.obj n = freeLMod L T (iterAct L T n M.carrier) ∧
          (B.X.obj n).carrier = L.actObj (selfBimod A T).lmod.carrier (iterAct L T n M.carrier)) ∧
        HEq B.ε.hom M.act ∧
        Nonempty (SplitAugSimp (B.map (forgetLMod L T))) ∧
        (∀ (D : Cat) (F : Func L.cat D), IsSimpColimit ((B.map (forgetLMod L T)).map F)) ∧
        IsSimpColimit B := by
  intro A L T M
  refine ⟨barTM L T M, rfl, fun n => ⟨rfl, rfl⟩, HEq.rfl, ⟨barTM_split L T M⟩, ?_, barTM_isSimpColimit L T M⟩
  intro D F
  exact split_isSimpColimit (splitAugSimp_map (barTM_split L T M) F)

/-! ## Section 6: Part 4 — Instantiation to `End(C)` and Final Assembly -/

private theorem part4_endomorphism_monad :
    ∀ (C : Cat) (T : AlgObj (endMonCat C)) (M : LModObj (endLeftTensored C) T),
      ∃ B : AugSimpObj (LModCat (endLeftTensored C) T),
        B.augObj = M ∧
        (∀ n : Nat, B.X.obj n = freeLMod (endLeftTensored C) T (iterAct (endLeftTensored C) T n M.carrier)) ∧
        Nonempty (SplitAugSimp (B.map (forgetLMod (endLeftTensored C) T))) ∧
        IsSimpColimit B := by
  intro C T M
  rcases part3_bar_resolution (endMonCat C) (endLeftTensored C) T M with
    ⟨B, haug, hobj, _, hsplit, _, hcolim⟩
  exact ⟨B, haug, fun n => (hobj n).1, hsplit, hcolim⟩

end OMA.P_mo_290035

/-- Main solution theorem proving `OMA.S_mo_290035.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_290035.main :=
  ⟨OMA.P_mo_290035.part1_bmod_iso,
   OMA.P_mo_290035.part2_retraction,
   OMA.P_mo_290035.part3_bar_resolution,
   OMA.P_mo_290035.part4_endomorphism_monad⟩
