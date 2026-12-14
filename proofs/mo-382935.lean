import OMAStatements.S_mo_382935

/-!
# Proof for Problem mo-382935: CCCs, computational calculi and point-surjectivity

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_382935.main`, establishing:
- `(1a)` Universal endomorphism representability under point-surjectivity;
- `(1b)` Combinators `I`, `M`, `F`, arbitrary constants, and composition closure
  derivable from point-surjectivity alone;
- `(1c)` Lawvere's Fixed Point Theorem and the First Fixed Point Theorem;
- `(1d)` Retractions `U^U ◁ U` yield both point-surjectivity and full combinatory
  completeness (`K` and `S`);
- `(2a)` Non-trivial positive retraction witness (`uReflObj` in `EquivScottCCC`);
- `(2b)` Strict separation witness (`uSepObj` in `EquivScottCCC`: point-surjective
  `φ : U → U^U` with no section);
- `(2c)` Cantor/Lawvere non-existence witness (`Bool` in `SetCCC`).
-/

namespace OMA.P_mo_382935

open OMA.S_mo_382935

/-! ### Section 1: General CCC Combinatory & Fixed-Point Theory -/

private theorem toTerm_end_eq_id (C : CCC) (f : C.Hom C.term C.term) :
    f = C.id C.term := by
  have h1 := C.toTerm_uniq f
  have h2 := C.toTerm_uniq (C.id C.term)
  exact h1.trans h2.symm

private theorem pair_comp (C : CCC) {W Z X Y : C.Obj}
    (f : C.Hom Z X) (g : C.Hom Z Y) (h : C.Hom W Z) :
    C.comp (C.pair f g) h = C.pair (C.comp f h) (C.comp g h) := by
  rw [← C.pair_eta (C.comp (C.pair f g) h)]
  rw [← C.comp_assoc, C.fst_pair, ← C.comp_assoc, C.snd_pair]

private theorem eval_curry_pair (C : CCC) {W Z X Y : C.Obj}
    (f : C.Hom (C.prod Z X) Y) (g : C.Hom W Z) (h : C.Hom W X) :
    C.comp (C.eval X Y) (C.pair (C.comp (C.curry f) g) h) = C.comp f (C.pair g h) := by
  have h1 := C.eval_curry f
  have h2 := congrArg (fun k => C.comp k (C.pair g h)) h1
  rw [C.comp_assoc, pair_comp, C.comp_assoc, C.fst_pair, C.snd_pair] at h2
  exact h2

private theorem part_1a (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U))
    (hφ : PointSurjective C φ) (f : C.Hom U U) :
    ∃ c : C.Pt U, Represents C φ c f := by
  let p : C.Pt (C.exp U U) := C.curry (C.comp f C.snd)
  rcases hφ p with ⟨c, hc⟩
  refine ⟨c, fun x => ?_⟩
  unfold app
  rw [hc]
  show C.comp (C.eval U U) (C.pair (C.curry (C.comp f C.snd)) x) = C.comp f x
  rw [← C.comp_id (C.curry (C.comp f C.snd)), eval_curry_pair, C.comp_assoc, C.snd_pair]

private def leftApp (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U))
    (u : C.Pt U) : C.Hom U U :=
  C.comp (C.eval U U) (C.pair (C.comp (C.comp φ u) (C.toTerm U)) (C.id U))

private theorem comp_leftApp (C : CCC) {U : C.Obj} (φ : C.Hom U (C.exp U U))
    (u x : C.Pt U) :
    C.comp (leftApp C φ u) x = app C φ u x := by
  unfold leftApp app
  rw [C.comp_assoc, pair_comp, C.comp_assoc, toTerm_end_eq_id C (C.comp (C.toTerm U) x),
      C.comp_id, C.id_comp]

private theorem part_1b (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U))
    (hφ : PointSurjective C φ) :
    (∃ I : C.Pt U, ∀ x : C.Pt U, app C φ I x = x) ∧
    (∃ M : C.Pt U, ∀ x : C.Pt U, app C φ M x = app C φ x x) ∧
    (∃ F : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ F x) y = y) ∧
    (∀ a : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = a) ∧
    (∀ a b : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U,
      app C φ c x = app C φ a (app C φ b x)) := by
  have hI : ∃ I : C.Pt U, ∀ x : C.Pt U, app C φ I x = x := by
    rcases part_1a C U φ hφ (C.id U) with ⟨I, hI⟩
    exact ⟨I, fun x => (hI x).trans (C.id_comp x)⟩
  have hM : ∃ M : C.Pt U, ∀ x : C.Pt U, app C φ M x = app C φ x x := by
    let diagApp : C.Hom U U := C.comp (C.eval U U) (C.pair φ (C.id U))
    rcases part_1a C U φ hφ diagApp with ⟨M, hM⟩
    refine ⟨M, fun x => ?_⟩
    rw [hM x]
    show C.comp (C.comp (C.eval U U) (C.pair φ (C.id U))) x = app C φ x x
    unfold app
    rw [C.comp_assoc, pair_comp, C.id_comp]
  have hConst : ∀ a : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U, app C φ c x = a := by
    intro a
    rcases part_1a C U φ hφ (C.comp a (C.toTerm U)) with ⟨c, hc⟩
    refine ⟨c, fun x => ?_⟩
    rw [hc x, C.comp_assoc, toTerm_end_eq_id C (C.comp (C.toTerm U) x), C.comp_id]
  have hF : ∃ F : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ F x) y = y := by
    rcases hI with ⟨I, hI_spec⟩
    rcases hConst I with ⟨F, hF_spec⟩
    exact ⟨F, fun x y => by rw [hF_spec x, hI_spec y]⟩
  have hComp : ∀ a b : C.Pt U, ∃ c : C.Pt U, ∀ x : C.Pt U,
      app C φ c x = app C φ a (app C φ b x) := by
    intro a b
    rcases part_1a C U φ hφ (C.comp (leftApp C φ a) (leftApp C φ b)) with ⟨c, hc⟩
    refine ⟨c, fun x => ?_⟩
    rw [hc x, C.comp_assoc, comp_leftApp, comp_leftApp]
  exact ⟨hI, hM, hF, hConst, hComp⟩

private theorem part_1c (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U))
    (hφ : PointSurjective C φ) :
    (∀ g : C.Hom U U, ∃ x : C.Pt U, C.comp g x = x) ∧
    (∀ a : C.Pt U, ∃ x : C.Pt U, app C φ a x = x) := by
  have hLawvere : ∀ g : C.Hom U U, ∃ x : C.Pt U, C.comp g x = x := by
    intro g
    let h : C.Hom U U := C.comp g (C.comp (C.eval U U) (C.pair φ (C.id U)))
    rcases part_1a C U φ hφ h with ⟨d, hd⟩
    refine ⟨app C φ d d, ?_⟩
    have hdd : app C φ d d = C.comp g (app C φ d d) := by
      refine (hd d).trans ?_
      show C.comp (C.comp g (C.comp (C.eval U U) (C.pair φ (C.id U)))) d = C.comp g (app C φ d d)
      unfold app
      rw [C.comp_assoc, C.comp_assoc, pair_comp, C.id_comp]
    exact hdd.symm
  have hFirst : ∀ a : C.Pt U, ∃ x : C.Pt U, app C φ a x = x := by
    intro a
    rcases hLawvere (leftApp C φ a) with ⟨x, hx⟩
    rw [comp_leftApp] at hx
    exact ⟨x, hx⟩
  exact ⟨hLawvere, hFirst⟩

private def appM (C : CCC) {U Z : C.Obj} (φ : C.Hom U (C.exp U U))
    (f g : C.Hom Z U) : C.Hom Z U :=
  C.comp (C.eval U U) (C.pair (C.comp φ f) g)

private theorem comp_appM (C : CCC) {U W Z : C.Obj} (φ : C.Hom U (C.exp U U))
    (f g : C.Hom Z U) (h : C.Hom W Z) :
    C.comp (appM C φ f g) h = appM C φ (C.comp f h) (C.comp g h) := by
  unfold appM
  rw [C.comp_assoc, pair_comp, C.comp_assoc]

private theorem part_1d (C : CCC) (U : C.Obj) (φ : C.Hom U (C.exp U U))
    (hsec : HasSection C φ) :
    PointSurjective C φ ∧ IsCombinatoryAlgebra C φ := by
  rcases hsec with ⟨r, hr⟩
  have hPS : PointSurjective C φ := fun p =>
    ⟨C.comp r p, by rw [← C.comp_assoc, hr, C.id_comp]⟩
  have hK : ∃ K : C.Pt U, ∀ x y : C.Pt U, app C φ (app C φ K x) y = x := by
    let k1 : C.Hom U (C.exp U U) := C.curry C.fst
    rcases part_1a C U φ hPS (C.comp r k1) with ⟨K, hK⟩
    refine ⟨K, fun x y => ?_⟩
    rw [hK x]
    unfold app
    rw [← C.comp_assoc, ← C.comp_assoc, hr, C.id_comp]
    rw [eval_curry_pair, C.fst_pair]
  have hS : ∃ S : C.Pt U, ∀ x y z : C.Pt U,
      app C φ (app C φ (app C φ S x) y) z = app C φ (app C φ x z) (app C φ y z) := by
    let vx : C.Hom (C.prod (C.prod U U) U) U := C.comp C.fst C.fst
    let vy : C.Hom (C.prod (C.prod U U) U) U := C.comp C.snd C.fst
    let vz : C.Hom (C.prod (C.prod U U) U) U := C.snd
    let body : C.Hom (C.prod (C.prod U U) U) U :=
      appM C φ (appM C φ vx vz) (appM C φ vy vz)
    let s2 : C.Hom (C.prod U U) U := C.comp r (C.curry body)
    let s1 : C.Hom U U := C.comp r (C.curry s2)
    rcases part_1a C U φ hPS s1 with ⟨S, hS⟩
    refine ⟨S, fun x y z => ?_⟩
    have h1 : app C φ S x = C.comp r (C.comp (C.curry s2) x) := by
      rw [hS x]
      exact C.comp_assoc r (C.curry s2) x
    have h2 : app C φ (app C φ S x) y = C.comp r (C.comp (C.curry body) (C.pair x y)) := by
      rw [h1]
      unfold app
      rw [← C.comp_assoc, hr, C.id_comp, eval_curry_pair]
      exact C.comp_assoc r (C.curry body) (C.pair x y)
    rw [h2]
    unfold app
    rw [← C.comp_assoc, hr, C.id_comp, eval_curry_pair]
    change C.comp (appM C φ (appM C φ vx vz) (appM C φ vy vz)) (C.pair (C.pair x y) z) =
      appM C φ (appM C φ x z) (appM C φ y z)
    rw [comp_appM, comp_appM, comp_appM]
    have hx : C.comp vx (C.pair (C.pair x y) z) = x := by
      show C.comp (C.comp C.fst C.fst) (C.pair (C.pair x y) z) = x
      rw [C.comp_assoc, C.fst_pair, C.fst_pair]
    have hy : C.comp vy (C.pair (C.pair x y) z) = y := by
      show C.comp (C.comp C.snd C.fst) (C.pair (C.pair x y) z) = y
      rw [C.comp_assoc, C.fst_pair, C.snd_pair]
    have hz : C.comp vz (C.pair (C.pair x y) z) = z := by
      show C.comp C.snd (C.pair (C.pair x y) z) = z
      rw [C.snd_pair]
    rw [hx, hy, hz]
  exact ⟨hPS, hK, hS⟩

/-! ### Section 2: Constructive Injective Encoding `List Nat × Nat → Nat` -/

private def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

private theorem tri_mono {m n : Nat} (h : m ≤ n) : tri m ≤ tri n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private def pairNat (a b : Nat) : Nat := tri (a + b) + a

private theorem tri_lt_of_lt {s1 s2 a c : Nat} (h : s1 < s2) (ha : a ≤ s1) :
    tri s1 + a < tri s2 + c := by
  have h1 : tri s1 + a < tri s1 + (s1 + 1) :=
    Nat.add_lt_add_left (Nat.lt_succ_of_le ha) (tri s1)
  have h2 : tri (s1 + 1) ≤ tri s2 := tri_mono h
  have h3 : tri s2 ≤ tri s2 + c := Nat.le_add_right _ _
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

private theorem pairNat_inj {a b c d : Nat} (h : pairNat a b = pairNat c d) :
    a = c ∧ b = d := by
  unfold pairNat at h
  have hsum : a + b = c + d := by
    rcases Nat.lt_trichotomy (a + b) (c + d) with hlt | heq | hgt
    · exfalso
      have hlt' := tri_lt_of_lt (c := c) hlt (Nat.le_add_right a b)
      rw [h] at hlt'
      exact Nat.lt_irrefl _ hlt'
    · exact heq
    · exfalso
      have hgt' := tri_lt_of_lt (c := a) hgt (Nat.le_add_right c d)
      rw [← h] at hgt'
      exact Nat.lt_irrefl _ hgt'
  rw [hsum] at h
  have ha : a = c := Nat.add_left_cancel h
  rw [ha] at hsum
  exact ⟨ha, Nat.add_left_cancel hsum⟩

private def encodeList : List Nat → Nat
  | [] => 0
  | x :: xs => pairNat x (encodeList xs) + 1

private theorem encodeList_inj : ∀ {l1 l2 : List Nat}, encodeList l1 = encodeList l2 → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => False.elim (Nat.noConfusion h)
  | _ :: _, [], h => False.elim (Nat.noConfusion h)
  | x1 :: xs1, x2 :: xs2, h => by
    have hp : pairNat x1 (encodeList xs1) = pairNat x2 (encodeList xs2) := Nat.succ.inj h
    rcases pairNat_inj hp with ⟨hx, hxs⟩
    rw [hx, encodeList_inj hxs]

private def enc (p : List Nat × Nat) : Nat := pairNat (encodeList p.1) p.2

private theorem enc_inj {p q : List Nat × Nat} (h : enc p = enc q) : p = q := by
  rcases p with ⟨l1, y1⟩
  rcases q with ⟨l2, y2⟩
  rcases pairNat_inj h with ⟨hl, hy⟩
  exact Prod.ext (encodeList_inj hl) hy

/-! ### Section 3: Concrete Witnesses `(2a)`, `(2b)`, `(2c)` -/

private theorem upSet_ext {X : EquivPreord} {S T : UpSet X}
    (h : ∀ x, S.mem x ↔ T.mem x) : S = T := by
  cases S; cases T; congr
  exact funext fun x => propext (h x)

private theorem equivScottHom_ext {X Y : EquivPreord} {f g : EquivScottHom X Y}
    (h : ∀ S y, (f.fn S).mem y ↔ (g.fn S).mem y) : f = g := by
  cases f; cases g; congr
  exact funext fun S => upSet_ext fun y => h S y

private def emptyTermUp : UpSet eqTerm where
  mem e := Empty.elim e
  up e _ := Empty.elim e

private theorem termUp_eq (S : UpSet eqTerm) : S = emptyTermUp :=
  upSet_ext fun e => Empty.elim e

private def ptOfInvUpSet {X : EquivPreord} (U : UpSet X)
    (hinv : ∀ x, U.mem x ↔ U.mem (X.act x)) : EquivScottCCC.Pt X where
  fn _ := U
  scott _ _ :=
    ⟨fun hy => ⟨[], fun _ h => (List.not_mem_nil h).elim, hy⟩,
     fun ⟨_, _, hy⟩ => hy⟩
  equiv _ y := hinv y

private def botUp (X : EquivPreord) : UpSet X where
  mem _ := False
  up _ _ _ h := h

private def topUp (X : EquivPreord) : UpSet X where
  mem _ := True
  up _ _ _ _ := trivial

private theorem two_pts_of_inhabited (X : EquivPreord) (x0 : X.Carrier) :
    ∃ u0 u1 : EquivScottCCC.Pt X, u0 ≠ u1 := by
  refine ⟨ptOfInvUpSet (botUp X) (fun _ => Iff.rfl),
          ptOfInvUpSet (topUp X) (fun _ => Iff.rfl), ?_⟩
  intro h
  have h0 := congrArg (fun u => (u.fn emptyTermUp).mem x0) h
  have hf : False := Eq.mp h0.symm trivial
  exact hf

/-! #### Witness `(2a)`: Reflexive object `uReflObj` with `HasSection` -/

private def phiRefl : EquivScottHom uReflObj (eqExp uReflObj uReflObj) where
  fn S :=
    { mem := fun p => ∃ l' : List Nat, (∀ a ∈ l', a ∈ p.1) ∧ S.mem (enc (l', p.2))
      up := fun p q hpq ⟨l', hl', hS⟩ =>
        ⟨l', fun a ha => by
            rcases hpq.1 a (hl' a ha) with ⟨b, hb, hba⟩
            rw [← hba]; exact hb,
         by rw [← hpq.2]; exact hS⟩ }
  scott S p := by
    constructor
    · rintro ⟨l', hl', hS⟩
      refine ⟨[enc (l', p.2)], fun x hx => ?_, l', hl', ?_⟩
      · rcases List.mem_singleton.mp hx with rfl; exact hS
      · exact ⟨enc (l', p.2), List.mem_singleton.mpr rfl, rfl⟩
    · rintro ⟨ls, hls, l', hl', a, ha, hax⟩
      refine ⟨l', hl', ?_⟩
      have heq : a = enc (l', p.2) := hax
      rw [← heq]
      exact hls a ha
  equiv S p := by
    have hact : actUp uReflObj S = S := upSet_ext fun _ => Iff.rfl
    have hp : (eqExp uReflObj uReflObj).act p = p := by
      rcases p with ⟨l, y⟩
      show (l.map id, y) = (l, y)
      rw [List.map_id]
    rw [hact, hp]

private def secRefl : EquivScottHom (eqExp uReflObj uReflObj) uReflObj where
  fn G :=
    { mem := fun n => ∃ l y, n = enc (l, y) ∧ G.mem (l, y)
      up := fun _ _ hxy hx => by rw [← hxy]; exact hx }
  scott G n := by
    constructor
    · rintro ⟨l, y, rfl, hG⟩
      refine ⟨[(l, y)], fun q hq => ?_, l, y, rfl, (l, y), List.mem_singleton.mpr rfl,
              (eqExp uReflObj uReflObj).le_refl (l, y)⟩
      rcases List.mem_singleton.mp hq with rfl; exact hG
    · rintro ⟨ls, hls, l, y, rfl, q, hq, hqle⟩
      exact ⟨l, y, rfl, G.up q (l, y) hqle (hls q hq)⟩
  equiv G n := by
    have hact : actUp (eqExp uReflObj uReflObj) G = G := by
      refine upSet_ext fun ⟨l, y⟩ => ?_
      show G.mem (l.map id, y) ↔ G.mem (l, y)
      rw [List.map_id]
    rw [hact]; exact Iff.rfl

private theorem part_2a :
    (∃ u0 u1 : EquivScottCCC.Pt uReflObj, u0 ≠ u1) ∧
    (∃ φ : EquivScottCCC.Hom uReflObj (EquivScottCCC.exp uReflObj uReflObj),
      HasSection EquivScottCCC φ) := by
  refine ⟨two_pts_of_inhabited uReflObj (0 : Nat), phiRefl, secRefl, ?_⟩
  refine equivScottHom_ext fun G ⟨l, y⟩ => ?_
  constructor
  · rintro ⟨l', hl', l'', y'', henc, hG⟩
    rcases Prod.mk.inj (enc_inj henc) with ⟨rfl, rfl⟩
    exact G.up (l', y) (l, y) ⟨fun a ha => ⟨a, hl' a ha, rfl⟩, rfl⟩ hG
  · intro hG
    exact ⟨l, fun _ ha => ha, l, y, rfl, hG⟩

/-! #### Witness `(2b)`: Separation object `uSepObj` (point-surjective, no section) -/

private theorem flip01_even (k : Nat) : flip01 (2 * k) = 2 * k + 1 := by
  unfold flip01
  rw [Nat.mul_mod_right, if_pos rfl]

private theorem flip01_odd (k : Nat) : flip01 (2 * k + 1) = 2 * k := by
  unfold flip01
  have hmod : (2 * k + 1) % 2 = 1 := by
    rw [Nat.add_mod, Nat.mul_mod_right]
  have hne : (2 * k + 1) % 2 ≠ 0 := by
    rw [hmod]; exact Nat.succ_ne_zero 0
  rw [if_neg hne]
  rfl

private theorem two_mul_eq_cancel {m n : Nat} (h : 2 * m = 2 * n) : m = n :=
  Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h

private theorem two_mul_ne_two_mul_succ (m n : Nat) (h : 2 * m = 2 * n + 1) : False := by
  have hm := congrArg (· % 2) h
  rw [Nat.mul_mod_right, Nat.add_mod, Nat.mul_mod_right] at hm
  exact Nat.noConfusion hm

private theorem flip01_invol (n : Nat) : flip01 (flip01 n) = n :=
  uSepObj.act_inv n

private theorem map_flip01_invol (l : List Nat) :
    (l.map flip01).map flip01 = l := by
  rw [List.map_map]
  have h : flip01 ∘ flip01 = id := funext flip01_invol
  rw [h, List.map_id]

private def phiSepMem (S : UpSet uSepObj) (p : List Nat × Nat) : Prop :=
  ∃ l' : List Nat, (∀ a ∈ l', a ∈ p.1) ∧
    ((S.mem (2 * enc (l', p.2)) ∧ S.mem (2 * enc (l', p.2) + 1)) ∨
     (S.mem (2 * enc (l'.map flip01, flip01 p.2)) ∧
      S.mem (2 * enc (l'.map flip01, flip01 p.2) + 1)))

private theorem phiSepMem_actUp (S : UpSet uSepObj) (p : List Nat × Nat) :
    phiSepMem (actUp uSepObj S) p ↔ phiSepMem S p := by
  have hpair : ∀ k : Nat,
      ((actUp uSepObj S).mem (2 * k) ∧ (actUp uSepObj S).mem (2 * k + 1)) ↔
      (S.mem (2 * k) ∧ S.mem (2 * k + 1)) := by
    intro k
    show (S.mem (flip01 (2 * k)) ∧ S.mem (flip01 (2 * k + 1))) ↔
      (S.mem (2 * k) ∧ S.mem (2 * k + 1))
    rw [flip01_even, flip01_odd]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  unfold phiSepMem
  constructor <;> rintro ⟨l', hl', hdisj | hdisj⟩
  · exact ⟨l', hl', Or.inl ((hpair _).mp hdisj)⟩
  · exact ⟨l', hl', Or.inr ((hpair _).mp hdisj)⟩
  · exact ⟨l', hl', Or.inl ((hpair _).mpr hdisj)⟩
  · exact ⟨l', hl', Or.inr ((hpair _).mpr hdisj)⟩

private theorem phiSepMem_actExp (S : UpSet uSepObj) (p : List Nat × Nat) :
    phiSepMem S p ↔ phiSepMem S ((eqExp uSepObj uSepObj).act p) := by
  rcases p with ⟨l, y⟩
  show phiSepMem S (l, y) ↔ phiSepMem S (l.map flip01, flip01 y)
  constructor
  · rintro ⟨l', hl', hdisj⟩
    refine ⟨l'.map flip01, fun a ha => ?_, ?_⟩
    · rcases List.mem_map.mp ha with ⟨a0, ha0, rfl⟩
      exact List.mem_map.mpr ⟨a0, hl' a0 ha0, rfl⟩
    · dsimp only at hdisj ⊢
      have heq : (l'.map flip01).map flip01 = l' := map_flip01_invol l'
      have hy : flip01 (flip01 y) = y := flip01_invol y
      rcases hdisj with h1 | h2
      · exact Or.inr (by simpa only [heq, hy] using h1)
      · exact Or.inl h2
  · rintro ⟨l'', hl'', hdisj⟩
    refine ⟨l''.map flip01, fun a ha => ?_, ?_⟩
    · rcases List.mem_map.mp ha with ⟨b, hb, rfl⟩
      rcases List.mem_map.mp (hl'' b hb) with ⟨c, hc, rfl⟩
      dsimp only
      rw [flip01_invol]; exact hc
    · dsimp only at hdisj ⊢
      have heq : (l''.map flip01).map flip01 = l'' := map_flip01_invol l''
      have hy : flip01 (flip01 y) = y := flip01_invol y
      rcases hdisj with h1 | h2
      · exact Or.inr (by simpa only [heq] using h1)
      · exact Or.inl (by simpa only [heq, hy] using h2)

private def phiSep : EquivScottHom uSepObj (eqExp uSepObj uSepObj) where
  fn S :=
    { mem := phiSepMem S
      up := fun p q hpq ⟨l', hl', hdisj⟩ =>
        ⟨l', fun a ha => by
            rcases hpq.1 a (hl' a ha) with ⟨b, hb, hba⟩
            rw [← hba]; exact hb,
         by rw [← hpq.2]; exact hdisj⟩ }
  scott S p := by
    constructor
    · rintro ⟨l', hl', ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
      · refine ⟨[2 * enc (l', p.2), 2 * enc (l', p.2) + 1], fun x hx => ?_,
                l', hl', Or.inl ⟨?_, ?_⟩⟩
        · rcases List.mem_cons.mp hx with rfl | htail
          · exact h1
          · rcases List.mem_singleton.mp htail with rfl; exact h2
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl⟩
      · refine ⟨[2 * enc (l'.map flip01, flip01 p.2), 2 * enc (l'.map flip01, flip01 p.2) + 1],
                fun x hx => ?_, l', hl', Or.inr ⟨?_, ?_⟩⟩
        · rcases List.mem_cons.mp hx with rfl | htail
          · exact h1
          · rcases List.mem_singleton.mp htail with rfl; exact h2
        · exact ⟨_, List.mem_cons_self .., rfl⟩
        · exact ⟨_, List.mem_cons_of_mem _ (List.mem_singleton.mpr rfl), rfl⟩
    · rintro ⟨ls, hls, l', hl', ⟨⟨a1, ha1, heq1⟩, ⟨a2, ha2, heq2⟩⟩ |
                                ⟨⟨a1, ha1, heq1⟩, ⟨a2, ha2, heq2⟩⟩⟩
      · refine ⟨l', hl', Or.inl ⟨?_, ?_⟩⟩
        · have : a1 = _ := heq1; rw [← this]; exact hls a1 ha1
        · have : a2 = _ := heq2; rw [← this]; exact hls a2 ha2
      · refine ⟨l', hl', Or.inr ⟨?_, ?_⟩⟩
        · have : a1 = _ := heq1; rw [← this]; exact hls a1 ha1
        · have : a2 = _ := heq2; rw [← this]; exact hls a2 ha2
  equiv S p := (phiSepMem_actUp S p).trans (phiSepMem_actExp S p)

private theorem part_2b :
    (∃ u0 u1 : EquivScottCCC.Pt uSepObj, u0 ≠ u1) ∧
    (∃ φ : EquivScottCCC.Hom uSepObj (EquivScottCCC.exp uSepObj uSepObj),
      PointSurjective EquivScottCCC φ ∧ ¬ HasSection EquivScottCCC φ) := by
  refine ⟨two_pts_of_inhabited uSepObj (0 : Nat), phiSep, ?_, ?_⟩
  · -- PointSurjective EquivScottCCC phiSep
    intro P
    let G : UpSet (eqExp uSepObj uSepObj) := P.fn emptyTermUp
    have hG_inv : ∀ p, G.mem ((eqExp uSepObj uSepObj).act p) ↔ G.mem p := by
      intro p
      have he : (P.fn (actUp eqTerm emptyTermUp)).mem p ↔
          G.mem ((eqExp uSepObj uSepObj).act p) := P.equiv emptyTermUp p
      rw [termUp_eq (actUp eqTerm emptyTermUp)] at he
      exact he.symm
    let S : UpSet uSepObj :=
      { mem := fun (n : Nat) =>
          ∃ l y, (n = 2 * enc (l, y) ∨ n = 2 * enc (l, y) + 1) ∧ G.mem (l, y)
        up := fun _ _ hxy hx => by rw [← hxy]; exact hx }
    have hS_inv : ∀ n, S.mem n ↔ S.mem (uSepObj.act n) := by
      intro (n : Nat)
      constructor <;> rintro ⟨l, y, h1 | h2, hG⟩
      · refine ⟨l, y, Or.inr ?_, hG⟩
        change flip01 n = 2 * enc (l, y) + 1
        change n = 2 * enc (l, y) at h1
        rw [h1]; exact flip01_even (enc (l, y))
      · refine ⟨l, y, Or.inl ?_, hG⟩
        change flip01 n = 2 * enc (l, y)
        change n = 2 * enc (l, y) + 1 at h2
        rw [h2]; exact flip01_odd (enc (l, y))
      · refine ⟨l, y, Or.inr ?_, hG⟩
        change flip01 n = 2 * enc (l, y) at h1
        have hn : flip01 (flip01 n) = flip01 (2 * enc (l, y)) := congrArg flip01 h1
        have hinv : flip01 (flip01 n) = n := uSepObj.act_inv n
        rw [hinv, flip01_even] at hn
        exact hn
      · refine ⟨l, y, Or.inl ?_, hG⟩
        change flip01 n = 2 * enc (l, y) + 1 at h2
        have hn : flip01 (flip01 n) = flip01 (2 * enc (l, y) + 1) := congrArg flip01 h2
        have hinv : flip01 (flip01 n) = n := uSepObj.act_inv n
        rw [hinv, flip01_odd] at hn
        exact hn
    refine ⟨ptOfInvUpSet S hS_inv, ?_⟩
    refine equivScottHom_ext fun T ⟨l, y⟩ => ?_
    rw [termUp_eq T]
    show phiSepMem S (l, y) ↔ G.mem (l, y)
    constructor
    · rintro ⟨l', hl', ⟨⟨l'', y'', heq | heq, hG''⟩, _⟩ |
                        ⟨⟨l'', y'', heq | heq, hG''⟩, _⟩⟩
      · change 2 * enc (l', y) = 2 * enc (l'', y'') at heq
        have henc : enc (l', y) = enc (l'', y'') := two_mul_eq_cancel heq
        rcases Prod.mk.inj (enc_inj henc) with ⟨rfl, rfl⟩
        exact G.up (l', y) (l, y) ⟨fun a ha => ⟨a, hl' a ha, rfl⟩, rfl⟩ hG''
      · change 2 * enc (l', y) = 2 * enc (l'', y'') + 1 at heq
        exact False.elim (two_mul_ne_two_mul_succ _ _ heq)
      · change 2 * enc (l'.map flip01, flip01 y) = 2 * enc (l'', y'') at heq
        have henc : enc (l'.map flip01, flip01 y) = enc (l'', y'') := two_mul_eq_cancel heq
        rcases Prod.mk.inj (enc_inj henc) with ⟨rfl, rfl⟩
        have hG' : G.mem (l', y) := (hG_inv (l', y)).mp hG''
        exact G.up (l', y) (l, y) ⟨fun a ha => ⟨a, hl' a ha, rfl⟩, rfl⟩ hG'
      · change 2 * enc (l'.map flip01, flip01 y) = 2 * enc (l'', y'') + 1 at heq
        exact False.elim (two_mul_ne_two_mul_succ _ _ heq)
    · intro hG
      exact ⟨l, fun _ ha => ha, Or.inl ⟨⟨l, y, Or.inl rfl, hG⟩, ⟨l, y, Or.inr rfl, hG⟩⟩⟩
  · -- ¬ HasSection EquivScottCCC phiSep
    rintro ⟨r, hr⟩
    let G0 : UpSet (eqExp uSepObj uSepObj) :=
      { mem := fun (p : List Nat × Nat) => p.2 = (0 : Nat)
        up := fun _ _ hpq h => hpq.2.symm.trans h }
    have h0 : phiSepMem (r.fn G0) ([], (0 : Nat)) :=
      Eq.mpr (congrArg (fun k => (k.fn G0).mem ([], (0 : Nat))) hr) rfl
    have h1 : phiSepMem (r.fn G0) ([], (1 : Nat)) :=
      (phiSepMem_actExp (r.fn G0) ([], (0 : Nat))).mp h0
    have hcontra : (1 : Nat) = 0 :=
      Eq.mp (congrArg (fun k => (k.fn G0).mem ([], (1 : Nat))) hr) h1
    exact Nat.succ_ne_zero 0 hcontra

/-! #### Witness `(2c)`: Cantor/Lawvere non-existence for `Bool` in `SetCCC` -/

private theorem part_2c :
    ∀ φ : SetCCC.Hom Bool (SetCCC.exp Bool Bool), ¬ PointSurjective SetCCC φ := by
  intro φ hφ
  rcases (part_1c SetCCC Bool φ hφ).1 Bool.not with ⟨x, hx⟩
  have h := congrFun hx PUnit.unit
  cases hval : x PUnit.unit <;> simp [SetCCC, hval] at h

/-! ### Section 4: Top-Level Solution -/

theorem main_proof : type_of% @OMA.S_mo_382935.main :=
  ⟨part_1a, part_1b, part_1c, part_1d, part_2a, part_2b, part_2c⟩

end OMA.P_mo_382935

/-- Complete constructive proof of `OMA.S_mo_382935.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_382935.main :=
  OMA.P_mo_382935.main_proof
