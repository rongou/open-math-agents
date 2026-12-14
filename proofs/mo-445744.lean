import OMAStatements.S_mo_445744
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_445744

/-! ## Generic bijection plumbing -/

def bijTrans {A B D : Type} (f : Bijection A B) (g : Bijection B D) : Bijection A D where
  toFun a := g.toFun (f.toFun a)
  invFun d := f.invFun (g.invFun d)
  left_inv a := (congrArg f.invFun (g.left_inv _)).trans (f.left_inv a)
  right_inv d := (congrArg g.toFun (f.right_inv _)).trans (g.right_inv d)

/-! ## Pillar 1 -/

theorem mcat_par (C : StrictOmegaCat) (m : Nat) (hC : IsMCat C m) (k : Nat) (hk : m ≤ k)
    (u v : C.Cell (k + 1)) (h : C.src k u = C.src k v) : u = v :=
  (hC k hk u).trans ((congrArg (C.idCell k) h).trans (hC k hk v).symm)

theorem mcat_src_tgt (C : StrictOmegaCat) (m : Nat) (hC : IsMCat C m) (k : Nat) (hk : m ≤ k)
    (x : C.Cell (k + 1)) : C.src k x = C.tgt k x := by
  have h := congrArg (C.tgt k) (hC k hk x)
  rw [C.tgt_id] at h
  exact h.symm

theorem pillar1 : ∀ (C : StrictOmegaCat) (m : Nat), IsMCat C m →
      (∀ u v : C.Cell m,
        (∃ x : C.Cell (m + 1), C.src m x = u ∧ C.tgt m x = v) ↔ u = v) ∧
      (∀ (u : C.Cell m) (x : C.Cell (m + 1)),
        C.src m x = u → C.tgt m x = u → x = C.idCell m u) ∧
      (∀ (k : Nat), m ≤ k → ∀ (u v : C.Cell (k + 1)),
        C.src k u = C.src k v →
        u = v ∧ ∃ x : C.Cell (k + 2),
          C.src (k + 1) x = u ∧ C.tgt (k + 1) x = v ∧
          ∀ y : C.Cell (k + 2), C.src (k + 1) y = u → C.tgt (k + 1) y = v → y = x) := by
  intro C m hC
  refine ⟨?_, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨x, hs, ht⟩
      rw [← hs, ← ht]
      exact mcat_src_tgt C m hC m le_rfl x
    · rintro rfl
      exact ⟨C.idCell m u, C.src_id _ _, C.tgt_id _ _⟩
  · intro u x hs _
    rw [← hs]
    exact hC m le_rfl x
  · intro k hk u v h
    have huv := mcat_par C m hC k hk u v h
    subst huv
    refine ⟨rfl, C.idCell (k + 1) u, C.src_id _ _, C.tgt_id _ _, ?_⟩
    intro y hy _
    rw [← hy]
    exact hC (k + 1) (by omega) y

/-! ## Pillar 2 -/

def levelM (T : SimplicialOrientalTower) (n m : Nat) (C : StrictOmegaCat) (hC : IsMCat C m) :
    Bijection (OmegaFunctor (T.skel n (m + 1)) C)
      { f : OmegaFunctor (T.skel n m) C //
        ∀ σ : T.Simplex n (m + 1), f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) } :=
  bijTrans (T.attach_step n m C)
    { toFun := fun p => ⟨p.1.1, fun σ => (T.hem_eq_iff n m σ C hC p.1.1).1
          ((p.2 σ).1.symm.trans ((mcat_src_tgt C m hC m le_rfl _).trans (p.2 σ).2))⟩
      invFun := fun f => ⟨(f.1, fun σ => C.idCell m (T.hemiSrc n m σ C f.1)),
          fun σ => ⟨C.src_id _ _, (C.tgt_id _ _).trans
            ((T.hem_eq_iff n m σ C hC f.1).2 (f.2 σ))⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext σ
          exact (congrArg (C.idCell m) (p.2 σ).1).symm.trans (hC m le_rfl _).symm
      right_inv := fun f => rfl }

def stepUp (T : SimplicialOrientalTower) (n m j : Nat) (C : StrictOmegaCat) (hC : IsMCat C m) :
    Bijection (OmegaFunctor (T.skel n (m + j + 1 + 1)) C)
      (OmegaFunctor (T.skel n (m + j + 1)) C) :=
  bijTrans (T.attach_step n (m + j + 1) C)
    { toFun := fun p => p.1.1
      invFun := fun g => ⟨(g, fun σ => C.idCell (m + j + 1) (T.hemiSrc n (m + j + 1) σ C g)),
          fun σ => ⟨C.src_id _ _, (C.tgt_id _ _).trans
            (mcat_par C m hC (m + j) (by omega) _ _ (T.hemi_parallel_src n (m + j) σ C g))⟩⟩
      left_inv := fun p => by
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · funext σ
          exact (congrArg (C.idCell _) (p.2 σ).1).symm.trans (hC _ (by omega) _).symm
      right_inv := fun g => rfl }

def towerBij (T : SimplicialOrientalTower) (n m : Nat) (C : StrictOmegaCat) (hC : IsMCat C m) :
    (j : Nat) → Bijection (OmegaFunctor (T.skel n (m + j + 1)) C)
      { f : OmegaFunctor (T.skel n m) C //
        ∀ σ : T.Simplex n (m + 1), f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) }
  | 0 => levelM T n m C hC
  | j + 1 => bijTrans (stepUp T n m j C hC) (towerBij T n m C hC j)

theorem pillar2 : ∀ (T : SimplicialOrientalTower) (n m : Nat), m < n →
      ∀ (C : StrictOmegaCat), IsMCat C m →
        Nonempty (Bijection
          (OmegaFunctor (T.O n) C)
          { f : OmegaFunctor (T.skel n m) C //
            ∀ σ : T.Simplex n (m + 1),
              f.comp (T.hem0 n m σ) = f.comp (T.hem1 n m σ) }) := by
  intro T n m hmn C hC
  obtain ⟨j, rfl⟩ : ∃ j, n = m + j + 1 := ⟨n - m - 1, by omega⟩
  rw [← T.skel_top (m + j + 1)]
  exact ⟨towerBij T (m + j + 1) m C hC j⟩

/-! ## Pillar 3a -/

theorem pillar3a : ∀ (C : StrictOmegaCat), IsMCat C 0 → ∀ n : Nat,
      Nonempty (Bijection (Trunc0Simplex C n) (C.Cell 0)) := by
  intro C hC n
  refine ⟨{ toFun := fun s => s.v 0
            invFun := fun x => ⟨fun _ => x, fun _ _ _ => C.idCell 0 x,
              fun _ _ _ => C.src_id _ _, fun _ _ _ => C.tgt_id _ _⟩
            left_inv := ?_
            right_inv := fun x => rfl }⟩
  intro s
  cases s with
  | mk v e hs ht =>
    have hv : ∀ i, v i = v 0 := by
      intro i
      by_cases hi : i.val = 0
      · exact congrArg v (Fin.ext hi)
      · have hlt : (0 : Fin (n + 1)).val < i.val := by show 0 < i.val; omega
        rw [← ht 0 i hlt, ← hs 0 i hlt]
        exact (mcat_src_tgt C 0 hC 0 le_rfl _).symm
    have he : ∀ i j h, e i j h = C.idCell 0 (v 0) := by
      intro i j h
      rw [hC 0 le_rfl (e i j h), hs, hv]
    simp only
    congr 1
    · funext i; exact (hv i).symm
    · funext i j h; exact (he i j h).symm

/-! ## Pillar 3b -/

def comp00 (C : StrictOmegaCat) (x y : C.Cell 1) (h : C.src 0 x = C.tgt 0 y) : C.Cell 1 :=
  C.comp 0 0 x y h

theorem comp00_congr (C : StrictOmegaCat) {x1 x2 y1 y2 : C.Cell 1} (hx : x1 = x2) (hy : y1 = y2)
    (h1 : C.src 0 x1 = C.tgt 0 y1) (h2 : C.src 0 x2 = C.tgt 0 y2) :
    comp00 C x1 y1 h1 = comp00 C x2 y2 h2 := by
  subst hx; subst hy; rfl

theorem comp00_src (C : StrictOmegaCat) (x y : C.Cell 1) (h : C.src 0 x = C.tgt 0 y) :
    C.src 0 (comp00 C x y h) = C.src 0 y := C.src_comp_zero 0 x y h

theorem comp00_tgt (C : StrictOmegaCat) (x y : C.Cell 1) (h : C.src 0 x = C.tgt 0 y) :
    C.tgt 0 (comp00 C x y h) = C.tgt 0 x := C.tgt_comp_zero 0 x y h

theorem comp00_assoc (C : StrictOmegaCat) (x y z : C.Cell 1) (hxy : C.src 0 x = C.tgt 0 y)
    (hyz : C.src 0 y = C.tgt 0 z) (h1 : C.src 0 (comp00 C x y hxy) = C.tgt 0 z)
    (h2 : C.src 0 x = C.tgt 0 (comp00 C y z hyz)) :
    comp00 C (comp00 C x y hxy) z h1 = comp00 C x (comp00 C y z hyz) h2 :=
  C.comp_assoc 0 0 x y z hxy hyz h1 h2

theorem comp00_id_left (C : StrictOmegaCat) (x : C.Cell 1)
    (h : C.src 0 (C.idCell 0 (C.tgt 0 x)) = C.tgt 0 x) :
    comp00 C (C.idCell 0 (C.tgt 0 x)) x h = x := C.comp_id_left 0 0 x h

theorem comp00_id_right (C : StrictOmegaCat) (x : C.Cell 1)
    (h : C.src 0 x = C.tgt 0 (C.idCell 0 (C.src 0 x))) :
    comp00 C x (C.idCell 0 (C.src 0 x)) h = x := C.comp_id_right 0 0 x h

section spine
variable {C : StrictOmegaCat} {n : Nat}

def vv (sc : SpineChain C n) (i : Nat) : C.Cell 0 := sc.v ⟨min i n, by omega⟩

def st (sc : SpineChain C n) (i : Nat) : C.Cell 1 :=
  if h : i < n then sc.step ⟨i, h⟩ else C.idCell 0 (sc.v (Fin.last n))

theorem st_src (sc : SpineChain C n) (i : Nat) : C.src 0 (st sc i) = vv sc i := by
  unfold st vv
  split_ifs with h
  · rw [sc.step_src]; congr 1; ext; simp; omega
  · rw [C.src_id]; congr 1; ext; simp; omega

theorem st_tgt (sc : SpineChain C n) (i : Nat) : C.tgt 0 (st sc i) = vv sc (i + 1) := by
  unfold st vv
  split_ifs with h
  · rw [sc.step_tgt]; congr 1; ext; simp; omega
  · rw [C.tgt_id]; congr 1; ext; simp; omega

def pth (sc : SpineChain C n) (i : Nat) :
    (l : Nat) → { x : C.Cell 1 // C.src 0 x = vv sc i ∧ C.tgt 0 x = vv sc (i + l) }
  | 0 => ⟨C.idCell 0 (vv sc i), C.src_id 0 _, C.tgt_id 0 _⟩
  | l + 1 => ⟨comp00 C (st sc (i + l)) (pth sc i l).1
      ((st_src sc (i + l)).trans (pth sc i l).2.2.symm),
      (comp00_src C _ _ _).trans (pth sc i l).2.1,
      (comp00_tgt C _ _ _).trans (st_tgt sc (i + l))⟩

theorem pth_succ (sc : SpineChain C n) (i l : Nat) :
    (pth sc i (l + 1)).1 = comp00 C (st sc (i + l)) (pth sc i l).1
      ((st_src sc (i + l)).trans (pth sc i l).2.2.symm) := rfl

theorem pth_congr (sc : SpineChain C n) {i i' l l' : Nat} (hi : i = i') (hl : l = l') :
    (pth sc i l).1 = (pth sc i' l').1 := by
  subst hi; subst hl; rfl

theorem pth_one (sc : SpineChain C n) (i : Nat) : (pth sc i 1).1 = st sc i := by
  rw [pth_succ]
  have h0 : (pth sc i 0).1 = C.idCell 0 (C.src 0 (st sc i)) := by
    show C.idCell 0 (vv sc i) = _
    rw [st_src]
  exact (comp00_congr C rfl h0 _ (by rw [C.tgt_id]; rfl)).trans (comp00_id_right C _ _)

theorem pth_add (sc : SpineChain C n) (i a : Nat) : ∀ b : Nat,
    (pth sc i (a + b)).1 = comp00 C (pth sc (i + a) b).1 (pth sc i a).1
      ((pth sc (i + a) b).2.1.trans (pth sc i a).2.2.symm)
  | 0 => by
    have h0 : (pth sc (i + a) 0).1 = C.idCell 0 (C.tgt 0 (pth sc i a).1) := by
      show C.idCell 0 (vv sc (i + a)) = _
      rw [(pth sc i a).2.2]
    exact ((comp00_congr C h0 rfl _ (by rw [C.src_id])).trans (comp00_id_left C _ _)).symm
  | b + 1 => by
    have hxy : C.src 0 (st sc (i + (a + b))) = C.tgt 0 (pth sc (i + a) b).1 :=
      (st_src sc _).trans (by rw [(pth sc (i + a) b).2.2, Nat.add_assoc])
    have hyz : C.src 0 (pth sc (i + a) b).1 = C.tgt 0 (pth sc i a).1 :=
      (pth sc (i + a) b).2.1.trans (pth sc i a).2.2.symm
    have h1 : C.src 0 (comp00 C (st sc (i + (a + b))) (pth sc (i + a) b).1 hxy) =
        C.tgt 0 (pth sc i a).1 := (comp00_src C _ _ _).trans hyz
    have h2 : C.src 0 (st sc (i + (a + b))) =
        C.tgt 0 (comp00 C (pth sc (i + a) b).1 (pth sc i a).1 hyz) :=
      hxy.trans (comp00_tgt C _ _ _).symm
    have e1 := pth_succ sc i (a + b)
    have e2 := pth_succ sc (i + a) b
    refine e1.trans ?_
    refine (comp00_congr C rfl (pth_add sc i a b) _ h2).trans ?_
    refine (comp00_assoc C _ _ _ hxy hyz h1 h2).symm.trans ?_
    refine comp00_congr C ?_ rfl _ _
    exact (comp00_congr C (congrArg (st sc) (Nat.add_assoc i a b).symm) rfl _ _).trans e2.symm

theorem vv_fin (sc : SpineChain C n) (i : Fin (n + 1)) : vv sc i.val = sc.v i := by
  unfold vv; congr 1; ext; simp; omega

def toSpine (t : Trunc1Simplex C n) : SpineChain C n where
  v := t.v
  step := fun i => t.e ⟨i.val, by omega⟩ ⟨i.val + 1, by omega⟩ (Nat.lt_succ_self _)
  step_src := fun i => t.e_src _ _ _
  step_tgt := fun i => t.e_tgt _ _ _

def ofSpine (sc : SpineChain C n) : Trunc1Simplex C n where
  v := sc.v
  e := fun i j _ => (pth sc i.val (j.val - i.val)).1
  e_src := fun i j _ => (pth sc i.val (j.val - i.val)).2.1.trans (vv_fin sc i)
  e_tgt := fun i j h => (pth sc i.val (j.val - i.val)).2.2.trans
    ((congrArg (vv sc) (by omega)).trans (vv_fin sc j))
  face := fun i j k _ _ => C.idCell 1 (pth sc i.val (k.val - i.val)).1
  face_src := fun i j k hij hjk => by
    rw [C.src_id]
    rw [pth_congr sc rfl (show k.val - i.val = (j.val - i.val) + (k.val - j.val) by omega)]
    rw [pth_add]
    apply comp00_congr C _ rfl
    exact pth_congr sc (by omega) rfl
  face_tgt := fun i j k _ _ => C.tgt_id 1 _

theorem face_rel (hC : IsMCat C 1) (t : Trunc1Simplex C n) (i j k : Fin (n + 1))
    (hij : i.val < j.val) (hjk : j.val < k.val) :
    t.e i k (Nat.lt_trans hij hjk) = comp00 C (t.e j k hjk) (t.e i j hij)
      ((t.e_src j k hjk).trans (t.e_tgt i j hij).symm) := by
  rw [← t.face_tgt i j k hij hjk, ← mcat_src_tgt C 1 hC 1 le_rfl, t.face_src]
  rfl

theorem e_congr (t : Trunc1Simplex C n) (i : Fin (n + 1)) {j j' : Fin (n + 1)} (hj : j = j')
    (h : i.val < j.val) (h' : i.val < j'.val) : t.e i j h = t.e i j' h' := by
  subst hj; rfl

theorem trunc1_ext (hC : IsMCat C 1) (t1 t2 : Trunc1Simplex C n) (hv : t1.v = t2.v)
    (he : ∀ i j h, t1.e i j h = t2.e i j h) : t1 = t2 := by
  cases t1 with
  | mk v1 e1 es1 et1 f1 fs1 ft1 =>
  cases t2 with
  | mk v2 e2 es2 et2 f2 fs2 ft2 =>
  simp only at hv he
  subst hv
  have : e1 = e2 := funext fun i => funext fun j => funext fun h => he i j h
  subst this
  have : f1 = f2 := by
    funext i j k hij hjk
    exact (hC 1 le_rfl _).trans ((congrArg (C.idCell 1)
      ((fs1 i j k hij hjk).trans (fs2 i j k hij hjk).symm)).trans (hC 1 le_rfl _).symm)
  subst this
  rfl

theorem pth_toSpine (hC : IsMCat C 1) (t : Trunc1Simplex C n) (i : Fin (n + 1)) :
    ∀ l (hl : 1 ≤ l) (hj : i.val + l < n + 1),
      (pth (toSpine t) i.val l).1 = t.e i ⟨i.val + l, hj⟩ (by simp; omega) := by
  intro l hl
  induction l, hl using Nat.le_induction with
  | base =>
    intro hj
    rw [pth_one]
    unfold st
    rw [dif_pos (by omega)]
    rfl
  | succ l hl ih =>
    intro hj
    rw [pth_succ]
    have h1 : st (toSpine t) (i.val + l) =
        t.e ⟨i.val + l, by omega⟩ ⟨i.val + l + 1, hj⟩ (Nat.lt_succ_self _) := by
      unfold st; rw [dif_pos (by omega)]; rfl
    rw [comp00_congr C h1 (ih (by omega)) _
      ((t.e_src _ _ _).trans (t.e_tgt _ _ _).symm)]
    exact (face_rel hC t i ⟨i.val + l, by omega⟩ ⟨i.val + l + 1, hj⟩
      (by simp; omega) (Nat.lt_succ_self _)).symm

end spine

theorem pillar3b : ∀ (C : StrictOmegaCat), IsMCat C 1 → ∀ n : Nat,
      Nonempty (Bijection (Trunc1Simplex C n) (SpineChain C n)) := by
  intro C hC n
  refine ⟨{ toFun := toSpine
            invFun := ofSpine
            left_inv := ?_
            right_inv := ?_ }⟩
  · intro t
    apply trunc1_ext hC
    · rfl
    · intro i j h
      show (pth (toSpine t) i.val (j.val - i.val)).1 = t.e i j h
      rw [pth_toSpine hC t i (j.val - i.val) (by omega) (by omega)]
      exact e_congr t i (Fin.ext (by simp; omega)) _ _
  · intro sc
    cases sc with
    | mk v step hs ht =>
      simp only [toSpine, ofSpine]
      congr 1
      funext i
      rw [pth_congr _ rfl (show i.val + 1 - i.val = 1 by omega), pth_one]
      unfold st
      rw [dif_pos i.isLt]

/-! ## Pillar 4a -/

theorem pillar4a : ∀ (C : StrictOmegaCat), IsMCat C 2 →
      Nonempty (Bijection
        (Trunc2O3Diagram C)
        { d : BdryO3Diagram C // d.hemiNeg = d.hemiPos }) := by
  intro C hC
  refine ⟨{ toFun := fun t => ⟨t.bdry, ?_⟩
            invFun := fun d => ⟨d.1, C.idCell 2 d.1.hemiNeg, C.src_id _ _,
              (C.tgt_id _ _).trans d.2⟩
            left_inv := ?_
            right_inv := fun d => rfl }⟩
  · rw [← t.cell3_src, ← t.cell3_tgt]
    exact mcat_src_tgt C 2 hC 2 le_rfl _
  · intro t
    cases t with
    | mk b c hs ht =>
      simp only
      congr 1
      rw [hC 2 le_rfl c, hs]

/-! ## Pillar 4b: an explicit strict 2-category with Z as 2-cells -/

abbrev cT : Nat → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Int

def srcF : (k : Nat) → cT (k + 1) → cT k
  | 0, _ => ()
  | 1, _ => ()
  | _ + 2, x => x

def idF : (k : Nat) → cT k → cT (k + 1)
  | 0, _ => ()
  | 1, _ => (0 : Int)
  | _ + 2, x => x

def addC : (k : Nat) → cT k → cT k → cT k
  | 0, _, _ => ()
  | 1, _, _ => ()
  | _ + 2, x, y => Int.add x y

def zeroC : (k : Nat) → cT k
  | 0 => ()
  | 1 => ()
  | _ + 2 => (0 : Int)

theorem srcF_idF : ∀ (k : Nat) (x : cT k), srcF k (idF k x) = x
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, _ => rfl

def G4 : GlobularSet where
  Cell := cT
  src := srcF
  tgt := srcF
  idCell := idF
  src_id := srcF_idF
  tgt_id := srcF_idF
  glob_src := fun _ _ => rfl
  glob_tgt := fun _ _ => rfl

def compF : (j d : Nat) → cT (j + d + 1) → cT (j + d + 1) → cT (j + d + 1)
  | 0, d, x, y => addC (0 + d + 1) x y
  | 1, d, x, y => addC (1 + d + 1) x y
  | _ + 2, _, x, _ => x

theorem idF_zero : ∀ k : Nat, idF k (zeroC k) = zeroC (k + 1)
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem iterId_low (j : Nat) (hj : j ≤ 1) (y : cT j) :
    ∀ d, G4.iterId j d y = zeroC (j + d)
  | 0 => by
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl <;> rfl
  | d + 1 => by
    show idF (j + d) (G4.iterId j d y) = _
    rw [iterId_low j hj y d, idF_zero]
    rfl

theorem idF_srcF (k : Nat) (hk : 2 ≤ k) (x : cT (k + 1)) : idF k (srcF k x) = x := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rfl

theorem iterId_iterTgt_high (k : Nat) (hk : 2 ≤ k) :
    ∀ d (x : cT (k + d)), G4.iterId k d (G4.iterTgt k d x) = x
  | 0, _ => rfl
  | d + 1, x => by
    show idF (k + d) (G4.iterId k d (G4.iterTgt k d (srcF (k + d) x))) = x
    rw [iterId_iterTgt_high k hk d]
    exact idF_srcF (k + d) (by omega) x

theorem addC_zero_left : ∀ (k : Nat) (x : cT k), addC k (zeroC k) x = x
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, x => Int.zero_add (x : Int)

theorem addC_zero_right : ∀ (k : Nat) (x : cT k), addC k x (zeroC k) = x
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, x => Int.add_zero (x : Int)

theorem addC_assoc : ∀ (k : Nat) (x y z : cT k), addC k (addC k x y) z = addC k x (addC k y z)
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | _ + 2, x, y, z => Int.add_assoc (x : Int) y z

theorem srcF_addC : ∀ (k : Nat) (x y : cT (k + 1)),
    srcF k (addC (k + 1) x y) = addC k (srcF k x) (srcF k y)
  | 0, _, _ => rfl
  | 1, _, _ => rfl
  | _ + 2, _, _ => rfl

theorem idF_addC : ∀ (k : Nat) (x y : cT k),
    idF k (addC k x y) = addC (k + 1) (idF k x) (idF k y)
  | 0, _, _ => rfl
  | 1, _, _ => (Int.add_zero (0 : Int)).symm
  | _ + 2, _, _ => rfl

def C4 : StrictOmegaCat where
  toGlobularSet := G4
  comp := fun j d x y _ => compF j d x y
  src_comp_zero := by
    intro j x y h
    rcases j with _ | _ | j
    · rfl
    · rfl
    · exact h
  tgt_comp_zero := by
    intro j x y h
    rcases j with _ | _ | j
    · rfl
    · rfl
    · rfl
  src_comp_succ := by
    intro j d x y h h'
    rcases j with _ | _ | j
    · exact srcF_addC (0 + d + 1) x y
    · exact srcF_addC (1 + d + 1) x y
    · rfl
  tgt_comp_succ := by
    intro j d x y h h'
    rcases j with _ | _ | j
    · exact srcF_addC (0 + d + 1) x y
    · exact srcF_addC (1 + d + 1) x y
    · rfl
  comp_id_left := by
    intro j d x h
    rcases j with _ | _ | j
    · show addC (0 + d + 1) (G4.iterId 0 (d + 1) (G4.iterTgt 0 (d + 1) x)) x = x
      exact (congrArg (fun z : cT (0 + d + 1) => addC (0 + d + 1) z x)
        (iterId_low 0 (by omega) _ (d + 1))).trans (addC_zero_left (0 + d + 1) x)
    · show addC (1 + d + 1) (G4.iterId 1 (d + 1) (G4.iterTgt 1 (d + 1) x)) x = x
      exact (congrArg (fun z : cT (1 + d + 1) => addC (1 + d + 1) z x)
        (iterId_low 1 (by omega) _ (d + 1))).trans (addC_zero_left (1 + d + 1) x)
    · exact iterId_iterTgt_high (j + 2) (by omega) (d + 1) x
  comp_id_right := by
    intro j d x h
    rcases j with _ | _ | j
    · show addC (0 + d + 1) x (G4.iterId 0 (d + 1) (G4.iterSrc 0 (d + 1) x)) = x
      exact (congrArg (fun z : cT (0 + d + 1) => addC (0 + d + 1) x z)
        (iterId_low 0 (by omega) _ (d + 1))).trans (addC_zero_right (0 + d + 1) x)
    · show addC (1 + d + 1) x (G4.iterId 1 (d + 1) (G4.iterSrc 1 (d + 1) x)) = x
      exact (congrArg (fun z : cT (1 + d + 1) => addC (1 + d + 1) x z)
        (iterId_low 1 (by omega) _ (d + 1))).trans (addC_zero_right (1 + d + 1) x)
    · rfl
  comp_assoc := by
    intro j d x y z hxy hyz h1 h2
    rcases j with _ | _ | j
    · exact addC_assoc _ x y z
    · exact addC_assoc _ x y z
    · rfl
  comp_idCell := by
    intro j d x y h h'
    rcases j with _ | _ | j
    · exact idF_addC (0 + d + 1) x y
    · exact idF_addC (1 + d + 1) x y
    · rfl
  interchange_2 := by
    intro x1 x2 y1 y2 hx hy h1 h2 hL hR
    show Int.add (Int.add x1 y1) (Int.add x2 y2) = Int.add (Int.add x1 x2) (Int.add y1 y2)
    have key : ∀ a b c e : Int, Int.add (Int.add a b) (Int.add c e) =
        Int.add (Int.add a c) (Int.add b e) := fun a b c e => add_add_add_comm a b c e
    exact key x1 y1 x2 y2

theorem C4_mcat : IsMCat C4 2 := by
  intro k hk x
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
  rfl

def d4 : BdryO3Diagram C4 where
  v0 := ()
  v1 := ()
  v2 := ()
  v3 := ()
  e01 := ()
  e02 := ()
  e03 := ()
  e12 := ()
  e13 := ()
  e23 := ()
  e01_src := rfl
  e01_tgt := rfl
  e02_src := rfl
  e02_tgt := rfl
  e03_src := rfl
  e03_tgt := rfl
  e12_src := rfl
  e12_tgt := rfl
  e13_src := rfl
  e13_tgt := rfl
  e23_src := rfl
  e23_tgt := rfl
  f012 := (0 : Int)
  f013 := (0 : Int)
  f023 := (1 : Int)
  f123 := (0 : Int)
  f012_src := rfl
  f012_tgt := rfl
  f013_src := rfl
  f013_tgt := rfl
  f023_src := rfl
  f023_tgt := rfl
  f123_src := rfl
  f123_tgt := rfl

theorem d4_ne : d4.hemiNeg ≠ d4.hemiPos := by
  intro h
  have h' : (1 : Int) + ((0 : Int) + 0) = (0 : Int) + ((0 : Int) + 0) := h
  omega

theorem pillar4b : ∃ (C : StrictOmegaCat), IsMCat C 2 ∧
      ∃ d : BdryO3Diagram C, d.hemiNeg ≠ d.hemiPos :=
  ⟨C4, C4_mcat, d4, d4_ne⟩

end OMA.S_mo_445744

theorem OMA.solution : type_of% @OMA.S_mo_445744.main :=
  ⟨OMA.S_mo_445744.pillar1, OMA.S_mo_445744.pillar2, OMA.S_mo_445744.pillar3a,
    OMA.S_mo_445744.pillar3b, OMA.S_mo_445744.pillar4a, OMA.S_mo_445744.pillar4b⟩
