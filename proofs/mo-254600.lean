import OMAStatements.S_mo_254600

namespace OMA_mo_254600_Proof

open OMA.S_mo_254600

universe u

-- ============================================================================
-- Section 1: Universal Coend = Diagonal in sSet
-- ============================================================================

private theorem q0 {m n : Nat} {f g : SimplexHom m n}
    (h : ∀ i, f.toFun i = g.toFun i) : f = g := by
  cases f; cases g; congr; funext i; exact h i

private def q1 (X : BisimplicialSet.{u}) : IsCoend X X.diag where
  cowedge :=
    { leg := fun n =>
        { app := fun k p => X.hmap p.1.down p.2
          nat := fun {m k} θ p => by
            dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice, BisimplicialSet.diag]
            rw [X.hv_comm, X.hmap_comp] }
      dinat := fun {m n k} θ σ x => by
        dsimp
        rw [X.hmap_comp] }
  desc := fun {Z} ω =>
    { app := fun k x => (ω.leg k).app k (ULift.up (SimplexHom.id k), x)
      nat := fun {m k} θ x => by
        dsimp [BisimplicialSet.diag]
        have h1 := (ω.dinat θ (SimplexHom.id m) (X.vmap θ x)).symm
        have h2 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), x)
        dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice] at h2
        have hhv : X.hmap θ (X.vmap θ x) = X.vmap θ (X.hmap θ x) := X.hv_comm θ θ x
        exact (congrArg (fun y => (ω.leg m).app m (ULift.up (SimplexHom.id m), y)) hhv.symm).trans
          (h1.trans h2) }
  desc_leg := fun {Z} ω n k σ x => by
    dsimp
    have h := (ω.dinat σ (SimplexHom.id k) x).symm
    exact h
  uniq := fun {Z} ω u hu k c => by
    have h1 := hu k k (SimplexHom.id k) c
    dsimp at h1
    exact (congrArg (u.app k) (X.hmap_id c).symm).trans h1

private def q2 (B : SSet.{u}) : IsCoend (discreteVertical B) B where
  cowedge :=
    { leg := fun n =>
        { app := fun k p => B.map p.1.down p.2
          nat := fun {m k} θ p => by
            dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice, discreteVertical]
            rw [B.map_comp] }
      dinat := fun {m n k} θ σ x => B.map_comp θ σ x }
  desc := fun {Z} ω =>
    { app := fun k x => (ω.leg k).app k (ULift.up (SimplexHom.id k), x)
      nat := fun {m k} θ x => by
        have h1 := ω.dinat θ (SimplexHom.id m) x
        dsimp [discreteVertical] at h1
        have h2 := (ω.leg k).nat θ (ULift.up (SimplexHom.id k), x)
        dsimp [SSetProd, StdSimplexU, BisimplicialSet.slice, discreteVertical] at h2
        have hcomp : SimplexHom.comp θ (SimplexHom.id m) = SimplexHom.comp (SimplexHom.id k) θ := rfl
        rw [hcomp] at h1
        exact h1.symm.trans h2 }
  desc_leg := fun {Z} ω n k σ x => (ω.dinat σ (SimplexHom.id k) x).symm
  uniq := fun {Z} ω u hu k c => by
    have h1 := hu k k (SimplexHom.id k) c
    dsimp at h1
    rw [B.map_id] at h1
    exact h1

-- ============================================================================
-- Section 2: Bar Simplex Composition Algebra and q18
-- ============================================================================

private theorem q3 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    {s t : BarSimplex A A0 B0 n}
    (hobjs : s.objs = t.objs)
    (hhead : HEq s.head t.head)
    (hstep : ∀ i : Fin n, HEq (s.step i) (t.step i))
    (htail : HEq s.tail t.tail) : s = t := by
  cases s with
  | mk os hs ss ts =>
    cases t with
    | mk ot ht st tt =>
      dsimp at hobjs hhead hstep htail
      subst hobjs
      have h1 : hs = ht := eq_of_heq hhead
      have h2 : ss = st := funext fun i => eq_of_heq (hstep i)
      have h3 : ts = tt := eq_of_heq htail
      subst h1; subst h2; subst h3; rfl

private theorem q4 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) {d1 d2 : Nat} (hd : d1 = d2) (i : Nat)
    (h1 : i + d1 ≤ n) (h2 : i + d2 ≤ n) :
    HEq (barChainComp s d1 i h1) (barChainComp s d2 i h2) := by
  subst hd; rfl

private theorem q5 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) (k : Nat) (hk : a.val + k ≤ n)
    (b : Fin (n + 1)) (hfin : (⟨a.val + k, Nat.lt_succ_of_le hk⟩ : Fin (n + 1)) = b) :
    HEq (hfin ▸ barChainComp s k a.val hk) (barChainComp s k a.val hk) := by
  subst hfin; rfl

private theorem q6 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (d : Nat) {i1 i2 : Nat} (hi : i1 = i2)
    (h1 : i1 + d ≤ n) (h2 : i2 + d ≤ n) :
    HEq (barChainComp s d i1 h1) (barChainComp s d i2 h2) := by
  subst hi; rfl

private theorem q7 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) {i j : Fin n} (h : i = j) :
    HEq (s.step i) (s.step j) := by
  subst h; rfl

private theorem q8 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (d : Nat) (hd : a.val + d = b.val) (hle : a.val + d ≤ n) :
    HEq (barSeg s a b hab) (barChainComp s d a.val hle) := by
  have hd' : b.val - a.val = d := by omega
  unfold barSeg
  dsimp only
  exact (q5 s a (b.val - a.val) _ b _).trans (q4 s hd' a.val _ hle)

private theorem q9 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a : Fin (n + 1)) (h : a.val ≤ a.val) :
    barSeg s a a h = A.id (s.objs a) := by
  have h0 : a.val + 0 = a.val := Nat.add_zero a.val
  have hle : a.val + 0 ≤ n := Nat.le_of_lt_succ a.isLt
  have heq := q8 s a a h 0 h0 hle
  exact eq_of_heq heq

private theorem q10 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (i : Fin n) :
    barSeg s i.castSucc i.succ (Nat.le_succ i.val) = s.step i := by
  have h1 : i.val + 1 = i.succ.val := rfl
  have hle : i.val + 1 ≤ n := i.isLt
  have heq := q8 s i.castSucc i.succ (Nat.le_succ i.val) 1 h1 hle
  exact eq_of_heq (heq.trans (heq_of_eq (A.comp_id (s.step i))))

private theorem q11 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (d1 : Nat) :
    ∀ (d2 i : Nat) (h1 : i + d1 ≤ n) (h2 : (i + d1) + d2 ≤ n) (h12 : i + (d1 + d2) ≤ n),
      HEq (A.comp (barChainComp s d2 (i + d1) h2) (barChainComp s d1 i h1))
          (barChainComp s (d1 + d2) i h12)
  | 0, i, h1, _, h12 => by
    change HEq (A.comp (A.id _) (barChainComp s d1 i h1)) (barChainComp s (d1 + 0) i h12)
    rw [A.id_comp]
    rfl
  | d2 + 1, i, h1, h2, h12 => by
    have hprev2 : (i + d1) + d2 < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h2
    have hprev12 : i + (d1 + d2) < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) h12
    have ih := q11 s d1 d2 i h1 (Nat.le_of_lt hprev2) (Nat.le_of_lt hprev12)
    have hidx : (⟨(i + d1) + d2, hprev2⟩ : Fin n) = ⟨i + (d1 + d2), hprev12⟩ :=
      Fin.ext (Nat.add_assoc i d1 d2)
    change HEq
      (A.comp (A.comp (s.step ⟨(i + d1) + d2, hprev2⟩) (barChainComp s d2 (i + d1) (Nat.le_of_lt hprev2)))
        (barChainComp s d1 i h1))
      (A.comp (s.step ⟨i + (d1 + d2), hprev12⟩) (barChainComp s (d1 + d2) i (Nat.le_of_lt hprev12)))
    rw [← A.comp_assoc]
    have hcomp_eq : ∀ {X Y Z Y' Z' : A.Obj} (f : A.Hom Y Z) (f' : A.Hom Y' Z')
        (g : A.Hom X Y) (g' : A.Hom X Y'),
        Y = Y' → Z = Z' → HEq f f' → HEq g g' → HEq (A.comp f g) (A.comp f' g') := by
      intro X Y Z Y' Z' f f' g g' hY hZ hf hg
      subst hY; subst hZ
      rw [eq_of_heq hf, eq_of_heq hg]
    apply hcomp_eq
    · exact congrArg s.objs (Fin.ext (Nat.add_assoc i d1 d2))
    · exact congrArg s.objs (Fin.ext (by dsimp [Fin.succ]; omega))
    · exact q7 s hidx
    · exact ih

private theorem q12 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a b c : Fin (n + 1)) (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    A.comp (barSeg s b c hbc) (barSeg s a b hab) = barSeg s a c (Nat.le_trans hab hbc) := by
  have h1 : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have h2 : b.val + (c.val - b.val) = c.val := Nat.add_sub_of_le hbc
  have h12 : a.val + ((b.val - a.val) + (c.val - b.val)) = c.val := by omega
  have hle1 : a.val + (b.val - a.val) ≤ n := by omega
  have hle2 : (a.val + (b.val - a.val)) + (c.val - b.val) ≤ n := by omega
  have hle12 : a.val + ((b.val - a.val) + (c.val - b.val)) ≤ n := by omega
  have heq_ab := q8 s a b hab (b.val - a.val) h1 hle1
  have heq_bc : HEq (barSeg s b c hbc) (barChainComp s (c.val - b.val) (a.val + (b.val - a.val)) hle2) :=
    (q8 s b c hbc (c.val - b.val) h2 (by omega)).trans
      (q6 s (c.val - b.val) h1.symm _ hle2)
  have heq_ac := q8 s a c (Nat.le_trans hab hbc)
    ((b.val - a.val) + (c.val - b.val)) h12 hle12
  have hadd := q11 s (b.val - a.val) (c.val - b.val) a.val hle1 hle2 hle12
  have hcomp_eq : ∀ {X Y Z Y' Z' : A.Obj} (f : A.Hom Y Z) (f' : A.Hom Y' Z')
      (g : A.Hom X Y) (g' : A.Hom X Y'),
      Y = Y' → Z = Z' → HEq f f' → HEq g g' → HEq (A.comp f g) (A.comp f' g') := by
    intro X Y Z Y' Z' f f' g g' hY hZ hf hg
    subst hY; subst hZ
    rw [eq_of_heq hf, eq_of_heq hg]
  have hL : HEq (A.comp (barSeg s b c hbc) (barSeg s a b hab))
      (A.comp (barChainComp s (c.val - b.val) (a.val + (b.val - a.val)) hle2)
        (barChainComp s (b.val - a.val) a.val hle1)) :=
    hcomp_eq _ _ _ _ (congrArg s.objs (Fin.ext h1.symm)) (congrArg s.objs (Fin.ext (by dsimp; omega))) heq_bc heq_ab
  exact eq_of_heq (hL.trans (hadd.trans heq_ac.symm))

private theorem q13 {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    ∀ (d : Nat) (a b : Fin (m + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (barMap θ s) a b hab = barSeg s (θ.toFun a) (θ.toFun b) (θ.mono hab)
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [q9, q9]; rfl
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin m, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := q13 θ s d a b'.castSucc hab' hd'
    rw [← q12 (barMap θ s) a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [ih, q10]
    dsimp [barMap]
    exact q12 s (θ.toFun a) (θ.toFun b'.castSucc) (θ.toFun b'.succ)
      (θ.mono hab') (θ.mono (Nat.le_succ b'.val))

private theorem q14 {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) (a b : Fin (m + 1)) (hab : a.val ≤ b.val) :
    barSeg (barMap θ s) a b hab = barSeg s (θ.toFun a) (θ.toFun b) (θ.mono hab) :=
  q13 θ s (b.val - a.val) a b hab rfl

private theorem q15 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) : barMap (SimplexHom.id n) s = s := by
  apply q3
  · rfl
  · exact heq_of_eq ((congrArg (fun g => A.comp g s.head) (q9 s ⟨0, Nat.zero_lt_succ n⟩ (Nat.zero_le _))).trans (A.id_comp s.head))
  · intro i
    exact heq_of_eq (q10 s i)
  · exact heq_of_eq ((congrArg (A.comp s.tail) (q9 s ⟨n, Nat.lt_succ_self n⟩ (Nat.le_refl _))).trans (A.comp_id s.tail))

private theorem q16 {A : SmallCat.{u}} {A0 B0 : A.Obj} {k m n : Nat}
    (g : SimplexHom m n) (f : SimplexHom k m) (s : BarSimplex A A0 B0 n) :
    barMap (SimplexHom.comp g f) s = barMap f (barMap g s) := by
  apply q3
  · rfl
  · refine heq_of_eq ?_
    change A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (g.toFun (f.toFun ⟨0, Nat.zero_lt_succ k⟩)) (Nat.zero_le _)) s.head =
      A.comp (barSeg (barMap g s) ⟨0, Nat.zero_lt_succ m⟩ (f.toFun ⟨0, Nat.zero_lt_succ k⟩) (Nat.zero_le _))
        (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (g.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head)
    rw [q14 g s ⟨0, Nat.zero_lt_succ m⟩ (f.toFun ⟨0, Nat.zero_lt_succ k⟩) (Nat.zero_le _)]
    exact ((A.comp_assoc _ _ _).trans (congrArg (fun h => A.comp h s.head) (q12 s _ _ _ _ _))).symm
  · intro i
    exact heq_of_eq (q14 g s (f.toFun i.castSucc) (f.toFun i.succ) (f.mono (Nat.le_succ i.val))).symm
  · refine heq_of_eq ?_
    change A.comp s.tail (barSeg s (g.toFun (f.toFun ⟨k, Nat.lt_succ_self k⟩)) ⟨n, Nat.lt_succ_self n⟩
      (Nat.le_of_lt_succ (g.toFun (f.toFun ⟨k, Nat.lt_succ_self k⟩)).isLt)) =
      A.comp (A.comp s.tail (barSeg s (g.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (g.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
        (barSeg (barMap g s) (f.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨m, Nat.lt_succ_self m⟩
          (Nat.le_of_lt_succ (f.toFun ⟨k, Nat.lt_succ_self k⟩).isLt))
    rw [q14 g s (f.toFun ⟨k, Nat.lt_succ_self k⟩) ⟨m, Nat.lt_succ_self m⟩
      (Nat.le_of_lt_succ (f.toFun ⟨k, Nat.lt_succ_self k⟩).isLt)]
    exact ((A.comp_assoc _ _ _).symm.trans (congrArg (A.comp s.tail) (q12 s _ _ _ _ _))).symm

private theorem q17 {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) :
    barTotalComp (barMap θ s) = barTotalComp s := by
  dsimp only [barTotalComp]
  rw [q14 θ s ⟨0, Nat.zero_lt_succ m⟩ ⟨m, Nat.lt_succ_self m⟩ (Nat.zero_le _)]
  dsimp only [barMap]
  have h1 : A.comp (barSeg s (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (θ.toFun ⟨m, Nat.lt_succ_self m⟩)
      (θ.mono (Nat.zero_le _)))
      (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head) =
      A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨m, Nat.lt_succ_self m⟩) (Nat.zero_le _)) s.head :=
    (A.comp_assoc _ _ _).trans (congrArg (fun g => A.comp g s.head) (q12 s _ _ _ _ _))
  rw [h1]
  have h2 : A.comp (A.comp s.tail (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
      (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
      (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨m, Nat.lt_succ_self m⟩) (Nat.zero_le _)) s.head) =
      A.comp s.tail (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _)) s.head) := by
    rw [← A.comp_assoc s.tail, A.comp_assoc (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) _ _), q12]
  exact h2

private def q18 (A : SmallCat.{u}) (A0 B0 : A.Obj) : SSet.{u} where
  obj := BarSimplex A A0 B0
  map := barMap
  map_id := q15
  map_comp := q16

-- ============================================================================
-- Section 3: Strong Deformation Retraction q18 A A0 B0 -> ConstSSet (A.Hom A0 B0)
-- ============================================================================

private def q19 {A : SmallCat.{u}} {A0 B0 : A.Obj} (n : Nat) (f : A.Hom A0 B0) :
    BarSimplex A A0 B0 n where
  objs := fun _ => A0
  head := A.id A0
  step := fun _ => A.id A0
  tail := f

private theorem q20 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (f : A.Hom A0 B0) :
    ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (q19 (A0 := A0) n f) a b hab = A.id A0
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq; exact q9 _ _ _
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin n, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := q20 f d a b'.castSucc hab' hd'
    rw [← q12 _ a b'.castSucc b'.succ hab' (Nat.le_succ b'.val), ih, q10]
    exact A.id_comp (A.id A0)

private theorem q21 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (f : A.Hom A0 B0) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (q19 (A0 := A0) n f) a b hab = A.id A0 :=
  q20 f (b.val - a.val) a b hab rfl

private def q22 (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SSetHom (q18 A A0 B0) (ConstSSet (A.Hom A0 B0)) where
  app := fun _ s => barTotalComp s
  nat := fun θ s => q17 θ s

private def q23 (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SSetHom (ConstSSet (A.Hom A0 B0)) (q18 A A0 B0) where
  app := fun n f => q19 n f
  nat := fun {m n} θ f => by
    dsimp [ConstSSet, q18]
    apply q3
    · rfl
    · exact heq_of_eq (((congrArg (fun g => A.comp g (A.id A0))
        (q21 f _ _ _)).trans (A.id_comp (A.id A0))).symm)
    · intro i
      exact heq_of_eq (q21 f (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val))).symm
    · exact heq_of_eq (((congrArg (A.comp f) (q21 f _ _ _)).trans (A.comp_id f)).symm)

private theorem q24 (A : SmallCat.{u}) (A0 B0 : A.Obj) (n : Nat) (f : A.Hom A0 B0) :
    (q22 A A0 B0).app n ((q23 A A0 B0).app n f) = f :=
  (congrArg (A.comp f) ((congrArg (fun g => A.comp g (A.id A0))
    (q21 f _ _ _)).trans (A.id_comp (A.id A0)))).trans (A.comp_id f)

-- Simplicial contracting homotopy H : q18 A A0 B0 x Delta[1] -> q18 A A0 B0
private def q25 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (i : Fin (n + 1)) : A.Obj :=
  if (α.toFun i).val = 0 then A0 else s.objs i

private def q26 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    A.Hom (q25 s α a) (q25 s α b) := by
  unfold q25
  split
  · split
    · exact A.id A0
    · exact A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _)) s.head
  · rename_i ha
    split
    · rename_i hb
      have hle : (α.toFun a).val ≤ (α.toFun b).val := α.mono hab
      omega
    · exact barSeg s a b hab

private theorem q27 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) {i : Fin (n + 1)}
    (h : (α.toFun i).val = 0) : q25 s α i = A0 := by
  unfold q25; rw [if_pos h]

private theorem q28 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) {i : Fin (n + 1)}
    (h : (α.toFun i).val ≠ 0) : q25 s α i = s.objs i := by
  unfold q25; rw [if_neg h]

private theorem q29 {P : Prop} {motive : Decidable P → Sort _}
    (fF : ∀ h : ¬P, motive (isFalse h)) (fT : ∀ h : P, motive (isTrue h))
    (d : Decidable P) (h : P) :
    HEq (@Decidable.rec P motive fF fT d) (fT h) := by
  cases d with
  | isFalse hne => exact absurd h hne
  | isTrue _ => rfl

private theorem q30 {P : Prop} {motive : Decidable P → Sort _}
    (fF : ∀ h : ¬P, motive (isFalse h)) (fT : ∀ h : P, motive (isTrue h))
    (d : Decidable P) (h : ¬P) :
    HEq (@Decidable.rec P motive fF fT d) (fF h) := by
  cases d with
  | isFalse _ => rfl
  | isTrue heq => exact absurd heq h

private theorem q31 {α β : Sort _} (h : α = β) (x : β) : HEq (h.mpr x) x := by
  subst h; rfl

private theorem q32 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (ha : (α.toFun a).val = 0) (hb : (α.toFun b).val = 0) :
    HEq (q26 s α a b hab) (A.id A0) := by
  dsimp [q26, q25]
  apply HEq.trans (q29 _ _ _ ha)
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (q29 _ _ _ hb)
  exact cast_heq _ _

private theorem q33 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (ha : (α.toFun a).val = 0) (hb : (α.toFun b).val ≠ 0) :
    HEq (q26 s α a b hab) (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _)) s.head) := by
  dsimp [q26, q25]
  apply HEq.trans (q29 _ _ _ ha)
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (q30 _ _ _ hb)
  exact cast_heq _ _

private theorem q34 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val)
    (ha : (α.toFun a).val ≠ 0) (hb : (α.toFun b).val ≠ 0) :
    HEq (q26 s α a b hab) (barSeg s a b hab) := by
  dsimp [q26, q25]
  apply HEq.trans (q30 _ _ _ ha)
  apply HEq.trans (cast_heq _ _)
  apply HEq.trans (q30 _ _ _ hb)
  exact cast_heq _ _

private theorem q35 {A : SmallCat.{u}} {X X' Y Y' Z Z' : A.Obj}
    (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    {g : A.Hom Y Z} {g' : A.Hom Y' Z'} {f : A.Hom X Y} {f' : A.Hom X' Y'}
    (hg : HEq g g') (hf : HEq f f') :
    HEq (A.comp g f) (A.comp g' f') := by
  subst hX; subst hY; subst hZ; cases eq_of_heq hg; cases eq_of_heq hf; rfl

private theorem q36 {A : SmallCat.{u}} {X X' : A.Obj} (h : X = X') :
    HEq (A.id X) (A.id X') := by
  subst h; rfl

private theorem q37 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a : Fin (n + 1)) (h : a.val ≤ a.val) :
    q26 s α a a h = A.id (q25 s α a) := by
  match Nat.decEq (α.toFun a).val 0 with
  | isTrue ha =>
    exact eq_of_heq ((q32 s α a a h ha ha).trans (q36 (q27 s α ha).symm))
  | isFalse ha =>
    exact eq_of_heq ((q34 s α a a h ha ha).trans
      ((heq_of_eq (q9 s a h)).trans (q36 (q28 s α ha).symm)))

private theorem q38 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b c : Fin (n + 1))
    (hab : a.val ≤ b.val) (hbc : b.val ≤ c.val) :
    A.comp (q26 s α b c hbc) (q26 s α a b hab) = q26 s α a c (Nat.le_trans hab hbc) := by
  match Nat.decEq (α.toFun a).val 0, Nat.decEq (α.toFun b).val 0, Nat.decEq (α.toFun c).val 0 with
  | isTrue ha, isTrue hb, isTrue hc =>
    have hL := q35 (q27 s α ha) (q27 s α hb) (q27 s α hc)
      (q32 s α b c hbc hb hc) (q32 s α a b hab ha hb)
    have hR := q32 s α a c (Nat.le_trans hab hbc) ha hc
    exact eq_of_heq (hL.trans ((heq_of_eq (A.id_comp (A.id A0))).trans hR.symm))
  | isTrue ha, isTrue hb, isFalse hc =>
    have hL := q35 (q27 s α ha) (q27 s α hb) (q28 s α hc)
      (q33 s α b c hbc hb hc) (q32 s α a b hab ha hb)
    have hR := q33 s α a c (Nat.le_trans hab hbc) ha hc
    exact eq_of_heq (hL.trans ((heq_of_eq (A.comp_id _)).trans hR.symm))
  | isTrue ha, isFalse hb, isTrue hc =>
    have hle : (α.toFun b).val ≤ (α.toFun c).val := α.mono hbc; omega
  | isTrue ha, isFalse hb, isFalse hc =>
    have hL := q35 (q27 s α ha) (q28 s α hb) (q28 s α hc)
      (q34 s α b c hbc hb hc) (q33 s α a b hab ha hb)
    have hR := q33 s α a c (Nat.le_trans hab hbc) ha hc
    have hEq : A.comp (barSeg s b c hbc) (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ b (Nat.zero_le _)) s.head) =
        A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ c (Nat.zero_le _)) s.head := by
      rw [A.comp_assoc, q12]
    exact eq_of_heq (hL.trans ((heq_of_eq hEq).trans hR.symm))
  | isFalse ha, isTrue hb, _ =>
    have hle : (α.toFun a).val ≤ (α.toFun b).val := α.mono hab; omega
  | isFalse ha, isFalse hb, isTrue hc =>
    have hle : (α.toFun b).val ≤ (α.toFun c).val := α.mono hbc; omega
  | isFalse ha, isFalse hb, isFalse hc =>
    have hL := q35 (q28 s α ha) (q28 s α hb) (q28 s α hc)
      (q34 s α b c hbc hb hc) (q34 s α a b hab ha hb)
    have hR := q34 s α a c (Nat.le_trans hab hbc) ha hc
    exact eq_of_heq (hL.trans ((heq_of_eq (q12 s a b c hab hbc)).trans hR.symm))

private def q39 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) : BarSimplex A A0 B0 n where
  objs := q25 s α
  head := by
    unfold q25
    split
    · exact A.id A0
    · exact s.head
  step := fun i => q26 s α i.castSucc i.succ (Nat.le_succ i.val)
  tail := by
    unfold q25
    split
    · exact barTotalComp s
    · exact s.tail

private theorem q40 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) :
    ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (q39 s α) a b hab = q26 s α a b hab
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [q9, q37]
    rfl
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin n, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := q40 s α d a b'.castSucc hab' hd'
    rw [← q12 (q39 s α) a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [ih, q10]
    exact q38 s α a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)

private theorem q41 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (q39 s α) a b hab = q26 s α a b hab :=
  q40 s α (b.val - a.val) a b hab rfl

private theorem q42 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val = 0) :
    HEq (q39 s α).head (A.id A0) := by
  dsimp [q39, q25]
  exact (q29 _ _ _ h).trans (q31 _ _)

private theorem q43 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val ≠ 0) :
    HEq (q39 s α).head s.head := by
  dsimp [q39, q25]
  exact (q30 _ _ _ h).trans (q31 _ _)

private theorem q44 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨n, Nat.lt_succ_self n⟩).val = 0) :
    HEq (q39 s α).tail (barTotalComp s) := by
  dsimp [q39, q25]
  exact (q29 _ _ _ h).trans (cast_heq _ _)

private theorem q45 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1)
    (h : (α.toFun ⟨n, Nat.lt_succ_self n⟩).val ≠ 0) :
    HEq (q39 s α).tail s.tail := by
  dsimp [q39, q25]
  exact (q30 _ _ _ h).trans (cast_heq _ _)

private theorem q46 {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) (α : SimplexHom n 1) :
    q39 (barMap θ s) (SimplexHom.comp α θ) = barMap θ (q39 s α) := by
  apply q3
  · funext i; rfl
  · change HEq (q39 (barMap θ s) (SimplexHom.comp α θ)).head
      (A.comp (barSeg (q39 s α) ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))
        (q39 s α).head)
    rw [q41]
    match Nat.decEq (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val 0,
          Nat.decEq (α.toFun (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)).val 0 with
    | isTrue h0, isTrue hθ0 =>
      have hL := q42 (barMap θ s) (SimplexHom.comp α θ) hθ0
      have hR := q35 rfl (q27 s α h0) (q27 s α hθ0)
        (q32 s α ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _) h0 hθ0)
        (q42 s α h0)
      exact hL.trans ((heq_of_eq (A.id_comp (A.id A0)).symm).trans hR.symm)
    | isTrue h0, isFalse hθ0 =>
      have hL := q43 (barMap θ s) (SimplexHom.comp α θ) hθ0
      have hR := q35 rfl (q27 s α h0) (q28 s α hθ0)
        (q33 s α ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _) h0 hθ0)
        (q42 s α h0)
      exact hL.trans ((heq_of_eq (A.comp_id _).symm).trans hR.symm)
    | isFalse h0, isTrue hθ0 =>
      have hle : (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val ≤ (α.toFun (θ.toFun ⟨0, Nat.zero_lt_succ m⟩)).val :=
        α.mono (Nat.zero_le _)
      omega
    | isFalse h0, isFalse hθ0 =>
      have hL := q43 (barMap θ s) (SimplexHom.comp α θ) hθ0
      have hR := q35 rfl (q28 s α h0) (q28 s α hθ0)
        (q34 s α ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _) h0 hθ0)
        (q43 s α h0)
      exact hL.trans hR.symm
  · intro i
    change HEq (q26 (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val))
      (barSeg (q39 s α) (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)))
    rw [q41]
    match Nat.decEq (α.toFun (θ.toFun i.castSucc)).val 0,
          Nat.decEq (α.toFun (θ.toFun i.succ)).val 0 with
    | isTrue ha, isTrue hb =>
      have hL := q32 (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := q32 s α (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)) ha hb
      exact hL.trans hR.symm
    | isTrue ha, isFalse hb =>
      have hL := q33 (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := q33 s α (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)) ha hb
      have hEq : A.comp (barSeg (barMap θ s) ⟨0, Nat.zero_lt_succ m⟩ i.succ (Nat.zero_le _)) (barMap θ s).head =
          A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun i.succ) (Nat.zero_le _)) s.head := by
        rw [q14 θ s ⟨0, Nat.zero_lt_succ m⟩ i.succ (Nat.zero_le _)]
        dsimp only [barMap]
        exact (A.comp_assoc _ _ _).trans (congrArg (fun g => A.comp g s.head) (q12 s _ _ _ _ _))
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isFalse ha, isTrue hb =>
      have hle : (α.toFun (θ.toFun i.castSucc)).val ≤ (α.toFun (θ.toFun i.succ)).val :=
        α.mono (θ.mono (Nat.le_succ i.val))
      omega
    | isFalse ha, isFalse hb =>
      have hL := q34 (barMap θ s) (SimplexHom.comp α θ) i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := q34 s α (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)) ha hb
      exact hL.trans ((heq_of_eq (q14 θ s i.castSucc i.succ (Nat.le_succ i.val))).trans hR.symm)
  · change HEq (q39 (barMap θ s) (SimplexHom.comp α θ)).tail
      (A.comp (q39 s α).tail
        (barSeg (q39 s α) (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
    rw [q41]
    match Nat.decEq (α.toFun (θ.toFun ⟨m, Nat.lt_succ_self m⟩)).val 0,
          Nat.decEq (α.toFun ⟨n, Nat.lt_succ_self n⟩).val 0 with
    | isTrue hθm, isTrue hn =>
      have hL := q44 (barMap θ s) (SimplexHom.comp α θ) hθm
      have hR := q35 (q27 s α hθm) (q27 s α hn) rfl
        (q44 s α hn)
        (q32 s α (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) hθm hn)
      have hEq : barTotalComp (barMap θ s) = A.comp (barTotalComp s) (A.id A0) := by
        rw [q17, A.comp_id]
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isTrue hθm, isFalse hn =>
      have hL := q44 (barMap θ s) (SimplexHom.comp α θ) hθm
      have hR := q35 (q27 s α hθm) (q28 s α hn) rfl
        (q45 s α hn)
        (q33 s α (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) hθm hn)
      have hEq : barTotalComp (barMap θ s) =
          A.comp s.tail (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _)) s.head) :=
        q17 θ s
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isFalse hθm, isTrue hn =>
      have hle : (α.toFun (θ.toFun ⟨m, Nat.lt_succ_self m⟩)).val ≤
          (α.toFun ⟨n, Nat.lt_succ_self n⟩).val :=
        α.mono (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)
      omega
    | isFalse hθm, isFalse hn =>
      have hL := q45 (barMap θ s) (SimplexHom.comp α θ) hθm
      have hR := q35 (q28 s α hθm) (q28 s α hn) rfl
        (q45 s α hn)
        (q34 s α (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt) hθm hn)
      exact hL.trans hR.symm

private theorem q47 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) :
    q39 s (SimplexHom.const n 1 ⟨0, by decide⟩) = q19 n (barTotalComp s) := by
  apply q3
  · funext i; simp [q39, q19, q25, SimplexHom.const]
  · simp [q39, q19, q25, SimplexHom.const]; rfl
  · intro i
    simp [q39, q19, q26, q25, SimplexHom.const]; rfl
  · simp [q39, q19, q25, SimplexHom.const]; rfl

private theorem q48 {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) :
    q39 s (SimplexHom.const n 1 ⟨1, by decide⟩) = s := by
  apply q3
  · funext i; simp [q39, q25, SimplexHom.const]
  · simp [q39, q25, SimplexHom.const]; rfl
  · intro i
    simp [q39, q26, q25, SimplexHom.const]
    exact q10 s i
  · simp [q39, q25, SimplexHom.const]; rfl

private def q49 (A : SmallCat.{u}) (A0 B0 : A.Obj) :
    SimplicialDeformationRetract (q18 A A0 B0) (ConstSSet (A.Hom A0 B0)) where
  retract := q22 A A0 B0
  sectionMap := q23 A A0 B0
  retract_section := q24 A A0 B0
  homotopy :=
    { H :=
        { app := fun _ p => q39 p.1 p.2.down
          nat := fun θ p => q46 θ p.1 p.2.down }
      at_zero := fun _ s => q47 s
      at_one := fun _ s => q48 s }

-- ============================================================================
-- Section 4: Simplicial Category Case (Bisimplicial Bar Object & Diagonal)
-- ============================================================================

private theorem q50 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    ∀ (d : Nat) (a b : Fin (n + 1)) (hab : a.val ≤ b.val), b.val - a.val = d →
      barSeg (simpBarVMap φ s) a b hab =
        (A.Hom (s.objs a) (s.objs b)).map φ (barSeg s a b hab)
  | 0, a, b, hab, hd => by
    have hEq : a = b := Fin.ext (by omega)
    subst hEq
    rw [q9 (A := A.levelCat l) (simpBarVMap φ s) a hab, q9 (A := A.levelCat k) s a hab]
    exact (A.id_nat φ).symm
  | d + 1, a, b, hab, hd => by
    obtain ⟨b', hb'_succ⟩ : ∃ b' : Fin n, b'.succ = b :=
      ⟨⟨b.val - 1, by omega⟩, Fin.ext (by dsimp; omega)⟩
    subst hb'_succ
    have hab' : a.val ≤ b'.castSucc.val := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have hd' : b'.castSucc.val - a.val = d := by dsimp [Fin.castSucc, Fin.succ] at hab hd ⊢; omega
    have ih := q50 φ s d a b'.castSucc hab' hd'
    rw [← q12 (simpBarVMap φ s) a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [← q12 s a b'.castSucc b'.succ hab' (Nat.le_succ b'.val)]
    rw [ih, q10 (A := A.levelCat l) (simpBarVMap φ s) b', q10 (A := A.levelCat k) s b']
    exact (A.comp_nat φ (s.step b') (barSeg s a b'.castSucc hab')).symm

private theorem q51 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n)
    (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    barSeg (simpBarVMap φ s) a b hab =
      (A.Hom (s.objs a) (s.objs b)).map φ (barSeg s a b hab) :=
  q50 φ s (b.val - a.val) a b hab rfl

private theorem q52 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n k : Nat}
    (s : BarSimplex (A.levelCat k) A0 B0 n) :
    simpBarVMap (SimplexHom.id k) s = s := by
  apply q3
  · rfl
  · exact heq_of_eq ((A.Hom A0 _).map_id s.head)
  · intro i; exact heq_of_eq ((A.Hom _ _).map_id (s.step i))
  · exact heq_of_eq ((A.Hom _ B0).map_id s.tail)

private theorem q53 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n j l k : Nat}
    (g : SimplexHom l k) (f : SimplexHom j l) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    simpBarVMap (SimplexHom.comp g f) s = simpBarVMap f (simpBarVMap g s) := by
  apply q3
  · rfl
  · exact heq_of_eq ((A.Hom A0 _).map_comp g f s.head)
  · intro i; exact heq_of_eq ((A.Hom _ _).map_comp g f (s.step i))
  · exact heq_of_eq ((A.Hom _ B0).map_comp g f s.tail)

private theorem q54 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {m n l k : Nat}
    (θ : SimplexHom m n) (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    barMap θ (simpBarVMap φ s) = simpBarVMap φ (barMap θ s) := by
  apply q3
  · rfl
  · refine heq_of_eq ?_
    change A.comp l (barSeg (simpBarVMap φ s) ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _))
      ((A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head) =
      (A.Hom A0 (s.objs (θ.toFun ⟨0, Nat.zero_lt_succ m⟩))).map φ
        (A.comp k (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head)
    rw [q51]
    exact (A.comp_nat φ _ _).symm
  · intro i
    exact heq_of_eq (q51 φ s (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val)))
  · refine heq_of_eq ?_
    change A.comp l ((A.Hom (s.objs ⟨n, Nat.lt_succ_self n⟩) B0).map φ s.tail)
      (barSeg (simpBarVMap φ s) (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
        (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)) =
      (A.Hom (s.objs (θ.toFun ⟨m, Nat.lt_succ_self m⟩)) B0).map φ
        (A.comp k s.tail (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
          (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt)))
    rw [q51]
    exact (A.comp_nat φ _ _).symm

private theorem q55 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    barTotalComp (simpBarVMap φ s) = (A.Hom A0 B0).map φ (barTotalComp s) := by
  change A.comp l ((A.Hom (s.objs ⟨n, Nat.lt_succ_self n⟩) B0).map φ s.tail)
    (A.comp l (barSeg (simpBarVMap φ s) ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _))
      ((A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head)) =
    (A.Hom A0 B0).map φ
      (A.comp k s.tail (A.comp k (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le _)) s.head))
  rw [q51]
  exact (congrArg (A.comp l _) (A.comp_nat φ _ _).symm).trans (A.comp_nat φ _ _).symm

private theorem q56 {A : SimplicialCat.{u}} {l k : Nat} (φ : SimplexHom l k)
    {X X' Y Y' : A.Obj} (hX : X = X') (hY : Y = Y')
    {f : (A.Hom X Y).obj k} {f' : (A.Hom X' Y').obj k} (hf : HEq f f') :
    HEq ((A.Hom X Y).map φ f) ((A.Hom X' Y').map φ f') := by
  subst hX; subst hY; cases eq_of_heq hf; rfl

private theorem q57 {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) (α : SimplexHom n 1) :
    q39 (simpBarVMap φ s) α = simpBarVMap φ (q39 s α) := by
  apply q3
  · funext i; rfl
  · match Nat.decEq (α.toFun ⟨0, Nat.zero_lt_succ n⟩).val 0 with
    | isTrue h =>
      have hL := q42 (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := q56 φ rfl (q27 (A := A.levelCat k) s α h)
        (q42 (A := A.levelCat k) s α h)
      exact hL.trans ((heq_of_eq (A.id_nat φ).symm).trans hR.symm)
    | isFalse h =>
      have hL := q43 (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := q56 φ rfl (q28 (A := A.levelCat k) s α h)
        (q43 (A := A.levelCat k) s α h)
      exact hL.trans hR.symm
  · intro i
    match Nat.decEq (α.toFun i.castSucc).val 0, Nat.decEq (α.toFun i.succ).val 0 with
    | isTrue ha, isTrue hb =>
      have hL := q32 (A := A.levelCat l) (simpBarVMap φ s) α i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := q56 φ (q27 (A := A.levelCat k) s α ha)
        (q27 (A := A.levelCat k) s α hb)
        (q32 (A := A.levelCat k) s α i.castSucc i.succ (Nat.le_succ i.val) ha hb)
      exact hL.trans ((heq_of_eq (A.id_nat φ).symm).trans hR.symm)
    | isTrue ha, isFalse hb =>
      have hL := q33 (A := A.levelCat l) (simpBarVMap φ s) α i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := q56 φ (q27 (A := A.levelCat k) s α ha)
        (q28 (A := A.levelCat k) s α hb)
        (q33 (A := A.levelCat k) s α i.castSucc i.succ (Nat.le_succ i.val) ha hb)
      have hEq : A.comp l (barSeg (simpBarVMap φ s) ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _))
          ((A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head) =
          (A.Hom A0 (s.objs i.succ)).map φ
            (A.comp k (barSeg s ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _)) s.head) := by
        rw [q51 φ s ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _)]
        exact (A.comp_nat φ (barSeg s ⟨0, Nat.zero_lt_succ n⟩ i.succ (Nat.zero_le _)) s.head).symm
      exact hL.trans ((heq_of_eq hEq).trans hR.symm)
    | isFalse ha, isTrue hb =>
      have hle : (α.toFun i.castSucc).val ≤ (α.toFun i.succ).val := α.mono (Nat.le_succ i.val)
      omega
    | isFalse ha, isFalse hb =>
      have hL := q34 (A := A.levelCat l) (simpBarVMap φ s) α i.castSucc i.succ (Nat.le_succ i.val) ha hb
      have hR := q56 φ (q28 (A := A.levelCat k) s α ha)
        (q28 (A := A.levelCat k) s α hb)
        (q34 (A := A.levelCat k) s α i.castSucc i.succ (Nat.le_succ i.val) ha hb)
      exact hL.trans ((heq_of_eq (q51 φ s i.castSucc i.succ (Nat.le_succ i.val))).trans hR.symm)
  · match Nat.decEq (α.toFun ⟨n, Nat.lt_succ_self n⟩).val 0 with
    | isTrue h =>
      have hL := q44 (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := q56 φ (q27 (A := A.levelCat k) s α h) rfl
        (q44 (A := A.levelCat k) s α h)
      exact hL.trans ((heq_of_eq (q55 φ s)).trans hR.symm)
    | isFalse h =>
      have hL := q45 (A := A.levelCat l) (simpBarVMap φ s) α h
      have hR := q56 φ (q28 (A := A.levelCat k) s α h) rfl
        (q45 (A := A.levelCat k) s α h)
      exact hL.trans hR.symm

private def q58 (A : SimplicialCat.{u}) (A0 B0 : A.Obj) : BisimplicialSet.{u} where
  obj := fun n k => BarSimplex (A.levelCat k) A0 B0 n
  hmap := barMap
  vmap := simpBarVMap
  hmap_id := q15
  hmap_comp := q16
  vmap_id := q52
  vmap_comp := q53
  hv_comm := q54

private def q59 (A : SimplicialCat.{u}) (A0 B0 : A.Obj) :
    SimplicialDeformationRetract (q58 A A0 B0).diag (A.Hom A0 B0) where
  retract :=
    { app := fun _ s => barTotalComp s
      nat := fun {l k} θ s => by
        dsimp [BisimplicialSet.diag, q58]
        exact (q55 θ (barMap (A := A.levelCat k) θ s)).trans
          (congrArg ((A.Hom A0 B0).map θ) (q17 (A := A.levelCat k) θ s)) }
  sectionMap :=
    { app := fun k f => q19 (A := A.levelCat k) (A0 := A0) (B0 := B0) k f
      nat := fun {l k} θ f => by
        change q19 (A := A.levelCat l) l ((A.Hom A0 B0).map θ f) =
          simpBarVMap θ (barMap (A := A.levelCat k) θ (q19 (A := A.levelCat k) k f))
        refine Eq.trans ?_ (congrArg (simpBarVMap θ) ((q23 (A.levelCat k) A0 B0).nat θ f))
        apply q3
        · rfl
        · exact heq_of_eq (A.id_nat θ).symm
        · intro i
          exact heq_of_eq (A.id_nat θ).symm
        · rfl }
  retract_section := fun k f => q24 (A.levelCat k) A0 B0 k f
  homotopy :=
    { H :=
        { app := fun _ p => q39 p.1 p.2.down
          nat := fun {l k} θ p => by
            dsimp [SSetProd, StdSimplexU, BisimplicialSet.diag, q58]
            exact (q57 θ (barMap (A := A.levelCat k) θ p.1)
              (SimplexHom.comp p.2.down θ)).trans
              (congrArg (simpBarVMap θ) (q46 (A := A.levelCat k) θ p.1 p.2.down)) }
      at_zero := fun _ s => q47 s
      at_one := fun _ s => q48 s }

-- ============================================================================
-- Section 5: Non-Degenerate Witnesses (Conjuncts 3 & 4)
-- ============================================================================

private theorem q60 :
    ∃ (B : SSet.{0}) (e : ∀ n, B.obj n ≃ BarSimplex BoolCat false true n),
      (∀ {m n} (θ : SimplexHom m n) (x : B.obj n), e m (B.map θ x) = barMap θ (e n x)) ∧
      Nonempty (IsCoend (discreteVertical B) B) ∧
      Nonempty (SimplicialDeformationRetract B (ConstSSet (BoolCat.Hom false true))) ∧
      (∃ x y : B.obj 0, x ≠ y) ∧
      IsEmpty (SSetIso B (ConstSSet (BoolCat.Hom false true))) := by
  refine ⟨q18 BoolCat false true, fun _ => Equiv.refl _, fun _ _ => rfl,
    ⟨q2 _⟩, ⟨q49 BoolCat false true⟩, ?_, ?_⟩
  · let x0 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => false
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inl rfl⟩ }
    let x1 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => true
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inr rfl⟩ }
    refine ⟨x0, x1, fun h => ?_⟩
    have hobj := congrFun (congrArg BarSimplex.objs h) ⟨0, by decide⟩
    exact Bool.noConfusion hobj
  · refine ⟨fun iso => ?_⟩
    let x0 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => false
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inl rfl⟩ }
    let x1 : BarSimplex BoolCat false true 0 :=
      { objs := fun _ => true
        head := ⟨Or.inl rfl⟩
        step := fun i => Fin.elim0 i
        tail := ⟨Or.inr rfl⟩ }
    have heq : iso.hom.app 0 x0 = iso.hom.app 0 x1 := by
      cases iso.hom.app 0 x0
      cases iso.hom.app 0 x1
      rfl
    have hinv : x0 = x1 := by
      rw [← iso.inv_hom 0 x0, ← iso.inv_hom 0 x1, heq]
    have hobj := congrFun (congrArg BarSimplex.objs hinv) ⟨0, by decide⟩
    exact Bool.noConfusion hobj

private theorem q61 (σ : SimplexHom 0 1) :
    σ = SimplexHom.const 0 1 ⟨0, by decide⟩ ∨ σ = SimplexHom.const 0 1 ⟨1, by decide⟩ := by
  have hv := (σ.toFun ⟨0, by decide⟩).isLt
  match h : (σ.toFun ⟨0, by decide⟩).val with
  | 0 =>
    left
    apply q0
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact Fin.ext h
  | 1 =>
    right
    apply q0
    intro i
    have hi : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    subst hi
    exact Fin.ext h
  | k + 2 => omega

private theorem q62 :
    ∃ (B : BisimplicialSet.{0})
      (e : ∀ n k, B.obj n k ≃ BarSimplex (ArrowSimpCat.levelCat k) false true n),
      (∀ {m n k} (θ : SimplexHom m n) (x : B.obj n k), e m k (B.hmap θ x) = barMap θ (e n k x)) ∧
      (∀ {n l k} (φ : SimplexHom l k) (x : B.obj n k), e n l (B.vmap φ x) = simpBarVMap φ (e n k x)) ∧
      Nonempty (IsCoend B B.diag) ∧
      Nonempty (SimplicialDeformationRetract B.diag (ArrowSimpCat.Hom false true)) ∧
      (SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨0, by decide⟩ ∧
       SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨1, by decide⟩) ∧
      IsEmpty (SSetIso B.diag (ArrowSimpCat.Hom false true)) := by
  refine ⟨q58 ArrowSimpCat false true, fun _ _ => Equiv.refl _,
    fun _ _ => rfl, fun _ _ => rfl, ⟨q1 _⟩,
    ⟨q59 ArrowSimpCat false true⟩, ?_, ?_⟩
  · constructor
    · intro h
      have h1 := congrArg (fun f : SimplexHom 1 1 => (f.toFun ⟨1, by decide⟩).val) h
      exact Nat.noConfusion h1
    · intro h
      have h0 := congrArg (fun f : SimplexHom 1 1 => (f.toFun ⟨0, by decide⟩).val) h
      exact Nat.noConfusion h0
  · refine ⟨fun iso => ?_⟩
    let c0 : SimplexHom 0 1 := SimplexHom.const 0 1 ⟨0, by decide⟩
    let c1 : SimplexHom 0 1 := SimplexHom.const 0 1 ⟨1, by decide⟩
    let x1 : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
      { objs := fun _ => false, head := PUnit.unit, step := fun i => Fin.elim0 i, tail := c0 }
    let x2 : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
      { objs := fun _ => true, head := c0, step := fun i => Fin.elim0 i, tail := PUnit.unit }
    let x3 : BarSimplex (ArrowSimpCat.levelCat 0) false true 0 :=
      { objs := fun _ => false, head := PUnit.unit, step := fun i => Fin.elim0 i, tail := c1 }
    have h12 : x1 ≠ x2 := fun h =>
      Bool.noConfusion (congrFun (congrArg BarSimplex.objs h) ⟨0, by decide⟩)
    have h23 : x2 ≠ x3 := fun h =>
      Bool.noConfusion (congrFun (congrArg BarSimplex.objs h) ⟨0, by decide⟩)
    have h13 : x1 ≠ x3 := fun h => by
      have ht : c0 = c1 := congrArg (barTotalComp (A := ArrowSimpCat.levelCat 0)) h
      have hv := congrArg (fun f : SimplexHom 0 1 => (f.toFun ⟨0, by decide⟩).val) ht
      exact Nat.noConfusion hv
    have hinj : ∀ a b : BarSimplex (ArrowSimpCat.levelCat 0) false true 0,
        iso.hom.app 0 a = iso.hom.app 0 b → a = b := fun a b hab => by
      rw [← iso.inv_hom 0 a, ← iso.inv_hom 0 b, hab]
    rcases q61 (iso.hom.app 0 x1) with h1 | h1 <;>
    rcases q61 (iso.hom.app 0 x2) with h2 | h2 <;>
    rcases q61 (iso.hom.app 0 x3) with h3 | h3
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))
    · exact h13 (hinj x1 x3 (h1.trans h3.symm))
    · exact h23 (hinj x2 x3 (h2.trans h3.symm))
    · exact h23 (hinj x2 x3 (h2.trans h3.symm))
    · exact h13 (hinj x1 x3 (h1.trans h3.symm))
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))
    · exact h12 (hinj x1 x2 (h1.trans h2.symm))

end OMA_mo_254600_Proof

theorem OMA.solution : type_of% @OMA.S_mo_254600.main := by
  refine ⟨?_, ?_, OMA_mo_254600_Proof.q60, OMA_mo_254600_Proof.q62⟩
  · intro A A0 B0
    exact ⟨OMA_mo_254600_Proof.q18 A A0 B0, fun _ => Equiv.refl _,
      fun _ _ => rfl, ⟨OMA_mo_254600_Proof.q2 _⟩,
      OMA_mo_254600_Proof.q49 A A0 B0, fun _ _ => rfl⟩
  · intro A A0 B0
    exact ⟨OMA_mo_254600_Proof.q58 A A0 B0, fun _ _ => Equiv.refl _,
      fun _ _ => rfl, fun _ _ => rfl, ⟨OMA_mo_254600_Proof.q1 _⟩,
      OMA_mo_254600_Proof.q59 A A0 B0, fun _ _ => rfl⟩
