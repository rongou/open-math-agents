import OMAStatements.S_mo_51099
import Mathlib

-- Problem: mo-51099
-- Upstream: https://mathoverflow.net/questions/51099
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.M51099
open OMA.S_mo_51099

theorem p2_ss {α : Type} (h : Subsingleton α) (a b : α) : a = b := @Subsingleton.elim α h a b

theorem p2_hom_ext {X Y : SimpSet} {f g : SimpHom X Y} (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  cases f; cases g
  congr
  funext n x
  exact h n x

theorem p2_mono_ext {m n : Nat} {f g : MonoMap m n} (h : ∀ i, f.fn i = g.fn i) : f = g := by
  cases f; cases g
  congr
  funext i
  exact h i

def p2_c1 (n : Nat) : MonoMap n 1 :=
  { fn := fun _ => ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, mono := fun _ => Nat.le_refl 1 }

def p2_to0 (n : Nat) : MonoMap n 0 :=
  { fn := fun _ => ⟨0, Nat.zero_lt_one⟩, mono := fun _ => Nat.le_refl 0 }

theorem p2_to0_eq {n : Nat} (f : MonoMap n 0) : f = p2_to0 n :=
  p2_mono_ext (fun i => Fin.ext (Nat.lt_one_iff.mp (f.fn i).isLt))

def p2_P (p : Over (stdSimplex 1)) : Prop :=
  (∀ n, Subsingleton (p.dom.obj n)) ∧ Nonempty (p.dom.obj 0) ∧ ∀ n x, p.proj.app n x = p2_c1 n

theorem p2_iso (p : Over (stdSimplex 1)) (hp : p2_P p) : Nonempty (OverIso p i1Over) := by
  obtain ⟨hs, ⟨x0⟩, hc⟩ := hp
  let g : SimpHom i1Over.dom p.dom :=
    { app := fun n _ => p.dom.map (p2_to0 n) x0
      nat := fun _ _ => p2_ss (hs _) _ _ }
  let h : SimpHom p.dom i1Over.dom :=
    { app := fun n _ => p2_to0 n
      nat := fun _ _ => (p2_to0_eq _).symm }
  refine ⟨OverIso.mk ⟨h, ?_⟩ ⟨g, ?_⟩ ?_ ?_⟩
  · apply p2_hom_ext; intro n x; exact (hc n x).symm
  · apply p2_hom_ext; intro n x; exact hc n _
  · intro n x; exact p2_ss (hs n) _ _
  · intro n y; exact (p2_to0_eq y).symm

theorem p2_notRF (p : Over (stdSimplex 1)) (hp : p2_P p) : ¬ RightFib p := by
  obtain ⟨hs, ⟨x0⟩, hc⟩ := hp
  intro hR
  let u : SimpHom (horn 1 1) p.dom :=
    { app := fun n _ => p.dom.map (p2_to0 n) x0
      nat := fun _ _ => p2_ss (hs _) _ _ }
  have hcomm : SimpHom.comp p.proj u = SimpHom.comp (SimpHom.id _) (hornIncl 1 1) := by
    apply p2_hom_ext; intro n x
    show p.proj.app n _ = x.1
    rw [hc]
    obtain ⟨j, hj1, hj⟩ := x.2
    apply p2_mono_ext; intro i
    have hi := hj i
    apply Fin.ext
    show 1 = (x.1.fn i).val
    have h1 : (x.1.fn i).val ≠ j.val := fun h => hi (Fin.ext h)
    have h2 := (x.1.fn i).isLt
    have h3 := j.isLt
    omega
  obtain ⟨l, _, hl2⟩ := hR 1 1 Nat.zero_lt_one (Nat.le_refl 1) u (SimpHom.id _) hcomm
  have h4 : ((p.proj.app 1 (l.app 1 (MonoMap.id 1))).fn ⟨0, Nat.zero_lt_two⟩) =
      (MonoMap.id 1).fn ⟨0, Nat.zero_lt_two⟩ :=
    congrArg (fun φ : SimpHom (stdSimplex 1) (stdSimplex 1) =>
      (φ.app 1 (MonoMap.id 1)).fn ⟨0, Nat.zero_lt_two⟩) hl2
  rw [hc] at h4
  have h5 := congrArg Fin.val h4
  change (1 : Nat) = 0 at h5
  exact Nat.one_ne_zero h5

theorem p2_P_i1 : p2_P i1Over :=
  ⟨fun _ => ⟨fun a b => (p2_to0_eq a).trans (p2_to0_eq b).symm⟩, ⟨p2_to0 0⟩, fun _ _ => rfl⟩

theorem p2_max_mem : ∀ {r : Nat} (ms : Fin (r + 1) → Bool) (hne : ∃ a, ms a = true),
    ms (maxOfMask ms hne) = true := by
  intro r
  induction r with
  | zero =>
    intro ms hne
    rcases hne with ⟨a, ha⟩
    have ha0 : a = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.isLt))
    rw [ha0] at ha
    exact ha
  | succ r' ih =>
    intro ms hne
    unfold maxOfMask
    split
    · rename_i hm; exact hm
    · exact ih (fun i => ms ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) _

theorem p2_kan_s (p : Over (stdSimplex 1)) (hc : ∀ n x, p.proj.app n x = p2_c1 n) (n : Nat)
    (x : (kanExOver (stdSimplex 1) p).dom.obj n) : x.1.1 = p2_c1 n := by
  apply p2_mono_ext; intro i
  have hne : ∃ a : Fin (n + 1), decide (a = i) = true := ⟨i, by simp⟩
  let c : (sdSimplex n).obj 0 :=
    ⟨fun _ => (⟨fun j => decide (j = i), hne⟩ : NESubset n), by intro _ _ _ k h; exact h⟩
  have h : x.1.1.fn (maxOfMask (fun j => decide (j = i)) hne) =
      (p.proj.app 0 (x.1.2.app 0 c)).fn ⟨0, Nat.zero_lt_one⟩ :=
    congrArg (fun φ : SimpHom (sdSimplex n) (stdSimplex 1) =>
      (φ.app 0 c).fn ⟨0, Nat.zero_lt_one⟩) x.2
  have hmi : maxOfMask (fun j => decide (j = i)) hne = i :=
    of_decide_eq_true (p2_max_mem (fun j => decide (j = i)) hne)
  rw [hmi, hc] at h
  exact h

theorem p2_kan_step (p : Over (stdSimplex 1)) (hp : p2_P p) :
    p2_P (kanExOver (stdSimplex 1) p) := by
  obtain ⟨hs, ⟨x0⟩, hc⟩ := hp
  refine ⟨fun n => ⟨fun x y => ?_⟩, ?_, fun n x => p2_kan_s p hc n x⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact (p2_kan_s p hc n x).trans (p2_kan_s p hc n y).symm
    · exact p2_hom_ext (fun m z => p2_ss (hs m) _ _)
  · let e : SimpHom (sdSimplex 0) p.dom :=
      { app := fun m _ => p.dom.map (p2_to0 m) x0
        nat := fun _ _ => p2_ss (hs _) _ _ }
    refine ⟨⟨(p2_c1 0, e), ?_⟩⟩
    apply p2_hom_ext; intro m c
    show MonoMap.comp (p2_c1 0) _ = p.proj.app m _
    rw [hc]
    exact p2_mono_ext (fun _ => rfl)

theorem p2_kan_iter (k : Nat) : p2_P (iterKanExOver (stdSimplex 1) k i1Over) := by
  induction k with
  | zero => exact p2_P_i1
  | succ k ih => exact p2_kan_step _ ih

def p2_yon (Y : SimpSet) (n : Nat) (y : Y.obj n) : SimpHom (stdSimplex n) Y where
  app := fun _ f => Y.map f y
  nat := fun f g => Y.map_comp g f y

theorem p2_yon_comp {Y Z : SimpSet} (φ : SimpHom Y Z) (n : Nat) (y : Y.obj n) :
    p2_yon Z n (φ.app n y) = SimpHom.comp φ (p2_yon Y n y) :=
  p2_hom_ext (fun _ f => (φ.nat f y).symm)

theorem p2_adj_inj (A : SimpAdjWithCounit) {X Y : SimpSet} {a b : SimpHom (A.SdObj X) Y}
    (h : (A.adj X Y).toFun a = (A.adj X Y).toFun b) : a = b := by
  rw [← (A.adj X Y).left_inv a, h, (A.adj X Y).left_inv b]

theorem p2_ex_sub (A : SimpAdjWithCounit) (X : SimpSet) (hs : ∀ n, Subsingleton (X.obj n))
    (n : Nat) (a b : (A.ExObj X).obj n) : a = b := by
  have h : (A.adj (stdSimplex n) X).invFun (p2_yon _ n a) =
      (A.adj (stdSimplex n) X).invFun (p2_yon _ n b) :=
    p2_hom_ext (fun m _ => p2_ss (hs m) _ _)
  have h2 : p2_yon _ n a = p2_yon _ n b := by
    rw [← (A.adj (stdSimplex n) X).right_inv (p2_yon _ n a), h,
      (A.adj (stdSimplex n) X).right_inv]
  have h3 : (A.ExObj X).map (MonoMap.id n) a = (A.ExObj X).map (MonoMap.id n) b :=
    congrArg (fun φ : SimpHom (stdSimplex n) (A.ExObj X) => φ.app n (MonoMap.id n)) h2
  rwa [(A.ExObj X).map_id, (A.ExObj X).map_id] at h3

theorem p2_naive_s (A : SimpAdjWithCounit)
    (hsurj : ∀ y : (stdSimplex 1).obj 0, ∃ x : (A.SdObj (stdSimplex 1)).obj 0,
      (A.eps (stdSimplex 1)).app 0 x = y)
    (p : Over (stdSimplex 1)) (hc : ∀ n x, p.proj.app n x = p2_c1 n) (n : Nat)
    (x : (naiveExOver A (stdSimplex 1) p).dom.obj n) : x.1.1 = p2_c1 n := by
  have h1 : SimpHom.comp (A.eta (stdSimplex 1)) (p2_yon _ n x.1.1) =
      SimpHom.comp (A.ExMap p.proj) (p2_yon _ n x.1.2) := by
    rw [← p2_yon_comp, ← p2_yon_comp, x.2]
  let G := (A.adj (stdSimplex n) p.dom).invFun (p2_yon _ n x.1.2)
  have h2 : (A.adj (stdSimplex n) (stdSimplex 1)).toFun
        (SimpHom.comp (A.eps (stdSimplex 1)) (A.SdMap (p2_yon _ n x.1.1))) =
      (A.adj (stdSimplex n) (stdSimplex 1)).toFun (SimpHom.comp p.proj G) := by
    rw [A.adj_nat_left, A.adj_nat_right, (A.adj (stdSimplex n) p.dom).right_inv]
    exact h1
  have hkey : SimpHom.comp (p2_yon _ n x.1.1) (A.eps (stdSimplex n)) = SimpHom.comp p.proj G :=
    (A.eps_nat _).symm.trans (p2_adj_inj A h2)
  apply p2_mono_ext; intro i
  let ci : MonoMap 1 n := { fn := fun _ => i, mono := fun _ => Nat.le_refl _ }
  let w : SimpHom (stdSimplex 1) (stdSimplex n) := p2_yon (stdSimplex n) 1 ci
  obtain ⟨x1, _⟩ := hsurj (p2_c1 0)
  let z := (A.SdMap w).app 0 x1
  have e1 : (A.eps (stdSimplex n)).app 0 z = w.app 0 ((A.eps (stdSimplex 1)).app 0 x1) :=
    congrArg (fun φ : SimpHom (A.SdObj (stdSimplex 1)) (stdSimplex n) => φ.app 0 x1) (A.eps_nat w)
  have e2 : x.1.1.fn (((A.eps (stdSimplex n)).app 0 z).fn ⟨0, Nat.zero_lt_one⟩) =
      (p.proj.app 0 (G.app 0 z)).fn ⟨0, Nat.zero_lt_one⟩ :=
    congrArg (fun φ : SimpHom (A.SdObj (stdSimplex n)) (stdSimplex 1) =>
      (φ.app 0 z).fn ⟨0, Nat.zero_lt_one⟩) hkey
  rw [e1, hc] at e2
  exact e2

theorem p2_naive_step (A : SimpAdjWithCounit)
    (hsurj : ∀ y : (stdSimplex 1).obj 0, ∃ x : (A.SdObj (stdSimplex 1)).obj 0,
      (A.eps (stdSimplex 1)).app 0 x = y)
    (p : Over (stdSimplex 1)) (hp : p2_P p) :
    p2_P (naiveExOver A (stdSimplex 1) p) := by
  obtain ⟨hs, ⟨x0⟩, hc⟩ := hp
  refine ⟨fun n => ⟨fun x y => ?_⟩, ?_, fun n x => p2_naive_s A hsurj p hc n x⟩
  · apply Subtype.ext
    apply Prod.ext
    · exact (p2_naive_s A hsurj p hc n x).trans (p2_naive_s A hsurj p hc n y).symm
    · exact p2_ex_sub A p.dom hs n _ _
  · let g : SimpHom (A.SdObj (stdSimplex 0)) p.dom :=
      { app := fun m _ => p.dom.map (p2_to0 m) x0
        nat := fun _ _ => p2_ss (hs _) _ _ }
    refine ⟨⟨(p2_c1 0, ((A.adj (stdSimplex 0) p.dom).toFun g).app 0 (MonoMap.id 0)), ?_⟩⟩
    have hh : SimpHom.comp (A.eps (stdSimplex 1)) (A.SdMap (p2_yon (stdSimplex 1) 0 (p2_c1 0))) =
        SimpHom.comp p.proj g := by
      rw [A.eps_nat]
      apply p2_hom_ext; intro m z
      show MonoMap.comp (p2_c1 0) _ = p.proj.app m _
      rw [hc]
      exact p2_mono_ext (fun _ => rfl)
    have hh2 := congrArg (A.adj (stdSimplex 0) (stdSimplex 1)).toFun hh
    rw [A.adj_nat_left, A.adj_nat_right] at hh2
    exact congrArg (fun φ : SimpHom (stdSimplex 0) (A.ExObj (stdSimplex 1)) =>
      φ.app 0 (MonoMap.id 0)) hh2

theorem p2_naive_iter (A : SimpAdjWithCounit)
    (hsurj : ∀ y : (stdSimplex 1).obj 0, ∃ x : (A.SdObj (stdSimplex 1)).obj 0,
      (A.eps (stdSimplex 1)).app 0 x = y) (k : Nat) :
    p2_P (iterNaiveExOver A (stdSimplex 1) k i1Over) := by
  induction k with
  | zero => exact p2_P_i1
  | succ k ih => exact p2_naive_step A hsurj _ ih

theorem part2 :
    ((∀ k : Nat,
        Nonempty (OverIso (iterKanExOver (stdSimplex 1) k i1Over) i1Over) ∧
        ¬ RightFib (iterKanExOver (stdSimplex 1) k i1Over)) ∧
      (∀ (A : SimpAdjWithCounit),
        (∀ y : (stdSimplex 1).obj 0, ∃ x : (A.SdObj (stdSimplex 1)).obj 0,
          (A.eps (stdSimplex 1)).app 0 x = y) →
        ∀ k : Nat,
          Nonempty (OverIso (iterNaiveExOver A (stdSimplex 1) k i1Over) i1Over) ∧
          ¬ RightFib (iterNaiveExOver A (stdSimplex 1) k i1Over))) :=
  ⟨fun k => ⟨p2_iso _ (p2_kan_iter k), p2_notRF _ (p2_kan_iter k)⟩,
    fun A hsurj k => ⟨p2_iso _ (p2_naive_iter A hsurj k), p2_notRF _ (p2_naive_iter A hsurj k)⟩⟩

theorem p1_hom_ext {X Y : SimpSet} {f g : SimpHom X Y}
    (h : ∀ n x, f.app n x = g.app n x) : f = g := by
  cases f; cases g; congr; funext n x; exact h n x

theorem p1_over_ext {S : SimpSet} {p q : Over S} {f g : OverHom p q}
    (h : f.hom = g.hom) : f = g := by
  cases f; cases g; cases h; rfl

theorem p1_inj {α β : Type} (e : TypeIso α β) {a b : α} (h : e.toFun a = e.toFun b) :
    a = b := by
  rw [← e.left_inv a, h, e.left_inv b]

theorem p1_key (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (f : OverHom (naiveSdOver A S q) p) :
    SimpHom.comp (A.ExMap p.proj) ((A.adj q.dom p.dom).toFun f.hom) =
      SimpHom.comp (A.eta S) q.proj := by
  exact (A.adj_nat_right (X := q.dom) p.proj f.hom).symm.trans
    ((congrArg (A.adj q.dom S).toFun f.comm).trans (A.adj_nat_left q.proj (A.eps S)))

def p1_fwd (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (f : OverHom (naiveSdOver A S q) p) : OverHom q (naiveExOver A S p) where
  hom := {
    app := fun n y => ⟨(q.proj.app n y, ((A.adj q.dom p.dom).toFun f.hom).app n y),
      (congrArg (fun h => SimpHom.app h n y) (p1_key A S q p f)).symm⟩
    nat := fun u y => by
      apply Subtype.ext
      exact Prod.ext (q.proj.nat u y) (((A.adj q.dom p.dom).toFun f.hom).nat u y) }
  comm := p1_hom_ext (fun _ _ => rfl)

def p1_g2 (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (G : OverHom q (naiveExOver A S p)) : SimpHom q.dom (A.ExObj p.dom) where
  app := fun n y => (G.hom.app n y).1.2
  nat := fun u y => congrArg (fun z => z.1.2) (G.hom.nat u y)

theorem p1_hc (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (G : OverHom q (naiveExOver A S p)) (n : Nat) (y : q.dom.obj n) :
    (G.hom.app n y).1.1 = q.proj.app n y :=
  congrArg (fun h => SimpHom.app h n y) G.comm

theorem p1_key2 (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (G : OverHom q (naiveExOver A S p)) :
    SimpHom.comp (A.ExMap p.proj) (p1_g2 A S q p G) = SimpHom.comp (A.eta S) q.proj := by
  apply p1_hom_ext
  intro n y
  show (A.ExMap p.proj).app n (G.hom.app n y).1.2 = (A.eta S).app n (q.proj.app n y)
  rw [← p1_hc A S q p G n y]
  exact (G.hom.app n y).2.symm

def p1_bwd (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S)
    (G : OverHom q (naiveExOver A S p)) : OverHom (naiveSdOver A S q) p where
  hom := (A.adj q.dom p.dom).invFun (p1_g2 A S q p G)
  comm := by
    apply p1_inj (A.adj q.dom S)
    exact (A.adj_nat_right (X := q.dom) p.proj ((A.adj q.dom p.dom).invFun (p1_g2 A S q p G))).trans
      ((congrArg (SimpHom.comp (A.ExMap p.proj)) ((A.adj q.dom p.dom).right_inv _)).trans
        ((p1_key2 A S q p G).trans (A.adj_nat_left q.proj (A.eps S)).symm))

theorem part1 : ∀ (A : SimpAdjWithCounit) (S : SimpSet) (q p : Over S),
    Nonempty (TypeIso (OverHom (naiveSdOver A S q) p) (OverHom q (naiveExOver A S p))) := by
  intro A S q p
  refine ⟨{ toFun := p1_fwd A S q p, invFun := p1_bwd A S q p, left_inv := ?_, right_inv := ?_ }⟩
  · intro f
    apply p1_over_ext
    show (A.adj q.dom p.dom).invFun (p1_g2 A S q p (p1_fwd A S q p f)) = f.hom
    have : p1_g2 A S q p (p1_fwd A S q p f) = (A.adj q.dom p.dom).toFun f.hom :=
      p1_hom_ext (fun _ _ => rfl)
    rw [this]
    exact (A.adj q.dom p.dom).left_inv f.hom
  · intro G
    apply p1_over_ext
    apply p1_hom_ext
    intro n y
    apply Subtype.ext
    refine Prod.ext (p1_hc A S q p G n y).symm ?_
    show ((A.adj q.dom p.dom).toFun ((A.adj q.dom p.dom).invFun (p1_g2 A S q p G))).app n y =
      (G.hom.app n y).1.2
    rw [(A.adj q.dom p.dom).right_inv]
    rfl

theorem p34_mm_ext {m n : Nat} (a b : MonoMap m n) (h : ∀ i, a.fn i = b.fn i) : a = b := by
  cases a with
  | mk fa ma =>
    cases b with
    | mk fb mb =>
      have : fa = fb := funext h
      subst this
      rfl

theorem p34_sh_ext {X Y : SimpSet} (f g : SimpHom X Y) (h : ∀ n x, f.app n x = g.app n x) :
    f = g := by
  cases f with
  | mk fa fn =>
    cases g with
    | mk ga gn =>
      have : fa = ga := funext fun n => funext fun x => h n x
      subst this
      rfl

def p34_bang (m : Nat) : MonoMap m 0 where
  fn := fun _ => ⟨0, Nat.zero_lt_one⟩
  mono := fun _ => Nat.le_refl 0

theorem p34_mm0 {m : Nat} (a b : MonoMap m 0) : a = b := by
  apply p34_mm_ext
  intro i
  apply Fin.ext
  have := (a.fn i).isLt
  have := (b.fn i).isLt
  omega

theorem p34_yon {n : Nat} {Y : SimpSet} (v : SimpHom (stdSimplex n) Y) {m : Nat}
    (f : MonoMap m n) : v.app m f = Y.map f (v.app n (MonoMap.id n)) :=
  v.nat f (MonoMap.id n)

def p34_bangH (X : SimpSet) : SimpHom X (stdSimplex 0) where
  app := fun m _ => p34_bang m
  nat := fun _ _ => p34_mm0 _ _

theorem p34_i0_right : RightFib i0Over := by
  intro n k hk hkn u v h
  refine ⟨p34_bangH _, ?_, ?_⟩
  · apply p34_sh_ext; intro m x; exact p34_mm0 _ _
  · have hw : ((v.app n (MonoMap.id n)).fn ⟨n, Nat.lt_succ_self n⟩).val = 0 := by
      let c : MonoMap 0 n := ⟨fun _ => ⟨n, Nat.lt_succ_self n⟩, fun _ => Nat.le_refl n⟩
      have hc : ∃ j : Fin (n + 1), j.val ≠ k ∧ ∀ i : Fin (0 + 1), c.fn i ≠ j :=
        ⟨⟨0, Nat.zero_lt_succ n⟩, by dsimp only; omega, by
          intro i hi
          have := congrArg Fin.val hi
          dsimp [c] at this
          omega⟩
      have := congrArg (fun F => ((SimpHom.app F 0 ⟨c, hc⟩).fn ⟨0, Nat.zero_lt_one⟩).val) h
      dsimp [SimpHom.comp, i0Over, hornIncl] at this
      rw [p34_yon v] at this
      dsimp [OMA.S_mo_51099.stdSimplex, MonoMap.comp, c] at this
      omega
    apply p34_sh_ext; intro m x
    rw [p34_yon v x]
    apply p34_mm_ext; intro i
    apply Fin.ext
    have := (v.app n (MonoMap.id n)).mono (i := x.fn i) (j := ⟨n, Nat.lt_succ_self n⟩)
      (Nat.le_of_lt_succ (x.fn i).isLt)
    dsimp [OMA.S_mo_51099.stdSimplex, MonoMap.comp, SimpHom.comp, i0Over]
    omega

theorem p34_i1_left : LeftFib i1Over := by
  intro n k hkn u v h
  refine ⟨p34_bangH _, ?_, ?_⟩
  · apply p34_sh_ext; intro m x; exact p34_mm0 _ _
  · have hw : ((v.app n (MonoMap.id n)).fn ⟨0, Nat.zero_lt_succ n⟩).val = 1 := by
      let c : MonoMap 0 n := ⟨fun _ => ⟨0, Nat.zero_lt_succ n⟩, fun _ => Nat.le_refl 0⟩
      have hc : ∃ j : Fin (n + 1), j.val ≠ k ∧ ∀ i : Fin (0 + 1), c.fn i ≠ j :=
        ⟨⟨n, Nat.lt_succ_self n⟩, by dsimp only; omega, by
          intro i hi
          have := congrArg Fin.val hi
          dsimp [c] at this
          omega⟩
      have := congrArg (fun F => ((SimpHom.app F 0 ⟨c, hc⟩).fn ⟨0, Nat.zero_lt_one⟩).val) h
      dsimp [SimpHom.comp, i1Over, hornIncl] at this
      rw [p34_yon v] at this
      dsimp [OMA.S_mo_51099.stdSimplex, MonoMap.comp, c] at this
      first
        | omega
        | (simp only [Fin.mk_zero] at this ⊢; omega)
    apply p34_sh_ext; intro m x
    rw [p34_yon v x]
    apply p34_mm_ext; intro i
    apply Fin.ext
    have := (v.app n (MonoMap.id n)).mono (i := ⟨0, Nat.zero_lt_succ n⟩) (j := x.fn i)
      (Nat.zero_le _)
    have := ((v.app n (MonoMap.id n)).fn (x.fn i)).isLt
    dsimp [OMA.S_mo_51099.stdSimplex, MonoMap.comp, SimpHom.comp, i1Over]
    omega

theorem p34_horn10 {m : Nat} (x : (horn 1 0).obj m) (i : Fin (m + 1)) : (x.1.fn i).val = 0 := by
  obtain ⟨j, hj, hji⟩ := x.2
  have h1 : (x.1.fn i).val ≠ j.val := fun e => hji i (Fin.ext e)
  have := (x.1.fn i).isLt
  have := j.isLt
  omega

theorem p34_horn11 {m : Nat} (x : (horn 1 1).obj m) (i : Fin (m + 1)) : (x.1.fn i).val = 1 := by
  obtain ⟨j, hj, hji⟩ := x.2
  have h1 : (x.1.fn i).val ≠ j.val := fun e => hji i (Fin.ext e)
  have := (x.1.fn i).isLt
  have := j.isLt
  omega

theorem p34_i0_notleft : ¬ LeftFib i0Over := by
  intro hL
  obtain ⟨l, _, hl⟩ := hL 1 0 (by decide) (p34_bangH _) (SimpHom.id _) (by
    apply p34_sh_ext; intro m x
    apply p34_mm_ext; intro i
    apply Fin.ext
    have := p34_horn10 x i
    dsimp [SimpHom.comp, SimpHom.id, i0Over, hornIncl]
    omega)
  have := congrArg (fun F => ((SimpHom.app F 1 (MonoMap.id 1)).fn ⟨1, by omega⟩).val) hl
  simp [SimpHom.comp, SimpHom.id, i0Over, MonoMap.id] at this

theorem p34_i1_notright : ¬ RightFib i1Over := by
  intro hR
  obtain ⟨l, _, hl⟩ := hR 1 1 (by decide) (by decide) (p34_bangH _) (SimpHom.id _) (by
    apply p34_sh_ext; intro m x
    apply p34_mm_ext; intro i
    apply Fin.ext
    have := p34_horn11 x i
    dsimp [SimpHom.comp, SimpHom.id, i1Over, hornIncl]
    omega)
  have := congrArg (fun F => ((SimpHom.app F 1 (MonoMap.id 1)).fn ⟨0, by omega⟩).val) hl
  simp [SimpHom.comp, SimpHom.id, i1Over, MonoMap.id] at this

def p34_minH : SimpHom (simpProd (stdSimplex 1) (stdSimplex 1)) (stdSimplex 1) where
  app := fun _ p => ⟨fun i => ⟨min (p.1.fn i).val (p.2.fn i).val, by
      have := (p.1.fn i).isLt; omega⟩, fun h => by
        have := p.1.mono h; have := p.2.mono h; dsimp only; omega⟩
  nat := fun _ _ => rfl

def p34_maxH : SimpHom (simpProd (stdSimplex 1) (stdSimplex 1)) (stdSimplex 1) where
  app := fun _ p => ⟨fun i => ⟨max (p.1.fn i).val (p.2.fn i).val, by
      have := (p.1.fn i).isLt; have := (p.2.fn i).isLt; omega⟩,
    fun h => by
        have := p.1.mono h; have := p.2.mono h; dsimp only; omega⟩
  nat := fun _ _ => rfl

def p34_constH {X : SimpSet} (f g : SimpHom (stdSimplex 0) X) (hX : ∀ n (a b : X.obj n), a = b) :
    SimpHomotopy f g where
  hom := ⟨fun n p => f.app n p.1, fun u p => f.nat u p.1⟩
  at_zero := fun _ _ => rfl
  at_one := fun _ _ => hX _ _ _

theorem p34_he0 : Nonempty (SimpHomotopyEquiv i0Over.proj) := by
  refine ⟨⟨p34_bangH _, Sum.inl (p34_constH _ _ (fun _ a b => p34_mm0 a b)),
    Sum.inl ⟨p34_minH, ?_, ?_⟩⟩⟩
  · intro n x
    apply p34_mm_ext; intro i
    apply Fin.ext
    show min (x.fn i).val 0 = 0
    omega
  · intro n x
    apply p34_mm_ext; intro i
    apply Fin.ext
    show min (x.fn i).val 1 = (x.fn i).val
    have := (x.fn i).isLt
    omega

theorem p34_he1 : Nonempty (SimpHomotopyEquiv i1Over.proj) := by
  refine ⟨⟨p34_bangH _, Sum.inl (p34_constH _ _ (fun _ a b => p34_mm0 a b)),
    Sum.inr ⟨p34_maxH, ?_, ?_⟩⟩⟩
  · intro n x
    apply p34_mm_ext; intro i
    apply Fin.ext
    show max (x.fn i).val 0 = (x.fn i).val
    omega
  · intro n x
    apply p34_mm_ext; intro i
    apply Fin.ext
    show max (x.fn i).val 1 = 1
    have := (x.fn i).isLt
    omega

theorem p34_id_right : RightFib (idOver (stdSimplex 1)) := by
  intro n k _ _ u v h
  exact ⟨v, h.symm, rfl⟩

theorem p34_llp1 : ∀ E : Over (stdSimplex 1), RightFib E → HasLLP i1ToId.hom E.proj := by
  intro E hE u v h
  let u' : SimpHom (horn 1 1) E.dom :=
    ⟨fun m _ => u.app m (p34_bang m), fun f _ =>
      (congrArg (u.app _) (p34_mm0 (p34_bang _) (MonoMap.comp (p34_bang _) f))).trans
        (u.nat f (p34_bang _))⟩
  have hc1 : ∀ m (x : (horn 1 1).obj m),
      x.1 = (⟨fun _ => ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, fun _ => Nat.le_refl 1⟩ :
        MonoMap m 1) := by
    intro m x
    apply p34_mm_ext; intro i
    apply Fin.ext
    exact p34_horn11 x i
  obtain ⟨l, hl1, hl2⟩ := hE 1 1 (by decide) (by decide) u' v (by
    apply p34_sh_ext; intro m x
    have := congrArg (fun F => SimpHom.app F m (p34_bang m)) h
    dsimp [SimpHom.comp, hornIncl] at this ⊢
    rw [this, hc1 m x]
    rfl)
  refine ⟨l, ?_, hl2⟩
  apply p34_sh_ext; intro m x
  have hx : x = p34_bang m := p34_mm0 _ _
  subst hx
  let c1 : MonoMap m 1 := ⟨fun _ => ⟨1, Nat.succ_lt_succ Nat.zero_lt_one⟩, fun _ => Nat.le_refl 1⟩
  have hy : ∃ j : Fin (1 + 1), j.val ≠ 1 ∧ ∀ i : Fin (m + 1), c1.fn i ≠ j :=
    ⟨⟨0, by omega⟩, by decide, by
      intro i hi
      have := congrArg Fin.val hi
      dsimp [c1] at this
      omega⟩
  let y : (horn 1 1).obj m := ⟨c1, hy⟩
  have := congrArg (fun F => SimpHom.app F m y) hl1
  exact this

theorem p34_not_llp0 : ¬ (∀ E : Over (stdSimplex 1), RightFib E → HasLLP i0ToId.hom E.proj) := by
  intro hA
  obtain ⟨l, _, hl⟩ := hA i0Over p34_i0_right (SimpHom.id _) (SimpHom.id _) rfl
  have := congrArg (fun F => ((SimpHom.app F 1 (MonoMap.id 1)).fn ⟨1, by omega⟩).val) hl
  simp [SimpHom.comp, SimpHom.id, i0Over, MonoMap.id] at this

theorem part34 :
    ((RightFib i0Over ∧ ¬ LeftFib i0Over) ∧
      (LeftFib i1Over ∧ ¬ RightFib i1Over)) ∧
    (Nonempty (SimpHomotopyEquiv i0Over.proj) ∧
      Nonempty (SimpHomotopyEquiv i1Over.proj) ∧
      RightFib (idOver (stdSimplex 1)) ∧
      (∀ E : Over (stdSimplex 1), RightFib E → HasLLP i1ToId.hom E.proj) ∧
      ¬ (∀ E : Over (stdSimplex 1), RightFib E → HasLLP i0ToId.hom E.proj)) :=
  ⟨⟨⟨p34_i0_right, p34_i0_notleft⟩, ⟨p34_i1_left, p34_i1_notright⟩⟩,
    ⟨p34_he0, p34_he1, p34_id_right, p34_llp1, p34_not_llp0⟩⟩

end OMA.M51099

theorem OMA.solution : type_of% @OMA.S_mo_51099.main :=
  ⟨OMA.M51099.part1, OMA.M51099.part2, OMA.M51099.part34.1, OMA.M51099.part34.2⟩
