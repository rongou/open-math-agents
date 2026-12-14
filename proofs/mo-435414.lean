import OMAStatements.S_mo_435414
import Mathlib

-- Problem: mo-435414
-- Upstream: https://mathoverflow.net/questions/435414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_435414
open OMA.S_mo_435414

abbrev ag (A : AbGroup) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_zero x := (A.add_comm _ _).trans (A.zero_add x)
  neg_add_cancel := A.add_left_neg
  add_comm := A.add_comm
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)

theorem az (A : AbGroup) (x : A.Carrier) : A.add x A.zero = x :=
  (A.add_comm _ _).trans (A.zero_add _)

theorem sub_self (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero :=
  (A.add_comm _ _).trans (A.add_left_neg _)

theorem negz (A : AbGroup) : A.neg A.zero = A.zero := by
  let := ag A
  exact neg_zero

theorem hz {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  let := ag A
  let := ag B
  let g : A.Carrier →+ B.Carrier :=
    AddMonoidHom.mk' f.toFun f.map_add
  exact g.map_zero

theorem hn {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  let := ag A
  let := ag B
  let g : A.Carrier →+ B.Carrier :=
    AddMonoidHom.mk' f.toFun f.map_add
  exact g.map_neg x

theorem hext {A B : AbGroup} (f g : AbHom A B)
    (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

def tr {A B : AbGroup} (h : A = B) : AbHom A B := h ▸ AbHom.id A

theorem trfun {A B : AbGroup} (h : A = B) (x : A.Carrier) :
    (tr h).toFun x = cast (congrArg AbGroup.Carrier h) x := by
  cases h
  rfl

def upD (X : ChainComplex) (n : Int) : AbHom (X.obj (n+1)) (X.obj n) :=
  AbHom.comp (tr (congrArg X.obj (by omega : n + 1 - 1 = n))) (X.d (n+1))

def downH {X Y : ChainComplex} (h : ∀ n : Int, AbHom (X.obj n) (Y.obj (n+1)))
    (n : Int) : AbHom (X.obj (n-1)) (Y.obj n) :=
  AbHom.comp (tr (congrArg Y.obj (by omega : n - 1 + 1 = n))) (h (n-1))

theorem homotopy_iff {X Y : ChainComplex} (f g : ChainMap X Y) :
    ChainHomotopy f g ↔ ∃ h : ∀ n : Int, AbHom (X.obj n) (Y.obj (n+1)),
      ∀ n x, (Y.obj n).add ((f.f n).toFun x) ((Y.obj n).neg ((g.f n).toFun x)) =
        (Y.obj n).add ((upD Y n).toFun ((h n).toFun x))
          ((downH h n).toFun ((X.d n).toFun x)) := by
  simp only [ChainHomotopy, upD, downH, AbHom.comp, trfun]

theorem homologous_iff {X : ChainComplex} {n : Int}
    (x y : { z : (X.obj n).Carrier // IsCycle X n z }) :
    Homologous X n x y ↔ ∃ w, (X.obj n).add x.val ((X.obj n).neg y.val) =
      (upD X n).toFun w := by
  simp only [Homologous, upD, AbHom.comp, trfun]

theorem acyclic_iff (X : ChainComplex) :
    IsAcyclic X ↔ ∀ n z, IsCycle X n z → ∃ w, (upD X n).toFun w = z := by
  simp only [IsAcyclic, upD, AbHom.comp, trfun]


theorem tr_natural {X Y : ChainComplex} (f : ChainMap X Y) {i j : Int} (e : i = j)
    (x : (X.obj i).Carrier) :
    (f.f j).toFun ((tr (congrArg X.obj e)).toFun x) =
      (tr (congrArg Y.obj e)).toFun ((f.f i).toFun x) := by
  subst j
  rfl

theorem up_comm {X Y : ChainComplex} (f : ChainMap X Y) (n : Int)
    (x : (X.obj (n+1)).Carrier) :
    (f.f n).toFun ((upD X n).toFun x) = (upD Y n).toFun ((f.f (n+1)).toFun x) := by
  change (f.f n).toFun ((tr _).toFun ((X.d (n+1)).toFun x)) =
    (tr _).toFun ((Y.d (n+1)).toFun ((f.f (n+1)).toFun x))
  rw [tr_natural f (by omega : n+1-1=n), f.comm]

def cycleMap {X Y : ChainComplex} (f : ChainMap X Y) (n : Int)
    (x : {z : (X.obj n).Carrier // IsCycle X n z}) :
    {z : (Y.obj n).Carrier // IsCycle Y n z} :=
  ⟨(f.f n).toFun x.val, by
    change (Y.d n).toFun ((f.f n).toFun x.val) = _
    rw [f.comm, x.property, hz]⟩

def hmap {X Y : ChainComplex} (f : ChainMap X Y) (n : Int) :
    Homology X n → Homology Y n :=
  Quot.map (cycleMap f n) (by
    intro a b hab
    obtain ⟨w, hw⟩ := (homologous_iff a b).mp hab
    apply (homologous_iff _ _).mpr
    refine ⟨(f.f (n+1)).toFun w, ?_⟩
    change (Y.obj n).add ((f.f n).toFun a.val) ((Y.obj n).neg ((f.f n).toFun b.val)) = _
    rw [← hn, ← (f.f n).map_add, hw, up_comm])

theorem hmap_homotopy {X Y : ChainComplex} (f g : ChainMap X Y)
    (ht : ChainHomotopy f g) (n : Int) (a : Homology X n) :
    hmap f n a = hmap g n a := by
  obtain ⟨h, hh⟩ := homotopy_iff f g |>.mp ht
  induction a using Quot.ind with
  | mk a =>
    apply Quot.sound
    apply (homologous_iff _ _).mpr
    refine ⟨(h n).toFun a.val, ?_⟩
    change (Y.obj n).add ((f.f n).toFun a.val) ((Y.obj n).neg ((g.f n).toFun a.val)) = _
    rw [hh, a.property, hz, az]

theorem homology_invariant (X Y : ChainComplex) (h : ChainHomotopyEquiv X Y)
    (n : Int) : Nonempty (HomologyIso X Y n) := by
  obtain ⟨f,g,h1,h2⟩ := h
  refine ⟨⟨hmap f n, hmap g n, ?_, ?_⟩⟩
  · intro a
    induction a using Quot.ind with
    | mk a => exact hmap_homotopy _ _ h1 n (Quot.mk _ a)
  · intro a
    induction a using Quot.ind with
    | mk a => exact hmap_homotopy _ _ h2 n (Quot.mk _ a)

def fmap (F : AddFunctor) {X Y : ChainComplex} (f : ChainMap X Y) :
    ChainMap (applyFunctor F X) (applyFunctor F Y) where
  f n := F.map (f.f n)
  comm n x := by
    change (F.obj (X.obj n)).Carrier at x
    change (F.map (Y.d n)).toFun ((F.map (f.f n)).toFun x) =
      (F.map (f.f (n-1))).toFun ((F.map (X.d n)).toFun x)
    rw [← F.map_comp, ← F.map_comp]
    congr 2
    exact hext _ _ (f.comm n)

theorem map_tr (F : AddFunctor) {A B : AbGroup} (e : A = B) :
    F.map (tr e) = tr (congrArg F.obj e) := by
  subst B
  exact hext _ _ (F.map_id A)

theorem map_upD (F : AddFunctor) (X : ChainComplex) (n : Int) :
    F.map (upD X n) = upD (applyFunctor F X) n := by
  apply hext
  intro x
  change (F.map (AbHom.comp (tr _) (X.d (n+1)))).toFun x = _
  rw [F.map_comp, map_tr]
  rfl

theorem map_downH (F : AddFunctor) {X Y : ChainComplex}
    (h : ∀ n : Int, AbHom (X.obj n) (Y.obj (n+1))) (n : Int) :
    F.map (downH h n) =
      downH (X := applyFunctor F X) (Y := applyFunctor F Y) (fun i => F.map (h i)) n := by
  apply hext
  intro x
  change (F.map (AbHom.comp (tr _) (h (n-1)))).toFun x = _
  rw [F.map_comp, map_tr]
  rfl

theorem fmap_homotopy (F : AddFunctor) {X Y : ChainComplex} (f g : ChainMap X Y)
    (ht : ChainHomotopy f g) : ChainHomotopy (fmap F f) (fmap F g) := by
  obtain ⟨h, hh⟩ := (homotopy_iff f g).mp ht
  apply (homotopy_iff _ _).mpr
  refine ⟨fun n => F.map (h n), ?_⟩
  intro n x
  change (F.obj (X.obj n)).Carrier at x
  have eq : AbHom.add (f.f n) (AbHom.neg (g.f n)) =
      AbHom.add (AbHom.comp (upD Y n) (h n)) (AbHom.comp (downH h n) (X.d n)) :=
    hext _ _ (hh n)
  have he := congrArg (fun k => (F.map k).toFun x) eq
  rw [F.map_add, F.map_neg, F.map_add, F.map_comp, F.map_comp, map_upD, map_downH] at he
  exact he

theorem cmext {X Y : ChainComplex} (f g : ChainMap X Y)
    (h : ∀ n x, (f.f n).toFun x = (g.f n).toFun x) : f = g := by
  cases f
  cases g
  congr
  funext n
  exact hext _ _ (h n)

theorem fmap_id (F : AddFunctor) (X : ChainComplex) :
    fmap F (ChainMap.id X) = ChainMap.id (applyFunctor F X) := by
  apply cmext
  exact fun n => F.map_id (X.obj n)

theorem fmap_comp (F : AddFunctor) {X Y Z : ChainComplex} (g : ChainMap Y Z) (f : ChainMap X Y) :
    fmap F (ChainMap.comp g f) = ChainMap.comp (fmap F g) (fmap F f) := by
  apply cmext
  exact fun n => F.map_comp (g.f n) (f.f n)

theorem functor_invariant (F : AddFunctor) (X Y : ChainComplex) (h : ChainHomotopyEquiv X Y) :
    ChainHomotopyEquiv (applyFunctor F X) (applyFunctor F Y) := by
  obtain ⟨f,g,h1,h2⟩ := h
  refine ⟨fmap F f, fmap F g, ?_, ?_⟩
  · simpa only [fmap_comp, fmap_id] using fmap_homotopy F _ _ h1
  · simpa only [fmap_comp, fmap_id] using fmap_homotopy F _ _ h2


theorem d_tr (X : ChainComplex) {i j : Int} (e : i = j) (x : (X.obj i).Carrier) :
    (X.d j).toFun ((tr (congrArg X.obj e)).toFun x) =
      (tr (congrArg X.obj (congrArg (fun t => t-1) e))).toFun ((X.d i).toFun x) := by
  subst j
  rfl

theorem d_upD (X : ChainComplex) (n : Int) (x : (X.obj (n+1)).Carrier) :
    (X.d n).toFun ((upD X n).toFun x) = (X.obj (n-1)).zero := by
  change (X.d n).toFun ((tr _).toFun ((X.d (n+1)).toFun x)) = _
  rw [d_tr X (by omega : n+1-1=n), X.d_comp_d, hz]

def prev {P Q : ChainComplex} {n : Int} (h : AbHom (P.obj (n-1)) (Q.obj (n-1+1))) :
    AbHom (P.obj (n-1)) (Q.obj n) :=
  AbHom.comp (tr (congrArg Q.obj (by omega : n-1+1=n))) h

theorem d_prev {P Q : ChainComplex} {n : Int}
    (h : AbHom (P.obj (n-1)) (Q.obj (n-1+1))) (x : (P.obj (n-1)).Carrier) :
    (Q.d n).toFun ((prev h).toFun x) = (upD Q (n-1)).toFun (h.toFun x) := by
  change (Q.d n).toFun ((tr _).toFun (h.toFun x)) = (tr _).toFun _
  rw [d_tr Q (by omega : n-1+1=n)]

def residual {P Q : ChainComplex} (f : ChainMap P Q) (n : Int)
    (h : AbHom (P.obj (n-1)) (Q.obj (n-1+1))) : AbHom (P.obj n) (Q.obj n) :=
  AbHom.add (f.f n) (AbHom.neg (AbHom.comp (prev h) (P.d n)))

def cycles (Q : ChainComplex) (n : Int) : AbGroup where
  Carrier := {x : (Q.obj n).Carrier // IsCycle Q n x}
  zero := ⟨_, hz _⟩
  add x y := ⟨(Q.obj n).add x.val y.val, by
    change (Q.d n).toFun ((Q.obj n).add x.val y.val) = _
    rw [(Q.d n).map_add, x.property, y.property, (Q.obj (n-1)).zero_add]⟩
  neg x := ⟨(Q.obj n).neg x.val, by
    change (Q.d n).toFun ((Q.obj n).neg x.val) = _
    rw [hn, x.property, negz]⟩
  add_assoc x y z := Subtype.ext ((Q.obj n).add_assoc _ _ _)
  zero_add x := Subtype.ext ((Q.obj n).zero_add _)
  add_comm x y := Subtype.ext ((Q.obj n).add_comm _ _)
  add_left_neg x := Subtype.ext ((Q.obj n).add_left_neg _)

def toCycles (Q : ChainComplex) (n : Int) : AbHom (Q.obj (n+1)) (cycles Q n) where
  toFun x := ⟨(upD Q n).toFun x, d_upD Q n x⟩
  map_add x y := Subtype.ext ((upD Q n).map_add x y)

theorem lift_residual {P Q : ChainComplex} (f : ChainMap P Q) (hp : ∀ n, IsProjective (P.obj n))
    (hq : IsAcyclic Q) (n : Int) (h : AbHom (P.obj (n-1)) (Q.obj (n-1+1)))
    (hc : ∀ x, IsCycle Q n ((residual f n h).toFun x)) :
    ∃ g : AbHom (P.obj n) (Q.obj (n+1)), ∀ x,
      (upD Q n).toFun (g.toFun x) = (residual f n h).toFun x := by
  let p := toCycles Q n
  let r : AbHom (P.obj n) (cycles Q n) :=
    ⟨fun x => ⟨(residual f n h).toFun x, hc x⟩,
      fun x y => Subtype.ext ((residual f n h).map_add x y)⟩
  obtain ⟨g,hg⟩ := hp n _ _ p r (by
    intro b
    obtain ⟨w,hw⟩ := (acyclic_iff Q).mp hq n b.val b.property
    exact ⟨w, Subtype.ext hw⟩)
  exact ⟨g, fun x => congrArg Subtype.val (hg x)⟩

noncomputable def nextH {P Q : ChainComplex} (f : ChainMap P Q)
    (hp : ∀ n, IsProjective (P.obj n)) (hq : IsAcyclic Q) (n : Int)
    (h : AbHom (P.obj (n-1)) (Q.obj (n-1+1))) : AbHom (P.obj n) (Q.obj (n+1)) := by
  classical
  exact if hc : ∀ x, IsCycle Q n ((residual f n h).toFun x)
    then Classical.choose (lift_residual f hp hq n h hc)
    else AbHom.zero _ _

theorem nextH_spec {P Q : ChainComplex} (f : ChainMap P Q)
    (hp : ∀ n, IsProjective (P.obj n)) (hq : IsAcyclic Q) (n : Int)
    (h : AbHom (P.obj (n-1)) (Q.obj (n-1+1)))
    (hc : ∀ x, IsCycle Q n ((residual f n h).toFun x)) :
    ∀ x, (upD Q n).toFun ((nextH f hp hq n h).toFun x) = (residual f n h).toFun x := by
  classical
  unfold nextH
  rw [dif_pos hc]
  exact Classical.choose_spec (lift_residual f hp hq n h hc)

noncomputable def buildH {P Q : ChainComplex} (f : ChainMap P Q)
    (hp : ∀ n, IsProjective (P.obj n)) (hq : IsAcyclic Q) (n : Int) :
    AbHom (P.obj n) (Q.obj (n+1)) :=
  if n < 0 then AbHom.zero _ _ else
  if n = 0 then nextH f hp hq n (AbHom.zero _ _)
  else nextH f hp hq n (buildH f hp hq (n-1))
termination_by n.toNat
decreasing_by omega

theorem buildH_spec {P Q : ChainComplex} (f : ChainMap P Q)
    (hp : IsBoundedBelowProjective P) (hq : IsAcyclic Q) (n : Int) :
    ∀ x, (upD Q n).toFun ((buildH f hp.2 hq n).toFun x) =
      (residual f n (buildH f hp.2 hq (n-1))).toFun x := by
  have aux (k : Nat) : ∀ m : Int, m.toNat = k →
      ∀ x, (upD Q m).toFun ((buildH f hp.2 hq m).toFun x) =
        (residual f m (buildH f hp.2 hq (m-1))).toFun x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro m hm
      by_cases hneg : m < 0
      · intro x
        rw [hp.1 m hneg x, hz, hz, hz]
      · have heq : buildH f hp.2 hq m =
            nextH f hp.2 hq m (buildH f hp.2 hq (m-1)) := by
          rw [buildH, if_neg hneg]
          split
          · rename_i h0
            have hh : buildH f hp.2 hq (m-1) = AbHom.zero _ _ := by
              rw [buildH, if_pos (by omega : m-1 < 0)]
            rw [hh]
          · rfl
        rw [heq]
        apply nextH_spec
        intro x
        unfold IsCycle
        change (Q.d m).toFun ((Q.obj m).add ((f.f m).toFun x)
          ((Q.obj m).neg ((prev (buildH f hp.2 hq (m-1))).toFun ((P.d m).toFun x)))) = _
        rw [(Q.d m).map_add, hn, f.comm, d_prev]
        by_cases hm0 : m = 0
        · have xx := hp.1 (m-1) (by omega) ((P.d m).toFun x)
          rw [xx, hz, hz, hz, negz, (Q.obj (m-1)).zero_add]
        · rw [ih (m-1).toNat (by omega) (m-1) rfl]
          change (Q.obj (m-1)).add ((f.f (m-1)).toFun ((P.d m).toFun x))
            ((Q.obj (m-1)).neg ((Q.obj (m-1)).add ((f.f (m-1)).toFun ((P.d m).toFun x))
              ((Q.obj (m-1)).neg ((prev (buildH f hp.2 hq (m-1-1))).toFun
                ((P.d (m-1)).toFun ((P.d m).toFun x)))))) = _
          rw [P.d_comp_d, hz, negz, az, sub_self]
  exact aux n.toNat n rfl

theorem null_homotopy (P Q : ChainComplex) (f : ChainMap P Q)
    (hp : IsBoundedBelowProjective P) (hq : IsAcyclic Q) :
    ChainHomotopy f (ChainMap.zero P Q) := by
  apply (homotopy_iff _ _).mpr
  refine ⟨buildH f hp.2 hq, ?_⟩
  intro n x
  rw [buildH_spec f hp hq]
  change (Q.obj n).add ((f.f n).toFun x) ((Q.obj n).neg (Q.obj n).zero) =
    (Q.obj n).add ((Q.obj n).add ((f.f n).toFun x)
      ((Q.obj n).neg ((prev (buildH f hp.2 hq (n-1))).toFun ((P.d n).toFun x))))
      ((prev (buildH f hp.2 hq (n-1))).toFun ((P.d n).toFun x))
  rw [negz, az, (Q.obj n).add_assoc, (Q.obj n).add_left_neg, az]

theorem contractible (P : ChainComplex) (hp : IsBoundedBelowProjective P) (hq : IsAcyclic P) :
    ChainHomotopyEquiv P zeroComplex := by
  refine ⟨ChainMap.zero P zeroComplex, ChainMap.zero zeroComplex P, ?_, ?_⟩
  · obtain ⟨h,hh⟩ := (homotopy_iff _ _).mp (null_homotopy P P (ChainMap.id P) hp hq)
    apply (homotopy_iff _ _).mpr
    refine ⟨fun n => AbHom.neg (h n), ?_⟩
    intro n x
    have hv := hh n x
    change (P.obj n).add x ((P.obj n).neg (P.obj n).zero) = _ at hv
    rw [negz, az] at hv
    change (P.obj n).add (P.obj n).zero ((P.obj n).neg x) =
      (P.obj n).add ((upD P n).toFun ((P.obj (n+1)).neg ((h n).toFun x)))
        ((prev (AbHom.neg (h (n-1)))).toFun ((P.d n).toFun x))
    rw [(P.obj n).zero_add, hn]
    change (P.obj n).neg x = (P.obj n).add
      ((P.obj n).neg ((upD P n).toFun ((h n).toFun x)))
      ((tr _).toFun ((P.obj (n-1+1)).neg ((h (n-1)).toFun ((P.d n).toFun x))))
    rw [hn]
    conv_lhs => rw [hv]
    let := ag (P.obj n)
    let a := (upD P n).toFun ((h n).toFun x)
    let b := (downH h n).toFun ((P.d n).toFun x)
    change -(a+b) = -a + -b
    abel
  · apply (homotopy_iff _ _).mpr
    exact ⟨fun n => AbHom.zero _ _, fun n x => rfl⟩


theorem int_projective : IsProjective intAbGroup := by
  intro A B p f surj
  obtain ⟨a,ha⟩ := surj (f.toFun (1 : Int))
  let := ag A
  let := ag B
  let ff : Int →+ B.Carrier := AddMonoidHom.mk' f.toFun f.map_add
  let pp : A.Carrier →+ B.Carrier := AddMonoidHom.mk' p.toFun p.map_add
  refine ⟨⟨fun x => (show Int from x) • a, ?_⟩, ?_⟩
  · intro x y
    change Int at x y
    exact add_zsmul a x y
  · intro x
    change Int at x
    change pp (x • a) = ff x
    rw [map_zsmul]
    rw [show pp a = ff 1 from ha]
    rw [← map_zsmul]
    congr
    simp


def mod2Hom : AbHom intAbGroup zmod2AbGroup where
  toFun x := decide (Int.emod x 2 = (1 : Int))
  map_add x y := by
    change Int at x y
    change decide ((x+y : Int) % 2 = 1) = xor (decide ((x : Int) % 2 = 1)) (decide ((y : Int) % 2 = 1))
    by_cases hx : (x : Int) % 2 = 1 <;> by_cases hy : (y : Int) % 2 = 1 <;>
      simp [hx,hy] <;> omega

theorem zmod_not_projective : ¬ IsProjective zmod2AbGroup := by
  intro hp
  obtain ⟨g,hg⟩ := hp intAbGroup zmod2AbGroup mod2Hom (AbHom.id _) (by
    intro b
    cases b
    · exact ⟨(0 : Int),rfl⟩
    · exact ⟨(1 : Int),rfl⟩)
  have h := g.map_add true true
  change g.toFun false = Int.add (g.toFun true) (g.toFun true) at h
  have hz0 := hz g
  change g.toFun false = (0 : Int) at hz0
  have hh0 (a b : Int) (h : a = b+b) (hz : a = 0) : b = 0 := by omega
  have hzero : g.toFun true = (0 : Int) := hh0 _ _ h hz0
  have hh := hg true
  rw [hzero] at hh
  contradiction

theorem res_obj_other (n : Int) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    resZ2Obj n = zeroAbGroup := by
  unfold resZ2Obj
  split
  · contradiction
  · contradiction
  · rfl

theorem conc_obj_other (n : Int) (h0 : n ≠ 0) :
    concZ2Complex.obj n = zeroAbGroup := by
  unfold concZ2Complex
  dsimp only
  split
  · contradiction
  · rfl

theorem res_cycle_other (n : Int) (h0 : n ≠ 0) (x : (resZ2Complex.obj n).Carrier)
    (hx : IsCycle resZ2Complex n x) : x = (resZ2Complex.obj n).zero := by
  by_cases h1 : n = 1
  · subst n
    change Int at x
    change x + x = 0 at hx
    change x = 0
    omega
  · change x = (resZ2Obj n).zero
    have hsub (A : AbGroup) (e : A = zeroAbGroup) (y : A.Carrier) : y = A.zero := by
      subst A
      cases y
      rfl
    exact hsub _ (res_obj_other n h0 h1) x

theorem conc_cycle_other (n : Int) (h0 : n ≠ 0) (x : (concZ2Complex.obj n).Carrier) :
    x = (concZ2Complex.obj n).zero := by
  have hsub (A : AbGroup) (e : A = zeroAbGroup) (y : A.Carrier) : y = A.zero := by
    subst A
    cases y
    rfl
  exact hsub _ (conc_obj_other n h0) x

def homZero (X : ChainComplex) (n : Int) : Homology X n :=
  Quot.mk _ ⟨(X.obj n).zero, hz _⟩

theorem hom_trivial (X : ChainComplex) (n : Int)
    (h : ∀ x : (X.obj n).Carrier, IsCycle X n x → x = (X.obj n).zero) :
    ∀ a : Homology X n, a = homZero X n := by
  intro a
  induction a using Quot.ind with
  | mk a =>
    apply congrArg (Quot.mk _)
    exact Subtype.ext (h a.val a.property)

def res0Class (x : Int) : Homology resZ2Complex 0 :=
  Quot.mk _ ⟨x, rfl⟩

def conc0Class (x : Bool) : Homology concZ2Complex 0 :=
  Quot.mk _ ⟨x, rfl⟩

theorem res0_surj (a : Homology resZ2Complex 0) : ∃ x, res0Class x = a := by
  induction a using Quot.ind with
  | mk a => exact ⟨a.val, rfl⟩

theorem conc0_surj (a : Homology concZ2Complex 0) : ∃ x, conc0Class x = a := by
  induction a using Quot.ind with
  | mk a => exact ⟨a.val, rfl⟩

def res0ToBool : Homology resZ2Complex 0 → Bool :=
  Quot.lift (fun x => decide (Int.emod x.val 2 = (1 : Int))) (by
    intro a b hab
    obtain ⟨w,hw⟩ := hab
    change Int.add a.val (Int.neg b.val) = Int.add w w at hw
    have he (a b w : Int) (h : a + -b = w+w) : (a % 2 = 1) = (b % 2 = 1) := by
      apply propext
      omega
    congr 1
    exact he _ _ _ hw)

def conc0ToBool : Homology concZ2Complex 0 → Bool :=
  Quot.lift (fun x => x.val) (by
    intro a b hab
    obtain ⟨w,hw⟩ := hab
    change xor (a.val : Bool) b.val = false at hw
    have hh (a b : Bool) : xor a b = false → a = b := by cases a <;> cases b <;> decide
    exact hh _ _ hw)

def boolToInt (b : Bool) : Int := if b then 1 else 0

theorem res0_left (a : Homology resZ2Complex 0) :
    res0Class (boolToInt (res0ToBool a)) = a := by
  obtain ⟨x,rfl⟩ := res0_surj a
  change res0Class (boolToInt (decide (x % 2 = 1))) = res0Class x
  apply Quot.sound
  change ∃ w : Int, boolToInt (decide (x % 2 = 1)) + -x = w + w
  refine ⟨-(x / 2), ?_⟩
  unfold boolToInt
  by_cases h : x % 2 = 1 <;> simp [h] <;> omega

theorem ordinary_example (n : Int) : Nonempty (HomologyIso resZ2Complex concZ2Complex n) := by
  by_cases h0 : n = 0
  · subst n
    refine ⟨⟨fun a => conc0Class (res0ToBool a),
      fun b => res0Class (boolToInt (conc0ToBool b)), ?_, ?_⟩⟩
    · exact res0_left
    · intro b
      obtain ⟨x,rfl⟩ := conc0_surj b
      cases x <;> rfl
  · refine ⟨⟨fun _ => homZero _ _, fun _ => homZero _ _, ?_, ?_⟩⟩
    · intro a
      exact (hom_trivial _ _ (res_cycle_other n h0) a).symm
    · intro a
      exact (hom_trivial _ _ (fun x _ => conc_cycle_other n h0 x) a).symm


theorem torsion_res_zero (x : ((applyFunctor torsion2Functor resZ2Complex).obj 0).Carrier) :
    x = ((applyFunctor torsion2Functor resZ2Complex).obj 0).zero := by
  change {a : Int // a+a=0} at x
  apply Subtype.ext
  change x.val = 0
  have hx := x.property
  omega

def torsionConcClass (b : Bool) : Homology (applyFunctor torsion2Functor concZ2Complex) 0 :=
  Quot.mk _ ⟨⟨b, by cases b <;> rfl⟩, by cases b <;> rfl⟩

def torsionConcToBool : Homology (applyFunctor torsion2Functor concZ2Complex) 0 → Bool :=
  Quot.lift (fun x => x.val.val) (by
    intro a b hab
    obtain ⟨w,hw⟩ := hab
    have hv := congrArg Subtype.val hw
    change xor a.val.val b.val.val = false at hv
    have hh (c d : Bool) : xor c d = false → c = d := by cases c <;> cases d <;> decide
    exact hh _ _ hv)

theorem torsion_distinguishes :
    ¬ Nonempty (HomologyIso (applyFunctor torsion2Functor resZ2Complex)
        (applyFunctor torsion2Functor concZ2Complex) 0) := by
  rintro ⟨iso⟩
  have he : iso.invFun (torsionConcClass false) = iso.invFun (torsionConcClass true) :=
    (hom_trivial _ _ (fun x _ => torsion_res_zero x) _).trans
      (hom_trivial _ _ (fun x _ => torsion_res_zero x) _).symm
  have hh := congrArg iso.toFun he
  rw [iso.right_inv, iso.right_inv] at hh
  have hv := congrArg torsionConcToBool hh
  change false = true at hv
  contradiction

theorem complexes_not_equiv : ¬ ChainHomotopyEquiv resZ2Complex concZ2Complex := by
  intro h
  exact torsion_distinguishes
    (homology_invariant _ _ (functor_invariant torsion2Functor _ _ h) 0)

end OMA.Aux_mo_435414

open OMA.S_mo_435414 OMA.Aux_mo_435414 in
theorem OMA.solution : type_of% @OMA.S_mo_435414.main := by
  refine ⟨homology_invariant, ?_, ⟨ordinary_example, complexes_not_equiv, torsion_distinguishes⟩,
    ⟨null_homotopy, contractible, int_projective, zmod_not_projective⟩⟩
  intro F X Y h
  exact ⟨functor_invariant F X Y h, homology_invariant _ _ (functor_invariant F X Y h)⟩
