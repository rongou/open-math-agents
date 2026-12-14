import OMAStatements.S_mo_219204
import Mathlib

-- Problem: mo-219204
-- Upstream: https://mathoverflow.net/questions/219204
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.S_mo_219204.Sol

theorem madd_right_neg {S : CommRing} (X : Mod S) (a : X.carrier) :
    X.add a (X.neg a) = X.zero := by
  rw [X.add_comm]; exact X.add_left_neg a

theorem midem {S : CommRing} (X : Mod S) (x : X.carrier) (h : X.add x x = x) : x = X.zero := by
  have h2 : X.add (X.neg x) (X.add x x) = X.add (X.neg x) x := by rw [h]
  rw [← X.add_assoc, X.add_left_neg, X.zero_add] at h2
  exact h2

theorem meq_of_sub {S : CommRing} (X : Mod S) (a b : X.carrier)
    (h : X.add a (X.neg b) = X.zero) : a = b := by
  have h2 : X.add (X.add a (X.neg b)) b = X.add X.zero b := by rw [h]
  rw [X.add_assoc, X.add_left_neg, X.add_zero, X.zero_add] at h2
  exact h2

theorem mneg_unique {S : CommRing} (X : Mod S) (a b : X.carrier)
    (h : X.add b a = X.zero) : b = X.neg a := by
  have h2 : X.add (X.add b a) (X.neg a) = X.add X.zero (X.neg a) := by rw [h]
  rw [X.add_assoc, madd_right_neg, X.add_zero, X.zero_add] at h2
  exact h2

theorem mneg_zero {S : CommRing} (X : Mod S) : X.neg X.zero = X.zero := by
  have h := X.add_left_neg X.zero
  rw [X.add_zero] at h
  exact h

theorem mneg_neg {S : CommRing} (X : Mod S) (a : X.carrier) : X.neg (X.neg a) = a :=
  (mneg_unique X (X.neg a) a (madd_right_neg X a)).symm

theorem mneg_add {S : CommRing} (X : Mod S) (a b : X.carrier) :
    X.neg (X.add a b) = X.add (X.neg a) (X.neg b) := by
  refine (mneg_unique X (X.add a b) (X.add (X.neg a) (X.neg b)) ?_).symm
  rw [X.add_comm a b, X.add_assoc, ← X.add_assoc (X.neg b) b a, X.add_left_neg, X.zero_add,
    X.add_left_neg]

theorem mneg_sub {S : CommRing} (X : Mod S) (a b : X.carrier) :
    X.neg (X.add a (X.neg b)) = X.add b (X.neg a) := by
  rw [mneg_add, mneg_neg, X.add_comm]

theorem msub_add_sub {S : CommRing} (X : Mod S) (a c d : X.carrier) :
    X.add (X.add a (X.neg c)) (X.add c (X.neg d)) = X.add a (X.neg d) := by
  rw [X.add_assoc, ← X.add_assoc (X.neg c) c, X.add_left_neg, X.zero_add]

theorem madd4 {S : CommRing} (X : Mod S) (a b c d : X.carrier) :
    X.add (X.add a b) (X.add c d) = X.add (X.add a c) (X.add b d) := by
  rw [X.add_assoc a b, ← X.add_assoc b c d, X.add_comm b c, X.add_assoc c b d, ← X.add_assoc a c]

theorem hmap_zero {S : CommRing} {A B : Mod S} (f : ModHom A B) : f.toFun A.zero = B.zero :=
  midem B _ (by rw [← f.map_add, A.add_zero])

theorem hmap_neg {S : CommRing} {A B : Mod S} (f : ModHom A B) (a : A.carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) :=
  mneg_unique B _ _ (by rw [← f.map_add, A.add_left_neg, hmap_zero])

theorem tind {S : CommRing} {A B : Mod S} (P : (tensorProdMod A B).carrier → Prop)
    (hp : ∀ a b, P (pureTensor a b)) (hz : P (tensorProdMod A B).zero)
    (ha : ∀ x y, P x → P y → P ((tensorProdMod A B).add x y))
    (hn : ∀ x, P x → P ((tensorProdMod A B).neg x)) : ∀ x, P x := by
  intro x
  induction x using Quot.ind with | _ t =>
  induction t with
  | pure a b => exact hp a b
  | zero => exact hz
  | add u v ihu ihv => exact ha _ _ ihu ihv
  | neg u ihu => exact hn _ ihu

theorem text {S : CommRing} {A B P : Mod S} (f g : ModHom (tensorProdMod A B) P)
    (h : ∀ a b, f.toFun (pureTensor a b) = g.toFun (pureTensor a b)) :
    ∀ x, f.toFun x = g.toFun x := by
  refine tind (fun x => f.toFun x = g.toFun x) h ?_ ?_ ?_
  · show f.toFun _ = g.toFun _
    rw [hmap_zero f, hmap_zero g]
  · intro x y hx hy
    show f.toFun _ = g.toFun _
    have hx' : f.toFun x = g.toFun x := hx
    have hy' : f.toFun y = g.toFun y := hy
    rw [f.map_add, g.map_add, hx', hy']
  · intro x hx
    show f.toFun _ = g.toFun _
    have hx' : f.toFun x = g.toFun x := hx
    rw [hmap_neg f, hmap_neg g, hx']

theorem pzl {S : CommRing} (A B : Mod S) (b : B.carrier) :
    pureTensor (M := A) (N := B) A.zero b = (tensorProdMod A B).zero := by
  apply midem (tensorProdMod A B)
  have hp : pureTensor (M := A) (N := B) (A.add A.zero A.zero) b =
      (tensorProdMod A B).add (pureTensor (M := A) (N := B) A.zero b)
        (pureTensor (M := A) (N := B) A.zero b) :=
    Quot.sound (TensorRel.pure_add_left (M := A) (N := B) A.zero A.zero b)
  rw [A.add_zero] at hp
  exact hp.symm

theorem pzr {S : CommRing} (A B : Mod S) (a : A.carrier) :
    pureTensor (M := A) (N := B) a B.zero = (tensorProdMod A B).zero := by
  apply midem (tensorProdMod A B)
  have hp : pureTensor (M := A) (N := B) a (B.add B.zero B.zero) =
      (tensorProdMod A B).add (pureTensor (M := A) (N := B) a B.zero)
        (pureTensor (M := A) (N := B) a B.zero) :=
    Quot.sound (TensorRel.pure_add_right (M := A) (N := B) a B.zero B.zero)
  rw [B.add_zero] at hp
  exact hp.symm

theorem tcomp {S : CommRing} {A B C M : Mod S} (f : ModHom A B) (g : ModHom B C)
    (h : ModHom A C) (hyp : ∀ a, g.toFun (f.toFun a) = h.toFun a)
    (u : (tensorProdMod A M).carrier) :
    (tensorMap g (idHom M)).toFun ((tensorMap f (idHom M)).toFun u) =
      (tensorMap h (idHom M)).toFun u :=
  text (compHom (tensorMap g (idHom M)) (tensorMap f (idHom M))) (tensorMap h (idHom M))
    (fun a m => by
      show pureTensor (g.toFun (f.toFun a)) m = pureTensor (h.toFun a) m
      rw [hyp]) u

theorem tid {S : CommRing} {A M : Mod S} (u : (tensorProdMod A M).carrier) :
    (tensorMap (idHom A) (idHom M)).toFun u = u :=
  text (tensorMap (idHom A) (idHom M)) (idHom _) (fun _ _ => rfl) u

theorem tzero {S : CommRing} (A B M : Mod S) (u : (tensorProdMod A M).carrier) :
    (tensorMap (zeroHom A B) (idHom M)).toFun u = (tensorProdMod B M).zero :=
  text (tensorMap (zeroHom A B) (idHom M)) (zeroHom _ _) (fun _ m => pzl B M m) u

theorem tsum {S : CommRing} {A B M : Mod S} (h f g : ModHom A B)
    (hyp : ∀ a, h.toFun a = B.add (f.toFun a) (g.toFun a)) :
    ∀ u, (tensorMap h (idHom M)).toFun u =
      (tensorProdMod B M).add ((tensorMap f (idHom M)).toFun u)
        ((tensorMap g (idHom M)).toFun u) := by
  refine tind (fun u => (tensorMap h (idHom M)).toFun u =
      (tensorProdMod B M).add ((tensorMap f (idHom M)).toFun u)
        ((tensorMap g (idHom M)).toFun u)) ?_ ?_ ?_ ?_
  · intro a m
    show pureTensor (h.toFun a) m =
      (tensorProdMod B M).add (pureTensor (f.toFun a) m) (pureTensor (g.toFun a) m)
    rw [hyp]
    exact Quot.sound (TensorRel.pure_add_left _ _ _)
  · show (tensorMap h (idHom M)).toFun _ = (tensorProdMod B M).add
      ((tensorMap f (idHom M)).toFun _) ((tensorMap g (idHom M)).toFun _)
    rw [hmap_zero (tensorMap h (idHom M)), hmap_zero (tensorMap f (idHom M)),
      hmap_zero (tensorMap g (idHom M))]
    exact ((tensorProdMod B M).zero_add _).symm
  · intro x y hx hy
    have hx' : (tensorMap h (idHom M)).toFun x = (tensorProdMod B M).add
      ((tensorMap f (idHom M)).toFun x) ((tensorMap g (idHom M)).toFun x) := hx
    have hy' : (tensorMap h (idHom M)).toFun y = (tensorProdMod B M).add
      ((tensorMap f (idHom M)).toFun y) ((tensorMap g (idHom M)).toFun y) := hy
    show (tensorMap h (idHom M)).toFun _ = (tensorProdMod B M).add
      ((tensorMap f (idHom M)).toFun _) ((tensorMap g (idHom M)).toFun _)
    rw [(tensorMap h (idHom M)).map_add, (tensorMap f (idHom M)).map_add,
      (tensorMap g (idHom M)).map_add, hx', hy']
    exact madd4 (tensorProdMod B M) _ _ _ _
  · intro x hx
    have hx' : (tensorMap h (idHom M)).toFun x = (tensorProdMod B M).add
      ((tensorMap f (idHom M)).toFun x) ((tensorMap g (idHom M)).toFun x) := hx
    show (tensorMap h (idHom M)).toFun _ = (tensorProdMod B M).add
      ((tensorMap f (idHom M)).toFun _) ((tensorMap g (idHom M)).toFun _)
    rw [hmap_neg (tensorMap h (idHom M)), hmap_neg (tensorMap f (idHom M)),
      hmap_neg (tensorMap g (idHom M)), hx']
    exact mneg_add (tensorProdMod B M) _ _

theorem inj_of_retract {S : CommRing} {A B : Mod S} (M : Mod S) (f : ModHom A B)
    (g : ModHom B A) (h : ∀ a, g.toFun (f.toFun a) = a) :
    ∀ u v, (tensorMap f (idHom M)).toFun u = (tensorMap f (idHom M)).toFun v → u = v := by
  intro u v huv
  have e : ∀ t, (tensorMap g (idHom M)).toFun ((tensorMap f (idHom M)).toFun t) = t :=
    fun t => (tcomp f g (idHom A) h t).trans (tid t)
  exact (e u).symm.trans ((congrArg (tensorMap g (idHom M)).toFun huv).trans (e v))

theorem crel_symm {S : CommRing} (C : CochainComplex S) (q : Nat)
    (a b : (cocycleMod C q).carrier) (h : CohomRel C q a b) : CohomRel C q b a := by
  obtain ⟨u, hu⟩ := h
  refine ⟨(prevObj C q).neg u, ?_⟩
  rw [hmap_neg (prevMap C q) u, hu]
  exact mneg_sub _ _ _

theorem crel_trans {S : CommRing} (C : CochainComplex S) (q : Nat)
    (a b c : (cocycleMod C q).carrier) (h1 : CohomRel C q a b) (h2 : CohomRel C q b c) :
    CohomRel C q a c := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨(prevObj C q).add u v, ?_⟩
  rw [(prevMap C q).map_add, hu, hv]
  exact msub_add_sub _ _ _ _

theorem crel_refl {S : CommRing} (C : CochainComplex S) (q : Nat)
    (a : (cocycleMod C q).carrier) : CohomRel C q a a := by
  refine ⟨(prevObj C q).zero, ?_⟩
  rw [hmap_zero (prevMap C q)]
  exact (madd_right_neg _ _).symm

theorem cohom_exact {S : CommRing} (C : CochainComplex S) (q : Nat)
    (a b : (cocycleMod C q).carrier)
    (h : Quot.mk (CohomRel C q) a = Quot.mk (CohomRel C q) b) : CohomRel C q a b :=
  Eq.mp (congrArg (Quot.lift (fun c => CohomRel C q a c)
    (fun c c' hc => propext ⟨fun h1 => crel_trans C q a c c' h1 hc,
      fun h1 => crel_trans C q a c' c h1 (crel_symm C q c c' hc)⟩)) h) (crel_refl C q a)

def piHom {S : CommRing} (K : CochainComplex S) (q : Nat) :
    ModHom (cocycleMod K q) (cohomologyMod K q) where
  toFun := fun z => Quot.mk _ z
  map_add := fun _ _ => rfl
  map_smul := fun _ _ => rfl

def dCoc {S : CommRing} (K : CochainComplex S) (n : Nat) :
    ModHom (K.obj n) (cocycleMod K (n + 1)) where
  toFun := fun a => ⟨(K.d n).toFun a, K.d_comp_d n a⟩
  map_add := fun a b => Subtype.ext ((K.d n).map_add a b)
  map_smul := fun r a => Subtype.ext ((K.d n).map_smul r a)

theorem dincl {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (u : (tensorProdMod (cocycleMod K q) M).carrier) :
    (tensorMap (K.d q) (idHom M)).toFun ((tensorMap (cocycleIncl K q) (idHom M)).toFun u) =
      (tensorProdMod (K.obj (q + 1)) M).zero :=
  text (compHom (tensorMap (K.d q) (idHom M)) (tensorMap (cocycleIncl K q) (idHom M)))
    (zeroHom _ _) (fun z m => by
      show pureTensor ((K.d q).toFun z.val) m = (tensorProdMod (K.obj (q + 1)) M).zero
      rw [z.property]
      exact pzl _ _ m) u

def jHom {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat) :
    ModHom (tensorProdMod (cocycleMod K q) M) (cocycleMod (baseChangeComplex K M) q) where
  toFun := fun u => ⟨(tensorMap (cocycleIncl K q) (idHom M)).toFun u, dincl K M q u⟩
  map_add := fun a b => Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_add a b)
  map_smul := fun r a => Subtype.ext ((tensorMap (cocycleIncl K q) (idHom M)).map_smul r a)

theorem key {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (u : (tensorProdMod (cocycleMod K q) M).carrier) :
    (baseChangeMap K M q).toFun ((tensorMap (piHom K q) (idHom M)).toFun u) =
      Quot.mk (CohomRel (baseChangeComplex K M) q) ((jHom K M q).toFun u) :=
  text (compHom (baseChangeMap K M q) (tensorMap (piHom K q) (idHom M)))
    (compHom (piHom (baseChangeComplex K M) q) (jHom K M q)) (fun _ _ => rfl) u

theorem surjPi {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat) :
    ∀ x : (tensorProdMod (cohomologyMod K q) M).carrier,
      ∃ u, (tensorMap (piHom K q) (idHom M)).toFun u = x := by
  refine tind (fun x => ∃ u, (tensorMap (piHom K q) (idHom M)).toFun u = x) ?_ ?_ ?_ ?_
  · intro c m
    induction c using Quot.ind with | _ z =>
    exact ⟨pureTensor z m, rfl⟩
  · exact ⟨(tensorProdMod _ _).zero, hmap_zero _⟩
  · intro x y hx hy
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    exact ⟨(tensorProdMod _ _).add u v, by
      rw [(tensorMap (piHom K q) (idHom M)).map_add, hu, hv]⟩
  · intro x hx
    obtain ⟨u, hu⟩ := hx
    exact ⟨(tensorProdMod _ _).neg u, by
      rw [hmap_neg (tensorMap (piHom K q) (idHom M)), hu]⟩

theorem piD {S : CommRing} (K : CochainComplex S) (n : Nat) (a : (K.obj n).carrier) :
    (piHom K (n + 1)).toFun ((dCoc K n).toFun a) =
      (zeroHom (K.obj n) (cohomologyMod K (n + 1))).toFun a := by
  show Quot.mk (CohomRel K (n + 1)) ((dCoc K n).toFun a) =
    Quot.mk (CohomRel K (n + 1)) (cocycleMod K (n + 1)).zero
  apply Quot.sound
  refine ⟨a, ?_⟩
  show (K.d n).toFun a =
    (K.obj (n + 1)).add ((K.d n).toFun a) ((K.obj (n + 1)).neg (K.obj (n + 1)).zero)
  rw [mneg_zero, (K.obj (n + 1)).add_zero]

theorem inj3 {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hinj : ∀ u v, (tensorMap (cocycleIncl K q) (idHom M)).toFun u =
      (tensorMap (cocycleIncl K q) (idHom M)).toFun v → u = v) :
    ∀ x y, (baseChangeMap K M q).toFun x = (baseChangeMap K M q).toFun y → x = y := by
  intro x y hxy
  obtain ⟨x', hx'⟩ := surjPi K M q x
  obtain ⟨y', hy'⟩ := surjPi K M q y
  subst hx'
  subst hy'
  have hrel := cohom_exact (baseChangeComplex K M) q _ _
    ((key K M q x').symm.trans (hxy.trans (key K M q y')))
  obtain ⟨u, hu⟩ := hrel
  cases q with
  | zero =>
    have hu' : (tensorProdMod (K.obj 0) M).zero =
        (tensorProdMod (K.obj 0) M).add ((tensorMap (cocycleIncl K 0) (idHom M)).toFun x')
          ((tensorProdMod (K.obj 0) M).neg ((tensorMap (cocycleIncl K 0) (idHom M)).toFun y')) := hu
    rw [hinj x' y' (meq_of_sub _ _ _ hu'.symm)]
  | succ n =>
    have hu' : (tensorMap (K.d n) (idHom M)).toFun u =
        (tensorProdMod (K.obj (n + 1)) M).add
          ((tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun x')
          ((tensorProdMod (K.obj (n + 1)) M).neg
            ((tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun y')) := hu
    have h1 := tcomp (M := M) (dCoc K n) (cocycleIncl K (n + 1)) (K.d n) (fun _ => rfl) u
    have h2 : (tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun
        ((tensorProdMod (cocycleMod K (n + 1)) M).add
          ((tensorMap (dCoc K n) (idHom M)).toFun u) y') =
        (tensorMap (cocycleIncl K (n + 1)) (idHom M)).toFun x' := by
      rw [(tensorMap (cocycleIncl K (n + 1)) (idHom M)).map_add, h1, hu',
        (tensorProdMod (K.obj (n + 1)) M).add_assoc,
        (tensorProdMod (K.obj (n + 1)) M).add_left_neg,
        (tensorProdMod (K.obj (n + 1)) M).add_zero]
    have h3 := hinj _ _ h2
    have h4 : (tensorMap (piHom K (n + 1)) (idHom M)).toFun
        ((tensorMap (dCoc K n) (idHom M)).toFun u) =
        (tensorProdMod (cohomologyMod K (n + 1)) M).zero :=
      (tcomp (M := M) (dCoc K n) (piHom K (n + 1))
        (zeroHom (K.obj n) (cohomologyMod K (n + 1))) (fun a => piD K n a) u).trans
        (tzero _ _ M u)
    rw [← h3, (tensorMap (piHom K (n + 1)) (idHom M)).map_add, h4,
      (tensorProdMod (cohomologyMod K (n + 1)) M).zero_add]

theorem surj3 {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (hlift : ∀ w : (cocycleMod (baseChangeComplex K M) q).carrier,
      ∃ u : (tensorProdMod (cocycleMod K q) M).carrier,
        (tensorMap (cocycleIncl K q) (idHom M)).toFun u = w.val) :
    ∀ y, ∃ x, (baseChangeMap K M q).toFun x = y := by
  intro y
  induction y using Quot.ind with | _ w =>
  obtain ⟨u, hu⟩ := hlift w
  exact ⟨(tensorMap (piHom K q) (idHom M)).toFun u,
    (key K M q u).trans (congrArg (Quot.mk _) (Subtype.ext hu))⟩

theorem top3 {S : CommRing} (K : CochainComplex S) (M : Mod S) (q : Nat)
    (h0 : ∀ y : (K.obj (q + 1)).carrier, y = (K.obj (q + 1)).zero) :
    IsBijective (baseChangeMap K M q) := by
  let R : ModHom (K.obj q) (cocycleMod K q) :=
    ⟨fun a => ⟨a, h0 _⟩, fun _ _ => Subtype.ext rfl, fun _ _ => Subtype.ext rfl⟩
  refine ⟨inj3 K M q (inj_of_retract M (cocycleIncl K q) R (fun _ => rfl)),
    surj3 K M q (fun w => ⟨(tensorMap R (idHom M)).toFun w.val, ?_⟩)⟩
  exact (tcomp R (cocycleIncl K q) (idHom (K.obj q)) (fun _ => rfl) w.val).trans (tid w.val)

theorem split2 {S : CommRing} (K : CochainComplex S) (q : Nat)
    (hs : Nonempty (SplitSES (cocycleIncl K q) (dToCoboundary K q)))
    (hr : Nonempty (Retraction (coboundaryIncl K (q + 1)))) (M : Mod S) :
    IsBijective (baseChangeMap K M q) := by
  obtain ⟨ss⟩ := hs
  obtain ⟨rt⟩ := hr
  refine ⟨inj3 K M q (inj_of_retract M (cocycleIncl K q) ss.retract ss.retract_incl),
    surj3 K M q (fun w => ⟨(tensorMap ss.retract (idHom M)).toFun w.val, ?_⟩)⟩
  have hw : (tensorMap (K.d q) (idHom M)).toFun w.val =
      (tensorProdMod (K.obj (q + 1)) M).zero := w.property
  have hdec := tsum (M := M) (idHom (K.obj q)) (compHom (cocycleIncl K q) ss.retract)
    (compHom (compHom ss.sectionMap rt.retract) (K.d q))
    (fun a => ((congrArg (fun t => (K.obj q).add
      ((cocycleIncl K q).toFun (ss.retract.toFun a)) (ss.sectionMap.toFun t))
      (rt.retract_incl ((dToCoboundary K q).toFun a))).trans (ss.decomp a)).symm) w.val
  have hA := tcomp (M := M) ss.retract (cocycleIncl K q)
    (compHom (cocycleIncl K q) ss.retract) (fun _ => rfl) w.val
  have hB := tcomp (M := M) (K.d q) (compHom ss.sectionMap rt.retract)
    (compHom (compHom ss.sectionMap rt.retract) (K.d q)) (fun _ => rfl) w.val
  rw [hw, hmap_zero] at hB
  rw [tid, ← hA, ← hB, (tensorProdMod (K.obj q) M).add_zero] at hdec
  exact hdec.symm

theorem flat1 {S : CommRing} (K : CochainComplex S) (M : Mod S) (hf : IsFlat M) (q : Nat) :
    IsBijective (baseChangeMap K M q) := by
  refine ⟨inj3 K M q ?_, surj3 K M q ?_⟩
  · intro u v huv
    have ex0 : IsExactAt (zeroHom (zeroMod S) (cocycleMod K q)) (cocycleIncl K q) :=
      ⟨fun _ => rfl, fun b hb => ⟨(), Subtype.ext hb.symm⟩⟩
    have k := (hf _ _ ex0).2 ((tensorProdMod (cocycleMod K q) M).add u
      ((tensorProdMod (cocycleMod K q) M).neg v)) (by
        rw [(tensorMap (cocycleIncl K q) (idHom M)).map_add,
          hmap_neg (tensorMap (cocycleIncl K q) (idHom M)), huv]
        exact madd_right_neg _ _)
    obtain ⟨a, ha⟩ := k
    exact meq_of_sub _ u v (ha.symm.trans (tzero _ _ M a))
  · intro w
    have ex : IsExactAt (cocycleIncl K q) (K.d q) :=
      ⟨fun z => z.property, fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
    exact (hf _ _ ex).2 w.val w.property

theorem nat {S : CommRing} (K : CochainComplex S) {M N : Mod S} (φ : ModHom M N) (q : Nat)
    (x : (tensorProdMod (cohomologyMod K q) M).carrier) :
    (compHom (cohomologyBaseChangeFunctor K φ q) (baseChangeMap K M q)).toFun x =
      (compHom (baseChangeMap K N q) (tensorMap (idHom (cohomologyMod K q)) φ)).toFun x :=
  text _ _ (fun c m => by
    induction c using Quot.ind with | _ z =>
    rfl) x

def evZ2 : ModHom (tensorProdMod intMod zMod2Mod) zMod2Mod :=
  tensorLift (fun (a : intMod.carrier) (b : zMod2Mod.carrier) => zMod2Mod.smul a b)
    (fun m1 m2 n => zMod2Mod.add_smul m1 m2 n)
    (fun m n1 n2 => zMod2Mod.smul_add m n1 n2)
    (fun r m n => zMod2Mod.mul_smul r m n)
    (fun r m n => (zMod2Mod.mul_smul m r n).symm.trans
      ((congrArg (fun t => zMod2Mod.smul t n) (intRing.mul_comm m r)).trans
        (zMod2Mod.mul_smul r m n)))

theorem two_true : pureTensor (M := intMod) (N := zMod2Mod) (2 : Int) true =
    (tensorProdMod intMod zMod2Mod).zero := by
  have h1 : pureTensor (M := intMod) (N := zMod2Mod) (intMod.smul (2 : Int) (1 : Int)) true =
      pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) (zMod2Mod.smul (2 : Int) true) :=
    Quot.sound (TensorRel.pure_smul (M := intMod) (N := zMod2Mod) (2 : Int) (1 : Int) true)
  exact h1.trans (pzr intMod zMod2Mod (1 : Int))

theorem two_mul_zero (k : Int) (h : 2 * k = 0) : k = 0 := by omega

theorem notsurj :
    ¬ (∀ y, ∃ x, (baseChangeMap mulTwoComplex zMod2Mod 0).toFun x = y) := by
  intro hs
  have hall : ∀ x : (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).carrier,
      x = (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero := by
    refine tind (fun x => x = (tensorProdMod (cohomologyMod mulTwoComplex 0) zMod2Mod).zero)
      ?_ ?_ ?_ ?_
    · intro c m
      induction c using Quot.ind with | _ z =>
      have hz1 : z = (cocycleMod mulTwoComplex 0).zero :=
        Subtype.ext (two_mul_zero z.val z.property)
      rw [hz1]
      exact pzl _ _ m
    · rfl
    · intro x y hx hy
      rw [hx, hy]
      exact (tensorProdMod _ _).zero_add _
    · intro x hx
      rw [hx]
      exact mneg_zero _
  obtain ⟨x, hx⟩ := hs (Quot.mk _
    ⟨pureTensor (M := intMod) (N := zMod2Mod) (1 : Int) true, two_true⟩)
  rw [hall x, hmap_zero] at hx
  obtain ⟨u, hu⟩ := cohom_exact (baseChangeComplex mulTwoComplex zMod2Mod) 0 _ _ hx
  have h3 := congrArg evZ2.toFun hu
  exact Bool.false_ne_true h3

end OMA.S_mo_219204.Sol

theorem OMA.solution : type_of% @OMA.S_mo_219204.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro S K M N φ q x
    exact OMA.S_mo_219204.Sol.nat K φ q x
  · intro S K M hf q
    exact OMA.S_mo_219204.Sol.flat1 K M hf q
  · intro S K q hs hr M
    exact OMA.S_mo_219204.Sol.split2 K q hs hr M
  · intro S K M q
    exact ⟨OMA.S_mo_219204.Sol.inj3 K M q, OMA.S_mo_219204.Sol.surj3 K M q,
      OMA.S_mo_219204.Sol.top3 K M q⟩
  · exact OMA.S_mo_219204.Sol.top3 _ _ 1 (fun y => rfl)
  · exact OMA.S_mo_219204.Sol.notsurj
