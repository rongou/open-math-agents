import OMAStatements.S_mo_354166
import Mathlib.Algebra.Group.Commute.Basic
import Mathlib.Data.Int.ModEq

/- Crux:
For every C : Grp, g : C.Carrier, k : Nat, Q : Grp,
ext : CentralExtData C g k Q, with HasExactOrder C g k and
(∀ x : C.Carrier, C.mul g x = C.mul x g), for every p q : Q.Carrier
and a b c t : Int, write lift u e = C.mul (zpow C g e) (ext.sect u).
Then C.mul (lift p a) (lift q b) =
  C.mul (zpow C g t) (lift (Q.mul p q) c) if and only if
  (t + c) % (k : Int) = ((extCocycle C g k Q ext p q).val + a + b) % (k : Int).
-/

open OMA.S_mo_354166

namespace OMA.Mo354166

private abbrev asGroup (H : Grp) : Group H.Carrier where
  mul := H.mul
  one := H.one
  inv := H.inv
  mul_assoc := H.mul_assoc
  one_mul := H.one_mul
  mul_one := H.mul_one
  inv_mul_cancel := H.inv_mul_cancel
  npow n x := npow H x n
  zpow n x := zpow H x n

private theorem powers_add (H : Grp) (g : H.Carrier) (a b : Int) :
    zpow H g (a + b) = H.mul (zpow H g a) (zpow H g b) := by
  letI := asGroup H
  exact zpow_add g a b

private theorem powers_commute (H : Grp) (g x : H.Carrier) (a : Int)
    (hx : H.mul g x = H.mul x g) :
    H.mul (zpow H g a) x = H.mul x (zpow H g a) := by
  letI := asGroup H
  have h : Commute g x := hx
  exact h.zpow_left a

private theorem powers_eq (H : Grp) (g : H.Carrier) (k : Nat)
    (h : HasExactOrder H g k) (a b : Int) :
    zpow H g a = zpow H g b ↔ a % (k : Int) = b % (k : Int) := by
  have hcancel : zpow H g a = zpow H g b ↔ zpow H g (b - a) = H.one := by
    rw [sub_eq_add_neg, powers_add]
    have hinv : H.mul (zpow H g a) (zpow H g (-a)) = H.one := by
      rw [← powers_add, add_neg_cancel]
      rfl
    constructor
    · intro hab
      rw [← hab, hinv]
    · intro hz
      have he := congrArg (fun w => H.mul w (zpow H g a)) hz
      have hrev : H.mul (zpow H g (-a)) (zpow H g a) = H.one := by
        rw [← powers_add, neg_add_cancel]
        rfl
      simpa only [H.mul_assoc, hrev, H.mul_one, H.one_mul] using he.symm
  change _ ↔ a ≡ b [ZMOD (k : Int)]
  rw [hcancel, h.2, Int.modEq_iff_dvd]

section Extension

variable {C : Grp} {g : C.Carrier} {k : Nat} {Q : Grp}
variable (ext : CentralExtData C g k Q)

private def lift (q : Q.Carrier) (a : Int) : C.Carrier :=
  C.mul (zpow C g a) (ext.sect q)

private theorem project_power (a : Int) : ext.proj (zpow C g a) = Q.one := by
  letI := asGroup C
  letI := asGroup Q
  let f : C.Carrier →* Q.Carrier :=
    { toFun := ext.proj, map_one' := ext.proj_one, map_mul' := ext.proj_mul }
  change f (g ^ a) = 1
  rw [map_zpow, show f g = 1 from ext.proj_gen, one_zpow]

private theorem project_lift (q : Q.Carrier) (a : Int) : ext.proj (lift ext q a) = q := by
  rw [lift, ext.proj_mul, project_power, ext.proj_sect, Q.one_mul]

private theorem lift_zero (q : Q.Carrier) : lift ext q 0 = ext.sect q :=
  C.one_mul _

private theorem lift_twist (q : Q.Carrier) (a b : Int) :
    C.mul (zpow C g a) (lift ext q b) = lift ext q (a + b) := by
  rw [lift, lift, powers_add, C.mul_assoc]

private theorem section_mul (p q : Q.Carrier) :
    C.mul (ext.sect p) (ext.sect q) =
      lift ext (Q.mul p q) (extCocycle C g k Q ext p q).val := by
  have h := ext.decomp (C.mul (ext.sect p) (ext.sect q))
  rw [ext.proj_mul, ext.proj_sect, ext.proj_sect] at h
  exact h

private theorem lift_mul (central : ∀ x, C.mul g x = C.mul x g)
    (p q : Q.Carrier) (a b : Int) :
    C.mul (lift ext p a) (lift ext q b) =
      lift ext (Q.mul p q) ((extCocycle C g k Q ext p q).val + a + b) := by
  calc
    _ = C.mul (zpow C g (a + b)) (C.mul (ext.sect p) (ext.sect q)) := by
      simp only [lift, powers_add, C.mul_assoc]
      rw [← C.mul_assoc (ext.sect p), ← powers_commute C g _ b (central _), C.mul_assoc]
    _ = _ := by
      rw [section_mul ext, lift_twist ext]
      congr 1
      omega

private theorem lift_eq (hord : HasExactOrder C g k) (q : Q.Carrier) (a b : Int) :
    lift ext q a = lift ext q b ↔ a % (k : Int) = b % (k : Int) := by
  rw [← powers_eq C g k hord]
  constructor
  · intro h
    have hh := congrArg (fun w => C.mul w (C.inv (ext.sect q))) h
    simpa only [lift, C.mul_assoc, C.mul_inv_cancel, C.mul_one] using hh
  · exact congrArg (fun w => C.mul w (ext.sect q))

private theorem lift_compat (hord : HasExactOrder C g k)
    (central : ∀ x, C.mul g x = C.mul x g)
    (p q : Q.Carrier) (a b c t : Int) :
    C.mul (lift ext p a) (lift ext q b) =
        C.mul (zpow C g t) (lift ext (Q.mul p q) c) ↔
      (t + c) % (k : Int) = ((extCocycle C g k Q ext p q).val + a + b) % (k : Int) := by
  rw [lift_mul ext central, lift_twist ext, lift_eq ext hord, eq_comm]

private theorem coord_lift (hord : HasExactOrder C g k) (q : Q.Carrier) (a : Fin k) :
    ext.coord (lift ext q a.val) = a := by
  have h := ext.decomp (lift ext q a.val)
  rw [project_lift ext] at h
  change lift ext q a.val = lift ext q (ext.coord (lift ext q a.val)).val at h
  have hm := (lift_eq ext hord q _ _).mp h
  rw [← Int.natCast_mod, ← Int.natCast_mod, Nat.mod_eq_of_lt a.isLt,
    Nat.mod_eq_of_lt (ext.coord _).isLt] at hm
  exact (Fin.ext (Int.ofNat_inj.mp hm)).symm

private theorem coord_one (hord : HasExactOrder C g k) : (ext.coord C.one).val = 0 := by
  have h := coord_lift ext hord Q.one ⟨0, hord.1⟩
  rw [show lift ext Q.one ((⟨0, hord.1⟩ : Fin k).val : Int) = C.one from
    (lift_zero ext Q.one).trans ext.sect_one] at h
  exact congrArg Fin.val h

private theorem cocycle_left (hord : HasExactOrder C g k) (q : Q.Carrier) :
    (extCocycle C g k Q ext Q.one q).val = 0 := by
  unfold extCocycle
  rw [ext.sect_one, C.one_mul]
  have h := coord_lift ext hord q ⟨0, hord.1⟩
  rw [show lift ext q ((⟨0, hord.1⟩ : Fin k).val : Int) = ext.sect q from lift_zero ext q] at h
  exact congrArg Fin.val h

private theorem cocycle_right (hord : HasExactOrder C g k) (q : Q.Carrier) :
    (extCocycle C g k Q ext q Q.one).val = 0 := by
  simpa only [extCocycle, ext.sect_one, C.one_mul, C.mul_one] using cocycle_left ext hord q

private theorem cocycle_assoc (hord : HasExactOrder C g k)
    (central : ∀ x, C.mul g x = C.mul x g) (p q r : Q.Carrier) :
    ((extCocycle C g k Q ext q r).val + (extCocycle C g k Q ext p (Q.mul q r)).val) % k =
    ((extCocycle C g k Q ext (Q.mul p q) r).val + (extCocycle C g k Q ext p q).val) % k := by
  let w := extCocycle C g k Q ext
  have h₁ : C.mul (lift ext p 0) (C.mul (lift ext q 0) (lift ext r 0)) =
      lift ext (Q.mul p (Q.mul q r)) ((w q r).val + (w p (Q.mul q r)).val : Int) := by
    rw [lift_mul ext central q r, lift_mul ext central]
    simp only [w, add_zero, zero_add, add_comm]
  have h₂ : C.mul (C.mul (lift ext p 0) (lift ext q 0)) (lift ext r 0) =
      lift ext (Q.mul p (Q.mul q r)) ((w (Q.mul p q) r).val + (w p q).val : Int) := by
    rw [lift_mul ext central p q, lift_mul ext central, Q.mul_assoc]
    simp only [w, add_zero]
  have h := h₁.symm.trans ((C.mul_assoc _ _ _).symm.trans h₂)
  apply Int.ofNat_inj.mp
  simpa only [Int.natCast_mod, Int.natCast_add] using
    (lift_eq ext hord _ _ _).mp h

private def omegaMap (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g) :
    SSetMap (classifyingSSet Q) (b2ZModSSet k) where
  app _ x :=
    { val := fun i j l hij hjl => extCocycle C g k Q ext (x.val i j hij) (x.val j l hjl)
      norm_left := fun i j hij => by rw [x.diag]; exact cocycle_left ext hord (x.val i j hij)
      norm_right := fun i j hij => by rw [x.diag]; exact cocycle_right ext hord (x.val i j hij)
      cocycle := fun i j l r hij hjl hlr => by
        rw [← x.comp i j l hij hjl, ← x.comp j l r hjl hlr]
        exact cocycle_assoc ext hord central _ _ _ }
  nat _ _ := rfl

private def toBorel (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g)
    {n : Nat} (x : FiorenzaPullbackSimplex C g k Q ext n) : BorelQuotSimplex C g n where
  edge i j hij := lift ext (x.base.val i j hij) (x.eta i j hij).val
  edge_diag i := by
    rw [x.base.diag, x.eta_diag]
    exact (lift_zero ext Q.one).trans ext.sect_one
  face := x.face
  compat i j l hij hjl := by
    rw [← x.base.comp i j l hij hjl]
    apply (lift_compat ext hord central _ _ _ _ _ _).mpr
    simpa only [Int.natCast_add] using x.homotopy i j l hij hjl

private theorem project_edges {n : Nat} (x : BorelQuotSimplex C g n)
    (i j l : Fin (n + 1)) (hij : i ≤ j) (hjl : j ≤ l) :
    Q.mul (ext.proj (x.edge i j hij)) (ext.proj (x.edge j l hjl)) =
      ext.proj (x.edge i l (Nat.le_trans hij hjl)) := by
  have h := congrArg ext.proj (x.compat i j l hij hjl)
  simpa only [ext.proj_mul, project_power ext, Q.one_mul] using h

private def fromBorel (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g)
    {n : Nat} (x : BorelQuotSimplex C g n) : FiorenzaPullbackSimplex C g k Q ext n where
  base :=
    { val := fun i j hij => ext.proj (x.edge i j hij)
      diag := fun i => by rw [x.edge_diag, ext.proj_one]
      comp := project_edges ext x }
  face := x.face
  eta i j hij := ext.coord (x.edge i j hij)
  eta_diag i := by rw [x.edge_diag]; exact coord_one ext hord
  homotopy i j l hij hjl := by
    let a := x.edge i j hij
    let b := x.edge j l hjl
    let c := x.edge i l (Nat.le_trans hij hjl)
    have hproj : Q.mul (ext.proj a) (ext.proj b) = ext.proj c := project_edges ext x i j l hij hjl
    have hcomp :
        C.mul (lift ext (ext.proj a) (ext.coord a).val) (lift ext (ext.proj b) (ext.coord b).val) =
          C.mul (zpow C g (x.face.val i j l hij hjl))
            (lift ext (Q.mul (ext.proj a) (ext.proj b)) (ext.coord c).val) := by
      rw [hproj, lift, lift, lift, ← ext.decomp a, ← ext.decomp b, ← ext.decomp c]
      exact x.compat i j l hij hjl
    simpa only [Int.natCast_add] using (lift_compat ext hord central _ _ _ _ _ _).mp hcomp

private theorem class_eq {H : Grp} {n : Nat} {x y : ClassifyingSimplex H n}
    (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem face_eq {n : Nat} {x y : B2IntSimplex n} (h : x.val = y.val) : x = y := by
  cases x
  cases y
  cases h
  rfl

private theorem borel_eq {n : Nat} {x y : BorelQuotSimplex C g n}
    (he : x.edge = y.edge) (hf : x.face = y.face) : x = y := by
  cases x
  cases y
  cases he
  cases hf
  rfl

private theorem pullback_eq {n : Nat} {x y : FiorenzaPullbackSimplex C g k Q ext n}
    (hb : x.base = y.base) (hf : x.face = y.face) (he : x.eta = y.eta) : x = y := by
  cases x
  cases y
  cases hb
  cases hf
  cases he
  rfl

private def comparisonIso (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g) :
    SSetIso (fiorenzaPullbackSSet C g k Q ext) (borelQuotSSet C g) where
  toMap := ⟨fun _ => toBorel ext hord central, fun _ _ => rfl⟩
  invMap := ⟨fun _ => fromBorel ext hord central, fun _ _ => rfl⟩
  left_inv _ x := by
    apply pullback_eq ext
    · apply class_eq
      funext i j hij
      exact project_lift ext _ _
    · rfl
    · funext i j hij
      exact coord_lift ext hord _ _
  right_inv _ x := by
    apply borel_eq
    · funext i j hij
      exact (ext.decomp (x.edge i j hij)).symm
    · rfl

private def zeroFace (n : Nat) : B2IntSimplex n where
  val _ _ _ _ _ := 0
  norm_left _ _ _ := rfl
  norm_right _ _ _ := rfl
  cocycle _ _ _ _ _ _ _ := rfl

private def flatClass {n : Nat} (x : BorelQuotSimplex C g n)
    (flat : ∀ i j l hij hjl, x.face.val i j l hij hjl = 0) : ClassifyingSimplex C n where
  val := x.edge
  diag := x.edge_diag
  comp i j l hij hjl := by
    simpa only [flat i j l hij hjl, zpow, npow, C.one_mul] using x.compat i j l hij hjl

private def flatBorel {n : Nat} (x : ClassifyingSimplex C n) : BorelQuotSimplex C g n where
  edge := x.val
  edge_diag := x.diag
  face := zeroFace n
  compat i j l hij hjl := by
    change _ = C.mul C.one _
    rw [C.one_mul]
    exact x.comp i j l hij hjl

private def fiberIso (hord : HasExactOrder C g k) (central : ∀ x, C.mul g x = C.mul x g) :
    SSetIso
      (fiberOverZeroSSet (fiorenzaPullbackSSet C g k Q ext) (fiorenzaProjB2Z C g k Q ext))
      (classifyingSSet C) where
  toMap :=
    { app := fun _ x => flatClass (toBorel ext hord central x.1) x.2
      nat := fun _ _ => rfl }
  invMap :=
    { app := fun _ x => ⟨fromBorel ext hord central (flatBorel x), fun _ _ _ _ _ => rfl⟩
      nat := fun _ _ => Subtype.ext rfl }
  left_inv n x := by
    apply Subtype.ext
    have h : flatBorel (flatClass (toBorel ext hord central x.1) x.2) =
        toBorel ext hord central x.1 := by
      apply borel_eq
      · rfl
      · apply face_eq
        funext i j l hij hjl
        exact (x.2 i j l hij hjl).symm
    change fromBorel ext hord central _ = x.1
    rw [h]
    exact (comparisonIso ext hord central).left_inv n x.1
  right_inv n x := by
    have h := (comparisonIso ext hord central).right_inv n (flatBorel (g := g) x)
    apply class_eq
    exact congrArg BorelQuotSimplex.edge h

end Extension

private theorem centralizer_power (G : Grp) (g : G.Carrier) (a : Int) :
    (zpow (centralizerGrp G g) (centGen G g) a).val = zpow G g a := by
  letI := asGroup (centralizerGrp G g)
  letI := asGroup G
  let f : (centralizerGrp G g).Carrier →* G.Carrier :=
    { toFun := Subtype.val, map_one' := rfl, map_mul' := fun _ _ => rfl }
  exact map_zpow f (centGen G g) a

private theorem centralizer_order (G : Grp) (g : G.Carrier) (k : Nat)
    (hord : HasExactOrder G g k) : HasExactOrder (centralizerGrp G g) (centGen G g) k := by
  refine ⟨hord.1, fun a => ?_⟩
  rw [← hord.2 a, ← centralizer_power G g a]
  exact ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩

private theorem centralizer_central (G : Grp) (g : G.Carrier) (x : (centralizerGrp G g).Carrier) :
    (centralizerGrp G g).mul (centGen G g) x = (centralizerGrp G g).mul x (centGen G g) :=
  Subtype.ext x.2

private def isoTrans {X Y Z : SSet} (a : SSetIso X Y) (b : SSetIso Y Z) : SSetIso X Z where
  toMap :=
    { app := fun n x => b.toMap.app n (a.toMap.app n x)
      nat := fun f x => by rw [a.toMap.nat, b.toMap.nat] }
  invMap :=
    { app := fun n x => a.invMap.app n (b.invMap.app n x)
      nat := fun f x => by rw [b.invMap.nat, a.invMap.nat] }
  left_inv n x := by dsimp; rw [b.left_inv, a.left_inv]
  right_inv n x := by dsimp; rw [a.right_inv, b.right_inv]

private theorem trivialGen (G : Grp) (a : Int) :
    zpow (centralizerGrp G G.one) (centGen G G.one) a = (centralizerGrp G G.one).one := by
  apply Subtype.ext
  change (zpow (centralizerGrp G G.one) (centGen G G.one) a).val = G.one
  rw [centralizer_power G G.one a]
  letI := asGroup G
  exact one_zpow a

private def classOfTrivial {G : Grp} {n : Nat}
    (x : BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n) :
    ClassifyingSimplex G n where
  val i j hij := (x.edge i j hij).val
  diag i := congrArg Subtype.val (x.edge_diag i)
  comp i j l hij hjl := by
    have h := x.compat i j l hij hjl
    rw [trivialGen G, (centralizerGrp G G.one).one_mul] at h
    exact congrArg Subtype.val h

private def trivialOfClass {G : Grp} {n : Nat} (x : ClassifyingSimplex G n) (u : B2IntSimplex n) :
    BorelQuotSimplex (centralizerGrp G G.one) (centGen G G.one) n where
  edge i j hij := ⟨x.val i j hij, by rw [G.one_mul, G.mul_one]⟩
  edge_diag i := Subtype.ext (x.diag i)
  face := u
  compat i j l hij hjl := by
    rw [trivialGen G]
    apply Subtype.ext
    change G.mul (x.val i j hij) (x.val j l hjl) = G.mul G.one (x.val i l _)
    rw [G.one_mul]
    exact x.comp i j l hij hjl

private def trivialBorelIso (G : Grp) :
    SSetIso (borelQuotSSet (centralizerGrp G G.one) (centGen G G.one))
      (prodSSet (classifyingSSet G) b2IntSSet) where
  toMap := ⟨fun _ x => (classOfTrivial x, x.face), fun _ _ => rfl⟩
  invMap := ⟨fun _ x => trivialOfClass x.1 x.2, fun _ _ => rfl⟩
  left_inv _ x := by
    apply borel_eq
    · funext i j hij
      exact Subtype.ext rfl
    · rfl
  right_inv _ x := by
    apply Prod.ext
    · exact class_eq rfl
    · rfl

section LowDimensions

variable {C : Grp} {g : C.Carrier} {k : Nat} {Q : Grp}
variable (ext : CentralExtData C g k Q) (hord : HasExactOrder C g k)

private def pullbackFromStrict {n : Nat} (base : ClassifyingSimplex Q n) (u : B2IntSimplex n)
    (eta : ∀ (i j : Fin (n + 1)), i ≤ j → Fin k)
    (diag : ∀ i, (eta i i (Nat.le_refl _)).val = 0)
    (strict : ∀ i j l (hij : i ≤ j) (hjl : j ≤ l), i ≠ j → j ≠ l →
      (u.val i j l hij hjl + (eta i l (Nat.le_trans hij hjl)).val) % (k : Int) =
        (((extCocycle C g k Q ext (base.val i j hij) (base.val j l hjl)).val +
          (eta i j hij).val + (eta j l hjl).val : Nat) : Int) % (k : Int)) :
    FiorenzaPullbackSimplex C g k Q ext n where
  base := base
  face := u
  eta := eta
  eta_diag := diag
  homotopy i j l hij hjl := by
    by_cases he : i = j
    · subst j
      rw [u.norm_left, base.diag, diag, cocycle_left ext hord]
      simp
    by_cases hf : j = l
    · subst l
      rw [u.norm_right, base.diag, diag, cocycle_right ext hord]
      simp
    exact strict i j l hij hjl he hf

private theorem lt_val {n : Nat} {i j : Fin n} (h : i ≤ j) (hne : i ≠ j) : i.val < j.val :=
  Nat.lt_of_le_of_ne h (fun he => hne (Fin.ext he))

private theorem strictTriangle {i j l : Fin (2 + 1)} (hij : i ≤ j) (hjl : j ≤ l)
    (he : i ≠ j) (hf : j ≠ l) : i = 0 ∧ j = 1 ∧ l = 2 := by
  have h₁ := lt_val hij he
  have h₂ := lt_val hjl hf
  have h₃ := l.isLt
  refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
  · change i.val = 0
    omega
  · change j.val = 1
    omega
  · change l.val = 2
    omega

private def vertexClass (H : Grp) {n : Nat} (v : Fin (n + 1) → H.Carrier) :
    ClassifyingSimplex H n where
  val i j _ := H.mul (H.inv (v i)) (v j)
  diag i := H.inv_mul_cancel (v i)
  comp i j l _ _ := by
    rw [H.mul_assoc, ← H.mul_assoc (v j), H.mul_inv_cancel, H.one_mul]

private def headClass (H : Grp) {n : Nat} (q : H.Carrier) : ClassifyingSimplex H n :=
  vertexClass H (fun i => if i = 0 then H.one else q)

private theorem headClass_first (H : Grp) {n : Nat} (q : H.Carrier)
    {j : Fin (n + 1)} (hj : j ≠ 0) (h : 0 ≤ j) :
    (headClass H q).val 0 j h = q := by
  have hinv : H.inv H.one = H.one := (H.mul_one _).symm.trans (H.inv_mul_cancel _)
  simp only [headClass, vertexClass, if_pos rfl, if_neg hj, if_true, hinv, H.one_mul]

private theorem headClass_rest (H : Grp) {n : Nat} (q : H.Carrier)
    {i j : Fin (n + 1)} (hi : i ≠ 0) (hj : j ≠ 0) (h : i ≤ j) :
    (headClass H q).val i j h = H.one := by
  simp only [headClass, vertexClass, if_neg hi, if_neg hj, H.inv_mul_cancel]

private def triangleFace (t : Int) : B2IntSimplex 2 := by
  let e (i j : Fin (2 + 1)) : Int := if i = 0 ∧ j = 1 then t else 0
  have diag (i : Fin (2 + 1)) : e i i = 0 := by
    by_cases hi : i = 0 <;> simp [e, hi]
  exact
    { val := fun i j l _ _ => e i j + e j l - e i l
      norm_left := fun i j _ => by rw [diag]; omega
      norm_right := fun i j _ => by rw [diag]; omega
      cocycle := fun _ _ _ _ _ _ _ => by omega }

private theorem triangleFace_at (t : Int) :
    (triangleFace t).val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) = t := by
  simp [triangleFace]

private theorem triangleFace_unique (u v : B2IntSimplex 2)
    (h : u.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) =
      v.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)) : u = v := by
  apply face_eq
  funext i j l hij hjl
  by_cases he : i = j
  · subst j
    rw [u.norm_left, v.norm_left]
  by_cases hf : j = l
  · subst l
    rw [u.norm_right, v.norm_right]
  obtain ⟨rfl, rfl, rfl⟩ := strictTriangle hij hjl he hf
  exact h

include hord in
private theorem liftEdge (q : Q.Carrier) :
    ∃ x : FiorenzaPullbackSimplex C g k Q ext 1, x.base.val 0 1 (Nat.zero_le _) = q := by
  let x := pullbackFromStrict ext hord (headClass Q q) (zeroFace 1)
    (fun _ _ _ => ⟨0, hord.1⟩) (fun _ => rfl) (by
      intro i j l hij hjl he hf
      have h₁ := lt_val hij he
      have h₂ := lt_val hjl hf
      have h₃ := l.isLt
      omega)
  exact ⟨x, headClass_first Q q (by decide) _⟩

include hord in
private theorem relHomotopy (x y : FiorenzaPullbackSimplex C g k Q ext 1) :
    RelHomotopic1 C g k Q ext x y ↔ x.base.val 0 1 (Nat.zero_le _) = y.base.val 0 1 (Nat.zero_le _) := by
  constructor
  · rintro ⟨s, ha, _, hb, _, hc, _⟩
    have h := s.base.comp 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
    rw [ha, hb, hc, Q.mul_one] at h
    exact h
  · intro h
    let p := x.base.val 0 1 (Nat.zero_le _)
    let a := x.eta 0 1 (Nat.zero_le _)
    let b := y.eta 0 1 (Nat.zero_le _)
    let z : Fin k := ⟨0, hord.1⟩
    let e (i j : Fin (2 + 1)) (_ : i ≤ j) :=
      if i = 0 then if j = 1 then a else if j = 2 then b else z else z
    let t : Int := (a.val : Int) - b.val
    let s := pullbackFromStrict ext hord (headClass Q p) (triangleFace t) e
      (by intro i; by_cases hi : i = 0 <;> simp [e, hi, z]) (by
        intro i j l hij hjl he hf
        obtain ⟨rfl, rfl, rfl⟩ := strictTriangle hij hjl he hf
        rw [triangleFace_at, headClass_rest Q p (i := 1) (j := 2) (by decide) (by decide),
          cocycle_right ext hord]
        simp [e, z, t])
    exact ⟨s, headClass_first Q p (by decide) _, rfl,
      (headClass_first Q p (by decide) _).trans h, rfl,
      headClass_rest Q p (by decide) (by decide) _, rfl⟩

private def sphericalValue (s : Spherical2Simplex C g k Q ext) : Int :=
  s.1.face.val 0 1 2 (Nat.zero_le _) (Nat.le_succ _)

include hord in
private theorem spherical_multiple (s : Spherical2Simplex C g k Q ext) :
    (k : Int) ∣ sphericalValue ext s := by
  apply Int.dvd_of_emod_eq_zero
  have h := s.1.homotopy 0 1 2 (Nat.zero_le _) (Nat.le_succ _)
  simpa only [sphericalValue, s.2.1, s.2.2, cocycle_left ext hord, Nat.zero_add,
    Int.natCast_zero, add_zero, Int.zero_emod] using h

private def sphericalOfInt (m : Int) : Spherical2Simplex C g k Q ext := by
  let z : Fin k := ⟨0, hord.1⟩
  let base : ClassifyingSimplex Q 2 :=
    { val := fun _ _ _ => Q.one
      diag := fun _ => rfl
      comp := fun _ _ _ _ _ => Q.one_mul Q.one }
  let s := pullbackFromStrict ext hord base (triangleFace ((k : Int) * m))
    (fun _ _ _ => z) (fun _ => rfl) (by
      intro i j l hij hjl he hf
      obtain ⟨rfl, rfl, rfl⟩ := strictTriangle hij hjl he hf
      have hm : ((k : Int) * m) % (k : Int) = 0 := Int.emod_eq_zero_of_dvd ⟨m, rfl⟩
      simpa [base, z, triangleFace_at, cocycle_left ext hord] using hm)
  exact ⟨s, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

include hord in
private theorem sphericalCoordinates :
    ∃ (toInt : Spherical2Simplex C g k Q ext → Int)
      (ofInt : Int → Spherical2Simplex C g k Q ext),
      (∀ s, ofInt (toInt s) = s) ∧ (∀ m, toInt (ofInt m) = m) ∧
      (∀ s, sphericalValue ext s = (k : Int) * toInt s) := by
  let toInt (s : Spherical2Simplex C g k Q ext) := sphericalValue ext s / (k : Int)
  have hmul (s : Spherical2Simplex C g k Q ext) :
      sphericalValue ext s = (k : Int) * toInt s := by
    dsimp [toInt]
    rw [mul_comm]
    exact (Int.ediv_mul_cancel (spherical_multiple ext hord s)).symm
  refine ⟨toInt, sphericalOfInt ext hord, ?_, ?_, hmul⟩
  · intro s
    apply Subtype.ext
    apply pullback_eq ext
    · apply class_eq
      funext i j hij
      exact (sphericalOfInt ext hord (toInt s)).2.1 i j hij |>.trans (s.2.1 i j hij).symm
    · apply triangleFace_unique
      exact (triangleFace_at ((k : Int) * toInt s)).trans (hmul s).symm
    · funext i j hij
      apply Fin.ext
      exact (sphericalOfInt ext hord (toInt s)).2.2 i j hij |>.trans (s.2.2 i j hij).symm
  · intro m
    change (triangleFace ((k : Int) * m)).val 0 1 2 (Nat.zero_le _) (Nat.le_succ _) / (k : Int) = m
    rw [triangleFace_at]
    have hpos := hord.1
    exact Int.mul_ediv_cancel_left m (by omega)

end LowDimensions

end OMA.Mo354166

open OMA.Mo354166

theorem OMA.solution : type_of% @OMA.S_mo_354166.main := by
  intro G g k Q hord ext
  have hc := centralizer_order G g k hord
  let central := centralizer_central G g
  refine ⟨⟨omegaMap ext hc central, fun _ _ _ _ _ _ _ => rfl⟩,
    ⟨comparisonIso ext hc central, fun _ _ => rfl⟩, ⟨fiberIso ext hc central⟩,
    ?_, ⟨liftEdge ext hc, relHomotopy ext hc⟩, sphericalCoordinates ext hc⟩
  intro hg
  subst g
  exact ⟨isoTrans (comparisonIso ext hc central) (trivialBorelIso G)⟩
