import OMAStatements.S_mo_296482

/-!
# Proof for Problem mo-296482: What additional property does the antipode give on the category of all modules over a Hopf algebra?

Purely constructive proof (`[propext, Quot.sound]`, zero `Classical.choice`) of
`OMA.S_mo_296482.main`.
-/

namespace OMA.P_mo_296482

open OMA.S_mo_296482

/-! ### Section 1: Extensionality and Universal Internal Hom `(1a)` -/

private theorem actHom_ext {M : MonoidBialg} {V W : ActMod M} {f g : ActHom V W}
    (h : ∀ v, f.fn v = g.fn v) : f = g := by
  cases f; cases g; congr
  exact funext h

private theorem part_1a (M : MonoidBialg) (U V W : ActMod M) :
    Nonempty (ActHom (tensorMod U V) W ≃ ActHom U (ihomMod V W)) := by
  refine ⟨{
    toFun := fun F =>
      { fn := fun u =>
          { fn := fun p => F.fn (U.act p.1 u, p.2)
            map_act := fun m p => by
              rcases p with ⟨(a : M.Carrier), v⟩
              have h : U.act (M.mul m a) u = U.act m (U.act a u) := U.act_mul m a u
              have h1 : F.fn (U.act (M.mul m a) u, V.act m v) =
                  F.fn (U.act m (U.act a u), V.act m v) :=
                congrArg (fun x => F.fn (x, V.act m v)) h
              exact h1.trans (F.map_act m (U.act a u, v)) }
        map_act := fun m u => actHom_ext fun p => by
          rcases p with ⟨(a : M.Carrier), v⟩
          show F.fn (U.act a (U.act m u), v) = F.fn (U.act (M.mul a m) u, v)
          exact congrArg (fun x => F.fn (x, v)) (U.act_mul a m u).symm }
    invFun := fun G =>
      { fn := fun p => (G.fn p.1).fn (M.one, p.2)
        map_act := fun m p => by
          rcases p with ⟨u, v⟩
          have h1 : (G.fn (U.act m u)).fn (M.one, V.act m v) =
              ((ihomMod V W).act m (G.fn u)).fn (M.one, V.act m v) :=
            congrArg (fun k => k.fn (M.one, V.act m v)) (G.map_act m u)
          have h2 : ((ihomMod V W).act m (G.fn u)).fn (M.one, V.act m v) =
              (G.fn u).fn (M.mul M.one m, V.act m v) := rfl
          have h3 : (G.fn u).fn (M.mul M.one m, V.act m v) =
              (G.fn u).fn (M.mul m M.one, V.act m v) :=
            congrArg (fun x => (G.fn u).fn (x, V.act m v))
              ((M.one_mul m).trans (M.mul_one m).symm)
          exact h1.trans (h2.trans (h3.trans ((G.fn u).map_act m (M.one, v)))) }
    left_inv := fun F => actHom_ext fun p => by
      rcases p with ⟨u, v⟩
      show F.fn (U.act M.one u, v) = F.fn (u, v)
      exact congrArg (fun x => F.fn (x, v)) (U.act_one u)
    right_inv := fun G => actHom_ext fun u => actHom_ext fun p => by
      rcases p with ⟨(a : M.Carrier), v⟩
      show (G.fn (U.act a u)).fn (M.one, v) = (G.fn u).fn (a, v)
      have h1 : (G.fn (U.act a u)).fn (M.one, v) =
          ((ihomMod V W).act a (G.fn u)).fn (M.one, v) :=
        congrArg (fun k => k.fn (M.one, v)) (G.map_act a u)
      have h2 : ((ihomMod V W).act a (G.fn u)).fn (M.one, v) =
          (G.fn u).fn (M.mul M.one a, v) := rfl
      exact h1.trans (h2.trans (congrArg (fun x => (G.fn u).fn (x, v)) (M.one_mul a))) }⟩

/-! ### Section 2: Antipode Laws & Adjoint Action Isomorphism `(1c)` -/

private theorem antipode_unique (M : MonoidBialg) {S S' : M.Carrier → M.Carrier}
    (hS : IsAntipode M S) (hS' : IsAntipode M S') : S' = S := by
  funext m
  have h1 : M.mul (M.mul (S' m) m) (S m) = M.mul (S' m) (M.mul m (S m)) :=
    M.mul_assoc (S' m) m (S m)
  rw [hS'.1 m, M.one_mul, hS.2 m, M.mul_one] at h1
  exact h1.symm

private theorem antipode_one (M : MonoidBialg) {S : M.Carrier → M.Carrier}
    (hS : IsAntipode M S) : S M.one = M.one := by
  have h := hS.2 M.one
  rw [M.one_mul] at h
  exact h

private theorem antipode_mul (M : MonoidBialg) {S : M.Carrier → M.Carrier}
    (hS : IsAntipode M S) (m n : M.Carrier) :
    S (M.mul m n) = M.mul (S n) (S m) := by
  have h1 : M.mul (M.mul (S (M.mul m n)) (M.mul m n)) (M.mul (S n) (S m)) =
      M.mul (S n) (S m) := by
    rw [hS.1, M.one_mul]
  have h2 : M.mul (M.mul m n) (M.mul (S n) (S m)) = M.one := by
    rw [M.mul_assoc, ← M.mul_assoc n (S n) (S m), hS.2, M.one_mul, hS.2]
  rw [M.mul_assoc, h2, M.mul_one] at h1
  exact h1

private theorem antipode_invol (M : MonoidBialg) {S : M.Carrier → M.Carrier}
    (hS : IsAntipode M S) (m : M.Carrier) : S (S m) = m := by
  have h1 : M.mul (M.mul (S (S m)) (S m)) m = M.mul (S (S m)) (M.mul (S m) m) :=
    M.mul_assoc (S (S m)) (S m) m
  rw [hS.1 (S m), M.one_mul, hS.1 m, M.mul_one] at h1
  exact h1.symm

private def ihomAdjIso (M : MonoidBialg) (S : M.Carrier → M.Carrier)
    (hS : IsAntipode M S) (V W : ActMod M) :
    ActIso (ihomMod V W) (adjHomMod M S hS V W) where
  toHom :=
    { fn := fiberComp V W
      map_act := fun m f => funext fun v => by
        show f.fn (M.mul M.one m, v) = W.act m (f.fn (M.one, V.act (S m) v))
        have h1 : f.fn (M.mul M.one m, v) = f.fn (M.mul m M.one, V.act m (V.act (S m) v)) := by
          have hm : M.mul M.one m = M.mul m M.one := (M.one_mul m).trans (M.mul_one m).symm
          have hv : v = V.act m (V.act (S m) v) := by
            rw [← V.act_mul, hS.2 m, V.act_one]
          exact congrArg f.fn (Prod.ext hm hv)
        exact h1.trans (f.map_act m (M.one, V.act (S m) v)) }
  invHom :=
    { fn := fun g =>
        { fn := fun p => W.act p.1 (g (V.act (S p.1) p.2))
          map_act := fun m p => by
            rcases p with ⟨(a : M.Carrier), v⟩
            show W.act (M.mul m a) (g (V.act (S (M.mul m a)) (V.act m v))) =
              W.act m (W.act a (g (V.act (S a) v)))
            rw [W.act_mul, antipode_mul M hS m a, V.act_mul, ← V.act_mul (S m) m v,
                hS.1 m, V.act_one] }
      map_act := fun m g => actHom_ext fun p => by
        rcases p with ⟨(a : M.Carrier), v⟩
        show W.act a (W.act m (g (V.act (S m) (V.act (S a) v)))) =
          W.act (M.mul a m) (g (V.act (S (M.mul a m)) v))
        rw [W.act_mul, antipode_mul M hS a m, V.act_mul] }
  left_inv := fun f => actHom_ext fun p => by
    rcases p with ⟨(a : M.Carrier), v⟩
    show W.act a (f.fn (M.one, V.act (S a) v)) = f.fn (a, v)
    have h1 := (f.map_act a (M.one, V.act (S a) v)).symm
    have h2 : (M.mul a M.one, V.act a (V.act (S a) v)) = (a, v) := by
      refine Prod.ext (M.mul_one a) ?_
      rw [← V.act_mul, hS.2 a, V.act_one]
    exact h1.trans (congrArg f.fn h2)
  right_inv := fun g => funext fun v => by
    show W.act M.one (g (V.act (S M.one) v)) = g v
    rw [antipode_one M hS, V.act_one, W.act_one]

private theorem part_1c (M : MonoidBialg) (S : M.Carrier → M.Carrier) (hS : IsAntipode M S) :
    (∀ S', IsAntipode M S' → S' = S) ∧
    (S M.one = M.one) ∧
    (∀ m n, S (M.mul m n) = M.mul (S n) (S m)) ∧
    (∀ m, S (S m) = m) ∧
    (∀ (V W : ActMod M),
      ∃ e : ActIso (ihomMod V W) (adjHomMod M S hS V W),
        e.toHom.fn = fiberComp V W) :=
  ⟨fun _ hS' => antipode_unique M hS hS',
   antipode_one M hS,
   antipode_mul M hS,
   antipode_invol M hS,
   fun V W => ⟨ihomAdjIso M S hS V W, rfl⟩⟩

/-! ### Section 3: Five-Way Equivalence `(1b)` -/

private theorem antipode_imp_closed (M : MonoidBialg) :
    HasAntipode M → FiberFunctorClosed M := by
  rintro ⟨S, hS⟩ V W
  let e := ihomAdjIso M S hS V W
  exact ⟨e.invHom.fn, e.left_inv, e.right_inv⟩

private theorem closed_imp_proj (M : MonoidBialg) :
    FiberFunctorClosed M → ProjectionFormula M := by
  intro hfc V X
  let W : ActMod M := freeMod M (V.Carrier × X)
  let Z : ActMod M := tensorMod V (freeMod M X)
  rcases hfc V W with ⟨invW, _, hrightW⟩
  rcases hfc V Z with ⟨invZ, hleftZ, _⟩
  let r : X → (ihomMod V W).Carrier := fun x => invW (fun v => (M.one, (v, x)))
  have hr_one : ∀ (x : X) (v : V.Carrier), (r x).fn (M.one, v) = (M.one, (v, x)) := by
    intro x v
    exact congrFun (hrightW (fun v' => (M.one, (v', x)))) v
  refine ⟨fun ⟨v, m, x⟩ => (r x).fn (m, v), ?_, ?_⟩
  · rintro ⟨m, v, x⟩
    show (r x).fn (m, V.act m v) = (m, (v, x))
    have hm : ((m, V.act m v) : (tensorMod (regMod M) V).Carrier) =
        (tensorMod (regMod M) V).act m (M.one, v) :=
      Prod.ext (M.mul_one m).symm rfl
    have h1 : (r x).fn (m, V.act m v) = (r x).fn ((tensorMod (regMod M) V).act m (M.one, v)) :=
      congrArg (r x).fn hm
    have h2 : (r x).fn ((tensorMod (regMod M) V).act m (M.one, v)) =
        W.act m ((r x).fn (M.one, v)) := (r x).map_act m (M.one, v)
    have h3 : W.act m ((r x).fn (M.one, v)) = W.act m (M.one, (v, x)) :=
      congrArg (W.act m) (hr_one x v)
    have h4 : W.act m (M.one, (v, x)) = (m, (v, x)) :=
      Prod.ext (M.mul_one m) rfl
    exact h1.trans (h2.trans (h3.trans h4))
  · rintro ⟨v, m, x⟩
    let f1 : (ihomMod V Z).Carrier :=
      { fn := fun p => (projMap V X).fn ((r x).fn p)
        map_act := fun n p => by
          rw [(r x).map_act n p, (projMap V X).map_act n ((r x).fn p)] }
    let f2 : (ihomMod V Z).Carrier :=
      { fn := fun p => (p.2, (p.1, x))
        map_act := fun _ _ => rfl }
    have hcomp : fiberComp V Z f1 = fiberComp V Z f2 := funext fun v' => by
      show (projMap V X).fn ((r x).fn (M.one, v')) = (v', (M.one, x))
      rw [hr_one x v']
      show (V.act M.one v', (M.one, x)) = (v', (M.one, x))
      rw [V.act_one]
    have heq : f1 = f2 := by
      have h := congrArg invZ hcomp
      rw [hleftZ f1, hleftZ f2] at h
      exact h
    exact congrArg (fun k => k.fn (m, v)) heq

private theorem proj_imp_fusion (M : MonoidBialg) :
    ProjectionFormula M → FusionOpsBijective M := by
  intro hproj
  constructor
  · intro X Y
    rcases hproj (freeMod M Y) X with ⟨g, hleft, hright⟩
    refine ⟨fun ⟨⟨m, x⟩, ⟨m', y⟩⟩ =>
              let p := g ((m', y), (m, x))
              (p.1, (p.2.2, p.2.1)), ?_, ?_⟩
    · rintro ⟨m, x, m', y⟩
      have hl : g ((M.mul m m', y), (m, x)) = (m, ((m', y), x)) := hleft (m, ((m', y), x))
      exact congrArg (fun p : M.Carrier × ((M.Carrier × Y) × X) => (p.1, (p.2.2, p.2.1))) hl
    · rintro ⟨⟨m, x⟩, ⟨m', y⟩⟩
      have hr := hright ((m', y), (m, x))
      dsimp only [projMap, freeMod] at hr
      dsimp only [leftFusion]
      have h1 := congrArg Prod.fst hr
      have h2 := congrArg Prod.snd hr
      exact Prod.ext h2 h1
  · intro X Y
    rcases hproj (freeMod M X) Y with ⟨g, hleft, hright⟩
    exact ⟨g, hleft, hright⟩

private theorem fusion_imp_galois (M : MonoidBialg) :
    FusionOpsBijective M → GaloisMapsBijective M := by
  rintro ⟨hL, hR⟩
  constructor
  · rcases hL PUnit PUnit with ⟨g, hleft, hright⟩
    refine ⟨fun ⟨m, m'⟩ =>
              let p := g ((m, PUnit.unit), (m', PUnit.unit))
              (p.1, p.2.2.1), ?_, ?_⟩
    · rintro ⟨m, m'⟩
      have hl := hleft (m, (PUnit.unit, (m', PUnit.unit)))
      dsimp only [leftGalois]
      dsimp only [leftFusion] at hl
      rw [hl]
    · rintro ⟨m, m'⟩
      have hr := hright ((m, PUnit.unit), (m', PUnit.unit))
      dsimp only [leftGalois]
      dsimp only [leftFusion] at hr
      have h1 : (g ((m, PUnit.unit), (m', PUnit.unit))).1 = m :=
        congrArg (fun q => q.1.1) hr
      have h2 : M.mul (g ((m, PUnit.unit), (m', PUnit.unit))).1
          (g ((m, PUnit.unit), (m', PUnit.unit))).2.2.1 = m' :=
        congrArg (fun q => q.2.1) hr
      exact Prod.ext h1 h2
  · rcases hR PUnit PUnit with ⟨g, hleft, hright⟩
    refine ⟨fun ⟨m, m'⟩ =>
              let p := g ((m, PUnit.unit), (m', PUnit.unit))
              (p.1, p.2.1.1), ?_, ?_⟩
    · rintro ⟨m, m'⟩
      have hl := hleft (m, ((m', PUnit.unit), PUnit.unit))
      dsimp only [rightGalois]
      dsimp only [rightFusion] at hl
      rw [hl]
    · rintro ⟨m, m'⟩
      have hr := hright ((m, PUnit.unit), (m', PUnit.unit))
      dsimp only [rightGalois]
      dsimp only [rightFusion] at hr
      have h1 : M.mul (g ((m, PUnit.unit), (m', PUnit.unit))).1
          (g ((m, PUnit.unit), (m', PUnit.unit))).2.1.1 = m :=
        congrArg (fun q => q.1.1) hr
      have h2 : (g ((m, PUnit.unit), (m', PUnit.unit))).1 = m' :=
        congrArg (fun q => q.2.1) hr
      exact Prod.ext h1 h2

private theorem galois_imp_antipode (M : MonoidBialg) :
    GaloisMapsBijective M → HasAntipode M := by
  rintro ⟨⟨invL, hleftL, hrightL⟩, _⟩
  let S : M.Carrier → M.Carrier := fun m => (invL (m, M.one)).2
  have hR : ∀ m, M.mul m (S m) = M.one := by
    intro m
    have hr := hrightL (m, M.one)
    have h1 : (invL (m, M.one)).1 = m := congrArg Prod.fst hr
    have h2 : M.mul (invL (m, M.one)).1 (invL (m, M.one)).2 = M.one := congrArg Prod.snd hr
    rw [h1] at h2
    exact h2
  have hL : ∀ m, M.mul (S m) m = M.one := by
    intro m
    have heq : leftGalois M (m, M.mul (S m) m) = leftGalois M (m, M.one) := by
      refine Prod.ext rfl ?_
      show M.mul m (M.mul (S m) m) = M.mul m M.one
      rw [← M.mul_assoc, hR m, M.one_mul, M.mul_one]
    have hinj := congrArg invL heq
    rw [hleftL, hleftL] at hinj
    exact congrArg Prod.snd hinj
  exact ⟨S, hL, hR⟩

private theorem part_1b (M : MonoidBialg) :
    (HasAntipode M ↔ FiberFunctorClosed M) ∧
    (FiberFunctorClosed M ↔ ProjectionFormula M) ∧
    (ProjectionFormula M ↔ FusionOpsBijective M) ∧
    (FusionOpsBijective M ↔ GaloisMapsBijective M) := by
  have h1 := antipode_imp_closed M
  have h2 := closed_imp_proj M
  have h3 := proj_imp_fusion M
  have h4 := fusion_imp_galois M
  have h5 := galois_imp_antipode M
  exact ⟨⟨h1, fun hc => h5 (h4 (h3 (h2 hc)))⟩,
         ⟨h2, fun hp => h1 (h5 (h4 (h3 hp)))⟩,
         ⟨h3, fun hf => h2 (h1 (h5 (h4 hf)))⟩,
         ⟨h4, fun hg => h3 (h2 (h1 (h5 hg)))⟩⟩

/-! ### Section 4: Concrete Witnesses `(2a)`, `(2b)`, `(2c)` -/

private theorem part_2a :
    (∃ a b : z2Bialg.Carrier, a ≠ b) ∧ HasAntipode z2Bialg := by
  refine ⟨⟨false, true, Bool.false_ne_true⟩, id, ?_, ?_⟩
  · intro b; cases b <;> rfl
  · intro b; cases b <;> rfl

private theorem part_2b :
    ¬ HasAntipode boolAndBialg ∧
    ¬ FiberFunctorClosed boolAndBialg ∧
    (¬ ∃ f : (ihomMod (regMod boolAndBialg) (trivMod boolAndBialg Bool)).Carrier,
       fiberComp (regMod boolAndBialg) (trivMod boolAndBialg Bool) f = id) := by
  have hno_surj : ¬ ∃ f : (ihomMod (regMod boolAndBialg) (trivMod boolAndBialg Bool)).Carrier,
      fiberComp (regMod boolAndBialg) (trivMod boolAndBialg Bool) f = id := by
    rintro ⟨f, hf⟩
    have h0 : f.fn (true, false) = false := congrFun hf false
    have h1 : f.fn (true, true) = true := congrFun hf true
    have heq0 : f.fn (false, false) = f.fn (true, false) := f.map_act false (true, false)
    have heq1 : f.fn (false, false) = f.fn (true, true) := f.map_act false (true, true)
    have hcontra : false = true := h0.symm.trans (heq0.symm.trans (heq1.trans h1))
    exact Bool.false_ne_true hcontra
  have hno_closed : ¬ FiberFunctorClosed boolAndBialg := by
    intro hfc
    rcases hfc (regMod boolAndBialg) (trivMod boolAndBialg Bool) with ⟨g, _, hright⟩
    exact hno_surj ⟨g id, hright id⟩
  have hno_anti : ¬ HasAntipode boolAndBialg := fun hA =>
    hno_closed ((part_1b boolAndBialg).1.mp hA)
  exact ⟨hno_anti, hno_closed, hno_surj⟩

private theorem part_2c :
    (∀ p q, leftGalois natAddBialg p = leftGalois natAddBialg q → p = q) ∧
    ¬ HasAntipode natAddBialg ∧
    ¬ FiberFunctorClosed natAddBialg := by
  have hinj : ∀ p q, leftGalois natAddBialg p = leftGalois natAddBialg q → p = q := by
    rintro ⟨(a1 : Nat), (b1 : Nat)⟩ ⟨(a2 : Nat), (b2 : Nat)⟩ h
    have ha : a1 = a2 := congrArg Prod.fst h
    have hb : a1 + b1 = a2 + b2 := congrArg Prod.snd h
    rw [ha] at hb
    exact Prod.ext ha (Nat.add_left_cancel hb)
  have hno_anti : ¬ HasAntipode natAddBialg := by
    rintro ⟨S, _, hR⟩
    let s1 : Nat := S (1 : Nat)
    have h1 : (1 : Nat) + s1 = 0 := hR (1 : Nat)
    rw [Nat.add_comm] at h1
    exact Nat.succ_ne_zero s1 h1
  have hno_closed : ¬ FiberFunctorClosed natAddBialg := fun hc =>
    hno_anti ((part_1b natAddBialg).1.mpr hc)
  exact ⟨hinj, hno_anti, hno_closed⟩

theorem main_proof : type_of% @OMA.S_mo_296482.main :=
  ⟨part_1a, part_1b, part_1c, part_2a, part_2b, part_2c⟩

end OMA.P_mo_296482

/-- Complete constructive proof of `OMA.S_mo_296482.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_296482.main :=
  OMA.P_mo_296482.main_proof
