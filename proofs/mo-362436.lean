import OMAStatements.S_mo_362436

namespace OMA.P_mo_362436

open OMA.S_mo_362436

/-! ### Helpers: Monotonicity, Galois Connection, `opSupLat (opSupLat P) ≅ P`, `dualObj.sSup` -/

private lemma supHom_mono {P Q : SupLat} (f : SupHom P Q) {x y : P.P} (h : P.le x y) :
    Q.le (f.fn x) (f.fn y) := by
  have hy : y = P.sSup (fun z => z = x ∨ z = y) := by
    apply P.le_antisymm
    · exact P.le_sSup _ y (Or.inr rfl)
    · apply P.sSup_le
      intro z hz
      cases hz with
      | inl hzx => rw [hzx]; exact h
      | inr hzy => rw [hzy]; exact P.le_refl y
  rw [hy, f.map_sSup]
  exact Q.le_sSup _ (f.fn x) ⟨x, Or.inl rfl, rfl⟩

private lemma galois_rightAdj {P Q : SupLat} (f : SupHom P Q) (x : P.P) (y : Q.P) :
    Q.le (f.fn x) y ↔ P.le x ((rightAdj f).fn y) := by
  constructor
  · intro h
    exact P.le_sSup (fun z => Q.le (f.fn z) y) x h
  · intro h
    have h1 : Q.le (f.fn x) (f.fn (P.sSup (fun z => Q.le (f.fn z) y))) := supHom_mono f h
    rw [f.map_sSup] at h1
    exact Q.le_trans h1 (Q.sSup_le _ y (fun _ ⟨z, hz, hzw⟩ => hzw ▸ hz))

private lemma supHom_ext {P Q : SupLat} {f g : SupHom P Q} (h : ∀ x : P.P, f.fn x = g.fn x) :
    f = g := by
  cases f; cases g
  simp only [SupHom.mk.injEq]
  funext x
  exact h x

private lemma opOp_sSup (P : SupLat) (S : P.P → Prop) :
    (opSupLat (opSupLat P)).sSup S = P.sSup S := by
  apply P.le_antisymm
  · exact (opSupLat (opSupLat P)).sSup_le S (P.sSup S) (fun x hx => P.le_sSup S x hx)
  · exact P.sSup_le S ((opSupLat (opSupLat P)).sSup S) (fun x hx => (opSupLat (opSupLat P)).le_sSup S x hx)

private def opOpTo (P : SupLat) : SupHom (opSupLat (opSupLat P)) P where
  fn x := x
  map_sSup S := (opOp_sSup P S).trans ((idSupHom P).map_sSup S)

private def toOpOp (P : SupLat) : SupHom P (opSupLat (opSupLat P)) where
  fn x := x
  map_sSup S := ((idSupHom P).map_sSup S).trans (opOp_sSup P _).symm

private lemma rightAdj_opOpTo_fn (P : SupLat) (x : P.P) :
    (rightAdj (opOpTo P)).fn x = x := by
  apply P.le_antisymm
  · exact (opSupLat (opSupLat P)).sSup_le _ x (fun _ hx => hx)
  · exact (opSupLat (opSupLat P)).le_sSup _ x (P.le_refl x)

private lemma rightAdj_toOpOp_fn (P : SupLat) (x : P.P) :
    (rightAdj (toOpOp P)).fn x = x := by
  apply P.le_antisymm
  · exact P.sSup_le _ x (fun _ hx => hx)
  · exact P.le_sSup _ x (P.le_refl x)

private lemma dualObj_sSup_iff (T : Prop → Prop) :
    dualObj.sSup T ↔ ∀ a : Prop, T a → a := by
  constructor
  · intro ⟨c, hc, hct⟩ a ha
    exact hc a ha hct
  · intro h
    exact ⟨∀ a : Prop, T a → a, fun a ha hf => hf a ha, h⟩

/-! ### Part 1a: Contravariant Involution `rightAdj` -/

private lemma part1a_id (P : SupLat) : rightAdj (idSupHom P) = idSupHom (opSupLat P) := by
  apply supHom_ext
  intro y
  apply P.le_antisymm
  · exact P.sSup_le _ y (fun _ hx => hx)
  · exact P.le_sSup _ y (P.le_refl y)

private lemma part1a_comp (P Q R : SupLat) (g : SupHom Q R) (f : SupHom P Q) :
    rightAdj (compSupHom g f) = compSupHom (rightAdj f) (rightAdj g) := by
  apply supHom_ext
  intro z
  apply P.le_antisymm
  · apply P.sSup_le
    intro x hx
    exact (galois_rightAdj f x ((rightAdj g).fn z)).mp ((galois_rightAdj g (f.fn x) z).mp hx)
  · apply P.le_sSup
    exact (galois_rightAdj g (f.fn ((rightAdj f).fn ((rightAdj g).fn z))) z).mpr
      ((galois_rightAdj f ((rightAdj f).fn ((rightAdj g).fn z)) ((rightAdj g).fn z)).mpr
        (P.le_refl _))

private lemma part1a_invol (P Q : SupLat) (f : SupHom P Q) (x : P.P) :
    (rightAdj (rightAdj f)).fn x = f.fn x := by
  apply Q.le_antisymm
  · exact (opSupLat Q).le_sSup (fun y => (opSupLat P).le ((rightAdj f).fn y) x) (f.fn x)
      ((galois_rightAdj f x (f.fn x)).mp (Q.le_refl (f.fn x)))
  · exact (opSupLat Q).sSup_le (fun y => (opSupLat P).le ((rightAdj f).fn y) x) (f.fn x)
      (fun y hy => (galois_rightAdj f x y).mpr hy)

/-! ### Part 1b: Dualizing Object `dualObj = Prop^op` -/

private lemma dual_eval_iff (P : SupLat) (f : SupHom P dualObj) (x : P.P) :
    f.fn x ↔ P.le x (P.sSup (fun z => f.fn z)) := by
  constructor
  · intro hx
    exact P.le_sSup (fun z => f.fn z) x hx
  · intro hle
    have hmono : dualObj.le (f.fn x) (f.fn (P.sSup (fun z => f.fn z))) := supHom_mono f hle
    apply hmono
    let S : P.P → Prop := fun z => f.fn z
    have hmap : f.fn (P.sSup S) = dualObj.sSup (fun y => ∃ z : P.P, S z ∧ f.fn z = y) :=
      f.map_sSup S
    have hgoal : dualObj.sSup (fun y => ∃ z : P.P, S z ∧ f.fn z = y) :=
      (dualObj_sSup_iff _).mpr (fun _ ⟨_, hz, hza⟩ => Eq.mp hza hz)
    exact Eq.mp hmap.symm hgoal

private def fromOpHom (P : SupLat) : SupHom (opSupLat P) (ihom P dualObj) where
  fn p :=
    { fn := fun x => P.le x p
      map_sSup := fun S => by
        apply propext
        constructor
        · intro h
          exact (dualObj_sSup_iff _).mpr (fun _ ⟨x, hx, hxa⟩ => Eq.mp hxa (P.le_trans (P.le_sSup S x hx) h))
        · intro h
          have h' := (dualObj_sSup_iff _).mp h
          exact P.sSup_le S p (fun x hx => h' (P.le x p) ⟨x, hx, rfl⟩) }
  map_sSup S := by
    apply supHom_ext
    intro x
    apply propext
    constructor
    · intro h
      refine (dualObj_sSup_iff _).mpr ?_
      intro a ⟨g, ⟨p, hp, hpg⟩, hga⟩
      rw [← hga, ← hpg]
      exact P.le_trans h (P.sSup_le _ p (fun _ hb => hb p hp))
    · intro h
      have h' := (dualObj_sSup_iff _).mp h
      apply P.le_sSup
      intro p hp
      exact h' (P.le x p) ⟨_, ⟨p, hp, rfl⟩, rfl⟩

private def toOpHomClean (P : SupLat) : SupHom (ihom P dualObj) (opSupLat P) where
  fn f := P.sSup (fun x => f.fn x)
  map_sSup S := by
    apply P.le_antisymm
    · apply P.sSup_le
      intro x hx
      apply P.le_sSup
      intro y ⟨f, hf, hfy⟩
      rw [← hfy]
      have hxs := (dualObj_sSup_iff _).mp hx
      exact P.le_sSup (fun z => f.fn z) x (hxs (f.fn x) ⟨f, hf, rfl⟩)
    · apply P.sSup_le
      intro b hb
      apply P.le_sSup
      refine (dualObj_sSup_iff _).mpr ?_
      intro a ⟨f, hf, hfa⟩
      rw [← hfa]
      exact (dual_eval_iff P f b).mpr (hb (P.sSup (fun z => f.fn z)) ⟨f, hf, rfl⟩)

private lemma part1b (P : SupLat) :
    ∃ (toOp : SupHom (ihom P dualObj) (opSupLat P))
      (fromOp : SupHom (opSupLat P) (ihom P dualObj)),
      compSupHom fromOp toOp = idSupHom (ihom P dualObj) ∧
      compSupHom toOp fromOp = idSupHom (opSupLat P) := by
  refine ⟨toOpHomClean P, fromOpHom P, ?_, ?_⟩
  · apply supHom_ext
    intro f
    apply supHom_ext
    intro x
    exact propext (dual_eval_iff P f x).symm
  · apply supHom_ext
    intro p
    apply P.le_antisymm
    · exact P.sSup_le _ p (fun _ hx => hx)
    · exact P.le_sSup _ p (P.le_refl p)

/-! ### Part 1c: Tensor-Hom Adjunction `SupHom (P ⊗ Q) R ≃ SupHom P [Q, R]` -/

private def evalAt {P Q : SupLat} (x : P.P) : SupHom (ihom P Q) Q where
  fn f := f.fn x
  map_sSup S := by
    apply Q.le_antisymm
    · apply Q.sSup_le
      intro y ⟨f, hf, hfy⟩
      exact Q.le_sSup _ y ⟨f, hf, hfy⟩
    · apply Q.sSup_le
      intro y ⟨f, hf, hfy⟩
      exact Q.le_sSup _ y ⟨f, hf, hfy⟩

private def rightAdjUnop {P Q R : SupLat} (F : SupHom (tensor P Q) R) :
    SupHom (opSupLat R) (ihom P (opSupLat Q)) :=
  compSupHom (opOpTo (ihom P (opSupLat Q))) (rightAdj F)

private def tensorToIhomClean (P Q R : SupLat) (F : SupHom (tensor P Q) R) : SupHom P (ihom Q R) where
  fn x :=
    compSupHom (opOpTo R)
      (compSupHom (rightAdj (compSupHom (evalAt x) (rightAdjUnop F))) (toOpOp Q))
  map_sSup S := by
    apply supHom_ext
    intro y
    have hgal : ∀ (x' : P.P) (r : R.P),
        R.le ((rightAdj (compSupHom (evalAt x') (rightAdjUnop F))).fn y) r ↔
        Q.le y (((rightAdjUnop F).fn r).fn x') := fun x' r =>
      (galois_rightAdj (compSupHom (evalAt x') (rightAdjUnop F)) r y).symm
    let rhsR : R.P := R.sSup (fun z => ∃ h : SupHom Q R,
      (∃ x : P.P, S x ∧ compSupHom (opOpTo R)
        (compSupHom (rightAdj (compSupHom (evalAt x) (rightAdjUnop F))) (toOpOp Q)) = h) ∧
      h.fn y = z)
    apply R.le_antisymm
    · change R.le ((rightAdj (compSupHom (evalAt (P.sSup S)) (rightAdjUnop F))).fn y) rhsR
      rw [hgal]
      have hmap := ((rightAdjUnop F).fn rhsR).map_sSup S
      rw [hmap]
      apply Q.le_sSup
      intro q ⟨x, hx, hxq⟩
      rw [← hxq, ← hgal x]
      exact R.le_sSup _ _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    · apply R.sSup_le
      intro z ⟨h, ⟨x, hx, hxh⟩, hhz⟩
      rw [← hhz, ← hxh]
      let lhsR : R.P := (rightAdj (compSupHom (evalAt (P.sSup S)) (rightAdjUnop F))).fn y
      change R.le ((rightAdj (compSupHom (evalAt x) (rightAdjUnop F))).fn y) lhsR
      rw [hgal]
      have hmono : (opSupLat Q).le (((rightAdjUnop F).fn lhsR).fn x) (((rightAdjUnop F).fn lhsR).fn (P.sSup S)) :=
        supHom_mono ((rightAdjUnop F).fn lhsR) (P.le_sSup S x hx)
      exact Q.le_trans ((hgal (P.sSup S) lhsR).mp (R.le_refl lhsR)) hmono

private def ihomToAdj {P Q R : SupLat} (G : SupHom P (ihom Q R)) :
    SupHom (opSupLat R) (ihom P (opSupLat Q)) where
  fn r :=
    { fn := fun x => (rightAdj (G.fn x)).fn r
      map_sSup := fun S => by
        apply Q.le_antisymm
        · apply Q.sSup_le
          intro b hb
          apply Q.le_sSup
          intro q ⟨x, hx, hxq⟩
          rw [← hxq]
          have hle : R.le ((G.fn x).fn b) ((G.fn (P.sSup S)).fn b) :=
            (supHom_mono G (P.le_sSup S x hx)) b
          exact (galois_rightAdj (G.fn x) b r).mp (R.le_trans hle hb)
        · apply Q.sSup_le
          intro b hb
          apply Q.le_sSup
          rw [G.map_sSup S]
          apply R.sSup_le
          intro z ⟨h, ⟨x, hx, hxh⟩, hhz⟩
          rw [← hhz, ← hxh]
          exact (galois_rightAdj (G.fn x) b r).mpr
            (hb ((rightAdj (G.fn x)).fn r) ⟨x, hx, rfl⟩) }
  map_sSup S := by
    apply supHom_ext
    intro x
    change (rightAdj (G.fn x)).fn ((opSupLat R).sSup S) = _
    rw [(rightAdj (G.fn x)).map_sSup S]
    apply Q.le_antisymm
    · apply Q.sSup_le
      intro b hb
      apply Q.le_sSup
      intro q ⟨k, ⟨r, hr, hrk⟩, hkq⟩
      rw [← hkq, ← hrk]
      exact hb ((rightAdj (G.fn x)).fn r) ⟨r, hr, rfl⟩
    · apply Q.sSup_le
      intro b hb
      apply Q.le_sSup
      intro q ⟨r, hr, hrq⟩
      rw [← hrq]
      exact hb ((rightAdj (G.fn x)).fn r) ⟨_, ⟨r, hr, rfl⟩, rfl⟩

private def ihomToTensor (P Q R : SupLat) (G : SupHom P (ihom Q R)) : SupHom (tensor P Q) R :=
  compSupHom (opOpTo R) (rightAdj (ihomToAdj G))

private lemma tensor_ihom_equiv (P Q R : SupLat) :
    Nonempty (SupHom (tensor P Q) R ≃ SupHom P (ihom Q R)) := by
  refine ⟨⟨tensorToIhomClean P Q R, ihomToTensor P Q R, ?_, ?_⟩⟩
  · intro F
    apply supHom_ext
    intro h
    have hadj : ihomToAdj (tensorToIhomClean P Q R F) = rightAdjUnop F := by
      apply supHom_ext
      intro r
      apply supHom_ext
      intro x
      simp only [ihomToAdj, tensorToIhomClean]
      rw [part1a_comp, part1a_comp]
      let g := compSupHom (evalAt x) (rightAdjUnop F)
      let r' : R.P := r
      have h1 : (rightAdj (opOpTo R)).fn r' = r' := rightAdj_opOpTo_fn R r'
      have h2 : (rightAdj (rightAdj g)).fn r' = g.fn r' := part1a_invol (opSupLat R) (opSupLat Q) g r'
      have h3 : (rightAdj (toOpOp Q)).fn (g.fn r') = g.fn r' := rightAdj_toOpOp_fn Q (g.fn r')
      exact (congrArg (fun u => (rightAdj (toOpOp Q)).fn ((rightAdj (rightAdj g)).fn u)) h1).trans
        ((congrArg (fun v => (rightAdj (toOpOp Q)).fn v) h2).trans h3)
    change (rightAdj (ihomToAdj (tensorToIhomClean P Q R F))).fn h = F.fn h
    rw [hadj]
    have h1 : rightAdj (rightAdjUnop F) =
        compSupHom (rightAdj (rightAdj F)) (rightAdj (opOpTo (ihom P (opSupLat Q)))) :=
      part1a_comp _ _ _ (opOpTo (ihom P (opSupLat Q))) (rightAdj F)
    rw [h1]
    let h' : (ihom P (opSupLat Q)).P := h
    have hEq : (rightAdj (opOpTo (ihom P (opSupLat Q)))).fn h' = h' :=
      rightAdj_opOpTo_fn (ihom P (opSupLat Q)) h'
    change (rightAdj (rightAdj F)).fn ((rightAdj (opOpTo (ihom P (opSupLat Q)))).fn h') = F.fn h'
    rw [hEq]
    exact part1a_invol (tensor P Q) R F h'
  · intro G
    apply supHom_ext
    intro x
    apply supHom_ext
    intro y
    simp only [tensorToIhomClean]
    have h1 : rightAdjUnop (ihomToTensor P Q R G) = ihomToAdj G := by
      apply supHom_ext
      intro r
      let r' : R.P := r
      change (rightAdj (compSupHom (opOpTo R) (rightAdj (ihomToAdj G)))).fn r' = (ihomToAdj G).fn r'
      rw [part1a_comp]
      have hR : (rightAdj (opOpTo R)).fn r' = r' := rightAdj_opOpTo_fn R r'
      change (rightAdj (rightAdj (ihomToAdj G))).fn ((rightAdj (opOpTo R)).fn r') = (ihomToAdj G).fn r'
      rw [hR]
      exact part1a_invol (opSupLat R) (ihom P (opSupLat Q)) (ihomToAdj G) r'
    rw [h1]
    have h2 : compSupHom (evalAt x) (ihomToAdj G) = rightAdj (G.fn x) := by
      apply supHom_ext
      intro r
      rfl
    rw [h2]
    exact part1a_invol Q R (G.fn x) y

/-! ### Part 2: Obstruction — `Set` is Not Self-Dual -/

private lemma not_setSelfDuality : ¬ Nonempty SetSelfDuality := by
  intro ⟨D⟩
  have hEmpty : D.F Unit → False := fun u =>
    Empty.elim (((D.homEquiv Unit Empty).symm (fun _ => u)) ())
  let f1 : Unit → Bool := fun _ => false
  let f2 : Unit → Bool := fun _ => true
  have hEq : D.homEquiv Unit Bool f1 = D.homEquiv Unit Bool f2 := by
    funext x
    exact False.elim (hEmpty (D.homEquiv Unit Bool f1 x))
  have hf : f1 = f2 := (D.homEquiv Unit Bool).injective hEq
  exact Bool.false_ne_true (congrFun hf ())

/-! ### Part 3: Concrete Non-Degenerate `SupLat` Witness (`Prop`) -/

private lemma part3 :
    ∃ (P : SupLat) (a b : P.P),
      a ≠ b ∧ P.le a b ∧ ¬ P.le b a ∧ (opSupLat P).le b a ∧ ¬ (opSupLat P).le a b :=
  ⟨propSupLat, False, True,
    fun h => Eq.mp h.symm trivial,
    fun h => False.elim h,
    fun h => h trivial,
    fun h => False.elim h,
    fun h => h trivial⟩

end OMA.P_mo_362436

theorem OMA.solution : type_of% @OMA.S_mo_362436.main :=
  ⟨OMA.P_mo_362436.part1a_id,
   OMA.P_mo_362436.part1a_comp,
   OMA.P_mo_362436.part1a_invol,
   OMA.P_mo_362436.part1b,
   OMA.P_mo_362436.tensor_ihom_equiv,
   OMA.P_mo_362436.not_setSelfDuality,
   OMA.P_mo_362436.part3⟩
