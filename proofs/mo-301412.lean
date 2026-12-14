import OMAStatements.S_mo_301412

namespace OMA.Mo301412

open OMA.S_mo_301412

universe u

variable {C : SiteCat.{u}} {J : GrothendieckTopology C}
variable {F G H : GroupSheaf J}
variable (P : TorsorOver G (terminalSheaf J))
variable (E : ShortExactGroupSheaves F G H)

private theorem separate {X : Sheaf J} {U : C.Obj} {S : Sieve C U}
    (hS : J.cov U S) {a b : X.sec U}
    (h : ∀ {V} (f : C.Hom V U), S.mem f → X.res f a = X.res f b) : a = b := by
  obtain ⟨c, _, hc⟩ := X.glue S hS (fun f _ => X.res f b)
    (fun f _ g => (X.res_comp g f b).symm)
  exact (hc a h).trans (hc b (fun _ _ => rfl)).symm

private def support (U : C.Obj) : Sieve C U where
  mem f := ∃ x, P.proj.map x = (terminalSheaf J).res f PUnit.unit
  down g := fun ⟨x, _⟩ => ⟨P.total.res g x, rfl⟩

private theorem support_cov (U : C.Obj) : J.cov U (support P U) :=
  P.locally_split (U := U) PUnit.unit

private theorem transitive {U : C.Obj} (x y : P.total.sec U) :
    ∃ g, P.act x g = y ∧ ∀ g', P.act x g' = y → g' = g :=
  P.simply_trans x y rfl

private noncomputable def diff {U : C.Obj} (x y : P.total.sec U) :
    G.toSheaf.sec U := (transitive P x y).choose

private theorem act_diff {U : C.Obj} (x y : P.total.sec U) :
    P.act x (diff P x y) = y := (transitive P x y).choose_spec.1

private theorem diff_unique {U : C.Obj} {x y : P.total.sec U} {g : G.toSheaf.sec U}
    (h : P.act x g = y) : diff P x y = g :=
  ((transitive P x y).choose_spec.2 g h).symm

private theorem diff_self {U : C.Obj} (x : P.total.sec U) :
    diff P x x = G.one U := diff_unique P (P.act_one x)

private theorem diff_act {U : C.Obj} (x : P.total.sec U) (g : G.toSheaf.sec U) :
    diff P x (P.act x g) = g := diff_unique P rfl

private theorem diff_mul {U : C.Obj} (x y z : P.total.sec U) :
    G.mul (diff P x y) (diff P y z) = diff P x z := by
  symm
  apply diff_unique P
  rw [← P.act_mul, act_diff, act_diff]

private theorem diff_res {U V : C.Obj} (f : C.Hom V U) (x y : P.total.sec U) :
    diff P (P.total.res f x) (P.total.res f y) = G.toSheaf.res f (diff P x y) := by
  apply diff_unique P
  rw [← P.act_res, act_diff]

private structure Coord (U : C.Obj) where
  val : ∀ {V : C.Obj}, C.Hom V U → P.total.sec V → H.toSheaf.sec V
  restr : ∀ {V W} (f : C.Hom V U) (g : C.Hom W V) (x : P.total.sec V),
    H.toSheaf.res g (val f x) = val (C.comp f g) (P.total.res g x)
  equiv : ∀ {V} (f : C.Hom V U) (x y : P.total.sec V),
    val f x = H.mul (E.π.map (diff P x y)) (val f y)

private theorem coord_ext {U : C.Obj} {a b : Coord P E U}
    (h : ∀ {V} (f : C.Hom V U) (x : P.total.sec V), a.val f x = b.val f x) :
    a = b := by
  cases a
  cases b
  congr
  funext V f x
  exact h f x

private def restrict {U V : C.Obj} (f : C.Hom V U) (a : Coord P E U) :
    Coord P E V where
  val g x := a.val (C.comp f g) x
  restr g k x := by rw [a.restr, C.comp_assoc]
  equiv g x y := a.equiv (C.comp f g) x y

private theorem coord_at {U : C.Obj} {a b : Coord P E U} (x : P.total.sec U)
    (h : a.val (C.id U) x = b.val (C.id U) x) : a = b := by
  apply coord_ext P E
  intro V f y
  have ha := a.restr (C.id U) f x
  have hb := b.restr (C.id U) f x
  rw [C.id_comp] at ha hb
  have hh := ha.symm.trans ((congrArg (H.toSheaf.res f) h).trans hb)
  rw [a.equiv f y (P.total.res f x), b.equiv f y (P.total.res f x), hh]

section Glue

variable {U : C.Obj} {S : Sieve C U} (hS : J.cov U S)
variable (s : ∀ {V : C.Obj} (f : C.Hom V U), S.mem f → Coord P E V)
variable (hs : ∀ {V W : C.Obj} (f : C.Hom V U) (hf : S.mem f) (g : C.Hom W V),
  restrict P E g (s f hf) = s (C.comp f g) (S.down g hf))

private theorem family_congr {V : C.Obj} {f g : C.Hom V U}
    (hf : S.mem f) (hg : S.mem g) (e : f = g) : s f hf = s g hg := by
  cases e
  rfl

include hs in
private theorem coord_match {V W : C.Obj} (f : C.Hom V U) (hf : S.mem f)
    (g : C.Hom W V) (x : P.total.sec W) :
    (s f hf).val g x = (s (C.comp f g) (S.down g hf)).val (C.id W) x := by
  have e := congrArg (fun a : Coord P E W => a.val (C.id W) x) (hs f hf g)
  change (s f hf).val (C.comp g (C.id W)) x = _ at e
  rwa [C.comp_id] at e

include hS hs in
private theorem glue_exists {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) :
    ∃ h : H.toSheaf.sec V, ∀ {W} (g : C.Hom W V) (hg : S.mem (C.comp f g)),
      H.toSheaf.res g h =
        (s (C.comp f g) hg).val (C.id W) (P.total.res g x) := by
  have compat : ∀ {W Z : C.Obj} (g : C.Hom W V) (hg : S.mem (C.comp f g))
      (k : C.Hom Z W),
      H.toSheaf.res k ((s (C.comp f g) hg).val (C.id W) (P.total.res g x)) =
        (s (C.comp f (C.comp g k)) ((C.comp_assoc f g k) ▸ S.down k hg)).val
          (C.id Z) (P.total.res (C.comp g k) x) := by
    intro W Z g hg k
    rw [(s (C.comp f g) hg).restr, C.id_comp, coord_match P E s hs (C.comp f g) hg k,
      P.total.res_comp]
    exact congrArg (fun a : Coord P E Z => a.val (C.id Z) (P.total.res k (P.total.res g x)))
      (family_congr P E s (S.down k hg) _ (C.comp_assoc f g k))
  obtain ⟨a, ha, _⟩ := H.toSheaf.glue (pullbackSieve C S f) (J.cov_pullback f hS)
      (fun g hg => (s (C.comp f g) hg).val (C.id _) (P.total.res g x)) compat
  exact ⟨a, ha⟩

private noncomputable def gluedVal {V : C.Obj} (f : C.Hom V U) (x : P.total.sec V) :
    H.toSheaf.sec V := (glue_exists P E hS s hs f x).choose

private theorem gluedVal_res {V W : C.Obj} (f : C.Hom V U) (x : P.total.sec V)
    (g : C.Hom W V) (hg : S.mem (C.comp f g)) :
    H.toSheaf.res g (gluedVal P E hS s hs f x) =
      (s (C.comp f g) hg).val (C.id W) (P.total.res g x) :=
  (glue_exists P E hS s hs f x).choose_spec g hg

private noncomputable def glued : Coord P E U where
  val := gluedVal P E hS s hs
  restr f g x := by
    apply separate (J.cov_pullback (C.comp f g) hS)
    intro W k hk
    change S.mem (C.comp (C.comp f g) k) at hk
    rw [← H.toSheaf.res_comp, gluedVal_res P E hS s hs f x (C.comp g k)
      ((C.comp_assoc f g k) ▸ hk), gluedVal_res P E hS s hs _ _ k hk]
    rw [P.total.res_comp]
    exact congrArg (fun a : Coord P E W => a.val (C.id W) (P.total.res k (P.total.res g x)))
      (family_congr P E s hk _ (C.comp_assoc f g k)).symm
  equiv f x y := by
    apply separate (J.cov_pullback f hS)
    intro W g hg
    change S.mem (C.comp f g) at hg
    rw [H.res_mul, ← E.π.nat, ← diff_res, gluedVal_res P E hS s hs f x g hg,
      gluedVal_res P E hS s hs f y g hg]
    exact (s (C.comp f g) hg).equiv _ _ _

private theorem restrict_glued {V : C.Obj} (f : C.Hom V U) (hf : S.mem f) :
    restrict P E f (glued P E hS s hs) = s f hf := by
  apply coord_ext P E
  intro W g x
  change gluedVal P E hS s hs (C.comp f g) x = _
  have e := gluedVal_res P E hS s hs (C.comp f g) x (C.id W)
    (by rw [C.comp_id]; exact S.down g hf)
  rw [H.toSheaf.res_id, P.total.res_id] at e
  rw [e, coord_match P E s hs f hf g]
  exact congrArg (fun a : Coord P E W => a.val (C.id W) x)
    (family_congr P E s _ _ (C.comp_id (C.comp f g)))

end Glue

private noncomputable def quotientSheaf : Sheaf J where
  sec := Coord P E
  res := restrict P E
  res_id a := by
    apply coord_ext P E
    intro V f x
    change a.val (C.comp (C.id _) f) x = _
    rw [C.id_comp]
  res_comp g f a := by
    apply coord_ext P E
    intro V k x
    change a.val (C.comp (C.comp f g) k) x = a.val (C.comp f (C.comp g k)) x
    rw [C.comp_assoc]
  glue S hS s hs := by
    refine ⟨glued P E hS s hs, restrict_glued P E hS s hs, ?_⟩
    intro a ha
    apply coord_ext P E
    intro V f x
    apply separate (J.cov_pullback f hS)
    intro W g hg
    change S.mem (C.comp f g) at hg
    rw [a.restr]
    change _ = H.toSheaf.res g (gluedVal P E hS s hs f x)
    rw [gluedVal_res P E hS s hs f x g hg]
    have eq := congrArg (fun b : Coord P E W => b.val (C.id W) (P.total.res g x))
      (ha (C.comp f g) hg)
    change a.val (C.comp (C.comp f g) (C.id W)) (P.total.res g x) = _ at eq
    rwa [C.comp_id] at eq

private def coordAct {U : C.Obj} (a : Coord P E U) (h : H.toSheaf.sec U) :
    Coord P E U where
  val f x := H.mul (a.val f x) (H.toSheaf.res f h)
  restr f g x := by rw [H.res_mul, a.restr, H.toSheaf.res_comp]
  equiv f x y := by rw [a.equiv f x y, H.mul_assoc]

private theorem left_cancel {U : C.Obj} {a b c : H.toSheaf.sec U}
    (h : H.mul a b = H.mul a c) : b = c := by
  have e := congrArg (H.mul (H.inv a)) h
  simpa only [← H.mul_assoc, H.inv_mul, H.one_mul] using e

private def multiplier {U V : C.Obj} (a b : Coord P E U)
    (f : C.Hom V U) (x : P.total.sec V) : H.toSheaf.sec V :=
  H.mul (H.inv (a.val f x)) (b.val f x)

private theorem mul_multiplier {U V : C.Obj} (a b : Coord P E U)
    (f : C.Hom V U) (x : P.total.sec V) :
    H.mul (a.val f x) (multiplier P E a b f x) = b.val f x := by
  rw [multiplier, ← H.mul_assoc, H.mul_inv, H.one_mul]

private theorem multiplier_eq {U V : C.Obj} (a b : Coord P E U)
    (f : C.Hom V U) (x y : P.total.sec V) :
    multiplier P E a b f x = multiplier P E a b f y := by
  apply left_cancel (a := a.val f x)
  rw [mul_multiplier, a.equiv f x y, H.mul_assoc, mul_multiplier, ← b.equiv]

private theorem multiplier_res {U V W : C.Obj} (a b : Coord P E U)
    (f : C.Hom V U) (g : C.Hom W V) (x : P.total.sec V) :
    H.toSheaf.res g (multiplier P E a b f x) =
      multiplier P E a b (C.comp f g) (P.total.res g x) := by
  rw [multiplier, multiplier, H.res_mul, H.res_inv, a.restr, b.restr]

private noncomputable def point {U V : C.Obj} {f : C.Hom V U}
    (hf : (support P U).mem f) : P.total.sec V :=
  Classical.choice (by obtain ⟨x, _⟩ := hf; exact ⟨x⟩)

private theorem coord_trans {U : C.Obj} (a b : Coord P E U) :
    ∃ h, coordAct P E a h = b ∧ ∀ h', coordAct P E a h' = b → h' = h := by
  classical
  obtain ⟨h, hh, _⟩ := H.toSheaf.glue (support P U) (support_cov P U)
    (fun f hf => multiplier P E a b f (point P hf)) (by
      intro V W f hf g
      rw [multiplier_res]
      exact multiplier_eq P E a b _ _ _)
  have he : ∀ {V} (f : C.Hom V U) (x : P.total.sec V),
      H.toSheaf.res f h = multiplier P E a b f x := by
    intro V f x
    exact (hh f ⟨x, rfl⟩).trans (multiplier_eq P E a b f _ x)
  refine ⟨h, coord_ext P E (fun f x => ?_), ?_⟩
  · change H.mul (a.val f x) (H.toSheaf.res f h) = b.val f x
    rw [he, mul_multiplier]
  · intro h' hEq
    apply separate (support_cov P U)
    intro V f hf
    let x := point P hf
    apply left_cancel (a := a.val f x)
    exact (congrArg (fun q : Coord P E U => q.val f x) hEq).trans
      (by rw [he, mul_multiplier])

private theorem sieve_ext {U : C.Obj} {A B : Sieve C U}
    (h : ∀ {V} (f : C.Hom V U), A.mem f ↔ B.mem f) : A = B := by
  cases A
  cases B
  congr
  funext V f
  exact propext (h f)

private theorem cover_up {U : C.Obj} {A B : Sieve C U} (hA : J.cov U A)
    (h : ∀ {V} (f : C.Hom V U), A.mem f → B.mem f) : J.cov U B := by
  apply J.cov_trans hA
  intro V f hf
  have e : pullbackSieve C B f = topSieve C V := by
    apply sieve_ext
    intro W g
    exact ⟨fun _ => trivial, fun _ => B.down g (h f hf)⟩
  rw [e]
  exact J.cov_top V

private noncomputable def project {U : C.Obj} (x : P.total.sec U) : Coord P E U where
  val f y := E.π.map (diff P y (P.total.res f x))
  restr f g y := by rw [← E.π.nat, ← diff_res, P.total.res_comp]
  equiv f y z := by rw [← E.π.map_mul, diff_mul]

private theorem project_eval {U : C.Obj} (x y : P.total.sec U) :
    (project P E x).val (C.id U) y = E.π.map (diff P y x) := by
  change E.π.map (diff P y (P.total.res (C.id U) x)) = _
  rw [P.total.res_id]

private theorem project_iff {U : C.Obj} (x y : P.total.sec U) :
    project P E x = project P E y ↔ E.π.map (diff P x y) = H.one U := by
  constructor
  · intro h
    have e := congrArg (fun a : Coord P E U => a.val (C.id U) x) h
    rw [project_eval, project_eval, diff_self, E.π.map_one] at e
    exact e.symm
  · intro h
    apply coord_at P E x
    rw [project_eval, project_eval, diff_self, E.π.map_one, h]

private theorem project_nat {U V : C.Obj} (f : C.Hom V U) (x : P.total.sec U) :
    project P E (P.total.res f x) = restrict P E f (project P E x) := by
  apply coord_ext P E
  intro W g y
  change E.π.map (diff P y (P.total.res g (P.total.res f x))) =
    E.π.map (diff P y (P.total.res (C.comp f g) x))
  rw [P.total.res_comp]

private noncomputable def quotientTorsor : TorsorOver H (terminalSheaf J) where
  total := quotientSheaf P E
  proj := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  act := coordAct P E
  act_one a := by
    apply coord_ext P E
    intro V f x
    change H.mul (a.val f x) (H.toSheaf.res f (H.one _)) = _
    rw [H.res_one, H.mul_one]
  act_mul a h k := by
    apply coord_ext P E
    intro V f x
    change H.mul (H.mul (a.val f x) (H.toSheaf.res f h)) (H.toSheaf.res f k) =
      H.mul (a.val f x) (H.toSheaf.res f (H.mul h k))
    rw [H.res_mul, H.mul_assoc]
  act_res f a h := by
    apply coord_ext P E
    intro V g x
    change H.mul (a.val (C.comp f g) x) (H.toSheaf.res (C.comp f g) h) =
      H.mul (a.val (C.comp f g) x) (H.toSheaf.res g (H.toSheaf.res f h))
    rw [H.toSheaf.res_comp]
  proj_act _ _ := rfl
  simply_trans a b _ := coord_trans P E a b
  locally_split z := by
    cases z
    apply J.cov_trans (support_cov P _)
    intro V f hf
    obtain ⟨x, _⟩ := hf
    apply cover_up (J.cov_top V)
    intro W g _
    exact ⟨project P E (P.total.res g x), rfl⟩

private noncomputable def fiberTorsor : TorsorOver F (quotientTorsor P E).total where
  total := P.total
  proj := ⟨project P E, project_nat P E⟩
  act x a := P.act x (E.ι.map a)
  act_one x := by rw [E.ι.map_one, P.act_one]
  act_mul x a b := by rw [E.ι.map_mul, P.act_mul]
  act_res f x a := by rw [P.act_res, E.ι.nat]
  proj_act x a := by
    change project P E (P.act x (E.ι.map a)) = project P E x
    symm
    apply (project_iff P E _ _).mpr
    rw [diff_act]
    exact (E.exact _).mpr ⟨a, rfl⟩
  simply_trans x y h := by
    have e := (project_iff P E x y).mp h
    obtain ⟨a, ha⟩ := (E.exact (diff P x y)).mp e
    refine ⟨a, ?_, ?_⟩
    · change P.act x (E.ι.map a) = y
      rw [ha, act_diff]
    · intro b hb
      apply E.ι_inj
      exact (diff_unique P hb).symm.trans ha.symm
  locally_split q := by
    apply J.cov_trans (support_cov P _)
    intro V f hf
    obtain ⟨x, _⟩ := hf
    change Coord P E _ at q
    apply cover_up (E.π_epi (q.val f x))
    intro W g hg
    obtain ⟨k, hk⟩ := hg
    refine ⟨P.act (P.total.res g x) k, ?_⟩
    change project P E (P.act (P.total.res g x) k) = restrict P E (C.comp f g) q
    apply coord_at P E (P.total.res g x)
    rw [project_eval, diff_act, hk, q.restr]
    change _ = q.val (C.comp (C.comp f g) (C.id W)) _
    rw [C.comp_id]

end OMA.Mo301412

theorem OMA.solution : type_of% @OMA.S_mo_301412.main := by
  intro C J F G H E hH hF P
  let Q := OMA.Mo301412.quotientTorsor P E
  obtain ⟨T, ⟨r⟩⟩ := hH Q
  exact hF Q T r (OMA.Mo301412.fiberTorsor P E)
