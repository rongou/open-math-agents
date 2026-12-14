import OMAStatements.S_mo_503410

namespace OMA.P_mo_503410

open OMA.S_mo_503410

/-! ### Section 1: Basic `Path`, `HEq`, `cast`, and `Homotopic` lemmas -/

private def castEnd {X : Complex1} {u v₁ v₂ : X.V} (h : v₁ = v₂) (p : Path X u v₁) :
    Path X u v₂ :=
  Eq.ndrec (motive := fun x => Path X u x) p h

private def castStart {X : Complex1} {u₁ u₂ v : X.V} (h : u₁ = u₂) (p : Path X u₁ v) :
    Path X u₂ v :=
  Eq.ndrec (motive := fun x => Path X x v) p h

private def castLoop {X : Complex1} {u v : X.V} (h : u = v) (p : Path X u u) :
    Path X v v :=
  Eq.ndrec (motive := fun x => Path X x x) p h

private lemma heq_castEnd {X : Complex1} {u v₁ v₂ : X.V} (h : v₁ = v₂) (p : Path X u v₁) :
    HEq (castEnd h p) p := by
  cases h; rfl

private lemma heq_castStart {X : Complex1} {u₁ u₂ v : X.V} (h : u₁ = u₂) (p : Path X u₁ v) :
    HEq (castStart h p) p := by
  cases h; rfl

private lemma heq_castLoop {X : Complex1} {u v : X.V} (h : u = v) (p : Path X u u) :
    HEq (castLoop h p) p := by
  cases h; rfl

private lemma heq_ndrec_start {X : Complex1} {u₁ u₂ v : X.V} (h : u₁ = u₂) (p : Path X u₁ v) :
    HEq (Eq.ndrec (motive := fun x => Path X x v) p h) p := by
  cases h; rfl

private lemma castEnd_castEnd {X : Complex1} {u v₁ v₂ v₃ : X.V}
    (h₁ : v₁ = v₂) (h₂ : v₂ = v₃) (p : Path X u v₁) :
    castEnd h₂ (castEnd h₁ p) = castEnd (h₁.trans h₂) p := by
  cases h₁; cases h₂; rfl

private lemma castEnd_symm_cancel {X : Complex1} {u v₁ v₂ : X.V}
    (h : v₁ = v₂) (p : Path X u v₂) :
    castEnd h (castEnd h.symm p) = p := by
  cases h; rfl

private lemma heq_nil {X : Complex1} {a b : X.V} (h : a = b) :
    HEq (Path.nil (X := X) a) (Path.nil (X := X) b) := by
  subst h; rfl

private lemma act_mul_smul {H α : Type} [Group H] (act : MulAction H α) (h₁ h₂ : H) (x : α) :
    act.smul (h₁ * h₂) x = act.smul h₁ (act.smul h₂ x) :=
  act.mul_smul h₁ h₂ x

private lemma act_one_smul {H α : Type} [Group H] (act : MulAction H α) (x : α) :
    act.smul 1 x = x :=
  act.one_smul x

private lemma heq_append {X : Complex1} {u₁ u₂ v₁ v₂ w₁ w₂ : X.V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
    {p₁ : Path X u₁ v₁} {p₂ : Path X u₂ v₂}
    {q₁ : Path X v₁ w₁} {q₂ : Path X v₂ w₂}
    (hp : HEq p₁ p₂) (hq : HEq q₁ q₂) :
    HEq (p₁.append q₁) (p₂.append q₂) := by
  subst hu; subst hv; subst hw
  cases eq_of_heq hp; cases eq_of_heq hq; rfl

private lemma heq_rev {X : Complex1} {u₁ u₂ v₁ v₂ : X.V}
    (hu : u₁ = u₂) (hv : v₁ = v₂)
    {p₁ : Path X u₁ v₁} {p₂ : Path X u₂ v₂}
    (hp : HEq p₁ p₂) :
    HEq p₁.rev p₂.rev := by
  subst hu; subst hv; cases eq_of_heq hp; rfl

private lemma homotopic_of_heq {X : Complex2} {u v : X.V}
    {p q : Path X.toComplex1 u v} (h : HEq p q) :
    Homotopic X p q := by
  cases eq_of_heq h; exact .refl _

private lemma homotopic_castEnd {X : Complex2} {u v₁ v₂ : X.V} (h : v₁ = v₂)
    {p q : Path X.toComplex1 u v₁} (hpq : Homotopic X p q) :
    Homotopic X (castEnd h p) (castEnd h q) := by
  cases h; exact hpq

private lemma homotopic_castEnd_trans {X : Complex2} {u v₁ v₂ v₃ : X.V}
    {h₁ : v₁ = v₂} {h₂ : v₂ = v₃} {h₃ : v₁ = v₃}
    {p : Path X.toComplex1 u v₁} {q : Path X.toComplex1 u v₂}
    (hpq : Homotopic X (castEnd h₁ p) q) :
    Homotopic X (castEnd h₃ p) (castEnd h₂ q) := by
  cases h₁; cases h₂; exact hpq

private lemma homotopic_castEnd_symm {X : Complex2} {u v₁ v₂ : X.V}
    {h₁ : v₁ = v₂} {h₂ : v₂ = v₁}
    {p : Path X.toComplex1 u v₁} {q : Path X.toComplex1 u v₂}
    (hpq : Homotopic X (castEnd h₁ p) q) :
    Homotopic X (castEnd h₂ q) p := by
  cases h₁; exact .symm hpq

private lemma homotopic_castLoop {X : Complex2} {u v : X.V} (h : u = v)
    {p : Path X.toComplex1 u u} (hp : Homotopic X p (.nil u)) :
    Homotopic X (castLoop h p) (.nil v) := by
  cases h; exact hp

private lemma path_append_nil {X : Complex1} {u v : X.V} (p : Path X u v) :
    p.append (.nil v) = p := by
  induction p with
  | nil _ => rfl
  | cons e dir h p ih => simp only [Path.append, ih]

private lemma path_append_assoc {X : Complex1} {u v w z : X.V}
    (p : Path X u v) (q : Path X v w) (r : Path X w z) :
    (p.append q).append r = p.append (q.append r) := by
  induction p with
  | nil _ => rfl
  | cons e dir h p ih => simp only [Path.append, ih]

private lemma path_rev_append {X : Complex1} {u v w : X.V}
    (p : Path X u v) (q : Path X v w) :
    (p.append q).rev = q.rev.append p.rev := by
  induction p with
  | nil _ => simp only [Path.append, Path.rev, path_append_nil]
  | cons e dir h p ih =>
    cases dir <;> simp only [Path.append, Path.rev, ih, path_append_assoc]

private lemma path_rev_single_true {X : Complex1} (e : X.E) :
    (Path.single e true).rev = Path.single e false := rfl

private lemma path_rev_single_false {X : Complex1} (e : X.E) :
    (Path.single e false).rev = Path.single e true := rfl

private lemma path_rev_rev {X : Complex1} {u v : X.V} (p : Path X u v) :
    p.rev.rev = p := by
  induction p with
  | nil _ => rfl
  | cons e dir h p ih =>
    cases dir with
    | true =>
      subst h
      simp only [Path.rev, path_rev_append, ih, path_rev_single_false]
      rfl
    | false =>
      subst h
      simp only [Path.rev, path_rev_append, ih, path_rev_single_true]
      rfl

private lemma homotopic_append_rev_self {X : Complex2} {u v : X.V} (p : Path X.toComplex1 u v) :
    Homotopic X (p.append p.rev) (.nil u) := by
  induction p with
  | nil _ => exact .refl _
  | cons e dir h p ih =>
    cases dir with
    | true =>
      subst h
      change Homotopic X (((Path.single e true).append p).append (p.rev.append (Path.single e false))) _
      rw [path_append_assoc, ← path_append_assoc p p.rev]
      have h1 : Homotopic X ((Path.single e true).append ((p.append p.rev).append (Path.single e false)))
          ((Path.single e true).append ((Path.nil _).append (Path.single e false))) :=
        .congr (.refl _) (.congr ih (.refl _))
      exact .trans h1 (Homotopic.backtrack true)
    | false =>
      subst h
      change Homotopic X (((Path.single e false).append p).append (p.rev.append (Path.single e true))) _
      rw [path_append_assoc, ← path_append_assoc p p.rev]
      have h1 : Homotopic X ((Path.single e false).append ((p.append p.rev).append (Path.single e true)))
          ((Path.single e false).append ((Path.nil _).append (Path.single e true))) :=
        .congr (.refl _) (.congr ih (.refl _))
      exact .trans h1 (Homotopic.backtrack false)

private lemma homotopic_rev_append_self {X : Complex2} {u v : X.V} (p : Path X.toComplex1 u v) :
    Homotopic X (p.rev.append p) (.nil v) := by
  have h := homotopic_append_rev_self (X := X) p.rev
  rwa [path_rev_rev] at h

private lemma homotopic_rev {X : Complex2} {u v : X.V} {p q : Path X.toComplex1 u v}
    (h : Homotopic X p q) : Homotopic X p.rev q.rev := by
  have h1 : Homotopic X p.rev (p.rev.append (q.append q.rev)) := by
    have h0 : Homotopic X (p.rev.append (.nil u)) (p.rev.append (q.append q.rev)) :=
      .congr (.refl _) (.symm (homotopic_append_rev_self q))
    rwa [path_append_nil] at h0
  have h2 : Homotopic X (p.rev.append (q.append q.rev)) (p.rev.append (p.append q.rev)) :=
    .congr (.refl _) (.congr (.symm h) (.refl _))
  have h3 : Homotopic X (p.rev.append (p.append q.rev)) q.rev := by
    rw [← path_append_assoc]
    exact .congr (homotopic_rev_append_self p) (.refl _)
  exact .trans h1 (.trans h2 h3)

private lemma homotopic_conjugate_nil {X : Complex2} {u v : X.V}
    (q : Path X.toComplex1 u v) {p : Path X.toComplex1 v v}
    (hp : Homotopic X p (.nil v)) :
    Homotopic X (q.append (p.append q.rev)) (.nil u) := by
  have h1 : Homotopic X (q.append (p.append q.rev)) (q.append ((Path.nil v).append q.rev)) :=
    .congr (.refl _) (.congr hp (.refl _))
  exact .trans h1 (homotopic_append_rev_self q)

/-! ### Section 2: `HComplex2.mapPath` and `HEquivMap1.mapPath` properties -/

private lemma ndrec_append {X : Complex1} {u₁ u₂ v w : X.V} (h : u₁ = u₂)
    (p : Path X u₁ v) (q : Path X v w) :
    (Eq.ndrec (motive := fun x => Path X x v) p h).append q =
      Eq.ndrec (motive := fun x => Path X x w) (p.append q) h := by
  cases h; rfl

private lemma mapPath_append {H : Type} [Group H] (X : HComplex2 H) (h : H)
    {u v w : X.V} (p : Path X.toComplex1 u v) (q : Path X.toComplex1 v w) :
    X.mapPath h (p.append q) = (X.mapPath h p).append (X.mapPath h q) := by
  induction p with
  | nil _ => rfl
  | cons e dir hs p ih =>
    cases dir with
    | true =>
      simp only [Path.append, HComplex2.mapPath]
      congr 1
      rw [ndrec_append, ih]
    | false =>
      simp only [Path.append, HComplex2.mapPath]
      congr 1
      rw [ndrec_append, ih]

private lemma heq_cons {X : Complex1} {u₁ u₂ w₁ w₂ : X.V} {e₁ e₂ : X.E} {dir : Bool}
    (he : e₁ = e₂) (hu : u₁ = u₂) (hw : w₁ = w₂)
    (h₁ : stepSrc X e₁ dir = u₁) (h₂ : stepSrc X e₂ dir = u₂)
    {p₁ : Path X (stepTgt X e₁ dir) w₁} {p₂ : Path X (stepTgt X e₂ dir) w₂}
    (hp : HEq p₁ p₂) :
    HEq (Path.cons e₁ dir h₁ p₁) (Path.cons e₂ dir h₂ p₂) := by
  subst he; subst hu; subst hw; cases eq_of_heq hp; rfl

private lemma mapPath_single {H : Type} [Group H] (X : HComplex2 H) (h : H)
    (e : X.E) (dir : Bool) :
    HEq (X.mapPath h (Path.single e dir)) (Path.single (X.actE.smul h e) dir) := by
  cases dir with
  | true =>
    simp only [Path.single, HComplex2.mapPath]
    refine heq_cons rfl (X.src_smul h e).symm (X.tgt_smul h e).symm _ _ ?_
    exact (heq_ndrec_start (X.tgt_smul h e).symm
      (Path.nil (X := X.toComplex1) (X.actV.smul h (X.tgt e)))).trans
      (heq_nil (X.tgt_smul h e).symm)
  | false =>
    simp only [Path.single, HComplex2.mapPath]
    refine heq_cons rfl (X.tgt_smul h e).symm (X.src_smul h e).symm _ _ ?_
    exact (heq_ndrec_start (X.src_smul h e).symm
      (Path.nil (X := X.toComplex1) (X.actV.smul h (X.src e)))).trans
      (heq_nil (X.src_smul h e).symm)

private lemma mapPath_rev {H : Type} [Group H] (X : HComplex2 H) (h : H)
    {u v : X.V} (p : Path X.toComplex1 u v) :
    X.mapPath h p.rev = (X.mapPath h p).rev := by
  induction p with
  | nil _ => rfl
  | cons e dir hs p ih =>
    cases dir with
    | true =>
      subst hs
      have h1 : X.mapPath h (Path.cons e true rfl p).rev =
          (X.mapPath h p.rev).append (X.mapPath h (Path.single e false)) := by
        simp only [Path.rev, mapPath_append]
      have h2 : (X.mapPath h (Path.cons e true rfl p)).rev =
          (X.mapPath h p).rev.append (X.mapPath h (Path.single e true)).rev := by
        have hsp : X.mapPath h (Path.cons e true rfl p) =
            (X.mapPath h (Path.single e true)).append (X.mapPath h p) := by
          rw [← mapPath_append]; rfl
        rw [hsp, path_rev_append]
      rw [h1, h2, ih]
      congr 1
      apply eq_of_heq
      refine (mapPath_single X h e false).trans ?_
      exact (heq_rev (X.src_smul h e) (X.tgt_smul h e) (mapPath_single X h e true).symm)
    | false =>
      subst hs
      have h1 : X.mapPath h (Path.cons e false rfl p).rev =
          (X.mapPath h p.rev).append (X.mapPath h (Path.single e true)) := by
        simp only [Path.rev, mapPath_append]
      have h2 : (X.mapPath h (Path.cons e false rfl p)).rev =
          (X.mapPath h p).rev.append (X.mapPath h (Path.single e false)).rev := by
        have hsp : X.mapPath h (Path.cons e false rfl p) =
            (X.mapPath h (Path.single e false)).append (X.mapPath h p) := by
          rw [← mapPath_append]; rfl
        rw [hsp, path_rev_append]
      rw [h1, h2, ih]
      congr 1
      apply eq_of_heq
      refine (mapPath_single X h e true).trans ?_
      exact (heq_rev (X.tgt_smul h e) (X.src_smul h e) (mapPath_single X h e false).symm)

private lemma mapPath_heq {H : Type} [Group H] (X : HComplex2 H) (h : H)
    {u₁ u₂ v₁ v₂ : X.V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {p₁ : Path X.toComplex1 u₁ v₁} {p₂ : Path X.toComplex1 u₂ v₂}
    (hp : HEq p₁ p₂) :
    HEq (X.mapPath h p₁) (X.mapPath h p₂) := by
  subst hu; subst hv; cases eq_of_heq hp; rfl

private lemma mapPath_mul {H : Type} [Group H] (X : HComplex2 H) (h₁ h₂ : H)
    {u v : X.V} (p : Path X.toComplex1 u v) :
    HEq (X.mapPath (h₁ * h₂) p) (X.mapPath h₁ (X.mapPath h₂ p)) := by
  induction p with
  | nil w =>
    simp only [HComplex2.mapPath]
    exact heq_nil (act_mul_smul X.actV h₁ h₂ w)
  | cons e dir hs p ih =>
    cases dir with
    | true =>
      subst hs
      have h1 : X.mapPath (h₁ * h₂) (.cons e true rfl p) =
          (X.mapPath (h₁ * h₂) (Path.single e true)).append (X.mapPath (h₁ * h₂) p) := by
        rw [← mapPath_append]; rfl
      have h2 : X.mapPath h₁ (X.mapPath h₂ (.cons e true rfl p)) =
          (X.mapPath h₁ (X.mapPath h₂ (Path.single e true))).append (X.mapPath h₁ (X.mapPath h₂ p)) := by
        rw [← mapPath_append, ← mapPath_append]; rfl
      rw [h1, h2]
      have hsing : HEq (X.mapPath (h₁ * h₂) (Path.single e true))
          (X.mapPath h₁ (X.mapPath h₂ (Path.single e true))) := by
        refine (mapPath_single X (h₁ * h₂) e true).trans ?_
        have hmid : HEq (Path.single (X := X.toComplex1) (X.actE.smul (h₁ * h₂) e) true)
            (Path.single (X := X.toComplex1) (X.actE.smul h₁ (X.actE.smul h₂ e)) true) := by
          rw [act_mul_smul]
        refine hmid.trans ?_
        refine (mapPath_single X h₁ (X.actE.smul h₂ e) true).symm.trans ?_
        exact mapPath_heq X h₁ (X.src_smul h₂ e) (X.tgt_smul h₂ e) (mapPath_single X h₂ e true).symm
      exact heq_append (act_mul_smul X.actV h₁ h₂ (X.src e)) (act_mul_smul X.actV h₁ h₂ (X.tgt e))
        (act_mul_smul X.actV h₁ h₂ _) hsing ih
    | false =>
      subst hs
      have h1 : X.mapPath (h₁ * h₂) (.cons e false rfl p) =
          (X.mapPath (h₁ * h₂) (Path.single e false)).append (X.mapPath (h₁ * h₂) p) := by
        rw [← mapPath_append]; rfl
      have h2 : X.mapPath h₁ (X.mapPath h₂ (.cons e false rfl p)) =
          (X.mapPath h₁ (X.mapPath h₂ (Path.single e false))).append (X.mapPath h₁ (X.mapPath h₂ p)) := by
        rw [← mapPath_append, ← mapPath_append]; rfl
      rw [h1, h2]
      have hsing : HEq (X.mapPath (h₁ * h₂) (Path.single e false))
          (X.mapPath h₁ (X.mapPath h₂ (Path.single e false))) := by
        refine (mapPath_single X (h₁ * h₂) e false).trans ?_
        have hmid : HEq (Path.single (X := X.toComplex1) (X.actE.smul (h₁ * h₂) e) false)
            (Path.single (X := X.toComplex1) (X.actE.smul h₁ (X.actE.smul h₂ e)) false) := by
          rw [act_mul_smul]
        refine hmid.trans ?_
        refine (mapPath_single X h₁ (X.actE.smul h₂ e) false).symm.trans ?_
        exact mapPath_heq X h₁ (X.tgt_smul h₂ e) (X.src_smul h₂ e) (mapPath_single X h₂ e false).symm
      exact heq_append (act_mul_smul X.actV h₁ h₂ (X.tgt e)) (act_mul_smul X.actV h₁ h₂ (X.src e))
        (act_mul_smul X.actV h₁ h₂ _) hsing ih

private lemma hequiv_mapPath_append {H : Type} [Group H] {X Y : HComplex2 H}
    (f : HEquivMap1 X Y) {u v w : X.V} (p : Path X.toComplex1 u v) (q : Path X.toComplex1 v w) :
    f.mapPath (p.append q) = (f.mapPath p).append (f.mapPath q) := by
  induction p with
  | nil _ => rfl
  | cons e dir hs p ih =>
    cases dir with
    | true =>
      subst hs; simp only [Path.append, HEquivMap1.mapPath, ih, path_append_assoc]
    | false =>
      subst hs; simp only [Path.append, HEquivMap1.mapPath, ih, path_append_assoc]

private lemma hequiv_mapPath_rev {H : Type} [Group H] {X Y : HComplex2 H}
    (f : HEquivMap1 X Y) {u v : X.V} (p : Path X.toComplex1 u v) :
    f.mapPath p.rev = (f.mapPath p).rev := by
  induction p with
  | nil _ => rfl
  | cons e dir hs p ih =>
    cases dir with
    | true =>
      subst hs
      simp only [Path.rev, hequiv_mapPath_append, ih, HEquivMap1.mapPath, Path.single,
        path_append_nil, path_rev_append]
    | false =>
      subst hs
      simp only [Path.rev, hequiv_mapPath_append, ih, HEquivMap1.mapPath, Path.single,
        path_append_nil, path_rev_append, path_rev_rev]

private lemma hequiv_mapPath_heq {H : Type} [Group H] {X Y : HComplex2 H}
    (f : HEquivMap1 X Y) {u₁ u₂ v₁ v₂ : X.V} (hu : u₁ = u₂) (hv : v₁ = v₂)
    {p₁ : Path X.toComplex1 u₁ v₁} {p₂ : Path X.toComplex1 u₂ v₂}
    (hp : HEq p₁ p₂) :
    HEq (f.mapPath p₁) (f.mapPath p₂) := by
  subst hu; subst hv; cases eq_of_heq hp; rfl

private lemma hequiv_mapPath_smul {H : Type} [Group H] {X Y : HComplex2 H}
    (f : HEquivMap1 X Y) (h : H) {u v : X.V} (p : Path X.toComplex1 u v) :
    HEq (f.mapPath (X.mapPath h p)) (Y.mapPath h (f.mapPath p)) := by
  induction p with
  | nil w =>
    simp only [HComplex2.mapPath, HEquivMap1.mapPath]
    exact heq_nil (f.onV_smul h w)
  | cons e dir hs p ih =>
    cases dir with
    | true =>
      subst hs
      have h1 : f.mapPath (X.mapPath h (.cons e true rfl p)) =
          (f.mapPath (X.mapPath h (Path.single e true))).append (f.mapPath (X.mapPath h p)) := by
        rw [← hequiv_mapPath_append, ← mapPath_append]; rfl
      have h2 : Y.mapPath h (f.mapPath (.cons e true rfl p)) =
          (Y.mapPath h (f.onE e)).append (Y.mapPath h (f.mapPath p)) := by
        simp only [HEquivMap1.mapPath, mapPath_append]
      rw [h1, h2]
      have hsing : HEq (f.mapPath (X.mapPath h (Path.single e true))) (Y.mapPath h (f.onE e)) := by
        refine (hequiv_mapPath_heq f (X.src_smul h e).symm (X.tgt_smul h e).symm
          (mapPath_single X h e true)).trans ?_
        have hf : f.mapPath (Path.single (X.actE.smul h e) true) = f.onE (X.actE.smul h e) := by
          simp [Path.single, HEquivMap1.mapPath, path_append_nil]
        rw [hf]
        exact f.onE_smul h e
      exact heq_append (f.onV_smul h (X.src e)) (f.onV_smul h (X.tgt e))
        (f.onV_smul h _) hsing ih
    | false =>
      subst hs
      have h1 : f.mapPath (X.mapPath h (.cons e false rfl p)) =
          (f.mapPath (X.mapPath h (Path.single e false))).append (f.mapPath (X.mapPath h p)) := by
        rw [← hequiv_mapPath_append, ← mapPath_append]; rfl
      have h2 : Y.mapPath h (f.mapPath (.cons e false rfl p)) =
          (Y.mapPath h (f.onE e).rev).append (Y.mapPath h (f.mapPath p)) := by
        simp only [HEquivMap1.mapPath, mapPath_append]
      rw [h1, h2]
      have hsing : HEq (f.mapPath (X.mapPath h (Path.single e false))) (Y.mapPath h (f.onE e).rev) := by
        refine (hequiv_mapPath_heq f (X.tgt_smul h e).symm (X.src_smul h e).symm
          (mapPath_single X h e false)).trans ?_
        have hf : f.mapPath (Path.single (X.actE.smul h e) false) = (f.onE (X.actE.smul h e)).rev := by
          simp [Path.single, HEquivMap1.mapPath, path_append_nil]
        rw [hf, mapPath_rev]
        have hs' : f.onV (X.src (X.actE.smul h e)) = Y.actV.smul h (f.onV (X.src e)) := by
          rw [X.src_smul, f.onV_smul]
        have ht' : f.onV (X.tgt (X.actE.smul h e)) = Y.actV.smul h (f.onV (X.tgt e)) := by
          rw [X.tgt_smul, f.onV_smul]
        exact heq_rev hs' ht' (f.onE_smul h e)
      exact heq_append (f.onV_smul h (X.tgt e)) (f.onV_smul h (X.src e))
        (f.onV_smul h _) hsing ih

private lemma hequiv_mapPath_homotopic {H : Type} [Group H] {X Y : HComplex2 H}
    (f : HEquivMap1 X Y)
    (hcells : ∀ c : X.C, Homotopic Y.toComplex2 (f.mapPath (X.bdry c)) (.nil (f.onV (X.base c))))
    {u v : X.V} {p q : Path X.toComplex1 u v} (hpq : Homotopic X.toComplex2 p q) :
    Homotopic Y.toComplex2 (f.mapPath p) (f.mapPath q) := by
  induction hpq with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ _ ih₁ ih₂ =>
    rw [hequiv_mapPath_append, hequiv_mapPath_append]
    exact .congr ih₁ ih₂
  | backtrack dir =>
    rename_i e
    rw [hequiv_mapPath_append, hequiv_mapPath_rev]
    exact homotopic_append_rev_self (f.mapPath (Path.single e dir))
  | cell c => exact hcells c

private lemma attachHOrbits_mapPath_eq {H : Type} [Group H] (Y : HComplex2 H)
    (newCells : List (Σ v : Y.V, Path Y.toComplex1 v v)) (h : H) :
    ∀ {u v : Y.V} (p : Path Y.toComplex1 u v),
      (attachHOrbits Y newCells).mapPath h p = Y.mapPath h p
  | _, _, .nil _ => rfl
  | _, _, .cons e true hs p => by
    have ih := attachHOrbits_mapPath_eq Y newCells h p
    exact congrArg (fun q => Path.cons (Y.actE.smul h e) true
      ((Y.src_smul h e).trans (congrArg (Y.actV.smul h) hs))
      (Eq.ndrec (motive := fun x => Path Y.toComplex1 x _) q (Y.tgt_smul h e).symm)) ih
  | _, _, .cons e false hs p => by
    have ih := attachHOrbits_mapPath_eq Y newCells h p
    exact congrArg (fun q => Path.cons (Y.actE.smul h e) false
      ((Y.tgt_smul h e).trans (congrArg (Y.actV.smul h) hs))
      (Eq.ndrec (motive := fun x => Path Y.toComplex1 x _) q (Y.src_smul h e).symm)) ih

private lemma attachHOrbits_isCellular {H : Type} [Group H] (Y : HComplex2 H)
    (hY : Y.IsCellular) (newCells : List (Σ v : Y.V, Path Y.toComplex1 v v)) :
    (attachHOrbits Y newCells).IsCellular := by
  intro h c
  cases c with
  | inl c₀ =>
    change HEq (Y.bdry (Y.actC.smul h c₀)) ((attachHOrbits Y newCells).mapPath h (Y.bdry c₀))
    rw [attachHOrbits_mapPath_eq]
    exact hY h c₀
  | inr p =>
    change HEq (Y.mapPath (h * p.1) (newCells[p.2].2))
      ((attachHOrbits Y newCells).mapPath h (Y.mapPath p.1 (newCells[p.2].2)))
    rw [attachHOrbits_mapPath_eq]
    exact mapPath_mul Y h p.1 (newCells[p.2].2)

private lemma homotopic_attachHOrbits {H : Type} [Group H] (Y : HComplex2 H)
    (newCells : List (Σ v : Y.V, Path Y.toComplex1 v v))
    {u v : Y.V} {p q : Path Y.toComplex1 u v} (h : Homotopic Y.toComplex2 p q) :
    Homotopic (attachHOrbits Y newCells).toComplex2 p q := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ _ ih₁ ih₂ => exact .congr ih₁ ih₂
  | backtrack dir => exact .backtrack dir
  | cell c => exact Homotopic.cell (X := (attachHOrbits Y newCells).toComplex2) (Sum.inl c)

/-! ### Section 3: Part 1 — Cayley 2-Complex of a Finitely Presented Group -/

private noncomputable def fgWord {α : Type} (g : FreeGroup α) : List (α × Bool) :=
  Classical.choose (Quot.exists_rep g)

private lemma fgWord_mk {α : Type} (g : FreeGroup α) : FreeGroup.mk (fgWord g) = g :=
  Classical.choose_spec (Quot.exists_rep g)

private def evalWord {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) : List (α × Bool) → H
  | [] => 1
  | (a, true) :: ws => e.symm (PresentedGroup.of a) * evalWord e ws
  | (a, false) :: ws => (e.symm (PresentedGroup.of a))⁻¹ * evalWord e ws

private lemma evalWord_append {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) (w₁ w₂ : List (α × Bool)) :
    evalWord e (w₁ ++ w₂) = evalWord e w₁ * evalWord e w₂ := by
  induction w₁ with
  | nil => simp [evalWord]
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    cases b <;> simp [evalWord, ih, mul_assoc]

private lemma evalWord_eq_mk {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) (w : List (α × Bool)) :
    evalWord e w = e.symm (PresentedGroup.mk {r : FreeGroup α | r ∈ rels} (FreeGroup.mk w)) := by
  induction w with
  | nil =>
    change 1 = e.symm (PresentedGroup.mk _ 1)
    simp
  | cons x xs ih =>
    rcases x with ⟨a, b⟩
    have hcons : FreeGroup.mk ((a, b) :: xs) = FreeGroup.mk [(a, b)] * FreeGroup.mk xs := rfl
    cases b with
    | true =>
      simp only [evalWord, ih, hcons, map_mul]
      rfl
    | false =>
      simp only [evalWord, ih, hcons, map_mul]
      have hinv : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
      rw [hinv, map_inv, map_inv]
      rfl

private abbrev cayleyComplex1 {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) : Complex1 where
  V := H
  E := H × α
  src p := p.1
  tgt p := p.1 * e.symm (PresentedGroup.of p.2)

private def cayleyWordPath {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) :
    (x : H) → (w : List (α × Bool)) → Path (cayleyComplex1 e) x (x * evalWord e w)
  | x, [] => castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)
  | x, (a, true) :: ws =>
      .cons (x, a) true rfl
        (castEnd (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e ws))
          (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) ws))
  | x, (a, false) :: ws =>
      .cons (x * (e.symm (PresentedGroup.of a))⁻¹, a) false
        (by
          change (x * (e.symm (PresentedGroup.of a))⁻¹) * e.symm (PresentedGroup.of a) = x
          rw [mul_assoc, inv_mul_cancel, mul_one])
        (castEnd (mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws))
          (cayleyWordPath e (x * (e.symm (PresentedGroup.of a))⁻¹) ws))

private lemma cayleyWordPath_heq_start {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels})
    {x₁ x₂ : H} (hx : x₁ = x₂) (w : List (α × Bool)) :
    HEq (cayleyWordPath e x₁ w) (cayleyWordPath e x₂ w) := by
  subst hx; rfl

private lemma cayleyWordPath_append {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels})
    (x : H) (w₁ w₂ : List (α × Bool)) :
    HEq (cayleyWordPath e x (w₁ ++ w₂))
      ((cayleyWordPath e x w₁).append (cayleyWordPath e (x * evalWord e w₁) w₂)) := by
  induction w₁ generalizing x with
  | nil =>
    simp only [List.nil_append, evalWord, cayleyWordPath]
    exact heq_append rfl (mul_one x).symm (by rw [mul_one])
      (heq_castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)).symm
      (cayleyWordPath_heq_start e (mul_one x).symm w₂)
  | cons p ws ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | true =>
      simp only [List.cons_append, cayleyWordPath]
      have hsub := ih (x * e.symm (PresentedGroup.of a))
      have htr1 := heq_castEnd (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e (ws ++ w₂)))
        (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) (ws ++ w₂))
      have ha := mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e ws)
      have htr2 := heq_append rfl ha.symm (congrArg (· * evalWord e w₂) ha.symm)
        (heq_castEnd ha (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) ws))
        (cayleyWordPath_heq_start e ha.symm w₂)
      have hend : x * evalWord e ((a, true) :: (ws ++ w₂)) =
          x * evalWord e ((a, true) :: ws) * evalWord e w₂ := by
        simp only [evalWord, evalWord_append, mul_assoc]
      exact heq_cons rfl rfl hend rfl rfl (htr1.trans (hsub.trans htr2.symm))
    | false =>
      simp only [List.cons_append, cayleyWordPath]
      have hsub := ih (x * (e.symm (PresentedGroup.of a))⁻¹)
      have htr1 := heq_castEnd (mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e (ws ++ w₂)))
        (cayleyWordPath e (x * (e.symm (PresentedGroup.of a))⁻¹) (ws ++ w₂))
      have ha := mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws)
      have htr2 := heq_append rfl ha.symm (congrArg (· * evalWord e w₂) ha.symm)
        (heq_castEnd ha (cayleyWordPath e (x * (e.symm (PresentedGroup.of a))⁻¹) ws))
        (cayleyWordPath_heq_start e ha.symm w₂)
      have hend : x * evalWord e ((a, false) :: (ws ++ w₂)) =
          x * evalWord e ((a, false) :: ws) * evalWord e w₂ := by
        simp only [evalWord, evalWord_append, mul_assoc]
      exact heq_cons rfl rfl hend _ _ (htr1.trans (hsub.trans htr2.symm))

private lemma cayley_rel_eval {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) (i : Fin rels.length) :
    evalWord e (fgWord rels[i]) = 1 := by
  rw [evalWord_eq_mk, fgWord_mk]
  have hmem : rels[i] ∈ Subgroup.normalClosure {r : FreeGroup α | r ∈ rels} :=
    Subgroup.subset_normalClosure (List.getElem_mem i.isLt)
  have hq : PresentedGroup.mk {r : FreeGroup α | r ∈ rels} rels[i] = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hmem
  rw [hq, map_one]

private noncomputable def cayleyHComplex2 {H α : Type} [Group H] [Fintype α]
    {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) : HComplex2 H where
  toComplex1 := cayleyComplex1 e
  C := H × Fin rels.length
  base c := c.1
  bdry c :=
    castEnd (by rw [cayley_rel_eval e c.2, mul_one]) (cayleyWordPath e c.1 (fgWord rels[c.2]))
  actV :=
    { smul := fun (h x : H) => h * x
      one_smul := one_mul
      mul_smul := mul_assoc }
  actE :=
    { smul := fun (h : H) (p : H × α) => (h * p.1, p.2)
      one_smul := fun p => Prod.ext (one_mul p.1) rfl
      mul_smul := fun h₁ h₂ p => Prod.ext (mul_assoc h₁ h₂ p.1) rfl }
  actC :=
    { smul := fun (h : H) (c : H × Fin rels.length) => (h * c.1, c.2)
      one_smul := fun c => Prod.ext (one_mul c.1) rfl
      mul_smul := fun h₁ h₂ c => Prod.ext (mul_assoc h₁ h₂ c.1) rfl }
  src_smul := fun _ _ => rfl
  tgt_smul := fun h p => mul_assoc h p.1 (e.symm (PresentedGroup.of p.2))
  base_smul := fun _ _ => rfl
  freeV := fun _ _ _ h => mul_right_cancel h
  freeE := fun _ _ _ h => mul_right_cancel (congrArg Prod.fst h)
  freeC := fun _ _ _ h => mul_right_cancel (congrArg Prod.fst h)
  cocompactV := ⟨[(1 : H)], fun (v : H) => ⟨v, (1 : H), List.mem_singleton_self _, (mul_one v).symm⟩⟩
  cocompactE :=
    ⟨(Finset.univ : Finset α).toList.map (fun a => ((1 : H), a)), fun (p : H × α) =>
      ⟨p.1, ((1 : H), p.2),
        List.mem_map.mpr ⟨p.2, Finset.mem_toList.mpr (Finset.mem_univ p.2), rfl⟩,
        Prod.ext (mul_one p.1).symm rfl⟩⟩
  cocompactC :=
    ⟨(List.finRange rels.length).map (fun i => ((1 : H), i)), fun (c : H × Fin rels.length) =>
      ⟨c.1, ((1 : H), c.2),
        List.mem_map.mpr ⟨c.2, List.mem_finRange c.2, rfl⟩,
        Prod.ext (mul_one c.1).symm rfl⟩⟩

private lemma cayley_mapPath_wordPath {H α : Type} [Group H] [Fintype α]
    {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels})
    (h x : H) (w : List (α × Bool)) :
    HEq (cayleyWordPath e (h * x) w)
      ((cayleyHComplex2 e).mapPath h (cayleyWordPath e x w)) := by
  induction w generalizing x with
  | nil =>
    simp only [cayleyWordPath, evalWord]
    have h1 := heq_castEnd (mul_one (h * x)).symm (Path.nil (X := cayleyComplex1 e) (h * x))
    have h2 := heq_castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)
    have h3 : HEq ((cayleyHComplex2 e).mapPath h (castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)))
        ((cayleyHComplex2 e).mapPath h (Path.nil (X := cayleyComplex1 e) x)) :=
      mapPath_heq (cayleyHComplex2 e) h rfl (mul_one x) h2
    exact h1.trans h3.symm
  | cons p ws ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | true =>
      simp only [cayleyWordPath]
      have htail : HEq
          (castEnd (mul_assoc (h * x) (e.symm (PresentedGroup.of a)) (evalWord e ws))
            (cayleyWordPath e ((h * x) * e.symm (PresentedGroup.of a)) ws))
          (Eq.ndrec (motive := fun y => Path (cayleyHComplex2 e).toComplex1 y
              ((cayleyHComplex2 e).actV.smul h (x * (e.symm (PresentedGroup.of a) * evalWord e ws))))
            ((cayleyHComplex2 e).mapPath h
              (castEnd (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e ws))
                (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) ws)))
            ((cayleyHComplex2 e).tgt_smul h (x, a)).symm) := by
        have htr1 := heq_castEnd (mul_assoc (h * x) (e.symm (PresentedGroup.of a)) (evalWord e ws))
          (cayleyWordPath e ((h * x) * e.symm (PresentedGroup.of a)) ws)
        have htr2 : HEq (cayleyWordPath e ((h * x) * e.symm (PresentedGroup.of a)) ws)
            (cayleyWordPath e (h * (x * e.symm (PresentedGroup.of a))) ws) := by
          rw [mul_assoc]
        have hsub := ih (x * e.symm (PresentedGroup.of a))
        have htr3 := mapPath_heq (cayleyHComplex2 e) h rfl
          (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e ws)).symm
          (heq_castEnd (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e ws))
            (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) ws))
        have htr4 := heq_ndrec_start ((cayleyHComplex2 e).tgt_smul h (x, a)).symm
          ((cayleyHComplex2 e).mapPath h
            (castEnd (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e ws))
              (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) ws)))
        exact htr1.trans (htr2.trans (hsub.trans (htr3.symm.trans htr4.symm)))
      exact heq_cons rfl rfl (mul_assoc h x (e.symm (PresentedGroup.of a) * evalWord e ws)) _ _ htail
    | false =>
      simp only [cayleyWordPath]
      have hga : (h * x) * (e.symm (PresentedGroup.of a))⁻¹ =
          h * (x * (e.symm (PresentedGroup.of a))⁻¹) := mul_assoc _ _ _
      have he_eq : ((h * x) * (e.symm (PresentedGroup.of a))⁻¹, a) =
          (cayleyHComplex2 e).actE.smul h (x * (e.symm (PresentedGroup.of a))⁻¹, a) :=
        Prod.ext hga rfl
      have htail : HEq
          (castEnd (mul_assoc (h * x) (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws))
            (cayleyWordPath e ((h * x) * (e.symm (PresentedGroup.of a))⁻¹) ws))
          (Eq.ndrec (motive := fun y => Path (cayleyHComplex2 e).toComplex1 y
              ((cayleyHComplex2 e).actV.smul h (x * ((e.symm (PresentedGroup.of a))⁻¹ * evalWord e ws))))
            ((cayleyHComplex2 e).mapPath h
              (castEnd (mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws))
                (cayleyWordPath e (x * (e.symm (PresentedGroup.of a))⁻¹) ws)))
            ((cayleyHComplex2 e).src_smul h (x * (e.symm (PresentedGroup.of a))⁻¹, a)).symm) := by
        have htr1 := heq_castEnd (mul_assoc (h * x) (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws))
          (cayleyWordPath e ((h * x) * (e.symm (PresentedGroup.of a))⁻¹) ws)
        have htr2 : HEq (cayleyWordPath e ((h * x) * (e.symm (PresentedGroup.of a))⁻¹) ws)
            (cayleyWordPath e (h * (x * (e.symm (PresentedGroup.of a))⁻¹)) ws) := by
          rw [hga]
        have hsub := ih (x * (e.symm (PresentedGroup.of a))⁻¹)
        have htr3 := mapPath_heq (cayleyHComplex2 e) h rfl
          (mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws)).symm
          (heq_castEnd (mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws))
            (cayleyWordPath e (x * (e.symm (PresentedGroup.of a))⁻¹) ws))
        have htr4 := heq_ndrec_start
          ((cayleyHComplex2 e).src_smul h (x * (e.symm (PresentedGroup.of a))⁻¹, a)).symm
          ((cayleyHComplex2 e).mapPath h
            (castEnd (mul_assoc x (e.symm (PresentedGroup.of a))⁻¹ (evalWord e ws))
              (cayleyWordPath e (x * (e.symm (PresentedGroup.of a))⁻¹) ws)))
        exact htr1.trans (htr2.trans (hsub.trans (htr3.symm.trans htr4.symm)))
      exact heq_cons he_eq rfl (mul_assoc h x ((e.symm (PresentedGroup.of a))⁻¹ * evalWord e ws)) _ _ htail

private lemma cayleyHComplex2_isCellular {H α : Type} [Group H] [Fintype α]
    {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) :
    (cayleyHComplex2 e).IsCellular := by
  intro h c
  rcases c with ⟨x, i⟩
  have hhx : h * x * evalWord e (fgWord rels[i]) = h * x := by rw [cayley_rel_eval e i, mul_one]
  have hx : x * evalWord e (fgWord rels[i]) = x := by rw [cayley_rel_eval e i, mul_one]
  change HEq
    (castEnd hhx (cayleyWordPath e (h * x) (fgWord rels[i])))
    ((cayleyHComplex2 e).mapPath h (castEnd hx (cayleyWordPath e x (fgWord rels[i]))))
  have htr1 := heq_castEnd hhx (cayleyWordPath e (h * x) (fgWord rels[i]))
  have htr2 := mapPath_heq (cayleyHComplex2 e) h rfl hx.symm
    (heq_castEnd hx (cayleyWordPath e x (fgWord rels[i])))
  exact htr1.trans ((cayley_mapPath_wordPath e h x (fgWord rels[i])).trans htr2.symm)

private def wordOfCayleyPath {H α : Type} [Group H] {rels : List (FreeGroup α)}
    {e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}} :
    {u v : H} → Path (cayleyComplex1 e) u v → List (α × Bool)
  | _, _, .nil _ => []
  | _, _, .cons ed dir _ p => (ed.2, dir) :: wordOfCayleyPath p

private lemma cayleyPath_eq_wordPath {H α : Type} [Group H] {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) :
    ∀ {u v : H} (p : Path (cayleyComplex1 e) u v),
      u * evalWord e (wordOfCayleyPath p) = v ∧
        HEq p (cayleyWordPath e u (wordOfCayleyPath p))
  | _, _, .nil w => by
    simp only [wordOfCayleyPath, evalWord, cayleyWordPath]
    exact ⟨mul_one w, (heq_castEnd (mul_one w).symm (Path.nil (X := cayleyComplex1 e) w)).symm⟩
  | u, _, .cons (x, a) true hs p => by
    rcases cayleyPath_eq_wordPath e p with ⟨ihv, ihp⟩
    have hxu : x = u := hs
    subst hxu
    refine ⟨by simp only [wordOfCayleyPath, evalWord, ← mul_assoc]; exact ihv, ?_⟩
    simp only [wordOfCayleyPath, cayleyWordPath]
    have htr := heq_castEnd
      (mul_assoc x (e.symm (PresentedGroup.of a)) (evalWord e (wordOfCayleyPath p)))
      (cayleyWordPath e (x * e.symm (PresentedGroup.of a)) (wordOfCayleyPath p))
    exact heq_cons rfl rfl (by simp only [evalWord]; rw [← mul_assoc]; exact ihv.symm) rfl rfl (ihp.trans htr.symm)
  | u, _, .cons (x, a) false hs p => by
    rcases cayleyPath_eq_wordPath e p with ⟨ihv, ihp⟩
    have hxu : x * e.symm (PresentedGroup.of a) = u := hs
    have hxeq : x = u * (e.symm (PresentedGroup.of a))⁻¹ := by
      rw [← hxu, mul_assoc, mul_inv_cancel, mul_one]
    refine ⟨by simp only [wordOfCayleyPath, evalWord, ← mul_assoc, ← hxeq]; exact ihv, ?_⟩
    simp only [wordOfCayleyPath, cayleyWordPath]
    have htr := heq_castEnd
      (mul_assoc u (e.symm (PresentedGroup.of a))⁻¹ (evalWord e (wordOfCayleyPath p)))
      (cayleyWordPath e (u * (e.symm (PresentedGroup.of a))⁻¹) (wordOfCayleyPath p))
    have hsub : HEq p
        (castEnd (mul_assoc u (e.symm (PresentedGroup.of a))⁻¹ (evalWord e (wordOfCayleyPath p)))
          (cayleyWordPath e (u * (e.symm (PresentedGroup.of a))⁻¹) (wordOfCayleyPath p))) :=
      ihp.trans ((cayleyWordPath_heq_start e hxeq (wordOfCayleyPath p)).trans htr.symm)
    have hed : (x, a) = (u * (e.symm (PresentedGroup.of a))⁻¹, a) := Prod.ext hxeq rfl
    exact heq_cons hed rfl
      (by simp only [evalWord]; rw [← mul_assoc, ← hxeq]; exact ihv.symm) _ _ hsub

private lemma cayleyWordPath_red_step {H α : Type} [Group H] [Fintype α]
    {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels})
    (x : H) {w₁ w₂ : List (α × Bool)} (hred : FreeGroup.Red.Step w₁ w₂) :
    evalWord e w₁ = evalWord e w₂ ∧
    ∀ (hv : x * evalWord e w₁ = x * evalWord e w₂),
      Homotopic (cayleyHComplex2 e).toComplex2
        (castEnd hv (cayleyWordPath e x w₁)) (cayleyWordPath e x w₂) := by
  cases hred with
  | not =>
    rename_i L₁ L₂ a b
    have hpair : evalWord e [(a, b), (a, !b)] = 1 := by
      cases b <;> simp [evalWord]
    have heval : evalWord e (L₁ ++ (a, b) :: (a, !b) :: L₂) = evalWord e (L₁ ++ L₂) := by
      have h1 : L₁ ++ (a, b) :: (a, !b) :: L₂ = L₁ ++ ([(a, b), (a, !b)] ++ L₂) := rfl
      rw [h1, evalWord_append, evalWord_append, hpair, one_mul, evalWord_append]
    refine ⟨heval, fun hv => ?_⟩
    have hp_nil : ∀ y : H,
        Homotopic (cayleyHComplex2 e).toComplex2
          (castEnd (by rw [hpair, mul_one] : y * evalWord e [(a, b), (a, !b)] = y)
            (cayleyWordPath e y [(a, b), (a, !b)]))
          (Path.nil (X := (cayleyHComplex2 e).toComplex1) y) := by
      intro y
      cases b with
      | true =>
        have hbt := Homotopic.backtrack (X := (cayleyHComplex2 e).toComplex2) (e := (y, a)) true
        have heq : HEq
            (castEnd (by change evalWord e [(a, true), (a, false)] = 1 at hpair; rw [hpair, mul_one] :
              y * evalWord e [(a, true), (a, false)] = y) (cayleyWordPath e y [(a, true), (a, false)]))
            ((Path.single (X := cayleyComplex1 e) (y, a) true).append
              (Path.single (X := cayleyComplex1 e) (y, a) true).rev) := by
          refine (heq_castEnd _ _).trans ((cayleyWordPath_append e y [(a, true)] [(a, false)]).trans ?_)
          have hL : HEq (cayleyWordPath e y [(a, true)])
              (Path.single (X := cayleyComplex1 e) (y, a) true) := by
            simp only [cayleyWordPath, Path.single]
            refine heq_cons rfl rfl (by simp [evalWord]) rfl rfl ?_
            exact (heq_castEnd _ _).trans (heq_castEnd _ _)
          have hR : HEq (cayleyWordPath e (y * evalWord e [(a, true)]) [(a, false)])
              (Path.single (X := cayleyComplex1 e) (y, a) false) := by
            simp only [cayleyWordPath, Path.single]
            have hcancel : y * evalWord e [(a, true)] * (e.symm (PresentedGroup.of a))⁻¹ = y := by
              simp [evalWord]
            have hed : (y * evalWord e [(a, true)] * (e.symm (PresentedGroup.of a))⁻¹, a) = (y, a) :=
              Prod.ext hcancel rfl
            refine heq_cons hed (by simp [evalWord]) (by simp [evalWord]) _ _ ?_
            exact (heq_castEnd _ _).trans ((heq_castEnd _ _).trans (heq_nil hcancel))
          exact heq_append rfl (by simp [evalWord]) (by simp [evalWord]) hL hR
        exact .trans (homotopic_of_heq heq) hbt
      | false =>
        have hbt := Homotopic.backtrack (X := (cayleyHComplex2 e).toComplex2)
          (e := (y * (e.symm (PresentedGroup.of a))⁻¹, a)) false
        have hsrc : stepSrc (cayleyComplex1 e) (y * (e.symm (PresentedGroup.of a))⁻¹, a) false = y := by
          change y * (e.symm (PresentedGroup.of a))⁻¹ * e.symm (PresentedGroup.of a) = y
          rw [mul_assoc, inv_mul_cancel, mul_one]
        have heq : HEq
            (castEnd (by change evalWord e [(a, false), (a, true)] = 1 at hpair; rw [hpair, mul_one] :
              y * evalWord e [(a, false), (a, true)] = y) (cayleyWordPath e y [(a, false), (a, true)]))
            (castLoop hsrc ((Path.single (X := cayleyComplex1 e) (y * (e.symm (PresentedGroup.of a))⁻¹, a) false).append
              (Path.single (X := cayleyComplex1 e) (y * (e.symm (PresentedGroup.of a))⁻¹, a) false).rev)) := by
          refine (heq_castEnd _ _).trans ((cayleyWordPath_append e y [(a, false)] [(a, true)]).trans ?_)
          refine HEq.trans ?_ (heq_castLoop hsrc _).symm
          have hL : HEq (cayleyWordPath e y [(a, false)])
              (Path.single (X := cayleyComplex1 e) (y * (e.symm (PresentedGroup.of a))⁻¹, a) false) := by
            simp only [cayleyWordPath, Path.single]
            refine heq_cons rfl hsrc.symm (by simp [evalWord]) _ _ ?_
            exact (heq_castEnd _ _).trans (heq_castEnd _ _)
          have hR : HEq (cayleyWordPath e (y * evalWord e [(a, false)]) [(a, true)])
              (Path.single (X := cayleyComplex1 e) (y * (e.symm (PresentedGroup.of a))⁻¹, a) true) := by
            simp only [cayleyWordPath, Path.single]
            have hm : y * evalWord e [(a, false)] = y * (e.symm (PresentedGroup.of a))⁻¹ := by
              simp [evalWord]
            have hed : (y * evalWord e [(a, false)], a) = (y * (e.symm (PresentedGroup.of a))⁻¹, a) :=
              Prod.ext hm rfl
            have htgt : y * evalWord e [(a, false)] * evalWord e [(a, true)] =
                stepTgt (cayleyComplex1 e) (y * (e.symm (PresentedGroup.of a))⁻¹, a) true := by
              simp only [evalWord, mul_one]
              rfl
            refine heq_cons hed hm htgt _ _ ?_
            exact (heq_castEnd _ _).trans ((heq_castEnd _ _).trans (heq_nil (by rw [hm]; rfl)))
          exact heq_append hsrc.symm (by simp [evalWord]) (by simp [evalWord, hsrc]) hL hR
        exact .trans (homotopic_of_heq heq) (homotopic_castLoop hsrc hbt)
    let p₁ := cayleyWordPath e x L₁
    let y := x * evalWord e L₁
    let pmid := castEnd (by rw [hpair, mul_one] : y * evalWord e [(a, b), (a, !b)] = y)
      (cayleyWordPath e y [(a, b), (a, !b)])
    let p₂ := cayleyWordPath e y L₂
    have hend : y * evalWord e L₂ = x * evalWord e (L₁ ++ L₂) := by
      simp [y, evalWord_append, mul_assoc]
    have hL : HEq (castEnd hv (cayleyWordPath e x (L₁ ++ (a, b) :: (a, !b) :: L₂)))
        (castEnd hend (p₁.append (pmid.append p₂))) := by
      refine (heq_castEnd hv _).trans ?_
      refine (cayleyWordPath_append e x L₁ ([(a, b), (a, !b)] ++ L₂)).trans ?_
      refine HEq.trans ?_ (heq_castEnd hend _).symm
      have h2 : HEq (cayleyWordPath e y ([(a, b), (a, !b)] ++ L₂)) (pmid.append p₂) := by
        refine (cayleyWordPath_append e y [(a, b), (a, !b)] L₂).trans ?_
        exact heq_append rfl (by rw [hpair, mul_one]) (by rw [hpair, mul_one])
          (heq_castEnd _ _).symm (by rw [hpair, mul_one])
      exact heq_append rfl rfl (by rw [evalWord_append, hpair, one_mul]) HEq.rfl h2
    have hstep_hom : Homotopic (cayleyHComplex2 e).toComplex2
        (p₁.append (pmid.append p₂)) (p₁.append p₂) :=
      .congr (Homotopic.refl (X := (cayleyHComplex2 e).toComplex2) p₁)
        (.congr (hp_nil y) (Homotopic.refl (X := (cayleyHComplex2 e).toComplex2) p₂))
    have hR : HEq (castEnd hend (p₁.append p₂)) (cayleyWordPath e x (L₁ ++ L₂)) :=
      (heq_castEnd hend _).trans (cayleyWordPath_append e x L₁ L₂).symm
    exact .trans (homotopic_of_heq hL)
      (.trans (homotopic_castEnd hend hstep_hom) (homotopic_of_heq hR))

private lemma cayleyWordPath_eq_mk_homotopic {H α : Type} [Group H] [Fintype α]
    {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels})
    (x : H) {w₁ w₂ : List (α × Bool)} (heq : FreeGroup.mk w₁ = FreeGroup.mk w₂)
    (hv : x * evalWord e w₁ = x * evalWord e w₂) :
    Homotopic (cayleyHComplex2 e).toComplex2
      (castEnd hv (cayleyWordPath e x w₁)) (cayleyWordPath e x w₂) := by
  have hrel : Relation.EqvGen FreeGroup.Red.Step w₁ w₂ := Quot.eq.mp heq
  clear heq
  induction hrel with
  | rel a b hstep => exact (cayleyWordPath_red_step e x hstep).2 hv
  | refl a => exact .refl _
  | symm a b _ ih =>
    exact homotopic_castEnd_symm (ih hv.symm)
  | trans a b c hab _ ih₁ ih₂ =>
    have hmk_ab : FreeGroup.mk a = FreeGroup.mk b := Quot.eq.mpr hab
    have he1 : evalWord e a = evalWord e b := by
      rw [evalWord_eq_mk, evalWord_eq_mk, hmk_ab]
    have hv1 : x * evalWord e a = x * evalWord e b := congrArg (x * ·) he1
    have hv2 : x * evalWord e b = x * evalWord e c := hv1.symm.trans hv
    exact .trans (homotopic_castEnd_trans (h₃ := hv) (ih₁ hv1)) (ih₂ hv2)

private lemma cayleyHComplex2_simplyConnected {H α : Type} [Group H] [Fintype α]
    {rels : List (FreeGroup α)}
    (e : H ≃* PresentedGroup {r : FreeGroup α | r ∈ rels}) :
    IsSimplyConnected (cayleyHComplex2 e).toComplex2 := by
  refine ⟨?_, ?_⟩
  · -- Connectedness
    intro (u : H) (v : H)
    rcases PresentedGroup.mk_surjective {r : FreeGroup α | r ∈ rels} (e (u⁻¹ * v)) with ⟨g, hg⟩
    have hev : u * evalWord e (fgWord g) = v := by
      rw [evalWord_eq_mk, fgWord_mk, hg, MulEquiv.symm_apply_apply, mul_inv_cancel_left]
    exact ⟨castEnd hev (cayleyWordPath e u (fgWord g))⟩
  · -- Simple connectivity via normal subgroup of nullhomotopic elements in FreeGroup α
    let R : Set (FreeGroup α) := {r : FreeGroup α | r ∈ rels}
    let N : Subgroup (FreeGroup α) :=
      { carrier := {g : FreeGroup α |
          PresentedGroup.mk R g = 1 ∧
          ∀ (x : H) (hx : x * evalWord e (fgWord g) = x),
            Homotopic (cayleyHComplex2 e).toComplex2 (castEnd hx (cayleyWordPath e x (fgWord g)))
              (Path.nil (X := (cayleyHComplex2 e).toComplex1) x)}
        one_mem' := by
          refine ⟨map_one _, fun x hx => ?_⟩
          have hmk : FreeGroup.mk (fgWord (1 : FreeGroup α)) = FreeGroup.mk [] := fgWord_mk 1
          have hnil : x * evalWord e [] = x := mul_one x
          have hv : x * evalWord e (fgWord (1 : FreeGroup α)) = x * evalWord e [] :=
            hx.trans hnil.symm
          have h1 := cayleyWordPath_eq_mk_homotopic e x hmk hv
          have h2 : Homotopic (cayleyHComplex2 e).toComplex2
              (castEnd hx (cayleyWordPath e x (fgWord (1 : FreeGroup α))))
              (castEnd hnil (cayleyWordPath e x [])) :=
            homotopic_castEnd_trans (h₃ := hx) h1
          have h3 : Homotopic (cayleyHComplex2 e).toComplex2
              (castEnd hnil (cayleyWordPath e x []))
              (Path.nil (X := (cayleyHComplex2 e).toComplex1) x) :=
            homotopic_of_heq
              ((heq_castEnd hnil (cayleyWordPath e x [])).trans
                (heq_castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)))
          exact .trans h2 h3
        mul_mem' := by
          intro g₁ g₂ ⟨hg₁, hh₁⟩ ⟨hg₂, hh₂⟩
          refine ⟨by rw [map_mul, hg₁, hg₂, mul_one], fun x hx => ?_⟩
          have he₁ : evalWord e (fgWord g₁) = 1 := by
            rw [evalWord_eq_mk, fgWord_mk, hg₁, map_one]
          have he₂ : evalWord e (fgWord g₂) = 1 := by
            rw [evalWord_eq_mk, fgWord_mk, hg₂, map_one]
          have hx₁ : x * evalWord e (fgWord g₁) = x := by rw [he₁, mul_one]
          have hx₂ : x * evalWord e (fgWord g₂) = x := by rw [he₂, mul_one]
          have hmk : FreeGroup.mk (fgWord (g₁ * g₂)) = FreeGroup.mk (fgWord g₁ ++ fgWord g₂) := by
            rw [fgWord_mk, ← FreeGroup.mul_mk, fgWord_mk, fgWord_mk]
          have hcat : x * evalWord e (fgWord g₁ ++ fgWord g₂) = x := by
            rw [evalWord_append, he₁, he₂, mul_one, mul_one]
          have hv : x * evalWord e (fgWord (g₁ * g₂)) = x * evalWord e (fgWord g₁ ++ fgWord g₂) :=
            hx.trans hcat.symm
          have h1 : Homotopic (cayleyHComplex2 e).toComplex2
              (castEnd hx (cayleyWordPath e x (fgWord (g₁ * g₂))))
              (castEnd hcat (cayleyWordPath e x (fgWord g₁ ++ fgWord g₂))) :=
            homotopic_castEnd_trans (h₃ := hx) (cayleyWordPath_eq_mk_homotopic e x hmk hv)
          have h2 : Homotopic (cayleyHComplex2 e).toComplex2
              (castEnd hcat (cayleyWordPath e x (fgWord g₁ ++ fgWord g₂)))
              ((castEnd hx₁ (cayleyWordPath e x (fgWord g₁))).append
                (castEnd hx₂ (cayleyWordPath e x (fgWord g₂)))) := by
            apply homotopic_of_heq
            refine (heq_castEnd hcat _).trans ((cayleyWordPath_append e x (fgWord g₁) (fgWord g₂)).trans ?_)
            exact heq_append rfl hx₁ (by rw [hx₁, hx₂]) (heq_castEnd hx₁ _).symm
              ((cayleyWordPath_heq_start e hx₁ (fgWord g₂)).trans (heq_castEnd hx₂ _).symm)
          exact .trans h1 (.trans h2 (.congr (hh₁ x hx₁) (hh₂ x hx₂)))
        inv_mem' := by
          intro g ⟨hg, hh⟩
          refine ⟨by rw [map_inv, hg, inv_one], fun x hx => ?_⟩
          have heg : evalWord e (fgWord g) = 1 := by
            rw [evalWord_eq_mk, fgWord_mk, hg, map_one]
          have hxg : x * evalWord e (fgWord g) = x := by rw [heg, mul_one]
          have hcat : x * evalWord e (fgWord g ++ fgWord g⁻¹) = x := by
            rw [evalWord_append, heg, one_mul]; exact hx
          have hmk : FreeGroup.mk (fgWord g ++ fgWord g⁻¹) = FreeGroup.mk [] := by
            rw [← FreeGroup.mul_mk, fgWord_mk, fgWord_mk, mul_inv_cancel]; rfl
          have hv : x * evalWord e (fgWord g ++ fgWord g⁻¹) = x * evalWord e [] :=
            hcat.trans (mul_one x).symm
          have hprod_nil : Homotopic (cayleyHComplex2 e).toComplex2
              ((castEnd hxg (cayleyWordPath e x (fgWord g))).append
                (castEnd hx (cayleyWordPath e x (fgWord g⁻¹))))
              (Path.nil (X := (cayleyHComplex2 e).toComplex1) x) := by
            have hA : Homotopic (cayleyHComplex2 e).toComplex2
                ((castEnd hxg (cayleyWordPath e x (fgWord g))).append
                  (castEnd hx (cayleyWordPath e x (fgWord g⁻¹))))
                (castEnd hcat (cayleyWordPath e x (fgWord g ++ fgWord g⁻¹))) := by
              apply homotopic_of_heq
              refine HEq.trans ?_ ((cayleyWordPath_append e x (fgWord g) (fgWord g⁻¹)).symm.trans
                (heq_castEnd hcat _).symm)
              have hxx : x * evalWord e (fgWord g) * evalWord e (fgWord g⁻¹) = x := by rw [hxg, hx]
              exact heq_append rfl hxg.symm hxx.symm (heq_castEnd hxg _)
                ((heq_castEnd hx _).trans (cayleyWordPath_heq_start e hxg.symm (fgWord g⁻¹)))
            have hnil : x * evalWord e [] = x := mul_one x
            have hB : Homotopic (cayleyHComplex2 e).toComplex2
                (castEnd hcat (cayleyWordPath e x (fgWord g ++ fgWord g⁻¹)))
                (castEnd hnil (cayleyWordPath e x [])) :=
              homotopic_castEnd_trans (h₃ := hcat) (cayleyWordPath_eq_mk_homotopic e x hmk hv)
            have hC : Homotopic (cayleyHComplex2 e).toComplex2
                (castEnd hnil (cayleyWordPath e x []))
                (Path.nil (X := (cayleyHComplex2 e).toComplex1) x) :=
              homotopic_of_heq
                ((heq_castEnd hnil (cayleyWordPath e x [])).trans
                  (heq_castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)))
            exact .trans hA (.trans hB hC)
          have h12 : Homotopic (cayleyHComplex2 e).toComplex2
              (castEnd hx (cayleyWordPath e x (fgWord g⁻¹)))
              (((castEnd hxg (cayleyWordPath e x (fgWord g))).rev).append
                ((castEnd hxg (cayleyWordPath e x (fgWord g))).append
                  (castEnd hx (cayleyWordPath e x (fgWord g⁻¹))))) := by
            rw [← path_append_assoc]
            exact .symm (.congr (homotopic_rev_append_self _) (.refl _))
          have hstep2 : Homotopic (cayleyHComplex2 e).toComplex2
              (((castEnd hxg (cayleyWordPath e x (fgWord g))).rev).append
                ((castEnd hxg (cayleyWordPath e x (fgWord g))).append
                  (castEnd hx (cayleyWordPath e x (fgWord g⁻¹)))))
              (((castEnd hxg (cayleyWordPath e x (fgWord g))).rev).append
                (Path.nil (X := (cayleyHComplex2 e).toComplex1) x)) :=
            .congr (.refl _) hprod_nil
          have hpn : (castEnd hxg (cayleyWordPath e x (fgWord g))).rev.append
              (Path.nil (X := (cayleyHComplex2 e).toComplex1) x) =
              (castEnd hxg (cayleyWordPath e x (fgWord g))).rev :=
            path_append_nil _
          have hpn_hom : Homotopic (cayleyHComplex2 e).toComplex2
              ((castEnd hxg (cayleyWordPath e x (fgWord g))).rev.append
                (Path.nil (X := (cayleyHComplex2 e).toComplex1) x))
              (castEnd hxg (cayleyWordPath e x (fgWord g))).rev :=
            homotopic_of_heq (heq_of_eq hpn)
          exact .trans h12 (.trans hstep2 (.trans hpn_hom (homotopic_rev (hh x hxg)))) }
    have hN_normal : N.Normal := by
      constructor
      intro g ⟨hg, hh⟩ k
      refine ⟨by rw [map_mul, map_mul, hg, mul_one, ← map_mul, mul_inv_cancel, map_one],
        fun x hx => ?_⟩
      have heg : evalWord e (fgWord g) = 1 := by
        rw [evalWord_eq_mk, fgWord_mk, hg, map_one]
      let y := x * evalWord e (fgWord k)
      have hy : y * evalWord e (fgWord g) = y := by rw [heg, mul_one]
      have hkinv : y * evalWord e (fgWord k⁻¹) = x := by
        change x * evalWord e (fgWord k) * evalWord e (fgWord k⁻¹) = x
        rw [mul_assoc, ← evalWord_append, evalWord_eq_mk, ← FreeGroup.mul_mk,
          fgWord_mk, fgWord_mk, mul_inv_cancel, map_one, map_one, mul_one]
      have hcat3 : x * evalWord e (fgWord k ++ (fgWord g ++ fgWord k⁻¹)) = x := by
        rw [evalWord_append, evalWord_append, heg, one_mul, ← mul_assoc]; exact hkinv
      have hmk3 : FreeGroup.mk (fgWord (k * g * k⁻¹)) =
          FreeGroup.mk (fgWord k ++ (fgWord g ++ fgWord k⁻¹)) := by
        rw [fgWord_mk, ← FreeGroup.mul_mk, ← FreeGroup.mul_mk, fgWord_mk, fgWord_mk,
          fgWord_mk, mul_assoc]
      have hv3 : x * evalWord e (fgWord (k * g * k⁻¹)) =
          x * evalWord e (fgWord k ++ (fgWord g ++ fgWord k⁻¹)) := hx.trans hcat3.symm
      have h1 : Homotopic (cayleyHComplex2 e).toComplex2
          (castEnd hx (cayleyWordPath e x (fgWord (k * g * k⁻¹))))
          (castEnd hcat3 (cayleyWordPath e x (fgWord k ++ (fgWord g ++ fgWord k⁻¹)))) :=
        homotopic_castEnd_trans (h₃ := hx) (cayleyWordPath_eq_mk_homotopic e x hmk3 hv3)
      let pk := cayleyWordPath e x (fgWord k)
      let pkinv := castEnd hkinv (cayleyWordPath e y (fgWord k⁻¹))
      have h2 : Homotopic (cayleyHComplex2 e).toComplex2
          (castEnd hcat3 (cayleyWordPath e x (fgWord k ++ (fgWord g ++ fgWord k⁻¹))))
          (pk.append ((castEnd hy (cayleyWordPath e y (fgWord g))).append pkinv)) := by
        apply homotopic_of_heq
        refine (heq_castEnd hcat3 _).trans
          ((cayleyWordPath_append e x (fgWord k) (fgWord g ++ fgWord k⁻¹)).trans ?_)
        have hsub : HEq (cayleyWordPath e y (fgWord g ++ fgWord k⁻¹))
            ((castEnd hy (cayleyWordPath e y (fgWord g))).append pkinv) := by
          refine (cayleyWordPath_append e y (fgWord g) (fgWord k⁻¹)).trans ?_
          exact heq_append rfl hy (by rw [hy, hkinv]) (heq_castEnd hy _).symm
            ((cayleyWordPath_heq_start e hy (fgWord k⁻¹)).trans (heq_castEnd hkinv _).symm)
        exact heq_append rfl rfl (by rw [evalWord_append, heg, one_mul]; exact hkinv) HEq.rfl hsub
      have h3 : Homotopic (cayleyHComplex2 e).toComplex2
          (pk.append ((castEnd hy (cayleyWordPath e y (fgWord g))).append pkinv))
          (pk.append pkinv) :=
        .congr (Homotopic.refl (X := (cayleyHComplex2 e).toComplex2) pk)
          (.congr (hh y hy) (Homotopic.refl (X := (cayleyHComplex2 e).toComplex2) pkinv))
      have hcat2 : x * evalWord e (fgWord k ++ fgWord k⁻¹) = x := by
        rw [evalWord_append, ← mul_assoc]; exact hkinv
      have hmk2 : FreeGroup.mk (fgWord k ++ fgWord k⁻¹) = FreeGroup.mk [] := by
        rw [← FreeGroup.mul_mk, fgWord_mk, fgWord_mk, mul_inv_cancel]; rfl
      have hv2 : x * evalWord e (fgWord k ++ fgWord k⁻¹) = x * evalWord e [] :=
        hcat2.trans (mul_one x).symm
      have h4 : Homotopic (cayleyHComplex2 e).toComplex2 (pk.append pkinv)
          (Path.nil (X := (cayleyHComplex2 e).toComplex1) x) := by
        have hA : Homotopic (cayleyHComplex2 e).toComplex2 (pk.append pkinv)
            (castEnd hcat2 (cayleyWordPath e x (fgWord k ++ fgWord k⁻¹))) := by
          apply homotopic_of_heq
          refine HEq.trans ?_ ((cayleyWordPath_append e x (fgWord k) (fgWord k⁻¹)).symm.trans
            (heq_castEnd hcat2 _).symm)
          exact heq_append rfl rfl hkinv.symm HEq.rfl (heq_castEnd hkinv _)
        have hnil : x * evalWord e [] = x := mul_one x
        have hB : Homotopic (cayleyHComplex2 e).toComplex2
            (castEnd hcat2 (cayleyWordPath e x (fgWord k ++ fgWord k⁻¹)))
            (castEnd hnil (cayleyWordPath e x [])) :=
          homotopic_castEnd_trans (h₃ := hcat2) (cayleyWordPath_eq_mk_homotopic e x hmk2 hv2)
        have hC : Homotopic (cayleyHComplex2 e).toComplex2
            (castEnd hnil (cayleyWordPath e x []))
            (Path.nil (X := (cayleyHComplex2 e).toComplex1) x) :=
          homotopic_of_heq
            ((heq_castEnd hnil (cayleyWordPath e x [])).trans
              (heq_castEnd (mul_one x).symm (Path.nil (X := cayleyComplex1 e) x)))
        exact .trans hA (.trans hB hC)
      exact .trans h1 (.trans h2 (.trans h3 h4))
    have hR_sub : Subgroup.normalClosure R ≤ N := by
      refine @Subgroup.normalClosure_le_normal _ _ R N hN_normal (fun r hr => ?_)
      rcases List.getElem_of_mem hr with ⟨i, hi, rfl⟩
      refine ⟨(QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr), fun x hx => ?_⟩
      exact Homotopic.cell (X := (cayleyHComplex2 e).toComplex2) (x, ⟨i, hi⟩)
    intro (v : H) p
    rcases cayleyPath_eq_wordPath e p with ⟨hev, hpeq⟩
    let w := wordOfCayleyPath p
    let g := FreeGroup.mk w
    have hge1 : evalWord e w = 1 := mul_left_cancel (hev.trans (mul_one v).symm)
    have hmk1 : PresentedGroup.mk R g = 1 := by
      apply e.symm.injective
      rw [map_one, ← evalWord_eq_mk]
      exact hge1
    have hgN : g ∈ N := hR_sub ((QuotientGroup.eq_one_iff _).mp hmk1)
    have hgv : v * evalWord e (fgWord g) = v := by
      rw [evalWord_eq_mk, fgWord_mk, hmk1, map_one, mul_one]
    have hmkw : FreeGroup.mk w = FreeGroup.mk (fgWord g) := (fgWord_mk g).symm
    have hred := cayleyWordPath_eq_mk_homotopic e v hmkw (hev.trans hgv.symm)
    have h1 : Homotopic (cayleyHComplex2 e).toComplex2 p (castEnd hev (cayleyWordPath e v w)) :=
      homotopic_of_heq (hpeq.trans (heq_castEnd hev _).symm)
    have h2 : Homotopic (cayleyHComplex2 e).toComplex2
        (castEnd hev (cayleyWordPath e v w)) (castEnd hgv (cayleyWordPath e v (fgWord g))) :=
      homotopic_castEnd_trans (h₃ := hev) hred
    exact .trans h1 (.trans h2 (hgN.2 v hgv))

private theorem part1 (H : Type) [Group H] (hfp : IsFinitelyPresented H) :
    ∃ Z : HComplex2 H, Nonempty Z.V ∧ Z.IsCellular ∧ IsSimplyConnected Z.toComplex2 := by
  rcases hfp with ⟨α, _, rels, ⟨e⟩⟩
  exact ⟨cayleyHComplex2 e, ⟨(1 : H)⟩, cayleyHComplex2_isCellular e, cayleyHComplex2_simplyConnected e⟩

/-! ### Section 4: Part 2 — Constructing Equivariant 1-Skeleton Maps -/

private def orbitSetoid {H α : Type} [Group H] (act : MulAction H α) : Setoid α where
  r x y := ∃ h : H, x = act.smul h y
  iseqv :=
    { refl := fun x => ⟨1, (act_one_smul act x).symm⟩
      symm := fun {x y} ⟨h, hh⟩ => ⟨h⁻¹, by
        have hm := act_mul_smul act h⁻¹ h y
        rw [inv_mul_cancel, act_one_smul] at hm
        rw [hh, ← hm]⟩
      trans := fun ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ => ⟨h₁ * h₂, by
        rw [hh₁, hh₂, act_mul_smul]⟩ }

private noncomputable def exists_hequivMap1 {H : Type} [Group H] (X Y : HComplex2 H)
    (hYne : Nonempty Y.V) (hYconn : IsConnected Y.toComplex2) :
    HEquivMap1 X Y := by
  let SV := orbitSetoid X.actV
  let repV : X.V → X.V := fun v => @Quotient.out _ SV (Quotient.mk SV v)
  have hrepV_eq : ∀ (h : H) (v : X.V), repV (X.actV.smul h v) = repV v := by
    intro h v; dsimp only [repV]; congr 1; exact Quotient.sound ⟨h, rfl⟩
  have hrepV_rel : ∀ v : X.V, ∃ h : H, v = X.actV.smul h (repV v) := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk SV v)).symm
  let hV : X.V → H := fun v => Classical.choose (hrepV_rel v)
  have hhV : ∀ v : X.V, v = X.actV.smul (hV v) (repV v) := fun v =>
    Classical.choose_spec (hrepV_rel v)
  have hhV_smul : ∀ (h : H) (v : X.V), hV (X.actV.smul h v) = h * hV v := by
    intro h v
    apply X.freeV _ _ (repV v)
    rw [← hrepV_eq h v, ← hhV (X.actV.smul h v), hrepV_eq h v, act_mul_smul, ← hhV v]
  let y0 : Y.V := Classical.choice hYne
  let onV : X.V → Y.V := fun v => Y.actV.smul (hV v) y0
  have honV_smul : ∀ (h : H) (v : X.V), onV (X.actV.smul h v) = Y.actV.smul h (onV v) := by
    intro h v; dsimp only [onV]; rw [hhV_smul h v, act_mul_smul]
  let SE := orbitSetoid X.actE
  let repE : X.E → X.E := fun e => @Quotient.out _ SE (Quotient.mk SE e)
  have hrepE_eq : ∀ (h : H) (e : X.E), repE (X.actE.smul h e) = repE e := by
    intro h e; dsimp only [repE]; congr 1; exact Quotient.sound ⟨h, rfl⟩
  have hrepE_rel : ∀ e : X.E, ∃ h : H, e = X.actE.smul h (repE e) := fun e =>
    Quotient.exact (Quotient.out_eq (Quotient.mk SE e)).symm
  let hE : X.E → H := fun e => Classical.choose (hrepE_rel e)
  have hhE : ∀ e : X.E, e = X.actE.smul (hE e) (repE e) := fun e =>
    Classical.choose_spec (hrepE_rel e)
  have hhE_smul : ∀ (h : H) (e : X.E), hE (X.actE.smul h e) = h * hE e := by
    intro h e
    apply X.freeE _ _ (repE e)
    rw [← hrepE_eq h e, ← hhE (X.actE.smul h e), hrepE_eq h e, act_mul_smul, ← hhE e]
  let pRep : (e : X.E) → Path Y.toComplex1 (onV (X.src e)) (onV (X.tgt e)) :=
    fun e => Classical.choice (hYconn (onV (X.src e)) (onV (X.tgt e)))
  let onE : (e : X.E) → Path Y.toComplex1 (onV (X.src e)) (onV (X.tgt e)) := fun e =>
    have hs : Y.actV.smul (hE e) (onV (X.src (repE e))) = onV (X.src e) := by
      rw [← honV_smul, ← X.src_smul, ← hhE e]
    have ht : Y.actV.smul (hE e) (onV (X.tgt (repE e))) = onV (X.tgt e) := by
      rw [← honV_smul, ← X.tgt_smul, ← hhE e]
    castEnd ht (castStart hs (Y.mapPath (hE e) (pRep (repE e))))
  refine ⟨onV, honV_smul, onE, fun h e => ?_⟩
  have h1 : HEq (onE (X.actE.smul h e))
      (Y.mapPath (hE (X.actE.smul h e)) (pRep (repE (X.actE.smul h e)))) :=
    (heq_castEnd _ _).trans (heq_castStart _ _)
  have h2 : HEq (Y.mapPath (hE (X.actE.smul h e)) (pRep (repE (X.actE.smul h e))))
      (Y.mapPath (h * hE e) (pRep (repE e))) := by
    rw [hhE_smul h e, hrepE_eq h e]
  have h3 := mapPath_mul Y h (hE e) (pRep (repE e))
  have hs : Y.actV.smul (hE e) (onV (X.src (repE e))) = onV (X.src e) := by
    rw [← honV_smul, ← X.src_smul, ← hhE e]
  have ht : Y.actV.smul (hE e) (onV (X.tgt (repE e))) = onV (X.tgt e) := by
    rw [← honV_smul, ← X.tgt_smul, ← hhE e]
  have h4 : HEq (Y.mapPath h (Y.mapPath (hE e) (pRep (repE e)))) (Y.mapPath h (onE e)) :=
    mapPath_heq Y h hs ht ((heq_castEnd _ _).trans (heq_castStart _ _)).symm
  exact h1.trans (h2.trans (h3.trans h4))

private theorem part2 (H : Type) [Group H] (Y Z : HComplex2 H)
    (hYne : Nonempty Y.V) (hZne : Nonempty Z.V)
    (hYconn : IsConnected Y.toComplex2) (hZconn : IsConnected Z.toComplex2) :
    Nonempty (HEquivMap1 Y Z) ∧ Nonempty (HEquivMap1 Z Y) :=
  ⟨⟨exists_hequivMap1 Y Z hZne hZconn⟩, ⟨exists_hequivMap1 Z Y hYne hYconn⟩⟩

/-! ### Section 5: Part 3 & Part 4 — Attaching 2-Cells and Simple Connectivity -/

private theorem part3 (H : Type) [Group H] (Y Z : HComplex2 H)
    (hYcell : Y.IsCellular) (hZcell : Z.IsCellular)
    (hYconn : IsConnected Y.toComplex2) (hZsc : IsSimplyConnected Z.toComplex2)
    (α : HEquivMap1 Y Z) (β : HEquivMap1 Z Y) :
    ∃ (cellsβ : List (Σ v : Y.V, Path Y.toComplex1 v v)),
      let Y' := attachHOrbits Y cellsβ
      Y'.IsCellular ∧
      (∀ (v : Z.V) (p : Path Z.toComplex1 v v),
        Homotopic Z.toComplex2 p (.nil v) →
        Homotopic Y'.toComplex2 (β.mapPath p) (.nil (β.onV v))) ∧
      ∃ (pV : (v : Y.V) → Path Y.toComplex1 v (β.onV (α.onV v)))
        (cellsF : List (Σ v : Y'.V, Path Y'.toComplex1 v v)),
        (∀ (h : H) (v : Y.V), HEq (pV (Y.actV.smul h v)) (Y.mapPath h (pV v))) ∧
        let Y'' := attachHOrbits Y' cellsF
        Y''.IsCellular ∧
        (∀ (v : Y.V) (ℓ : Path Y.toComplex1 v v),
          Homotopic Y''.toComplex2 ℓ
            ((pV v).append ((β.mapPath (α.mapPath ℓ)).append (pV v).rev))) ∧
        IsSimplyConnected Y''.toComplex2 := by
  -- Step 3a: Attach one H-orbit of 2-cells to Y for each H-orbit of 2-cells in Z
  rcases Z.cocompactC with ⟨TZ, hTZ⟩
  let cellsβ : List (Σ v : Y.V, Path Y.toComplex1 v v) :=
    TZ.map (fun c => ⟨β.onV (Z.base c), β.mapPath (Z.bdry c)⟩)
  let Y' : HComplex2 H := attachHOrbits Y cellsβ
  have hY'cell : Y'.IsCellular := attachHOrbits_isCellular Y hYcell cellsβ
  have hβ_cells : ∀ c : Z.C,
      Homotopic Y'.toComplex2 (β.mapPath (Z.bdry c)) (.nil (β.onV (Z.base c))) := by
    intro c
    rcases hTZ c with ⟨h, t, ht, rfl⟩
    rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
    have hi' : i < cellsβ.length := by simp [cellsβ, hi]
    have hcell := Homotopic.cell (X := Y'.toComplex2) (Sum.inr (h, ⟨i, hi'⟩))
    have hbase : Y'.base (Sum.inr (h, ⟨i, hi'⟩)) = β.onV (Z.base (Z.actC.smul h TZ[i])) := by
      change Y.actV.smul h (cellsβ[i]'hi').1 = β.onV (Z.base (Z.actC.smul h TZ[i]))
      simp only [cellsβ, List.getElem_map, Z.base_smul, β.onV_smul]
    have hbdry : HEq (β.mapPath (Z.bdry (Z.actC.smul h TZ[i])))
        (Y'.bdry (Sum.inr (h, ⟨i, hi'⟩))) := by
      have h2 := hequiv_mapPath_heq β (Z.base_smul h TZ[i]) (Z.base_smul h TZ[i]) (hZcell h TZ[i])
      have h3 := hequiv_mapPath_smul β h (Z.bdry TZ[i])
      have h4 : HEq (Y.mapPath h (β.mapPath (Z.bdry TZ[i])))
          (Y'.bdry (Sum.inr (h, ⟨i, hi'⟩))) := by
        change HEq (Y.mapPath h (β.mapPath (Z.bdry TZ[i]))) (Y.mapPath h (cellsβ[i]'hi').2)
        have hget : (cellsβ[i]'hi') = ⟨β.onV (Z.base TZ[i]), β.mapPath (Z.bdry TZ[i])⟩ :=
          List.getElem_map (f := fun c => (⟨β.onV (Z.base c), β.mapPath (Z.bdry c)⟩ :
            Σ v : Y.V, Path Y.toComplex1 v v))
        rw [hget]
      exact h2.trans (h3.trans h4)
    exact .trans (homotopic_of_heq (hbdry.trans (heq_castLoop hbase _).symm))
      (homotopic_castLoop hbase hcell)
  have hβ_null : ∀ (v : Z.V) (p : Path Z.toComplex1 v v),
      Homotopic Z.toComplex2 p (.nil v) →
      Homotopic Y'.toComplex2 (β.mapPath p) (.nil (β.onV v)) := by
    intro v p hp
    let β' : HEquivMap1 Z Y' :=
      { onV := β.onV
        onV_smul := β.onV_smul
        onE := β.onE
        onE_smul := fun h e => by
          dsimp only [Y']
          rw [attachHOrbits_mapPath_eq]
          exact β.onE_smul h e }
    have hβ'eq : ∀ {u w : Z.V} (q : Path Z.toComplex1 u w), β'.mapPath q = β.mapPath q := by
      intro u w q
      induction q with
      | nil _ => rfl
      | cons e dir hs q ih => cases dir <;> simp only [HEquivMap1.mapPath, ih]; rfl; rfl
    rw [← hβ'eq p]
    exact hequiv_mapPath_homotopic β' (fun c => by rw [hβ'eq]; exact hβ_cells c) hp
  -- Step 3b: Construct equivariant vertex homotopy pV : v → β(α(v))
  let SV := orbitSetoid Y.actV
  let repV : Y.V → Y.V := fun v => @Quotient.out _ SV (Quotient.mk SV v)
  have hrepV_eq : ∀ (h : H) (v : Y.V), repV (Y.actV.smul h v) = repV v := by
    intro h v; dsimp only [repV]; congr 1; exact Quotient.sound ⟨h, rfl⟩
  have hrepV_rel : ∀ v : Y.V, ∃ h : H, v = Y.actV.smul h (repV v) := fun v =>
    Quotient.exact (Quotient.out_eq (Quotient.mk SV v)).symm
  let hV : Y.V → H := fun v => Classical.choose (hrepV_rel v)
  have hhV : ∀ v : Y.V, v = Y.actV.smul (hV v) (repV v) := fun v =>
    Classical.choose_spec (hrepV_rel v)
  have hhV_smul : ∀ (h : H) (v : Y.V), hV (Y.actV.smul h v) = h * hV v := by
    intro h v
    apply Y.freeV _ _ (repV v)
    rw [← hrepV_eq h v, ← hhV (Y.actV.smul h v), hrepV_eq h v, act_mul_smul, ← hhV v]
  let pVRep : (v : Y.V) → Path Y.toComplex1 v (β.onV (α.onV v)) :=
    fun v => Classical.choice (hYconn v (β.onV (α.onV v)))
  let pV : (v : Y.V) → Path Y.toComplex1 v (β.onV (α.onV v)) := fun v =>
    have hs : Y.actV.smul (hV v) (repV v) = v := (hhV v).symm
    have ht : Y.actV.smul (hV v) (β.onV (α.onV (repV v))) = β.onV (α.onV v) := by
      rw [← β.onV_smul, ← α.onV_smul, ← hhV v]
    castEnd ht (castStart hs (Y.mapPath (hV v) (pVRep (repV v))))
  have hpV_smul : ∀ (h : H) (v : Y.V), HEq (pV (Y.actV.smul h v)) (Y.mapPath h (pV v)) := by
    intro h v
    have h1 : HEq (pV (Y.actV.smul h v))
        (Y.mapPath (hV (Y.actV.smul h v)) (pVRep (repV (Y.actV.smul h v)))) :=
      (heq_castEnd _ _).trans (heq_castStart _ _)
    have h2 : HEq (Y.mapPath (hV (Y.actV.smul h v)) (pVRep (repV (Y.actV.smul h v))))
        (Y.mapPath (h * hV v) (pVRep (repV v))) := by
      rw [hhV_smul h v, hrepV_eq h v]
    have h3 := mapPath_mul Y h (hV v) (pVRep (repV v))
    have hs : Y.actV.smul (hV v) (repV v) = v := (hhV v).symm
    have ht : Y.actV.smul (hV v) (β.onV (α.onV (repV v))) = β.onV (α.onV v) := by
      rw [← β.onV_smul, ← α.onV_smul, ← hhV v]
    have h4 : HEq (Y.mapPath h (Y.mapPath (hV v) (pVRep (repV v)))) (Y.mapPath h (pV v)) :=
      mapPath_heq Y h hs ht ((heq_castEnd _ _).trans (heq_castStart _ _)).symm
    exact h1.trans (h2.trans (h3.trans h4))
  -- Step 3b (cont.): Attach one H-orbit of 2-cells to Y' for each H-orbit of 1-cells in Y
  rcases Y.cocompactE with ⟨TY, hTY⟩
  let sqLoop : (e : Y.E) → Path Y.toComplex1 (Y.src e) (Y.src e) := fun e =>
    (Path.single e true).append
      ((pV (Y.tgt e)).append
        (((β.mapPath (α.onE e)).rev).append (pV (Y.src e)).rev))
  let cellsF : List (Σ v : Y'.V, Path Y'.toComplex1 v v) :=
    TY.map (fun e => ⟨Y.src e, sqLoop e⟩)
  let Y'' : HComplex2 H := attachHOrbits Y' cellsF
  have hY''cell : Y''.IsCellular := attachHOrbits_isCellular Y' hY'cell cellsF
  have hsq_smul : ∀ (h : H) (e : Y.E), HEq (sqLoop (Y.actE.smul h e)) (Y.mapPath h (sqLoop e)) := by
    intro h e
    dsimp only [sqLoop]
    rw [mapPath_append, mapPath_append, mapPath_append, mapPath_rev, mapPath_rev]
    have h1 := (mapPath_single Y h e true).symm
    have h2 : HEq (pV (Y.tgt (Y.actE.smul h e))) (Y.mapPath h (pV (Y.tgt e))) := by
      rw [Y.tgt_smul]; exact hpV_smul h (Y.tgt e)
    have hba_s : β.onV (α.onV (Y.src (Y.actE.smul h e))) =
        Y.actV.smul h (β.onV (α.onV (Y.src e))) := by
      rw [Y.src_smul, α.onV_smul, β.onV_smul]
    have hba_t : β.onV (α.onV (Y.tgt (Y.actE.smul h e))) =
        Y.actV.smul h (β.onV (α.onV (Y.tgt e))) := by
      rw [Y.tgt_smul, α.onV_smul, β.onV_smul]
    have h3 : HEq ((β.mapPath (α.onE (Y.actE.smul h e))).rev)
        ((Y.mapPath h (β.mapPath (α.onE e))).rev) := by
      have hb := hequiv_mapPath_heq β
        (by rw [Y.src_smul, α.onV_smul]) (by rw [Y.tgt_smul, α.onV_smul]) (α.onE_smul h e)
      exact heq_rev hba_s hba_t (hb.trans (hequiv_mapPath_smul β h (α.onE e)))
    have h4 : HEq ((pV (Y.src (Y.actE.smul h e))).rev)
        ((Y.mapPath h (pV (Y.src e))).rev) := by
      have hp : HEq (pV (Y.src (Y.actE.smul h e))) (Y.mapPath h (pV (Y.src e))) := by
        rw [Y.src_smul]; exact hpV_smul h (Y.src e)
      exact heq_rev (Y.src_smul h e) hba_s hp
    exact heq_append (Y.src_smul h e) (Y.tgt_smul h e) (Y.src_smul h e) h1
      (heq_append (Y.tgt_smul h e) hba_t (Y.src_smul h e) h2
        (heq_append hba_t hba_s (Y.src_smul h e) h3 h4))
  have hsq_null : ∀ e : Y.E, Homotopic Y''.toComplex2 (sqLoop e) (.nil (Y.src e)) := by
    intro e
    rcases hTY e with ⟨h, t, ht, rfl⟩
    rcases List.getElem_of_mem ht with ⟨i, hi, rfl⟩
    have hi' : i < cellsF.length := by simp [cellsF, hi]
    have hcell := Homotopic.cell (X := Y''.toComplex2) (Sum.inr (h, ⟨i, hi'⟩))
    have hbase : Y''.base (Sum.inr (h, ⟨i, hi'⟩)) = Y.src (Y.actE.smul h TY[i]) := by
      change Y.actV.smul h (cellsF[i]'hi').1 = Y.src (Y.actE.smul h TY[i])
      simp only [cellsF, List.getElem_map, Y.src_smul]
    have hbdry : HEq (sqLoop (Y.actE.smul h TY[i])) (Y''.bdry (Sum.inr (h, ⟨i, hi'⟩))) := by
      refine (hsq_smul h TY[i]).trans ?_
      change HEq (Y.mapPath h (sqLoop TY[i])) ((attachHOrbits Y cellsβ).mapPath h (cellsF[i]'hi').2)
      have hmap : (attachHOrbits Y cellsβ).mapPath h (cellsF[i]'hi').2 = Y.mapPath h (cellsF[i]'hi').2 :=
        attachHOrbits_mapPath_eq Y cellsβ h (cellsF[i]'hi').2
      rw [hmap]
      have hget : (cellsF[i]'hi') = ⟨Y.src TY[i], sqLoop TY[i]⟩ :=
        List.getElem_map (f := fun e => (⟨Y.src e, sqLoop e⟩ : Σ v : Y'.V, Path Y'.toComplex1 v v))
      rw [hget]; rfl
    exact .trans (homotopic_of_heq (hbdry.trans (heq_castLoop hbase _).symm))
      (homotopic_castLoop hbase hcell)
  -- Deduce edge homotopy for forward and backward steps
  have hedge_true : ∀ e : Y.E,
      Homotopic Y''.toComplex2 (Path.single e true)
        ((pV (Y.src e)).append ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)) := by
    intro e
    let q := (pV (Y.src e)).append ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)
    have h1 : Homotopic Y''.toComplex2 (Path.single e true) ((sqLoop e).append q) := by
      dsimp only [sqLoop, q]
      have hA : Homotopic Y''.toComplex2 (Path.single e true)
          ((Path.single e true).append (.nil (Y.tgt e))) := by
        have hpn : (Path.single (X := Y.toComplex1) e true).append (.nil (Y.tgt e)) =
            Path.single (X := Y.toComplex1) e true := path_append_nil _
        exact hpn.symm ▸ Homotopic.refl (X := Y''.toComplex2) (Path.single e true)
      have hB : Homotopic Y''.toComplex2 (.nil (Y.tgt e))
          ((pV (Y.tgt e)).append
            ((((β.mapPath (α.onE e)).rev).append
              (((pV (Y.src e)).rev).append (pV (Y.src e)))).append
              ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev))) := by
        have hstep1 : Homotopic Y''.toComplex2
            (((pV (Y.src e)).rev).append (pV (Y.src e))) (.nil (β.onV (α.onV (Y.src e)))) :=
          homotopic_rev_append_self (X := Y''.toComplex2) _
        have hstep2 : Homotopic Y''.toComplex2
            ((((β.mapPath (α.onE e)).rev).append
              (((pV (Y.src e)).rev).append (pV (Y.src e)))).append
              ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev))
            ((pV (Y.tgt e)).rev) := by
          have ha1 : Homotopic Y''.toComplex2
              ((((β.mapPath (α.onE e)).rev).append
                (((pV (Y.src e)).rev).append (pV (Y.src e)))).append
                ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev))
              ((((β.mapPath (α.onE e)).rev).append (.nil _)).append
                ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)) :=
            .congr (.congr (.refl _) hstep1) (.refl _)
          rw [path_append_nil] at ha1
          have ha2 : Homotopic Y''.toComplex2
              (((β.mapPath (α.onE e)).rev).append
                ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev))
              ((pV (Y.tgt e)).rev) := by
            rw [← path_append_assoc]
            exact .congr (homotopic_rev_append_self (X := Y''.toComplex2) _) (.refl _)
          exact .trans ha1 ha2
        have hstep3 : Homotopic Y''.toComplex2
            ((pV (Y.tgt e)).append
              ((((β.mapPath (α.onE e)).rev).append
                (((pV (Y.src e)).rev).append (pV (Y.src e)))).append
                ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)))
            ((pV (Y.tgt e)).append (pV (Y.tgt e)).rev) :=
          .congr (.refl _) hstep2
        exact .symm (.trans hstep3 (homotopic_append_rev_self (X := Y''.toComplex2) _))
      have hC := Homotopic.congr (X := Y''.toComplex2)
        (Homotopic.refl (X := Y''.toComplex2) (Path.single e true)) hB
      have hAC := Homotopic.trans hA hC
      have hassoc :
          (Path.single (X := Y.toComplex1) e true).append
            ((pV (Y.tgt e)).append
              ((((β.mapPath (α.onE e)).rev).append
                (((pV (Y.src e)).rev).append (pV (Y.src e)))).append
                ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev))) =
          ((Path.single (X := Y.toComplex1) e true).append
            ((pV (Y.tgt e)).append
              (((β.mapPath (α.onE e)).rev).append (pV (Y.src e)).rev))).append
            ((pV (Y.src e)).append ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)) := by
        simp only [path_append_assoc]
      exact hassoc ▸ hAC
    exact .trans h1 (.congr (hsq_null e) (Homotopic.refl (X := Y''.toComplex2) q))
  have hedge_false : ∀ e : Y.E,
      Homotopic Y''.toComplex2 (Path.single e false)
        ((pV (Y.tgt e)).append (((β.mapPath (α.onE e)).rev).append (pV (Y.src e)).rev)) := by
    intro e
    have h := homotopic_rev (X := Y''.toComplex2) (hedge_true e)
    have hrev :
        ((pV (Y.src e)).append ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)).rev =
        (pV (Y.tgt e)).append (((β.mapPath (α.onE e)).rev).append (pV (Y.src e)).rev) := by
      simp only [path_rev_append, path_rev_rev, path_append_assoc]
    exact hrev ▸ h
  -- Induct on any path ℓ : Path Y u v
  have hpath_hom : ∀ {u v : Y.V} (ℓ : Path Y.toComplex1 u v),
      Homotopic Y''.toComplex2 ℓ
        ((pV u).append ((β.mapPath (α.mapPath ℓ)).append (pV v).rev)) := by
    intro u v ℓ
    induction ℓ with
    | nil w =>
      simp only [HEquivMap1.mapPath, Path.append]
      exact .symm (homotopic_append_rev_self (X := Y''.toComplex2) (pV w))
    | cons e dir hs p ih =>
      cases dir with
      | true =>
        subst hs
        change Homotopic Y''.toComplex2 ((Path.single e true).append p) _
        have h1 : Homotopic Y''.toComplex2 ((Path.single e true).append p)
            (((pV (Y.src e)).append ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)).append
              ((pV (Y.tgt e)).append ((β.mapPath (α.mapPath p)).append (pV _).rev))) :=
          .congr (hedge_true e) ih
        have h2 : Homotopic Y''.toComplex2
            (((pV (Y.src e)).append ((β.mapPath (α.onE e)).append (pV (Y.tgt e)).rev)).append
              ((pV (Y.tgt e)).append ((β.mapPath (α.mapPath p)).append (pV _).rev)))
            ((pV (Y.src e)).append
              (((β.mapPath (α.onE e)).append (β.mapPath (α.mapPath p))).append (pV _).rev)) := by
          simp only [path_append_assoc]
          refine .congr (.refl _) (.congr (.refl _) ?_)
          rw [← path_append_assoc]
          exact .congr (homotopic_rev_append_self (X := Y''.toComplex2) (pV (Y.tgt e))) (.refl _)
        have h3 : ((β.mapPath (α.onE e)).append (β.mapPath (α.mapPath p))) =
            β.mapPath (α.mapPath (.cons e true rfl p)) := by
          simp only [HEquivMap1.mapPath, hequiv_mapPath_append]
        rw [h3] at h2
        exact .trans h1 h2
      | false =>
        subst hs
        change Homotopic Y''.toComplex2 ((Path.single e false).append p) _
        have h1 : Homotopic Y''.toComplex2 ((Path.single e false).append p)
            (((pV (Y.tgt e)).append (((β.mapPath (α.onE e)).rev).append (pV (Y.src e)).rev)).append
              ((pV (Y.src e)).append ((β.mapPath (α.mapPath p)).append (pV _).rev))) :=
          .congr (hedge_false e) ih
        have h2 : Homotopic Y''.toComplex2
            (((pV (Y.tgt e)).append (((β.mapPath (α.onE e)).rev).append (pV (Y.src e)).rev)).append
              ((pV (Y.src e)).append ((β.mapPath (α.mapPath p)).append (pV _).rev)))
            ((pV (Y.tgt e)).append
              ((((β.mapPath (α.onE e)).rev).append (β.mapPath (α.mapPath p))).append (pV _).rev)) := by
          simp only [path_append_assoc]
          refine .congr (.refl _) (.congr (.refl _) ?_)
          rw [← path_append_assoc]
          exact .congr (homotopic_rev_append_self (X := Y''.toComplex2) (pV (Y.src e))) (.refl _)
        have h3 : (((β.mapPath (α.onE e)).rev).append (β.mapPath (α.mapPath p))) =
            β.mapPath (α.mapPath (.cons e false rfl p)) := by
          simp only [HEquivMap1.mapPath, hequiv_mapPath_append, hequiv_mapPath_rev]
        rw [h3] at h2
        exact .trans h1 h2
  -- Step 3c: Simple connectivity of Y''
  have hY''sc : IsSimplyConnected Y''.toComplex2 := by
    refine ⟨hYconn, fun v ℓ => ?_⟩
    have h1 := hpath_hom ℓ
    have hZnull : Homotopic Z.toComplex2 (α.mapPath ℓ) (.nil (α.onV v)) :=
      hZsc.2 (α.onV v) (α.mapPath ℓ)
    have hY'null : Homotopic Y'.toComplex2 (β.mapPath (α.mapPath ℓ)) (.nil (β.onV (α.onV v))) :=
      hβ_null (α.onV v) (α.mapPath ℓ) hZnull
    have hY''null : Homotopic Y''.toComplex2 (β.mapPath (α.mapPath ℓ)) (.nil (β.onV (α.onV v))) :=
      homotopic_attachHOrbits Y' cellsF hY'null
    exact .trans h1 (homotopic_conjugate_nil (X := Y''.toComplex2) (pV v) hY''null)
  exact ⟨cellsβ, hY'cell, hβ_null, pV, cellsF, hpV_smul, hY''cell, fun v ℓ => hpath_hom ℓ, hY''sc⟩

private lemma homotopic_attachHOrbits_append {H : Type} [Group H] (Y : HComplex2 H)
    (c₁ c₂ : List (Σ v : Y.V, Path Y.toComplex1 v v))
    {u v : (attachHOrbits (attachHOrbits Y c₁) c₂).V}
    {p q : Path (attachHOrbits (attachHOrbits Y c₁) c₂).toComplex1 u v}
    (h : Homotopic (attachHOrbits (attachHOrbits Y c₁) c₂).toComplex2 p q) :
    Homotopic (attachHOrbits Y (c₁ ++ c₂)).toComplex2 p q := by
  induction h with
  | refl _ => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congr _ _ ih₁ ih₂ => exact .congr ih₁ ih₂
  | backtrack dir => exact .backtrack dir
  | cell c =>
    cases c with
    | inl c' =>
      cases c' with
      | inl c₀ => exact Homotopic.cell (X := (attachHOrbits Y (c₁ ++ c₂)).toComplex2) (Sum.inl c₀)
      | inr p₁ =>
        have hi : p₁.2.1 < (c₁ ++ c₂).length := by simp [List.length_append]; omega
        have hcell := Homotopic.cell (X := (attachHOrbits Y (c₁ ++ c₂)).toComplex2)
          (Sum.inr (p₁.1, ⟨p₁.2.1, hi⟩))
        have hb : (attachHOrbits Y (c₁ ++ c₂)).base (Sum.inr (p₁.1, ⟨p₁.2.1, hi⟩)) =
            (attachHOrbits (attachHOrbits Y c₁) c₂).base (Sum.inl (Sum.inr p₁)) := by
          change Y.actV.smul p₁.1 ((c₁ ++ c₂)[p₁.2.1]'hi).1 = Y.actV.smul p₁.1 (c₁[p₁.2]).1
          rw [List.getElem_append_left p₁.2.isLt]; rfl
        have hbd : HEq ((attachHOrbits Y (c₁ ++ c₂)).bdry (Sum.inr (p₁.1, ⟨p₁.2.1, hi⟩)))
            ((attachHOrbits (attachHOrbits Y c₁) c₂).bdry (Sum.inl (Sum.inr p₁))) := by
          change HEq (Y.mapPath p₁.1 ((c₁ ++ c₂)[p₁.2.1]'hi).2) (Y.mapPath p₁.1 (c₁[p₁.2]).2)
          rw [List.getElem_append_left p₁.2.isLt]; rfl
        exact .trans (homotopic_of_heq (hbd.symm.trans (heq_castLoop hb _).symm))
          (homotopic_castLoop hb hcell)
    | inr p₂ =>
      have hi : c₁.length + p₂.2.1 < (c₁ ++ c₂).length := by
        rw [List.length_append]
        exact Nat.add_lt_add_left p₂.2.isLt c₁.length
      have hcell := Homotopic.cell (X := (attachHOrbits Y (c₁ ++ c₂)).toComplex2)
        (Sum.inr (p₂.1, ⟨c₁.length + p₂.2.1, hi⟩))
      have hge : c₁.length ≤ c₁.length + p₂.2.1 := Nat.le_add_right _ _
      have hget : (c₁ ++ c₂)[c₁.length + p₂.2.1]'hi = c₂[p₂.2.1]'p₂.2.isLt := by
        rw [List.getElem_append_right hge]
        congr 1
        exact Nat.add_sub_cancel_left c₁.length p₂.2.1
      have hb : (attachHOrbits Y (c₁ ++ c₂)).base (Sum.inr (p₂.1, ⟨c₁.length + p₂.2.1, hi⟩)) =
          (attachHOrbits (attachHOrbits Y c₁) c₂).base (Sum.inr p₂) := by
        change Y.actV.smul p₂.1 ((c₁ ++ c₂)[c₁.length + p₂.2.1]'hi).1 = Y.actV.smul p₂.1 (c₂[p₂.2.1]'p₂.2.isLt).1
        rw [hget]
      have hbd : HEq ((attachHOrbits Y (c₁ ++ c₂)).bdry (Sum.inr (p₂.1, ⟨c₁.length + p₂.2.1, hi⟩)))
          ((attachHOrbits (attachHOrbits Y c₁) c₂).bdry (Sum.inr p₂)) := by
        change HEq (Y.mapPath p₂.1 ((c₁ ++ c₂)[c₁.length + p₂.2.1]'hi).2)
          ((attachHOrbits Y c₁).mapPath p₂.1 (c₂[p₂.2.1]'p₂.2.isLt).2)
        rw [attachHOrbits_mapPath_eq, hget]; rfl
      exact .trans (homotopic_of_heq (hbd.symm.trans (heq_castLoop hb _).symm))
        (homotopic_castLoop hb hcell)

private theorem part4 (H : Type) [Group H] (hfp : IsFinitelyPresented H)
    (Y : HComplex2 H) (hYne : Nonempty Y.V) (hYcell : Y.IsCellular)
    (hYconn : IsConnected Y.toComplex2) :
    ∃ newCells : List (Σ v : Y.V, Path Y.toComplex1 v v),
      (attachHOrbits Y newCells).IsCellular ∧
      IsSimplyConnected (attachHOrbits Y newCells).toComplex2 := by
  rcases part1 H hfp with ⟨Z, hZne, hZcell, hZsc⟩
  rcases part2 H Y Z hYne hZne hYconn hZsc.1 with ⟨⟨α⟩, ⟨β⟩⟩
  rcases part3 H Y Z hYcell hZcell hYconn hZsc α β with
    ⟨cellsβ, _, _, _, cellsF, _, _, _, hY''sc⟩
  let cellsF' : List (Σ v : Y.V, Path Y.toComplex1 v v) := cellsF
  refine ⟨cellsβ ++ cellsF', attachHOrbits_isCellular Y hYcell (cellsβ ++ cellsF'), ?_⟩
  exact ⟨hYconn, fun v ℓ => homotopic_attachHOrbits_append Y cellsβ cellsF' (hY''sc.2 v ℓ)⟩

end OMA.P_mo_503410

theorem OMA.solution : type_of% @OMA.S_mo_503410.main :=
  ⟨OMA.P_mo_503410.part1,
   OMA.P_mo_503410.part2,
   OMA.P_mo_503410.part3,
   OMA.P_mo_503410.part4⟩
