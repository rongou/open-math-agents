import OMAStatements.S_mo_264588
import Mathlib.Tactic
import Mathlib.Logic.Denumerable

/-
Crux: for every A : SimplicialAbGroup, the following six identities hold:
∀ (n i j : Nat) (x : WbarTuple A (n + 2)), i ≤ j → j ≤ n + 1 →
  wbarFace A n i (wbarFace A (n + 1) (j + 1) x) =
    wbarFace A n j (wbarFace A (n + 1) i x);
∀ (n i j : Nat) (x : WbarTuple A n), i ≤ j → j ≤ n →
  wbarDeg A (n + 1) (j + 1) (wbarDeg A n i x) =
    wbarDeg A (n + 1) i (wbarDeg A n j x);
∀ (n i j : Nat) (x : WbarTuple A (n + 1)), i < j → j ≤ n + 1 →
  wbarFace A (n + 1) i (wbarDeg A (n + 1) j x) =
    wbarDeg A n (j - 1) (wbarFace A n i x);
∀ (n j : Nat) (x : WbarTuple A n), j ≤ n →
  wbarFace A n j (wbarDeg A n j x) = x;
∀ (n j : Nat) (x : WbarTuple A n), j ≤ n →
  wbarFace A n (j + 1) (wbarDeg A n j x) = x;
∀ (n i j : Nat) (x : WbarTuple A (n + 1)), j + 1 < i → i ≤ n + 2 →
  wbarFace A (n + 1) i (wbarDeg A (n + 1) j x) =
    wbarDeg A n j (wbarFace A n (i - 1) x).
-/

open OMA.S_mo_264588

namespace Mo264588

private theorem wbarFF (A : SimplicialAbGroup) :
    ∀ n i j (x : WbarTuple A (n + 2)), i ≤ j → j ≤ n + 1 →
    wbarFace A n i (wbarFace A (n + 1) (j + 1) x) =
      wbarFace A n j (wbarFace A (n + 1) i x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i j x hij hj
    obtain ⟨a, b, c, t⟩ := x
    rcases i with _ | _ | i
    · rcases j with _ | _ | j <;> rfl
    · rcases j with _ | _ | j
      · omega
      · simp only [wbarFace]
        congr 1
        rw [(A.face_hom n 0 (by omega)).2, A.sset.face_face n 0 0 a (by omega) (by omega),
          (A.ab n).add_assoc]
      · simp only [wbarFace]
        congr 1
        rw [(A.face_hom n (j + 1) (by omega)).2,
          A.sset.face_face n 0 (j + 1) a (by omega) (by omega)]
    · rcases j with _ | _ | j
      · omega
      · omega
      · simp only [wbarFace]
        exact Prod.ext (A.sset.face_face n (i + 1) (j + 1) a (by omega) (by omega))
          (ih (i + 1) (j + 1) (b, c, t) (by omega) (by omega))

private theorem wbarDD (A : SimplicialAbGroup) :
    ∀ n i j (x : WbarTuple A n), i ≤ j → j ≤ n →
    wbarDeg A (n + 1) (j + 1) (wbarDeg A n i x) =
      wbarDeg A (n + 1) i (wbarDeg A n j x) := by
  intro n
  induction n with
  | zero =>
    intro i j x hij hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    cases x
    simp only [wbarDeg, (A.deg_hom 0 0 (by omega)).1] <;> rfl
  | succ n ih =>
    intro i j x hij hj
    obtain ⟨a, t⟩ := x
    cases i with
    | zero => simp only [wbarDeg, (A.deg_hom (n + 1) j (by omega)).1] <;> rfl
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        simp only [wbarDeg]
        exact Prod.ext (A.sset.deg_deg n i j a (by omega) (by omega))
          (ih i j t (by omega) (by omega))

private theorem wbarFDlt (A : SimplicialAbGroup) :
    ∀ n i j (x : WbarTuple A (n + 1)), i < j → j ≤ n + 1 →
    wbarFace A (n + 1) i (wbarDeg A (n + 1) j x) =
      wbarDeg A n (j - 1) (wbarFace A n i x) := by
  intro n
  induction n with
  | zero =>
    intro i j x hij hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    obtain ⟨a, t⟩ := x
    rfl
  | succ n ih =>
    intro i j x hij hj
    obtain ⟨a, b, t⟩ := x
    rcases i with _ | _ | i
    · cases j with
      | zero => omega
      | succ j => rfl
    · rcases j with _ | _ | j
      · omega
      · omega
      · simp only [wbarFace, wbarDeg]
        congr 1
        rw [A.sset.face_deg_lt n 0 (j + 1) a (by omega) (by omega),
          (A.deg_hom n j (by omega)).2, Nat.add_sub_cancel]
    · rcases j with _ | _ | j
      · omega
      · omega
      · simp only [wbarFace, wbarDeg]
        exact Prod.ext (A.sset.face_deg_lt n (i + 1) (j + 1) a (by omega) (by omega))
          (ih (i + 1) (j + 1) (b, t) (by omega) (by omega))

private theorem wbarFDeq (A : SimplicialAbGroup) :
    ∀ n j (x : WbarTuple A n), j ≤ n → wbarFace A n j (wbarDeg A n j x) = x := by
  intro n
  induction n with
  | zero => intro j x hj; cases x; rfl
  | succ n ih =>
    intro j x hj
    obtain ⟨a, t⟩ := x
    rcases j with _ | _ | j
    · rfl
    · cases n with
      | zero =>
        cases t
        simp only [wbarFace, wbarDeg, A.sset.face_deg_eq 0 0 a (by omega), (A.ab 0).add_zero] <;> rfl
      | succ n =>
        simp only [wbarFace, wbarDeg, A.sset.face_deg_eq (n + 1) 0 a (by omega),
          (A.ab (n + 1)).add_zero] <;> rfl
    · simp only [wbarFace, wbarDeg]
      exact Prod.ext (A.sset.face_deg_eq n (j + 1) a (by omega))
        (ih (j + 1) t (by omega))

private theorem wbarFDsucc (A : SimplicialAbGroup) :
    ∀ n j (x : WbarTuple A n), j ≤ n → wbarFace A n (j + 1) (wbarDeg A n j x) = x := by
  intro n
  induction n with
  | zero => intro j x hj; cases x; rfl
  | succ n ih =>
    intro j x hj
    obtain ⟨a, t⟩ := x
    cases j with
    | zero =>
      simp only [wbarFace, wbarDeg, (A.face_hom n 0 (by omega)).1, (A.ab n).zero_add] <;> rfl
    | succ j =>
      simp only [wbarFace, wbarDeg]
      exact Prod.ext (A.sset.face_deg_succ n j a (by omega)) (ih j t (by omega))

private theorem wbarFDgt (A : SimplicialAbGroup) :
    ∀ n i j (x : WbarTuple A (n + 1)), j + 1 < i → i ≤ n + 2 →
    wbarFace A (n + 1) i (wbarDeg A (n + 1) j x) =
      wbarDeg A n j (wbarFace A n (i - 1) x) := by
  intro n
  induction n with
  | zero =>
    intro i j x hij hi
    obtain rfl : i = 2 := by omega
    obtain rfl : j = 0 := by omega
    simp only [wbarDeg, wbarFace, (A.face_hom 0 1 (by omega)).1] <;> rfl
  | succ n ih =>
    intro i j x hij hi
    obtain ⟨a, b, t⟩ := x
    rcases i with _ | _ | i
    · omega
    · omega
    · cases j with
      | zero =>
        simp only [wbarDeg, wbarFace, (A.face_hom (n + 1) (i + 1) (by omega)).1,
          Nat.add_sub_cancel] <;> rfl
      | succ j =>
        cases i with
        | zero => omega
        | succ i =>
          simp only [wbarDeg, wbarFace]
          exact Prod.ext (A.sset.face_deg_gt n (i + 2) j a (by omega) (by omega))
            (ih (i + 2) j (b, t) (by omega) (by omega))

private def wbarSet (A : SimplicialAbGroup) : SimplicialSetOn (WbarTuple A) where
  face := wbarFace A
  deg := wbarDeg A
  face_face := wbarFF A
  deg_deg := wbarDD A
  face_deg_lt := wbarFDlt A
  face_deg_eq := wbarFDeq A
  face_deg_succ := wbarFDsucc A
  face_deg_gt := wbarFDgt A
private def asGroup {T : Type} (g : GroupData T) : Group T where
  one := g.one
  mul := g.mul
  inv := g.inv
  mul_assoc := g.mul_assoc
  one_mul := g.one_mul
  mul_one := g.mul_one
  inv_mul_cancel := g.inv_mul

private def asAbGroup {T : Type} (g : AbGroupData T) : AddCommGroup T :=
  letI : Zero T := ⟨g.zero⟩
  letI : Add T := ⟨g.add⟩
  letI : Neg T := ⟨g.neg⟩
  { zero := g.zero
    add := g.add
    neg := g.neg
    add_assoc := g.add_assoc
    zero_add := g.zero_add
    add_zero := g.add_zero
    neg_add_cancel := g.neg_add
    add_comm := g.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

private def abAsGroup {T : Type} (g : AbGroupData T) : GroupData T :=
  ⟨g.zero, g.add, g.neg, g.add_assoc, g.zero_add, g.add_zero, g.neg_add, g.add_neg⟩

private theorem homInv {T U : Type} {g : GroupData T} {h : GroupData U}
    {f : T → U} (hf : IsGroupHom g h f) (x : T) : f (g.inv x) = h.inv (f x) := by
  letI := asGroup g
  letI := asGroup h
  let hom : T →* U := { toFun := f, map_one' := hf.1, map_mul' := hf.2 }
  exact map_inv hom x

private theorem inclAdd {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (n : Nat) (x y : A.Obj n) :
    ext.incl n ((A.ab n).add x y) = (E.grp n).mul (ext.incl n x) (ext.incl n y) :=
  (ext.incl_hom n).2 x y

private theorem inclNeg {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) (n : Nat) (x : A.Obj n) :
    ext.incl n ((A.ab n).neg x) = (E.grp n).inv (ext.incl n x) :=
  homInv (g := abAsGroup (A.ab n)) (ext.incl_hom n) x

private theorem factorExists {A : SimplicialAbGroup} {E G : SimplicialGroup}
    (ext : SimplicialCentralExt A E G) {n : Nat} (x y : E.Obj n)
    (hxy : ext.proj n x = ext.proj n y) :
    ∃ a : A.Obj n, (E.grp n).mul (ext.incl n a) y = x := by
  obtain ⟨a, ha⟩ := (ext.exact_ker n _).1 (show
      ext.proj n ((E.grp n).mul x ((E.grp n).inv y)) = (G.grp n).one by
    rw [(ext.proj_hom n).2, homInv (ext.proj_hom n), hxy, (G.grp n).mul_inv])
  exact ⟨a, by rw [ha, (E.grp n).mul_assoc, (E.grp n).inv_mul, (E.grp n).mul_one]⟩

private theorem factorFormula {T : Type} (g : GroupData T) {a x y : T}
    (h : g.mul a y = x) : a = g.mul x (g.inv y) := by
  rw [← h, g.mul_assoc, g.mul_inv, g.mul_one]

private theorem formulaFactor {T : Type} (g : GroupData T) {a x y : T}
    (h : a = g.mul x (g.inv y)) : g.mul a y = x := by
  rw [h, g.mul_assoc, g.inv_mul, g.mul_one]

private theorem tauFactors {A : SimplicialAbGroup} {E G : SimplicialGroup}
    {ext : SimplicialCentralExt A E G} (pcs : PseudoCrossSection ext)
    (n : Nat) (g : G.Obj (n + 1)) :
    ∃ a, (E.grp n).mul (ext.incl n a) (E.sset.face n 0 (pcs.sec (n + 1) g)) =
      pcs.sec n (G.sset.face n 0 g) := by
  apply factorExists ext
  rw [pcs.sec_proj, ← ext.proj_face n 0 (by omega), pcs.sec_proj]

private theorem tauTwisting {A : SimplicialAbGroup} {E G : SimplicialGroup}
    {ext : SimplicialCentralExt A E G} (pcs : PseudoCrossSection ext)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (ht : ∀ n g, (E.grp n).mul (ext.incl n (tau n g)) (E.sset.face n 0 (pcs.sec (n + 1) g)) =
      pcs.sec n (G.sset.face n 0 g)) :
    IsTwistingFunction A G tau ∧ ∀ n (g : G.Obj n),
      tau n (G.sset.deg n 0 g) = (A.ab n).zero := by
  have hzero (n : Nat) (g : G.Obj n) : tau n (G.sset.deg n 0 g) = (A.ab n).zero := by
    have h := ht n (G.sset.deg n 0 g)
    rw [← pcs.sec_deg n 0 (by omega), E.sset.face_deg_eq n 0 _ (by omega),
      G.sset.face_deg_eq n 0 _ (by omega)] at h
    apply ext.incl_inj n
    rw [(ext.incl_hom n).1, factorFormula (E.grp n) h, (E.grp n).mul_inv]
  refine ⟨⟨?_, ?_, fun n => hzero (n + 1), ?_⟩, hzero⟩
  · intro n g
    have h := congrArg (E.sset.face n 0) (ht (n + 1) g)
    rw [(E.face_hom n 0 (by omega)).2, ext.incl_face n 0 (by omega),
      ← E.sset.face_face n 0 0 _ (by omega) (by omega),
      pcs.sec_face_succ (n + 1) 0 (by omega)] at h
    apply ext.incl_inj n
    rw [inclAdd]
    let y := E.sset.face n 0 (pcs.sec (n + 1) (G.sset.face (n + 1) 1 g))
    have heq : (E.grp n).mul
        ((E.grp n).mul (ext.incl n (A.sset.face n 0 (tau (n + 1) g)))
          (ext.incl n (tau n (G.sset.face (n + 1) 0 g)))) y =
        (E.grp n).mul (ext.incl n (tau n (G.sset.face (n + 1) 1 g))) y := by
      rw [(E.grp n).mul_assoc]
      letI := asGroup (E.grp n)
      have hc : Commute (ext.incl n (A.sset.face n 0 (tau (n + 1) g)))
          (ext.incl n (tau n (G.sset.face (n + 1) 0 g))) := ext.incl_central n _ _
      change _ * (_ * y) = _ * y
      rw [← mul_assoc, hc.eq, mul_assoc]
      change (E.grp n).mul _ ((E.grp n).mul _ y) = (E.grp n).mul _ y
      rw [show (E.grp n).mul (ext.incl n (A.sset.face n 0 (tau (n + 1) g))) y =
        _ from h, ht, ← G.sset.face_face n 0 0 _ (by omega) (by omega)]
      exact (ht n (G.sset.face (n + 1) 1 g)).symm
    letI := asGroup (E.grp n)
    exact mul_right_cancel (b := y) heq
  · intro n i hi g
    have h := congrArg (E.sset.face n (i + 1)) (ht (n + 1) g)
    rw [(E.face_hom n (i + 1) (by omega)).2, ext.incl_face n (i + 1) (by omega),
      ← E.sset.face_face n 0 (i + 1) _ (by omega) (by omega),
      pcs.sec_face_succ (n + 1) (i + 1) (by omega),
      pcs.sec_face_succ n i hi,
      ← G.sset.face_face n 0 (i + 1) _ (by omega) (by omega)] at h
    apply ext.incl_inj n
    letI := asGroup (E.grp n)
    exact mul_right_cancel (h.trans (ht n (G.sset.face (n + 1) (i + 2) g)).symm)
  · intro n j hj g
    have h := congrArg (E.sset.deg n j) (ht n g)
    have he := E.sset.face_deg_lt n 0 (j + 1) (pcs.sec (n + 1) g) (by omega) (by omega)
    have hg := G.sset.face_deg_lt n 0 (j + 1) g (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at he hg
    rw [(E.deg_hom n j hj).2, ext.incl_deg n j hj, ← he,
      pcs.sec_deg (n + 1) (j + 1) (by omega),
      pcs.sec_deg n j hj,
      ← hg] at h
    apply ext.incl_inj (n + 1)
    letI := asGroup (E.grp (n + 1))
    exact mul_right_cancel ((ht (n + 1) (G.sset.deg (n + 1) (j + 1) g)).trans h.symm)

private theorem twMapFace (A : SimplicialAbGroup) (G : SimplicialGroup)
    (t : (n : Nat) → G.Obj (n + 1) → A.Obj n) (ht : IsTwistingFunction A G t) :
    ∀ n i (x : G.Obj (n + 1)), i ≤ n + 1 →
    twistingToWbar A G t n (G.sset.face n i x) =
      wbarFace A n i (twistingToWbar A G t (n + 1) x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro i x hi
    rcases i with _ | _ | i
    · rfl
    · simp only [twistingToWbar, wbarFace]
      exact Prod.ext (ht.1 n x).symm
        (congrArg (twistingToWbar A G t n) (G.sset.face_face n 0 0 x (by omega) (by omega)))
    · simp only [twistingToWbar, wbarFace]
      exact Prod.ext (ht.2.1 n i (by omega) x).symm
        ((congrArg (twistingToWbar A G t n)
          (G.sset.face_face n 0 (i + 1) x (by omega) (by omega))).trans
          (ih (i + 1) (G.sset.face (n + 1) 0 x) (by omega)))

private theorem twMapDeg (A : SimplicialAbGroup) (G : SimplicialGroup)
    (t : (n : Nat) → G.Obj (n + 1) → A.Obj n) (ht : IsTwistingFunction A G t)
    (hz : ∀ n (x : G.Obj n), t n (G.sset.deg n 0 x) = (A.ab n).zero) :
    ∀ n j (x : G.Obj n), j ≤ n →
    twistingToWbar A G t (n + 1) (G.sset.deg n j x) =
      wbarDeg A n j (twistingToWbar A G t n x) := by
  intro n
  induction n with
  | zero =>
    intro j x hj
    obtain rfl : j = 0 := by omega
    exact Prod.ext (hz 0 x) rfl
  | succ n ih =>
    intro j x hj
    cases j with
    | zero =>
      simp only [twistingToWbar, wbarDeg, hz, G.sset.face_deg_eq (n + 1) 0 x (by omega)] <;> rfl
    | succ j =>
      simp only [twistingToWbar, wbarDeg]
      exact Prod.ext (ht.2.2.2 n j (by omega) x)
        ((congrArg (twistingToWbar A G t (n + 1)) (G.sset.face_deg_lt n 0 (j + 1) x
          (by omega) (by omega))).trans (ih j (G.sset.face n 0 x) (by omega)))

private theorem secCocycle {A : SimplicialAbGroup} {E G : SimplicialGroup}
    {ext : SimplicialCentralExt A E G} (pcs : PseudoCrossSection ext)
    (n : Nat) (c : G.Obj n → G.Obj n → A.Obj n)
    (hc : ∀ g h, (E.grp n).mul (ext.incl n (c g h)) (pcs.sec n ((G.grp n).mul g h)) =
      (E.grp n).mul (pcs.sec n g) (pcs.sec n h)) :
    IsNorm2Cocycle (G.grp n) (A.ab n) c := by
  constructor
  · intro x
    constructor
    · have h := hc (G.grp n).one x
      rw [(G.grp n).one_mul, pcs.sec_one, (E.grp n).one_mul] at h
      apply ext.incl_inj n
      rw [(ext.incl_hom n).1, factorFormula (E.grp n) h, (E.grp n).mul_inv]
    · have h := hc x (G.grp n).one
      rw [(G.grp n).mul_one, pcs.sec_one, (E.grp n).mul_one] at h
      apply ext.incl_inj n
      rw [(ext.incl_hom n).1, factorFormula (E.grp n) h, (E.grp n).mul_inv]
  · intro x y z
    apply ext.incl_inj n
    simp only [inclAdd]
    letI := asGroup (G.grp n)
    letI := asGroup (E.grp n)
    let s := pcs.sec n
    let C := fun x y => ext.incl n (c x y)
    have H (x y) : C x y * s (x * y) = s x * s y := hc x y
    change C x y * C (x * y) z = C y z * C x (y * z)
    apply mul_right_cancel (b := s (x * (y * z)))
    have hcentral : Commute (C y z) (s x) := ext.incl_central n _ _
    calc
      (C x y * C (x * y) z) * s (x * (y * z)) = (s x * s y) * s z := by
        rw [← mul_assoc x y z, mul_assoc, H, ← mul_assoc, H]
      _ = (C y z * C x (y * z)) * s (x * (y * z)) := by
        rw [mul_assoc, mul_assoc (C y z), H, ← mul_assoc (C y z), hcentral.eq,
          mul_assoc (s x), H]

private theorem facesCocycle {A : SimplicialAbGroup} {E G : SimplicialGroup}
    {ext : SimplicialCentralExt A E G} (pcs : PseudoCrossSection ext)
    (c : (n : Nat) → G.Obj n → G.Obj n → A.Obj n)
    (tau : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (hc : ∀ n g h, (E.grp n).mul (ext.incl n (c n g h)) (pcs.sec n ((G.grp n).mul g h)) =
      (E.grp n).mul (pcs.sec n g) (pcs.sec n h))
    (ht : ∀ n g, (E.grp n).mul (ext.incl n (tau n g)) (E.sset.face n 0 (pcs.sec (n + 1) g)) =
      pcs.sec n (G.sset.face n 0 g))
    (n : Nat) (g h : G.Obj (n + 1)) :
    A.sset.face n 0 (c (n + 1) g h) =
      (A.ab n).add (c n (G.sset.face n 0 g) (G.sset.face n 0 h))
        ((A.ab n).add (tau n ((G.grp (n + 1)).mul g h))
          ((A.ab n).add ((A.ab n).neg (tau n g)) ((A.ab n).neg (tau n h)))) := by
  apply ext.incl_inj n
  simp only [inclAdd, inclNeg, ← ext.incl_face n 0 (by omega)]
  letI := asGroup (E.grp n)
  let prod := (G.grp (n + 1)).mul g h
  let D := fun x => E.sset.face n 0 (pcs.sec (n + 1) x)
  let S := fun x => pcs.sec n (G.sset.face n 0 x)
  let T := fun x => ext.incl n (tau n x)
  let c0 := ext.incl n (c n (G.sset.face n 0 g) (G.sset.face n 0 h))
  let cd := E.sset.face n 0 (ext.incl (n + 1) (c (n + 1) g h))
  have H (x) : T x * D x = S x := ht n x
  have H0 : c0 * S prod = S g * S h := by
    unfold S prod
    rw [(G.face_hom n 0 (by omega)).2]
    exact hc n (G.sset.face n 0 g) (G.sset.face n 0 h)
  have Hd : cd * D prod = D g * D h := by
    have hh := congrArg (E.sset.face n 0) (hc (n + 1) g h)
    simp only [(E.face_hom n 0 (by omega)).2] at hh
    exact hh
  have hcentral : Commute (D g) (T h) := (show Commute (T h) (D g) from
    ext.incl_central n _ _).symm
  have Hsum : (T g * T h) * cd = c0 * T prod := by
    apply mul_right_cancel (b := D prod)
    calc
      ((T g * T h) * cd) * D prod = (T g * T h) * (D g * D h) := by rw [mul_assoc, Hd]
      _ = (T g * D g) * (T h * D h) := (hcentral.mul_mul_mul_comm (T g) (D h)).symm
      _ = c0 * S prod := by rw [H, H, H0]
      _ = (c0 * T prod) * D prod := by rw [mul_assoc, H]
  have Hcomm (x) (a : E.Obj n) : Commute (T x) a := ext.incl_central n _ _
  change cd = c0 * (T prod * ((T g)⁻¹ * (T h)⁻¹))
  calc
    cd = (T g * T h)⁻¹ * (c0 * T prod) := by rw [← Hsum, inv_mul_cancel_left]
    _ = (c0 * T prod) * (T g * T h)⁻¹ :=
      ((Hcomm g _).mul_left (Hcomm h _)).inv_left.eq
    _ = c0 * (T prod * ((T g)⁻¹ * (T h)⁻¹)) := by
      rw [mul_inv_rev, mul_assoc, ((Hcomm h (T g)).inv_inv).eq]

private theorem tauChange {A : SimplicialAbGroup} {E G : SimplicialGroup}
    {ext : SimplicialCentralExt A E G} (pcs pcs' : PseudoCrossSection ext)
    (u : (n : Nat) → G.Obj n → A.Obj n)
    (tau tau' : (n : Nat) → G.Obj (n + 1) → A.Obj n)
    (hu : ∀ n g, (E.grp n).mul (ext.incl n (u n g)) (pcs.sec n g) = pcs'.sec n g)
    (ht : ∀ n g, (E.grp n).mul (ext.incl n (tau n g)) (E.sset.face n 0 (pcs.sec (n + 1) g)) =
      pcs.sec n (G.sset.face n 0 g))
    (ht' : ∀ n g, (E.grp n).mul (ext.incl n (tau' n g)) (E.sset.face n 0 (pcs'.sec (n + 1) g)) =
      pcs'.sec n (G.sset.face n 0 g))
    (n : Nat) (g : G.Obj (n + 1)) :
    (A.ab n).add (tau' n g) ((A.ab n).neg (tau n g)) =
      (A.ab n).add (u n (G.sset.face n 0 g))
        ((A.ab n).neg (A.sset.face n 0 (u (n + 1) g))) := by
  apply ext.incl_inj n
  simp only [inclAdd, inclNeg, ← ext.incl_face n 0 (by omega)]
  letI := asGroup (E.grp n)
  let T := ext.incl n (tau n g)
  let T' := ext.incl n (tau' n g)
  let D := E.sset.face n 0 (pcs.sec (n + 1) g)
  let D' := E.sset.face n 0 (pcs'.sec (n + 1) g)
  let U := ext.incl n (u n (G.sset.face n 0 g))
  let V := E.sset.face n 0 (ext.incl (n + 1) (u (n + 1) g))
  have Hv : V * D = D' := by
    have hh := congrArg (E.sset.face n 0) (hu (n + 1) g)
    simp only [(E.face_hom n 0 (by omega)).2] at hh
    exact hh
  have Hd : T * D = pcs.sec n (G.sset.face n 0 g) := ht n g
  have Hd' : T' * D' = pcs'.sec n (G.sset.face n 0 g) := ht' n g
  have H := show T' * V = U * T from mul_right_cancel (b := D) (by
    rw [mul_assoc, mul_assoc U, Hv, Hd', Hd]
    exact (hu n (G.sset.face n 0 g)).symm)
  have Hcomm : Commute T V := ext.incl_central n _ _
  change T' * T⁻¹ = U * V⁻¹
  calc
    T' * T⁻¹ = (T' * V) * (V⁻¹ * T⁻¹) := by group
    _ = (U * T) * (V⁻¹ * T⁻¹) := by rw [H]
    _ = U * V⁻¹ := by
      rw [← mul_assoc, mul_assoc U, Hcomm.inv_right.eq, ← mul_assoc]
      group

private abbrev dF := deltaFaceMap
private abbrev dD := deltaDegMap

private theorem fMono (i : Nat) : Monotone (dF i) := by
  intro a b h
  unfold dF deltaFaceMap
  split_ifs <;> omega

private theorem dMono (i : Nat) : Monotone (dD i) := by
  intro a b h
  unfold dD deltaDegMap
  split_ifs <;> omega

private theorem fBound {n a : Nat} (i : Nat) (h : a ≤ n) : dF i a ≤ n + 1 := by
  unfold dF deltaFaceMap
  split_ifs <;> omega

private theorem dBound {n a j : Nat} (hj : j ≤ n) (h : a ≤ n + 1) : dD j a ≤ n := by
  unfold dD deltaDegMap
  split_ifs <;> omega

private theorem vertexFF {i j : Nat} (h : i ≤ j) (x : Nat) :
    dF (j + 1) (dF i x) = dF i (dF j x) := by
  unfold dF deltaFaceMap
  split_ifs <;> omega

private theorem vertexDD {i j : Nat} (h : i ≤ j) (x : Nat) :
    dD i (dD (j + 1) x) = dD j (dD i x) := by
  unfold dD deltaDegMap
  split_ifs <;> omega

private theorem vertexFDlt {i j : Nat} (h : i < j) (x : Nat) :
    dD j (dF i x) = dF i (dD (j - 1) x) := by
  unfold dF dD deltaFaceMap deltaDegMap
  split_ifs <;> omega

private theorem vertexFDeq (j x : Nat) : dD j (dF j x) = x := by
  unfold dF dD deltaFaceMap deltaDegMap
  split_ifs <;> omega

private theorem vertexFDsucc (j x : Nat) : dD j (dF (j + 1) x) = x := by
  unfold dF dD deltaFaceMap deltaDegMap
  split_ifs <;> omega

private theorem vertexFDgt {i j : Nat} (h : j + 1 < i) (x : Nat) :
    dD j (dF i x) = dF (i - 1) (dD j x) := by
  unfold dF dD deltaFaceMap deltaDegMap
  split_ifs <;> omega

private theorem fZero (x : Nat) : dF 0 x = x + 1 := by simp [dF, deltaFaceMap]

private theorem fSuccZero (i : Nat) : dF (i + 1) 0 = 0 := by simp [dF, deltaFaceMap]

private theorem fSucc (i x : Nat) : dF (i + 1) (x + 1) = dF i x + 1 := by
  unfold dF deltaFaceMap
  split_ifs <;> omega

private theorem dZero (x : Nat) : dD 0 (x + 1) = x := by simp [dD, deltaDegMap]

private theorem dAtZero (i : Nat) : dD i 0 = 0 := by simp [dD, deltaDegMap]

private theorem dSucc (j x : Nat) : dD (j + 1) (x + 1) = dD j x + 1 := by
  unfold dD deltaDegMap
  split_ifs <;> omega

private theorem seg00 {Pi : Type} (p : GroupData Pi) (n : Nat) (t : NerveTuple Pi n) :
    nerveSegment p n t 0 0 = p.one := by
  cases n with
  | zero => rfl
  | succ n => obtain ⟨x, xs⟩ := t; rfl

private theorem segZS {Pi : Type} (p : GroupData Pi) (n b : Nat)
    (x : Pi) (xs : NerveTuple Pi n) :
    nerveSegment p (n + 1) (x, xs) 0 (b + 1) = p.mul x (nerveSegment p n xs 0 b) := rfl

private theorem segSS {Pi : Type} (p : GroupData Pi) (n a b : Nat)
    (x : Pi) (xs : NerveTuple Pi n) :
    nerveSegment p (n + 1) (x, xs) (a + 1) (b + 1) = nerveSegment p n xs a b := rfl

private theorem segDiag {Pi : Type} (p : GroupData Pi) :
    ∀ n (t : NerveTuple Pi n) a, nerveSegment p n t a a = p.one := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro t a
    obtain ⟨x, xs⟩ := t
    cases a with
    | zero => rfl
    | succ a => exact ih xs a

private theorem segComp {Pi : Type} (p : GroupData Pi) :
    ∀ n (t : NerveTuple Pi n) a b c, a ≤ b → b ≤ c → c ≤ n →
    p.mul (nerveSegment p n t a b) (nerveSegment p n t b c) = nerveSegment p n t a c := by
  intro n
  induction n with
  | zero => intros; exact p.one_mul _
  | succ n ih =>
    intro t a b c hab hbc hc
    obtain ⟨x, xs⟩ := t
    cases b with
    | zero =>
      obtain rfl : a = 0 := by omega
      exact p.one_mul _
    | succ b =>
      obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      cases a with
      | zero =>
        simp only [segZS, segSS, p.mul_assoc]
        rw [ih xs 0 b c (by omega) (by omega) (by omega)]
      | succ a =>
        simp only [segSS]
        exact ih xs a b c (by omega) (by omega) (by omega)

private theorem segFace {Pi : Type} (p : GroupData Pi) :
    ∀ n i (t : NerveTuple Pi (n + 1)) a b, i ≤ n + 1 → a ≤ b → b ≤ n →
      nerveSegment p n (nerveFace p n i t) a b =
        nerveSegment p (n + 1) t (dF i a) (dF i b) := by
  intro n
  induction n with
  | zero =>
    intro i t a b hi hab hb
    obtain rfl : a = b := by omega
    exact (segDiag p _ _ _).trans (segDiag p _ _ _).symm
  | succ n ih =>
    intro i t a b hi hab hb
    obtain ⟨x, y, ys⟩ := t
    rcases i with _ | _ | i
    · simp only [nerveFace, fZero]
      rfl
    · by_cases heq : a = b
      · subst b; exact (segDiag p _ _ _).trans (segDiag p _ _ _).symm
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      cases a with
      | zero =>
        simp only [nerveFace, fSuccZero, fSucc, fZero]
        exact p.mul_assoc _ _ _
      | succ a => simp only [nerveFace, fSucc, fZero] <;> rfl
    · by_cases heq : a = b
      · subst b; exact (segDiag p _ _ _).trans (segDiag p _ _ _).symm
      obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      cases a with
      | zero =>
        simp only [nerveFace, fSuccZero, fSucc]
        exact congrArg (p.mul x) (ih (i + 1) (y, ys) 0 b (by omega) (by omega) (by omega))
      | succ a =>
        simp only [nerveFace, fSucc]
        exact ih (i + 1) (y, ys) a b (by omega) (by omega) (by omega)

private theorem segDeg {Pi : Type} (p : GroupData Pi) :
    ∀ n j (t : NerveTuple Pi n) a b, j ≤ n → a ≤ b → b ≤ n + 1 →
      nerveSegment p (n + 1) (nerveDeg p n j t) a b =
        nerveSegment p n t (dD j a) (dD j b) := by
  intro n
  induction n with
  | zero =>
    intro j t a b hj hab hb
    obtain rfl : j = 0 := by omega
    obtain h : a = b ∨ (a = 0 ∧ b = 1) := by omega
    rcases h with rfl | ⟨rfl, rfl⟩
    · exact (segDiag p _ _ _).trans (segDiag p _ _ _).symm
    · change p.mul p.one p.one = p.one
      exact p.one_mul _
  | succ n ih =>
    intro j t a b hj hab hb
    obtain ⟨x, xs⟩ := t
    by_cases heq : a = b
    · subst b; exact (segDiag p _ _ _).trans (segDiag p _ _ _).symm
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    cases j with
    | zero =>
      cases a with
      | zero =>
        simp only [nerveDeg, dAtZero, dZero]
        exact p.one_mul _
      | succ a => simp only [nerveDeg, dZero] <;> rfl
    | succ j =>
      cases a with
      | zero =>
        simp only [nerveDeg, dAtZero, dSucc]
        exact congrArg (p.mul x) (ih j xs 0 b (by omega) (by omega) (by omega))
      | succ a =>
        simp only [nerveDeg, dSucc]
        exact ih j xs a b (by omega) (by omega) (by omega)

private theorem segExt {Pi : Type} (p : GroupData Pi) :
    ∀ n (t u : NerveTuple Pi n),
      (∀ a, a < n → nerveSegment p n t a (a + 1) = nerveSegment p n u a (a + 1)) →
      t = u := by
  intro n
  induction n with
  | zero => intro t u _; cases t; cases u; rfl
  | succ n ih =>
    intro t u h
    obtain ⟨x, xs⟩ := t
    obtain ⟨y, ys⟩ := u
    apply Prod.ext
    · have hs := h 0 (by omega)
      simp only [segZS, seg00, p.mul_one] at hs
      exact hs
    · exact ih xs ys (fun a ha => h (a + 1) (by omega))

private def nerveSet {Pi : Type} (p : GroupData Pi) : SimplicialSetOn (NerveTuple Pi) where
  face := nerveFace p
  deg := nerveDeg p
  face_face := by
    intro n i j t hij hj
    apply segExt p
    intro a ha
    have hab : a ≤ a + 1 := by omega
    have hb : a + 1 ≤ n := by omega
    rw [segFace p n i _ a _ (by omega) hab hb, segFace p n j _ a _ hj hab hb,
      segFace p (n + 1) (j + 1) t _ _ (by omega) (fMono i hab) (fBound i hb),
      segFace p (n + 1) i t _ _ (by omega) (fMono j hab) (fBound j hb)]
    simp only [vertexFF hij]
  deg_deg := by
    intro n i j t hij hj
    apply segExt p
    intro a ha
    have hab : a ≤ a + 1 := by omega
    have hb : a + 1 ≤ n + 1 + 1 := by omega
    have hi' : i ≤ n + 1 := by omega
    rw [segDeg p (n + 1) (j + 1) _ a _ (by omega) hab hb,
      segDeg p (n + 1) i _ a _ hi' hab hb,
      segDeg p n i t _ _ (by omega) (dMono (j + 1) hab) (dBound (by omega) hb),
      segDeg p n j t _ _ hj (dMono i hab) (dBound hi' hb)]
    simp only [vertexDD hij]
  face_deg_lt := by
    intro n i j t hij hj
    apply segExt p
    intro a ha
    have hab : a ≤ a + 1 := by omega
    have hb : a + 1 ≤ n + 1 := by omega
    have hj' : j - 1 ≤ n := by omega
    rw [segFace p (n + 1) i _ a _ (by omega) hab hb, segDeg p n (j - 1) _ a _ hj' hab hb,
      segDeg p (n + 1) j t _ _ hj (fMono i hab) (fBound i hb),
      segFace p n i t _ _ (by omega) (dMono (j - 1) hab) (dBound hj' hb)]
    simp only [vertexFDlt hij]
  face_deg_eq := by
    intro n j t hj
    apply segExt p
    intro a ha
    have hab : a ≤ a + 1 := by omega
    have hb : a + 1 ≤ n := by omega
    rw [segFace p n j _ a _ (by omega) hab hb,
      segDeg p n j t _ _ hj (fMono j hab) (fBound j hb)]
    simp only [vertexFDeq]
  face_deg_succ := by
    intro n j t hj
    apply segExt p
    intro a ha
    have hab : a ≤ a + 1 := by omega
    have hb : a + 1 ≤ n := by omega
    rw [segFace p n (j + 1) _ a _ (by omega) hab hb,
      segDeg p n j t _ _ hj (fMono (j + 1) hab) (fBound (j + 1) hb)]
    simp only [vertexFDsucc]
  face_deg_gt := by
    intro n i j t hij hi
    apply segExt p
    intro a ha
    have hab : a ≤ a + 1 := by omega
    have hb : a + 1 ≤ n + 1 := by omega
    have hj : j ≤ n := by omega
    rw [segFace p (n + 1) i _ a _ hi hab hb, segDeg p n j _ a _ hj hab hb,
      segDeg p (n + 1) j t _ _ (by omega) (fMono i hab) (fBound i hb),
      segFace p n (i - 1) t _ _ (by omega) (dMono j hab) (dBound hj hb)]
    simp only [vertexFDgt hij]

-- The simplex type retains values at triples outside the ordered vertex range.
-- Each degree has countably many such triples with distinct adjacent indices.
private abbrev ExtraTriple (n : Nat) :=
  {x : Nat × Nat × Nat // x.1 ≠ x.2.1 ∧ x.2.1 ≠ x.2.2 ∧
    ¬ (x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ x.2.2 ≤ n)}

private noncomputable def extraEquiv (n : Nat) : ExtraTriple n ≃ Nat := by
  let enc := Countable.exists_injective_nat (ExtraTriple n)
  refine Classical.choice (Function.Embedding.antisymm
    ⟨Classical.choose enc, Classical.choose_spec enc⟩
    ⟨fun k => ⟨(0, 1, n + k + 2), by dsimp; omega⟩, ?_⟩)
  intro a b h
  have he := congrArg (fun x : ExtraTriple n => x.val.2.2) h
  dsimp at he
  omega

private noncomputable abbrev extraMap (m n : Nat) (x : ExtraTriple m) : ExtraTriple n :=
  (extraEquiv n).symm (extraEquiv m x)

private theorem extraCompose (m n l : Nat) (x : ExtraTriple m) :
    extraMap n l (extraMap m n x) = extraMap m l x := by
  simp only [extraMap, Equiv.apply_symm_apply]

private theorem extraId (n : Nat) (x : ExtraTriple n) : extraMap n n x = x :=
  (extraEquiv n).symm_apply_apply x

private abbrev tripleVal {A : Type} {p : AbGroupData A} {n : Nat}
    (t : KA2Simplex A p n) (x : Nat × Nat × Nat) : A := t.val x.1 x.2.1 x.2.2

private noncomputable def pullVal {A : Type} {p : AbGroupData A} {m n : Nat}
    (f : Nat → Nat) (t : KA2Simplex A p n) (i j k : Nat) : A :=
  if hi : i = j then p.zero else if hj : j = k then p.zero else
    if hg : i < j ∧ j < k ∧ k ≤ m then t.val (f i) (f j) (f k)
    else tripleVal t (extraMap m n ⟨(i, j, k), hi, hj, hg⟩).val

private theorem pullValGood {A : Type} {p : AbGroupData A} {m n : Nat}
    (f : Nat → Nat) (t : KA2Simplex A p n) (i j k : Nat)
    (hij : i ≤ j) (hjk : j ≤ k) (hk : k ≤ m) :
    pullVal (m := m) f t i j k = t.val (f i) (f j) (f k) := by
  by_cases hi : i = j
  · subst j
    simp [pullVal, t.norm_left]
  by_cases hj : j = k
  · subst k
    simp [pullVal, hi, t.norm_right]
  exact dif_neg hi |>.trans (dif_neg hj |>.trans (dif_pos ⟨by omega, by omega, hk⟩))

private noncomputable def kaPull {A : Type} {p : AbGroupData A} {m n : Nat}
    (f : Nat → Nat) (hf : Monotone f) (hb : ∀ i ≤ m, f i ≤ n)
    (t : KA2Simplex A p n) : KA2Simplex A p m where
  val := pullVal f t
  norm_left := fun i j => by simp [pullVal]
  norm_right := fun i j => by by_cases h : i = j <;> simp [pullVal, h]
  cocycle := by
    intro i j k l hij hjk hkl hl
    rw [pullValGood f t j k l hjk hkl hl, pullValGood f t i j l hij (hjk.trans hkl) hl,
      pullValGood f t i k l (hij.trans hjk) hkl hl,
      pullValGood f t i j k hij hjk (hkl.trans hl)]
    exact t.cocycle _ _ _ _ (hf hij) (hf hjk) (hf hkl) (hb l hl)

private theorem pullGood {A : Type} {p : AbGroupData A} {m n : Nat}
    {f : Nat → Nat} {hf : Monotone f} {hb : ∀ i ≤ m, f i ≤ n}
    (t : KA2Simplex A p n) (i j k : Nat) (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ m) :
    (kaPull f hf hb t).val i j k = t.val (f i) (f j) (f k) :=
  pullValGood f t i j k hi hj hk

private theorem pullExtra {A : Type} {p : AbGroupData A} {m n : Nat}
    {f : Nat → Nat} {hf : Monotone f} {hb : ∀ i ≤ m, f i ≤ n}
    (t : KA2Simplex A p n) (x : ExtraTriple m) :
    tripleVal (kaPull f hf hb t) x.val = tripleVal t (extraMap m n x).val := by
  rcases x with ⟨⟨i, j, k⟩, hi, hj, hg⟩
  change pullVal f t i j k = _
  exact (dif_neg hi).trans ((dif_neg hj).trans (dif_neg hg))

private theorem kaExt {A : Type} {p : AbGroupData A} {n : Nat}
    {s t : KA2Simplex A p n} (h : ∀ i j k, s.val i j k = t.val i j k) : s = t := by
  have hv : s.val = t.val := funext fun i => funext fun j => funext fun k => h i j k
  cases s
  cases t
  cases hv
  rfl

private theorem pullCompose {A : Type} {p : AbGroupData A} {m n l : Nat}
    {f g : Nat → Nat} (hf : Monotone f) (hg : Monotone g)
    (hfb : ∀ i ≤ m, f i ≤ n) (hgb : ∀ i ≤ n, g i ≤ l) (t : KA2Simplex A p l) :
    kaPull f hf hfb (kaPull g hg hgb t) =
      kaPull (g ∘ f) (hg.comp hf) (fun i hi => hgb _ (hfb i hi)) t := by
  apply kaExt
  intro i j k
  by_cases hi : i = j
  · subst j; rw [KA2Simplex.norm_left, KA2Simplex.norm_left]
  by_cases hj : j = k
  · subst k; rw [KA2Simplex.norm_right, KA2Simplex.norm_right]
  by_cases h : i < j ∧ j < k ∧ k ≤ m
  · rw [pullGood _ _ _ _ h.1.le h.2.1.le h.2.2,
      pullGood _ _ _ _ (hf h.1.le) (hf h.2.1.le) (hfb k h.2.2),
      pullGood _ _ _ _ h.1.le h.2.1.le h.2.2]
    rfl
  · let x : ExtraTriple m := ⟨(i, j, k), hi, hj, h⟩
    change tripleVal (kaPull f hf hfb (kaPull g hg hgb t)) x.val =
      tripleVal (kaPull (g ∘ f) (hg.comp hf) (fun i hi => hgb _ (hfb i hi)) t) x.val
    rw [pullExtra, pullExtra, pullExtra, extraCompose]

private theorem pullCongr {A : Type} {p : AbGroupData A} {m n : Nat}
    {f g : Nat → Nat} {hf : Monotone f} {hg : Monotone g}
    {hfb : ∀ i ≤ m, f i ≤ n} {hgb : ∀ i ≤ m, g i ≤ n}
    (t : KA2Simplex A p n) (hfg : ∀ i ≤ m, f i = g i) :
    kaPull f hf hfb t = kaPull g hg hgb t := by
  apply kaExt
  intro i j k
  by_cases hi : i = j
  · subst j; rw [KA2Simplex.norm_left, KA2Simplex.norm_left]
  by_cases hj : j = k
  · subst k; rw [KA2Simplex.norm_right, KA2Simplex.norm_right]
  by_cases h : i < j ∧ j < k ∧ k ≤ m
  · rw [pullGood _ _ _ _ h.1.le h.2.1.le h.2.2, pullGood _ _ _ _ h.1.le h.2.1.le h.2.2,
      hfg i (by omega), hfg j (by omega), hfg k h.2.2]
  · let x : ExtraTriple m := ⟨(i, j, k), hi, hj, h⟩
    change tripleVal (kaPull f hf hfb t) x.val = tripleVal (kaPull g hg hgb t) x.val
    rw [pullExtra, pullExtra]

private theorem pullIdentity {A : Type} {p : AbGroupData A} {n : Nat}
    {f : Nat → Nat} {hf : Monotone f} {hb : ∀ i ≤ n, f i ≤ n}
    (t : KA2Simplex A p n) (hfi : ∀ i ≤ n, f i = i) :
    kaPull f hf hb t = t := by
  apply kaExt
  intro i j k
  by_cases hi : i = j
  · subst j; rw [KA2Simplex.norm_left, KA2Simplex.norm_left]
  by_cases hj : j = k
  · subst k; rw [KA2Simplex.norm_right, KA2Simplex.norm_right]
  by_cases h : i < j ∧ j < k ∧ k ≤ n
  · rw [pullGood _ _ _ _ h.1.le h.2.1.le h.2.2,
      hfi i (by omega), hfi j (by omega), hfi k h.2.2]
  · let x : ExtraTriple n := ⟨(i, j, k), hi, hj, h⟩
    change tripleVal (kaPull f hf hb t) x.val = tripleVal t x.val
    rw [pullExtra, extraId]

private noncomputable def kaFace {A : Type} {p : AbGroupData A} (n m : Nat)
    (t : KA2Simplex A p (n + 1)) : KA2Simplex A p n :=
  kaPull (dF m) (fMono m) (fun _ => fBound m) t

private noncomputable def kaDeg {A : Type} {p : AbGroupData A} (n j : Nat)
    (t : KA2Simplex A p n) : KA2Simplex A p (n + 1) :=
  kaPull (dD (min j n)) (dMono _) (fun _ => dBound (Nat.min_le_right j n)) t

private theorem kaDegEq {A : Type} {p : AbGroupData A} {n j : Nat}
    (t : KA2Simplex A p n) (hj : j ≤ n) :
    kaDeg n j t = kaPull (dD j) (dMono j) (fun _ => dBound hj) t := by
  unfold kaDeg
  apply pullCongr
  intro i _
  rw [Nat.min_eq_left hj]

private noncomputable def kaSet (A : Type) (p : AbGroupData A) :
    SimplicialSetOn (KA2Simplex A p) where
  face := kaFace
  deg := kaDeg
  face_face := by
    intro n i j t hij hj
    unfold kaFace
    rw [pullCompose, pullCompose]
    exact pullCongr t (fun x _ => vertexFF hij x)
  deg_deg := by
    intro n i j t hij hj
    rw [kaDegEq _ (show j + 1 ≤ n + 1 by omega), kaDegEq _ (show i ≤ n by omega),
      kaDegEq _ (show i ≤ n + 1 by omega), kaDegEq _ hj, pullCompose, pullCompose]
    exact pullCongr t (fun x _ => vertexDD hij x)
  face_deg_lt := by
    intro n i j t hij hj
    unfold kaFace
    rw [kaDegEq _ hj, kaDegEq _ (show j - 1 ≤ n by omega), pullCompose, pullCompose]
    exact pullCongr t (fun x _ => vertexFDlt hij x)
  face_deg_eq := by
    intro n j t hj
    unfold kaFace
    rw [kaDegEq _ hj, pullCompose]
    exact pullIdentity t (fun x _ => vertexFDeq j x)
  face_deg_succ := by
    intro n j t hj
    unfold kaFace
    rw [kaDegEq _ hj, pullCompose]
    exact pullIdentity t (fun x _ => vertexFDsucc j x)
  face_deg_gt := by
    intro n i j t hij hi
    unfold kaFace
    rw [kaDegEq _ (show j ≤ n + 1 by omega), kaDegEq _ (show j ≤ n by omega),
      pullCompose, pullCompose]
    exact pullCongr t (fun x _ => vertexFDgt hij x)

private def cocVal {Pi A : Type} (p : GroupData Pi) (q : AbGroupData A)
    (c : Pi → Pi → A) (n : Nat) (t : NerveTuple Pi n) (i j k : Nat) : A :=
  if i ≤ j ∧ j ≤ k ∧ k ≤ n then cocycleToKA2Val p c n t i j k else q.zero

private def cocSimplex {Pi A : Type} (p : GroupData Pi) (q : AbGroupData A)
    (c : Pi → Pi → A) (hc : IsNorm2Cocycle p q c) (n : Nat) (t : NerveTuple Pi n) :
    KA2Simplex A q n where
  val := cocVal p q c n t
  norm_left := by
    intro i j
    unfold cocVal cocycleToKA2Val
    simp only [segDiag, (hc.1 _).1, ite_self]
  norm_right := by
    intro i j
    unfold cocVal cocycleToKA2Val
    simp only [segDiag, (hc.1 _).2, ite_self]
  cocycle := by
    intro i j k l hij hjk hkl hl
    unfold cocVal
    rw [if_pos ⟨hjk, hkl, hl⟩, if_pos ⟨hij, hjk.trans hkl, hl⟩,
      if_pos ⟨hij.trans hjk, hkl, hl⟩, if_pos ⟨hij, hjk, hkl.trans hl⟩]
    unfold cocycleToKA2Val
    rw [← segComp p n t i j k hij hjk (hkl.trans hl), ← segComp p n t j k l hjk hkl hl]
    let x := nerveSegment p n t i j
    let y := nerveSegment p n t j k
    let z := nerveSegment p n t k l
    exact (hc.2 x y z).symm.trans (q.add_comm _ _)

private theorem cocGood {Pi A : Type} {p : GroupData Pi} {q : AbGroupData A}
    {c : Pi → Pi → A} (hc : IsNorm2Cocycle p q c) {n : Nat} (t : NerveTuple Pi n)
    (i j k : Nat) (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ n) :
    (cocSimplex p q c hc n t).val i j k = cocycleToKA2Val p c n t i j k :=
  if_pos ⟨hi, hj, hk⟩

private theorem cocExtra {Pi A : Type} {p : GroupData Pi} {q : AbGroupData A}
    {c : Pi → Pi → A} (hc : IsNorm2Cocycle p q c) {n : Nat} (t : NerveTuple Pi n)
    (x : ExtraTriple n) : tripleVal (cocSimplex p q c hc n t) x.val = q.zero := by
  rcases x with ⟨⟨i,j,k⟩, hi, hj, hbad⟩
  have hne₁ : i ≠ j := hi
  have hne₂ : j ≠ k := hj
  have hnot : ¬ (i ≤ j ∧ j ≤ k ∧ k ≤ n) := by
    intro ⟨h₁, h₂, h₃⟩
    exact hbad (show i < j ∧ j < k ∧ k ≤ n from ⟨by omega, by omega, h₃⟩)
  exact if_neg hnot

private theorem cocPull {Pi A : Type} {p : GroupData Pi} {q : AbGroupData A}
    {c : Pi → Pi → A} (hc : IsNorm2Cocycle p q c) {m n : Nat}
    (u : NerveTuple Pi m) (t : NerveTuple Pi n)
    {f : Nat → Nat} (hf : Monotone f) (hb : ∀ i ≤ m, f i ≤ n)
    (hs : ∀ i j, i ≤ j → j ≤ m →
      nerveSegment p m u i j = nerveSegment p n t (f i) (f j)) :
    cocSimplex p q c hc m u = kaPull f hf hb (cocSimplex p q c hc n t) := by
  apply kaExt
  intro i j k
  by_cases hi : i = j
  · subst j; rw [KA2Simplex.norm_left, KA2Simplex.norm_left]
  by_cases hj : j = k
  · subst k; rw [KA2Simplex.norm_right, KA2Simplex.norm_right]
  by_cases h : i < j ∧ j < k ∧ k ≤ m
  · obtain ⟨hij, hjk, hk⟩ := h
    rw [cocGood hc u i j k hij.le hjk.le hk, pullGood _ _ _ _ hij.le hjk.le hk,
      cocGood hc t _ _ _ (hf hij.le) (hf hjk.le) (hb _ hk)]
    unfold cocycleToKA2Val
    rw [hs i j hij.le (by omega), hs j k hjk.le hk]
  · let x : ExtraTriple m := ⟨(i, j, k), hi, hj, h⟩
    change tripleVal (cocSimplex p q c hc m u) x.val =
      tripleVal (kaPull f hf hb (cocSimplex p q c hc n t)) x.val
    rw [pullExtra, cocExtra, cocExtra]

private noncomputable def cocMap {Pi A : Type} (p : GroupData Pi) (q : AbGroupData A)
    (c : Pi → Pi → A) (hc : IsNorm2Cocycle p q c) :
    SimplicialMap (nerveSet p) (kaSet A q) where
  app := cocSimplex p q c hc
  comm_face := by
    intro n i t hi
    exact cocPull hc (nerveFace p n i t) t (fMono i) (fun _ => fBound i)
      (fun a b hab hb => segFace p n i t a b hi hab hb)
  comm_deg := by
    intro n j t hj
    change cocSimplex p q c hc (n + 1) (nerveDeg p n j t) = kaDeg n j (cocSimplex p q c hc n t)
    rw [kaDegEq _ hj]
    exact cocPull hc (nerveDeg p n j t) t (dMono j) (fun _ => dBound hj)
      (fun a b hab hb => segDeg p n j t a b hj hab hb)

private theorem addCoboundary {Pi A : Type} (p : GroupData Pi) (q : AbGroupData A)
    (c : Pi → Pi → A) (hc : IsNorm2Cocycle p q c) (b : Pi → A) (hb : b p.one = q.zero) :
    IsNorm2Cocycle p q (fun x y => q.add (c x y) (groupCoboundary2 p q b x y)) := by
  constructor
  · intro x
    simp only [groupCoboundary2, hc.1 x, hb, p.one_mul, p.mul_one, q.zero_add, q.add_zero,
      q.add_neg, and_self]
  · intro x y z
    letI := asAbGroup q
    let d := groupCoboundary2 p q b
    let xy := p.mul x y
    let yz := p.mul y z
    have Hc : c x y + c xy z = c y z + c x yz := hc.2 x y z
    have Hd : d x y + d xy z = d y z + d x yz := by
      unfold d groupCoboundary2 xy yz
      change (b x + (b y + -b (p.mul x y))) + (b (p.mul x y) + (b z + -b (p.mul (p.mul x y) z))) =
        (b y + (b z + -b (p.mul y z))) + (b x + (b (p.mul y z) + -b (p.mul x (p.mul y z))))
      rw [p.mul_assoc]
      abel
    change (c x y + d x y) + (c xy z + d xy z) = (c y z + d y z) + (c x yz + d x yz)
    calc
      _ = (c x y + c xy z) + (d x y + d xy z) := by abel
      _ = (c y z + c x yz) + (d y z + d x yz) := by rw [Hc, Hd]
      _ = _ := by abel

private theorem coboundaryVal {Pi A : Type} (p : GroupData Pi) (q : AbGroupData A)
    (c : Pi → Pi → A) (b : Pi → A)
    (n : Nat) (t : NerveTuple Pi n) (i j k : Nat) (hi : i ≤ j) (hj : j ≤ k) (hk : k ≤ n) :
    cocycleToKA2Val p (fun x y => q.add (c x y) (groupCoboundary2 p q b x y)) n t i j k =
      q.add (cocycleToKA2Val p c n t i j k)
        (q.add (cochain1OnNerve p b n t j k)
          (q.add (q.neg (cochain1OnNerve p b n t i k)) (cochain1OnNerve p b n t i j))) := by
  simp only [cocycleToKA2Val, groupCoboundary2, cochain1OnNerve]
  rw [segComp p n t i j k hi hj hk]
  congr 1
  let x := b (nerveSegment p n t i j)
  let y := b (nerveSegment p n t j k)
  let z := b (nerveSegment p n t i k)
  letI := asAbGroup q
  change x + (y + -z) = y + (-z + x)
  abel

private theorem commutatorInvariant
    (F G A : Type) (gF : GroupData F) (gG : GroupData G) (gA : AbGroupData A)
    (pres : GroupPresentation F G gF gG) (s : G → F) (hs : ∀ g, pres.pi (s g) = g)
    (c : G → G → A) (b : G → A) (x y : F)
    (h : gG.mul (pres.pi x) (pres.pi y) = gG.mul (pres.pi y) (pres.pi x)) :
    commutatorCocycleEval gF gG gA pres
      (fun u v => gA.add (c u v) (groupCoboundary2 gG gA b u v)) s hs x y =
    commutatorCocycleEval gF gG gA pres c s hs x y := by
  have heq : groupCoboundary2 gG gA b (pres.pi x) (pres.pi y) =
      groupCoboundary2 gG gA b (pres.pi y) (pres.pi x) := by
    unfold groupCoboundary2
    rw [h, ← gA.add_assoc, ← gA.add_assoc, gA.add_comm (b (pres.pi x)) (b (pres.pi y))]
  simp only [commutatorCocycleEval, heq]
  letI := asAbGroup gA
  let a := c (pres.pi x) (pres.pi y)
  let a' := c (pres.pi y) (pres.pi x)
  let d := groupCoboundary2 gG gA b (pres.pi y) (pres.pi x)
  change (a + d) + -(a' + d) = a + -a'
  abel

private theorem boolCocycle : IsNorm2Cocycle z2Grp z2Ab z2Cocycle := by
  constructor
  · decide
  · decide

private theorem boolNontrivial (b : Bool → Bool) :
    (fun x y => xor (z2Cocycle x y) (groupCoboundary2 z2Grp z2Ab b x y)) ≠
      (fun _ _ => false) := by
  intro h
  have h0 := congrFun (congrFun h false) false
  have h1 := congrFun (congrFun h true) true
  cases hb : b false <;> cases hc : b true <;>
    simp [groupCoboundary2, z2Cocycle, z2Grp, z2Ab, hb, hc] at h0 h1

end Mo264588

open Mo264588

theorem OMA.solution : type_of% @OMA.S_mo_264588.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, commutatorInvariant, boolCocycle, boolNontrivial⟩
  · intro A
    exact ⟨wbarSet A, by intros; rfl, by intros; rfl⟩
  · intro A E G ext pcs WbarA hWbar
    choose tau ht using tauFactors pcs
    obtain ⟨hTw, hz⟩ := tauTwisting pcs tau ht
    let w : SimplicialMap G.sset WbarA :=
      { app := twistingToWbar A G tau
        comm_face := fun n i x hi => by
          rw [hWbar.1 n i hi]
          exact twMapFace A G tau hTw n i x hi
        comm_deg := fun n j x hj => by
          rw [hWbar.2 n j hj]
          exact twMapDeg A G tau hTw hz n j x hj }
    exact ⟨tau, w, hTw, fun n g => factorFormula (E.grp n) (ht n g), by intros; rfl⟩
  · intro A E G ext pcs pcs' tau tau' htau htau'
    have hc0 (n : Nat) (g h : G.Obj n) :
        ∃ a, (E.grp n).mul (ext.incl n a) (pcs.sec n ((G.grp n).mul g h)) =
          (E.grp n).mul (pcs.sec n g) (pcs.sec n h) := by
      apply factorExists ext
      rw [(ext.proj_hom n).2, pcs.sec_proj, pcs.sec_proj, pcs.sec_proj]
    have hu0 (n : Nat) (g : G.Obj n) :
        ∃ a, (E.grp n).mul (ext.incl n a) (pcs.sec n g) = pcs'.sec n g := by
      apply factorExists ext
      rw [pcs'.sec_proj, pcs.sec_proj]
    choose c hc using hc0
    choose u hu using hu0
    have ht (n : Nat) (g : G.Obj (n + 1)) :=
      formulaFactor (E.grp n) (htau n g)
    have ht' (n : Nat) (g : G.Obj (n + 1)) :=
      formulaFactor (E.grp n) (htau' n g)
    exact ⟨c, u, fun n => secCocycle pcs n (c n) (hc n), facesCocycle pcs c tau hc ht,
      fun n g => factorFormula (E.grp n) (hu n g), tauChange pcs pcs' u tau tau' hu ht ht'⟩
  · intro Pi A p q c hc
    refine ⟨nerveSet p, kaSet A q, cocMap p q c hc,
      by intros; rfl, by intros; rfl, ?_, ?_, ?_, ?_⟩
    · intro n m t i j k hm hi hj hk
      exact pullGood (hf := fMono m) (hb := fun _ => fBound m) t i j k hi.le hj.le hk
    · intro n m t i j k hm hi hj hk
      change (kaDeg n m t).val i j k = _
      rw [kaDegEq t hm]
      exact pullGood t i j k hi.le hj.le hk
    · intro n t i j k hi hj hk
      exact cocGood hc t i j k hi.le hj.le hk
    · intro b hb
      let c' := fun x y => q.add (c x y) (groupCoboundary2 p q b x y)
      have hc' : IsNorm2Cocycle p q c' := addCoboundary p q c hc b hb
      refine ⟨cocMap p q c' hc', ?_⟩
      intro n t i j k hi hj hk
      change (cocSimplex p q c' hc' n t).val i j k =
        q.add ((cocSimplex p q c hc n t).val i j k)
          (q.add (cochain1OnNerve p b n t j k)
            (q.add (q.neg (cochain1OnNerve p b n t i k)) (cochain1OnNerve p b n t i j)))
      rw [cocGood hc' t i j k hi.le hj.le hk, cocGood hc t i j k hi.le hj.le hk]
      exact coboundaryVal p q c b n t i j k hi.le hj.le hk
