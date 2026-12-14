import OMAStatements.S_mo_426847
import Mathlib
-- Credit: @pankajarm

namespace OMA.X190w1C
open OMA.S_mo_426847

theorem nf_ff {G : Type} (gG : GroupData G) : ∀ (n i j : Nat) (t : NerveTuple G (n + 2)),
    i ≤ j → j ≤ n + 1 →
      nerveFace gG n i (nerveFace gG (n + 1) (j + 1) t) = nerveFace gG n j (nerveFace gG (n + 1) i t) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro i j t hij hj
    obtain ⟨g, h, k, rest⟩ := t
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · rfl
    · rfl
    · rfl
    · omega
    · simp only [nerveFace, gG.mul_assoc] <;> rfl
    · rfl
    · omega
    · omega
    · exact congrArg (Prod.mk g) (ih (i + 1) (j + 1) (h, k, rest) (by omega) (by omega))

theorem nf_fdlt {G : Type} (gG : GroupData G) : ∀ (n i j : Nat) (t : NerveTuple G (n + 1)),
    i < j → j ≤ n + 1 →
      nerveFace gG (n + 1) i (nerveDeg gG (n + 1) j t) = nerveDeg gG n (j - 1) (nerveFace gG n i t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    obtain ⟨g, ⟨⟩⟩ := t
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    rfl
  | succ m ih =>
    intro i j t hij hj
    obtain ⟨g, h, rest⟩ := t
    rcases i with _ | _ | i <;> rcases j with _ | _ | j
    · omega
    · rfl
    · rfl
    · omega
    · omega
    · rfl
    · omega
    · omega
    · have := ih (i + 1) (j + 1) (h, rest) (by omega) (by omega)
      simp only [nerveFace, nerveDeg, Nat.add_sub_cancel] at this ⊢
      rw [this]

theorem nf_fdeq {G : Type} (gG : GroupData G) : ∀ (n j : Nat) (t : NerveTuple G n),
    j ≤ n → nerveFace gG n j (nerveDeg gG n j t) = t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro j t hj
    obtain ⟨g, rest⟩ := t
    rcases j with _ | _ | j
    · rfl
    · rcases m with _ | m
      · simp only [nerveFace, nerveDeg, gG.mul_one] <;> rfl
      · simp only [nerveFace, nerveDeg, gG.mul_one] <;> rfl
    · have := ih (j + 1) rest (by omega)
      simp only [nerveFace, nerveDeg] at this ⊢
      rw [this]

theorem nf_fdsucc {G : Type} (gG : GroupData G) : ∀ (n j : Nat) (t : NerveTuple G n),
    j ≤ n → nerveFace gG n (j + 1) (nerveDeg gG n j t) = t := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro j t hj
    obtain ⟨g, rest⟩ := t
    rcases j with _ | j
    · simp only [nerveFace, nerveDeg, gG.one_mul] <;> rfl
    · have := ih j rest (by omega)
      simp only [nerveFace, nerveDeg] at this ⊢
      rw [this]

theorem nf_fdgt {G : Type} (gG : GroupData G) : ∀ (n i j : Nat) (t : NerveTuple G (n + 1)),
    j + 1 < i → i ≤ n + 2 →
      nerveFace gG (n + 1) i (nerveDeg gG (n + 1) j t) = nerveDeg gG n j (nerveFace gG n (i - 1) t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    obtain ⟨g, ⟨⟩⟩ := t
    obtain rfl : i = 2 := by omega
    obtain rfl : j = 0 := by omega
    rfl
  | succ m ih =>
    intro i j t hij hj
    obtain ⟨g, rest⟩ := t
    rcases i with _ | _ | i
    · omega
    · omega
    rcases j with _ | j
    · rfl
    · rcases i with _ | i
      · omega
      have := ih (i + 1 + 1) j rest (by omega) (by omega)
      simp only [nerveFace, nerveDeg, Nat.add_sub_cancel] at this ⊢
      rw [this]

theorem nf_dd {G : Type} (gG : GroupData G) : ∀ (n i j : Nat) (t : NerveTuple G n),
    i ≤ j → j ≤ n →
      nerveDeg gG (n + 1) (j + 1) (nerveDeg gG n i t) = nerveDeg gG (n + 1) i (nerveDeg gG n j t) := by
  intro n
  induction n with
  | zero =>
    intro i j t hij hj
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    rfl
  | succ m ih =>
    intro i j t hij hj
    obtain ⟨g, rest⟩ := t
    rcases i with _ | i
    · rfl
    · rcases j with _ | j
      · omega
      have := ih i j rest (by omega) (by omega)
      simp only [nerveDeg] at this ⊢
      rw [this]

def nerveSS {G : Type} (gG : GroupData G) : SimplicialSetOn (NerveTuple G) where
  face := nerveFace gG
  deg := nerveDeg gG
  face_face := nf_ff gG
  deg_deg := nf_dd gG
  face_deg_lt := nf_fdlt gG
  face_deg_eq := nf_fdeq gG
  face_deg_succ := nf_fdsucc gG
  face_deg_gt := nf_fdgt gG


def abToGrp {G : Type} (gG : AbGroupData G) : GroupData G where
  one := gG.zero
  mul := gG.add
  inv := gG.neg
  mul_assoc := gG.add_assoc
  one_mul := gG.zero_add
  mul_one := gG.add_zero
  inv_mul := gG.neg_add
  mul_inv := gG.add_neg

def toACG {G : Type} (gG : AbGroupData G) : AddCommGroup G :=
  letI : Zero G := ⟨gG.zero⟩
  letI : Add G := ⟨gG.add⟩
  letI : Neg G := ⟨gG.neg⟩
  { add_assoc := gG.add_assoc
    zero_add := gG.zero_add
    add_zero := gG.add_zero
    neg_add_cancel := gG.neg_add
    add_comm := gG.add_comm
    nsmul := nsmulRec
    zsmul := zsmulRec }

theorem act_zero' {Pi G : Type} {gPi : GroupData Pi} {gG : AbGroupData G}
    (rho : GroupActionData Pi G gPi gG) (p : Pi) : rho.act p gG.zero = gG.zero := by
  let _i := toACG gG
  have h := rho.act_add p gG.zero gG.zero
  rw [gG.zero_add] at h
  change rho.act p 0 = rho.act p 0 + rho.act p 0 at h
  change rho.act p 0 = 0
  exact left_eq_add.mp h

theorem act_neg' {Pi G : Type} {gPi : GroupData Pi} {gG : AbGroupData G}
    (rho : GroupActionData Pi G gPi gG) (p : Pi) (x : G) :
    rho.act p (gG.neg x) = gG.neg (rho.act p x) := by
  let _i := toACG gG
  have h := rho.act_add p x (gG.neg x)
  rw [gG.add_neg, act_zero'] at h
  change (0 : G) = rho.act p x + rho.act p (-x) at h
  change rho.act p (-x) = - rho.act p x
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

def emb {Pi G : Type} (gPi : GroupData Pi) : (k : Nat) → NerveTuple G k → NerveTuple (G × Pi) k
  | 0, _ => ()
  | k + 1, (g, r) => ((g, gPi.one), emb gPi k r)

def myOnes {Pi : Type} (gPi : GroupData Pi) : (k : Nat) → NerveTuple Pi k
  | 0 => ()
  | k + 1 => (gPi.one, myOnes gPi k)

theorem emb_eq {Pi G : Type} (gPi : GroupData Pi) : ∀ (k : Nat) (t : NerveTuple G k),
    emb gPi k t = main.embed Pi G gPi t := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    obtain ⟨g, r⟩ := t
    simp only [emb, main.embed, ih]
    try rfl

theorem ones_eq {Pi : Type} (gPi : GroupData Pi) : ∀ (k : Nat), myOnes gPi k = main.ones Pi gPi k := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [myOnes, main.ones, ih]
    try rfl

theorem bp_emb {Pi G : Type} (gPi : GroupData Pi) : ∀ (k : Nat) (t : NerveTuple G k),
    borelProjApp k (emb gPi k t) = myOnes gPi k := by
  intro k
  induction k with
  | zero => intro t; rfl
  | succ k ih =>
    intro t
    obtain ⟨g, r⟩ := t
    simp only [emb, borelProjApp, myOnes, ih]
    try rfl

theorem bp_face {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) : ∀ (n i : Nat) (x : NerveTuple (G × Pi) (n + 1)),
    borelProjApp n (nerveFace (semidirectGroup gPi gG rho) n i x) =
      nerveFace gPi n i (borelProjApp (n + 1) x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro i x
    obtain ⟨a, b, rest⟩ := x
    rcases i with _ | _ | i
    · rfl
    · rfl
    · have := ih (i + 1) (b, rest)
      simp only [nerveFace, borelProjApp] at this ⊢
      rw [this]

theorem bp_deg {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) : ∀ (n j : Nat) (x : NerveTuple (G × Pi) n),
    borelProjApp (n + 1) (nerveDeg (semidirectGroup gPi gG rho) n j x) =
      nerveDeg gPi n j (borelProjApp n x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro j x
    obtain ⟨a, rest⟩ := x
    rcases j with _ | j
    · rfl
    · have := ih j rest
      simp only [nerveDeg, borelProjApp] at this ⊢
      rw [this]

theorem emb_face {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) : ∀ (n i : Nat) (x : NerveTuple G (n + 1)),
    emb gPi n (nerveFace (abToGrp gG) n i x) =
      nerveFace (semidirectGroup gPi gG rho) n i (emb gPi (n + 1) x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro i x
    obtain ⟨a, b, rest⟩ := x
    rcases i with _ | _ | i
    · rfl
    · simp only [nerveFace, emb, semidirectGroup, abToGrp, rho.act_one, gPi.one_mul]
      try rfl
    · have := ih (i + 1) (b, rest)
      simp only [nerveFace, emb] at this ⊢
      rw [this]

theorem emb_deg {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) : ∀ (n j : Nat) (x : NerveTuple G n),
    emb gPi (n + 1) (nerveDeg (abToGrp gG) n j x) =
      nerveDeg (semidirectGroup gPi gG rho) n j (emb gPi n x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro j x
    obtain ⟨a, rest⟩ := x
    rcases j with _ | j
    · rfl
    · have := ih j rest
      simp only [nerveDeg, emb] at this ⊢
      rw [this]

def projMap {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) :
    SimplicialMap (nerveSS (semidirectGroup gPi gG rho)) (nerveSS gPi) where
  app := borelProjApp
  comm_face n i _ x := bp_face gPi gG rho n i x
  comm_deg n j _ x := bp_deg gPi gG rho n j x

def fiberMap {Pi G : Type} (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG) :
    SimplicialMap (nerveSS (abToGrp gG)) (nerveSS (semidirectGroup gPi gG rho)) where
  app := emb gPi
  comm_face n i _ x := emb_face gPi gG rho n i x
  comm_deg n j _ x := emb_deg gPi gG rho n j x

theorem part1 : ∀ (Pi G : Type) (gPi : GroupData Pi) (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG),
      ∃ (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (BG : SimplicialSetOn (NerveTuple G))
        (proj : SimplicialMap LPi BPi)
        (fiberIncl : SimplicialMap BG LPi),
        (∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t) ∧
        (∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t) ∧
        (∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t) ∧
        (∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t) ∧
        (∀ n t, proj.app n t = borelProjApp n t) ∧
        (∀ n t, proj.app n (fiberIncl.app n t) = (nerveDeg gPi 0 0 () |> fun _ =>
          match n with
          | 0 => ()
          | m + 1 => main.ones Pi gPi (m + 1))) ∧
        (∀ n t, (fiberIncl.app n t = match n with
          | 0 => ()
          | _ + 1 => main.embed Pi G gPi t)) := by
  intro Pi G gPi gG rho
  refine ⟨nerveSS gPi, nerveSS (semidirectGroup gPi gG rho), nerveSS (abToGrp gG),
    projMap gPi gG rho, fiberMap gPi gG rho, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
  · intro n t
    cases n with
    | zero => rfl
    | succ m => exact (bp_emb gPi (m + 1) t).trans (ones_eq gPi (m + 1))
  · intro n t
    cases n with
    | zero => rfl
    | succ m => exact emb_eq gPi (m + 1) t

def idMap {X : Nat → Type} (sX : SimplicialSetOn X) : SimplicialMap sX sX where
  app _ t := t
  comm_face _ _ _ _ := rfl
  comm_deg _ _ _ _ := rfl

def witnessTC : Twisted1Cocycle z2Grp z4Ab z2NegAction (nerveSS z2Grp) (nerveSS z2Grp) (idMap _) where
  val := witnessTwistedCocycle
  norm v := rfl
  cocycle s := by
    obtain ⟨a, b, ⟨⟩⟩ := s
    cases a <;> cases b <;> decide

theorem part5 : ∃ (BZ2 : SimplicialSetOn (NerveTuple Bool)),
      (∀ n i, i ≤ n + 1 → ∀ t, BZ2.face n i t = nerveFace z2Grp n i t) ∧
      (∀ n j, j ≤ n → ∀ t, BZ2.deg n j t = nerveDeg z2Grp n j t) ∧
      (∃ (idBZ2 : SimplicialMap BZ2 BZ2),
        (∀ n t, idBZ2.app n t = t) ∧
        (∃ (tc : Twisted1Cocycle z2Grp z4Ab z2NegAction BZ2 BZ2 idBZ2),
          (∀ e, tc.val e = witnessTwistedCocycle e) ∧
          (∀ b : NerveTuple Bool 0 → Fin 4,
            ∃ e : NerveTuple Bool 1,
              tc.val e ≠ twisted1Coboundary z2Grp z4Ab z2NegAction BZ2 BZ2 idBZ2 b e))) := by
  refine ⟨nerveSS z2Grp, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, idMap _, fun _ _ => rfl,
    witnessTC, fun _ => rfl, fun b => ⟨(true, ()), ?_⟩⟩
  show witnessTwistedCocycle (true, ()) ≠ z4Ab.add (z2NegAction.act true (b ())) (z4Ab.neg (b ()))
  generalize b () = v
  revert v
  decide


theorem d1F_val (n i k : Nat) (hk : k ≤ n + 1 + 1) :
    (delta1Face n i (⟨k, hk⟩ : Delta1Simplex (n + 1))).1 = if i < k then k - 1 else min k (n + 1) := by
  unfold delta1Face
  by_cases h : i < k <;> simp [h]

theorem d1D_val (n j k : Nat) (hk : k ≤ n + 1) :
    (delta1Deg n j (⟨k, hk⟩ : Delta1Simplex n)).1 = if j < k then k + 1 else k := by
  unfold delta1Deg
  by_cases h : j < k <;> simp [h]

theorem d1F_val' (n i : Nat) (s : Delta1Simplex (n + 1)) :
    (delta1Face n i s).1 = if i < s.1 then s.1 - 1 else min s.1 (n + 1) := by
  obtain ⟨k, hk⟩ := s; exact d1F_val n i k hk

theorem d1D_val' (n j : Nat) (s : Delta1Simplex n) :
    (delta1Deg n j s).1 = if j < s.1 then s.1 + 1 else s.1 := by
  obtain ⟨k, hk⟩ := s; exact d1D_val n j k hk

theorem d1_ff (n i j : Nat) (s : Delta1Simplex (n + 2)) (h1 : i ≤ j) (h2 : j ≤ n + 1) :
    delta1Face n i (delta1Face (n + 1) (j + 1) s) = delta1Face n j (delta1Face (n + 1) i s) := by
  obtain ⟨k, hk⟩ := s
  apply Subtype.ext
  simp only [d1F_val', d1D_val', d1F_val, d1D_val]
  split_ifs <;> omega

theorem d1_dd (n i j : Nat) (s : Delta1Simplex n) (h1 : i ≤ j) (h2 : j ≤ n) :
    delta1Deg (n + 1) (j + 1) (delta1Deg n i s) = delta1Deg (n + 1) i (delta1Deg n j s) := by
  obtain ⟨k, hk⟩ := s
  apply Subtype.ext
  simp only [d1F_val', d1D_val', d1F_val, d1D_val]
  split_ifs <;> omega

theorem d1_fdlt (n i j : Nat) (s : Delta1Simplex (n + 1)) (h1 : i < j) (h2 : j ≤ n + 1) :
    delta1Face (n + 1) i (delta1Deg (n + 1) j s) = delta1Deg n (j - 1) (delta1Face n i s) := by
  obtain ⟨k, hk⟩ := s
  apply Subtype.ext
  simp only [d1F_val', d1D_val', d1F_val, d1D_val]
  split_ifs <;> omega

theorem d1_fdeq (n j : Nat) (s : Delta1Simplex n) (h : j ≤ n) :
    delta1Face n j (delta1Deg n j s) = s := by
  obtain ⟨k, hk⟩ := s
  apply Subtype.ext
  simp only [d1F_val', d1D_val', d1F_val, d1D_val]
  split_ifs <;> omega

theorem d1_fdsucc (n j : Nat) (s : Delta1Simplex n) (h : j ≤ n) :
    delta1Face n (j + 1) (delta1Deg n j s) = s := by
  obtain ⟨k, hk⟩ := s
  apply Subtype.ext
  simp only [d1F_val', d1D_val', d1F_val, d1D_val]
  split_ifs <;> omega

theorem d1_fdgt (n i j : Nat) (s : Delta1Simplex (n + 1)) (h1 : j + 1 < i) (h2 : i ≤ n + 2) :
    delta1Face (n + 1) i (delta1Deg (n + 1) j s) = delta1Deg n j (delta1Face n (i - 1) s) := by
  obtain ⟨k, hk⟩ := s
  apply Subtype.ext
  simp only [d1F_val', d1D_val', d1F_val, d1D_val]
  split_ifs <;> omega

def cylSS {X : Nat → Type} (S : SimplicialSetOn X) : SimplicialSetOn (CylCarrier X) where
  face n i p := (S.face n i p.1, delta1Face n i p.2)
  deg n j p := (S.deg n j p.1, delta1Deg n j p.2)
  face_face n i j t h1 h2 := Prod.ext (S.face_face n i j t.1 h1 h2) (d1_ff n i j t.2 h1 h2)
  deg_deg n i j t h1 h2 := Prod.ext (S.deg_deg n i j t.1 h1 h2) (d1_dd n i j t.2 h1 h2)
  face_deg_lt n i j t h1 h2 := Prod.ext (S.face_deg_lt n i j t.1 h1 h2) (d1_fdlt n i j t.2 h1 h2)
  face_deg_eq n j t h := Prod.ext (S.face_deg_eq n j t.1 h) (d1_fdeq n j t.2 h)
  face_deg_succ n j t h := Prod.ext (S.face_deg_succ n j t.1 h) (d1_fdsucc n j t.2 h)
  face_deg_gt n i j t h1 h2 := Prod.ext (S.face_deg_gt n i j t.1 h1 h2) (d1_fdgt n i j t.2 h1 h2)

section PB

variable {X : Nat → Type} {Pi G : Type}
    (sX : SimplicialSetOn X) (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
    (u : SimplicialMap sX BPi)

def pbFace (n i : Nat) (p : PullbackCarrier X Pi G sX BPi u borelProjApp (n + 1)) :
    PullbackCarrier X Pi G sX BPi u borelProjApp n :=
  ⟨(sX.face n (min i (n + 1)) p.1.1, LPi.face n (min i (n + 1)) p.1.2), by
    rw [u.comm_face n _ (min_le_right _ _), p.2, ← hproj, ← hproj,
      proj.comm_face n _ (min_le_right _ _)]⟩

def pbDeg (n j : Nat) (p : PullbackCarrier X Pi G sX BPi u borelProjApp n) :
    PullbackCarrier X Pi G sX BPi u borelProjApp (n + 1) :=
  ⟨(sX.deg n (min j n) p.1.1, LPi.deg n (min j n) p.1.2), by
    rw [u.comm_deg n _ (min_le_right _ _), p.2, ← hproj, ← hproj,
      proj.comm_deg n _ (min_le_right _ _)]⟩

theorem pbFace_val (n i : Nat) (p : PullbackCarrier X Pi G sX BPi u borelProjApp (n + 1)) :
    (pbFace sX BPi LPi proj hproj u n i p).1 =
      (sX.face n (min i (n + 1)) p.1.1, LPi.face n (min i (n + 1)) p.1.2) := rfl

theorem pbDeg_val (n j : Nat) (p : PullbackCarrier X Pi G sX BPi u borelProjApp n) :
    (pbDeg sX BPi LPi proj hproj u n j p).1 =
      (sX.deg n (min j n) p.1.1, LPi.deg n (min j n) p.1.2) := rfl

def pbSS : SimplicialSetOn (PullbackCarrier X Pi G sX BPi u borelProjApp) where
  face := pbFace sX BPi LPi proj hproj u
  deg := pbDeg sX BPi LPi proj hproj u
  face_face n i j t h1 h2 := by
    apply Subtype.ext
    simp only [pbFace_val]
    rw [min_eq_left (show i ≤ n + 1 by omega), min_eq_left (show j + 1 ≤ n + 1 + 1 by omega),
      min_eq_left (show j ≤ n + 1 by omega), min_eq_left (show i ≤ n + 1 + 1 by omega)]
    exact Prod.ext (sX.face_face n i j _ h1 h2) (LPi.face_face n i j _ h1 h2)
  deg_deg n i j t h1 h2 := by
    apply Subtype.ext
    simp only [pbDeg_val]
    rw [min_eq_left (show i ≤ n by omega), min_eq_left (show j + 1 ≤ n + 1 by omega),
      min_eq_left (show j ≤ n by omega), min_eq_left (show i ≤ n + 1 by omega)]
    exact Prod.ext (sX.deg_deg n i j _ h1 h2) (LPi.deg_deg n i j _ h1 h2)
  face_deg_lt n i j t h1 h2 := by
    apply Subtype.ext
    simp only [pbDeg_val, pbFace_val]
    rw [min_eq_left (show i ≤ n + 1 + 1 by omega), min_eq_left (show j ≤ n + 1 by omega),
      min_eq_left (show j - 1 ≤ n by omega), min_eq_left (show i ≤ n + 1 by omega)]
    exact Prod.ext (sX.face_deg_lt n i j _ h1 h2) (LPi.face_deg_lt n i j _ h1 h2)
  face_deg_eq n j t h := by
    apply Subtype.ext
    simp only [pbDeg_val, pbFace_val]
    rw [min_eq_left (show j ≤ n by omega), min_eq_left (show j ≤ n + 1 by omega)]
    exact Prod.ext (sX.face_deg_eq n j _ h) (LPi.face_deg_eq n j _ h)
  face_deg_succ n j t h := by
    apply Subtype.ext
    simp only [pbDeg_val, pbFace_val]
    rw [min_eq_left (show j ≤ n by omega), min_eq_left (show j + 1 ≤ n + 1 by omega)]
    exact Prod.ext (sX.face_deg_succ n j _ h) (LPi.face_deg_succ n j _ h)
  face_deg_gt n i j t h1 h2 := by
    apply Subtype.ext
    simp only [pbDeg_val, pbFace_val]
    rw [min_eq_left (show i ≤ n + 1 + 1 by omega), min_eq_left (show j ≤ n + 1 by omega),
      min_eq_left (show j ≤ n by omega), min_eq_left (show i - 1 ≤ n + 1 by omega)]
    exact Prod.ext (sX.face_deg_gt n i j _ h1 h2) (LPi.face_deg_gt n i j _ h1 h2)

def piMap : SimplicialMap (pbSS sX BPi LPi proj hproj u) sX where
  app _ p := p.1.1
  comm_face n i h x := by
    show sX.face n (min i (n + 1)) x.1.1 = _
    rw [min_eq_left h]
  comm_deg n j h x := by
    show sX.deg n (min j n) x.1.1 = _
    rw [min_eq_left h]

end PB

theorem part2 : ∀ (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
        (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
        (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
        (u : SimplicialMap sX BPi),
      ∃ (P : SimplicialSetOn (PullbackCarrier X Pi G sX BPi u borelProjApp))
        (piP : SimplicialMap P sX)
        (cylX : SimplicialSetOn (CylCarrier X))
        (cylP : SimplicialSetOn (CylCarrier (PullbackCarrier X Pi G sX BPi u borelProjApp))),
        (∀ n p, piP.app n p = p.1.1) ∧
        (∀ (f : SimplicialMap sX LPi), (∀ n x, proj.app n (f.app n x) = u.app n x) →
          ∃ sec : SimplicialMap sX P,
            (∀ n x, piP.app n (sec.app n x) = x) ∧
            (∀ n x, (sec.app n x).1.2 = f.app n x)) ∧
        (∀ (sec : SimplicialMap sX P), (∀ n x, piP.app n (sec.app n x) = x) →
          ∃ f : SimplicialMap sX LPi,
            (∀ n x, proj.app n (f.app n x) = u.app n x) ∧
            (∀ n x, f.app n x = (sec.app n x).1.2)) ∧
        (∀ (f f' : SimplicialMap sX LPi)
            (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
            (hf' : ∀ n x, proj.app n (f'.app n x) = u.app n x)
            (H : SimplicialMap cylX LPi),
            (∀ n x, H.app n (cylIncl0 n x) = f.app n x) →
            (∀ n x, H.app n (cylIncl1 n x) = f'.app n x) →
            (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x) →
            ∃ (Hs : SimplicialMap cylX P),
              (∀ n p, piP.app n (Hs.app n p) = p.1) ∧
              (∀ n x, (Hs.app n (cylIncl0 n x)).1.2 = f.app n x) ∧
              (∀ n x, (Hs.app n (cylIncl1 n x)).1.2 = f'.app n x)) ∧
        (∀ (sec sec' : SimplicialMap sX P)
            (Hs : SimplicialMap cylX P),
            (∀ n p, piP.app n (Hs.app n p) = p.1) →
            (∀ n x, Hs.app n (cylIncl0 n x) = sec.app n x) →
            (∀ n x, Hs.app n (cylIncl1 n x) = sec'.app n x) →
            ∃ (H : SimplicialMap cylX LPi),
              (∀ n x, H.app n (cylIncl0 n x) = (sec.app n x).1.2) ∧
              (∀ n x, H.app n (cylIncl1 n x) = (sec'.app n x).1.2) ∧
              (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x)) ∧
        (∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
          cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2)) ∧
        (∀ n j, j ≤ n → ∀ p : CylCarrier X n,
          cylX.deg n j p = (sX.deg n j p.1, delta1Deg n j p.2)) ∧
        (∀ n i, i ≤ n + 1 → ∀ p : CylCarrier (PullbackCarrier X Pi G sX BPi u borelProjApp) (n + 1),
          cylP.face n i p = (P.face n i p.1, delta1Face n i p.2)) ∧
        (∀ n j, j ≤ n → ∀ p : CylCarrier (PullbackCarrier X Pi G sX BPi u borelProjApp) n,
          cylP.deg n j p = (P.deg n j p.1, delta1Deg n j p.2)) := by
  intro X Pi G sX gPi gG rho BPi LPi _ _ _ _ proj hproj u
  let P := pbSS sX BPi LPi proj hproj u
  refine ⟨P, piMap sX BPi LPi proj hproj u, cylSS sX, cylSS P, fun _ _ => rfl, ?_, ?_, ?_, ?_,
    fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · intro f hf
    refine ⟨{ app := fun n x => ⟨(x, f.app n x), by rw [← hproj]; exact (hf n x).symm⟩,
              comm_face := ?_, comm_deg := ?_ }, fun _ _ => rfl, fun _ _ => rfl⟩
    · intro n i h x
      apply Subtype.ext
      show (sX.face n i x, f.app n (sX.face n i x)) =
        (sX.face n (min i (n + 1)) x, LPi.face n (min i (n + 1)) (f.app (n + 1) x))
      rw [min_eq_left h, f.comm_face n i h]
    · intro n j h x
      apply Subtype.ext
      show (sX.deg n j x, f.app (n + 1) (sX.deg n j x)) =
        (sX.deg n (min j n) x, LPi.deg n (min j n) (f.app n x))
      rw [min_eq_left h, f.comm_deg n j h]
  · intro sec hsec
    refine ⟨{ app := fun n x => (sec.app n x).1.2, comm_face := ?_, comm_deg := ?_ }, ?_,
      fun _ _ => rfl⟩
    · intro n i h x
      show (sec.app n (sX.face n i x)).1.2 = _
      rw [sec.comm_face n i h]
      show LPi.face n (min i (n + 1)) _ = _
      rw [min_eq_left h]
    · intro n j h x
      show (sec.app (n + 1) (sX.deg n j x)).1.2 = _
      rw [sec.comm_deg n j h]
      show LPi.deg n (min j n) _ = _
      rw [min_eq_left h]
    · intro n x
      show proj.app n (sec.app n x).1.2 = _
      rw [hproj, ← (sec.app n x).2]
      exact congrArg (u.app n) (hsec n x)
  · intro f f' hf hf' H h0 h1 hH
    refine ⟨{ app := fun n p => ⟨(p.1, H.app n p), by
                have := hH n p.1 p.2
                rw [hproj] at this
                exact this.symm⟩,
              comm_face := ?_, comm_deg := ?_ }, fun _ _ => rfl, h0, h1⟩
    · intro n i h x
      apply Subtype.ext
      show (_, H.app n ((cylSS sX).face n i x)) =
        (sX.face n (min i (n + 1)) x.1, LPi.face n (min i (n + 1)) (H.app (n + 1) x))
      rw [min_eq_left h, H.comm_face n i h]
      rfl
    · intro n j h x
      apply Subtype.ext
      show (_, H.app (n + 1) ((cylSS sX).deg n j x)) =
        (sX.deg n (min j n) x.1, LPi.deg n (min j n) (H.app n x))
      rw [min_eq_left h, H.comm_deg n j h]
      rfl
  · intro sec sec' Hs hpi h0 h1
    refine ⟨{ app := fun n p => (Hs.app n p).1.2, comm_face := ?_, comm_deg := ?_ },
      fun n x => by rw [← h0], fun n x => by rw [← h1], ?_⟩
    · intro n i h x
      show (Hs.app n ((cylSS sX).face n i x)).1.2 = _
      rw [Hs.comm_face n i h]
      show LPi.face n (min i (n + 1)) _ = _
      rw [min_eq_left h]
    · intro n j h x
      show (Hs.app (n + 1) ((cylSS sX).deg n j x)).1.2 = _
      rw [Hs.comm_deg n j h]
      show LPi.deg n (min j n) _ = _
      rw [min_eq_left h]
    · intro n x s
      show proj.app n (Hs.app n (x, s)).1.2 = _
      rw [hproj, ← (Hs.app n (x, s)).2]
      exact congrArg (u.app n) (hpi n (x, s))


theorem part4 : ∀ (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (u : SimplicialMap sX BPi)
        (alpha : Twisted1Cocycle gPi gG rho sX BPi u),
      (∀ v : X 0, ∀ g : G,
        twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.deg 0 0 v) g = g) ∧
      (∀ s : X 2, ∀ g : G,
        twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.face 1 2 s)
          (twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.face 1 0 s) g) =
        twistedBundleTransition gPi gG rho sX BPi u alpha.val (sX.face 1 1 s) g) ∧
      (∀ (b : X 0 → G) (alpha' : X 1 → G),
        (∀ e : X 1, gG.add (alpha' e) (gG.neg (alpha.val e)) =
          twisted1Coboundary gPi gG rho sX BPi u b e) →
        ∀ (e : X 1) (g : G),
          gG.add (twistedBundleTransition gPi gG rho sX BPi u alpha.val e g)
            (gG.neg (b (sX.face 0 1 e))) =
          twistedBundleTransition gPi gG rho sX BPi u alpha' e
            (gG.add g (gG.neg (b (sX.face 0 0 e))))) := by
  intro X Pi G sX gPi gG rho BPi hBPi_f hBPi_d u alpha
  refine ⟨?_, ?_, ?_⟩
  · intro v g
    unfold twistedBundleTransition
    rw [alpha.norm, u.comm_deg 0 0 le_rfl, hBPi_d 0 0 le_rfl]
    show gG.add gG.zero (rho.act gPi.one g) = g
    rw [rho.act_one, gG.zero_add]
  · intro s g
    unfold twistedBundleTransition
    rw [alpha.cocycle s, u.comm_face 1 1 (by omega), u.comm_face 1 2 (by omega),
      u.comm_face 1 0 (by omega), hBPi_f 1 1 (by omega), hBPi_f 1 2 (by omega),
      hBPi_f 1 0 (by omega)]
    generalize u.app 2 s = T
    obtain ⟨a, c, ⟨⟩⟩ := T
    show gG.add _ (rho.act a (gG.add _ (rho.act c g))) = gG.add (gG.add _ (rho.act a _)) (rho.act (gPi.mul a c) g)
    rw [rho.act_add, rho.act_mul, gG.add_assoc]
  · intro b alpha' hb e g
    have h := hb e
    unfold twisted1Coboundary at h
    unfold twistedBundleTransition
    rw [rho.act_add, act_neg']
    let _i := toACG gG
    have hadd : ∀ a c, gG.add a c = a + c := fun _ _ => rfl
    have hneg : ∀ a, gG.neg a = -a := fun _ => rfl
    simp only [hadd, hneg] at h ⊢
    have h2 : alpha' e = rho.act (u.app 1 e).1 (b (sX.face 0 0 e)) + -b (sX.face 0 1 e) +
        alpha.val e := by
      rw [← h]; abel
    rw [h2]; abel

section P3

variable {X : Nat → Type} (sX : SimplicialSetOn X)

def fe : (n : Nat) → X (n + 1) → X 1
  | 0, x => x
  | n + 1, x => fe n (sX.face (n + 1) (n + 2) x)

def front2 : (n : Nat) → X (n + 2) → X 2
  | 0, x => x
  | n + 1, x => front2 n (sX.face (n + 2) (n + 3) x)

theorem fe_succ (n : Nat) (x : X (n + 2)) : fe sX (n + 1) x = sX.face 1 2 (front2 sX n x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih _

theorem fe_face1 (n : Nat) (x : X (n + 2)) :
    fe sX n (sX.face (n + 1) 1 x) = sX.face 1 1 (front2 sX n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show fe sX n (sX.face (n + 1) (n + 2) (sX.face (n + 2) 1 x)) = _
    rw [← sX.face_face (n + 1) 1 (n + 2) x (by omega) (by omega)]
    exact ih _

theorem fe_face0 (n : Nat) (x : X (n + 2)) :
    fe sX n (sX.face (n + 1) 0 x) = sX.face 1 0 (front2 sX n x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show fe sX n (sX.face (n + 1) (n + 2) (sX.face (n + 2) 0 x)) = _
    rw [← sX.face_face (n + 1) 0 (n + 2) x (by omega) (by omega)]
    exact ih _

theorem fe_faceHigh : ∀ (n i : Nat) (x : X (n + 2)), i + 2 ≤ n + 2 →
    fe sX n (sX.face (n + 1) (i + 2) x) = fe sX (n + 1) x := by
  intro n
  induction n with
  | zero => intro i x hi; obtain rfl : i = 0 := by omega
            rfl
  | succ n ih =>
    intro i x hi
    rcases Nat.lt_or_ge i (n + 1) with h | h
    · show fe sX n (sX.face (n + 1) (n + 2) (sX.face (n + 2) (i + 2) x)) =
        fe sX (n + 1) (sX.face (n + 2) (n + 3) x)
      rw [← sX.face_face (n + 1) (i + 2) (n + 2) x (by omega) (by omega)]
      exact ih i _ (by omega)
    · obtain rfl : i = n + 1 := by omega
      rfl

theorem fe_deg0 : ∀ (n : Nat) (x : X n), ∃ v, fe sX n (sX.deg n 0 x) = sX.deg 0 0 v := by
  intro n
  induction n with
  | zero => intro x; exact ⟨x, rfl⟩
  | succ n ih =>
    intro x
    show ∃ v, fe sX n (sX.face (n + 1) (n + 2) (sX.deg (n + 1) 0 x)) = _
    rw [sX.face_deg_gt n (n + 2) 0 x (by omega) (by omega)]
    exact ih _

theorem fe_degSucc : ∀ (n j : Nat) (x : X (n + 1)), j ≤ n →
    fe sX (n + 1) (sX.deg (n + 1) (j + 1) x) = fe sX n x := by
  intro n
  induction n with
  | zero =>
    intro j x hj
    obtain rfl : j = 0 := by omega
    exact sX.face_deg_succ 1 1 x (by omega)
  | succ n ih =>
    intro j x hj
    show fe sX (n + 1) (sX.face (n + 2) (n + 3) (sX.deg (n + 2) (j + 1) x)) =
      fe sX n (sX.face (n + 1) (n + 2) x)
    rcases Nat.lt_or_ge j (n + 1) with h | h
    · rw [sX.face_deg_gt (n + 1) (n + 3) (j + 1) x (by omega) (by omega)]
      exact ih j _ (by omega)
    · obtain rfl : j = n + 1 := by omega
      rw [sX.face_deg_succ (n + 2) (n + 2) x (by omega)]
      rfl

variable {K : Type} (gK : GroupData K) {S : SimplicialSetOn (NerveTuple K)}
  (hS : ∀ n i, i ≤ n + 1 → ∀ t, S.face n i t = nerveFace gK n i t)
  (hSd : ∀ n j, j ≤ n → ∀ t, S.deg n j t = nerveDeg gK n j t)
  (g : SimplicialMap sX S)

include hS in
theorem map_tail (n : Nat) (x : X (n + 1)) : (g.app (n + 1) x).2 = g.app n (sX.face n 0 x) := by
  rw [g.comm_face n 0 (by omega), hS n 0 (by omega)]
  generalize g.app (n + 1) x = t
  cases n with
  | zero => rfl
  | succ n => obtain ⟨a, r⟩ := t; rfl

include hS in
theorem map_head : ∀ (n : Nat) (x : X (n + 1)), (g.app (n + 1) x).1 = (g.app 1 (fe sX n x)).1 := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
    intro x
    show _ = (g.app 1 (fe sX n (sX.face (n + 1) (n + 2) x))).1
    rw [← ih, g.comm_face (n + 1) (n + 2) (by omega), hS (n + 1) (n + 2) (by omega)]
    generalize g.app (n + 2) x = t
    obtain ⟨a, r⟩ := t
    rfl

include hS in
theorem map_faceHigh (n i : Nat) (x : X (n + 2)) (hi : i + 2 ≤ n + 2) :
    (g.app (n + 1) (sX.face (n + 1) (i + 2) x)).1 = (g.app (n + 2) x).1 := by
  rw [g.comm_face (n + 1) (i + 2) (by omega), hS (n + 1) (i + 2) (by omega)]
  generalize g.app (n + 2) x = t
  obtain ⟨a, r⟩ := t
  rfl

include hS in
theorem map_face1 (n : Nat) (x : X (n + 2)) :
    (g.app (n + 1) (sX.face (n + 1) 1 x)).1 =
      gK.mul (g.app (n + 2) x).1 (g.app (n + 1) (sX.face (n + 1) 0 x)).1 := by
  rw [g.comm_face (n + 1) 1 (by omega), hS (n + 1) 1 (by omega),
    g.comm_face (n + 1) 0 (by omega), hS (n + 1) 0 (by omega)]
  generalize g.app (n + 2) x = t
  obtain ⟨a, c, r⟩ := t
  rfl

include hSd in
theorem map_deg0 (n : Nat) (x : X n) : (g.app (n + 1) (sX.deg n 0 x)).1 = gK.one := by
  rw [g.comm_deg n 0 (by omega), hSd n 0 (by omega)]
  cases n with
  | zero => rfl
  | succ n => rfl

include hSd in
theorem map_degSucc (n j : Nat) (x : X (n + 1)) (hj : j ≤ n) :
    (g.app (n + 2) (sX.deg (n + 1) (j + 1) x)).1 = (g.app (n + 1) x).1 := by
  rw [g.comm_deg (n + 1) (j + 1) (by omega), hSd (n + 1) (j + 1) (by omega)]
  generalize g.app (n + 1) x = t
  obtain ⟨a, r⟩ := t
  rfl

end P3


section P3b

variable {X : Nat → Type} {Pi G : Type} (sX : SimplicialSetOn X) {gPi : GroupData Pi}
  {gG : AbGroupData G} {rho : GroupActionData Pi G gPi gG}
  {BPi : SimplicialSetOn (NerveTuple Pi)}
  (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
  (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
  (u : SimplicialMap sX BPi)

def fA (alpha : X 1 → G) : (n : Nat) → X n → NerveTuple (G × Pi) n
  | 0, _ => ()
  | n + 1, x => ((alpha (fe sX n x), (u.app (n + 1) x).1), fA alpha n (sX.face n 0 x))

include hBPi_f in
theorem fA_face (alpha : Twisted1Cocycle gPi gG rho sX BPi u) : ∀ (n i : Nat) (x : X (n + 1)),
    i ≤ n + 1 → fA sX u alpha.val n (sX.face n i x) =
      nerveFace (semidirectGroup gPi gG rho) n i (fA sX u alpha.val (n + 1) x) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro i x hi
    rcases i with _ | _ | i
    · rfl
    · simp only [fA, nerveFace]
      rw [sX.face_face m 0 0 x le_rfl (by omega)]
      congr 1
      rw [fe_face1, fe_face0, map_face1 sX gPi hBPi_f u m x, alpha.cocycle,
        map_head sX gPi hBPi_f u (m + 1) x, fe_succ]
      rfl
    · have e1 : fA sX u alpha.val (m + 2) x = ((alpha.val (fe sX (m + 1) x), (u.app (m + 2) x).1),
          fA sX u alpha.val (m + 1) (sX.face (m + 1) 0 x)) := rfl
      have e2 : fA sX u alpha.val (m + 1) (sX.face (m + 1) (i + 2) x) =
          ((alpha.val (fe sX m (sX.face (m + 1) (i + 2) x)), (u.app (m + 1) (sX.face (m + 1) (i + 2) x)).1),
          fA sX u alpha.val m (sX.face m 0 (sX.face (m + 1) (i + 2) x))) := rfl
      have e3 : ∀ a (r : NerveTuple (G × Pi) (m + 1)), nerveFace (semidirectGroup gPi gG rho) (m + 1) (i + 2) (a, r) =
          (a, nerveFace (semidirectGroup gPi gG rho) m (i + 1) r) := fun _ _ => rfl
      rw [e1, e2, e3, ← ih (i + 1) _ (by omega), sX.face_face m 0 (i + 1) x (by omega) (by omega)]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · show alpha.val _ = alpha.val _
        rw [fe_faceHigh sX m i x (by omega)]
      · exact map_faceHigh sX gPi hBPi_f u m i x (by omega)

include hBPi_d in
theorem fA_deg (alpha : Twisted1Cocycle gPi gG rho sX BPi u) : ∀ (n j : Nat) (x : X n),
    j ≤ n → fA sX u alpha.val (n + 1) (sX.deg n j x) =
      nerveDeg (semidirectGroup gPi gG rho) n j (fA sX u alpha.val n x) := by
  intro n
  induction n with
  | zero =>
    intro j x hj
    obtain rfl : j = 0 := by omega
    simp only [fA]
    rw [map_deg0 sX gPi hBPi_d u 0 x]
    show ((alpha.val (sX.deg 0 0 x), gPi.one), ()) = _
    rw [alpha.norm]
    rfl
  | succ m ih =>
    intro j x hj
    rcases j with _ | j
    · simp only [fA]
      obtain ⟨v, hv⟩ := fe_deg0 sX (m + 1) x
      rw [sX.face_deg_eq (m + 1) 0 x (by omega), hv, alpha.norm, map_deg0 sX gPi hBPi_d u (m + 1) x]
      rfl
    · simp only [fA, nerveDeg]
      rw [← ih j _ (by omega), sX.face_deg_lt m 0 (j + 1) x (by omega) (by omega),
        fe_degSucc sX m j x (by omega), map_degSucc sX gPi hBPi_d u m j x (by omega)]
      simp only [Nat.add_sub_cancel]
      rfl

include hBPi_f in
theorem fA_proj (alpha : X 1 → G) : ∀ (n : Nat) (x : X n),
    borelProjApp n (fA sX u alpha n x) = u.app n x := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x
    simp only [fA, borelProjApp]
    rw [ih, ← map_tail sX gPi hBPi_f u n x]
    rfl

end P3b

theorem part3ab (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
        (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
        (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
        (u : SimplicialMap sX BPi) :
      (∀ (f : SimplicialMap sX LPi), (∀ n x, proj.app n (f.app n x) = u.app n x) →
        ∃ alpha : Twisted1Cocycle gPi gG rho sX BPi u,
          ∀ e : X 1, alpha.val e = (f.app 1 e).1.1) ∧
      (∀ (alpha : Twisted1Cocycle gPi gG rho sX BPi u),
        ∃ f : SimplicialMap sX LPi,
          (∀ n x, proj.app n (f.app n x) = u.app n x) ∧
          (∀ e : X 1, (f.app 1 e).1.1 = alpha.val e)) := by
  refine ⟨?_, ?_⟩
  · intro f hf
    refine ⟨{ val := fun e => (f.app 1 e).1.1, norm := ?_, cocycle := ?_ }, fun _ => rfl⟩
    · intro v
      show (f.app 1 (sX.deg 0 0 v)).1.1 = gG.zero
      rw [f.comm_deg 0 0 le_rfl, hLPi_d 0 0 le_rfl]
      rfl
    · intro s
      show (f.app 1 (sX.face 1 1 s)).1.1 = gG.add (f.app 1 (sX.face 1 2 s)).1.1
        (rho.act (u.app 1 (sX.face 1 2 s)).1 (f.app 1 (sX.face 1 0 s)).1.1)
      rw [← hf 1 (sX.face 1 2 s), hproj, f.comm_face 1 1 (by omega), f.comm_face 1 2 (by omega),
        f.comm_face 1 0 (by omega), hLPi_f 1 1 (by omega), hLPi_f 1 2 (by omega),
        hLPi_f 1 0 (by omega)]
      generalize f.app 2 s = T
      obtain ⟨a, c, ⟨⟩⟩ := T
      rfl
  · intro alpha
    refine ⟨{ app := fA sX u alpha.val, comm_face := ?_, comm_deg := ?_ }, ?_, fun _ => rfl⟩
    · intro n i h x
      rw [hLPi_f n i h]
      exact fA_face sX hBPi_f u alpha n i x h
    · intro n j h x
      rw [hLPi_d n j h]
      exact fA_deg sX hBPi_d u alpha n j x h
    · intro n x
      rw [hproj]
      exact fA_proj sX hBPi_f u alpha.val n x


theorem part3c_fwd {X : Nat → Type} {Pi G : Type}
    (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG)
    (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
    (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
    (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
    (u : SimplicialMap sX BPi)
    (f f' : SimplicialMap sX LPi)
    (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
    (cylX : SimplicialSetOn (CylCarrier X))
    (hcyl_f : ∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
      cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2))
    (H : SimplicialMap cylX LPi)
    (h0 : ∀ n x, H.app n (cylIncl0 n x) = f.app n x)
    (h1 : ∀ n x, H.app n (cylIncl1 n x) = f'.app n x)
    (hp : ∀ n x s, proj.app n (H.app n (x, s)) = u.app n x) :
    ∃ b : X 0 → G, ∀ e : X 1,
      gG.add ((f'.app 1 e).1.1) (gG.neg ((f.app 1 e).1.1)) =
        twisted1Coboundary gPi gG rho sX BPi u b e := by
  let s1 : Delta1Simplex 1 := ⟨1, by omega⟩
  refine ⟨fun v => (H.app 1 ((sX.deg 0 0 v, s1) : CylCarrier X 1)).1.1, fun e => ?_⟩
  have key : ∀ (σ : CylCarrier X 2) (i : Nat) (hi : i ≤ 2) (y : CylCarrier X 1),
      sX.face 1 i σ.1 = y.1 → (delta1Face 1 i σ.2).1 = y.2.1 →
      H.app 1 y = nerveFace (semidirectGroup gPi gG rho) 1 i (H.app 2 σ) := by
    intro σ i hi y hy1 hy2
    rw [← hLPi_f 1 i hi, ← H.comm_face 1 i hi, hcyl_f 1 i hi]
    congr 1
    exact Prod.ext hy1.symm (Subtype.ext hy2.symm)
  have hpv : ∀ v, (H.app 1 ((sX.deg 0 0 v, s1) : CylCarrier X 1)).1.2 = gPi.one := by
    intro v
    have := hp 1 (sX.deg 0 0 v) s1
    rw [hproj, u.comm_deg 0 0 le_rfl, hBPi_d 0 0 le_rfl] at this
    exact congrArg Prod.fst this
  have hfe : (f.app 1 e).1.2 = (u.app 1 e).1 := by
    have := hf 1 e
    rw [hproj] at this
    exact congrArg Prod.fst this
  let σ1 : CylCarrier X 2 := (sX.deg 1 1 e, ⟨2, by omega⟩)
  let σ2 : CylCarrier X 2 := (sX.deg 1 0 e, ⟨1, by omega⟩)
  have k1 := key σ1 2 (by omega) (cylIncl0 1 e) (sX.face_deg_succ 1 1 e le_rfl)
    (by simp only [σ1, d1F_val, cylIncl0]; decide)
  have k2 := key σ1 0 (by omega) ((sX.deg 0 0 (sX.face 0 0 e), s1) : CylCarrier X 1)
    (sX.face_deg_lt 0 0 1 e (by omega) (by omega)) (by simp only [σ1, s1, d1F_val]; decide)
  have k3 := key σ1 1 (by omega) ((e, s1) : CylCarrier X 1)
    (sX.face_deg_eq 1 1 e le_rfl) (by simp only [σ1, s1, d1F_val]; decide)
  have k4 := key σ2 2 (by omega) ((sX.deg 0 0 (sX.face 0 1 e), s1) : CylCarrier X 1)
    (sX.face_deg_gt 0 2 0 e (by omega) (by omega)) (by simp only [σ2, s1, d1F_val]; decide)
  have k5 := key σ2 0 (by omega) (cylIncl1 1 e)
    (sX.face_deg_eq 1 0 e (by omega)) (by simp only [σ2, d1F_val, cylIncl1]; decide)
  have k6 := key σ2 1 (by omega) ((e, s1) : CylCarrier X 1)
    (sX.face_deg_succ 1 0 e (by omega)) (by simp only [σ2, s1, d1F_val]; decide)
  rw [h0] at k1
  rw [h1] at k5
  have hpv1 := hpv (sX.face 0 0 e)
  have hpv0 := hpv (sX.face 0 1 e)
  generalize H.app 2 σ1 = T1 at k1 k2 k3
  generalize H.app 2 σ2 = T2 at k4 k5 k6
  obtain ⟨a, c, ⟨⟩⟩ := T1
  obtain ⟨a', c', ⟨⟩⟩ := T2
  have k36 := k3.symm.trans k6
  change ((semidirectGroup gPi gG rho).mul a c, ()) = ((semidirectGroup gPi gG rho).mul a' c', ()) at k36
  change f.app 1 e = (a, ()) at k1
  change H.app 1 ((sX.deg 0 0 (sX.face 0 0 e), s1) : CylCarrier X 1) = (c, ()) at k2
  change H.app 1 ((sX.deg 0 0 (sX.face 0 1 e), s1) : CylCarrier X 1) = (a', ()) at k4
  change f'.app 1 e = (c', ()) at k5
  have kk := congrArg (fun z => z.1.1) k36
  simp only [semidirectGroup] at kk
  unfold twisted1Coboundary
  show gG.add (f'.app 1 e).1.1 (gG.neg (f.app 1 e).1.1) =
    gG.add (rho.act (u.app 1 e).1 (H.app 1 ((sX.deg 0 0 (sX.face 0 0 e), s1) : CylCarrier X 1)).1.1)
      (gG.neg (H.app 1 ((sX.deg 0 0 (sX.face 0 1 e), s1) : CylCarrier X 1)).1.1)
  have ha : (f.app 1 e).1 = a := congrArg Prod.fst k1
  have hc : (H.app 1 ((sX.deg 0 0 (sX.face 0 0 e), s1) : CylCarrier X 1)).1 = c := congrArg Prod.fst k2
  have ha' : (H.app 1 ((sX.deg 0 0 (sX.face 0 1 e), s1) : CylCarrier X 1)).1 = a' := congrArg Prod.fst k4
  have hc' : (f'.app 1 e).1 = c' := congrArg Prod.fst k5
  rw [ha, hc', hc, ha']
  rw [ha] at hfe
  rw [hc] at hpv1
  rw [ha'] at hpv0
  rw [hfe] at kk
  rw [hpv0, rho.act_one] at kk
  let _i := toACG gG
  have hadd : ∀ a c, gG.add a c = a + c := fun _ _ => rfl
  have hneg : ∀ a, gG.neg a = -a := fun _ => rfl
  simp only [hadd, hneg] at kk ⊢
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]
  rw [add_comm c'.1, ← kk]
  abel


section P3c

variable {X : Nat → Type} {Pi G : Type} (sX : SimplicialSetOn X) (gPi : GroupData Pi)
  (gG : AbGroupData G) (rho : GroupActionData Pi G gPi gG)
  {BPi : SimplicialSetOn (NerveTuple Pi)} {LPi : SimplicialSetOn (NerveTuple (G × Pi))}
  (f f' : SimplicialMap sX LPi) (b : X 0 → G)

def Ek (n : Nat) (x : X (n + 1)) (k : Nat) : G × Pi :=
  if 2 ≤ k then (f.app (n + 1) x).1
  else if k = 1 then
    (semidirectGroup gPi gG rho).mul (f.app (n + 1) x).1 (b (sX.face 0 0 (fe sX n x)), gPi.one)
  else (f'.app (n + 1) x).1

def Hfun : (n : Nat) → X n → Delta1Simplex n → NerveTuple (G × Pi) n
  | 0, _, _ => ()
  | n + 1, x, s => (Ek sX gPi gG rho f f' b n x s.1, Hfun n (sX.face n 0 x) (delta1Face n 0 s))

theorem semi_assoc (a c d : G × Pi) :
    (semidirectGroup gPi gG rho).mul ((semidirectGroup gPi gG rho).mul a c) d =
      (semidirectGroup gPi gG rho).mul a ((semidirectGroup gPi gG rho).mul c d) :=
  (semidirectGroup gPi gG rho).mul_assoc a c d

variable (u : SimplicialMap sX BPi) (proj : SimplicialMap LPi BPi)
  (hproj : ∀ n t, proj.app n t = borelProjApp n t)
  (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
  (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
  (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
  (hf' : ∀ n x, proj.app n (f'.app n x) = u.app n x)
  (hb : ∀ e : X 1, gG.add ((f'.app 1 e).1.1) (gG.neg ((f.app 1 e).1.1)) =
            twisted1Coboundary gPi gG rho sX BPi u b e)

include hproj hf in
theorem fst_snd (n : Nat) (x : X (n + 1)) : (f.app (n + 1) x).1.2 = (u.app (n + 1) x).1 := by
  have := hf (n + 1) x
  rw [hproj] at this
  rw [← this]
  generalize f.app (n + 1) x = t
  obtain ⟨a, r⟩ := t
  rfl

include hproj hf hf' hb hLPi_f in
theorem transEq (n : Nat) (x : X (n + 1)) :
    (semidirectGroup gPi gG rho).mul (f.app (n + 1) x).1 (b (sX.face 0 0 (fe sX n x)), gPi.one) =
      (semidirectGroup gPi gG rho).mul (b (sX.face 0 1 (fe sX n x)), gPi.one) (f'.app (n + 1) x).1 := by
  rw [map_head sX _ hLPi_f f n x, map_head sX _ hLPi_f f' n x]
  generalize fe sX n x = e
  have h1 := fst_snd sX f u proj hproj hf 0 e
  have h2 := fst_snd sX f' u proj hproj hf' 0 e
  have h3 := hb e
  unfold twisted1Coboundary at h3
  generalize (f.app 1 e).1 = A at h1 h3 ⊢
  generalize (f'.app 1 e).1 = A' at h2 h3 ⊢
  obtain ⟨α, p⟩ := A
  obtain ⟨α', p'⟩ := A'
  simp only at h1 h2 h3
  subst h1 h2
  simp only [semidirectGroup]
  rw [rho.act_one, gPi.mul_one, gPi.one_mul]
  congr 1
  let _i := toACG gG
  have hadd : ∀ a c, gG.add a c = a + c := fun _ _ => rfl
  have hneg : ∀ a, gG.neg a = -a := fun _ => rfl
  simp only [hadd, hneg] at h3 ⊢
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add] at h3
  rw [add_comm (b _), h3]
  exact add_comm _ _

theorem Ek_ge2 (n : Nat) (x : X (n + 1)) (k : Nat) (h : 2 ≤ k) :
    Ek sX gPi gG rho f f' b n x k = (f.app (n + 1) x).1 := if_pos h

theorem Ek_one (n : Nat) (x : X (n + 1)) :
    Ek sX gPi gG rho f f' b n x 1 =
      (semidirectGroup gPi gG rho).mul (f.app (n + 1) x).1 (b (sX.face 0 0 (fe sX n x)), gPi.one) := rfl

theorem Ek_zero (n : Nat) (x : X (n + 1)) :
    Ek sX gPi gG rho f f' b n x 0 = (f'.app (n + 1) x).1 := rfl

include hproj hf hf' hb hLPi_f in
theorem E_face1 (m : Nat) (x : X (m + 2)) (s : Delta1Simplex (m + 2)) :
    Ek sX gPi gG rho f f' b m (sX.face (m + 1) 1 x) (delta1Face (m + 1) 1 s).1 =
      (semidirectGroup gPi gG rho).mul (Ek sX gPi gG rho f f' b (m + 1) x s.1)
        (Ek sX gPi gG rho f f' b m (sX.face (m + 1) 0 x) (delta1Face (m + 1) 0 s).1) := by
  obtain ⟨k, hk⟩ := s
  change Ek sX gPi gG rho f f' b m (sX.face (m + 1) 1 x) (delta1Face (m + 1) 1 ⟨k, hk⟩).1 =
    (semidirectGroup gPi gG rho).mul (Ek sX gPi gG rho f f' b (m + 1) x k)
      (Ek sX gPi gG rho f f' b m (sX.face (m + 1) 0 x) (delta1Face (m + 1) 0 ⟨k, hk⟩).1)
  have F1 := map_face1 sX (semidirectGroup gPi gG rho) hLPi_f f m x
  have F1' := map_face1 sX (semidirectGroup gPi gG rho) hLPi_f f' m x
  have V1 : sX.face 0 0 (fe sX m (sX.face (m + 1) 1 x)) = sX.face 0 0 (fe sX m (sX.face (m + 1) 0 x)) := by
    rw [fe_face1, fe_face0, sX.face_face 0 0 0 _ le_rfl (by omega)]
  have V0 : sX.face 0 1 (fe sX m (sX.face (m + 1) 1 x)) = sX.face 0 1 (fe sX (m + 1) x) := by
    rw [fe_face1, fe_succ, sX.face_face 0 1 1 _ le_rfl le_rfl]
  have T1 := transEq sX gPi gG rho f f' b u proj hproj hLPi_f hf hf' hb m (sX.face (m + 1) 1 x)
  have T2 := transEq sX gPi gG rho f f' b u proj hproj hLPi_f hf hf' hb (m + 1) x
  rcases (by omega : 3 ≤ k ∨ k = 2 ∨ k = 1 ∨ k = 0) with h | h | h | h
  · have e1 : (delta1Face (m + 1) 1 (⟨k, hk⟩ : Delta1Simplex (m + 2))).1 = k - 1 := by
      rw [d1F_val, if_pos (by omega)]
    have e0 : (delta1Face (m + 1) 0 (⟨k, hk⟩ : Delta1Simplex (m + 2))).1 = k - 1 := by
      rw [d1F_val, if_pos (by omega)]
    rw [e1, e0, Ek_ge2 sX gPi gG rho f f' b m _ (k - 1) (by omega),
      Ek_ge2 sX gPi gG rho f f' b m _ (k - 1) (by omega),
      Ek_ge2 sX gPi gG rho f f' b (m + 1) x k (by omega)]
    exact F1
  · subst h
    have e1 : (delta1Face (m + 1) 1 (⟨2, hk⟩ : Delta1Simplex (m + 2))).1 = 1 := by
      rw [d1F_val]; rfl
    have e0 : (delta1Face (m + 1) 0 (⟨2, hk⟩ : Delta1Simplex (m + 2))).1 = 1 := by
      rw [d1F_val]; rfl
    rw [e1, e0, Ek_one, Ek_one, Ek_ge2 sX gPi gG rho f f' b (m + 1) x 2 le_rfl, F1, V1,
      semi_assoc]
  · subst h
    have e1 : (delta1Face (m + 1) 1 (⟨1, hk⟩ : Delta1Simplex (m + 2))).1 = 1 := by
      rw [d1F_val]; rfl
    have e0 : (delta1Face (m + 1) 0 (⟨1, hk⟩ : Delta1Simplex (m + 2))).1 = 0 := by
      rw [d1F_val]; rfl
    rw [e1, e0, Ek_one, Ek_zero, Ek_one, T1, T2, F1', V0, semi_assoc]
  · subst h
    have e1 : (delta1Face (m + 1) 1 (⟨0, hk⟩ : Delta1Simplex (m + 2))).1 = 0 := by
      rw [d1F_val]; rfl
    have e0 : (delta1Face (m + 1) 0 (⟨0, hk⟩ : Delta1Simplex (m + 2))).1 = 0 := by
      rw [d1F_val]; rfl
    rw [e1, e0, Ek_zero, Ek_zero, Ek_zero]
    exact F1'

include hLPi_f in
theorem E_faceHigh (m i : Nat) (x : X (m + 2)) (s : Delta1Simplex (m + 2)) (hi : i + 2 ≤ m + 2) :
    Ek sX gPi gG rho f f' b m (sX.face (m + 1) (i + 2) x) (delta1Face (m + 1) (i + 2) s).1 =
      Ek sX gPi gG rho f f' b (m + 1) x s.1 := by
  obtain ⟨k, hk⟩ := s
  rw [d1F_val]
  unfold Ek
  rw [fe_faceHigh sX m i x hi, map_faceHigh sX _ hLPi_f f m i x hi,
    map_faceHigh sX _ hLPi_f f' m i x hi]
  dsimp only
  split_ifs <;> first | rfl | omega

include hLPi_d in
theorem E_deg0 (n : Nat) (x : X n) (s : Delta1Simplex n) :
    Ek sX gPi gG rho f f' b n (sX.deg n 0 x) (delta1Deg n 0 s).1 = (semidirectGroup gPi gG rho).one := by
  obtain ⟨k, hk⟩ := s
  rw [d1D_val]
  by_cases h : k = 0
  · subst h
    rw [if_neg (by omega), Ek_zero]
    exact map_deg0 sX _ hLPi_d f' n x
  · rw [if_pos (by omega), Ek_ge2 _ _ _ _ _ _ _ _ _ _ (by omega)]
    exact map_deg0 sX _ hLPi_d f n x

include hLPi_d in
theorem E_degSucc (m j : Nat) (x : X (m + 1)) (s : Delta1Simplex (m + 1)) (hj : j ≤ m) :
    Ek sX gPi gG rho f f' b (m + 1) (sX.deg (m + 1) (j + 1) x) (delta1Deg (m + 1) (j + 1) s).1 =
      Ek sX gPi gG rho f f' b m x s.1 := by
  obtain ⟨k, hk⟩ := s
  rw [d1D_val]
  unfold Ek
  rw [fe_degSucc sX m j x hj, map_degSucc sX _ hLPi_d f m j x hj,
    map_degSucc sX _ hLPi_d f' m j x hj]
  dsimp only
  split_ifs <;> first | rfl | omega

include hproj hf hf' in
theorem Ek_snd (n : Nat) (x : X (n + 1)) (k : Nat) :
    (Ek sX gPi gG rho f f' b n x k).2 = (u.app (n + 1) x).1 := by
  unfold Ek
  split_ifs
  · exact fst_snd sX f u proj hproj hf n x
  · show gPi.mul _ gPi.one = _
    rw [gPi.mul_one]
    exact fst_snd sX f u proj hproj hf n x
  · exact fst_snd sX f' u proj hproj hf' n x

include hproj hf hf' hb hLPi_f in
theorem HF_face : ∀ (n i : Nat) (x : X (n + 1)) (s : Delta1Simplex (n + 1)), i ≤ n + 1 →
    Hfun sX gPi gG rho f f' b n (sX.face n i x) (delta1Face n i s) =
      nerveFace (semidirectGroup gPi gG rho) n i (Hfun sX gPi gG rho f f' b (n + 1) x s) := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ m ih =>
    intro i x s hi
    rcases i with _ | _ | i
    · rfl
    · have e1 : Hfun sX gPi gG rho f f' b (m + 2) x s =
          (Ek sX gPi gG rho f f' b (m + 1) x s.1,
            (Ek sX gPi gG rho f f' b m (sX.face (m + 1) 0 x) (delta1Face (m + 1) 0 s).1,
              Hfun sX gPi gG rho f f' b m (sX.face m 0 (sX.face (m + 1) 0 x))
                (delta1Face m 0 (delta1Face (m + 1) 0 s)))) := rfl
      have e2 : Hfun sX gPi gG rho f f' b (m + 1) (sX.face (m + 1) 1 x) (delta1Face (m + 1) 1 s) =
          (Ek sX gPi gG rho f f' b m (sX.face (m + 1) 1 x) (delta1Face (m + 1) 1 s).1,
            Hfun sX gPi gG rho f f' b m (sX.face m 0 (sX.face (m + 1) 1 x))
              (delta1Face m 0 (delta1Face (m + 1) 1 s))) := rfl
      rw [e1, e2, E_face1 sX gPi gG rho f f' b u proj hproj hLPi_f hf hf' hb m x s,
        sX.face_face m 0 0 x le_rfl (by omega), d1_ff m 0 0 s le_rfl (by omega)]
      rfl
    · have e1 : Hfun sX gPi gG rho f f' b (m + 2) x s =
          (Ek sX gPi gG rho f f' b (m + 1) x s.1,
            Hfun sX gPi gG rho f f' b (m + 1) (sX.face (m + 1) 0 x) (delta1Face (m + 1) 0 s)) := rfl
      have e2 : Hfun sX gPi gG rho f f' b (m + 1) (sX.face (m + 1) (i + 2) x)
            (delta1Face (m + 1) (i + 2) s) =
          (Ek sX gPi gG rho f f' b m (sX.face (m + 1) (i + 2) x) (delta1Face (m + 1) (i + 2) s).1,
            Hfun sX gPi gG rho f f' b m (sX.face m 0 (sX.face (m + 1) (i + 2) x))
              (delta1Face m 0 (delta1Face (m + 1) (i + 2) s))) := rfl
      have e3 : ∀ a (r : NerveTuple (G × Pi) (m + 1)),
          nerveFace (semidirectGroup gPi gG rho) (m + 1) (i + 2) (a, r) =
            (a, nerveFace (semidirectGroup gPi gG rho) m (i + 1) r) := fun _ _ => rfl
      rw [e1, e2, e3, ← ih (i + 1) _ _ (by omega),
        E_faceHigh sX gPi gG rho f f' b hLPi_f m i x s (by omega),
        sX.face_face m 0 (i + 1) x (by omega) (by omega), d1_ff m 0 (i + 1) s (by omega) (by omega)]

include hLPi_d in
theorem HF_deg : ∀ (n j : Nat) (x : X n) (s : Delta1Simplex n), j ≤ n →
    Hfun sX gPi gG rho f f' b (n + 1) (sX.deg n j x) (delta1Deg n j s) =
      nerveDeg (semidirectGroup gPi gG rho) n j (Hfun sX gPi gG rho f f' b n x s) := by
  intro n
  induction n with
  | zero =>
    intro j x s hj
    obtain rfl : j = 0 := by omega
    show (Ek sX gPi gG rho f f' b 0 (sX.deg 0 0 x) (delta1Deg 0 0 s).1, ()) =
      ((semidirectGroup gPi gG rho).one, ())
    rw [E_deg0 sX gPi gG rho f f' b hLPi_d 0 x s]
  | succ m ih =>
    intro j x s hj
    rcases j with _ | j
    · have e1 : Hfun sX gPi gG rho f f' b (m + 2) (sX.deg (m + 1) 0 x) (delta1Deg (m + 1) 0 s) =
          (Ek sX gPi gG rho f f' b (m + 1) (sX.deg (m + 1) 0 x) (delta1Deg (m + 1) 0 s).1,
            Hfun sX gPi gG rho f f' b (m + 1) (sX.face (m + 1) 0 (sX.deg (m + 1) 0 x))
              (delta1Face (m + 1) 0 (delta1Deg (m + 1) 0 s))) := rfl
      rw [e1, E_deg0 sX gPi gG rho f f' b hLPi_d (m + 1) x s,
        sX.face_deg_eq (m + 1) 0 x (by omega), d1_fdeq (m + 1) 0 s (by omega)]
      rfl
    · have e1 : Hfun sX gPi gG rho f f' b (m + 2) (sX.deg (m + 1) (j + 1) x)
            (delta1Deg (m + 1) (j + 1) s) =
          (Ek sX gPi gG rho f f' b (m + 1) (sX.deg (m + 1) (j + 1) x) (delta1Deg (m + 1) (j + 1) s).1,
            Hfun sX gPi gG rho f f' b (m + 1) (sX.face (m + 1) 0 (sX.deg (m + 1) (j + 1) x))
              (delta1Face (m + 1) 0 (delta1Deg (m + 1) (j + 1) s))) := rfl
      have e2 : Hfun sX gPi gG rho f f' b (m + 1) x s =
          (Ek sX gPi gG rho f f' b m x s.1,
            Hfun sX gPi gG rho f f' b m (sX.face m 0 x) (delta1Face m 0 s)) := rfl
      have e3 : ∀ a (r : NerveTuple (G × Pi) m),
          nerveDeg (semidirectGroup gPi gG rho) (m + 1) (j + 1) (a, r) =
            (a, nerveDeg (semidirectGroup gPi gG rho) m j r) := fun _ _ => rfl
      rw [e1, e2, e3, ← ih j _ _ (by omega),
        E_degSucc sX gPi gG rho f f' b hLPi_d m j x s (by omega),
        sX.face_deg_lt m 0 (j + 1) x (by omega) (by omega), d1_fdlt m 0 (j + 1) s (by omega) (by omega)]
      simp only [Nat.add_sub_cancel]
      try rfl

include hproj hf hf' in
theorem HF_proj (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t) :
    ∀ (n : Nat) (x : X n) (s : Delta1Simplex n),
    borelProjApp n (Hfun sX gPi gG rho f f' b n x s) = u.app n x := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x s
    show ((Ek sX gPi gG rho f f' b n x s.1).2,
      borelProjApp n (Hfun sX gPi gG rho f f' b n (sX.face n 0 x) (delta1Face n 0 s))) = _
    rw [ih, Ek_snd sX gPi gG rho f f' b u proj hproj hf hf', ← map_tail sX gPi hBPi_f u n x]
    rfl

include hLPi_f in
theorem HF_0 : ∀ (n : Nat) (x : X n),
    Hfun sX gPi gG rho f f' b n x (cylIncl0 n x).2 = f.app n x := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x
    have hd : delta1Face n 0 (cylIncl0 (n + 1) x).2 = (cylIncl0 n (sX.face n 0 x)).2 := by
      apply Subtype.ext
      show (delta1Face n 0 ⟨n + 1 + 1, _⟩).1 = n + 1
      rw [d1F_val, if_pos (by omega)]
      rfl
    show (Ek sX gPi gG rho f f' b n x (n + 1 + 1),
      Hfun sX gPi gG rho f f' b n (sX.face n 0 x) (delta1Face n 0 (cylIncl0 (n + 1) x).2)) = _
    rw [hd, ih, Ek_ge2 sX gPi gG rho f f' b n x _ (by omega),
      ← map_tail sX _ hLPi_f f n x]
    rfl

include hLPi_f in
theorem HF_1 : ∀ (n : Nat) (x : X n),
    Hfun sX gPi gG rho f f' b n x (cylIncl1 n x).2 = f'.app n x := by
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro x
    have hd : delta1Face n 0 (cylIncl1 (n + 1) x).2 = (cylIncl1 n (sX.face n 0 x)).2 := by
      apply Subtype.ext
      show (delta1Face n 0 ⟨0, _⟩).1 = 0
      rw [d1F_val, if_neg (by omega)]
      simp
    show (Ek sX gPi gG rho f f' b n x 0,
      Hfun sX gPi gG rho f f' b n (sX.face n 0 x) (delta1Face n 0 (cylIncl1 (n + 1) x).2)) = _
    rw [hd, ih, Ek_zero, ← map_tail sX _ hLPi_f f' n x]
    rfl

end P3c

theorem part3c_bwd {X : Nat → Type} {Pi G : Type}
    (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
    (rho : GroupActionData Pi G gPi gG)
    (BPi : SimplicialSetOn (NerveTuple Pi))
    (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
    (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
    (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
    (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
    (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
    (u : SimplicialMap sX BPi)
    (f f' : SimplicialMap sX LPi)
    (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
    (hf' : ∀ n x, proj.app n (f'.app n x) = u.app n x)
    (cylX : SimplicialSetOn (CylCarrier X))
    (hcyl_f : ∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
      cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2))
    (hcyl_d : ∀ n j, j ≤ n → ∀ p : CylCarrier X n,
      cylX.deg n j p = (sX.deg n j p.1, delta1Deg n j p.2))
    (b : X 0 → G)
    (hb : ∀ e : X 1, gG.add ((f'.app 1 e).1.1) (gG.neg ((f.app 1 e).1.1)) =
            twisted1Coboundary gPi gG rho sX BPi u b e) :
    ∃ (H : SimplicialMap cylX LPi),
      (∀ n x, H.app n (cylIncl0 n x) = f.app n x) ∧
      (∀ n x, H.app n (cylIncl1 n x) = f'.app n x) ∧
      (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x) := by
  refine ⟨⟨fun n p => Hfun sX gPi gG rho f f' b n p.1 p.2, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro n i h p
    show Hfun sX gPi gG rho f f' b n (cylX.face n i p).1 (cylX.face n i p).2 = _
    rw [hcyl_f n i h p, hLPi_f n i h]
    exact HF_face sX gPi gG rho f f' b u proj hproj hLPi_f hf hf' hb n i p.1 p.2 h
  · intro n j h p
    show Hfun sX gPi gG rho f f' b (n + 1) (cylX.deg n j p).1 (cylX.deg n j p).2 = _
    rw [hcyl_d n j h p, hLPi_d n j h]
    exact HF_deg sX gPi gG rho f f' b hLPi_d n j p.1 p.2 h
  · intro n x
    exact HF_0 sX gPi gG rho f f' b hLPi_f n x
  · intro n x
    exact HF_1 sX gPi gG rho f f' b hLPi_f n x
  · intro n x s
    rw [hproj]
    exact HF_proj sX gPi gG rho f f' b u proj hproj hf hf' hBPi_f n x s

theorem part3 : ∀ (X : Nat → Type) (Pi G : Type)
        (sX : SimplicialSetOn X) (gPi : GroupData Pi) (gG : AbGroupData G)
        (rho : GroupActionData Pi G gPi gG)
        (BPi : SimplicialSetOn (NerveTuple Pi))
        (LPi : SimplicialSetOn (NerveTuple (G × Pi)))
        (hBPi_f : ∀ n i, i ≤ n + 1 → ∀ t, BPi.face n i t = nerveFace gPi n i t)
        (hBPi_d : ∀ n j, j ≤ n → ∀ t, BPi.deg n j t = nerveDeg gPi n j t)
        (hLPi_f : ∀ n i, i ≤ n + 1 → ∀ t, LPi.face n i t = nerveFace (semidirectGroup gPi gG rho) n i t)
        (hLPi_d : ∀ n j, j ≤ n → ∀ t, LPi.deg n j t = nerveDeg (semidirectGroup gPi gG rho) n j t)
        (proj : SimplicialMap LPi BPi) (hproj : ∀ n t, proj.app n t = borelProjApp n t)
        (u : SimplicialMap sX BPi),
      (∀ (f : SimplicialMap sX LPi), (∀ n x, proj.app n (f.app n x) = u.app n x) →
        ∃ alpha : Twisted1Cocycle gPi gG rho sX BPi u,
          ∀ e : X 1, alpha.val e = (f.app 1 e).1.1) ∧
      (∀ (alpha : Twisted1Cocycle gPi gG rho sX BPi u),
        ∃ f : SimplicialMap sX LPi,
          (∀ n x, proj.app n (f.app n x) = u.app n x) ∧
          (∀ e : X 1, (f.app 1 e).1.1 = alpha.val e)) ∧
      (∀ (f f' : SimplicialMap sX LPi)
          (hf : ∀ n x, proj.app n (f.app n x) = u.app n x)
          (hf' : ∀ n x, proj.app n (f'.app n x) = u.app n x)
          (cylX : SimplicialSetOn (CylCarrier X))
          (hcyl_f : ∀ n i, i ≤ n + 1 → ∀ p : CylCarrier X (n + 1),
            cylX.face n i p = (sX.face n i p.1, delta1Face n i p.2))
          (hcyl_d : ∀ n j, j ≤ n → ∀ p : CylCarrier X n,
            cylX.deg n j p = (sX.deg n j p.1, delta1Deg n j p.2)),
        (∃ (H : SimplicialMap cylX LPi),
          (∀ n x, H.app n (cylIncl0 n x) = f.app n x) ∧
          (∀ n x, H.app n (cylIncl1 n x) = f'.app n x) ∧
          (∀ n x s, proj.app n (H.app n (x, s)) = u.app n x)) ↔
        (∃ b : X 0 → G, ∀ e : X 1,
          gG.add ((f'.app 1 e).1.1) (gG.neg ((f.app 1 e).1.1)) =
            twisted1Coboundary gPi gG rho sX BPi u b e)) := by
  intro X Pi G sX gPi gG rho BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d proj hproj u
  obtain ⟨hA, hB⟩ := part3ab X Pi G sX gPi gG rho BPi LPi hBPi_f hBPi_d hLPi_f hLPi_d proj hproj u
  refine ⟨hA, hB, ?_⟩
  intro f f' hf hf' cylX hcyl_f hcyl_d
  constructor
  · rintro ⟨H, h0, h1, hp⟩
    exact part3c_fwd sX gPi gG rho BPi LPi hBPi_d hLPi_f proj hproj u f f' hf cylX hcyl_f H h0 h1 hp
  · rintro ⟨b, hb⟩
    exact part3c_bwd sX gPi gG rho BPi LPi hBPi_f hLPi_f hLPi_d proj hproj u f f' hf hf' cylX
      hcyl_f hcyl_d b hb

end OMA.X190w1C

theorem OMA.solution : type_of% @OMA.S_mo_426847.main :=
  ⟨OMA.X190w1C.part1, OMA.X190w1C.part2, OMA.X190w1C.part3, OMA.X190w1C.part4,
    OMA.X190w1C.part5⟩
