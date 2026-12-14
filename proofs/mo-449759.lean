import OMAStatements.S_mo_449759
import Mathlib

open OMA.S_mo_449759

namespace OMA.P_mo_449759

abbrev Pat (O : Type) := Pos → Option O
abbrev Raw (O : Type) := Pos × Pat O

variable {O : Type} {T : Pos → O}

lemma add_assoc (u v w : Pos) :
    addP (addP u v) w = addP u (addP v w) := by
  apply Prod.ext <;> simp [addP] <;> omega

lemma sh_zero (a : Pat O) : shift a (0,0) = a := by
  funext p
  unfold shift
  rw [show subP p (0,0) = p by apply Prod.ext <;> simp [subP]]

lemma sh_sh (a : Pat O) (v w : Pos) :
    shift (shift a v) w = shift a (addP v w) := by
  funext p
  unfold shift
  congr 1
  apply Prod.ext <;> simp [subP, addP] <;> omega

lemma sh_merge (a b : Pat O) (v : Pos) :
    shift (merge a b) v = merge (shift a v) (shift b v) := rfl

lemma m_assoc (a b c : Pat O) : merge (merge a b) c = merge a (merge b c) := by
  funext p
  unfold merge
  cases a p <;> rfl

lemma m_self (a : Pat O) : merge a a = a := by
  funext p
  unfold merge
  cases a p <;> rfl

def Compatible (T : Pos → O) (a b : Pat O) :=
  ∃ g, OccursAt T g a ∧ OccursAt T g b

def Agree (a b : Pat O) :=
  ∀ p o o', a p = some o → b p = some o' → o = o'

lemma agree_of_compat {a b : Pat O} (h : Compatible T a b) : Agree a b := by
  obtain ⟨g,ha,hb⟩ := h
  intro p o o' h₁ h₂
  exact (ha p o h₁).symm.trans (hb p o' h₂)

lemma m_comm {a b : Pat O} (h : Agree a b) : merge a b = merge b a := by
  funext p
  unfold merge
  cases ha : a p <;> cases hb : b p <;> simp
  rw [h p _ _ ha hb]

lemma occ_shift (g w : Pos) (a : Pat O) :
    OccursAt T g (shift a w) ↔ OccursAt T (addP g w) a := by
  constructor
  · intro h p o hp
    have hh := h (addP p w) o (by
      unfold shift
      rw [show subP (addP p w) w = p by apply Prod.ext <;> simp [subP,addP]]
      exact hp)
    convert hh using 1
    apply congrArg T
    apply Prod.ext <;> simp [addP] <;> omega
  · intro h p o hp
    have hh := h (subP p w) o hp
    convert hh using 1
    apply congrArg T
    apply Prod.ext <;> simp [addP,subP] <;> omega

lemma occ_merge {a b : Pat O} (h : Agree a b) (g : Pos) :
    OccursAt T g (merge a b) ↔ OccursAt T g a ∧ OccursAt T g b := by
  constructor
  · intro hm
    constructor
    · intro p o hp
      exact hm p o (by simp [merge,hp])
    · intro p o hp
      apply hm p o
      unfold merge
      cases ha : a p with
      | none => exact hp
      | some q => simp [h p q o ha hp]
  · rintro ⟨ha,hb⟩ p o hp
    unfold merge at hp
    cases hc : a p with
    | none => exact hb p o (by simpa [hc] using hp)
    | some q => exact ha p o (by simpa [hc] using hp)

def raw (x : TilingSG T) : Option (Raw O) := x.map Subtype.val

lemma raw_inj (x y : TilingSG T) (h : raw x = raw y) : x = y := by
  cases x <;> cases y <;> simp_all [raw, Subtype.ext_iff]

noncomputable def rm (T : Pos → O) (x y : Option (Raw O)) : Option (Raw O) :=
  match x,y with
  | some (v,a), some (w,b) =>
    @ite (Option (Raw O)) (Compatible T (shift a w) b) (Classical.propDecidable _)
      (some (addP v w,merge (shift a w) b)) none
  | _,_ => none

lemma raw_mul (x y : TilingSG T) :
    raw (sgMul T x y) = rm T (raw x) (raw y) := by
  classical
  cases x with
  | none => rfl
  | some x =>
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨⟨v,a⟩,hv⟩ := x
      obtain ⟨⟨w,b⟩,hw⟩ := y
      change raw (sgMul T (some ⟨(v,a),hv⟩) (some ⟨(w,b),hw⟩)) = _
      by_cases h : Compatible T (shift a w) b <;>
        simp [raw,sgMul,rm,Compatible] at h ⊢ <;> simp [h]

@[simp] lemma rm_none_left (x : Option (Raw O)) : rm T none x = none := by
  cases x <;> rfl

@[simp] lemma rm_none_right (x : Option (Raw O)) : rm T x none = none := by
  cases x <;> rfl

lemma assoc_raw (x y z : Option (Raw O)) :
    rm T (rm T x y) z = rm T x (rm T y z) := by
  classical
  cases x <;> cases y <;> cases z <;> try simp only [rm_none_left,rm_none_right]
  rename_i x y z
  obtain ⟨v,a⟩ := x
  obtain ⟨w,b⟩ := y
  obtain ⟨u,c⟩ := z
  let Q := ∃ g, OccursAt T g (shift a (addP w u)) ∧ OccursAt T g (shift b u) ∧ OccursAt T g c
  have qxy : Q → Compatible T (shift a w) b := by
    rintro ⟨g,ha,hb,hc⟩
    rw [← sh_sh] at ha
    exact ⟨addP g u, (occ_shift g u _).mp ha, (occ_shift g u _).mp hb⟩
  have qyz : Q → Compatible T (shift b u) c := by
    rintro ⟨g,ha,hb,hc⟩
    exact ⟨g,hb,hc⟩
  have ql (h : Compatible T (shift a w) b) :
      Compatible T (shift (merge (shift a w) b) u) c ↔ Q := by
    constructor
    · rintro ⟨g,hm,hc⟩
      have hh := (occ_merge (T := T) (agree_of_compat h) (addP g u)).mp ((occ_shift g u _).mp hm)
      refine ⟨g, ?_, (occ_shift g u _).mpr hh.2,hc⟩
      rw [← sh_sh]
      exact (occ_shift g u _).mpr hh.1
    · rintro ⟨g,ha,hb,hc⟩
      rw [← sh_sh] at ha
      exact ⟨g, (occ_shift g u _).mpr ((occ_merge (agree_of_compat h) _).mpr
        ⟨(occ_shift g u _).mp ha,(occ_shift g u _).mp hb⟩),hc⟩
  have qr (h : Compatible T (shift b u) c) :
      Compatible T (shift a (addP w u)) (merge (shift b u) c) ↔ Q := by
    unfold Compatible Q
    simp only [occ_merge (agree_of_compat h)]
  by_cases hq : Q
  · have hl : Compatible T (merge (shift a (addP w u)) (shift b u)) c := by
      simpa only [sh_merge, sh_sh] using (ql (qxy hq)).mpr hq
    simp [rm, qxy hq, qyz hq, hl, (qr (qyz hq)).mpr hq,
      sh_merge, sh_sh, m_assoc, add_assoc]
  · by_cases hxy : Compatible T (shift a w) b <;>
      by_cases hyz : Compatible T (shift b u) c <;>
      simp [rm,hxy,hyz, ql, qr, hq]

lemma valid_compat {v : Pos} {a : Pat O} (h : ValidDPP T v a) :
    Compatible T a a := by
  obtain ⟨g,hg⟩ := h.1.2
  exact ⟨g,hg,hg⟩

@[simp] lemma add_neg (v : Pos) : addP v (negP v) = (0,0) := by
  apply Prod.ext <;> simp [addP,negP]

@[simp] lemma neg_add (v : Pos) : addP (negP v) v = (0,0) := by
  apply Prod.ext <;> simp [addP,negP]

@[simp] lemma add_zero (v : Pos) : addP v (0,0) = v := by
  apply Prod.ext <;> simp [addP]

@[simp] lemma zero_add (v : Pos) : addP (0,0) v = v := by
  apply Prod.ext <;> simp [addP]

lemma inv_compat {v : Pos} {a : Pat O} (h : ValidDPP T v a) :
    Compatible T (shift a (negP v)) (shift a (negP v)) := by
  obtain ⟨g,hg⟩ := h.1.2
  have hh : OccursAt T (addP g v) (shift a (negP v)) := by
    apply (occ_shift _ _ _).mpr
    rw [add_assoc,add_neg,add_zero]
    exact hg
  exact ⟨_,hh,hh⟩

lemma raw_inv_right (x : { e : Raw O // ValidDPP T e.1 e.2 }) :
    raw (sgMul T (some x) (sgInv T (some x))) =
      some ((0,0),shift x.val.2 (negP x.val.1)) := by
  obtain ⟨⟨v,a⟩,h⟩ := x
  rw [raw_mul]
  change rm T (some (v,a)) (some (negP v,shift a (negP v))) = _
  simp [rm, inv_compat (v:=v) (a:=a) h,m_self]

lemma raw_inv_left (x : { e : Raw O // ValidDPP T e.1 e.2 }) :
    raw (sgMul T (sgInv T (some x)) (some x)) =
      some ((0,0),x.val.2) := by
  obtain ⟨⟨v,a⟩,h⟩ := x
  rw [raw_mul]
  change rm T (some (negP v,shift a (negP v))) (some (v,a)) = some ((0,0),a)
  simp [rm, sh_sh, sh_zero, valid_compat (v:=v) (a:=a) h,m_self]

lemma idem_zero {v : Pos} {a : Pat O} (h : ValidDPP T v a)
    (hh : sgMul T (some ⟨(v,a),h⟩) (some ⟨(v,a),h⟩) = some ⟨(v,a),h⟩) :
    v = (0,0) := by
  have he := congrArg raw hh
  rw [raw_mul] at he
  change rm T (some (v,a)) (some (v,a)) = some (v,a) at he
  by_cases hc : Compatible T (shift a v) a
  · simp only [rm, if_pos hc] at he
    have hv : addP v v = v := congrArg Prod.fst (Option.some.inj he)
    have h₁ := congrArg Prod.fst hv
    have h₂ := congrArg Prod.snd hv
    apply Prod.ext <;> simp [addP] at h₁ h₂ ⊢ <;> omega
  · simp [rm,hc] at he

lemma shift_period {v : Pos} {a : Pat O} (h : ValidDPP T v a)
    (hs : shift a (negP v) = a) : v = (0,0) := by
  obtain ⟨B,hB⟩ := h.1.1
  have hh (n : Nat) : a ((n : Int)*v.1, (n : Int)*v.2) = a (0,0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep := congrFun hs ((n : Int)*v.1, (n : Int)*v.2)
      unfold shift subP negP at hstep
      simp only [Prod.fst,Prod.snd] at hstep
      push_cast
      rw [show ((n : Int) + 1) * v.1 = (n : Int)*v.1 - -v.1 by ring,
        show ((n : Int) + 1) * v.2 = (n : Int)*v.2 - -v.2 by ring,
        hstep,ih]
  have hb := hB (((B+1 : Nat) : Int)*v.1, ((B+1 : Nat) : Int)*v.2) (by rw [hh]; exact h.2.1)
  push_cast at hb
  have hBn : 0 ≤ (B : Int) := by omega
  apply Prod.ext
  · change v.1 = 0
    rcases lt_trichotomy v.1 0 with hlt | heq | hgt
    · have : v.1 ≤ -1 := by omega
      nlinarith [mul_nonneg hBn (show 0 ≤ -1-v.1 by omega)]
    · exact heq
    · have : 1 ≤ v.1 := by omega
      nlinarith [mul_nonneg hBn (show 0 ≤ v.1-1 by omega)]
  · change v.2 = 0
    rcases lt_trichotomy v.2 0 with hlt | heq | hgt
    · have : v.2 ≤ -1 := by omega
      nlinarith [mul_nonneg hBn (show 0 ≤ -1-v.2 by omega)]
    · exact heq
    · have : 1 ≤ v.2 := by omega
      nlinarith [mul_nonneg hBn (show 0 ≤ v.2-1 by omega)]

def patN (T : Pos → O) (n : Nat) : Pat O :=
  fun p => if p = (0,0) ∨ p = ((n : Int),0) then some (T p) else none

lemma patN_valid (T : Pos → O) (n : Nat) :
    ValidDPP T ((n : Int),0) (patN T n) := by
  refine ⟨⟨⟨n, ?_⟩, ⟨(0,0), ?_⟩⟩, ?_, ?_⟩
  · intro p hp
    unfold patN at hp
    split at hp
    · rename_i hh
      rcases hh with rfl | rfl <;> simp <;> omega
    · contradiction
  · intro p o hp
    unfold patN at hp
    split at hp
    · simpa using (Option.some.inj hp)
    · contradiction
  · simp [patN]
  · simp [patN]

lemma rm_pos (v w : Pos) (a b : Pat O) (hc : Compatible T (shift a w) b) :
    rm T (some (v,a)) (some (w,b)) = some (addP v w, merge (shift a w) b) := by
  simp only [rm, if_pos hc]

lemma triple_right (v : Pos) (a : Pat O) (h : ValidDPP T v a) :
    sgMul T (sgMul T (some ⟨(v,a),h⟩) (sgInv T (some ⟨(v,a),h⟩))) (some ⟨(v,a),h⟩) =
      some ⟨(v,a),h⟩ := by
  apply raw_inj
  rw [raw_mul,raw_inv_right]
  change rm T (some ((0,0),shift a (negP v))) (some (v,a)) = some (v,a)
  have hs : shift (shift a (negP v)) v = a := by rw [sh_sh,neg_add,sh_zero]
  have hc : Compatible T (shift (shift a (negP v)) v) a := by
    rw [hs]
    exact valid_compat h
  rw [rm_pos _ _ _ _ hc, hs, m_self, zero_add]

lemma triple_left (v : Pos) (a : Pat O) (h : ValidDPP T v a) :
    sgMul T (sgMul T (sgInv T (some ⟨(v,a),h⟩)) (some ⟨(v,a),h⟩)) (sgInv T (some ⟨(v,a),h⟩)) =
      sgInv T (some ⟨(v,a),h⟩) := by
  apply raw_inj
  rw [raw_mul,raw_inv_left]
  change rm T (some ((0,0),a)) (some (negP v,shift a (negP v))) =
    some (negP v,shift a (negP v))
  have hc : Compatible T (shift a (negP v)) (shift a (negP v)) := inv_compat h
  rw [rm_pos _ _ _ _ hc, zero_add, m_self]

lemma zero_idem (a : Pat O) (h : ValidDPP T (0,0) a) :
    sgMul T (some ⟨((0,0),a),h⟩) (some ⟨((0,0),a),h⟩) = some ⟨((0,0),a),h⟩ := by
  apply raw_inj
  rw [raw_mul]
  change rm T (some ((0,0),a)) (some ((0,0),a)) = some ((0,0),a)
  have hc : Compatible T (shift a (0,0)) a := by
    rw [sh_zero]
    exact valid_compat h
  rw [rm_pos _ _ _ _ hc,sh_zero,m_self,zero_add]

end OMA.P_mo_449759

open OMA.P_mo_449759

theorem OMA.solution : type_of% @OMA.S_mo_449759.main := by
  classical
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro O T x y z
    refine ⟨?_,?_,?_,?_,?_⟩
    · apply raw_inj
      simp only [raw_mul,assoc_raw]
    · cases x <;> rfl
    · cases x <;> rfl
    · cases x with
      | none => rfl
      | some x =>
        obtain ⟨⟨v,a⟩,h⟩ := x
        exact triple_right v a h
    · cases x with
      | none => rfl
      | some x =>
        obtain ⟨⟨v,a⟩,h⟩ := x
        exact triple_left v a h
  · intro O T e f he hf
    cases e <;> cases f <;> try rfl
    rename_i e f
    obtain ⟨⟨v,a⟩,hv⟩ := e
    obtain ⟨⟨w,b⟩,hw⟩ := f
    have h₁ : v = (0,0) := idem_zero hv he
    have h₂ : w = (0,0) := idem_zero hw hf
    subst v
    subst w
    apply raw_inj
    simp only [raw_mul]
    change rm T (some ((0,0),a)) (some ((0,0),b)) = rm T (some ((0,0),b)) (some ((0,0),a))
    have hsym : Compatible T a b ↔ Compatible T b a := by
      constructor <;> rintro ⟨g,ha,hb⟩ <;> exact ⟨g,hb,ha⟩
    by_cases hab : Compatible T a b
    · simp [rm, sh_zero, hab, hsym.mp hab, m_comm (agree_of_compat hab)]
    · simp [rm, sh_zero, hab, show ¬ Compatible T b a from fun h => hab (hsym.mpr h)]
  · intro O T x h
    cases x with
    | none => rfl
    | some x =>
      obtain ⟨⟨v,a⟩,hv⟩ := x
      have hh := congrArg raw h
      rw [raw_inv_right,raw_inv_left] at hh
      have hs := congrArg Prod.snd (Option.some.inj hh)
      have hz : v = (0,0) := shift_period hv hs
      subst v
      exact zero_idem a hv
  · intro O T
    refine ⟨fun n => some ⟨(((n : Int),0),patN T n),patN_valid T n⟩, ?_⟩
    intro m n h
    have hh := congrArg (fun e => e.map fun p => p.val.1.1) h
    simp at hh
    omega
  · intro O T₁ T₂ h v c
    simp only [ValidDPP,h]
  · intro v hv
    refine ⟨(0,0),?_⟩
    rw [OMA.P_mo_449759.zero_add]
    intro h
    have hh := congrArg Fin.val h
    simp [hatOriTiling,hv] at hh
