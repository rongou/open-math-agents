import OMAStatements.S_mo_349186

section
open OMA.S_mo_349186
namespace Astra349186

def isZeroCode : ℕ → Bool
  | 0 => true
  | _ + 1 => false

theorem compZeroCode : Computable isZeroCode := by
  exact (Computable.nat_casesOn Computable.id (Computable.const true) (Computable.const false).to₂).of_eq (fun a => by cases a <;> rfl)

def nextData (A : OrderData) : OrderData where
  contains := fun n => cond (isZeroCode n) true (A.contains n.pred)
  precedes := fun p => cond (isZeroCode p.1) false
    (cond (isZeroCode p.2) true (A.precedes (p.1.pred,p.2.pred)))

def toNext (A : OrderData) : A.Domain ⊕ Unit → (nextData A).Domain
  | .inl a => ⟨a.val+1,a.property⟩
  | .inr _ => ⟨0,rfl⟩

def fromNext (A : OrderData) (x : (nextData A).Domain) : A.Domain ⊕ Unit :=
  match x with
  | ⟨0,_⟩ => .inr ()
  | ⟨n+1,h⟩ => .inl ⟨n,h⟩

def nextEquiv (A : OrderData) : A.Domain ⊕ Unit ≃ (nextData A).Domain where
  toFun := toNext A
  invFun := fromNext A
  left_inv := by rintro (a|u); rfl; cases u; rfl
  right_inv := by rintro ⟨(_|n),h⟩ <;> rfl

def nextIso (A : OrderData) : Sum.Lex A.lt (@emptyRelation Unit) ≃r (nextData A).lt where
  toEquiv := nextEquiv A
  map_rel_iff' := by
    rintro (a|a) (b|b)
    · change A.lt a b ↔ _
      rw [Sum.lex_inl_inl]
    · exact ⟨fun _ => .sep _ _,fun _ => rfl⟩
    · constructor <;> intro h <;> cases h
    · constructor <;> intro h; cases h; cases h with | inr h => cases h

def successor (A : ComputableWellOrder) : ComputableWellOrder where
  order := nextData A.order
  computableContains := Computable.cond compZeroCode (Computable.const true) (A.computableContains.comp Computable.pred)
  computablePrecedes := Computable.cond (compZeroCode.comp Computable.fst) (Computable.const false)
    (Computable.cond (compZeroCode.comp Computable.snd) (Computable.const true)
    (A.computablePrecedes.comp ((Computable.pred.comp Computable.fst).pair (Computable.pred.comp Computable.snd))))
  wellOrder := by
    letI := A.wellOrder
    exact (nextIso A.order).symm.toRelEmbedding.isWellOrder

theorem successor_type (A : ComputableWellOrder) : (successor A).orderType = A.orderType + 1 := by
  letI := A.wellOrder
  letI : IsWellOrder (nextData A.order).Domain (nextData A.order).lt := (successor A).wellOrder
  calc
    (successor A).orderType = Ordinal.type (Sum.Lex A.order.lt (@emptyRelation Unit)) :=
      (nextIso A.order).symm.ordinalType_congr
    _ = _ := by rw [Ordinal.type_sum_lex,Ordinal.type_unit];rfl

theorem belowCK (A : ComputableWellOrder) : A.orderType < churchKleene := by
  have h : (successor A).orderType ≤ churchKleene :=
    le_ciSup (Ordinal.bddAbove_range ComputableWellOrder.orderType) (successor A)
  rw [successor_type] at h
  exact (Order.lt_succ _).trans_le h

theorem cofinalTypes {b : Ordinal} (h : b < churchKleene) :
    ∃ A : ComputableWellOrder, b < A.orderType ∧ A.orderType < churchKleene := by
  by_contra! no
  have hn : ∀ A : ComputableWellOrder, A.orderType ≤ b := by
    intro A
    by_contra! good
    exact (not_le_of_gt (belowCK A)) (no A good)
  exact h.not_ge (ciSup_le' hn)

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

abbrev Address := ℕ × ℕ × ℕ × ℕ × ℕ
def addr (e z j p n : ℕ) : Address := (e,z,j,p,n)
def addrCode (q : Address) := Encodable.encode q
def decodeAddr (v : ℕ) : Address :=
  let a := v.unpair
  let b := a.2.unpair
  let c := b.2.unpair
  let d := c.2.unpair
  (a.1,b.1,c.1,d.1,d.2)
theorem decode_addr (q : Address) : decodeAddr (addrCode q) = q := by
  rcases q with ⟨e,z,j,p,n⟩
  simp [addrCode,decodeAddr,Encodable.encode_prod_val,Encodable.encode_nat,Nat.unpair_pair]
theorem addr_decode (v : ℕ) : addrCode (decodeAddr v) = v := by
  have enc (t : ℕ × ℕ) : Encodable.encode t = Nat.pair t.1 t.2 := by cases t; rfl
  simp [addrCode,decodeAddr,Encodable.encode_prod_val,Encodable.encode_nat,enc,Nat.pair_unpair]
abbrev ae (q : Address) := q.1
abbrev az (q : Address) := q.2.1
abbrev aj (q : Address) := q.2.2.1
abbrev ap (q : Address) := q.2.2.2.1
abbrev an (q : Address) := q.2.2.2.2

def lowCode (e : ℕ) := addrCode (e,0,0,0,0)
def highCode (e : ℕ) := addrCode (e,2,0,0,0)
def markerCode (e j : ℕ) := addrCode (e,1,j,1,0)
def bufCode (e j n : ℕ) := addrCode (e,1,j,0,n)
def padCode (e j n : ℕ) := addrCode (e,1,j,2,n)
def frontCode (e n : ℕ) := addrCode (e,0,0,0,n)

def defaultPred (_e v : ℕ) : Bool :=
  let q := decodeAddr v
  ((az q == 0 || az q == 1 && ap q == 0) && decide (0 < an q)) ||
    (az q == 1 && ap q == 2)

abbrev Keep := ℕ × ℕ × ℕ → Bool

def validAddr (L : OrderData) (keep : Keep) (q : Address) : Bool :=
  (az q == 0 && aj q == 0 && ap q == 0) ||
  (az q == 2 && aj q == 0 && ap q == 0 && an q == 0) ||
  (az q == 1 && L.contains (aj q) &&
    ((ap q == 0 && keep (ae q,aj q,an q)) || (ap q == 1 && an q == 0) || ap q == 2))

def addrBefore (L : OrderData) (q r : Address) : Bool :=
  if ae q = ae r then
    if az q = az r then
      if az q = 1 then
        if aj q = aj r then
          if ap q = ap r then decide (an q < an r) else decide (ap q < ap r)
        else L.precedes (aj q,aj r)
      else decide (an q < an r)
    else decide (az q < az r)
  else decide (ae q < ae r)

def arenaData (L : OrderData) (keep : Keep) : OrderData where
  contains := fun n => validAddr L keep (decodeAddr n)
  precedes := fun p => addrBefore L (decodeAddr p.1) (decodeAddr p.2)

theorem compDecode : Computable decodeAddr := by
  apply Computable.encode_iff.mp
  exact Computable.id.of_eq (fun n => (addr_decode n).symm)

theorem compLow : Computable lowCode := Computable.encode.comp
  (Computable.id.pair (Computable.const ((0,0,0,0) : ℕ × ℕ × ℕ × ℕ)))
theorem compHigh : Computable highCode := Computable.encode.comp
  (Computable.id.pair (Computable.const ((2,0,0,0) : ℕ × ℕ × ℕ × ℕ)))
theorem compMarker : Computable₂ markerCode := (Computable.encode.comp
  (Computable.fst.pair ((Computable.const 1).pair (Computable.snd.pair (Computable.const ((1,0) : ℕ × ℕ)))))).to₂

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

theorem in_cell {L k q} (h : validAddr L k q = true) (z : az q = 1) : L.contains (aj q)=true := by
  simp [validAddr,z] at h
  exact h.1

theorem out_cell {L k q} (h : validAddr L k q = true) (z : az q ≠ 1) : aj q=0 ∧ ap q=0 := by
  simp [validAddr,z] at h
  rcases h with ⟨⟨_,a⟩,b⟩|⟨⟨⟨_,a⟩,b⟩,_⟩ <;> exact ⟨a,b⟩

abbrev Place (L : OrderData) := ℕ × ℕ × (Unit ⊕ L.Domain) × ℕ × ℕ
abbrev placeRel (L : OrderData) := Prod.Lex Nat.lt (Prod.Lex Nat.lt
  (Prod.Lex (Sum.Lex (@emptyRelation Unit) L.lt) (Prod.Lex Nat.lt Nat.lt)))

def cellPlace (L : OrderData) {k q} (v : validAddr L k q = true) : Unit ⊕ L.Domain :=
  if z : az q = 1 then .inr ⟨aj q,in_cell v z⟩ else .inl ()

def packPlace (L : OrderData) {k q} (v : validAddr L k q = true) : Place L :=
  (ae q,az q,cellPlace L v,ap q,an q)

def unpackPlace (L : OrderData) (p : Place L) : Address :=
  (p.1,p.2.1,Sum.elim (fun _ => 0) Subtype.val p.2.2.1,p.2.2.2.1,p.2.2.2.2)

theorem unpack_pack (L : OrderData) {k q} (v : validAddr L k q = true) :
    unpackPlace L (packPlace L v) = q := by
  rcases q with ⟨e,z,j,p,n⟩
  by_cases h : z = 1
  · simp [unpackPlace,packPlace,cellPlace,h,Sum.elim,aj]
  · have hj := (out_cell v h).1
    change j=0 at hj
    simp [unpackPlace,packPlace,cellPlace,h,Sum.elim,hj]

theorem lex_ite {β : Type*} (s : β → β → Prop) (a b : ℕ) (p q : β) :
    Prod.Lex Nat.lt s (a,p) (b,q) ↔ (if a=b then s p q else a<b) := by
  by_cases h : a=b <;> simp [Prod.lex_def,h]

theorem innerRel (L : ComputableWellOrder) {k q r} (v : validAddr L.order k q=true)
    (w : validAddr L.order k r=true) (zz : az q=az r) :
    Prod.Lex (Sum.Lex (@emptyRelation Unit) L.order.lt) (Prod.Lex Nat.lt Nat.lt)
      (cellPlace L.order v,ap q,an q) (cellPlace L.order w,ap r,an r) ↔
    ((if az q=1 then
        if aj q=aj r then if ap q=ap r then decide (an q<an r) else decide (ap q<ap r)
        else L.order.precedes (aj q,aj r)
      else decide (an q<an r))=true) := by
  letI := L.wellOrder
  by_cases h : az q=1
  · have hr : az r=1 := zz ▸ h
    let a : L.order.Domain := ⟨aj q,in_cell v h⟩
    let b : L.order.Domain := ⟨aj r,in_cell w hr⟩
    have hiff : a=b ↔ aj q=aj r := Subtype.ext_iff
    have aa : cellPlace L.order v = Sum.inr a := dif_pos h
    have bb : cellPlace L.order w = Sum.inr b := dif_pos hr
    rw [aa,bb,Prod.lex_def]
    change (Sum.Lex _ _ (Sum.inr a) (Sum.inr b) ∨
      ((Sum.inr a : Unit ⊕ L.order.Domain) = Sum.inr b) ∧ _) ↔ _
    rw [Sum.lex_inr_inr,Sum.inr.injEq,hiff,lex_ite]
    by_cases j : aj q = aj r
    · have ab : a=b := hiff.mpr j
      have irr : ¬L.order.lt a b := by rw [ab]; exact irrefl b
      simp only [irr,false_or,j,true_and,h,if_true]
      split <;> simp_all
    · simp only [j,if_false,false_and,or_false,h,if_true];rfl
  · have hr : az r≠1 := zz ▸ h
    have vp := (out_cell v h).2
    have wp := (out_cell w hr).2
    simp [Prod.lex_def,cellPlace,h,hr,vp,wp,emptyRelation]

theorem packRel (L : ComputableWellOrder) {k q r} (v : validAddr L.order k q=true)
    (w : validAddr L.order k r=true) :
    placeRel L.order (packPlace L.order v) (packPlace L.order w) ↔ addrBefore L.order q r=true := by
  unfold placeRel packPlace addrBefore
  rw [lex_ite]
  by_cases e : ae q=ae r
  · simp only [e,if_true]
    rw [lex_ite]
    by_cases z : az q=az r
    · simpa only [z,if_true] using innerRel L v w z
    · simp [z]
  · simp [e]

theorem arenaWell (L : ComputableWellOrder) (k : Keep) :
    IsWellOrder (arenaData L.order k).Domain (arenaData L.order k).lt := by
  letI := L.wellOrder
  let f (x : (arenaData L.order k).Domain) : Place L.order := packPlace L.order x.property
  have inj : Function.Injective f := by
    intro x y h
    have eq := congrArg (unpackPlace L.order) h
    change unpackPlace _ (packPlace _ x.property) = unpackPlace _ (packPlace _ y.property) at eq
    have dd : decodeAddr x.val = decodeAddr y.val := (unpack_pack L.order (q := decodeAddr x.val) x.property).symm.trans (eq.trans (unpack_pack L.order (q := decodeAddr y.val) y.property))
    exact Subtype.ext ((addr_decode x.val).symm.trans ((congrArg addrCode dd).trans (addr_decode y.val)))
  let emb : (arenaData L.order k).lt ↪r placeRel L.order := ⟨⟨f,inj⟩,fun {x y} => packRel L (k := k) (q := decodeAddr x.val) (r := decodeAddr y.val) x.property y.property⟩
  letI : IsWellOrder ℕ Nat.lt := inferInstanceAs (IsWellOrder ℕ (·<·))
  letI : IsWellOrder (Place L.order) (placeRel L.order) := by unfold Place placeRel; infer_instance
  exact emb.isWellOrder
end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

theorem compAE : Computable ae := Computable.fst
theorem compAZ : Computable az := Computable.fst.comp Computable.snd
theorem compAJ : Computable aj := Computable.fst.comp (Computable.snd.comp Computable.snd)
theorem compAP : Computable ap := Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem compAN : Computable an := Computable.snd.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
theorem cEq {α : Type} [Primcodable α] {f g : α → ℕ} (a : Computable f) (b : Computable g) :
    Computable fun x => f x == g x := Primrec.beq.to_comp.comp a b
theorem cLt {α : Type} [Primcodable α] {f g : α → ℕ} (a : Computable f) (b : Computable g) :
    Computable fun x => decide (f x < g x) := Primrec.nat_lt.decide.to_comp.comp a b
theorem cAnd {α : Type} [Primcodable α] {f g : α → Bool} (a : Computable f) (b : Computable g) :
    Computable fun x => f x && g x := Primrec.and.to_comp.comp a b
theorem cOr {α : Type} [Primcodable α] {f g : α → Bool} (a : Computable f) (b : Computable g) :
    Computable fun x => f x || g x := Primrec.or.to_comp.comp a b
theorem cIte {α : Type} [Primcodable α] {f g : α → ℕ} {u v : α → Bool}
    (a : Computable f) (b : Computable g) (c : Computable u) (d : Computable v) :
    Computable fun x => if f x = g x then u x else v x :=
  (Computable.cond (cEq a b) c d).of_eq (fun x => by cases h : f x == g x <;> simp_all [beq_eq_false_iff_ne])

theorem compDefaultPred : Computable₂ defaultPred := by
  have h : Computable (fun p : ℕ × ℕ => decodeAddr p.2) := compDecode.comp Computable.snd
  have j := compAZ.comp h
  have t := compAP.comp h
  have n := compAN.comp h
  exact (cOr (cAnd (cOr (cEq j (Computable.const 0)) (cAnd (cEq j (Computable.const 1))
    (cEq t (Computable.const 0)))) (cLt (Computable.const 0) n))
    (cAnd (cEq j (Computable.const 1)) (cEq t (Computable.const 2)))).to₂

theorem compValidAddr (L : ComputableWellOrder) (k : Keep) (ck : Computable k) : Computable (validAddr L.order k) := by
  let z (f : Address → ℕ) (h : Computable f) (n : ℕ) := cEq h (Computable.const n)
  exact cOr (cOr
    (cAnd (cAnd (z _ compAZ 0) (z _ compAJ 0)) (z _ compAP 0))
    (cAnd (cAnd (cAnd (z _ compAZ 2) (z _ compAJ 0)) (z _ compAP 0)) (z _ compAN 0)))
    (cAnd (cAnd (z _ compAZ 1) (L.computableContains.comp compAJ))
    (cOr (cOr (cAnd (z _ compAP 0) (ck.comp (compAE.pair (compAJ.pair compAN))))
      (cAnd (z _ compAP 1) (z _ compAN 0))) (z _ compAP 2)))

set_option maxHeartbeats 2000000 in
theorem compAddrBefore (L : ComputableWellOrder) : Computable₂ (addrBefore L.order) := by
  let left {f : Address → ℕ} (h : Computable f) : Computable (fun x : Address × Address => f x.1) := h.comp Computable.fst
  let right {f : Address → ℕ} (h : Computable f) : Computable (fun x : Address × Address => f x.2) := h.comp Computable.snd
  let d₁ (x : Address × Address) := if ap x.1 = ap x.2 then decide (an x.1 < an x.2) else decide (ap x.1 < ap x.2)
  have h₁ : Computable d₁ := cIte (left compAP) (right compAP) (cLt (left compAN) (right compAN)) (cLt (left compAP) (right compAP))
  let d₂ (x : Address × Address) := if aj x.1 = aj x.2 then d₁ x else L.order.precedes (aj x.1,aj x.2)
  have h₂ : Computable d₂ := cIte (left compAJ) (right compAJ) h₁ (L.computablePrecedes.comp ((left compAJ).pair (right compAJ)))
  let d₃ (x : Address × Address) := if az x.1 = 1 then d₂ x else decide (an x.1 < an x.2)
  have h₃ : Computable d₃ := cIte (left compAZ) (Computable.const 1) h₂ (cLt (left compAN) (right compAN))
  let d₄ (x : Address × Address) := if az x.1 = az x.2 then d₃ x else decide (az x.1 < az x.2)
  have h₄ : Computable d₄ := cIte (left compAZ) (right compAZ) h₃ (cLt (left compAZ) (right compAZ))
  have h₅ : Computable (fun x : Address × Address => if ae x.1 = ae x.2 then d₄ x else decide (ae x.1 < ae x.2)) :=
    cIte (left compAE) (right compAE) h₄ (cLt (left compAE) (right compAE))
  exact h₅.to₂

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

abbrev Round := Challenge × ℕ

theorem legal_iff (X A B : OrderData) (h : History) (m : Challenge) :
    legalChallenge X A B h m = true ↔ X.contains m.1 = true ∧
    (∀ r ∈ h, X.precedes (m.1,r.1.1) = true) ∧
    (if m.2.1 then A else B).contains m.2.2 = true := by
  rcases m with ⟨i,b,a⟩
  simp [legalChallenge,and_assoc]

def Winning (X A B : OrderData) (s : History × Challenge → ℕ) :=
  ∀ h, Follows X A B s h →
    (∀ m, legalChallenge X A B h m = true → legalReply A B m (s (h,m)) = true) ∧
    ((¬∃ m, legalChallenge X A B h m = true) → agreesOnAtoms A B h = true)

theorem pair_ascent {A B : OrderData} {h : History} (ha : agreesOnAtoms A B h=true)
    (r s : Round) (hr : r∈h) (hs : s∈h) :
    A.precedes ((pairedElements r).1,(pairedElements s).1) =
      B.precedes ((pairedElements r).2,(pairedElements s).2) := by
  simp only [agreesOnAtoms,List.all_eq_true,Bool.and_eq_true] at ha
  exact beq_iff_eq.mp (ha r hr s hs).2

theorem tail_agrees {A B : OrderData} {h : History} {r : Round}
    (ha : agreesOnAtoms A B (r::h) = true) : agreesOnAtoms A B h=true := by
  simp only [agreesOnAtoms,List.all_eq_true] at ha ⊢
  exact fun x hx y hy => ha x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)

theorem agrees_reachable {X : ComputableWellOrder} {A B : OrderData} {s} (hs : Winning X.order A B s)
    {h : History} (fh : Follows X.order A B s h) : agreesOnAtoms A B h = true := by
  classical
  by_cases endgame : ∃ m, legalChallenge X.order A B h m = true
  · let clocks : Set X.order.Domain := {x | ∃ m, m.1=x.val ∧ legalChallenge X.order A B h m=true}
    obtain ⟨m,hm⟩ := endgame
    have hc : clocks.Nonempty := ⟨⟨m.1,((legal_iff _ _ _ _ _).mp hm).1⟩,m,rfl,hm⟩
    obtain ⟨x,⟨m,e,hm⟩,small⟩ := X.wellOrder.wf.has_min clocks hc
    have fr := Follows.next fh hm ((hs _ fh).1 m hm)
    apply tail_agrees
    apply (hs _ fr).2
    rintro ⟨z,hz⟩
    obtain ⟨hz0,hz1,hz2⟩ := (legal_iff _ _ _ _ _).mp hz
    let y : X.order.Domain := ⟨z.1,hz0⟩
    apply small y ?_ ?_
    · exact ⟨z,rfl,(legal_iff _ _ _ _ _).mpr ⟨hz0,fun w hw => hz1 w (by simp [hw]),hz2⟩⟩
    · change X.order.precedes (z.1,x.val)=true
      rw [←e]
      exact hz1 _ (List.mem_cons_self ..)
  · exact (hs _ fh).2 endgame

noncomputable def rank (A : ComputableWellOrder) (a : A.order.Domain) : Ordinal := by
  letI := A.wellOrder
  exact Ordinal.typein A.order.lt a

theorem rank_lt (A : ComputableWellOrder) (a : A.order.Domain) : rank A a < A.orderType := by
  letI := A.wellOrder
  exact Ordinal.typein_lt_type _ _

theorem rank_exists (A : ComputableWellOrder) {o : Ordinal} (h : o < A.orderType) :
    ∃ a,rank A a = o := by
  letI := A.wellOrder
  exact Ordinal.typein_surj _ h

theorem rank_lt_iff (A : ComputableWellOrder) (a b : A.order.Domain) :
    rank A a < rank A b ↔ A.order.lt a b := by
  letI := A.wellOrder
  exact Ordinal.typein_lt_typein _

def Permitted (X : ComputableWellOrder) (x : X.order.Domain) (h : History) :=
  ∀ r∈h, ∃ y : X.order.Domain, y.val=r.1.1 ∧ rank X x < rank X y

theorem permitted_move {X A B : ComputableWellOrder} {h : History} {x : X.order.Domain}
    (p : Permitted X x h) (a : A.order.Domain) :
    legalChallenge X.order A.order B.order h (x.val,true,a.val)=true := by
  apply (legal_iff ..).mpr
  refine ⟨x.property,fun r hr => ?_,a.property⟩
  obtain ⟨y,hy,hlt⟩ := p r hr
  rw [←hy]
  exact (rank_lt_iff X x y).mp hlt

theorem permitted_extend {X : ComputableWellOrder} {h : History} {x y : X.order.Domain}
    (p : Permitted X x h) (lt : rank X y < rank X x) (side : Bool) (a b : ℕ) :
    Permitted X y (((x.val,side,a),b)::h) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl|hr
  · exact ⟨x,rfl,lt⟩
  obtain ⟨z,e,hz⟩ := p r hr
  exact ⟨z,e,lt.trans hz⟩

theorem no_win_of_long_clock {X A B : ComputableWellOrder} (ba : B.orderType<A.orderType)
    (bx : B.orderType<X.orderType) {s : History × Challenge → ℕ} :
    ¬Winning X.order A.order B.order s := by
  intro win
  have impossible (b : B.order.Domain) : ∀ (h : History) (a : A.order.Domain) (x : X.order.Domain),
      Follows X.order A.order B.order s h → Permitted X x h → rank X x = rank B b →
      rank B b < rank A a →
      (∃ r∈h, pairedElements r = (a.val,b.val)) → False := by
    induction b using B.wellOrder.wf.induction with
    | h b ih =>
      intro h a x follows room hx mismatch ⟨r,hr,pr⟩
      obtain ⟨a',ha'⟩ := rank_exists A ((rank_lt B b).trans ba)
      let m : Challenge := (x.val,true,a'.val)
      have legal : legalChallenge X.order A.order B.order h m=true := permitted_move room a'
      have reply := (win _ follows).1 m legal
      let b' : B.order.Domain := ⟨s (h,m),reply⟩
      have follow' := Follows.next follows legal reply
      have he := pair_ascent (agrees_reachable win follow') (m,b'.val) r
        (List.mem_cons_self ..) (List.mem_cons_of_mem _ hr)
      rw [pr] at he
      change A.order.precedes (a'.val,a.val)=B.order.precedes (b'.val,b.val) at he
      have hlt : B.order.lt b' b := by
        change B.order.precedes _=true
        rw [←he]
        exact (rank_lt_iff A a' a).mp (by rw [ha']; exact mismatch)
      have hbr := (rank_lt_iff B b' b).mpr hlt
      obtain ⟨x',hx'⟩ := rank_exists X ((rank_lt B b').trans bx)
      apply ih b' hlt _ a' x' follow' (permitted_extend room (by rw [hx',hx]; exact hbr) _ _ _) hx'
        (by rw [ha']; exact hbr)
      exact ⟨_,List.mem_cons_self ..,rfl⟩
  obtain ⟨a,ha⟩ := rank_exists A ba
  obtain ⟨x,hx⟩ := rank_exists X bx
  have room : Permitted X x [] := by simp [Permitted]
  let m : Challenge := (x.val,true,a.val)
  have legal : legalChallenge X.order A.order B.order [] m=true := permitted_move room a
  have reply := (win _ .start).1 m legal
  let b : B.order.Domain := ⟨s ([],m),reply⟩
  have follow' := Follows.next Follows.start legal reply
  obtain ⟨x',hx'⟩ := rank_exists X ((rank_lt B b).trans bx)
  apply impossible b _ a x' follow' (permitted_extend room (by rw [hx',hx]; exact rank_lt B b) _ _ _) hx'
    (by rw [ha]; exact rank_lt B b)
  exact ⟨_,List.mem_cons_self ..,rfl⟩

theorem no_simplification_below_clock {X A : ComputableWellOrder} (h : A.orderType ≤ X.orderType) :
    unsimplifiable X A := by
  rintro ⟨B,hB,s,_,hw⟩
  exact no_win_of_long_clock hB (hB.trans_le h) hw

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

def clockData : OrderData := ⟨fun _ => true,fun p => decide (p.1 < p.2)⟩
def natClock : ComputableWellOrder where
  order := clockData
  computableContains := Computable.const true
  computablePrecedes := Primrec.nat_lt.decide.to_comp
  wellOrder := by
    have eq : clockData.lt = (fun a b : clockData.Domain => a.val < b.val) := by
      funext a b
      simp [OrderData.lt,clockData]
    rw [eq]
    change IsWellOrder {n : ℕ // clockData.contains n=true} (· < ·)
    infer_instance

abbrev Ready (c : ℕ) (h : History) := ∀ r∈h, c<r.1.1

theorem ready_cons {d c : ℕ} {h : History} (hh : Ready c h) (hd : d<c)
    (tag : Bool) (z r : ℕ) : Ready d (((c,tag,z),r)::h) := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact hd
  · exact hd.trans (hh _ hp)

def reply (s : History × Challenge → ℕ) (h : History) (c : ℕ) (tag : Bool) (z : ℕ) :=
  s (h,(c,tag,z))

def play (s : History × Challenge → ℕ) (h : History) (c : ℕ) (tag : Bool) (z : ℕ) : History :=
  (((c,tag,z),reply s h c tag z)::h)

theorem stepA {A B : OrderData} {s} (win : Winning natClock.order A B s)
    {h c} (fh : Follows natClock.order A B s h) (hc : Ready c h) (z : A.Domain) :
    B.contains (reply s h c true z.val) = true ∧ Follows natClock.order A B s (play s h c true z.val) := by
  let m : Challenge := (c,true,z.val)
  have hm : legalChallenge natClock.order A B h m=true := by
    apply (legal_iff ..).mpr
    exact ⟨rfl,fun r hr => decide_eq_true (hc r hr),z.property⟩
  have hr := (win h fh).1 m hm
  exact ⟨hr,Follows.next fh hm hr⟩

theorem stepB {A B : OrderData} {s} (win : Winning natClock.order A B s)
    {h c} (fh : Follows natClock.order A B s h) (hc : Ready c h) (z : B.Domain) :
    A.contains (reply s h c false z.val) = true ∧ Follows natClock.order A B s (play s h c false z.val) := by
  let m : Challenge := (c,false,z.val)
  have hm : legalChallenge natClock.order A B h m=true := by
    apply (legal_iff ..).mpr
    exact ⟨rfl,fun r hr => decide_eq_true (hc r hr),z.property⟩
  have hr := (win h fh).1 m hm
  exact ⟨hr,Follows.next fh hm hr⟩

def matched (h : History) (a b : ℕ) := ∃ r∈h, pairedElements r=(a,b)

theorem matched_old {s h c tag z a b} (hp : matched h a b) : matched (play s h c tag z) a b := by
  obtain ⟨r,hr,he⟩ := hp
  exact ⟨r,List.mem_cons_of_mem _ hr,he⟩

theorem matched_a (s h c a) : matched (play s h c true a) a (reply s h c true a) :=
  ⟨_,List.mem_cons_self ..,rfl⟩

theorem matched_b (s h c b) : matched (play s h c false b) (reply s h c false b) b :=
  ⟨_,List.mem_cons_self ..,rfl⟩

theorem matched_rel {A B : OrderData} {s h a b a' b'} (win : Winning natClock.order A B s)
    (fh : Follows natClock.order A B s h) (p : matched h a b) (q : matched h a' b') :
    A.precedes (a,a') = B.precedes (b,b') := by
  obtain ⟨r,hr,er⟩ := p
  obtain ⟨t,ht,et⟩ := q
  simpa [er,et] using pair_ascent (agrees_reachable win fh) r t hr ht

def PredAt (A : OrderData) (a : ℕ) :=
  ∃ v : A.Domain, A.precedes (v.val,a)=true ∧
    ∀ u : A.Domain, ¬(A.precedes (v.val,u.val)=true ∧ A.precedes (u.val,a)=true)

theorem pred_synch {A B : OrderData} {s} (win : Winning natClock.order A B s)
    {h a b} (fh : Follows natClock.order A B s h) (hc : Ready 1 h) (p : matched h a b) :
    PredAt A a ↔ PredAt B b := by
  constructor
  · rintro ⟨v,hva,hv⟩
    obtain ⟨hb,fh'⟩ := stepA win fh hc v
    let v' : B.Domain := ⟨_,hb⟩
    have pv := matched_a s h 1 v.val
    refine ⟨v',(matched_rel win fh' pv (matched_old p)).symm.trans hva,?_⟩
    intro u hu
    obtain ⟨ha,fh''⟩ := stepB win fh' (ready_cons hc (by decide : 0<1) _ _ _) u
    have pu := matched_b s (play s h 1 true v.val) 0 u.val
    exact hv ⟨_,ha⟩ ⟨(matched_rel win fh'' (matched_old pv) pu).trans hu.1,
      (matched_rel win fh'' pu (matched_old (matched_old p))).trans hu.2⟩
  · rintro ⟨v,hvb,hv⟩
    obtain ⟨ha,fh'⟩ := stepB win fh hc v
    let v' : A.Domain := ⟨_,ha⟩
    have pv := matched_b s h 1 v.val
    refine ⟨v',(matched_rel win fh' pv (matched_old p)).trans hvb,?_⟩
    intro u hu
    obtain ⟨hb,fh''⟩ := stepA win fh' (ready_cons hc (by decide : 0<1) _ _ _) u
    have pu := matched_a s (play s h 1 false v.val) 0 u.val
    exact hv ⟨_,hb⟩ ⟨(matched_rel win fh'' (matched_old pv) pu).symm.trans hu.1,
      (matched_rel win fh'' pu (matched_old (matched_old p))).symm.trans hu.2⟩

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

abbrev V (L : OrderData) (f : Keep) (q : Address) := validAddr L f q=true
abbrev R (L : OrderData) (q r : Address) := addrBefore L q r=true

theorem r_iff (L : OrderData) (q r : Address) : R L q r ↔
    ae q<ae r ∨ ae q=ae r ∧ (az q<az r ∨ az q=az r ∧
     ((az q≠1 ∧ an q<an r) ∨ az q=1 ∧
       ((aj q≠aj r ∧ L.precedes (aj q,aj r)=true) ∨ aj q=aj r ∧
        (ap q<ap r ∨ ap q=ap r ∧ an q<an r)))) := by
  unfold R addrBefore
  split_ifs <;> simp_all <;> omega

theorem v_iff (L : OrderData) (f : Keep) (q : Address) : V L f q ↔
    (az q=0 ∧ aj q=0 ∧ ap q=0) ∨
    (az q=2 ∧ aj q=0 ∧ ap q=0 ∧ an q=0) ∨
    (az q=1 ∧ L.contains (aj q)=true ∧
      ((ap q=0 ∧ f (ae q,aj q,an q)=true) ∨ (ap q=1 ∧ an q=0) ∨ ap q=2)) := by
  simp [V,validAddr,ae,az,aj,ap,an,or_assoc,and_assoc]

def hasPredQ (L : OrderData) (f : Keep) (r : Address) :=
  ∃ q, V L f q ∧ R L q r ∧ ∀ z, V L f z → ¬(R L q z ∧ R L z r)

theorem pred_code (L : OrderData) (f : Keep) (r : Address) :
    PredAt (arenaData L f) (addrCode r) ↔ hasPredQ L f r := by
  constructor
  · rintro ⟨q,hq,h⟩
    refine ⟨decodeAddr q.val,q.property,?_,?_⟩
    · simpa [arenaData,decode_addr] using hq
    · intro z hz hh
      let a : (arenaData L f).Domain := ⟨addrCode z,by simpa [arenaData,decode_addr] using hz⟩
      apply h a
      simpa [a,arenaData,decode_addr] using hh
  · rintro ⟨q,hq,hr,h⟩
    let a : (arenaData L f).Domain := ⟨addrCode q,by simpa [arenaData,decode_addr] using hq⟩
    refine ⟨a,?_,?_⟩
    · simpa [a,arenaData,decode_addr] using hr
    · intro z hz
      apply h (decodeAddr z.val) z.property
      simpa [a,arenaData,decode_addr] using hz

theorem asymmetry (L : ComputableWellOrder) {i j : ℕ} (hi : L.order.contains i=true)
    (hj : L.order.contains j=true) (h : L.order.precedes (i,j)=true) :
    ¬L.order.precedes (j,i)=true := by
  letI := L.wellOrder
  exact asymm (r := L.order.lt) (a := ⟨i,hi⟩) (b := ⟨j,hj⟩) h

theorem between_cell (L : ComputableWellOrder) (f : Keep) {e j p n t m : ℕ} {z : Address}
    (hj : L.order.contains j=true) (hz : V L.order f z)
    (hl : R L.order (e,1,j,p,n) z) (hr : R L.order z (e,1,j,t,m)) :
    ae z=e ∧ az z=1 ∧ aj z=j := by
  rw [r_iff] at hl hr
  rw [v_iff] at hz
  simp only [ae,az,aj,ap,an] at *
  by_contra! bad
  have hzy : z.1=e ∧ z.2.1=1 := by omega
  have hjz : L.order.contains z.2.2.1=true := by grind
  have forward : L.order.precedes (j,z.2.2.1)=true := by grind
  have backward : L.order.precedes (z.2.2.1,j)=true := by grind
  exact asymmetry L hj hjz forward backward

theorem front_pred (L : ComputableWellOrder) (f : Keep) (e n : ℕ) (hn : 0<n) :
    hasPredQ L.order f (e,0,0,0,n) := by
  refine ⟨(e,0,0,0,n-1),by simp [V,validAddr,ae,az,aj,ap,an],by simp [R,addrBefore,ae,az,aj,ap,an]; omega,?_⟩
  intro z hz hh
  obtain ⟨h1,h2⟩ := hh
  rw [r_iff] at h1 h2
  simp only [ae,az,aj,ap,an] at h1 h2
  omega

theorem cell_pred_same (L : ComputableWellOrder) (f : Keep) {e j p n : ℕ}
    (hj : L.order.contains j=true) (hp : 0<n) (hv : V L.order f (e,1,j,p,n-1)) :
    hasPredQ L.order f (e,1,j,p,n) := by
  refine ⟨(e,1,j,p,n-1),hv,by simp [R,addrBefore,ae,az,aj,ap,an]; omega,?_⟩
  intro z hz ⟨hl,hr⟩
  obtain ⟨a,b,c⟩ := between_cell L f hj hz hl hr
  rw [r_iff] at hl hr
  simp only [a,b,c,ae,az,aj,ap,an] at *
  omega

theorem padding_zero_pred (L : ComputableWellOrder) (f : Keep) {e j : ℕ}
    (hj : L.order.contains j=true) : hasPredQ L.order f (e,1,j,2,0) := by
  refine ⟨(e,1,j,1,0),by simp [V,validAddr,ae,az,aj,ap,an,hj],by simp [R,addrBefore,ae,az,aj,ap,an],?_⟩
  intro z hz ⟨hl,hr⟩
  obtain ⟨a,b,c⟩ := between_cell L f hj hz hl hr
  rw [r_iff] at hl hr
  rw [v_iff] at hz
  simp only [a,b,c,ae,az,aj,ap,an] at *
  omega

theorem marker_inf (L : ComputableWellOrder) (f : Keep) {e j : ℕ}
    (hj : L.order.contains j=true) (hf : ∀ n, f (e,j,n)=true) :
    ¬hasPredQ L.order f (e,1,j,1,0) := by
  rintro ⟨q,_,hq,immediate⟩
  let z : Address := (e,1,j,0,an q+1)
  apply immediate z (by simp [z,V,validAddr,ae,az,aj,ap,an,hj,hf])
  constructor
  · rw [r_iff] at hq ⊢
    simp only [z,ae,az,aj,ap,an] at hq ⊢
    grind
  · simp [z,R,addrBefore,ae,az,aj,ap,an]

theorem marker_fin (L : ComputableWellOrder) (f : Keep) {e j N : ℕ}
    (hj : L.order.contains j=true) (hN : 0<N) (hf : ∀ n, f (e,j,n)=decide (n<N)) :
    hasPredQ L.order f (e,1,j,1,0) := by
  refine ⟨(e,1,j,0,N-1),by simp [V,validAddr,ae,az,aj,ap,an,hj,hf]; omega,by simp [R,addrBefore,ae,az,aj,ap,an],?_⟩
  intro z hz ⟨hl,hr⟩
  obtain ⟨a,b,c⟩ := between_cell L f hj hz hl hr
  rw [r_iff] at hl hr
  rw [v_iff] at hz
  simp only [a,b,c,ae,az,aj,ap,an] at *
  have hfz := hf z.2.2.2.2
  grind

theorem buffer_zero_no_pred (L : ComputableWellOrder) (f : Keep) {e j : ℕ} :
    ¬hasPredQ L.order f (e,1,j,0,0) := by
  rintro ⟨q,hq,hl,immediate⟩
  rw [r_iff] at hl
  simp only [ae,az,aj,ap,an] at hl
  by_cases far : q.1 < e ∨ (q.1=e ∧ q.2.1=0)
  · let z : Address := (e,0,0,0,an q+1)
    apply immediate z (by simp [z,V,validAddr,ae,az,aj,ap,an])
    constructor
    · rw [r_iff]; simp only [z,ae,az,aj,ap,an]; grind
    · simp [z,R,addrBefore,ae,az,aj,ap,an]
  · have pos : q.1=e ∧ q.2.1=1 ∧ q.2.2.1≠j ∧ L.order.precedes (q.2.2.1,j)=true := by grind
    rw [v_iff] at hq
    simp only [ae,az,aj,ap,an] at hq
    have hjq : L.order.contains q.2.2.1=true := by grind
    let z : Address := (e,1,q.2.2.1,2,an q+1)
    apply immediate z (by simp [z,V,validAddr,ae,az,aj,ap,an,hjq])
    constructor
    · rw [r_iff]; simp only [z,ae,az,aj,ap,an]; grind
    · rw [r_iff]; simp only [z,ae,az,aj,ap,an]; grind

end Astra349186
end

section
open Encodable Denumerable Nat.Partrec.Code
namespace Astra349186

def packet (j k a : ℕ) : ℕ := Nat.pair j (Nat.pair k a)

def stage (e n : ℕ) : Option ℕ := evaln n (ofNat Nat.Partrec.Code e) e

def keep (pred : ℕ → ℕ → Bool) (e j n : ℕ) : Bool :=
  (stage e n).elim true fun v => pred e v.unpair.2.unpair.2 || decide (j ≠ v.unpair.1)

theorem keep_zero (pred : ℕ → ℕ → Bool) (e j : ℕ) : keep pred e j 0 = true := by simp [keep,stage,evaln]

theorem keep_down {pred : ℕ → ℕ → Bool} {e j m n : ℕ} (le : m ≤ n) (h : keep pred e j n = true) :
    keep pred e j m = true := by
  cases hm : stage e m with
  | none => simp [keep,hm]
  | some v =>
    have hn : stage e n = some v := evaln_mono le hm
    simpa [keep,hm,hn] using h

theorem keep_computable {pred : ℕ → ℕ → Bool} (hc : Computable₂ pred) :
    Computable (fun p : ℕ × ℕ × ℕ => keep pred p.1 p.2.1 p.2.2) := by
  let D := ℕ × ℕ × ℕ
  have he : Computable (fun p : D => p.1) := Computable.fst
  have hj : Computable (fun p : D => p.2.1) := Computable.fst.comp Computable.snd
  have hn : Computable (fun p : D => p.2.2) := Computable.snd.comp Computable.snd
  have hd : Computable (fun p : D => ofNat Nat.Partrec.Code p.1) := (Primrec.ofNat _).to_comp.comp he
  have hs : Computable (fun p : D => stage p.1 p.2.2) :=
    primrec_evaln.to_comp.comp ((hn.pair hd).pair he)
  have hu : Computable (fun p : D × ℕ => p.2.unpair) := Computable.unpair.comp Computable.snd
  have ha := Computable.snd.comp (Computable.unpair.comp (Computable.snd.comp hu))
  have hp := hc.comp (he.comp Computable.fst) ha
  have hne : Computable (fun p : D × ℕ => !(p.1.2.1 == p.2.unpair.1)) :=
    Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp (hj.comp Computable.fst) (Computable.fst.comp hu))
  apply (Computable.option_casesOn hs (Computable.const true) ((Primrec.or.to_comp.comp hp hne).to₂)).of_eq
  intro p
  cases h : stage p.1 p.2.2 with
  | none => simp [keep,h]
  | some val =>
    by_cases hv : p.2.1 = val.unpair.1 <;> simp [keep,h,hv]

theorem stage_from_output {e v : ℕ} (out : v ∈ eval (ofNat Nat.Partrec.Code e) e) :
    ∃ N > 0, ∀ n, stage e n = if n < N then none else some v := by
  have existsN : ∃ n, stage e n = some v := evaln_complete.mp out
  let N := Nat.find existsN
  have atN : stage e N = some v := Nat.find_spec existsN
  have pos : 0 < N := by
    by_contra! hn
    have hz : N = 0 := by omega
    rw [hz] at atN
    simp [stage,evaln] at atN
  refine ⟨N,pos,fun n => ?_⟩
  split_ifs with h
  · cases hn : stage e n with
    | none => rfl
    | some w =>
      have hw : w ∈ eval (ofNat Nat.Partrec.Code e) e := evaln_sound hn
      obtain rfl : w = v := Part.mem_unique hw out
      exact False.elim ((Nat.find_min existsN h) hn)
  · exact evaln_mono (by omega : N ≤ n) atN

def FreezeOutcome (pred : ℕ → ℕ → Bool) (e j a : ℕ) : Prop :=
  (pred e a = true ∧ ∀ v n, keep pred e v n = true) ∨
  (pred e a = false ∧ ∃ N > 0, ∀ v n, keep pred e v n = decide (v ≠ j ∨ n < N))

theorem freeze_of_output (pred : ℕ → ℕ → Bool) {e j k a : ℕ}
    (out : packet j k a ∈ eval (ofNat Nat.Partrec.Code e) e) : FreezeOutcome pred e j a := by
  obtain ⟨N,hN,hs⟩ := stage_from_output out
  cases hd : pred e a with
  | false =>
    refine Or.inr ⟨hd,N,hN,fun v n => ?_⟩
    by_cases hn : n < N <;> simp [keep,hs n,hn,packet,hd]
  | true =>
    refine Or.inl ⟨hd,fun v n => ?_⟩
    by_cases hn : n < N <;> simp [keep,hs n,hn,packet,hd]

theorem search_self (inspect : ℕ → ℕ → Option ℕ) (hc : Computable₂ inspect) :
    ∃ e, (∃ w v, inspect e w = some v) →
      ∃ w v, inspect e w = some v ∧ v ∈ eval (ofNat Nat.Partrec.Code e) e := by
  obtain ⟨p,hp⟩ := exists_code.mp (Partrec.nat_iff.mp (Partrec.rfindOpt hc))
  let e := encode p
  have hr : ofNat Nat.Partrec.Code e = p := ofNat_encode _
  refine ⟨e,fun h => ?_⟩
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp (Nat.rfindOpt_dom.mpr h)
  obtain ⟨w,hw⟩ := Nat.rfindOpt_spec hv
  exact ⟨w,v,hw,by simpa [hr,hp] using hv⟩

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

def anchors (s : History × Challenge → ℕ) (lo hi : ℕ) : History :=
  play s (play s [] 5 true lo) 4 true hi

def markImage (s : History × Challenge → ℕ) (lo hi m : ℕ) :=
  reply s (anchors s lo hi) 3 true m

def crossReply (s : History × Challenge → ℕ) (lo hi mJ mK : ℕ) :=
  reply s (play s (anchors s lo hi) 3 true mK) 2 false (markImage s lo hi mJ)

private theorem anchor_follows {A B : OrderData} {s} (win : Winning natClock.order A B s)
    (lo hi : A.Domain) : Follows natClock.order A B s (anchors s lo.val hi.val) := by
  have h0 : Ready 5 [] := by simp [Ready]
  exact (stepA win (stepA win .start h0 lo).2 (ready_cons h0 (by decide : 4<5) _ _ _) hi).2

private theorem anchor_ready (s lo hi) : Ready 3 (anchors s lo hi) := by
  simp [Ready,anchors,play]

theorem mark_domain {A B : OrderData} {s} (win : Winning natClock.order A B s)
    (lo hi m : A.Domain) : B.contains (markImage s lo.val hi.val m.val) = true :=
  (stepA win (anchor_follows win lo hi) (anchor_ready s lo.val hi.val) m).1

theorem reversal_exists (L B : ComputableWellOrder) (hBL : B.orderType < L.orderType)
    (b : ℕ → ℕ) (hb : ∀ j : L.order.Domain, B.order.contains (b j.val) = true) :
    ∃ j k : L.order.Domain, L.order.lt j k ∧ B.order.precedes (b j.val,b k.val)=false := by
  classical
  by_contra! no
  letI := L.wellOrder
  letI := B.wellOrder
  let f (j : L.order.Domain) : B.order.Domain := ⟨b j.val,hb j⟩
  have mono (j k : L.order.Domain) (hjk : L.order.lt j k) : B.order.lt (f j) (f k) := by
    exact Bool.eq_true_of_not_eq_false (no j k hjk)
  exact hBL.not_ge (Ordinal.type_le_iff'.mpr ⟨RelEmbedding.ofMonotone f mono⟩)

theorem cross_constraint {A B : OrderData} {s} (win : Winning natClock.order A B s)
    (lo hi j k : A.Domain)
    (lj : A.precedes (lo.val,j.val)=true) (jh : A.precedes (j.val,hi.val)=true)
    (rev : B.precedes (markImage s lo.val hi.val j.val,markImage s lo.val hi.val k.val)=false) :
    let a := crossReply s lo.val hi.val j.val k.val
    A.contains a = true ∧ A.precedes (lo.val,a)=true ∧ A.precedes (a,hi.val)=true ∧
    A.precedes (a,k.val)=false ∧ (PredAt A a ↔ PredAt A j.val) := by
  let h := anchors s lo.val hi.val
  let bj := markImage s lo.val hi.val j.val
  let bk := markImage s lo.val hi.val k.val
  have anchor := anchor_follows win lo hi
  have hc : Ready 3 h := anchor_ready s lo.val hi.val
  have xj := stepA win anchor hc j
  have xk := stepA win anchor hc k
  have roomk : Ready 2 (play s h 3 true k.val) := ready_cons hc (by decide) _ _ _
  have cross := stepB win xk.2 roomk (⟨bj,xj.1⟩ : B.Domain)
  let lo' := reply s [] 5 true lo.val
  let hi' := reply s (play s [] 5 true lo.val) 4 true hi.val
  have plo : matched h lo.val lo' := matched_old (matched_a ..)
  have phi : matched h hi.val hi' := matched_a ..
  have pj : matched (play s h 3 true j.val) j.val bj := matched_a ..
  have pk : matched (play s h 3 true k.val) k.val bk := matched_a ..
  have px : matched (play s (play s h 3 true k.val) 2 false bj) (crossReply s lo.val hi.val j.val k.val) bj := matched_b ..
  have logood := (matched_rel win xj.2 (matched_old plo) pj).symm.trans lj
  have higood := (matched_rel win xj.2 pj (matched_old phi)).symm.trans jh
  have rj : Ready 1 (play s h 3 true j.val) := ready_cons hc (by decide) _ _ _
  have rx : Ready 1 (play s (play s h 3 true k.val) 2 false bj) := ready_cons roomk (by decide) _ _ _
  exact ⟨cross.1,(matched_rel win cross.2 (matched_old (matched_old plo)) px).trans logood,
    (matched_rel win cross.2 px (matched_old (matched_old phi))).trans higood,
    (matched_rel win cross.2 px (matched_old pk)).trans rev,
    (pred_synch win cross.2 rx px).trans (pred_synch win xj.2 rj pj).symm⟩

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186
variable {α : Type*} [Primcodable α] {s : History × Challenge → ℕ}

theorem comp_reply (hs : Computable s) {h : α → History} (hh : Computable h)
    (c : ℕ) (tag : Bool) {z : α → ℕ} (hz : Computable z) :
    Computable (fun x => reply s (h x) c tag (z x)) := by
  exact hs.comp (hh.pair ((Computable.const c).pair ((Computable.const tag).pair hz)))

theorem comp_play (hs : Computable s) {h : α → History} (hh : Computable h)
    (c : ℕ) (tag : Bool) {z : α → ℕ} (hz : Computable z) :
    Computable (fun x => play s (h x) c tag (z x)) := by
  exact Computable.list_cons.comp
    (((Computable.const c).pair ((Computable.const tag).pair hz)).pair (comp_reply hs hh c tag hz)) hh

theorem comp_anchors (hs : Computable s) {lo hi : α → ℕ} (hl : Computable lo) (hh : Computable hi) :
    Computable (fun x => anchors s (lo x) (hi x)) :=
  comp_play hs (comp_play hs (Computable.const []) 5 true hl) 4 true hh

theorem comp_markImage (hs : Computable s) {lo hi j : α → ℕ}
    (hl : Computable lo) (hh : Computable hi) (hj : Computable j) :
    Computable (fun x => markImage s (lo x) (hi x) (j x)) :=
  comp_reply hs (comp_anchors hs hl hh) 3 true hj

theorem comp_crossReply (hs : Computable s) {lo hi j k : α → ℕ}
    (hl : Computable lo) (hh : Computable hi) (hj : Computable j) (hk : Computable k) :
    Computable (fun x => crossReply s (lo x) (hi x) (j x) (k x)) :=
  comp_reply hs (comp_play hs (comp_anchors hs hl hh) 3 true hk) 2 false (comp_markImage hs hl hh hj)
end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

def eventImage (s : History × Challenge → ℕ) (e j : ℕ) :=
  markImage s (lowCode e) (highCode e) (markerCode e j)

def eventCross (s : History × Challenge → ℕ) (e j k : ℕ) :=
  crossReply s (lowCode e) (highCode e) (markerCode e j) (markerCode e k)

def Reversal (L B : OrderData) (s : History × Challenge → ℕ) (e j k : ℕ) :=
  L.contains j = true ∧ L.contains k = true ∧ L.precedes (j,k) = true ∧
  B.precedes (eventImage s e j,eventImage s e k) = false

def reversed (L B : OrderData) (s : History × Challenge → ℕ) (e j k : ℕ) : Bool :=
  L.contains j && L.contains k && L.precedes (j,k) && !(B.precedes (eventImage s e j,eventImage s e k))

theorem reversed_iff (L B : OrderData) (s e j k) : reversed L B s e j k = true ↔ Reversal L B s e j k := by
  simp [reversed,Reversal,and_assoc]

def inspectMove (L B : OrderData) (s : History × Challenge → ℕ) (e w : ℕ) : Option ℕ :=
  let j := w.unpair.1
  let k := w.unpair.2
  cond (reversed L B s e j k) (some (packet j k (eventCross s e j k))) none

theorem comp_inspectMove (L B : ComputableWellOrder) {s : History × Challenge → ℕ} (hs : Computable s) :
    Computable₂ (inspectMove L.order B.order s) := by
  let D := ℕ × ℕ
  have he : Computable (fun x : D => x.1) := Computable.fst
  have u : Computable (fun x : D => x.2.unpair) := Computable.unpair.comp Computable.snd
  have j := Computable.fst.comp u
  have k := Computable.snd.comp u
  have lo := compLow.comp he
  have hi := compHigh.comp he
  have mj := compMarker.comp he j
  have mk := compMarker.comp he k
  have bj := comp_markImage hs lo hi mj
  have bk := comp_markImage hs lo hi mk
  have cross := comp_crossReply hs lo hi mj mk
  have packetC := Primrec₂.natPair.to_comp.comp j (Primrec₂.natPair.to_comp.comp k cross)
  have dom := Primrec.and.to_comp.comp (L.computableContains.comp j) (L.computableContains.comp k)
  have hL := L.computablePrecedes.comp (j.pair k)
  have hB := Primrec.not.to_comp.comp (B.computablePrecedes.comp (bj.pair bk))
  have rev := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp dom hL) hB
  exact (Computable.cond rev (Primrec.option_some.to_comp.comp packetC) (Computable.const none)).to₂

theorem simulation_event (L B : ComputableWellOrder) {s : History × Challenge → ℕ} (hs : Computable s) :
    ∃ e, (∃ j k, Reversal L.order B.order s e j k) →
      ∃ j k, Reversal L.order B.order s e j k ∧ FreezeOutcome defaultPred e j (eventCross s e j k) := by
  obtain ⟨e,applyEvent⟩ := search_self (inspectMove L.order B.order s) (comp_inspectMove L B hs)
  refine ⟨e,fun ⟨j,k,rev⟩ => ?_⟩
  have inw : inspectMove L.order B.order s e (Nat.pair j k) = some (packet j k (eventCross s e j k)) := by
    simp [inspectMove,(reversed_iff ..).mpr rev]
  obtain ⟨w,v,hv,ev⟩ := applyEvent ⟨_,_,inw⟩
  cases rr : reversed L.order B.order s e w.unpair.1 w.unpair.2 with
  | false => simp [inspectMove,rr] at hv
  | true =>
    have hp : packet w.unpair.1 w.unpair.2 (eventCross s e w.unpair.1 w.unpair.2) = v := by
      simpa [inspectMove,rr] using hv
    exact ⟨_,_,(reversed_iff ..).mp rr, freeze_of_output defaultPred (hp.symm ▸ ev)⟩

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

abbrev arenaKeep : Keep := fun p => keep defaultPred p.1 p.2.1 p.2.2

theorem keep_elsewhere {e j a : ℕ} (out : FreezeOutcome defaultPred e j a) {q : ℕ} (neq : q ≠ j) :
    ∀ n, arenaKeep (e,q,n) = true := by
  rcases out with ⟨_,all⟩ | ⟨_,_,_,all⟩
  · exact all q
  · simpa [arenaKeep,neq] using all q

theorem stable_block {L : ComputableWellOrder} {e q p n : ℕ}
    (hq : L.order.contains q = true) (inf : ∀ n, arenaKeep (e,q,n)=true)
    (v : V L.order arenaKeep (e,1,q,p,n)) :
    PredAt (arenaData L.order arenaKeep) (addrCode (e,1,q,p,n)) ↔
      defaultPred e (addrCode (e,1,q,p,n)) = true := by
  rw [pred_code]
  have phases : p=0 ∨ (p=1 ∧ n=0) ∨ p=2 := by
    have := (v_iff ..).mp v
    simp [ae,az,aj,ap,an] at this
    grind
  rcases phases with rfl|⟨rfl,rfl⟩|rfl
  · cases n with
    | zero => simp [defaultPred,decode_addr,az,ap,an,buffer_zero_no_pred L arenaKeep]
    | succ n =>
      have hp := cell_pred_same L arenaKeep (e:=e) (p:=0) (n:=n+1) hq (by omega)
        (by simp [V,validAddr,hq,inf])
      simp [defaultPred,decode_addr,az,ap,an,hp]
  · simp [defaultPred,decode_addr,az,ap,an,marker_inf L arenaKeep hq inf]
  · cases n with
    | zero => simp [defaultPred,decode_addr,az,ap,an,padding_zero_pred L arenaKeep hq]
    | succ n =>
      have hp := cell_pred_same L arenaKeep (e:=e) (p:=2) (n:=n+1) hq (by omega)
        (by simp [V,validAddr,hq])
      simp [defaultPred,decode_addr,az,ap,an,hp]

theorem stable_above {L : ComputableWellOrder} {e j k a : ℕ}
    (hj : L.order.contains j=true) (hk : L.order.contains k=true) (hjk : L.order.precedes (j,k)=true)
    (ha : (arenaData L.order arenaKeep).contains a=true)
    (lo : (arenaData L.order arenaKeep).precedes (lowCode e,a)=true)
    (hi : (arenaData L.order arenaKeep).precedes (a,highCode e)=true)
    (notLow : (arenaData L.order arenaKeep).precedes (a,markerCode e k)=false)
    (event : FreezeOutcome defaultPred e j a) :
    PredAt (arenaData L.order arenaKeep) a ↔ defaultPred e a=true := by
  rcases hdec : decodeAddr a with ⟨d,z,q,p,n⟩
  have ecode : addrCode (d,z,q,p,n) = a := by simpa [←hdec] using addr_decode a
  have vv : V L.order arenaKeep (d,z,q,p,n) := by simpa [V,arenaData,hdec] using ha
  have ll : R L.order (e,0,0,0,0) (d,z,q,p,n) := by simpa [R,arenaData,lowCode,hdec,decode_addr] using lo
  have hh : R L.order (d,z,q,p,n) (e,2,0,0,0) := by simpa [R,arenaData,highCode,hdec,decode_addr] using hi
  have mm : ¬R L.order (d,z,q,p,n) (e,1,k,1,0) := by
    intro yes
    have contra : (arenaData L.order arenaKeep).precedes (a,markerCode e k)=true := by
      simpa [R,arenaData,markerCode,hdec,decode_addr] using yes
    simp [notLow] at contra
  rw [r_iff] at ll hh mm
  simp only [ae,az,aj,ap,an] at ll hh mm
  have he : d=e := by omega
  subst d
  have hz : z=1 := by omega
  subst z
  have hq : L.order.contains q=true := by
    have := (v_iff ..).mp vv
    simp [ae,az,aj,ap,an] at this
    exact this.1
  have neq : q ≠ j := by
    intro same
    subst q
    have hne : j ≠ k := by
      intro eq; subst k
      exact asymmetry L hj hj hjk hjk
    grind
  rw [←ecode]
  exact stable_block hq (keep_elsewhere event neq) vv

end Astra349186
end

section
namespace Astra349186

theorem compFoldr {α σ : Type} [Primcodable α] [Primcodable σ] [Inhabited α]
    (f : α → σ → σ) (z : σ) (hf : Computable₂ f) : Computable (List.foldr f z) := by
  let step (p : List α × σ) : List α × σ := (p.1.tail, f p.1.headI p.2)
  have hs : Computable step := (Primrec.list_tail.to_comp.comp Computable.fst).pair
    (hf.comp (Primrec.list_headI.to_comp.comp Computable.fst) Computable.snd)
  have aux (l : List α) (a : σ) : ((step^[l.length]) (l,a)).2 = l.foldl (fun b x => f x b) a := by
    induction l generalizing a with
    | nil => rfl
    | cons x l ih =>
      rw [List.length_cons,Function.iterate_succ_apply]
      exact ih (f x a)
  let g (l : List α) := (l.reverse,z)
  have hg : Computable g := Computable.list_reverse.pair (Computable.const z)
  have hn := Computable.nat_rec (h := fun (_ : List α) (q : ℕ × (List α × σ)) => step q.2)
    Computable.list_length hg ((hs.comp (Computable.snd.comp Computable.snd)).to₂)
  apply (Computable.snd.comp hn).of_eq
  intro l
  change (Nat.rec (motive := fun _ => List α × σ) (g l) (fun _ p => step p) l.length).2 = _
  have eqn (n : ℕ) (p : List α × σ) :
      Nat.rec (motive := fun _ => List α × σ) p (fun _ b => step b) n = (step^[n]) p := by
    induction n with
    | zero => rfl
    | succ n ih => simp [ih,Function.iterate_succ_apply']
  rw [eqn]
  change ((step^[l.length]) (l.reverse,z)).2 = _
  rw [← List.length_reverse (as := l),aux]
  simp

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

abbrev ChannelState := History × History
abbrev Strategy := History × Challenge → ℕ
abbrev GameRound := Challenge × ℕ

def middle (s t : Strategy) (h : ChannelState) (m : Challenge) : ℕ :=
  cond m.2.1 (s (h.1,m)) (t (h.2,m))

def relay (s t : Strategy) (h : ChannelState) (m : Challenge) : Challenge :=
  (m.1,m.2.1,middle s t h m)

def outer (s t : Strategy) (h : ChannelState) (m : Challenge) : ℕ :=
  cond m.2.1 (t (h.2,relay s t h m)) (s (h.1,relay s t h m))

def feed (s t : Strategy) (r : GameRound) (h : ChannelState) : ChannelState :=
  let b := middle s t h r.1
  let m := relay s t h r.1
  (cond r.1.2.1 (r.1,b) (m,r.2) :: h.1, cond r.1.2.1 (m,r.2) (r.1,b) :: h.2)

def replay (s t : Strategy) : History → ChannelState := List.foldr (feed s t) ([],[])

def composeStrategy (s t : Strategy) : Strategy := fun p => outer s t (replay s t p.1) p.2

theorem comp_middle {s t : Strategy} (hs : Computable s) (ht : Computable t)
    {α : Type} [Primcodable α] {h : α → ChannelState} {m : α → Challenge}
    (hh : Computable h) (hm : Computable m) : Computable fun a => middle s t (h a) (m a) :=
  Computable.cond ((Computable.fst.comp Computable.snd).comp hm)
    (hs.comp ((Computable.fst.comp hh).pair hm)) (ht.comp ((Computable.snd.comp hh).pair hm))

theorem comp_relay {s t : Strategy} (hs : Computable s) (ht : Computable t)
    {α : Type} [Primcodable α] {h : α → ChannelState} {m : α → Challenge}
    (hh : Computable h) (hm : Computable m) : Computable fun a => relay s t (h a) (m a) :=
  (Computable.fst.comp hm).pair (((Computable.fst.comp Computable.snd).comp hm).pair (comp_middle hs ht hh hm))

theorem comp_outer {s t : Strategy} (hs : Computable s) (ht : Computable t)
    {α : Type} [Primcodable α] {h : α → ChannelState} {m : α → Challenge}
    (hh : Computable h) (hm : Computable m) : Computable fun a => outer s t (h a) (m a) :=
  Computable.cond ((Computable.fst.comp Computable.snd).comp hm)
    (ht.comp ((Computable.snd.comp hh).pair (comp_relay hs ht hh hm)))
    (hs.comp ((Computable.fst.comp hh).pair (comp_relay hs ht hh hm)))

theorem comp_feed {s t : Strategy} (hs : Computable s) (ht : Computable t) :
    Computable₂ (feed s t) := by
  let D := GameRound × ChannelState
  have hh : Computable (fun a : D => a.2) := Computable.snd
  have hm : Computable (fun a : D => a.1.1) := Computable.fst.comp Computable.fst
  have hr : Computable (fun a : D => a.1.2) := Computable.snd.comp Computable.fst
  have htag := (Computable.fst.comp Computable.snd).comp hm
  have hb := comp_middle hs ht hh hm
  have hq := comp_relay hs ht hh hm
  have u := Computable.cond htag (hm.pair hb) (hq.pair hr)
  have v := Computable.cond htag (hq.pair hr) (hm.pair hb)
  exact (Computable.list_cons.comp u (Computable.fst.comp hh)).pair
    (Computable.list_cons.comp v (Computable.snd.comp hh))

theorem comp_strategy {s t : Strategy} (hs : Computable s) (ht : Computable t) :
    Computable (composeStrategy s t) :=
  comp_outer hs ht ((compFoldr (feed s t) ([],[]) (comp_feed hs ht)).comp Computable.fst) Computable.snd

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

def ClockRoom (X : OrderData) (i : ℕ) (h : History) := ∀ r ∈ h, X.precedes (i,r.1.1)=true

theorem replay_clock (s t : Strategy) (X : OrderData) (i : ℕ) (h : History)
    (hr : ClockRoom X i h) :
    ClockRoom X i (replay s t h).1 ∧ ClockRoom X i (replay s t h).2 := by
  induction h with
  | nil => simp [ClockRoom,replay]
  | cons r h ih =>
    have ⟨a,b⟩ := ih (fun v hv => hr v (List.mem_cons_of_mem _ hv))
    have head := hr r (List.mem_cons_self ..)
    rcases r with ⟨⟨j,tag,v⟩,w⟩
    cases tag <;> simpa [replay,feed,relay,ClockRoom] using And.intro (And.intro head a) (And.intro head b)

theorem replay_step {X A B C : OrderData} {s t : Strategy} (hs : Winning X A B s)
    (ht : Winning X B C t) {h : History} (m : Challenge)
    (fs : Follows X A B s (replay s t h).1) (ft : Follows X B C t (replay s t h).2)
    (ok : legalChallenge X A C h m = true) :
    legalReply A C m (composeStrategy s t (h,m)) = true ∧
    Follows X A B s (replay s t ((m,composeStrategy s t (h,m))::h)).1 ∧
    Follows X B C t (replay s t ((m,composeStrategy s t (h,m))::h)).2 := by
  obtain ⟨i,tag,v⟩ := m
  obtain ⟨hi,hroom,hv⟩ := (legal_iff ..).mp ok
  have ⟨hl,hr⟩ := replay_clock s t X i h hroom
  cases tag with
  | false =>
    let m : Challenge := (i,false,v)
    have legalBC : legalChallenge X B C (replay s t h).2 m = true := (legal_iff ..).mpr ⟨hi,hr,hv⟩
    have rBC := (ht _ ft).1 m legalBC
    let m' : Challenge := (i,false,t ((replay s t h).2,m))
    have legalAB : legalChallenge X A B (replay s t h).1 m' = true := (legal_iff ..).mpr ⟨hi,hl,rBC⟩
    have rAB := (hs _ fs).1 m' legalAB
    exact ⟨rAB, Follows.next fs legalAB rAB, Follows.next ft legalBC rBC⟩
  | true =>
    let m : Challenge := (i,true,v)
    have legalAB : legalChallenge X A B (replay s t h).1 m = true := (legal_iff ..).mpr ⟨hi,hl,hv⟩
    have rAB := (hs _ fs).1 m legalAB
    let m' : Challenge := (i,true,s ((replay s t h).1,m))
    have legalBC : legalChallenge X B C (replay s t h).2 m' = true := (legal_iff ..).mpr ⟨hi,hr,rAB⟩
    have rBC := (ht _ ft).1 m' legalBC
    exact ⟨rBC, Follows.next fs legalAB rAB, Follows.next ft legalBC rBC⟩

theorem replay_follows {X A B C : OrderData} {s t : Strategy} (hs : Winning X A B s)
    (ht : Winning X B C t) {h : History} (f : Follows X A C (composeStrategy s t) h) :
    Follows X A B s (replay s t h).1 ∧ Follows X B C t (replay s t h).2 := by
  induction f with
  | start => exact ⟨.start,.start⟩
  | next _ ok _ ih => exact (replay_step hs ht _ ih.1 ih.2 ok).2

def ConnectedRounds (r u v : GameRound) :=
  (pairedElements r).1 = (pairedElements u).1 ∧
  (pairedElements u).2 = (pairedElements v).1 ∧
  (pairedElements v).2 = (pairedElements r).2

theorem replay_link (s t : Strategy) (h : History) :
    ∀ r ∈ h, ∃ u ∈ (replay s t h).1, ∃ v ∈ (replay s t h).2, ConnectedRounds r u v := by
  induction h with
  | nil => simp
  | cons a h ih =>
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rcases r with ⟨⟨i,tag,x⟩,y⟩
      cases tag <;> exact ⟨_,List.mem_cons_self ..,_,List.mem_cons_self ..,rfl,rfl,rfl⟩
    · obtain ⟨u,hu,v,hv,eqs⟩ := ih r hr
      exact ⟨u,List.mem_cons_of_mem _ hu,v,List.mem_cons_of_mem _ hv,eqs⟩

theorem replay_agrees (s t : Strategy) {A B C : OrderData} {h : History}
    (ab : agreesOnAtoms A B (replay s t h).1=true)
    (bc : agreesOnAtoms B C (replay s t h).2=true) :
    agreesOnAtoms A C h=true := by
  simp only [agreesOnAtoms, List.all_eq_true, Bool.and_eq_true, beq_iff_eq] at ab bc ⊢
  intro r hr r' hr'
  obtain ⟨u,hu,v,hv,lu,uv,vr⟩ := replay_link s t h r hr
  obtain ⟨u',hu',v',hv',lu',uv',vr'⟩ := replay_link s t h r' hr'
  obtain ⟨ab1,ab2⟩ := ab _ hu _ hu'
  obtain ⟨bc1,bc2⟩ := bc _ hv _ hv'
  rw [lu,lu',←vr,←vr']
  rw [uv,uv'] at ab1 ab2
  exact ⟨ab1.trans bc1, ab2.trans bc2⟩

theorem win_trans (X : ComputableWellOrder) (A B C : OrderData)
    (ab : hasComputableWin X.order A B) (bc : hasComputableWin X.order B C) :
    hasComputableWin X.order A C := by
  obtain ⟨s,hcs,hs⟩ := ab
  obtain ⟨t,hct,ht⟩ := bc
  refine ⟨composeStrategy s t, comp_strategy hcs hct, fun h f => ?_⟩
  have ⟨fs,ft⟩ := replay_follows hs ht f
  exact ⟨fun m ok => (replay_step hs ht m fs ft ok).1,
         fun _ => replay_agrees s t (agrees_reachable hs fs) (agrees_reachable ht ft)⟩

theorem win_refl (X A : OrderData) : hasComputableWin X A A := by
  let s : Strategy := fun p => p.2.2.2
  have hs : Computable s := Computable.snd.comp (Computable.snd.comp Computable.snd)
  refine ⟨s,hs,fun h f => ⟨?_,fun hend => ?_⟩⟩
  · intro m ok
    rcases m with ⟨i,b,v⟩
    have := ((legal_iff ..).mp ok).2.2
    cases b <;> exact this
  · clear hend
    have diag : ∀ r ∈ h, (pairedElements r).1 = (pairedElements r).2 := by
      induction f with
      | start => simp
      | @next h m _ _ _ ih =>
        intro r hr
        rcases List.mem_cons.mp hr with rfl|hr
        · rcases m with ⟨i,b,v⟩; cases b <;> rfl
        · exact ih _ hr
    simp only [agreesOnAtoms,List.all_eq_true,Bool.and_eq_true,beq_iff_eq]
    intro r hr q hq
    rw [diag r hr,diag q hq]
    exact ⟨rfl,rfl⟩

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

theorem least_target (X A : ComputableWellOrder) :
    ∃ B : ComputableWellOrder, hasComputableWin X.order A.order B.order ∧ unsimplifiable X B := by
  let targets : Set Ordinal := {o | ∃ B : ComputableWellOrder,
    B.orderType = o ∧ hasComputableWin X.order A.order B.order}
  have hn : targets.Nonempty := ⟨A.orderType,A,rfl,win_refl X.order A.order⟩
  obtain ⟨o,⟨B,bo,ab⟩,hm⟩ := (wellFounded_lt (α := Ordinal)).has_min targets hn
  refine ⟨B,ab,?_⟩
  rintro ⟨C,ltC,bc⟩
  exact hm C.orderType ⟨C,rfl,win_trans X _ _ _ ab bc⟩ (bo ▸ ltC)

theorem fixed_clock_reduction (X : ComputableWellOrder)
    (step : ∀ L : ComputableWellOrder, ∃ A : ComputableWellOrder, ∀ B : ComputableWellOrder,
      hasComputableWin X.order A.order B.order → L.orderType ≤ B.orderType) :
    ∀ b : Ordinal, b < churchKleene → ∃ B : ComputableWellOrder,
      b < B.orderType ∧ B.orderType < churchKleene ∧ unsimplifiable X B := by
  intro b hb
  obtain ⟨L,lb,_⟩ := cofinalTypes hb
  obtain ⟨A,hA⟩ := step L
  obtain ⟨B,ab,hu⟩ := least_target X A
  exact ⟨B,lb.trans_le (hA B ab),belowCK B,hu⟩

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

def presentedArena (L : ComputableWellOrder) : ComputableWellOrder where
  order := arenaData L.order arenaKeep
  computableContains := (compValidAddr L _ (keep_computable compDefaultPred)).comp compDecode
  computablePrecedes := (compAddrBefore L).comp (compDecode.comp Computable.fst) (compDecode.comp Computable.snd)
  wellOrder := arenaWell L _

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

abbrev diagonalKeep : Keep := fun p => keep defaultPred p.1 p.2.1 p.2.2
abbrev diagonalData (L : ComputableWellOrder) := arenaData L.order diagonalKeep

theorem lo_valid (L : ComputableWellOrder) (e : ℕ) :
    (diagonalData L).contains (lowCode e) = true := by
  simp [diagonalData,arenaData,lowCode,decode_addr,validAddr,ae,az,aj,ap,an]

theorem hi_valid (L : ComputableWellOrder) (e : ℕ) :
    (diagonalData L).contains (highCode e) = true := by
  simp [diagonalData,arenaData,highCode,decode_addr,validAddr,ae,az,aj,ap,an]

theorem marker_valid (L : ComputableWellOrder) (e j : ℕ) (hj : L.order.contains j=true) :
    (diagonalData L).contains (markerCode e j) = true := by
  simp [diagonalData,arenaData,markerCode,decode_addr,validAddr,ae,az,aj,ap,an,hj]

theorem required_reversal {L B : ComputableWellOrder} {s : History × Challenge → ℕ}
    (win : Winning natClock.order (diagonalData L) B.order s) (e : ℕ) (small : B.orderType < L.orderType) :
    ∃ j k, Reversal L.order B.order s e j k := by
  have im (j : L.order.Domain) : B.order.contains (eventImage s e j.val) = true :=
    mark_domain win ⟨_,lo_valid L e⟩ ⟨_,hi_valid L e⟩ ⟨_,marker_valid L e j.val j.property⟩
  obtain ⟨j,k,hjk,rev⟩ := reversal_exists L B small (eventImage s e) im
  exact ⟨j.val,k.val,j.property,k.property,hjk,rev⟩

theorem marker_opposes (L : ComputableWellOrder) {e j a : ℕ} (hj : L.order.contains j=true)
    (fr : FreezeOutcome defaultPred e j a) :
    PredAt (diagonalData L) (markerCode e j) ↔ defaultPred e a=false := by
  change PredAt (arenaData L.order diagonalKeep) (addrCode (e,1,j,1,0)) ↔ _
  rw [pred_code]
  rcases fr with ⟨yes,all⟩|⟨no,N,hN,cut⟩
  · simp [yes,marker_inf L diagonalKeep hj (fun n => all j n)]
  · simp [no,marker_fin L diagonalKeep hj hN (fun n => by simpa [diagonalKeep] using cut j n)]

theorem contrad_from_stability {L B : ComputableWellOrder} {s : History × Challenge → ℕ}
    (win : Winning natClock.order (diagonalData L) B.order s) {e j k : ℕ}
    (rev : Reversal L.order B.order s e j k) (fr : FreezeOutcome defaultPred e j (eventCross s e j k))
    (stable : let A := diagonalData L; let a := eventCross s e j k
      A.contains a=true → A.precedes (lowCode e,a)=true → A.precedes (a,highCode e)=true →
      A.precedes (a,markerCode e k)=false → (PredAt A a ↔ defaultPred e a=true)) : False := by
  obtain ⟨hj,hk,_,hb⟩ := rev
  let lo : (diagonalData L).Domain := ⟨_,lo_valid L e⟩
  let hi : (diagonalData L).Domain := ⟨_,hi_valid L e⟩
  let u : (diagonalData L).Domain := ⟨_,marker_valid L e j hj⟩
  let v : (diagonalData L).Domain := ⟨_,marker_valid L e k hk⟩
  have low : (diagonalData L).precedes (lo.val,u.val)=true := by
    simp [lo,u,arenaData,lowCode,markerCode,decode_addr,addrBefore,ae,az]
  have high : (diagonalData L).precedes (u.val,hi.val)=true := by
    simp [hi,u,arenaData,highCode,markerCode,decode_addr,addrBefore,ae,az]
  obtain ⟨ha,hl,hh,hk',sync⟩ := cross_constraint win lo hi u v low high hb
  have conflict := ((stable ha hl hh hk').symm.trans sync).trans (marker_opposes L hj fr)
  cases h : defaultPred e (eventCross s e j k) <;> simp [h] at conflict

end Astra349186
end

section
open OMA.S_mo_349186
namespace Astra349186

theorem arena_contradiction {L B : ComputableWellOrder} {s : History × Challenge → ℕ}
    (win : Winning natClock.order (diagonalData L) B.order s) {e j k : ℕ}
    (rev : Reversal L.order B.order s e j k) (fr : FreezeOutcome defaultPred e j (eventCross s e j k)) : False := by
  exact contrad_from_stability win rev fr (fun ha lo hi notLow =>
    stable_above rev.1 rev.2.1 rev.2.2.1 ha lo hi notLow fr)

theorem diagonal_lower (L B : ComputableWellOrder)
    (h : hasComputableWin natClock.order (diagonalData L) B.order) : L.orderType ≤ B.orderType := by
  by_contra! small
  obtain ⟨s,hs,win⟩ := h
  obtain ⟨e,h⟩ := simulation_event L B hs
  obtain ⟨j,k,rev,fr⟩ := h (required_reversal win e small)
  exact arena_contradiction win rev fr

end Astra349186
end


section
open OMA.S_mo_349186
namespace Astra349186.Five

def fiveData : OrderData := ⟨fun n => decide (n<5),fun p => decide (p.1 < p.2)⟩
def fiveClock : ComputableWellOrder where
  order := fiveData
  computableContains := Primrec.nat_lt.decide.to_comp.comp Computable.id (Computable.const 5)
  computablePrecedes := Primrec.nat_lt.decide.to_comp
  wellOrder := by
    have eq : fiveData.lt = (fun a b : fiveData.Domain => a.val < b.val) := by
      funext a b
      simp [OrderData.lt,fiveData]
    rw [eq]
    change IsWellOrder {n : ℕ // fiveData.contains n=true} (· < ·)
    infer_instance

def Free (c : ℕ) (h : History) := c<5 ∧ Ready c h

theorem free_cons {d c : ℕ} {h : History} (hh : Free c h) (hd : d<c)
    (tag : Bool) (z r : ℕ) : Free d (((c,tag,z),r)::h) := by
  refine ⟨hd.trans hh.1,?_⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl|hp
  · exact hd
  · exact hd.trans (hh.2 _ hp)

theorem stepA {A B : OrderData} {s} (win : Winning fiveClock.order A B s)
    {h c} (fh : Follows fiveClock.order A B s h) (hc : Free c h) (z : A.Domain) :
    B.contains (reply s h c true z.val) = true ∧ Follows fiveClock.order A B s (play s h c true z.val) := by
  let m : Challenge := (c,true,z.val)
  have hm : legalChallenge fiveClock.order A B h m=true := by
    apply (legal_iff ..).mpr
    exact ⟨decide_eq_true hc.1,fun r hr => decide_eq_true (hc.2 r hr),z.property⟩
  have hr := (win h fh).1 m hm
  exact ⟨hr,Follows.next fh hm hr⟩

theorem stepB {A B : OrderData} {s} (win : Winning fiveClock.order A B s)
    {h c} (fh : Follows fiveClock.order A B s h) (hc : Free c h) (z : B.Domain) :
    A.contains (reply s h c false z.val) = true ∧ Follows fiveClock.order A B s (play s h c false z.val) := by
  let m : Challenge := (c,false,z.val)
  have hm : legalChallenge fiveClock.order A B h m=true := by
    apply (legal_iff ..).mpr
    exact ⟨decide_eq_true hc.1,fun r hr => decide_eq_true (hc.2 r hr),z.property⟩
  have hr := (win h fh).1 m hm
  exact ⟨hr,Follows.next fh hm hr⟩

theorem matched_rel {A B : OrderData} {s h a b a' b'} (win : Winning fiveClock.order A B s)
    (fh : Follows fiveClock.order A B s h) (p : matched h a b) (q : matched h a' b') :
    A.precedes (a,a') = B.precedes (b,b') := by
  obtain ⟨r,hr,er⟩ := p
  obtain ⟨t,ht,et⟩ := q
  simpa [er,et] using pair_ascent (agrees_reachable win fh) r t hr ht

def PredAt (A : OrderData) (a : ℕ) :=
  ∃ v : A.Domain, A.precedes (v.val,a)=true ∧
    ∀ u : A.Domain, ¬(A.precedes (v.val,u.val)=true ∧ A.precedes (u.val,a)=true)

theorem pred_synch {A B : OrderData} {s} (win : Winning fiveClock.order A B s)
    {h a b} (fh : Follows fiveClock.order A B s h) (hc : Free 1 h) (p : matched h a b) :
    PredAt A a ↔ PredAt B b := by
  constructor
  · rintro ⟨v,hva,hv⟩
    obtain ⟨hb,fh'⟩ := stepA win fh hc v
    let v' : B.Domain := ⟨_,hb⟩
    have pv := matched_a s h 1 v.val
    refine ⟨v',(matched_rel win fh' pv (matched_old p)).symm.trans hva,?_⟩
    intro u hu
    obtain ⟨ha,fh''⟩ := stepB win fh' (free_cons hc (by decide : 0<1) _ _ _) u
    have pu := matched_b s (play s h 1 true v.val) 0 u.val
    exact hv ⟨_,ha⟩ ⟨(matched_rel win fh'' (matched_old pv) pu).trans hu.1,
      (matched_rel win fh'' pu (matched_old (matched_old p))).trans hu.2⟩
  · rintro ⟨v,hvb,hv⟩
    obtain ⟨ha,fh'⟩ := stepB win fh hc v
    let v' : A.Domain := ⟨_,ha⟩
    have pv := matched_b s h 1 v.val
    refine ⟨v',(matched_rel win fh' pv (matched_old p)).trans hvb,?_⟩
    intro u hu
    obtain ⟨hb,fh''⟩ := stepA win fh' (free_cons hc (by decide : 0<1) _ _ _) u
    have pu := matched_a s (play s h 1 false v.val) 0 u.val
    exact hv ⟨_,hb⟩ ⟨(matched_rel win fh'' (matched_old pv) pu).symm.trans hu.1,
      (matched_rel win fh'' pu (matched_old (matched_old p))).symm.trans hu.2⟩

def anchors (s : History × Challenge → ℕ) (_lo hi : ℕ) : History :=
  play s [] 4 true hi

def markImage (s : History × Challenge → ℕ) (lo hi m : ℕ) :=
  reply s (anchors s lo hi) 3 true m

def crossReply (s : History × Challenge → ℕ) (lo hi mJ mK : ℕ) :=
  reply s (play s (anchors s lo hi) 3 true mK) 2 false (markImage s lo hi mJ)


section
variable {α : Type*} [Primcodable α] {s : History × Challenge → ℕ}
theorem comp_anchors (hs : Computable s) {lo hi : α → ℕ} (_hl : Computable lo) (hh : Computable hi) :
    Computable (fun x => anchors s (lo x) (hi x)) :=
  comp_play hs (Computable.const []) 4 true hh

theorem comp_markImage (hs : Computable s) {lo hi j : α → ℕ}
    (hl : Computable lo) (hh : Computable hi) (hj : Computable j) :
    Computable (fun x => markImage s (lo x) (hi x) (j x)) :=
  comp_reply hs (comp_anchors hs hl hh) 3 true hj

theorem comp_crossReply (hs : Computable s) {lo hi j k : α → ℕ}
    (hl : Computable lo) (hh : Computable hi) (hj : Computable j) (hk : Computable k) :
    Computable (fun x => crossReply s (lo x) (hi x) (j x) (k x)) :=
  comp_reply hs (comp_play hs (comp_anchors hs hl hh) 3 true hk) 2 false (comp_markImage hs hl hh hj)

end
def eventImage (s : History × Challenge → ℕ) (e j : ℕ) :=
  markImage s (lowCode e) (highCode e) (markerCode e j)

def eventCross (s : History × Challenge → ℕ) (e j k : ℕ) :=
  crossReply s (lowCode e) (highCode e) (markerCode e j) (markerCode e k)

def Reversal (L B : OrderData) (s : History × Challenge → ℕ) (e j k : ℕ) :=
  L.contains j = true ∧ L.contains k = true ∧ L.precedes (j,k) = true ∧
  B.precedes (eventImage s e j,eventImage s e k) = false

def reversed (L B : OrderData) (s : History × Challenge → ℕ) (e j k : ℕ) : Bool :=
  L.contains j && L.contains k && L.precedes (j,k) && !(B.precedes (eventImage s e j,eventImage s e k))

theorem reversed_iff (L B : OrderData) (s e j k) : reversed L B s e j k = true ↔ Reversal L B s e j k := by
  simp [reversed,Reversal,and_assoc]

def inspectMove (L B : OrderData) (s : History × Challenge → ℕ) (e w : ℕ) : Option ℕ :=
  let j := w.unpair.1
  let k := w.unpair.2
  cond (reversed L B s e j k) (some (packet j k (eventCross s e j k))) none

theorem comp_inspectMove (L B : ComputableWellOrder) {s : History × Challenge → ℕ} (hs : Computable s) :
    Computable₂ (inspectMove L.order B.order s) := by
  let D := ℕ × ℕ
  have he : Computable (fun x : D => x.1) := Computable.fst
  have u : Computable (fun x : D => x.2.unpair) := Computable.unpair.comp Computable.snd
  have j := Computable.fst.comp u
  have k := Computable.snd.comp u
  have lo := compLow.comp he
  have hi := compHigh.comp he
  have mj := compMarker.comp he j
  have mk := compMarker.comp he k
  have bj := comp_markImage hs lo hi mj
  have bk := comp_markImage hs lo hi mk
  have cross := comp_crossReply hs lo hi mj mk
  have packetC := Primrec₂.natPair.to_comp.comp j (Primrec₂.natPair.to_comp.comp k cross)
  have dom := Primrec.and.to_comp.comp (L.computableContains.comp j) (L.computableContains.comp k)
  have hL := L.computablePrecedes.comp (j.pair k)
  have hB := Primrec.not.to_comp.comp (B.computablePrecedes.comp (bj.pair bk))
  have rev := Primrec.and.to_comp.comp (Primrec.and.to_comp.comp dom hL) hB
  exact (Computable.cond rev (Primrec.option_some.to_comp.comp packetC) (Computable.const none)).to₂

theorem simulation_event (L B : ComputableWellOrder) {s : History × Challenge → ℕ} (hs : Computable s) :
    ∃ e, (∃ j k, Reversal L.order B.order s e j k) →
      ∃ j k, Reversal L.order B.order s e j k ∧ FreezeOutcome defaultPred e j (eventCross s e j k) := by
  obtain ⟨e,applyEvent⟩ := search_self (inspectMove L.order B.order s) (comp_inspectMove L B hs)
  refine ⟨e,fun ⟨j,k,rev⟩ => ?_⟩
  have inw : inspectMove L.order B.order s e (Nat.pair j k) = some (packet j k (eventCross s e j k)) := by
    simp [inspectMove,(reversed_iff ..).mpr rev]
  obtain ⟨w,v,hv,ev⟩ := applyEvent ⟨_,_,inw⟩
  cases rr : reversed L.order B.order s e w.unpair.1 w.unpair.2 with
  | false => simp [inspectMove,rr] at hv
  | true =>
    have hp : packet w.unpair.1 w.unpair.2 (eventCross s e w.unpair.1 w.unpair.2) = v := by
      simpa [inspectMove,rr] using hv
    exact ⟨_,_,(reversed_iff ..).mp rr, freeze_of_output defaultPred (hp.symm ▸ ev)⟩


end Astra349186.Five
end

section
open OMA.S_mo_349186
namespace Astra349186.Five

private theorem anchor_follows {A B : OrderData} {s} (win : Winning fiveClock.order A B s)
    (lo hi : A.Domain) : Follows fiveClock.order A B s (anchors s lo.val hi.val) := by
  have h0 : Free 4 [] := by simp [Free,Ready]
  exact (stepA win .start h0 hi).2

private theorem anchor_ready (s lo hi) : Free 3 (anchors s lo hi) := by
  simp [Free,Ready,anchors,play]

theorem mark_domain {A B : OrderData} {s} (win : Winning fiveClock.order A B s)
    (lo hi m : A.Domain) : B.contains (markImage s lo.val hi.val m.val) = true :=
  (stepA win (anchor_follows win lo hi) (anchor_ready s lo.val hi.val) m).1

/-- A single upper anchor suffices. The reversed pair itself forces the crossed point above the lower marker. -/
theorem cross_constraint {A B : OrderData} {s} (win : Winning fiveClock.order A B s)
    (lo hi j k : A.Domain)
    (jh : A.precedes (j.val,hi.val)=true)
    (rev : B.precedes (markImage s lo.val hi.val j.val,markImage s lo.val hi.val k.val)=false) :
    let a := crossReply s lo.val hi.val j.val k.val
    A.contains a = true ∧ A.precedes (a,hi.val)=true ∧
    A.precedes (a,k.val)=false ∧ (PredAt A a ↔ PredAt A j.val) := by
  let h := anchors s lo.val hi.val
  let bj := markImage s lo.val hi.val j.val
  let bk := markImage s lo.val hi.val k.val
  have anchor := anchor_follows win lo hi
  have hc : Free 3 h := anchor_ready s lo.val hi.val
  have xj := stepA win anchor hc j
  have xk := stepA win anchor hc k
  have roomk : Free 2 (play s h 3 true k.val) := free_cons hc (by decide) _ _ _
  have cross := stepB win xk.2 roomk (⟨bj,xj.1⟩ : B.Domain)
  let hi' := reply s [] 4 true hi.val
  have phi : matched h hi.val hi' := matched_a ..
  have pj : matched (play s h 3 true j.val) j.val bj := matched_a ..
  have pk : matched (play s h 3 true k.val) k.val bk := matched_a ..
  have px : matched (play s (play s h 3 true k.val) 2 false bj) (crossReply s lo.val hi.val j.val k.val) bj := matched_b ..
  have higood := (matched_rel win xj.2 pj (matched_old phi)).symm.trans jh
  have rj : Free 1 (play s h 3 true j.val) := free_cons hc (by decide) _ _ _
  have rx : Free 1 (play s (play s h 3 true k.val) 2 false bj) := free_cons roomk (by decide) _ _ _
  exact ⟨cross.1,
    (matched_rel win cross.2 px (matched_old (matched_old phi))).trans higood,
    (matched_rel win cross.2 px (matched_old pk)).trans rev,
    (pred_synch win cross.2 rx px).trans (pred_synch win xj.2 rj pj).symm⟩

theorem required_reversal {L B : ComputableWellOrder} {s : History × Challenge → ℕ}
    (win : Winning fiveClock.order (diagonalData L) B.order s) (e : ℕ) (small : B.orderType < L.orderType) :
    ∃ j k, Reversal L.order B.order s e j k := by
  have im (j : L.order.Domain) : B.order.contains (eventImage s e j.val) = true :=
    mark_domain win ⟨_,lo_valid L e⟩ ⟨_,hi_valid L e⟩ ⟨_,marker_valid L e j.val j.property⟩
  obtain ⟨j,k,hjk,rev⟩ := reversal_exists L B small (eventImage s e) im
  exact ⟨j.val,k.val,j.property,k.property,hjk,rev⟩

theorem contrad_from_stability {L B : ComputableWellOrder} {s : History × Challenge → ℕ}
    (win : Winning fiveClock.order (diagonalData L) B.order s) {e j k : ℕ}
    (rev : Reversal L.order B.order s e j k) (fr : FreezeOutcome defaultPred e j (eventCross s e j k))
    (stable : let A := diagonalData L; let a := eventCross s e j k
      A.contains a=true → A.precedes (lowCode e,a)=true → A.precedes (a,highCode e)=true →
      A.precedes (a,markerCode e k)=false → (PredAt A a ↔ defaultPred e a=true)) : False := by
  obtain ⟨hj,hk,_,hb⟩ := rev
  let lo : (diagonalData L).Domain := ⟨_,lo_valid L e⟩
  let hi : (diagonalData L).Domain := ⟨_,hi_valid L e⟩
  let u : (diagonalData L).Domain := ⟨_,marker_valid L e j hj⟩
  let v : (diagonalData L).Domain := ⟨_,marker_valid L e k hk⟩
  have low : (diagonalData L).precedes (lo.val,v.val)=true := by
    simp [lo,v,arenaData,lowCode,markerCode,decode_addr,addrBefore,ae,az]
  have high : (diagonalData L).precedes (u.val,hi.val)=true := by
    simp [hi,u,arenaData,highCode,markerCode,decode_addr,addrBefore,ae,az]
  obtain ⟨ha,hh,hk',sync⟩ := cross_constraint win lo hi u v high hb
  let x : (diagonalData L).Domain := ⟨eventCross s e j k,ha⟩
  letI : IsWellOrder (diagonalData L).Domain (diagonalData L).lt := (presentedArena L).wellOrder
  have vl : (diagonalData L).lt lo v := low
  have xv : ¬(diagonalData L).lt x v := by
    change ¬(diagonalData L).precedes (x.val,v.val)=true
    rw [show (diagonalData L).precedes (x.val,v.val)=false from hk'];decide
  have hl : (diagonalData L).lt lo x := by
    rcases trichotomous_of (diagonalData L).lt v x with vx|eq|xv'
    · exact _root_.trans vl vx
    · exact eq ▸ vl
    · exact (xv xv').elim
  have conflict := ((stable ha hl hh hk').symm.trans sync).trans (marker_opposes L hj fr)
  cases h : defaultPred e (eventCross s e j k) <;> simp [h] at conflict

theorem arena_contradiction {L B : ComputableWellOrder} {s : History × Challenge → ℕ}
    (win : Winning fiveClock.order (diagonalData L) B.order s) {e j k : ℕ}
    (rev : Reversal L.order B.order s e j k) (fr : FreezeOutcome defaultPred e j (eventCross s e j k)) : False := by
  exact contrad_from_stability win rev fr (fun ha lo hi notLow =>
    stable_above rev.1 rev.2.1 rev.2.2.1 ha lo hi notLow fr)

/-- Every winning computable target for the diagonal order has at least
the type of the supplied source order. -/
theorem diagonal_lower (L B : ComputableWellOrder)
    (h : hasComputableWin fiveClock.order (diagonalData L) B.order) : L.orderType ≤ B.orderType := by
  by_contra! small
  obtain ⟨s,hs,win⟩ := h
  obtain ⟨e,h⟩ := simulation_event L B hs
  obtain ⟨j,k,rev,fr⟩ := h (required_reversal win e small)
  exact arena_contradiction win rev fr


theorem type_five : fiveClock.orderType = 5 := by
  letI := fiveClock.wellOrder
  let equiv : fiveClock.order.Domain ≃ Fin 5 :=
    {toFun := fun a => ⟨a.val,of_decide_eq_true a.property⟩
     invFun := fun i => ⟨i.val,decide_eq_true i.isLt⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl}
  let rel : fiveClock.order.lt ≃r (fun a b : Fin 5 => a < b) :=
    ⟨equiv,by intro a b; change (a.val<b.val) ↔ decide (a.val<b.val)=true; simp⟩
  exact rel.ordinalType_congr.trans (Ordinal.type_fin 5)

end Astra349186.Five
end

section
open OMA.S_mo_349186
namespace Astra349186.Five

theorem cofinal :
    ∀ b : Ordinal, b < churchKleene → ∃ B : ComputableWellOrder,
      b < B.orderType ∧ B.orderType < churchKleene ∧ unsimplifiable fiveClock B := by
  exact fixed_clock_reduction fiveClock (fun L => ⟨presentedArena L, fun B win => diagonal_lower L B win⟩)

theorem five_exact : ∃ X : ComputableWellOrder, X.orderType = 5 ∧
    ∀ b : Ordinal, b < churchKleene → ∃ B : ComputableWellOrder,
      b < B.orderType ∧ B.orderType < churchKleene ∧ unsimplifiable X B :=
  ⟨fiveClock,type_five,cofinal⟩

end Astra349186.Five
end

theorem OMA.solution : type_of% @OMA.S_mo_349186.main :=
  ⟨Astra349186.Five.fiveClock, Astra349186.Five.cofinal⟩
