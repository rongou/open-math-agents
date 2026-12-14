import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2`

Verified kernel-checked V16 Trie-LRAT refutation (1544 original clauses, 258
learned clauses, 9088 unit-propagation hints, max 85 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

-- Generic 16-way node (zero arithmetic!)
private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

-- 3-level 16-way optional trie (maps H × H × H → β with default d)
private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

-- Assignment trie: Val records forced polarity for each (a, b, c)
private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

-- Clause trie: maps Cid → Option (List Lit)
private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

-- Original base clause specs using H directly
private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private def initClauses : List (List Lit) := [[N I J K], [N J K L], [P G I J], [P K L M], [N Q R S,N M O Q], [N Q R S], [P I L O], [P B D E], [P O R S], [P I L Q], [P E F G], [N R S T,N J K M], [P R S T]]

private def sp0 : List (OrigSpec) := [
  .m1F A B D E, .m3T A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m3T A B D I,
  .m1F A B D L, .m3F A B D L, .m1F A B E F, .m1T A B E G, .m3T A B E G, .m1T A B E J, .m1T A B F G, .m1F A B F I,
  .m3T A B F J, .m3F A B L M, .m1F A D E F, .m3F A D E F, .m3F A D E I, .m2T A D E J, .m3T A D E J, .m2F A D E L,
  .m3F A D E L, .m1T A D F G, .m2T A D F G, .m1F A D F I, .m3T A D F I, .m1F A D F J, .m3F A D F L, .m3F A D F M
]
private def sp1 : List (OrigSpec) := [
  .m1F A D G I, .m1T A D I J, .m3F A D I L, .m3T A E F G, .m1T A E G J, .m3T A E G J, .m3T A E I J, .m3F A E J L,
  .m3F A F G I, .m3T A F I J, .m3F A F I L, .m3F A F I M, .m3F A F J L, .m3T A G I J, .m3T B D E F, .m1T B D E G,
  .m2T B D E G, .m3T B D E G, .m1T B D E I, .m3T B D E I, .m1T B D E J, .m3T B D E K, .m1T B D F G, .m3T B D F G,
  .m1F B D F I, .m1T B D F I, .m3F B D F I, .m3T B D F I, .m1F B D F J, .m2F B D F L, .m2T B D F L, .m3F B D F L
]
private def sp2 : List (OrigSpec) := [
  .m3T B D F L, .m3F B D F Q, .m3F B D G I, .m1T B D G J, .m3F B D G L, .m1T B D I J, .m3T B D I J, .m1F B D I L,
  .m2F B D I L, .m3F B D I L, .m2T B D J K, .m2T B E F G, .m3T B E F G, .m3T B E F J, .m2F B E G I, .m1F B E G J,
  .m3T B E G J, .m3T B E I J, .m3T B F G J, .m2F B F I L, .m3F B F I L, .m1T B G I J, .m3T B G I J, .m2F B G I L,
  .m3F B G I L, .m3F B G J L, .m3T B G J O, .m3F B L M Q, .m2T D E F G, .m3T D E F G, .m1F D E F I, .m1T D E F I
]
private def sp3 : List (OrigSpec) := [
  .m2F D E F I, .m3F D E F I, .m2F D E F J, .m3F D E F J, .m1F D E F L, .m2F D E F L, .m3F D E F L, .m2F D E F M,
  .m1F D E G I, .m1T D E G I, .m2F D E G I, .m3T D E G I, .m3T D E G K, .m1F D E I L, .m2F D E I L, .m3F D E I L,
  .m3F D E I M, .m2T D E J K, .m2F D E L M, .m1F D F G I, .m2F D F G I, .m3F D F G I, .m1F D F G J, .m2F D F G J,
  .m2T D F G J, .m3F D F G J, .m3F D F G L, .m2T D F G O, .m2T D F I K, .m1F D F I L, .m2F D F I L, .m2T D F I L
]
private def sp4 : List (OrigSpec) := [
  .m3F D F I L, .m3F D F I M, .m1F D F K L, .m2F D F L M, .m3F D F L M, .m1F D F L O, .m2F D F L S, .m3F D F L S,
  .m2T D G I J, .m3T D G I J, .m1T D G I K, .m2F D G I L, .m3F D G I L, .m1F D G J K, .m2T D G J K, .m3T D G J K,
  .m1F D G J L, .m2F D I J K, .m3F D I J K, .m2F D I J L, .m1F D I L M, .m2F D I L M, .m2T D I L M, .m3F D I L M,
  .m2F D I L S, .m3F D I L S, .m3T D K M Q, .m3F D L M O, .m1F D L M Q, .m3F D L M Q, .m3F D L M R, .m3F D L M S
]
private def sp5 : List (OrigSpec) := [
  .m2F D L Q R, .m3F D L Q R, .m2F D L Q S, .m1T E F G I, .m1T E F G J, .m2T E F G J, .m3T E F G J, .m2T E F G K,
  .m2T E F G O, .m3T E F G O, .m1T E F I J, .m2T E F I J, .m3T E F I J, .m1F E F I L, .m1T E F I L, .m2F E F I L,
  .m3F E F I L, .m1T E F I M, .m2T E F I O, .m1F E F J K, .m2T E F J K, .m3T E F J K, .m3F E F J L, .m2T E F J O,
  .m1T E F K O, .m1T E F L Q, .m2T E F L Q, .m1T E G I J, .m2T E G I J, .m3T E G I J, .m1T E G I K, .m2F E G I L
]
private def sp6 : List (OrigSpec) := [
  .m3F E G I L, .m1F E G I M, .m3T E G I M, .m2T E G J K, .m3F E G J K, .m2F E G J L, .m3F E G J L, .m1F E G J O,
  .m2T E G J O, .m3T E G J O, .m2T E G K O, .m3T E G K O, .m2F E I J K, .m3F E I J K, .m2F E I J L, .m2T E I J O,
  .m3T E I J O, .m2T E I K O, .m2T E I L M, .m3F E I L M, .m2T E I L O, .m2T E I M O, .m3F E J K M, .m2T E J K O,
  .m3F E J K O, .m3T E J K O, .m1T E J L M, .m3T E K L M, .m3T E K M Q, .m3F E L M Q, .m3T E O Q R, .m3T F G I J
]
private def sp7 : List (OrigSpec) := [
  .m1F F G I L, .m2F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m1F F G I O, .m3F F G I O,
  .m2F F G J L, .m3T F G J O, .m2F F G K L, .m2F F G L M, .m3F F G L M, .m3T F G M O, .m1F F G O Q, .m2F F I J K,
  .m1T F I J L, .m2F F I J L, .m2T F I J O, .m3T F I J O, .m3F F I K O, .m2F F I L M, .m2T F I L M, .m3F F I L M,
  .m3T F I L M, .m2T F I L O, .m2T F I L Q, .m3T F I L Q, .m2F F I L S, .m3F F I L S, .m1F F J K O, .m3F F J K Q
]
private def sp8 : List (OrigSpec) := [
  .m1F F L M Q, .m3F F L M Q, .m3F F L M R, .m3F F L M S, .m2F F L Q R, .m3T F O Q R, .m2F G I J K, .m1T G I J L,
  .m1T G I J O, .m2T G I J O, .m3T G I J O, .m1T G I J R, .m1F G I K L, .m2T G I K O, .m3T G I L M, .m2T G I L O,
  .m2T G I M O, .m2T G I M Q, .m2F G J K L, .m3F G J K L, .m2F G J K M, .m3F G J K M, .m1F G J K O, .m2T G J K O,
  .m3T G J K O, .m3T G J K Q, .m3T G J K R, .m1T G J L M, .m3T G J L M, .m2T G J M O, .m3T G J M R, .m1T G K L M
]
private def sp9 : List (OrigSpec) := [
  .m3T G K L M, .m1F G K M O, .m2T G K M O, .m1T G K M Q, .m1T G K M R, .m2T G K Q R, .m3T G K Q R, .m3T G O Q R,
  .m2F I J K L, .m3F I J K L, .m2F I J K M, .m3F I J K M, .m1F I J K O, .m3F I J K O, .m1F I J K Q, .m2F I J L Q,
  .m1F I J M Q, .m2F I J M Q, .m1F I J O Q, .m3F I J O S, .m2T I K L M, .m2F I K Q R, .m2F I K Q S, .m3F I K Q S,
  .m1F I L M O, .m2T I L M O, .m3F I L M O, .m1F I L M Q, .m2T I L M Q, .m3F I L M Q, .m3F I L M S, .m3F I L R S
]
private def sp10 : List (OrigSpec) := [
  .m3F I M O Q, .m2F I M Q R, .m3F I M Q R, .m3T I M Q R, .m2F I M Q S, .m3F I M Q S, .m2F I M R S, .m3F I M R T,
  .m2F I M S T, .m3T I O Q R, .m1F J K M Q, .m3T J K Q R, .m2T J M Q R, .m2T J M Q T, .m3T J O Q R, .m3T J O R S,
  .m1T K L M R, .m3T K L M R, .m1T K L Q R, .m2T K L Q R, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R, .m3T K M Q T,
  .m2T K M S T, .m1T K O Q R, .m3T K O Q R, .m2F K Q S T, .m1F L M O Q, .m1F L M Q R, .m2F L M Q R, .m2T L M Q R
]
private def sp11 : List (OrigSpec) := [
  .m3F L M Q R, .m1F L M Q S, .m3T L M Q S, .m2F L M R S, .m3F L M R S, .m3F L M R T, .m2F L M S T, .m3F L M S T,
  .m1F L Q R S, .m2F L Q R S, .m3F L Q R S, .m3F L Q R T, .m2F L Q S T, .m3F L Q S T, .m2T L R S T, .m1T M O Q R,
  .m3T M O Q R, .m3T M O Q S, .m2T M O R S, .m2F M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m3F M Q S T,
  .m2T M R S T, .m3T M R S T, .m2F O Q R S, .m3F O Q R S, .m2T O R S T, .m3T O R S T, .m1F Q R S T, .k5 A B D E F
]
private def sp12 : List (OrigSpec) := [
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J,
  .k5 A B D F L, .k5 A B D G J, .k5 A B D G O, .k5 A B D I J, .k5 A B D L M, .k5 A B E F G, .k5 A B E G J, .k5 A B E G K,
  .k5 A B E G O, .k5 A B E I J, .k5 A B E J O, .k5 A B E K O, .k5 A B F G J, .k5 A B F G O, .k5 A B F I J, .k5 A B F I K,
  .k5 A B F L M, .k5 A B G I J, .k5 A B G J O, .k5 A B G K O, .k5 A B I J O, .k5 A B J K O, .k5 A D E G J, .k5 A D E G O
]
private def sp13 : List (OrigSpec) := [
  .k5 A D E I J, .k5 A D E I K, .k5 A D E J O, .k5 A D E K O, .k5 A D F G J, .k5 A D F G O, .k5 A D F I J, .k5 A D F I K,
  .k5 A D F J K, .k5 A D G I J, .k5 A D G J O, .k5 A D I J O, .k5 A D J K O, .k5 A D J O T, .k5 A E F G O, .k5 A E F I J,
  .k5 A E F I Q, .k5 A E F J O, .k5 A E G I J, .k5 A E G J O, .k5 A E G K O, .k5 A E I J O, .k5 A E J K O, .k5 A F G J O,
  .k5 A F G K O, .k5 A F I J O, .k5 A F I L O, .k5 A F J K O, .k5 A G I J O, .k5 A G I L O, .k5 A G J K O, .k5 A G J K Q
]
private def sp14 : List (OrigSpec) := [
  .k5 B D E F G, .k5 B D E F I, .k5 B D E F L, .k5 B D E F O, .k5 B D E G J, .k5 B D E G K, .k5 B D E G M, .k5 B D E G O,
  .k5 B D E I J, .k5 B D E I K, .k5 B D E J K, .k5 B D E J O, .k5 B D E K O, .k5 B D E L M, .k5 B D E L O, .k5 B D E L Q,
  .k5 B D E M O, .k5 B D F G J, .k5 B D F G O, .k5 B D F I J, .k5 B D F I K, .k5 B D F I M, .k5 B D F I O, .k5 B D F J O,
  .k5 B D F K O, .k5 B D F L M, .k5 B D F L O, .k5 B D F L Q, .k5 B D G I J, .k5 B D G J K, .k5 B D G J O, .k5 B D G K O
]
private def sp15 : List (OrigSpec) := [
  .k5 B D I J O, .k5 B D I K O, .k5 B D I L O, .k5 B D I M O, .k5 B D J K O, .k5 B D J M O, .k5 B D K O T, .k5 B E F G J,
  .k5 B E F G O, .k5 B E F I J, .k5 B E F J O, .k5 B E F L Q, .k5 B E G I J, .k5 B E G J K, .k5 B E G J O, .k5 B E G K O,
  .k5 B E G K Q, .k5 B E I J O, .k5 B E I L O, .k5 B E I M R, .k5 B E J K O, .k5 B F G I J, .k5 B F G J O, .k5 B F I J O,
  .k5 B F I L O, .k5 B F I M O, .k5 B F J K O, .k5 B G I J O, .k5 B G I L O, .k5 B G J K O, .k5 B G O Q S, .k5 B I J Q R
]
private def sp16 : List (OrigSpec) := [
  .k5 D E G K O, .k5 D F G I J, .k5 D F G J O, .k5 D F G K O, .k5 D F G L O, .k5 D F I J M, .k5 D F I J O, .k5 D F I J Q,
  .k5 D F I L O, .k5 D F J K O, .k5 D F J L O, .k5 D G I J O, .k5 D G I K O, .k5 D G I L O, .k5 D G I M Q, .k5 D G J K O,
  .k5 D G K Q R, .k5 D I K Q R, .k5 D I K Q S, .k5 D I L M O, .k5 D I L M Q, .k5 D I L O Q, .k5 D I L Q R, .k5 D J K Q R,
  .k5 D J M Q R, .k5 D K L M Q, .k5 D K Q S T, .k5 D L M Q T, .k5 D L M S T, .k5 E F G I J, .k5 E F G J K, .k5 E F G J O
]
private def sp17 : List (OrigSpec) := [
  .k5 E F G K O, .k5 E F G L O, .k5 E F G M O, .k5 E F G M Q, .k5 E F G Q R, .k5 E F I J O, .k5 E F I K O, .k5 E F I L M,
  .k5 E F I L O, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R, .k5 E F J K O, .k5 E F J L O, .k5 E F J M O, .k5 E F K Q R,
  .k5 E F L M Q, .k5 E F M Q S, .k5 E F Q S T, .k5 E G I J O, .k5 E G I K O, .k5 E G I L M, .k5 E G I L O, .k5 E G I M O,
  .k5 E G I M R, .k5 E G J K O, .k5 E G J K Q, .k5 E G K O Q, .k5 E G K Q R, .k5 E G M Q R, .k5 E G O Q S, .k5 E G R S T
]
private def sp18 : List (OrigSpec) := [
  .k5 E I L M O, .k5 E I L M Q, .k5 E I L Q R, .k5 E I M Q R, .k5 E I M R T, .k5 E J K O T, .k5 E J K Q R, .k5 E J K Q S,
  .k5 E J K S T, .k5 E J M Q R, .k5 E J O R S, .k5 E J O S T, .k5 E K L M Q, .k5 E K M Q R, .k5 E K M Q T, .k5 E K O Q S,
  .k5 E K Q S T, .k5 E O Q S T, .k5 E O R S T, .k5 F I K Q R, .k5 F I L M O, .k5 F I L M Q, .k5 F I L Q R, .k5 F I L S T,
  .k5 F I M Q R, .k5 F I M Q T, .k5 F J K Q R, .k5 F J M Q R, .k5 F K M Q T, .k5 F L M Q S, .k5 F L R S T, .k5 F O Q S T
]
private def sp19 : List (OrigSpec) := [
  .k5 F O R S T, .k5 G I J M Q, .k5 G I J Q T, .k5 G I K Q R, .k5 G I L M O, .k5 G I L M Q, .k5 G I L Q R, .k5 G I L Q S,
  .k5 G I L Q T, .k5 G I M Q R, .k5 G I M Q T, .k5 G I M S T, .k5 G I R S T, .k5 G J K O T, .k5 G J K Q R, .k5 G J K Q T,
  .k5 G J K S T, .k5 G J L M O, .k5 G J L M Q, .k5 G J M Q R, .k5 G J M Q T, .k5 G J O Q S, .k5 G J O S T, .k5 G J Q R T,
  .k5 G J Q S T, .k5 G J R S T, .k5 G K L M O, .k5 G K L M Q, .k5 G K L M S, .k5 G K M Q R, .k5 G K M Q T, .k5 G K O Q S
]
private def sp20 : List (OrigSpec) := [
  .k5 G K O R S, .k5 G K Q R T, .k5 G K Q S T, .k5 G K R S T, .k5 G M O Q S, .k5 G O Q S T, .k5 G O R S T, .k5 I K L M Q,
  .k5 I K L M R, .k5 I K L M S, .k5 I L M Q R, .k5 I L M Q S, .k5 I L O Q S, .k5 I L Q S T, .k5 I M R S T, .k5 I O Q S T,
  .k5 I O R S T, .k5 J K O Q S, .k5 J K Q R T, .k5 J K Q S T, .k5 J K R S T, .k5 J M Q S T, .k5 J O Q S T, .k5 J O R S T,
  .k5 K L M Q R, .k5 K L M Q S, .k5 K L M Q T, .k5 K L M S T, .k5 K L R S T, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T
]
private def sp21 : List (OrigSpec) := [
  .k5 K O Q S T, .k5 K O R S T, .k5 M O Q S T, .k5 M O R S T, .k6 A B D F G I, .k6 A B D F I L, .k6 A B D F I S, .k6 A B D F J L,
  .k6 A B D F L M, .k6 A B D F L Q, .k6 A B D F L S, .k6 A B D F M Q, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O R, .k6 A B D F Q R,
  .k6 A B D F Q S, .k6 A B D F S T, .k6 A B D G I L, .k6 A B D G L M, .k6 A B D I K M, .k6 A B D I L M, .k6 A B D I L S, .k6 A B D I M Q,
  .k6 A B D I M S, .k6 A B D I R S, .k6 A B D I S T, .k6 A B D L M O, .k6 A B D L M Q, .k6 A B D L M R, .k6 A B D L M S, .k6 A B D L Q R
]
private def sp22 : List (OrigSpec) := [
  .k6 A B D L Q S, .k6 A B D L R S, .k6 A B D L S T, .k6 A B D M Q R, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B E F I L,
  .k6 A B E F L M, .k6 A B E F L S, .k6 A B E G I L, .k6 A B E I K L, .k6 A B E I M Q, .k6 A B E J O R, .k6 A B F G I L, .k6 A B F I L M,
  .k6 A B F L S T, .k6 A B F M S T, .k6 A B F Q R S, .k6 A B I J K L, .k6 A B L M O Q, .k6 A B L M R S, .k6 A B L Q R S, .k6 A B L Q S T,
  .k6 A B M Q R S, .k6 A D E F I L, .k6 A D E F L M, .k6 A D F G I L, .k6 A D F G K L, .k6 A D F I L M, .k6 A D F I L S, .k6 A D F I M Q
]
private def sp23 : List (OrigSpec) := [
  .k6 A D F J K L, .k6 A D F K Q S, .k6 A D F L M Q, .k6 A D F L M S, .k6 A D F L S T, .k6 A D F M S T, .k6 A D F Q R S, .k6 A D G I L M,
  .k6 A D G J K L, .k6 A D I J K L, .k6 A D I L M S, .k6 A D I L S T, .k6 A D I M Q S, .k6 A D L M O Q, .k6 A D L M O R, .k6 A D L M Q S,
  .k6 A D L M R S, .k6 A D L M S T, .k6 A D L Q R S, .k6 A D L Q S T, .k6 A D M Q R S, .k6 A E F L M S, .k6 A E F L S T, .k6 A E G I L M,
  .k6 A E G J K L, .k6 A E I L S T, .k6 A E L M Q S, .k6 A E L Q R S, .k6 A E L Q S T, .k6 A F G I L M, .k6 A F G I L S, .k6 A F G J K L
]
private def sp24 : List (OrigSpec) := [
  .k6 A F I J K L, .k6 A F I L M S, .k6 A F I L S T, .k6 A F I M Q S, .k6 A F I M R S, .k6 A F I M S T, .k6 A F L M Q S, .k6 A F L M R S,
  .k6 A F L Q R S, .k6 A F L Q R T, .k6 A F L Q S T, .k6 A F M Q R S, .k6 A G I L R S, .k6 A G I L S T, .k6 A I J K Q S, .k6 A I J L M S,
  .k6 A L M Q R S, .k6 A L M Q S T, .k6 B D F G I L, .k6 B D F I L M, .k6 B D F I L S, .k6 B D F J K L, .k6 B D F L M Q, .k6 B D F L M S,
  .k6 B D F L M T, .k6 B D F L Q R, .k6 B D F L Q S, .k6 B D F L R T, .k6 B D F L S T, .k6 B D F M R S, .k6 B D F M S T, .k6 B D G I L M
]
private def sp25 : List (OrigSpec) := [
  .k6 B D G I L S, .k6 B D G I Q S, .k6 B D G J K L, .k6 B D I J K L, .k6 B D I L M S, .k6 B D I L S T, .k6 B D I M R S, .k6 B D I M S T,
  .k6 B D I Q R S, .k6 B D L M O Q, .k6 B D L M Q S, .k6 B D L M R S, .k6 B D L M R T, .k6 B D L M S T, .k6 B D L Q R S, .k6 B D L Q S T,
  .k6 B D M Q R S, .k6 B D M Q S T, .k6 B E F L M Q, .k6 B E F L R S, .k6 B E F L S T, .k6 B E G M Q S, .k6 B E I J K L, .k6 B E I K Q S,
  .k6 B E I L M S, .k6 B F I J K L, .k6 B F L M R S, .k6 B F L Q R S, .k6 B F L Q R T, .k6 B F L Q S T, .k6 B F M Q R S, .k6 B G I L R S
]
private def sp26 : List (OrigSpec) := [
  .k6 B L M Q R S, .k6 D E F I K L, .k6 D E F I L M, .k6 D E F I L R, .k6 D E F I L S, .k6 D E F I M Q, .k6 D E F I O R, .k6 D E F I Q S,
  .k6 D E F J K L, .k6 D E F J M Q, .k6 D E F L M Q, .k6 D E F L M S, .k6 D E F L R S, .k6 D E F L S T, .k6 D E F M S T, .k6 D E G I K L,
  .k6 D E G I L M, .k6 D E G I L S, .k6 D E G I L T, .k6 D E G J K L, .k6 D E G J O R, .k6 D E I J K L, .k6 D E I L R S, .k6 D E I L R T,
  .k6 D E I L S T, .k6 D E I M Q S, .k6 D E I M R S, .k6 D E J K L R, .k6 D E J K M Q, .k6 D E J K M R, .k6 D E J K M T, .k6 D E J M R S
]
private def sp27 : List (OrigSpec) := [
  .k6 D E K L R S, .k6 D E L M O R, .k6 D E L M R S, .k6 D E L M S T, .k6 D E L Q R S, .k6 D E L Q S T, .k6 D E M Q S T, .k6 D F G I L M,
  .k6 D F G I L S, .k6 D F G I L T, .k6 D F G I M Q, .k6 D F G I O R, .k6 D F G J K L, .k6 D F G M Q S, .k6 D F I J K L, .k6 D F I K Q S,
  .k6 D F I L M S, .k6 D F I L S T, .k6 D F I M Q S, .k6 D F I M R S, .k6 D F I M S T, .k6 D F I Q R S, .k6 D F J K O R, .k6 D F J K Q S,
  .k6 D F J M Q S, .k6 D F K Q R S, .k6 D F L M Q R, .k6 D F L M Q S, .k6 D F L M R S, .k6 D F L M S T, .k6 D F L Q R S, .k6 D F L Q R T
]
private def sp28 : List (OrigSpec) := [
  .k6 D F L Q S T, .k6 D F M Q R S, .k6 D G L M Q S, .k6 D I J K O R, .k6 D I J K Q S, .k6 D I J L M S, .k6 D I J M Q S, .k6 D I L M S T,
  .k6 D I M Q R S, .k6 D L M Q R S, .k6 D L M Q S T, .k6 E F I J K L, .k6 E F I L M S, .k6 E F L Q R S, .k6 E F L Q R T, .k6 E G I L M S,
  .k6 E I L M S T, .k6 E L M Q R S, .k6 F G I K O R, .k6 F G I K Q S, .k6 F G I L M S, .k6 F G I L R S, .k6 F G I L S T, .k6 F G I M Q S,
  .k6 F G I M R S, .k6 F G I Q R S, .k6 F G L M Q S, .k6 F G L M R S, .k6 F G L Q R S, .k6 F G M Q S T, .k6 F I J K Q S, .k6 F I J L M Q
]
private def sp29 : List (OrigSpec) := [
  .k6 F I J L M S, .k6 F I J M Q S, .k6 F I J M R S, .k6 F I L M Q R, .k6 F I L M R T, .k6 F I L M S T, .k6 F L M Q R S, .k6 F L M Q S T,
  .k6 G I L M S T, .k6 G J M Q S T, .k6 I J K L R S, .k6 I J K M O R, .k6 I J K M R S, .k6 I J K M R T, .k6 I J K M S T, .k6 I J K Q R S,
  .k6 I J L M S T, .k6 I J L Q R S, .k6 I J M Q R S, .k6 I J M Q S T, .k6 I L M Q R S, .j44 A G B E B D, .j44 A G D F B E, .j44 A I B D E F,
  .j44 A I B D E G, .j44 A I B D F G, .j44 A I B F E G, .j44 A I D E B G, .j44 A I D F B E, .j44 A I D F B G, .j35 A I D B E F, .j35 A I D B E G
]
private def sp30 : List (OrigSpec) := [
  .j35 A I F B D F, .j35 A I F B D G, .j35 A I F B E G, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B F E G, .j44 A J D E B G, .j44 A J D F B E,
  .j44 A J D F B G, .j44 A J D F E G, .j44 A J D G B E, .j44 A J D I B G, .j44 A J D I E F, .j44 A J D I E G, .j44 A J E F B G, .j44 A J F G B D,
  .j44 A J F G B E, .j44 A J F I B D, .j44 A J F I B E, .j44 A J G I B D, .j44 A J G I B E, .j35 A J F B D G, .j35 A J I B D F, .j44 A L B D E F,
  .j44 A L B D E I, .j44 A L B D G I, .j44 A L B D G J, .j44 A L B F D G, .j44 A L B F E G, .j44 A L D F E G, .j44 A L D F G I, .j35 A L B B D I
]
private def sp31 : List (OrigSpec) := [
  .j35 A L B D F I, .j35 A L B D I K, .j35 A L B E F J, .j35 A L B E G I, .j35 A L D B D I, .j35 A L D B E F, .j35 A L D B E I, .j35 A L D B F I,
  .j35 A L D B G I, .j35 A L D B G J, .j35 A L D E F I, .j35 A L D E G I, .j35 A L D E G J, .j35 A L D F G I, .j35 A L D I J K, .j35 A L E B D F,
  .j35 A L E B D I, .j35 A L F B D G, .j35 A L F B D I, .j35 A L F B D J, .j35 A L F B E G, .j35 A L F B E I, .j35 A L F B E J, .j35 A L F B G I,
  .j35 A L F D E I, .j35 A L F D G I, .j35 A L F D I K, .j44 A M B D E J, .j44 A M D E G J, .j44 A M D L G J, .j44 A M E F G J, .j35 A M B D F L
]
private def sp32 : List (OrigSpec) := [
  .j35 A M B D I L, .j35 A M B E G K, .j35 A M D E F L, .j35 A M D F I L, .j35 A M D G I L, .j35 A M F B D L, .j35 A M F D G L, .j35 A M F D I L,
  .j35 A M F E G L, .j35 A M F G I L, .j35 A M L B D F, .j35 A M L B D I, .j35 A M L B D J, .j35 A M L B D K, .j35 A M L B F G, .j35 A M L D F I,
  .j35 A M L D J K, .j35 A M L E G I, .j35 A M L F G I, .j35 A M L G J K, .j35 A M L I J K, .j44 B I D F E G, .j44 B J D E E G, .j44 B J D F E G,
  .j44 B J D I E F, .j44 B J D I E G, .j44 B J F I E G, .j35 B J I D F G, .j44 B K D E G J, .j44 B K D F G I, .j44 B K D F G J, .j44 B K D I G J
]
private def sp33 : List (OrigSpec) := [
  .j44 B K F I E J, .j44 B L D E E I, .j44 B L D E E J, .j44 B L D E G I, .j44 B L D E G J, .j44 B L D F E I, .j44 B L D F E J, .j44 B L D F E K,
  .j44 B L D F G I, .j44 B L D F G J, .j44 B L D F G K, .j44 B L D F J K, .j35 B L D E F I, .j35 B L D E F J, .j35 B L D E F K, .j35 B L D E G I,
  .j35 B L D E G J, .j35 B L D E G K, .j35 B L D E J K, .j35 B L D F G I, .j35 B L D F G K, .j35 B L D F J K, .j35 B L D G I K, .j35 B L D G J K,
  .j35 B L D I J K, .j35 B L F D G I, .j35 B L F E G I, .j44 B M D E G J, .j44 B M D E J K, .j44 B M D F G J, .j44 B M D F G K, .j44 B M D F J K
]
private def sp34 : List (OrigSpec) := [
  .j44 B M D G E J, .j44 B M D G E K, .j44 B M D G J K, .j44 B M D I E K, .j44 B M D I G J, .j44 B M D I G K, .j44 B M D L E F, .j44 B M D L E J,
  .j44 B M D L E K, .j44 B M D L G J, .j44 B M D L G K, .j44 B M D L J K, .j44 B M E F G J, .j44 B M E I F J, .j44 B M E I G J, .j44 B M E I G K,
  .j44 B M F G E K, .j44 B M F I E K, .j44 B M F L D I, .j35 B M D E F L, .j35 B M D E J K, .j35 B M D F I L, .j35 B M D G J K, .j35 B M F D I L,
  .j35 B M F E G L, .j35 B M L D F I, .j35 B M L D G I, .j35 B M L D I K, .j35 B M L D I L, .j35 B M L D J K, .j35 B M L E F J, .j35 B M L E G I
]
private def sp35 : List (OrigSpec) := [
  .j35 B M L E G J, .j35 B M L E G K, .j35 B M L F G I, .j35 B M L F J K, .j35 B M L G J K, .j35 B M L I J K, .j44 B O D E L M, .j44 B O G J E G,
  .j44 B O J K E J, .j44 B O J K F G, .j44 B Q L M D L, .j35 B Q D E I M, .j35 B Q D F I M, .j35 B Q F D I M, .j35 B Q F D J M, .j35 B Q F E I M,
  .j35 B Q L D G M, .j35 B Q L D I K, .j35 B Q L D J M, .j35 B Q L F G M, .j35 B Q M D F O, .j35 B Q M D I K, .j35 B Q M D J K, .j44 D J F I E F,
  .j44 D J F I E G, .j44 D K F I E J, .j44 D K G I E J, .j44 D L F G J K, .j44 D L F I E I, .j35 D L F E G I, .j35 D L F E G J, .j35 D L F E G K
]
private def sp36 : List (OrigSpec) := [
  .j35 D L F E I K, .j35 D L F E J K, .j35 D L F G I K, .j35 D L F G J K, .j35 D L F I J K, .j35 D L G E J K, .j35 D L I E G J, .j35 D L I E G K,
  .j35 D L I E J K, .j35 D L I F G K, .j35 D L I G J K, .j44 D M F G E K, .j44 D M F G J K, .j44 D M F I E K, .j44 D M F I G J, .j44 D M F I G K,
  .j44 D M F I J K, .j44 D M F L E I, .j44 D M F L E K, .j44 D M F L G K, .j44 D M F L J K, .j44 D M G I E K, .j44 D M G L E K, .j44 D M G L J K,
  .j44 D M I L E I, .j44 D M I L E K, .j44 D M I L F G, .j44 D M I L G K, .j44 D M I L J K, .j35 D M F E G I, .j35 D M F E I L, .j35 D M F E J K
]
private def sp37 : List (OrigSpec) := [
  .j35 D M F G I L, .j35 D M F G J K, .j35 D M F I J K, .j35 D M I E F L, .j35 D M I E J K, .j35 D M I F G K, .j35 D M I F J K, .j35 D M L E F I,
  .j35 D M L E F J, .j35 D M L E F K, .j35 D M L E G I, .j35 D M L E G J, .j35 D M L E G K, .j35 D M L E I K, .j35 D M L E J K, .j35 D M L F G I,
  .j35 D M L F G K, .j35 D M L F I K, .j35 D M L F J K, .j35 D M L G J K, .j35 D M L I J K, .j44 D O I J E I, .j44 D O I L E I, .j44 D Q F L E F,
  .j44 D Q F L E O, .j44 D Q F L I K, .j44 D Q F L J K, .j44 D Q F M E G, .j44 D Q F M E I, .j44 D Q F M E O, .j44 D Q F M I K, .j44 D Q F M J K
]
private def sp38 : List (OrigSpec) := [
  .j44 D Q F M J O, .j44 D Q G I E O, .j44 D Q G L I K, .j44 D Q G L J K, .j44 D Q I J E O, .j44 D Q I K E O, .j44 D Q I L E F, .j44 D Q I L E K,
  .j44 D Q I L E O, .j44 D Q I L F G, .j44 D Q I L G K, .j44 D Q I L J K, .j44 D Q I L L M, .j44 D Q I M E O, .j44 D Q I M F G, .j44 D Q I M K O,
  .j44 D Q J K E O, .j44 D Q L M E O, .j44 D Q L M F G, .j35 D Q F E G O, .j35 D Q F E I M, .j35 D Q F E K O, .j35 D Q F G I M, .j35 D Q F I K O,
  .j35 D Q F I M O, .j35 D Q I F G O, .j35 D Q L E F K, .j35 D Q L E F M, .j35 D Q L E F O, .j35 D Q L E G M, .j35 D Q L E G O, .j35 D Q L E I M
]
private def sp39 : List (OrigSpec) := [
  .j35 D Q L E J M, .j35 D Q L E J O, .j35 D Q L F G K, .j35 D Q L F G M, .j35 D Q L F G O, .j35 D Q L F I K, .j35 D Q L F I M, .j35 D Q L F J K,
  .j35 D Q L F J M, .j35 D Q L G J O, .j35 D Q L G M O, .j35 D Q L I J K, .j35 D Q L I J O, .j35 D Q L I K O, .j35 D Q L I M O, .j35 D Q M E F L,
  .j35 D Q M F I K, .j35 D Q M F J K, .j35 D Q M I J K, .j35 D Q M I J O, .j44 D R F G E O, .j44 D R F L E O, .j44 D R G I E O, .j44 D R G J E O,
  .j44 D R G M E O, .j44 D R I J E O, .j44 D R I K E O, .j44 D R I L E O, .j44 D R I M E O, .j44 D R J K E G, .j44 D R J K E O, .j44 D R J M E O
]
private def sp40 : List (OrigSpec) := [
  .j44 D R L Q E O, .j44 D R M Q E O, .j35 D R I E F O, .j35 D R L E F O, .j35 D R L E G O, .j35 D R L E I O, .j35 D R Q L M O, .j35 D S F E M Q,
  .j35 D S F I M R, .j35 D S F J M Q, .j35 D S F L Q R, .j35 D S I F M R, .j35 D S L F I R, .j35 D S L F K R, .j35 D S L F M Q, .j35 D S L F M R,
  .j35 D S L I L M, .j35 D S L I M R, .j35 D S M E K Q, .j35 D S M F I R, .j35 D S M F K Q, .j35 D S Q L Q R, .j44 E K F I G J, .j44 E L F G G I,
  .j44 E L F G J K, .j35 E L F G I K, .j35 E L F G J K, .j35 E L F I J K, .j44 E M F G J K, .j44 E M F I G J, .j44 E M F I G K, .j44 E M F I J K
]
private def sp41 : List (OrigSpec) := [
  .j44 E M F L G J, .j44 E M F L G K, .j44 E M F L J K, .j44 E M G I J K, .j44 E M I L G K, .j44 E M J L G K, .j35 E M L G J K, .j35 E M L I J K,
  .j44 E O F G G J, .j44 E O J K G I, .j44 E O J K G J, .j44 E Q F I G O, .j44 E Q F I J O, .j44 E Q F K G O, .j44 E Q F L G K, .j44 E Q F L G O,
  .j44 E Q F L I M, .j44 E Q F L J K, .j44 E Q F L J O, .j44 E Q F M G O, .j44 E Q F M J O, .j44 E Q G I J O, .j44 E Q G L J O, .j44 E Q I K G O,
  .j44 E Q I L G O, .j44 E Q I L J O, .j44 E Q I L K O, .j44 E Q I M G O, .j44 E Q J K G O, .j44 E Q K M G O, .j44 E Q L M G O, .j35 E Q F L M O
]
private def sp42 : List (OrigSpec) := [
  .j35 E Q L G I M, .j35 E Q L G J K, .j35 E Q L G J O, .j35 E Q L G K O, .j35 E Q L G M O, .j35 E Q L I J O, .j44 E R F I G O, .j44 E R F K G O,
  .j44 E R F M G O, .j44 E R F M J O, .j44 E R G M J O, .j44 E R G Q J O, .j44 E R I J G O, .j44 E R I K G O, .j44 E R I K J O, .j44 E R I M G O,
  .j44 E R I M J O, .j44 E R I Q G O, .j44 E R J M G O, .j44 E R K Q G O, .j44 E R L M G O, .j44 E R L M J O, .j44 E R L Q G O, .j44 E R M Q G O,
  .j35 F L I G J K, .j35 F L K I J K, .j44 F M I J G K, .j44 F M I L G J, .j44 F M I L G K, .j44 F M I L J K, .j44 F M J L G K, .j35 F M I I J K
]
private def sp43 : List (OrigSpec) := [
  .j35 F M L G I K, .j35 F M L G J K, .j35 F M L I J K, .j44 F O I J L M, .j44 F O I L G I, .j44 F O I L G J, .j44 F Q I K G O, .j44 F Q I L G J,
  .j44 F Q I L G K, .j44 F Q I L G O, .j44 F Q I L J K, .j44 F Q I L J O, .j44 F Q I L L M, .j44 F Q I L L O, .j44 F Q I M G K, .j44 F Q I M G O,
  .j44 F Q I M J K, .j44 F Q J M G O, .j44 F Q K M G O, .j44 F Q L M G I, .j44 F Q L M G O, .j44 F Q L M J K, .j35 F Q I J K O, .j35 F Q L G I K,
  .j35 F Q L G I M, .j35 F Q L G I O, .j35 F Q L G J K, .j35 F Q L G J O, .j35 F Q L G L M, .j35 F Q L I J K, .j35 F Q L I J O, .j35 F Q L I K O
]
private def sp44 : List (OrigSpec) := [
  .j35 F Q L I M O, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G J O, .j35 F Q M I J K, .j35 F Q M I J O, .j35 F Q M I K O, .j44 F R I J G O,
  .j44 F R I K G O, .j44 F R I L G K, .j44 F R I L G O, .j44 F R I M G K, .j44 F R I M G O, .j44 F R I Q G O, .j44 F R J M G O, .j44 F R K Q G O,
  .j44 F R L M G J, .j44 F R L M G K, .j44 F R L M G O, .j44 F R L Q G J, .j44 F R L Q G O, .j44 F R M Q G O, .j44 F R M Q J O, .j35 F R L G J K,
  .j35 F R L G J O, .j35 F R L G K O, .j35 F R M I J O, .j35 F R Q I J O, .j35 F R Q L M O, .j44 F S I M G R, .j44 F S L M J Q, .j44 F S L M K Q
]
private def sp45 : List (OrigSpec) := [
  .j44 F S M Q J K, .j35 F S I J L M, .j35 F S L G I L, .j35 F S L G I Q, .j35 F S L G I R, .j35 F S L G M Q, .j35 F S L G M R, .j35 F S L G Q R,
  .j35 F S L I K R, .j35 F S L I L R, .j35 F S L I M Q, .j35 F S L I M R, .j35 F S L I Q R, .j35 F S L J K M, .j35 F S L J K Q, .j35 F S L K Q R,
  .j35 F S L M Q R, .j35 F S M G I Q, .j35 F S M G K Q, .j35 F S M I K Q, .j35 F S M I K R, .j35 F S M L Q R, .j35 F S Q L M Q, .j35 F S Q L M R,
  .j35 F T M L Q R, .j35 F T S I M R, .j35 F T S L M R, .j35 F T S L Q R, .j44 G M I L J K, .j44 G O I L J K, .j44 G Q I K J O, .j44 G Q I L J K
]
private def sp46 : List (OrigSpec) := [
  .j44 G Q I L J O, .j44 G Q I L K O, .j44 G Q I L L M, .j44 G Q I L M O, .j44 G Q I M J O, .j44 G Q I M K O, .j44 G Q L M J O, .j44 G Q L M K O,
  .j44 G R I K J O, .j44 G R I M J O, .j44 G R I Q J O, .j44 G R L M J O, .j44 G R M Q J O, .j44 G S I M M R, .j44 G S J K Q R, .j44 G S K M Q R,
  .j44 I Q L M J K, .j44 I Q L M J O, .j35 I Q L J K L, .j35 I Q L J K M, .j35 I Q L J K O, .j35 I Q L J L M, .j35 I Q L J L O, .j35 I Q L J M O,
  .j44 I R K Q J O, .j44 I R L M J K, .j44 I R L M J O, .j44 I R L M J Q, .j44 I R L M K Q, .j44 I R L Q J K, .j44 I R L Q J O, .j44 I R M Q J O
]
private def sp47 : List (OrigSpec) := [
  .j35 I R L J K M, .j35 I R L J K O, .j35 I R M J K L, .j35 I R M J K O, .j44 I S L M J O, .j44 I S L M J R, .j44 I S L M K Q, .j44 I S L M K R,
  .j44 I S L Q J K, .j44 I S L Q J R, .j44 I S L Q K R, .j44 I S L Q M R, .j44 I S M Q J K, .j44 I S M Q L M, .j35 I S L J K M, .j35 I S L J K Q,
  .j35 I S L J K R, .j35 I S L J M Q, .j35 I S L J M R, .j35 I S L K Q R, .j35 I S L M Q R, .j35 I S M J K Q, .j44 I T L S J O, .j44 I T L S K O,
  .j44 I T L S Q R, .j44 I T M Q J M, .j44 I T Q R K O, .j44 I T Q S K O, .j44 I T R S K O, .j44 I T R S M R, .j35 I T L J K S, .j35 I T L M Q S
]
private def sp48 : List (OrigSpec) := [
  .j44 K S L M Q R, .j44 K T L M Q S, .j44 K T M Q Q R, .j44 K T M S Q R, .j35 L T S M Q R, .j44 M S O Q Q R, .j44 M T Q R Q S, .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.leaf sp3) (.node (.leaf sp4) (.leaf sp5)))) (.node (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))) (.node (.leaf sp9) (.node (.leaf sp10) (.leaf sp11))))) (.node (.node (.node (.leaf sp12) (.node (.leaf sp13) (.leaf sp14))) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))) (.node (.node (.leaf sp18) (.node (.leaf sp19) (.leaf sp20))) (.node (.leaf sp21) (.node (.leaf sp22) (.leaf sp23)))))) (.node (.node (.node (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))) (.node (.leaf sp27) (.node (.leaf sp28) (.leaf sp29)))) (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))))) (.node (.node (.node (.leaf sp36) (.node (.leaf sp37) (.leaf sp38))) (.node (.leaf sp39) (.node (.leaf sp40) (.leaf sp41)))) (.node (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I L S,N A I J,N I L M,P L S T,N D I J,N F I J,P D E I],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k E I G,k B K J,k D D M,k D G T,k D L E,k D M S,k D O A,k A A O,k B K K,k E M E,k A S O,k B E F,k B I J,k B J R,k G Q L,k G F G,k G S B,k G R A,k B R F,k D F I,k D D T,k F K G,k E J S,k G I M,k G J I,k D B I,k D E L,k B O O,k E R L,k D T K,k F M J,k F R G,k B R T,k B L B,k E S E]), ([P E F J,N F G O,N I M Q,N D L M,N K M S,N A L M,P A B D],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B K J,k A O B,k B Q R,k B T G,k D M S,k A A O,k B K K,k G E G,k A J A,k F D B,k F Q B,k B I J,k A I T,k F D G,k G S B,k E S E,k F B K,k B D F,k B R T,k D D R,k F R O,k F O D,k D E B,k G R Q]),
  ([P D F G,N D F J,N D L M,N I M Q],[k A A D,k A A G,k A A K,k A A M,k A A Q,k A K I,k B K J,k D D M,k D M F,k D D Q,k B K K,k F O Q,k B G O,k G R B]), ([N F G O,P A B D,P M Q R,P L S T,N F L M,N D L M,N A L M,N I L S,N I L M,N K M S],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I A B,k B K J,k A O I,k D D M,k D M F,k D M S,k A A O,k I B I,k B K K,k I B D,k A O G,k A T E,k A T F,k B E K,k G I T,k B G O,k B I J,k B F R,k B R F,k A O T,k B E J,k G S B,k B B R,k A S D,k G I R,k D E L,k D D T,k B R R,k F O T,k G I M,k I B J,k B O D,k B R T,k A A T,k D O D,k F B J,k F B O,k F K G,k A J F,k D F I,k G I S,k D A E,k G Q O,k G R B,k I A A,k F B T,k F M M,k E R Q,k D F B,k B T B,k B A B,k F M B,k D O J,k G O R,k F Q Q,k G F B,k D G E,k B R K,k F K I]),
  ([P G J O,P F G Q,N D L M,P M Q R,P L S T,N F L M,N A L M,P A B D,N D F G,N I L S,N E L Q],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A Q,k D A S,k I A B,k B K J,k D M F,k D M S,k A A O,k B K K,k B E K,k B G O,k B I J,k B E J,k G F T,k G R B,k G S B,k G I R,k B R B,k A T D,k F B T,k B D G,k G Q O,k F O J,k A T B,k G I S,k I A A,k D F B,k B O B,k B R S,k E R Q,k F B Q,k F B J,k B T B,k F M B,k D O I,k D O J,k G K Q,k G O F,k G O R,k F Q K,k F Q Q,k G G K,k D G E,k B R K,k F K I]), ([P B D F,P E G J,P L S T,P D E I,N F L M,N I M Q,P M Q R,P A B D,P F I L,N A L M],[k A A A,k A A G,k A A J,k A A K,k A A Q,k D O D,k F B J,k B K J,k D L E,k A A O,k B K K,k G I T,k B E F,k F K G,k B R F,k G F K,k A J R,k F L S,k A J F,k D O J,k G F A,k G O R]),
  ([P E G O,P A B D,P L S T,N D L M,P B E F,P D F I,P I R S,N F M Q,N E F I],[k A A G,k A A K,k A A Q,k B K J,k D L E,k B K K,k G G E,k B E F,k G B L,k G F A,k D Q T,k F G E]), ([P A B D,N D L M,P L S T,P M Q R,N A L M,P D E I,N F L M,N E L Q,N J M Q,N I L M,N K M S],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k D I S,k B K J,k B Q R,k D I R,k D L E,k D M S,k A A O,k B K K,k B E J,k F D B,k F Q B,k G I T,k B B D,k B E F,k B I J,k I B G,k G S B,k I A B,k I B K,k A T O,k G J I,k G J Q,k G J S,k F O F,k F O G,k B O Q,k B T I,k D E L,k F O T,k I B J,k I B L,k A T I,k G I S,k D F I,k D J M,k I B M,k B S A,k F D F,k A K S,k F B Q,k F O S,k E K S,k A B T,k D E E,k I A L,k I B O,k A R F,k B L R,k B M T,k E R F,k F O O,k D A B]),
  ([N G J O,P F G R,N I L S,N A B D,N B L M,N I M S,N I M R,N I M Q,P J K Q,P B D F,N F L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k G S T,k B K R,k B L B,k B K J,k D D Q,k D G T,k D L E,k D M S,k A A O,k D M L,k B K K,k G T A,k F J D,k G I S,k G I T,k B F Q,k B E F,k B D F,k F D K,k D F I,k G A K,k D D R,k F K G,k A F J,k F I I,k F I L,k D I G,k G J Q,k G J R,k G L K,k G M M,k G R R,k B O D,k B Q K,k D L A,k D F Q,k E B R,k A D M,k G T R,k F B R,k G A M]), ([N D F G,N B L M,N A B D,N D L M,N D L Q,N I M Q,N I L S,N I M S,N I M R,N F L M,P D F L,P L S T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A Q,k B L D,k D A S,k A A S,k B K R,k B K T,k B L B,k B K J,k D G T,k D L E,k D M F,k D M S,k A A O,k E D L,k B K K,k G A B,k G T A,k B E K,k F O O,k F Q B,k A S O,k B E F,k B G O,k B E J,k D G D,k B L K,k F S O,k G I R,k F I K,k B L R,k F R D,k I A A,k D G E,k I B R,k F T I,k G R B,k B L I,k F I Q,k F I J,k D F B,k G A E,k I A L,k G O B]),
  ([P L M Q,P L Q R,P L S T,P M S T,P M Q R,N J M Q],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B K B,k E B R,k E F R,k E L I,k E L S,k E O E,k E Q B,k B K J,k D D M,k D G T,k D L E,k D M S,k A A O,k B K A,k B R M,k B K K,k E O O,k F D B,k F Q B,k G E F,k G I T,k E J B,k A S O,k B E F,k B I J,k B R G,k G S B,k I B G,k I B Q,k I A B,k B L B,k B L K,k B L L,k F R M,k E E O,k E E E,k E E F,k F G T,k E F K,k F Q G,k I B S,k F O Q,k F T B,k I B J,k G R D,k G R M,k B O O,k F O T,k D D R,k D E L,k F O R,k E R A,k B E B,k F I M,k D L A,k G A O,k G T R]), ([N F L M,N A B D,P M Q R,N I L S,N L M Q,P D F G,P L Q R,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k D E R,k D I M,k B J J,k I A B,k B L B,k B K J,k D D M,k D G T,k D L E,k D M F,k D M S,k B K A,k B J I,k B K K,k G K A,k B F Q,k A S O,k B E F,k B G O,k B I J,k B B S,k G A K,k G S S,k F R S,k G K B,k D E A,k B O O,k A T K,k E S F,k G R E,k G R F,k E E K,k E E M,k E E O,k D D Q,k D D R,k I A R,k A K I,k E J L,k G L S,k D J O,k D L A,k F T F,k F T K,k G R R,k G T R,k D E L,k G A O,k E R A,k E R L,k F K E,k F A R,k D S G]),
  ([P E F J,P I L M,P M Q R,P J K Q,N I L S,N A B D,N I L R,P F G K,N E I J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k A A Q,k A O J,k B K Q,k B L B,k D G T,k D L E,k E F T,k G A K,k G L I,k G L J,k D L A,k B O O,k G T R,k E Q F,k E R A,k G A O,k E E A,k F K E,k E R L,k D S G,k F A R]), ([N G J O,N A B D,N I L S,P M Q R,N I L R,N L M Q,N K Q R,P D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k D K K,k B K S,k D D M,k D D Q,k D M S,k E I D,k A K D,k A K I,k E J L,k G S S,k E J O,k D J O,k B D F,k G R R,k D D R,k D S L,k I D B,k A B A,k D E L,k B M E,k F T S,k G J J,k E E R,k F I D]),
  ([P G J O,P D F G,N L M Q],[k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k B K J,k D D M,k D L R,k D M F,k B K K,k E J K,k B G O,k B B I,k G Q R,k G R S,k E J F]), ([N A B D,N I L S,P M Q R,N L M Q,P M S T,P D F G,P L Q R],[k A A D,k A A E,k A A G,k A A I,k A A M,k I D E,k I D A,k B J J,k B B G,k B J I,k B B Q,k B F Q,k D D S,k I D D,k A K J,k I A R,k E K M])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P F J K,P F L M,P E G J,N F L Q,P J K Q,P I L M,N F I J,P M Q R,P D F J],[k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k F T S,k B K J,k G J J,k B Q R,k D L E,k D M S,k E A B,k E E R,k B K K,k E F T,k E K E,k F B A,k F I D,k B E F,k B O Q,k F D J,k F A T,k G E Q,k G E S,k B L R,k D A B,k E R T]), ([P E F J,P J K Q,P L Q R,P G K L,N B D I,N K Q R,P F G K,P I L M,N E I J],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A O J,k B K J,k B Q R,k D L E,k B K K,k E F T,k B E F,k G J G,k G J I,k D F L,k A O I,k B O O,k B T G,k A O G,k E Q F,k F D G,k D T I,k F T K,k E Q O,k D Q Q,k B L R,k F E S]),
  ([P I L M,P A B D,N F I J,P M Q R,P D F J,N L M Q,P L Q R,P F G K,N E I J,N G J K,P D I L,N F L Q,N I L S],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A Q,k D Q D,k B F O,k D K K,k D M S,k I A R,k B I I,k D J O,k G S B,k I D I,k D F I,k D E L,k G K D,k I D G]), ([N I L S,P D F G,N L M Q,P M S T,P Q S T,P M Q R,P L Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A M,k A A Q,k I D E,k I D F,k D K K,k D L F,k B J J,k B K O,k B K J,k A I L,k B Q R,k D D M,k D L E,k D M S,k B B G,k D D Q,k B J I,k I B F,k D K D,k D L L,k A K D,k B B Q,k A K I,k E J L,k B F Q,k B E F,k B I L,k A I O,k E J O,k D D S,k G S S,k E I D,k A K J,k B D F,k D F I,k E K O,k D D R,k A Q K,k F L I,k I D J,k D I B,k D J B,k G R R,k G R S,k E G T,k D J O,k D J Q,k D E D,k I A A,k I A R,k B I K,k E F S,k I A O,k G J E,k G R O,k B O O,k D E B,k E T J,k F R T,k D T S]),
  ([P D F G,N L M Q,P M S T,P L S T,P Q S T,P M Q R,P L Q R],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I D K,k D K K,k B K O,k B Q R,k D D M,k D L E,k D M S,k I B F,k A K D,k E J G,k B E F,k B I J,k A I O,k E J S,k D J D,k G Q S,k E I G,k D E G,k G J I,k D D R,k G F G,k B O O,k B T G,k F L I,k G J G,k A M I,k D T K,k E E D,k E L F,k A M G,k E Q O,k E Q F,k I A R,k B L R,k D Q T,k D F L,k F E S]), ([N F I L,N K Q R,P I L S,P L S T,N D F G,P G K L],[k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k D A S,k B Q J,k D B G,k B K J,k B Q R,k D L E,k D M S,k E M E,k B K K,k A I O,k B I I,k B E F,k E I G,k G Q S,k G J I,k G F G,k D B A,k B O D,k B R F,k G J G,k A D K,k D F L,k D T K,k F L F]),
  ([N D F L,P D G K,P A B D,P I L M,N G K O,N K Q R,P D G J,P D E G,P G K L],[k A A A,k A A B,k A A L,k F K Q,k F L A,k F L B,k B T Q,k D F K,k D F L,k G S B,k F R J,k D F I,k D Q D,k F D I]), ([N K Q R,P A B D,P L S T,P I L M,P G K L,P I L S,N D F G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I D M,k D A S,k B K J,k B Q R,k D L E,k D M F,k D M S,k B A F,k B A M,k E A T,k E J S,k E M E,k B K K,k B I I,k B A D,k B A L,k D B M,k D F E,k B E F,k B G O,k G Q S,k E G M,k E Q S,k G Q R,k G D K,k B S Q,k B S O,k B R G,k E I G,k B T T,k G F G,k B R F,k I D O,k D O G,k D T B,k F D D,k E Q L,k B L R]),
  ([P L M S,P F G J,N L M Q,P I L M,P M S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k E L F,k E L R,k E O D,k B E I,k B F J,k B K J,k D L E,k D M S,k G I G,k E O R,k B K K,k D J S,k B E F,k B I J,k G F G,k G S B,k B R F,k D F I,k F L E]), ([P I L S,P I L M,N D F G,P L S T,N L M Q,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k D A S,k D K K,k B K J,k D G T,k D M F,k E M E,k B K K,k A S O,k B G O,k G Q R,k D A T,k I D R,k I A R,k I D M,k I D Q,k B A M,k B L B,k B L D,k B A L,k F R G,k E D L,k E E D,k F L B,k B L K]),
  ([N D F L,P B D F,P M Q R,P M S T,P I L M,P L Q R,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k F L B,k B L B,k B K J,k D G T,k B L K,k B K K,k A S O,k F Q G,k F R G,k G Q D,k F I F,k E D O,k E F O,k F Q M]), ([N G J K,N F L Q,N D F I,P D E G,N K Q R],[k A A A,k A A K,k A A L,k A A Q,k D J O,k D M S,k G K M,k B I I,k F K G,k G S B,k D F I]),
  ([N I J O,P D I K,P B D I,P L Q R,N K Q R,P D E G],[k A A A,k A A B,k A A D,k A A G,k B E I,k E E A,k D F A,k B E G,k B O K,k E G Q,k E S S,k D J A,k D S E,k F J S]), ([P D I K,P B D I,P F L M,P D F L,P M Q R,N D F I,N K Q R,P L Q R,P D E G],[k A A G,k A A K,k A A Q,k A L B,k A F K,k B I B,k I E B,k D M F,k D M Q,k G S G,k E D M,k F K D,k G M J,k D S G,k B O E,k F A Q]),
  ([P F G J,P I K R,N F M S,N D F I,P D E J,N K Q S,N F L R,P G J K,N F L Q],[k A A Q,k G M F,k G K J,k D M B,k D G F,k G Q B,k F K I]), ([N D I K,N F L S,P I L M,P B E G,N A B D,N D F J,N D F G,N F M S,N D F I,N K Q S,N F L R,P G J K,N F L Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k D B T,k D A S,k D B G,k B K T,k B L B,k B K J,k D G T,k D I O,k D M F,k D M S,k G K F,k B K K,k G A J,k G O I,k B G O,k I E E,k G S S,k A K G,k D A T,k B L I,k G Q R,k E D Q,k D B L,k F K J,k G A E,k D G D,k G O B,k I A L])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N A B D,P F I L,P L Q R,P I L M,N D F G,P Q S T,N L M S,P L S T,P M S T,P M Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k B A F,k B L D,k B K O,k I A R,k A A S,k B K Q,k B K R,k B K S,k B J O,k D L E,k D M F,k D M S,k B A D,k E D A,k I D T,k I B F,k E F T,k E I D,k B I I,k A F Q,k A L B,k E D G,k E D I,k E D K,k E D L,k B E F,k B G O,k A O J,k G S B,k E E O,k E D O,k I A S,k I E A,k D E L,k F S O,k E I A,k E D D,k B L R,k I E F,k I E D,k B L K,k A L G,k F T L,k F T I,k D F A,k B Q A,k E Q G]), ([P B G J,P E G O,P K R S,P F K Q,P A B D,P L S T,P L Q R,P G J K,N B D F],[k A A B,k A A J,k A A K,k A A M,k A A Q,k F D O,k F F F,k B Q R,k D L E,k D Q Q,k D Q T,k F S J,k G B M,k G G F]),
  ([N B D F,N D F I,P L S T,P L Q R,P G J K,P F L M,P M S T,P A B D,N K Q R,N F L Q,N D F G],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k B S A,k B S B,k B A S,k B R S,k B R T,k B K J,k B Q R,k D L E,k D M F,k G K M,k D L F,k B K K,k G L Q,k B G K,k B G O,k D M B,k G K K,k G K O,k D A K,k D F A,k F D D,k B T O,k E A G,k E I A,k G D J,k B R F,k D S J,k E G M,k I E I,k G O G,k B M J,k G G M,k A B K,k E Q K,k D R K,k E I D,k B T S]), ([N D F L,N F L Q,N B D I,P D I K,N K Q R],[k A A A,k A A B,k A A K,k A A Q,k F Q I,k F L B,k D M F,k B S R,k G S G]),
  ([P E G O,N B G J,P B E F,N F L Q,N G J O,P F L M],[k A A G,k A A K,k A I J,k B M J,k F J F,k B K J,k A B L,k D A O,k D R G,k G E Q]), ([N B G J,P D F I,P I K Q,P L Q R,P E J K,N D F G,N G J O,P G J K,N F L Q,P I L M,P F I L,N A F G],[k A A A,k A A B,k A A J,k A A M,k B M J,k B A F,k D S M,k E D A,k E J O,k B Q R,k A B O,k B A D,k B L D,k A D A,k E F T,k D R Q,k B T I,k I E L,k A R G,k B M Q,k E I A,k B T O,k E Q E,k B L T,k F D R,k F E T,k F T D,k D Q Q]),
  ([N F L Q,P D I K,P L Q R,P G J K,N D F G,P I L M,P F I L,N K Q R,P L S T,P M S T,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k B A F,k B F B,k B K J,k B Q R,k D M F,k D M S,k B A D,k D Q B,k B K K,k E F T,k B I I,k I E K,k B G O,k D O G,k B R S,k I E J,k E A Q,k G K J,k G K K,k E J O,k D G E,k D E D,k G S G,k I E M,k F F F,k D Q Q,k F T D,k F T M,k D E E]), ([P D I K,P G J K,P I L M,P A B D,N K Q R,P M Q R,P D K L,P L Q R,N D F G,P F I L,P L S T,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k E O A,k I E O,k A L S,k B K J,k D M F,k D M S,k D L F,k E B G,k E K O,k E L M,k F K K,k B K K,k B I I,k F A J,k A K T,k F L A,k F L B,k G D J,k E M L,k B G O,k A K L,k B O K,k B R B,k G S G,k F Q T,k E T S,k B S L,k B S O,k F K T,k G Q R,k E G R,k F M R,k D F B,k E K S,k G L E]),
  ([N B D I,P F I K,N G L Q,N D F L,P G L M,P I L M,P G I L,P A E G,P M Q R,N K Q R,N D I K],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k E A F,k B S S,k A L T,k B S T,k B K J,k D D M,k D M F,k D M S,k A Q M,k A G E,k B K K,k B I I,k E L T,k A Q L,k B G O,k G L E,k G S B,k B R G,k E B K,k E K S,k B T B,k F B F,k F B G,k F M R,k A D B,k G F E,k B O I,k B M T,k F B E,k F K J,k F R A,k D G E]), ([P B D J,P G J O,P I L M,P M Q R,P A B D,N A F G],[k A A D,k A A G,k A A K,k A A L,k A A Q,k E R Q,k E S A,k B K J,k D M F,k B K K,k B G O,k G L A,k G Q R,k E B K,k F B I]),
  ([P B D I,P D J K,N K Q R,P D E I,P I L M,N D F L,P A B D,P F M T,N B F I],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k D Q D,k A F I,k B K J,k D M F,k F R K,k D O M,k B K K,k D G E,k F M O,k B G O,k F K S,k G F I,k B R K]), ([P G J O,N D F L,N G L Q,N K Q R,P A B D,P I L M,P F M S,P M S T,N D F I,N B F I,P M Q R,N D I K,P D E I,P F M T,N A F G,P D E G,N L M Q],[k A A A,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k I E S,k D A G,k B K J,k B K G,k D M F,k D M S,k B K K,k E O B,k B I I,k B G O,k G R K,k G S B,k G Q R,k B T B,k E G R,k I E T,k B O T,k B T L,k I E R,k B M F,k B O F,k D R S,k D T D,k F I G,k F M R,k G F E,k B S L,k B R K,k D Q A,k F K I,k F R A,k D G E]),
  ([P F L Q,P G J K,P A B D,P M Q R,P I L M,N K Q R,P M S T,N D I K,N L M Q,P F I L,P L Q R,P Q R T],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k E B I,k E F L,k E K Q,k E L O,k G Q G,k G Q D,k D D M,k D M S,k A E J,k A I B,k A K R,k F L A,k G D J,k G D K,k A S R,k B I I,k A E G,k B R B,k B R G,k E M L,k G S B,k I F A,k A R I,k B Q F,k B S O,k A R G,k E Q S,k E T S,k B R K,k D B M,k F K S,k D G E,k F R A,k G K T,k B T B,k E B K,k E S A,k F B I]), ([N D F L,N F M Q,P I L M,P A B D,P G J K,N F L Q,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B K J,k B Q R,k D D M,k D M F,k D M S,k B K K,k F Q F,k B I I,k B G O,k A Q J,k G S B,k B R Q,k A J D,k G E T,k B R K,k F K S,k D G E,k F Q J,k G K J,k G Q Q,k B T B,k E A M,k E R Q]),
  ([P G J K,P F I L,N D F G,P I L M,P L Q R,P A B D,P L S T,P M S T,N L M Q,P M Q R,P Q R T],[k A A B,k A A E,k A A G,k A A K,k A A Q,k B A F,k E O D,k D D I,k D M F,k I B F,k B A D,k I A R,k B G O,k I E Q,k D B S,k I F B,k B A R,k I F D,k A K O,k D O G,k D Q D,k B R S,k I E J,k F D Q,k E A Q,k G K J,k G K K,k D G E,k I E M]), ([P E F L,P D F I,N E F I,P K O T,P I K Q,P A B D,P M S T,P M Q R,N B E G,P F L M,P B E F],[k A A K,k A A Q,k D R G,k F I A,k D L E,k B L R,k D R A,k D R B,k G G E,k F T R,k G D A,k D E E,k I A L])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P D F L,P A B D,P M S T,P M Q R,P F I L,P I L M,N I L S,N L M Q,P L Q R,N G J K],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B A F,k E O D,k B B E,k E K O,k B K J,k B Q R,k D L E,k D M S,k B A D,k I A R,k B K K,k E F T,k D O G,k B I I,k D J A,k D J O,k B E F,k G S B,k G K M,k D F I,k D J M,k A O L,k B S A,k B T I,k D E L,k D S M,k I D G,k F D F,k I F F,k G E Q,k G E S,k B L R,k D A B,k E R F]), ([N F L Q,N E F L,N G J K,N D F I,N K Q R],[k A A G,k A A J,k A A K,k A A Q,k I E A,k B K J,k D L E,k B R F,k B K K,k G E Q,k B E F]),
  ([N E F L,P A B D,P I L M,P M Q R,N K Q R,N D F L,P G K L,P M S T,P F I L,P L Q R,N G J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k A K R,k B E I,k G D K,k B Q T,k B K J,k D L E,k D M S,k I F I,k A T S,k B R G,k B K K,k B I I,k E B G,k G Q D,k B E F,k G S B,k A E L,k E G O,k B D G,k D B Q,k B D F,k E S D,k B S Q,k I D O,k B R F,k G F A,k G F G,k E K S,k F M O]), ([P F I L,P I L M,P M Q R,P M S T,P L Q R,N L M Q,P L S T,P Q S T],[k A A E,k A A G,k A A J,k A A M,k E O D,k I D L,k D K K,k B K O,k B Q R,k I A R,k I D S,k I E G,k I F E,k I F G,k I F J,k A J D,k A J E]),
  ([P I L M,P L Q R,P M S T,P M Q R,N L M Q,P L S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I D L,k I F K,k D K K,k B J J,k B K O,k B Q R,k D D M,k D L E,k D M F,k D M S,k I D S,k D A G,k D B G,k B J I,k I B F,k G J B,k B F O,k A I O,k B F Q,k B G O,k B I J,k B B Q,k I A R,k E I D,k G L J,k G S S,k D B B,k A O I,k B R T,k A S S,k A O G,k A F G,k G Q R,k G Q S,k B R F,k D A T,k D B A,k G I G,k G J G,k D J O,k D F L,k G J J,k F L F,k D E L,k D Q D,k I D B]), ([N A B D,P L Q R,N I L M,P M S T,N L M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A Q,k D F S,k D L K,k G R R,k B K R,k B K S,k B L B,k B K J,k D G T,k D M F,k B K A,k E I D,k B K K,k A S O,k B G O,k F R S,k G R S,k B B J,k B Q D,k D F A,k B B I,k E S G,k E E K,k E E M,k G S I,k I A R,k D M B,k D J O,k G T F,k E I A,k G A J,k B Q A,k I E B,k E Q G]),
  ([P G J K,N I J O,N I L M,P L S T,P L Q R,P M S T,P A B D,N D F G,P D G J],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k B E I,k D T G,k F L A,k B B J,k B Q R,k B K G,k D L E,k A A O,k B E G,k A D J,k E K O,k B B I,k B K I,k B Q F,k G I S,k D O G,k E K L,k E K M,k B R T,k G S I,k I A R,k D M B,k I E J,k G T F,k E J O,k G L G,k D E D,k E F S]), ([P L Q R,P L S T,P M S T,P M Q R,P Q S T,N J M Q],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A Q,k I B T,k B K O,k D L E,k D M F,k A A O,k I D L,k I F L,k I B F,k D I D,k D J D,k G R R,k I F M,k B E F,k B G O,k G R S,k B B J,k D A K,k D B K,k D F A,k B B I,k F E A,k D O T,k B S O,k I F O,k D J O,k I A R,k E J A,k G F O,k B R F,k F K M,k E K M,k G I T,k G K B,k D B E,k B R T,k D O D]),
  ([P J K Q,P A B D,N I J O,P G I L,P D I L,P M Q R,N L M Q],[k A A A,k A A D,k A A G,k G R R,k B Q L,k D Q D,k F B B,k B S R,k E A B,k F T T]), ([P A B D,N L Q R,P Q S T,P M Q R,N K Q R],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B I O,k D D E,k D J E,k G S M,k B Q R,k D L E,k D M F,k A A O,k B I R,k D L G,k D M B,k G S O,k B B J,k D A K,k D B K,k D F A,k I F R,k B B I,k D O T,k D J O,k D D Q,k B S O,k E J L,k G I S,k F L A,k F M S,k D O G,k B R T,k G M B,k E K R,k G T J,k G L G,k E F S,k D E D,k E J O,k F D D,k B T O,k G D J,k F T Q,k D R A,k E A B,k F I E,k A D Q,k B M J,k E Q M]),
  ([N L Q R,P M Q R,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k B I O,k B K O,k D J E,k G S M,k D G T,k D M F,k B G S,k B I R,k D L G,k I B F,k D M B,k G S O,k B I A,k A S O,k B B J,k B Q L,k D F A,k I F S,k B B I,k B K R,k B L B,k E S I,k E G Q,k E G R,k F R S,k G A R,k D J A,k G R R,k E E M,k F J J,k D J O,k G T F,k E I A,k G A J,k B Q A,k E Q G,k E T A,k F K D,k A B S,k D S G]), ([P M Q R,N J M Q,P M S T,P Q S T],[k A A G,k I F T,k B K O,k I F Q,k B J K,k B J L]),
  ([N A B D,P M Q S,P Q S T,N M Q R],[k A A A,k A A E,k A A J,k A A K,k A A L,k A A Q,k I B E,k D M G,k B K T,k B L B,k D G T,k D M S,k A A O,k I B F,k E L J,k G A S,k B E K,k B I J,k F O O,k E E S,k E Q A,k G S B,k D G I,k B Q E,k F A K]), ([P G J K,P M Q S,P Q S T,N M Q R],[k A A A,k A A D,k A A E,k A A K,k A A L,k A A M,k A A Q,k I B E,k I G B,k D M G,k D D M,k D M F,k D M S,k A A O,k I B F,k B F M,k E B S,k E O F,k B D D,k B I J,k G Q L,k G I S,k E O I,k G S B,k D D Q,k D D G,k G R L,k F B L,k E M M,k B T B,k A T A,k F L L,k D I G,k E J I,k I A Q]),
  ([P M Q S,P M S T,P Q S T],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k B K O,k D L E,k D M S,k A A O,k I B F,k B E K,k B I J,k E Q A,k G S B,k I G A,k D K A,k D M G,k I G D,k E L J,k D A M,k D F I,k F F K,k F O K,k E J E,k B R F,k G I F]), ([P G J M,P E G O,P F I L,P A B D,P L S T,P B G J,P L M S,P M S T,P D I L,P D G J,P I M Q,P D E I,P L Q S,P Q S T,N D L M,P A G J],[k A A G,k A A J,k A A K,k A A M,k A A Q,k A J M,k I G E,k F G I,k B J I,k B Q R,k B K G,k D I R,k D L E,k E J A,k B K B,k D Q R,k D Q T,k D Q S,k B K I,k G I B,k F S Q,k G B A,k G B B,k G G Q,k A O G,k B R B,k B G F,k G B S,k G M D,k B G G,k F G B,k F S K,k D Q J,k E T T,k F A O,k G G G,k E B F,k G B K,k G D R,k F F M,k E A E,k D O D,k G O K,k F L O])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P B D I,N F L S,P G K M,P B G J,P M R S,P F I L,P A B D,P E G O,P D G K,N G K O,N M Q R,P E J M,P J M Q,P I M Q,P D E I,P L S T,P L Q S,P Q S T,P I R S,P B I L],[k A A J,k A A K,k A A M,k A A Q,k A R K,k D Q I,k A G F,k B Q R,k D I R,k D L E,k D Q R,k D Q T,k G A T,k F S Q,k F S R,k A O G,k G G Q,k G M D,k G O K,k F S K,k F L Q,k G D O,k G G G,k D O D,k D S I,k G B Q,k E R E,k F F O,k B M K]), ([P B D L,P D F I,P B G J,N B D I,P G K M,P F I L,P M R S,P E G O,P I M Q,N G K O,P E J M,P J M Q,P D E I,P A B D,P L S T,P L Q S,P Q S T],[k A A J,k A A K,k A A M,k A A Q,k A R K,k D Q T,k D Q R,k B Q R,k D L E,k F S Q,k F S R,k F T E,k G G Q,k G D O,k G B S,k D S I,k F G D,k E R E,k B M K]),
  ([P D F I,N B D I,P G K M,P I M Q,P F I L,P B G J,N D L M,N G K O,P E G K,P M R S,P E G O,P J M Q,P D E I,P A B D,P L S T,P L Q S,P Q S T,N J M R],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k A F J,k F O L,k E J S,k B J I,k D K R,k B Q R,k D L E,k A A O,k A I L,k B F Q,k G G T,k B R T,k G S S,k I G I,k G L O,k F G F,k F G J,k E G I,k D A B,k B M K,k D E L,k F O O,k F O T,k E R E,k E R G,k D S I,k D S Q,k G D O]), ([N F L M,P E G O,P D E I,P I M Q,P L Q S,P Q S T,P M R S,P D G K,P G K M,P F I L,P B G J,N D L M,N G K O,P E G K,P J M Q,P A B D,P L S T,N J M R,N M Q R,P I R S,P B I L],[k A A A,k A A G,k A A J,k A A K,k A A M,k A A Q,k F M A,k G D S,k B Q R,k D L E,k A A O,k A J B,k E G M,k G G T,k G I T,k E J D,k I G G,k G I E,k I G J,k B O E,k F L Q,k A D O,k G O K,k D T T,k G G Q,k F S Q]),
  ([N D E G,N D L M,P A B D,P I M Q,P D E I,N G K O,P G I L,P L M S,P M S T,P L M R,P L Q S,P Q S T,P B G J,P I J S,P D G J,P A G J],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A J I,k A J K,k D A R,k B J F,k I G E,k A E M,k A I E,k A E S,k B R F,k B K G,k D L E,k A A O,k A L L,k G D F,k B J E,k B K B,k A I G,k F E A,k B S Q,k B K I,k B E K,k G S A,k A L K,k A S S,k E B M,k A I F,k E J D,k D K M,k I G F,k G T T,k G I E,k D K A,k B D O,k B B K,k D J L,k I G K,k B A T,k E B F,k E K L,k G Q J,k B B B,k E T T,k F A F,k E S O,k F E G,k B M K,k D T E,k D O S,k F G D,k F S B,k G B G,k G G Q]), ([N D L M,P G I L,P L Q S,P Q S T,N G J K,P A B D,P I M Q,P L M S,P M S T,P L M R,P I J S],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B J M,k I G E,k B B F,k B J I,k D D M,k B K G,k D L E,k D M S,k A A O,k B J L,k B K B,k A S T,k E M D,k B K I,k B E K,k E O M,k G S A,k E M E,k A S S,k G S S,k B I D,k D K M,k G T T,k B D G,k B Q O,k D A M,k D B Q,k D F I,k B D F,k F E B,k A Q M,k D D R,k E I T,k F O R,k G E F,k B R G,k I G L,k F K M,k F O K,k F O L,k E K R,k D K A,k B Q B,k B T Q,k I E A,k E T K,k D O D,k E A A,k B R T,k F D F,k G L O,k F T G]),
  ([P A B E,N F I J,P M R S,P I M Q,P B G K,P G K M,P D E I,N A D L,P E I L,P E F L],[k A A J,k A A K,k A A M,k A A Q,k E T E,k E T D,k B Q R,k D L E,k F G Q,k B T G,k B T I,k E I J,k E G D,k G L L]), ([P D F I,P E G K,P G K M,P I M Q,N B D Q,P F I L,N B D L,N B E G,N E I J,P B G K,N A D L,P E I L,P L S T,P L M S,P M S T,P D I L],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k A K R,k E J O,k B R G,k B K G,k D L E,k E K M,k B K I,k G D S,k I G O,k B L M,k B L R,k B L S,k F E L,k F J K,k G D O,k G G Q,k E K A]),
  ([P I M R,P E I L,P L Q R,N D F I,N G J K,N K Q R,P A B D,P D F S,P L S T,P B G K,P G K M,P F I M,P M R T,P D E I],[k A A A,k A A E,k A A G,k D J O,k G Q I,k B D R,k D O S,k B S A,k F E J,k G K M,k E K O]), ([N E I M,N B E G,N A D L,P E I L,N I M R],[k A A K,k A A Q,k D A A,k D L E,k E T E,k G G Q,k B L R]),
  ([P G I L,P L M S,P M S T,P I M Q,P L Q R,N G J K,P A B D,P Q S T,P L M R,P L Q S,P I J S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B J F,k E O G,k I G E,k I G M,k B B F,k B J I,k B F L,k D D M,k B K G,k D M S,k A A O,k B J E,k B K B,k A M E,k A M O,k D Q M,k D T S,k A M M,k F R L,k A S T,k E M D,k B K I,k E O M,k G S A,k D Q F,k A M R,k F F G,k G B J,k A S S,k G S S,k B I D,k D K M,k D R D,k A G D,k B D G,k D A M,k D B Q,k D F I,k B T B,k B D F,k A I D,k E T I,k F E B,k A R E,k E T L,k F E R,k A L M,k B M K,k A D G,k E I T,k A Q Q,k B Q B,k G E F,k B M R,k I G Q,k F L Q,k I G R,k I G S,k F S B,k A F S,k B S A,k F E G,k G I T,k E K L]), ([P D E I,N D F I,P B G I,N G K O,P G K L,P L M R,P M R S,P I J O,P A B D,P Q S T,P I M Q,P E I M],[k A A A,k A A G,k A A K,k A A L,k A A Q,k F S B,k F S Q,k D M F,k A A O,k G S O,k G D D,k D R E,k A F S,k B S A,k G I T,k G M K,k E K L,k D T E,k F E J,k E Q M,k B M K]),
  ([P E I J,P L M O],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k G D K,k B Q R,k D O A,k A A O,k A J E,k G E F,k E I S]), ([P E I M,P I M Q,N E I J,P L Q S,P Q S T,P A B D,P B G I,N G K O,P G K L,P M R S,P I J O,N I L M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B R G,k B Q R,k D L E,k D M F,k E I J,k F M G,k F S Q,k G S J,k G S O,k E A A,k I I A,k G D D,k A K M,k E J O,k D R E,k E K O,k F J K,k G E R,k B L S,k E T D,k B T G,k B T I,k G L L,k E G D]),
  ([P F I M,P E I L,P E G J,P A B D,P Q S T,N E I M,P I M Q,N I M R,P L Q R,P D F I],[k A A A,k A A B,k A A G,k F T E,k E J O,k D T T,k G D D,k I G S,k D R E,k F D J,k F J L]), ([N F I M,N I M R,P M R S,P G K M,P F G K,P F I L,N B D F,P L M R],[k A A K,k A A M,k A A Q,k D E K,k D L E,k G L L,k B O O,k B R T,k E T J,k F O R,k D T R])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N I M R,P D F I,P I M Q,N G K O,P A B D,P Q S T,N I L M,P G K M,P L Q R,N E I M,P E G J,P M R S,P L M R],[k A A A,k A A B,k A A G,k A A M,k E J O,k D D R,k G I L,k D O D,k I I F,k F T E,k I I E,k G D D,k G E B,k D R E,k B T Q,k F J L,k F D J]), ([N E I L,N B D F,P L Q R,P E G J,N F I J,N M Q R,N G K O,P F J L,N I L M,P G K M],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k D F R,k B D S,k G E B,k B K J,k D D R,k A A O,k B Q B,k B T Q,k D F K,k D L B,k G I L,k F D F,k F D J,k G S B,k A O Q,k A Q E,k D E L,k F O T,k D T M,k E E I,k E T F,k F F D,k E R D]),
  ([N A D L,P B E G,N G K O,P L M O,P G K L,P E G J,P F J L,P A B D,P L M S,P M S T,P I J O,P F I L,P B F I,P D I L],[k A A A,k A A B,k A A K,k A A M,k A A Q,k E T F,k E T B,k D K R,k A G L,k A A O,k F D I,k E L A,k F Q B,k D Q K,k F E M,k F E S,k D E L,k B Q B,k F F D,k E R D]), ([P B E G,N J M R,N B D F,P G K M,P L M R,N G K O,P L M O,P E G J,P F J L,P A B D,P L M S,P M S T,P I J O,P F I L,P D I L,N F I J],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k B D S,k F D F,k F D J,k B D R,k B K J,k A G L,k D D R,k D L E,k D O A,k A A O,k I I J,k D K Q,k D L B,k A B G,k D T O,k G S B,k D S B,k F O R,k F O T,k B R T,k D E L,k G L O,k F I O]),
  ([N D L M,P D F I,P B G J,P I M Q,N G K O,P E G K,P D E I,P A B D,P L S T,P L Q S,P Q S T,P D G K,P I R S,P L M S,P M S T,P D G J,P A G J],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A Q,k I G E,k B F K,k D D R,k B K G,k A A O,k B K B,k B K I,k B E K,k G S A,k D K M,k F M K,k F O L,k G E B,k G I L,k A K M,k B R F,k E I G,k E K M,k I G F,k G T T,k D K A,k I G J,k I G K,k A G I,k A G G]), ([P D F I,P L M S,N G K O,P B G J,P M S T,P A B D,P Q S T,P L Q S,P D G J,P A G J,P E G J,P I J O,N G I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B J F,k I G E,k B E I,k E J O,k A I E,k B K J,k D J E,k B Q R,k D D R,k B K G,k D L E,k D M F,k D O A,k A A O,k B J E,k B I T,k B K B,k E O R,k D K Q,k A I O,k B K I,k B E K,k G S A,k B F M,k B I M,k G Q T,k B J Q,k G S Q,k G S B,k E I D,k D K M,k D J B,k B D Q,k G I L,k G I O,k I I D,k A K R,k D O D,k E J S,k I I G,k A K O,k I I I,k G T T,k E K A,k I A M,k I I K,k A E Q,k B T Q,k B S Q,k G D O,k I I L,k D Q K,k D T M,k G B E,k F E L,k E T J,k D R D,k B L M,k B T G,k I G Q,k E T E,k G L O,k B M K,k F G M,k E R O,k D A J,k E G G]),
  ([N A D L,N B E G,N D F I,N G J K,N K Q R,P A B D,P E I L,P L S T,P G K M,P M R T,P D E I,N E I M,P L Q R,P D I L],[k A A A,k A A B,k A A G,k A A K,k A A Q,k B T M,k D J O,k A I Q,k A J Q,k A S A,k I G S,k A D T,k E T B,k E T O,k B K J,k B J O,k B K I,k D M F,k D M S,k A A O,k E J B,k G R R,k A D S,k B K K,k E I F,k B I M,k B G O,k G S S,k G F T,k B O L,k D A M,k B D F,k F L R,k B T Q,k G O K,k E G M,k G D S,k E K L,k F L B,k E R K,k B M K,k F G D,k I G R,k G B G]), ([N B E G,P E I L,N D F I,N G J K,P A B D,P L Q R,P D E I,P L M S,P M S T,P I M Q,P L Q S,P Q S T,N E I M,P L M R],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A Q,k A I Q,k A J Q,k F K L,k B J F,k I G E,k B J I,k A E Q,k B K G,k D L E,k D M S,k A A O,k A J O,k B J E,k B K B,k E I E,k B S M,k B K I,k B E K,k E O M,k G S A,k E I G,k G S S,k B I D,k D K M,k G T T,k B D G,k B Q O,k D A M,k I I O,k B D F,k D T R,k D T T,k B S Q,k B T Q,k F L Q,k F O L,k B R F,k G G Q,k G G T,k I G F,k G O K,k D K A,k E G M,k F S R,k G D S,k E B F,k E T T,k F A G,k E R E,k B M K,k F G D,k I G R,k G B G]),
  ([P E I L,N D F I,N G J K,P L M S,P M S T,P L Q R,P A B D,P D E I,P I M Q,P L Q S,P Q S T,N E I M,P L M R],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k A I R,k A J Q,k I G E,k I I Q,k E I D,k B J I,k B K G,k D M S,k A A O,k A O S,k A J O,k B K B,k E I E,k B K I,k E O M,k G S A,k D E S,k G S S,k B I D,k D K M,k D F I,k A Q K,k F D E,k F D D,k D O K,k F M Q,k F M T,k A S I,k F D I,k A S F,k E S Q,k E T T,k B R L,k D S D,k E B G,k F I S,k I E A,k A J L]), ([P I J O,P A B D,N G J K,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k I G E,k B K O,k B K G,k B K M,k D M F,k D M S,k A A O,k B K B,k D M I,k I B F,k B K I,k B K L,k G S O,k E O M,k G S A,k G S Q,k B F M,k B I J,k B I M,k B J J,k B I D,k D G M,k D K M,k G S B,k B J B,k B D R,k B D G,k B Q O,k D A M,k D B Q,k D F I,k B D F,k D K E,k A I E,k B F A,k I G T,k D J B,k I I M,k I I B,k B R G,k I I D,k A I R,k I I R,k A O O,k G E B,k G F J,k I F I,k B T Q,k B R L,k E B G,k E K O,k F M I,k F L B,k E T T,k F D I]),
  ([N E I L,P F L Q,P E G J,N I L M,P E K M,N G K O,P A B D,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k G E B,k D F T,k A R K,k B T Q,k E B G,k E K O,k A R J,k F L B,k B R L,k F D I,k F M I,k E T T]), ([P L Q R,P B E G,P E G J,P D I L,P A B D,P F L Q],[k A A A,k A A B,k A A G,k E B G,k E K O,k E T T,k F L B,k F D I]),
  ([P B E G,P F L Q,P A B D,P G K M,P Q S T,P L M Q,N G J K,N J L Q,P E I L],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B E I,k B K O,k D L E,k D M S,k A R O,k I B F,k B I J,k G S B,k B D G,k D A M,k D B Q,k D F I,k B D F,k A G Q,k A L I,k A Q M,k D D R,k F D T,k A J O,k I J A,k D J E,k G S M,k D O T,k F E Q,k F F J,k B D J,k A E R,k D Q L,k E F M,k D K I,k F K M,k F O R,k G T I,k D O I,k B R T,k F D D,k G L F,k E J O]), ([P B D I,N I J R,P E G K,P G K M,P L M Q,P A B D,P D I L],[k A A A,k A A B,k A A J,k A A K,k A A Q,k A G I,k A E T,k D L E,k D Q L,k E F E,k F O L,k G G L,k B R F]),
  ([N D E G,N I J R,P L M Q,N B D F],[k A A A,k A A B,k A A J,k A A K,k A A M,k A A Q,k B R F,k A I L,k B Q R,k D L E,k A A O,k B R T,k G G L,k G L F,k G D K,k G I T,k E G J]), ([P F I J,P D F L,P L M Q,P A B E,P B E I],[k A A A,k A A B,k A A Q,k E J O,k A A O,k E Q L,k G I T,k D S T])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P D F L,P J R S,N I J O,P L M Q,N B E G,P D G I,P A B D,P E G K,P G K M,P D I L,P F I L,P F L Q,P Q S T],[k A A A,k A A B,k A A K,k A A L,k A A M,k A A Q,k D O I,k E K R,k D L E,k G T I,k I J E,k A J G,k E I D,k B T S,k G G L,k B L R,k I J F,k D E D,k G L F,k D R F,k B T G]), ([P J R S,P F L Q,P Q S T,P E G K,P G K M,P L M Q,P A B D,P D I L,N I J O,N B E G,P D G I,P F I L],[k A A A,k A A B,k A A L,k I J G,k F L B,k B S R,k E T T,k I J D,k E B J,k G T I]),
  ([P F L Q,N I J O,P A B D,N G J K,P Q S T,P G K M,P L M Q,N J L Q,P E K M],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A L,k A A Q,k B E L,k B E M,k B B J,k D B K,k B A J,k B F M,k D F I,k B B M,k B A K,k I I T,k I J B,k A E Q,k B T Q,k B S Q,k F M K,k I J I,k D K I,k B D J,k G S M,k E B G,k E K O,k E T T,k F L B,k B S R]), ([P D L M,N F L M,P M R S,P B E I,P F I L,P E F I,P L M Q,P A B D],[k A A K,k A A M,k A A Q,k A O R,k D Q L,k D L E,k A O Q,k F E L,k B L M,k B T G,k E T E,k G L T,k D T R]),
  ([P A B D,N G J K,P Q S T,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I I S,k B B E,k B Q R,k B K G,k D L E,k A A O,k B K B,k D M I,k B B J,k B E L,k B E M,k B K I,k B E K,k E O M,k G S A,k B F M,k B B M,k B I D,k D G M,k D K M,k D D R,k D J A,k D J O,k G I L,k B E O,k B E Q,k I J J,k B A S,k G K M,k B A A,k D B E,k D E D,k A T T,k A I O,k D O D,k E G B,k E I D,k B S F,k G T T,k B T S,k I J K,k F O R,k F O T,k B R T,k D E L,k G L O,k F O G]), ([N D L M,P D F I,P F J L,P F I L,P E G J,P Q S T,P M R S,N A B D,N M Q R,N G K O,P G K M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k E J O,k B K R,k B L B,k B K J,k D D R,k D G T,k A A O,k F O K,k F O L,k D K Q,k F O R,k G I J,k F Q B,k D K A,k B Q B,k G S B,k B L D,k G A I,k A E A,k E R B,k E D B,k G T T,k B D O,k G A Q,k D K I,k F J T,k G T I,k D S F,k E S R,k E S T,k E R I,k D E L,k E D D]),
  ([P B D I,N F L M,P F G J,N I L M,P D L M,P M S T,P D E O,P D I L],[k A A A,k A A B,k A A K,k A A Q,k A G I,k E E A,k B K G,k D G T,k E E M,k E E L,k G A I,k G L R,k G T D,k D K I]), ([P B D L,N B D I,N A B D,N F I J,N F L M,N I L M,P J O S,P D L M,P M S T],[k A A K,k A A M,k A A Q,k E E M,k B K G,k D L E,k G T B,k E E L,k D E D,k G L T,k E Q F,k B O O]),
  ([N F L Q,N G J K,P Q S T,P M S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I J L,k B E I,k B K O,k D D O,k B K G,k B K M,k D G T,k D M F,k D M S,k A A O,k B K B,k D M I,k A A S,k B K R,k B K S,k B L B,k I B F,k B K I,k B K L,k E O M,k G S A,k B A S,k B F M,k G S D,k B L M,k E I D,k A S O,k B G O,k B I J,k B I D,k D K M,k G I T,k F R G,k G K K,k G S B,k I E A,k D K E,k B D F,k D F I,k D D R,k A Q K,k G I L,k G I O,k I J M,k I J O,k E Q G,k I J Q,k B Q B,k F E L,k G D S,k B O Q,k E S F]), ([N B D L,P F L Q,N A B D,P A G I,P D I L],[k A A A,k A A B,k A A G,k A A L,k E S I,k A G I,k D J E,k B L K,k E K O,k F L B]),
  ([N F L M,N B D I,P B D L,N A B D,N I L M,P J O S,P M S T],[k A A A,k A A Q,k B L K,k A A O,k F Q B,k G I T,k I J Q]), ([N B D I,N A B D,P F I L,P B D L,P J O S,P M S T,P F L Q,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k B L K,k I G E,k A A S,k B G Q,k F L B,k D M I,k B L M,k E K O,k B F M,k D F T,k G S O,k I J T,k E D E,k E E T,k B L E,k A O M,k E J O,k D E D]),
  ([P F I J,P F L M,P E G J,N A B D,P Q S T,N M Q R,N G K O,P G K L,P L M Q,P B D I,P M R S],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A Q,k B E I,k E F I,k A Q M,k B K R,k B L B,k B F M,k D G T,k D O A,k A A O,k E M Q,k A F I,k B E K,k E D E,k E M T,k F K M,k F K O,k F K Q,k G A Q,k D J B,k B D L,k B Q B,k G M L,k D K A,k E Q J,k E R B,k D R T,k F J O]), ([P F L M,P F L Q,P Q S T,P J O S,P F I L,P E G J,N A B D,N M Q R,N G K O,P G K L,P L M Q,P B D I,P M R S],[k A A J,k A A K,k A A L,k I K B,k B K Q,k B K R,k B G Q,k B F M,k E G J,k F K G,k A O R,k A K R,k D E D,k E K L,k G S J]),
  ([N G J K,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I J L,k I J R,k B E I,k B K O,k D D O,k B K G,k B K M,k D G T,k D M S,k A A O,k B K B,k D M I,k B K R,k B L B,k B A J,k I B F,k B K I,k B K L,k G S A,k B F M,k B A K,k A S O,k B I J,k D K M,k A T S,k F R G,k G S B,k B D R,k B D G,k B Q O,k D F I,k B D F,k D K E,k A E M,k I J S,k I K A,k I K D,k G I T,k I J O,k F K G,k I J M]), ([P F L Q,P I K R,P D F L,P Q S T],[k A A A,k A A G,k A A L,k A A Q,k E K R,k E K O,k G T J,k G S M,k D M B])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N F L M,P B D L,P M S T,N A B D,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I K E,k B K O,k B K R,k B L A,k B L B,k D D M,k B K G,k D G T,k D L R,k D M F,k D M S,k A A O,k B K B,k D I M,k I B F,k E I A,k B K I,k B E K,k G I S,k G S A,k B F M,k B G I,k B I J,k A O B,k B E J,k D D Q,k D G M,k G Q L,k G S B,k G I R,k G R L,k F L T,k A S T,k D E L,k G R G,k A S S,k I K F,k G K I,k G K L,k B B I,k G R K,k G S O,k G S Q,k B J D,k E E K,k G K G,k B J E,k F O T,k F Q A,k G R I,k B L F,k B L I,k E B T,k E D L,k B O B,k F L K,k G O K,k G O E,k F L M,k G A G,k E S R,k F J R,k D S E]), ([P D F L,N E F I,N A B D,P F L M,P M R S,P L M Q],[k A A A,k A A B,k A A K,k A A L,k A A Q,k E K L,k E D E,k B F M,k D M F,k B L E,k G S J,k E J O,k D E D]),
  ([P B D I,N A B D,P Q S T,P M S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I K E,k B K O,k A A S,k B K R,k B L A,k B L B,k D D M,k B K G,k D G T,k D M F,k A A O,k B K B,k D M I,k I B F,k B L M,k B K I,k G S A,k B F M,k A S O,k D G M,k G Q L,k F R G,k A S T,k A G I,k A S S,k I K G,k E E T,k A O R,k I K I,k F K M,k F L A,k G A D,k D F A,k B L I,k G S J,k G S O,k G S Q,k E F J,k E M K,k B B B,k F F I,k F M E,k B O I,k F M D,k E S K,k E M G,k D R T,k G A L,k F J M]), ([P F L M,N A B D,P F I L,P D F L,P M R S,P L M Q],[k A A J,k I K I,k B K Q,k A O R,k E G J]),
  ([N A B D,P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I K E,k I K J,k B K R,k D D M,k B K G,k D M S,k A A O,k D M I,k B L K,k E I A,k B K I,k B F M,k E L A,k F L B,k A O B,k G Q L,k D E L,k G I M,k I K K,k G I S,k I K G,k A F Q,k F F A,k A B E,k B M B]), ([N A D L,N E K O,N F I M,P E K M,N F G J,P B E J,P A B F,P G I L],[k A A D,k A A M,k D D M,k A S T,k E T M,k A S S,k E R R,k E T F,k B M A,k F G S]),
  ([N B D L,P L M R,P E K M,P M R S,N F G J,P G I L,P I M R,N F I J,P D F L],[k A A A,k A A D,k A A G,k A A I,k A A K,k A A M,k A A Q,k B J B,k A F Q,k B J T,k B K J,k B T F,k D D M,k D M S,k A A O,k B J A,k B R S,k B S A,k B J S,k A S T,k F F A,k E M D,k D S K,k E K A,k A S S,k A G T,k B M B,k G S S,k F E L,k D A J,k D E I,k G D Q,k B F I,k A S I,k D A B,k A S F,k I K M,k D T M,k F G G,k F O T,k B M A,k E R F]), ([N E J K,N B F G,P E K M,N D F J,P G M Q,N D L Q,P G I L,N F G J,P A B D,N F I M],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A Q,k D A D,k B R J,k B K J,k D M F,k D M S,k A S T,k B K K,k A S S,k B G O,k B I J,k F S S,k G S B,k A S F,k D A B,k B R L,k F L M,k D O D,k B R S,k D S K,k F T A,k E R F,k F G R,k B M A]),
  ([P A B F,N D I M,P M R S,P E K M,N D F J,P G M Q,N D L Q,P G I L,N F G J,P A B D,P I M R,P B F L,P L S T],[k A A D,k A A J,k A A K,k A A M,k A A Q,k D R R,k A O E,k D D M,k D M F,k A A O,k G O K,k A O D,k D R O,k B R B,k I K Q,k F S M,k F O B,k G D L,k B R K,k G O E,k G G J]), ([P D F L,N F I J,N F G J,P M S T,P I K R,P Q S T],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k I G E,k I K E,k I K F,k I K L,k B K O,k A O E,k D D M,k D D Q,k B K G,k D L R,k D M F,k D M S,k D O A,k A A O,k B K B,k D M I,k I B F,k B K I,k G S A,k B J Q,k G R L,k B F M,k B G I,k B I J,k D G M,k G Q L,k G K I,k G S B,k B B I,k D E L,k G S J,k G S O,k G S Q,k B J D,k G K G,k B J E,k G R I,k I K O,k A B I,k A F M,k D Q L,k D Q Q,k D Q T,k D S D,k D S E,k F O T,k G B S,k F J A,k I K R,k A A T,k A B R,k B M B,k B O E,k B M M,k F K A,k A K B,k D D T,k D O T,k F T J,k F F T]),
  ([N F L M,P M S T,P Q S T],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I K E,k B K O,k D D M,k D M F,k D M S,k A A O,k B K B,k I B F,k B E K,k G I S,k G I T,k G S A,k B I J,k B E J,k D D Q,k D G M,k G S B,k G I R,k G R G,k I K S,k F L T,k F M B,k A F D,k B R L,k B T B,k A G J,k A S F,k A F B,k F J G]), ([N F I J,N A F I,P E K M,P M R S,N E G I,P I M Q,N D G J,P A B D,N A F L,N G L M,N I L M,P F S T,P F Q S,N D F I],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A Q,k E R S,k D F D,k B S A,k B J T,k B K J,k D M S,k A A O,k D O R,k B J S,k B K K,k B I J,k G S B,k B T B,k F M F,k F M L,k E T S,k E T T,k B S L,k F A I,k F S E,k D F F,k G E A,k F S G,k A J S,k D A B,k F G A,k F S D,k E R J,k B M A]),
  ([N E J O,N E G I,P I M Q,P M R S,P A B D,P F S T,P F Q S,P E K M,N D F L,N D G J,P G I L,N A F L,N I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k D F A,k A S K,k B R K,k B J T,k B K J,k D G J,k A O A,k D D M,k D M S,k F K S,k B J S,k B K K,k G S J,k D E F,k A S T,k B I J,k A E J,k A K R,k E M K,k G S B,k I L A,k A S F,k D A B,k G M K,k B R L,k F M E,k F M I,k E T S,k E T T,k B S L,k F A I,k E R J,k B M A,k F E F,k F G A,k D O Q,k F S E,k F S G,k D F F]), ([N D F L,N E I J,P Q S T,P A B D,P E K M,N I L M,P F L M,P M R T,N M Q R,P D E G,P G J K],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B A E,k F L A,k B K O,k B R G,k D D M,k B K I,k D M F,k D M S,k A A O,k B A G,k I B F,k G Q L,k A S R,k B G O,k B I J,k F K M,k G S B,k B O T,k D F A,k G S J,k G S O,k G S Q,k B A T,k E B F,k G Q F,k G Q J,k E M L,k B B B,k I L B,k A S I,k G F E,k G E A,k E S M,k E M G,k D T E,k G G R,k F S B]),
  ([P M S T,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I G E,k I K E,k I K L,k I K T,k B Q R,k B K G,k D M F,k A A O,k B K B,k D M I,k B K I,k G S A,k B F M,k E G J,k D G M,k G Q L,k G D J,k G D K,k B R B,k I L D,k A L B,k E K L,k A L A,k G S J,k D Q L,k B B J,k D F A,k B B I,k F E Q,k B T O]), ([P F L M,N B E G,P A B D,P Q S T,N J L Q,P E G I,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k B E I,k B Q R,k D M F,k A A O,k B K E,k D M K,k B E G,k G S A,k D M J,k E G K,k D G O,k D K O,k B A S,k G D I,k E K O,k I K F,k G S O,k G R G,k I J J,k B T O,k G D J])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N F G J,P D L M,P M R S,P A B E,P E F L,N G L M],[k A A K,k A A M,k A A Q,k B T F,k D D Q,k D M F,k E T D,k G R K,k D T R]), ([P E J K,N E J O,P Q S T,P A B D,P E G I,P D F L,P G I L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A S G,k I L E,k A Q R,k B K O,k B R K,k D G J,k B Q R,k A A O,k B K E,k D M K,k A Q Q,k E I K,k A S E,k E I L,k E I M,k E I O,k F O O,k G D L,k B K D,k B K F,k D M J,k D M L,k D K O,k D M Q,k B I G,k D Q O,k A M M,k E I Q,k A F Q,k F E Q,k F E T,k F F G,k B G L,k B L T,k D A Q,k B E Q,k I L F,k A T K,k G D T,k G I T,k E G L,k I L G,k B S A,k G I S,k G M G,k A I O,k D A M,k D J R,k B D F,k A I D,k G T G,k G T L,k E A A,k E T G,k I G O,k B M K]),
  ([P A B E,N G K O,N F L M,P L Q S,P Q S T,P B E J,P B E I,P I M Q,P G I L,P E G I],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k B J M,k I K T,k D R L,k A Q R,k D R J,k E S B,k B J I,k B K O,k B F L,k B Q R,k G D F,k D I R,k D L E,k A A O,k B J L,k B K E,k A Q Q,k B T Q,k E B L,k I B F,k A S S,k B E K,k G I T,k G S A,k E B M,k E T E,k G S R,k B B D,k E R T,k D K O,k E A A,k D M Q,k A M M,k F S L,k G T T,k F O L,k B R F,k A O G,k G G Q,k G L O,k E B B,k F O G,k G D O,k A G M,k D R F]), ([N B E G,N D L S,P F I L,P A B D,P D E J,N D L Q,N F L S,N I L S,N M Q R,N E I M,N E J K,N E F O,N A B E,N G K O],[k A A A,k A A J,k A A K,k A A L,k A A Q,k A B L,k B L R,k E Q D,k B R A,k D L E,k A A O,k B M K,k A O G,k B S Q,k G G Q,k G S A,k G M D,k B I E,k D K M,k F S K,k D M Q,k G G G,k G O K,k G B Q,k F L Q,k F F O,k D O D]),
  ([N D L M,N F L S,P A B D,N F L Q,N G J K,N B D G,P D E J,P F I L,N I L S,N E J K,N A B E,N G K O,P Q S T,N E K O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k I J L,k B M A,k A R L,k B K O,k B K J,k B Q R,k D D R,k D L E,k A A O,k B K E,k D D L,k B M S,k D G Q,k B E K,k G S A,k B K D,k B K F,k D D K,k B B A,k G S B,k B I F,k D G O,k D I L,k D K O,k B I E,k G I T,k D F I,k B I G,k F G G,k F O I,k F O R,k D M Q,k D G G,k A B I,k A Q G,k G T T,k G T G,k G T L,k B J M,k D Q R,k D S F,k B J L,k F S Q,k A I K,k D Q T,k I L K,k A E R,k F I R,k F K G,k D K A,k D O D,k B R T,k F D F,k G L O,k F T G]), ([P D L M,N G K O,N E I J,P Q S T,P I M Q,P A B D,P L Q S,N A B E,N F I J,P G I L,P E G I,P D F L,P B E I],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k A G O,k B B F,k B J I,k B F K,k B F L,k B L M,k G D F,k D L E,k A A O,k B B T,k E F Q,k D Q L,k E L I,k A S S,k G S A,k G S R,k A F Q,k F E Q,k F E L,k D K M,k D M Q,k B S A,k B L Q,k B L R,k D E D,k G D O,k I I D,k E K A,k G G Q]),
  ([N G J O,P D E J,P A B D,P D F L,N E J K,P Q S T,N E K O,P G I L,P E G I],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k A Q R,k A R L,k B K O,k B K J,k D D Q,k G D F,k A A O,k B K E,k A Q Q,k A R M,k B R I,k D G Q,k A S S,k G S A,k B K F,k D M J,k A J J,k G S B,k B I F,k D G O,k I A T,k D O T,k B D F,k B Q E,k D A B,k B I G,k D G E,k A E E,k A G S,k D G G,k G T G,k G T L,k B J M,k E K R,k B J L,k B A S,k G K J,k G K M,k E A I,k I L J,k B M A,k I L M,k F G G,k I L L,k D Q T,k A L F,k A L E]), ([N E J O,P E G I,P G I L,P A B D,P Q S T,P D F L],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A Q R,k I L E,k I L I,k B B F,k B K O,k B R K,k D G J,k D M S,k D O A,k A A O,k B K E,k D M K,k A R L,k A R D,k I B F,k G S A,k B K D,k B K F,k E L Q,k B R I,k B I J,k B J R,k B I F,k D G O,k I A T,k B I E,k A J J,k G S B,k B I G,k D G E,k D M Q,k D O T,k A S F,k B Q E,k D A B,k G E I,k D G G,k I L O,k A E F,k G T G,k G T L,k B B I,k B D G,k G E J,k G R L,k B J M,k E A L,k E K R,k G S J,k G S O,k A E D,k A G R,k A O B,k B J L,k G F R,k G K J,k E T A,k E T K,k D R J,k F E Q,k F F J,k D E L,k G R I,k D S E,k D T R,k D T T,k B M A,k D Q T,k F O T,k F F S,k G B S,k F T J,k I K R,k D D T,k B M B,k F K A]),
  ([N D L M,N A B E,P A B D,P E J O,P Q S T,P D F L,P F I L],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k A A R,k I L E,k B K O,k G R T,k B L M,k B Q R,k D I R,k D L R,k D M F,k D M S,k A A O,k B K E,k I B F,k G S A,k B K D,k B I J,k I A T,k B I E,k G S B,k B G T,k D M Q,k A S I,k D M L,k F O O,k A D E,k A D D,k B O L,k A B M,k B M M,k F F L,k F G K,k A J T,k A F M,k D Q S,k G E F,k G I D,k G B A,k B M R,k E F J,k A Q F,k G B D,k G D T,k G M E,k A R Q,k G S O,k G S Q,k A M S,k B J K,k F S K,k F S Q,k B J L,k G G I,k G G R,k D Q T,k E F B,k G B Q,k G O K,k F F Q,k F L R,k D O D]), ([N A B E,P E G I,P A B D,P G I L,P Q S T,P D F L],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k I L E,k I L Q,k B E I,k B B F,k B K O,k G R T,k B L M,k G D F,k D M S,k A A O,k B K E,k B E G,k B B T,k A S S,k A T G,k G S A,k B K F,k D M J,k A T J,k I L R,k B I F,k D K O,k I A T,k D Q L,k B I G,k B G T,k F E M,k F E O,k F E Q,k D M L,k A B L,k B L O,k B L Q,k B M I,k A O D,k A O F,k F F E,k D J A,k B E O,k B E Q,k I L F,k G D S,k G I S,k G I T,k E F A,k D J R,k A O K,k G M I,k G T G,k G T L,k B L S,k I L M]),
  ([P I M Q,P D L M,P Q S T,P G I L,P A B D,P E G I,P D F L],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k A Q R,k I L Q,k I L S,k B K O,k B F L,k B Q R,k D M F,k D M S,k A A O,k B K E,k A Q Q,k D R J,k I B F,k A M M,k D Q L,k E L I,k B E K,k G S A,k B I J,k A F Q,k F F G,k B E R,k B I E,k B I F,k D K M,k G S B,k B E Q,k B G R,k D M Q,k B I G,k A S I,k I L F,k D M L,k G D L,k G D T,k G I T,k A T K,k E G L,k B S A,k I L G,k A I O,k G I S,k G M G,k D A M,k D J R,k B D F,k A I D,k G T G,k E A A,k E T G,k I G O,k B M K]), ([N I M Q,N B E G,P Q S T,P A B D,P E G I,P D F L],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k I L E,k B K O,k A G K,k D M F,k A A O,k B K E,k B E K,k G S A,k B K D,k B K F,k I A I,k B I F,k G S Q,k G T L,k B G M,k B I G,k B B J,k D I T,k D J R,k B B I,k B E Q,k D A E,k I L F,k G I S]),
  ([P F G J,P A B E,P E J O,P I M Q,P A B D,N D L M,P Q S T,N F L M,P I R S,P G I L,P D E L],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k A S Q,k B B F,k B K O,k B Q R,k D L E,k D M F,k D M S,k A A O,k B K E,k A S T,k I B F,k D R M,k B E K,k G I S,k G I T,k G S A,k B K D,k B K F,k A S S,k B I J,k A F B,k B I F,k D I L,k D K O,k B I E,k G S B,k B I G,k F O I,k D M Q,k A S I,k B D G,k B Q O,k B T B,k D A M,k D F I,k D J R,k A Q A,k A Q B,k A R A,k G D T,k A R G,k B D F,k A E M,k A L O,k A I I,k G T G,k A O K,k G M R,k A I F,k B J M,k E J D,k B R G,k B J L,k G I E,k E B M,k E G M,k G T T,k I G K,k D K A,k F A M,k D T T,k F S K,k F S Q,k F G L,k G G Q,k D R F,k G O K,k G D M]), ([P E G I,P G I L,P Q S T,P A B D,P D F L],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I L Q,k I L S,k B K O,k B Q R,k D D M,k G D F,k D M F,k D M S,k A A O,k B K E,k D R J,k I B F,k A J B,k A S S,k B E K,k G S A,k B K D,k A G K,k I M A,k B I J,k B E J,k D I L,k B I E,k B E R,k I L T,k G S B,k D M Q,k B E Q,k F O I,k A S I,k I L F,k A Q A,k G D T,k G I T,k A O K,k B R G,k F O M,k G G O,k I K F,k G K G,k D J K,k B G E,k I M B,k B T F,k D A E,k D R F,k D R I,k G R I,k G D Q,k G O K]),
  ([P G I L,P D F L,P Q S T,P A B D],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M D,k B K O,k D D M,k D M F,k D M S,k D O A,k A A O,k B K E,k D M K,k A Q M,k B O T,k D F A,k I B F,k G S A,k B K D,k D M J,k E M B,k A O B,k A E A,k G S O,k B G O,k B I J,k B J R,k D G O,k B I E,k G S Q,k G S J,k B J K,k E K O,k G S B,k D M Q,k B J L,k B A S,k G K G,k G K O,k D E L,k D F I,k A Q T,k D F F,k D F G,k G E A,k G I S,k D F M,k B F I,k G K R,k A S I,k I K O,k A S F,k A B I,k A F M,k D Q K,k D Q Q,k B R L,k D S E,k F O T,k F T O,k F M D,k I K Q,k I K R,k D O T,k F K A,k A B J,k D D T,k B M A,k F T J,k F F S]), ([P F L S,N D L S,P D F L],[k A L E,k A L F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([P I M R,N D L M,N G J K,N F L Q,P A B D,P D E J,N F L S,N A B E,N G K O,P Q S T,N E K O,P D I L,N D L S],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A Q,k I J L,k B M A,k B K O,k B R L,k D D R,k A A O,k B K E,k D D L,k F O O,k G S A,k B K D,k G B R,k D G O,k D K O,k B I E,k F O R,k G I L,k D M Q,k G B S,k G O K,k F G A,k F L M,k D Q E,k D O D,k I L L,k A F F]), ([N D L M,N A B E,P Q S T,P A B D,P D F L],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k A A R,k I M E,k B K O,k B Q R,k D L E,k D M S,k A A O,k B K E,k D J E,k D J G,k I B F,k A J B,k G S A,k B K D,k D D K,k E K O,k B J L,k B I J,k E J B,k D G O,k D K O,k B I E,k B I Q,k B F M,k B A S,k G Q S,k G S B,k A S M,k D M Q,k B B O,k G Q L,k G I T,k D D R,k G E F,k D J I,k D F I,k G I L,k B M R,k A K O,k I L R,k A S F,k B M T,k B M A,k F G G,k D Q Q,k D Q T,k F S Q,k I M F,k I M G,k G G Q,k I I G,k B M Q,k F K G]),
  ([N A B E,P D F L,P Q S T,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M E,k I M I,k B E I,k B K O,k B L M,k B Q R,k D M S,k A A O,k B K E,k D M K,k D J E,k D J F,k I B F,k A J B,k G S A,k B K D,k D M J,k A M Q,k D Q O,k E K O,k B I J,k E J B,k D K O,k B I E,k B I Q,k A M M,k B F M,k G S D,k A M T,k A F Q,k B A S,k G Q S,k G S B,k A S M,k D M Q,k D T T,k B B O,k G Q L,k D R E,k G I T,k D D R,k G E F,k D J I,k D F I,k B S A,k G I L,k G I O,k B L S,k F E L,k F E M,k F J K,k D E L,k I I G,k F F D,k E K A,k G D O,k B L Q,k B Q B,k F D J,k E R D,k E T F]), ([P D L M,P D F L,P Q S T,P A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M E,k I M J,k B E I,k B K O,k B Q R,k D L E,k D M S,k A A O,k B K E,k D M K,k D A L,k D F E,k D J E,k D J F,k D J G,k I B F,k A J B,k B E K,k G S A,k B K D,k D M J,k D Q O,k E K O,k B J L,k B I J,k E J B,k D K O,k B I E,k A M M,k B F M,k F R L,k G S D,k A F Q,k B A S,k G Q S,k G S B,k A S M,k B D R,k D M Q,k D T T,k B B O,k G Q L,k G I T,k D D R,k G E F,k A D T,k D J I,k D A M,k D F I,k B S A,k G I L,k G I O,k B R G,k E Q Q,k E J S,k I I I,k B T Q,k G T T,k E T E,k G D S,k B T S,k E T D,k I G O,k I I D,k B T G,k B T I,k B M K,k F G O,k G L O,k E T J,k D K A,k E R O,k E G I]),
  ([N B D L,P D F I,P B G J,N D L M,N G K O,P I M Q,P E G K,P D E I,P A B D,P L S T,P L Q S,P Q S T,P D I L],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A Q,k F G I,k I L E,k A G I,k B K O,k B F K,k D D R,k A A O,k B K E,k B E K,k G S A,k B K D,k D K B,k D K O,k B I E,k F O L,k G E B,k G I L,k D M Q,k B R F,k E I G,k I G J,k G T T]), ([P D F I,P A B E,P B G J,P I M Q,N D L M,P Q S T,P D E I,N F L M,N G K O,P L Q S,P A B D,P L S T,P I R S,P L Q R,P D I L,P E G J],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k B K O,k B K J,k B F K,k B Q R,k D D R,k D L E,k A A O,k B K E,k D K Q,k B E K,k G S A,k B K D,k G S B,k D K O,k B I E,k F O R,k G I L,k D M Q,k D O D,k E J S,k A F F,k B R T,k G T T,k B S Q,k G M D,k G L O,k F O G,k D E L,k F O T,k F D F,k B T Q,k F O L,k I M L,k B R F,k A G G,k D Q Q,k D Q T,k I G K,k F S K,k D K A,k G G G,k F F M,k G B Q]),
  ([P D F L,P A B D,P Q S T],[k A A A,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M E,k I M J,k I M K,k B K O,k B Q R,k D L E,k D M S,k A A O,k B K E,k D A L,k D J E,k D J F,k D J G,k I B F,k A J B,k G S A,k B K D,k D D K,k E K O,k B J L,k B I J,k E J B,k D K O,k B I E,k B I Q,k B F M,k B A S,k G Q S,k G S B,k A S M,k B D R,k D M Q,k B B O,k G Q L,k G I T,k D D R,k G E F,k D J I,k D J K,k D A M,k D F I,k G I L,k B R G,k B G E,k A K O,k I M M,k A I R,k B O E,k D B E,k F K G,k D T B,k I I A,k B R D,k B R F,k G D O,k G G Q,k G O K]), ([N F L M,N D F L,P E K M],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A Q,k F L T,k B K J,k D M S,k A A O,k A F D,k B R L,k B K K,k F M B,k B I J,k A G J,k G S B,k A S F,k B T B,k F J G,k A F B]),
  ([P E G K,P A B E,N G K O,P Q S T,P A B D,P I M Q],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M O,k B E I,k B K O,k B K J,k B F K,k B F L,k B Q R,k A A O,k B K E,k D K Q,k G S D,k B E K,k G S A,k B K D,k G S B,k B E R,k B I F,k D G O,k D K O,k B I E,k B E Q,k B I G,k I M Q,k B D R,k G E B,k G E D,k D M Q,k B A S,k E G J,k F K Q,k G D K,k B R B,k B R G,k G D J,k D A M,k D J R,k I J J,k A I E,k G T G,k E B J,k I I D,k F A D,k F A E,k F A G,k F G Q,k D A B,k B M K,k F K S,k E R E]), ([N L Q S,N D F L,N E I K,N K S T,P L R S],[k A A A,k A A B,k A A J,k A A K,k A A L,k A A Q,k B J G,k A R M,k G T G,k D M F,k D G G,k G S O,k F K S,k A R R,k B R K,k A R Q]),
  ([N I J O,P A B D,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A L,k A A Q,k I L E,k I M O,k B E L,k B E I,k B K O,k G R T,k A A O,k B K E,k F L B,k B E G,k G S A,k D M J,k B S R,k B I F,k D G O,k I A T,k B F M,k A F A,k B I G,k I M Q,k B G T,k F K R,k F Q D,k B A S,k D M L,k A R S,k I M S,k B R L,k E B J,k F M I,k E T T]), ([P G J K,N A B E,P Q S T,P A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A K,k A A L,k A A M,k A A Q,k I L E,k A A R,k I M J,k I M T,k B K O,k B L M,k D D M,k D M F,k D M S,k A A O,k B K E,k F L A,k I B F,k G S O,k G S A,k B K D,k D M J,k B G O,k B I J,k D G O,k B I E,k B I Q,k G S Q,k B F M,k G S B,k I M Q,k D M Q,k G Q L,k B A S,k B A T,k E E T,k E B F,k E F J,k G Q F,k A S T,k G Q K,k B B B,k G D J,k G D K,k E M L,k B L O,k B M O,k B L S,k F F J,k I L D,k B O T,k I L B,k A S I,k G F E,k G E A,k E S L,k E M G,k D R T,k D G B,k F J Q]),
  ([N A B E,P A B D,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M J,k I M T,k I O A,k B E I,k B K O,k B L M,k D L E,k D M F,k D M S,k A A O,k B K E,k I B F,k G S O,k G S A,k B K D,k D M J,k B I J,k B J J,k E O S,k D G O,k D K O,k B I E,k B I Q,k G S Q,k B F M,k G S B,k I M Q,k B D R,k D M Q,k B D G,k D A M,k D F I,k B A S,k E E T,k E B F,k B D F,k A I E,k G Q K,k G D K,k I I T,k B L S,k I I D,k I J B,k F D S,k F E D,k A B L,k B L R,k A J O,k D O S,k B M K,k G G Q,k E T T,k G B G,k F G D]), ([N G J K,P A B D,P Q S T],[k A A A,k A A D,k A A E,k A A G,k A A K,k A A L,k A A Q,k I J L,k I M O,k I M T,k I O B,k B K O,k D M F,k D M S,k A A O,k B K E,k I B F,k G S O,k G S A,k B K D,k D M J,k B I J,k D G O,k B I E,k B I Q,k G S Q,k G S B,k I M Q,k D M Q,k B D G,k D F I,k G J L,k E B F,k B D F,k A Q M,k A E J,k I M R,k E Q T,k B T Q]),
  ([P A B D,P Q S T],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I M O,k I M T,k I O B,k I O D,k B K O,k B Q R,k D D M,k D M F,k A A O,k B K E,k F L A,k I B F,k G S O,k G S A,k B K D,k D M J,k B G O,k D G O,k B I E,k B I Q,k G S Q,k B F M,k I M Q,k D M Q,k G Q L,k B A S,k E G J,k E B F,k G Q F,k A S T,k G Q K,k G D J,k E M L,k B R B,k F K M,k B T L,k I L B,k F A B,k G F E]), ([N D F L,P G J K,P Q S T,P I M Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I O E,k F L A,k F L B,k B K O,k B F K,k D D M,k D G T,k D M F,k A A O,k B K E,k B K R,k B L A,k B L B,k B L I,k B L K,k G Q L,k G S A,k B K D,k G A D,k A S T,k F K M,k D G O,k B I E,k D F A,k F L T,k D M Q,k G S J,k G S O,k E F J,k E M K,k B B B,k F F I,k F M E,k B O I,k F M D,k E S K,k E M G,k D R T,k G A L,k F J M])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P G J K,P I M Q,P Q S T],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I L E,k I O E,k I O F,k B K O,k B F K,k B F L,k D D M,k D G T,k D L R,k D M F,k D M S,k A A O,k B K E,k B K R,k B L A,k B L B,k I B F,k B E K,k G Q L,k G S A,k B K D,k E I A,k B G I,k B I J,k B E J,k A S T,k D G O,k B I E,k A O B,k G S B,k A S S,k D M Q,k D E L,k I K K,k G I R,k G I S,k G I T,k D D Q,k G R G,k G R L,k I K F,k G K G,k G K I,k G K L,k G R I,k B B I,k G R K,k G T K,k G S O,k I K O,k B J M,k E E K,k B J L,k F O T,k F Q A,k B L F,k B L I,k E B T,k E D L,k B O B,k F L K,k G O K,k G O E,k F L M,k G A G,k E S R,k F J R,k D S E]), ([P D F L,N G J K,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I K E,k I M O,k B E I,k B K O,k D G T,k D M S,k A A O,k B K E,k A A S,k B K R,k B K S,k B L B,k I B F,k G S A,k B K D,k D M J,k B L M,k E I D,k A S O,k B I J,k B I F,k D K O,k I A T,k B I E,k G A S,k B F M,k G S D,k F R G,k G S B,k B I G,k D J O,k D M Q,k B D G,k D F I,k D J R,k B D F,k A Q K,k G T G,k D D R,k E K R,k G I L,k G I O,k B A S,k G K M,k I E A,k I J M,k A M L,k E E Q,k A G I,k F E L,k E Q G,k B O Q,k B Q B,k E S F,k G D S]),
  ([N G J K,P Q S T],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k I K E,k I O D,k I O I,k B K O,k B K M,k D G T,k D M S,k A A O,k B K E,k B K T,k B L A,k B L B,k F L B,k I B F,k B K L,k G S A,k B K D,k D M J,k F K S,k B L K,k A S O,k B I J,k D G O,k D K O,k B I E,k F Q G,k F R G,k G S B,k F L T,k B D R,k D M Q,k A K Q,k A S I,k B D G,k D F I,k D G K,k B D F,k I K D]), ([P Q S T],[k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I L E,k I O E,k I O J,k B K O,k D M F,k A A O,k B K E,k D M K,k B K R,k I O G,k B K D,k B K F,k D M J,k D I I,k D J J,k B G A,k G S Q,k G T M,k D L O,k B B J,k D F A,k B A G,k B B O,k B B I,k F K M,k D D Q,k I K K,k G I S]),
  ([N I M Q,N E G M,N M Q R],[k A A D,k A A K,k A A Q,k D G A,k D M F,k A Q S,k G S Q,k D F A]), ([N M Q R,P L M Q,N F G J,N A B D,P G J K,P D F L,N F I J],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k A A S,k B K R,k B L A,k B K J,k B F M,k A O E,k D D M,k D D Q,k D M F,k A A O,k E I A,k D M R,k G R L,k G Q L,k G S A,k B L O,k G S B,k A S T,k B I E,k D G M,k D M M,k D M O,k D E L,k D M Q,k E F D,k E M J,k I O L,k G R K,k B G D,k E M F,k B G B,k F M D,k G R I,k I K O,k E E J,k F O T,k F Q A,k B L F,k B L I,k E B T,k E D R,k E D S,k B O B,k F L K,k G R J,k G O D,k I A G,k D T B]),
  ([P I M Q,P M Q R,P D E O,P B D G,P G I L],[k A A D,k A A G,k A A K,k A A M,k I O K,k B F T,k I A B,k B K J,k D D M,k B F S,k E D R,k D G S,k E M I,k F Q S]), ([P L M Q,N G I K,P D F L,N A B D,P G J K,N F G J,N F I J],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I O M,k B K T,k B L B,k B K J,k B F M,k D D M,k D D Q,k A A O,k E B R,k E F R,k E L I,k D G S,k D M E,k D M R,k G Q L,k F D A,k B L L,k F O O,k F Q A,k G S B,k A F M,k B L I,k B Q E,k D G D,k I O O,k A E B,k G R B,k F B S,k F I J,k F I T,k D F B,k F Q S,k B M B,k I A K,k E M I,k G O A,k I A J,k D R R,k I B B]),
  ([N F L M,P D F L,N A B D,P G J K],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k I O K,k B K J,k D D M,k A A O,k D M E,k B E K,k G I S,k G I T,k B E J,k D D Q,k G I R,k G Q R,k I O Q,k A S T,k G R E,k A T K,k A T L]), ([P G J O,P G I L,N A B D,P D F L,P F L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k A L B,k B K R,k B K T,k B L B,k B K J,k D D M,k D M F,k A A O,k D L M,k D G S,k D L Q,k D M E,k D M R,k E I B,k G S A,k G S B,k A O B,k D M O,k D E L,k E K K,k D M G,k I D E,k E K S,k B L D,k G K S,k G L A,k E D D,k E D F,k E D J,k B B I,k B O B,k A K G,k D M K,k I A R,k G R S,k B L I,k D T D,k G S G,k E D Q,k G K F,k F Q S,k D B L,k F K J,k G O S,k D G D,k I A K]),
  ([P B D G,P G I L,P D F L,N A B D,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I O R,k E D T,k A E S,k B L B,k D D M,k D G T,k A A O,k D L M,k A L B,k I O S,k A L G,k A S T,k G A F,k G S A,k B D E,k B O J,k D D Q,k B L K,k A S S,k D M O,k D D R,k A K F,k E A Q,k E K K,k B L F,k A D I,k D M G,k E D F,k E D J,k D M K,k I A R,k G K J,k G M A,k D T D,k D M A,k I F M,k G O T,k D S M,k D T F,k D B R,k I E D,k A L J]), ([P G I L,P D F L,N A B D,P G J K],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I O R,k I O T,k A A S,k B K R,k B K S,k B K J,k D L E,k D M F,k A A O,k D L M,k A L B,k I O S,k B L J,k E I A,k E I D,k D I Q,k B D D,k G S A,k B D E,k D D Q,k B Q A,k B L S,k B D B,k D M O,k D D R,k E J L,k E K K,k B L D,k D M G,k E D F,k E D J,k D M K,k I A R,k G K J,k E D O,k D M A,k G O T,k D F L,k F A S,k D S G,k F K B,k A K K,k G M B,k I F M,k E A F,k A Q O,k D F A,k E F F,k G S G]),
  ([P D F L,P G J K,N A B D],[k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I O R,k I Q A,k B D A,k B K R,k B K T,k B L B,k B K J,k A A O,k A L B,k D F E,k G Q Q,k B B T,k E I A,k D G S,k D M E,k G Q L,k D M A,k B B L,k F R G,k G Q R,k B Q A,k D D Q,k E Q G,k E J L,k G I G,k E E B,k B L D,k D M K,k I A R,k E D A,k E D O,k D G E,k D J A,k F K I,k G Q A]), ([P I L M,P B D G,N D F L,N A B D],[k A A A,k A A B,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k I O K,k B L G,k F L B,k B K T,k B L B,k B K J,k B F M,k D M F,k B L K,k F K S,k D G S,k D M G,k F R G,k A K M,k E E B,k F I F,k D M K,k I A R,k E F O,k I D T,k D G E,k G S O,k G L B,k D B E]),
  ([N M Q R,N D G I,P D E K,P I J O],[k A A A,k A A D,k A A K,k A A L,k A A M,k A A Q,k I O K,k D D M,k D M F,k A A O,k G S Q,k G S A,k D G M,k D M O,k F M D,k E M F]), ([P G J K,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A Q,k I O K,k I Q B,k B K R,k B L A,k B L B,k B K J,k D M F,k A A O,k F L A,k F L B,k D G S,k D M E,k B L I,k B L K,k F Q G,k I Q D,k G Q L,k F K M,k D F A,k G R S,k G S O,k E F K,k F F I,k I Q E,k E O E,k I O O,k F G T,k F R M])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D F L,N J L M,P D E G,P E G J,P D I L],[k A A A,k A A G,k A A L,k A A Q,k I O K,k F K O,k A K M,k A A O,k B D L,k D J T,k F K G,k B E K,k G S A,k G I T,k D M O,k E O E,k E M S,k D K A]), ([N G K Q,P J K Q,P B D I,P D I L,P L M Q,P M Q R],[k A A A,k A A G,k I O K,k E O Q,k D K T,k D K S,k G T Q,k I B B,k E E D]),
  ([P G K Q,P D F I,P M Q R,N B L M,N A B D,N D L Q],[k A A A,k A A G,k A A K,k A A L,k A A M,k I O K,k I Q F,k B K J,k D M R,k G S B,k B D G,k B D F,k D D R,k F S T,k G J G,k B L D,k E D B,k F I I,k I A B,k G J O]), ([P B D F,N B D J,N I L M,P D F I,P I L S],[k A A A,k A A G,k A A K,k A A L,k A A Q,k I O K,k A F L,k E D B,k B K J,k A A O,k D M R,k G I M,k G S B,k D A J]),
  ([P L M Q,P M Q R,N I L M,N A B D],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k B I R,k I Q F,k E F R,k E L I,k E O E,k B K R,k B K T,k B L B,k B K J,k D G T,k A A O,k B I O,k B L L,k D G S,k D L D,k D M R,k B E K,k F O O,k F Q B,k G I T,k E E O,k F R G,k G S B,k B E J,k B L K,k D F I,k F I K,k F K G,k F R D,k G A J,k I Q J,k I Q I,k D G E,k F R R,k B F D,k I A A,k F I M,k E E G,k I Q K,k B L D,k B L F,k F S I,k F O T,k B O O,k D E L,k E R A]), ([N B D F,N B D I,N A B D,N I J O,N D L Q,P B E G],[k A A A,k A A B,k A A G,k A A K,k A A M,k I O K,k B L D,k B L E,k B K J,k E J O,k D L D,k D E D,k F T B,k E Q F,k B O O]),
  ([P M Q R,N I L M,N A B D],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k I O K,k I Q F,k I Q L,k B K B,k A A S,k B K R,k B K S,k B L A,k B L B,k B K J,k A A O,k D L M,k D G L,k D J D,k G R R,k B K A,k E I D,k D G S,k D L D,k D M E,k B J I,k B B F,k B D I,k B Q Q,k D F J,k D J O,k F R S,k G R S,k E I R,k E S J,k A Q K,k F K O,k I A R,k B I A,k E E K,k E G S,k E E M,k E E O,k G T O,k F S O,k I B A,k B L R,k D K F,k G S K,k F R B,k E E A,k I Q M,k A F G,k E D F,k D A F,k G I T]), ([P B D F,N M Q R,P D E G,P E G J,P F I L,P D F L],[k A A A,k A A E,k A A L,k A A Q,k I O K,k A F Q,k D M G,k A A O,k E D E,k B E K,k G S A,k G I T,k D M O,k F K G,k E E J,k E D B,k F O K,k G T S,k D K A]),
  ([N I L M,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I Q F,k I Q O,k B E I,k B K R,k B L B,k B K J,k A A O,k D L J,k D G S,k D M R,k B E K,k G S A,k G S D,k F R G,k G S B,k D K M,k D M O,k A M A,k B D G,k B Q O,k D B Q,k D F I,k B D F,k A L R,k I Q G,k D D R,k E K T,k E K K,k G I L,k I Q Q,k A B E,k B L D,k B M G,k F O R,k A I A,k E E J,k A G F,k E S J,k B L K,k B D K,k E L E,k D K A]), ([N B D L,P D I J,P B F I,P I L M,N A B F,N A B I,P F G K],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A K,k A A L,k I O K,k F F G,k B F J,k B K J,k B F M,k B M L,k D K J,k D L D,k D M E,k D M G,k F F B,k G A A,k B M D,k E E R,k G J I,k F I D]),
  ([N B D I,N B D F,N A B D],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k I O K,k A B E,k A B F,k B L D,k B L E,k B L K,k I Q R,k A A S,k B K R,k B K J,k D D M,k E J O,k D L D,k D M E,k D M R,k E J F,k E Q I,k B M E,k D J E,k G Q S,k B Q G,k I Q S,k E E O,k F S O,k F T L,k B L R,k I Q M]), ([N B D F,N A B D],[k A A A,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k I O K,k B L D,k I Q F,k I Q R,k I Q T,k B L B,k B K J,k D D M,k B F K,k D G S,k D M R,k E J F,k F R G,k F R M,k D J E,k G Q S,k A G I,k E E B,k D D R,k E E O,k D M K,k I A R,k F S T,k E E F,k D J O,k D K T,k I A D]),
  ([P B D I,N A B D],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k I O K,k I Q F,k I Q R,k I R A,k B K R,k B L B,k B K J,k B F K,k B F M,k D G S,k D M R,k D M G,k F R G,k F R M,k G S B,k E E B,k F I F,k B D G,k D F I,k D M K,k I A R,k E F O,k B D F,k E E F,k D J O,k D D R,k G L B,k I A D,k F K G,k D K T,k E D A,k G J G]), ([N A B D],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A L,k I O K,k I Q F,k I Q R,k I R A,k I R B,k B K R,k D L M,k B F G,k A F G,k A F J,k B L K,k D A I,k F L B,k B A D,k E D J,k E D F,k I E A,k I A R]),
  ([P L M S,N E G K,N B D I,N D F L,P I L M],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A K,k A A L,k A A M,k I O K,k F L B,k B S T,k B K J,k D D M,k D T J,k D M E,k D M R,k E M B,k G S B,k B Q M,k G Q R,k G Q S,k A D R,k B Q B,k B O J,k E R M,k F L A,k D F I]), ([N G J K,P D E G,N D F L,P I L M,N K Q R,P D J K],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k I O K,k I R D,k A L O,k B F J,k B K J,k A L Q,k D K J,k D M R,k I D O,k G S B,k B D F,k B D G])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N G J O,N B D L,P D J K,N G L Q,N K Q R,N E G O,N D G J],[k A A B,k A A J,k A R G,k B S O,k B R K,k A G B,k F L D,k F R A,k D G E]), ([N J K Q,N E G I,N K Q R,P M S T,P G J K,P F I L,P L Q R,N E F L,N D F Q,P I L M,N D F L,P I K Q],[k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k I O K,k I R D,k D G E,k D L T,k B K J,k B F M,k D D M,k D M A,k F K S,k D M E,k D M R,k D M G,k E M A,k B R K,k D F B,k G E T,k F S F,k I F B]),
  ([N B D L,P M S T,P B D F,P I L M,P L Q R,N D F L,P D J K,N K Q R,P F I L,N E F L,N D F Q,P I K Q,P D E G],[k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k I O K,k I R D,k I R F,k B K J,k D D M,k F L A,k D L D,k D M E,k A S R,k F S A,k E M L,k I R G,k G Q R,k E G R,k I R I,k F Q J,k F R A,k G Q D,k A G B,k D O L,k B S L,k F M R]), ([P D E G,N B D I,P B D F,P I L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k I O K,k I R D,k A F G,k B F G,k B F J,k B S T,k B K J,k B F M,k D M F,k D A G,k B T A,k D A I,k D K J,k D M R,k D M G,k A M D,k B A D,k G S B,k D O G,k F K Q,k F L B,k I R E,k A G E,k B S R,k D M K,k I A R,k B T B,k G S O,k G S G,k I R F,k A R B,k A Q L,k B R G,k A J M,k A J D,k E J B,k A Q I,k D E T,k D O R,k I R J,k F B D,k E B K,k I F D,k G Q D,k D O L,k F Q O,k F Q Q,k I F B,k D L T]),
  ([P E F L,N D F L],[k A A J,k A A M,k A J D,k B Q R,k A J E]), ([N B D I,P I L M,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A Q,k I O K,k I R D,k A F G,k I R K,k B F G,k B K J,k D M F,k B R F,k D A I,k D L D,k B A D,k G F G,k D O G,k F L B,k I R L,k B S R,k G D K,k G E Q,k G S O,k B R G,k G Q D,k F M O,k D O L]),
  ([P J K Q,N A F I,P K Q S,N D I L],[k A A A,k A A G,k A A K,k A A L,k I O K,k I R D,k E M O,k B K J,k F R K,k E R S,k D M R,k B T B,k G S B]), ([P E G J,P L M S,P B D F,P D E G,N L M O,N D I L],[k A A A,k A A B,k A A I,k A A L,k I R D,k F L E,k B E I,k D D D,k D J S,k G S E,k E B Q,k E M R,k E S E,k F K G,k D B J,k D O E,k G M S]),
  ([P L M S,P I L M,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I O K,k I R D,k I R M,k B F J,k B K J,k D D M,k A E T,k D Q D,k D L D,k D M E,k D M R,k D O B,k E M B,k E F G,k G S B,k D B M,k G Q R,k G F G,k D A T,k B R F,k I R Q,k D F I,k F L J,k G I G,k B S O,k E A S,k E Q S]), ([P I L M,P B D F],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k I O K,k I R D,k I R M,k I R R,k B K J,k B F K,k A F A,k D Q D,k D M K,k I A R,k D M E,k D M R,k F Q E,k G S B,k A S B,k B R O,k A J O,k G F I,k G F J,k B R K,k B R L,k F L G,k F R F,k D G E,k D G R,k E B O,k I A D,k I R O,k E S E,k E B D,k D B I,k G J R]),
  ([N D I L,P B D F],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I R S,k A E O,k B K J,k D D M,k A A O,k D D A,k D D B,k F R E,k D G S,k D L D,k D M R,k D M T,k F M L,k G S A,k F R G,k G S B,k G F Q,k F J E,k B T B,k B R M,k A J O,k G F G,k G F J,k B R F,k B R L,k F M I,k D G M,k E B R,k E O E,k F D B,k G I T,k E S E,k D B I,k G I M,k D O D,k F K G,k D F I,k F J B,k G I S,k G Q L,k A G A,k E R Q,k D O T,k E A O,k F B T,k I A B,k D B O]), ([N J K Q,N K M S,N D L M,P D E I,N F L M,N E L Q,N J M Q,N I L M,P A F I,N D F I,P I K Q,N K Q R],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A M,k A A Q,k I O K,k I R D,k A I Q,k D D F,k D G E,k D I J,k D J O,k E A R,k B K J,k D D M,k A A O,k D M A,k D M D,k E G G,k B S A,k D M E,k A K D,k F L R,k F M B,k F O O,k G I S,k B F F,k E B A,k D O J,k B R K,k A O D,k D A T,k B F E,k B R B,k G R B,k G O A,k F O J,k G F D]),
  ([N I M Q,N I L S,P D K M,P B D I,N D L M,P D E I,N F L M,N E L Q,N I L M,P D E G,P I J O,P G J O],[k A A A,k A A D,k A A G,k A A K,k A A M,k A A Q,k I O K,k I R D,k B K J,k D D M,k D M F,k A A O,k D M E,k D M R,k G S Q,k B E K,k G T O,k G R B,k G R S,k B E J,k E O T,k F O J,k E B R,k G I R,k F B K,k F B M,k I B Q,k D F B,k F R Q,k I A F,k B T E]), ([P B D I,N B F G,N D F J,P G I L,N F G J,N D L Q,P A F I,N D L M,P D E I,N F L M,N I L M,P D E G,N D F I,P D I L],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A Q,k I O K,k I R D,k D A E,k A I R,k E A R,k D A D,k B K J,k D M F,k A A O,k D Q E,k E T R,k D B D,k D B E,k D M E,k G S A,k G T O,k B E J,k G S O,k D M O,k G I R,k E A K,k G T S,k G Q O,k I A A,k I S A,k G T Q,k D D J,k D G R,k A M J,k A S L,k I S B,k E B A,k I A B,k G D Q,k G R L,k I K Q]),
  ([N E G J,P A F I,P B D F,P D E G],[k A A A,k A A B,k A A D,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I R S,k I R T,k B E I,k E A R,k A Q L,k B K J,k A O B,k D D M,k D M F,k A A O,k A B D,k B R G,k D L L,k D M E,k D M R,k B E K,k G S A,k A B B,k A B Q,k A J M,k G S E,k G S B,k B E J,k D M O,k A D K,k D S A,k D E M,k D E L,k D F I,k A D T,k D O F,k G I M,k G Q L,k A D F,k A E J,k D O D,k D R O,k D B E,k D B F,k G R S,k G S O,k D T Q,k E B E,k D T T,k E A K,k G I R,k G I S,k D A E,k I S D,k G Q O,k A G D,k B T B,k F L R,k F M B,k A E K,k E B A,k D O J,k B E S,k G S Q,k G M T,k G O M,k E B K,k E B R,k I A A,k F B J,k I S A,k F Q Q]), ([P A F I,P D E G,P B D F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I R S,k I R T,k I S E,k E A R,k B K J,k D I R,k A A O,k E I A,k F K G,k D L D,k D O O,k B E K,k G S A,k D D O,k A F J,k A K M,k D O D,k D M O,k D Q E,k A L D,k D O G,k D I B,k D I D,k G I K,k G J I,k D I F,k G T O,k G T S,k A M K,k D K A,k E B R,k I B K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N F L M,P M Q R,P B D F,P D E G],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I R S,k I S F,k A E O,k B K J,k D D M,k D M F,k A A O,k E Q R,k D M E,k D M R,k B E K,k G I T,k G S B,k E O T,k A E I,k B Q I,k E R S,k F K F,k F K G,k B Q K,k G R S,k G S O,k B T B,k A O K,k D F I,k E B R,k E L I,k E L S,k F M B,k B R G,k G Q L,k F B J,k F B R,k B R M,k D O J,k E J B,k G M T,k G O M,k G O R,k I B Q,k F Q R,k I A E,k B O M]), ([P M Q R,P D E G,P B D F],[k A A D,k A A G,k A A K,k I O K,k I R D,k I R S,k I S G,k B K J,k D O G,k E O E,k D M E,k D J D,k G R S,k F K M,k D F A]),
  ([P F L M,P D E G,P B D F],[k A A A,k A A B,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I R S,k I R T,k I S I,k B E I,k B K J,k D D M,k D M F,k A A O,k D O G,k D L J,k D M R,k G S A,k F L B,k B A S,k G S D,k G S B,k B I E,k D G M,k D M M,k D M O,k I Q G,k D M Q,k E B E,k G Q E,k D F I,k E T T,k F L A,k G Q L,k B S R,k F K M,k G S O,k G S Q,k G Q K,k E M F,k I L B,k G E A,k A S I]), ([P D E G,P B D F],[k A A A,k A A G,k A A K,k A A L,k A A Q,k I O K,k I R D,k I S F,k I S I,k I S J,k B K J,k D M F,k A A O,k E Q R,k D M R,k G I T,k G S A,k G S B,k B Q I,k E R S,k D G M,k D M O,k G S Q,k B T B,k I M Q,k F L R,k D O J,k G O J]),
  ([P D F L,P B D F],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A Q,k I O K,k I R D,k A F Q,k I S K,k A E O,k B K J,k D L E,k D M F,k A A O,k D L M,k D O G,k D O I,k D O J,k E T Q,k A E S,k B R B,k B R D,k B R E,k B R F,k D I Q,k D L D,k D M R,k D M T,k G S A,k D Q R,k G I T,k G S B,k D M O,k F S L,k A O G,k G J I,k G J T,k G K B,k G M B,k A T R,k D O D,k A M M,k E A J,k E A K,k D O F,k D B E,k F O I,k G E E,k G E F,k G G A,k G G B,k D B I,k G E M,k B R G,k B S Q,k A T M,k G O Q,k A I R,k G O D,k D J O,k G E K,k G O O,k G O L,k D K T,k G G S,k B E A,k F L Q,k G O J,k G S Q,k E B R,k G O R,k F B J,k F Q L]), ([N L M Q,N I L M,P I K Q,N E I J,N G J K,P E G O],[k A A A,k A A G,k A A J,k A A K,k I O K,k D D B,k D L K,k G R R,k B R G,k B K J,k B K A,k D J O,k A J M,k D L D,k G S L,k G F O,k E I T]),
  ([P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A Q,k I O K,k I R D,k I R S,k I R T,k I S K,k I S L,k B E I,k B K J,k D L E,k D M F,k A A O,k B R B,k B R F,k F L B,k I R L,k A M A,k B E G,k D L D,k D M R,k D M T,k B E K,k G S A,k G D J,k G D K,k G E Q,k G F G,k G S B,k G S F,k D M O,k G F M,k B R G,k B Q O,k I M Q,k F K R,k G F F,k I S M,k E B E,k E O E,k E T T,k F A A,k F A G,k D M M,k G I F,k B S R,k B T D,k G S O,k G Q K,k D O S,k G B F,k G B I,k F A L,k D K A]), ([P L M Q,N D F L,P I J O],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I S O,k I R L,k B K J,k B F M,k D D M,k D M F,k A A O,k B S I,k G D K,k D M R,k B E K,k G S A,k E O E,k G J L,k B R G,k G S B,k D M O,k G S Q,k A K R,k A S R,k E I I,k E M F,k B S A,k E M J,k A R T,k E M S,k D G I,k D K A,k A S J,k B D K,k F E E,k F E I,k D A B,k D A M,k G E A,k G D J,k G Q L,k B R B,k F K M]),
  ([N D F L,P I J O],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I O K,k I S O,k I R L,k I S Q,k B K J,k D D M,k A F R,k B S J,k F E K,k G D K,k D K K,k D M G,k D L D,k D L L,k D M E,k D M R,k A F O,k B A I,k B R G,k G J M,k G R S,k G S B,k A T E,k A I B,k A K R,k F J I,k A F I,k B S A,k A F E,k B S T,k G L D,k B S L,k E B K,k E K S,k F B F,k F M O,k F M R,k A D B,k G F G,k D F E,k G Q S,k B M Q,k F D D,k F K Q,k B T Q]), ([P F I L,N E F L,N F L Q,P I L M,P F L M,P M Q R,N F I J,N G J K],[k A A A,k A A E,k A A G,k A A K,k A A L,k A A M,k I O K,k I S O,k A O R,k B A F,k B K J,k D D O,k B S A,k A O L,k D M E,k D M R,k D S M,k E J R,k G K K,k G S B,k D M K,k I A R,k B D F,k D E L,k D F I,k E K B,k D J O,k I A D,k I D G,k D K T,k E R I,k G E O,k B Q B]),
  ([N E G K,P D I L,P I J Q,P I L M,P E G J,P D F G,N G K Q,N G K O],[k A A A,k A A B,k A A E,k A A G,k A A I,k I R D,k A M F,k B T R,k D F L,k B E I,k B F J,k D Q D,k A M D,k I A R,k F D I,k D Q O,k E L D,k F E R,k D J S]), ([P L M S,P E G K,P G K L,N E G O,P E F I,P B E F,P D L M,P D I L,P I L M],[k I R D,k D T J,k D Q O,k E Q O,k F E S,k B L R]),
  ([N E F L,N E G O,P G K L,P L Q R,N E I J,N G J K,P I L M,P D L M,P I J Q,N F L Q,P F L M,P M Q R,N F I J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k I O K,k I R D,k I S O,k B T K,k I S S,k B K J,k D D O,k D E G,k D F O,k D M E,k D M R,k G J D,k G J I,k G J K,k G S B,k B R T,k B S F,k B D F,k D F I,k D D R,k F L I,k G J G,k D Q D,k D K T,k I S T,k I T A,k I A R,k D J O,k E K F,k I D I,k D E L]), ([P F J K,P E F L,P K O T,P M Q R,P I K Q,P F L M,N F I J,P I L M,P E G J,P J K Q,N F L Q],[k A A E,k A A J,k A A L,k A A M,k I R D,k I S O,k I D G,k G J J,k B Q R,k B S A,k F D F,k E F T,k E G K,k B T I,k D M K,k I F F]),
  ([P E F L,N G J K,P I L M,P L Q R,N E I J,P M Q R,P F L M,N F I J,N F L Q,P G K L],[k A A A,k A A E,k A A G,k A A J,k A A K,k A A L,k A A M,k I O K,k I R D,k B B E,k B K J,k B Q R,k D D O,k D M E,k D M R,k E G K,k F O A,k G K K,k G S B,k I A R,k B D F,k D F I,k D J M,k D J A,k D J O,k D D R,k I T D,k D E L,k A O J,k I D I,k E F T,k D Q G,k G J G,k I A D,k D K T]), ([N G J K,P D L M,P L Q R,N E I J,P I L M,P G K L,P I J Q,N F L Q,P F L M,P M Q R,N F I J],[k A A G,k A A K,k I O K,k I T E,k B K J,k I T B,k D L D,k G E Q])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F I L,P G J K,P F G L],[k A A B,k A A G,k A A K,k A A L,k A A M,k I O K,k A S S,k G I G,k B K J,k D D Q,k D M E,k G Q R]), ([N G I L,P E J K,P G J K,P I K Q,P L Q R,P D F I,N F L Q,P I L M,P Q R T,N L M Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I O K,k I R D,k I S O,k G Q M,k B K J,k G Q Q,k B Q R,k G D G,k B S K,k D L S,k D M E,k D M A,k I T G,k G Q R,k E J Q,k A K O,k E F T,k D D Q,k D Q D,k D E E,k E A Q,k E J L,k I E M,k F D Q,k F F F,k F T M,k D Q Q]),
  ([N J K Q,P G J K,N B D G,P D F I,P I K Q,P L Q R,N F L Q,P I L M,P D E G,N L M Q],[k A A B,k A A D,k A A E,k A A G,k A A I,k A A K,k A A M,k I O K,k I R D,k I S O,k B K J,k A I M,k D D M,k D M A,k B S K,k D L Q,k D M E,k D M R,k E J Q,k G K I,k B B Q,k D D S,k I T G,k A K O,k D S M,k E F T,k E J R,k D Q D,k D E E,k I A R,k D G E,k D L T,k I T I,k E A M,k E J F,k B O B,k G K K,k I E M,k F D Q,k F F F,k F T M,k D Q Q]), ([P G J K,P D E G,N L M Q,P I J O],[k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k I S R,k B K J,k D D M,k D M F,k D L Q,k D M E,k G S O,k G R S,k E K O,k G K I,k G K O,k B B Q,k B S A,k D D S,k A K B,k I T G,k A K O,k D S M,k E J R,k D Q D,k I A R,k A F T,k G S G,k I T J,k G K J,k G Q Q,k B O B,k E J F]),
  ([P F I L,N G J K,P L Q R,N E I J,P G K L,P I J Q,N F L Q,P I L M,P M Q R,N F I J],[k B A F,k B A D,k I S S,k I T E]), ([N G J K,P I L M,P G K L,P L Q R,N E I J,P I J Q,N F L Q,P M Q R,N F I J],[k A A A,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k I O K,k I R D,k I S O,k I T L,k B K J,k D D O,k D E G,k D L D,k D M R,k G J D,k G J F,k G J I,k G S B,k D K G,k A O I,k B R T,k B T G,k B D F,k D F I,k A O G,k D D R,k F L I,k G J G,k A M F,k D Q D,k D K T,k I S T,k A M D,k I T A,k I T F,k I A R,k G M O,k G M Q,k D J O,k D E Q,k B A Q,k I D I,k A Q D]),
  ([N L M Q,P I J O],[k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I S O,k I S R,k D K K,k D M G,k B K J,k B Q R,k D D M,k D M F,k D L Q,k D M E,k A J B,k G S O,k B E T,k G R S,k E J B,k E K O,k G G D,k G K I,k G K O,k B B Q,k B S A,k I T M,k D D S,k I T K,k I T G,k B R B,k E F T,k E J R,k G F S,k G D E,k I A R,k D M A,k G S G,k E J Q]), ([P M Q R,P D F G,P F J K,N I L S,P L M Q],[k A A G,k A A Q,k E L I,k I A B,k A A O,k I B J,k F O T]),
  ([P G J K,P I J O],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k I S R,k I T O,k B K J,k B Q R,k D D M,k D M F,k A A O,k B F M,k D M E,k D M R,k D M T,k A J B,k G S O,k B E K,k G S A,k G Q L,k G S J,k G S B,k E J B,k E K O,k D M O,k A S M,k B A S,k G K O,k B K A,k G E E,k G I S,k B S A,k A O B,k B R S,k D D Q,k A K B,k D E L,k E J G,k D O T,k G T S,k I T Q,k D G I,k D G M,k G R L,k G S Q,k E J M,k E J J,k D D T,k G D L,k G R I,k D A B,k I K O,k F F R,k D Q Q,k F T J]), ([P G J M,P D L M,P F I L,P L M Q,N F L M,P E G J,N F I M,P B G J,N E I M],[k A A A,k A A J,k A A M,k A A Q,k I R D,k G D M,k F G O,k B Q R,k A A O,k I J K,k E G A,k D M Q,k G S R]),
  ([P D F G,N M Q R,N E I J,P L M Q,N F L M,P E G J,N F I M,P B G J,N E I M,P F G K,P D G J],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k A K E,k B K J,k B F M,k B Q R,k A A O,k D M T,k B E K,k G S A,k G S F,k D K M,k D M O,k F O R,k G I L,k I T S,k D K A,k E K G,k G T S,k D E O,k E G B,k A O J]), ([P D L M,N F I M,N G K O,P E G J,N M Q R,P D I L,P L M Q,N F L M,P B G J,N E I M],[k A A A,k A A J,k A A L,k A A M,k A A Q,k I O K,k D I G,k A M B,k B F M,k B Q R,k D D R,k A A O,k B E K,k G S A,k D K M,k D M O,k G I L,k D T L,k I T S,k D K A,k E L E,k G T S,k E R M,k E G B,k B Q B,k G D O]),
  ([N E F I,N D L M,P E G J,N G K O,P G K M,N F I M,N E I J],[k A A A,k A A L,k A A Q,k I S O,k G D O,k A O J,k A A O,k B T Q,k D F K,k F D F,k G S B,k F O T,k D E L]), ([N M Q R,P I J O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k I S R,k I T O,k I T R,k B K J,k B Q R,k D L E,k D M F,k A A O,k B F M,k D M E,k D M R,k A J B,k G S O,k G S Q,k B E K,k G S A,k G S B,k E J B,k E K O,k D K M,k D M M,k D M O,k B D G,k D A M,k D B Q,k D F I,k G G D,k B A S,k G K O,k B G D,k B D F,k B R G,k B S A,k B G B,k D D R,k E I I,k E J T,k G I L,k I T T,k A K O,k B R T,k J A A,k G M D,k J A B,k E G B,k E G F,k G T S,k G L M,k D K A,k I A G,k F F M,k F G I,k G B O,k D Q T]),
  ([N I L S,N F I M,P I J O],[k A A A,k A A G,k A A K,k A A L,k A A Q,k I O K,k I R D,k I S O,k I T O,k J A D,k B K J,k A A O,k E B R,k E L I,k I A B,k D L D,k D M R,k G T O,k G J Q,k G S B,k B R T,k I B I,k I T Q,k D E L]), ([P E F I,P I J O],[k A A A,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k I T O,k I T R,k J A D,k B K J,k B Q R,k A A O,k B F M,k E L I,k D L D,k D M R,k D M T,k B E K,k F O F,k F Q B,k G S B,k G S F,k J A E,k B D G,k E G B,k B D M,k G I M,k G J I,k D D T,k D E L,k B R T,k B T G,k F M J,k F D G,k D Q E])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N F I M,P I J O],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A Q,k I O K,k I R D,k I S O,k I S R,k I T O,k I T R,k J A D,k J A E,k J A F,k B K J,k A A O,k B S D,k E L I,k D E G,k D E J,k D E K,k D L D,k D M R,k G D Q,k G I Q,k F Q B,k A K O,k D S O,k E L G,k B F S,k G S B,k A O L,k D Q E,k E K D,k D A B,k D F I,k D E L,k G E K,k F D I,k F O E,k B L R,k E R F]), ([N F I Q,N D F J,N A D F,N D L M,N B E G,N E F I],[k A A G,k A A K,k A A Q,k I O K,k B O G,k B O R,k B K J,k A A O,k A B T,k D L D,k D M E,k D M R,k G E K,k G E L,k G K E,k B L R,k B M T,k E R F,k F O O,k D A B]),
  ([P I J O],[k A A A,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k I S R,k I T O,k I T R,k J A D,k J A F,k J A G,k B K J,k B Q R,k D M F,k A A O,k B F M,k E B R,k E K J,k E L I,k E L S,k D E G,k D M R,k A J B,k G S O,k B E K,k G I T,k G E F,k G S B,k E J B,k B E J,k E O T,k A O L,k B S A,k B R G,k D F I,k D J M,k D E L,k F B Q,k F O S,k F O T,k D E E,k F D F,k J A I,k E K D,k I A J,k I B B,k E J S,k I B Q,k G T O]), ([N E I J,N A D F,P D L M,N J K Q,P F J O,N D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A Q,k I O K,k I R D,k I S O,k J A J,k A D L,k B R G,k B K J,k D L E,k A A O,k D M A,k A R R,k B E L,k B T S,k D F A,k A D B,k D L D,k A R Q,k A R S,k E Q L,k F D D,k B O A,k B L T,k B L R,k G F L,k F E T,k F I B,k D Q O,k D M K,k I A R,k D R B,k G I A,k G B T]),
  ([N A D F,P F J O,N J K Q,P F L M,P D L M,N D F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A M,k A A Q,k I O K,k I R D,k J A J,k J A K,k B Q R,k D L E,k A A O,k D M A,k B B J,k D A K,k D B K,k E I D,k G D K,k A D A,k B B I,k E Q M,k A J G,k E G K,k B M J,k B M Q,k D M K,k I A R,k D J O,k G I A,k F D L,k F I E,k G B T,k D R B]), ([P F J O,P F I K,P D F M,P F L M,P D F L,N J K Q,P D L M,N D F I],[k A A D,k A A E,k A A G,k A A K,k A A M,k A A Q,k I O K,k I S O,k J A J,k J A L,k D D M,k D L E,k D M A,k B S E,k D A K,k D T A,k A T E,k D M K,k I A R,k D T D,k G L Q,k G Q A,k D S S,k D J A,k F D M]),
  ([N L M S,P D F K,P B G J,P F G O,N J K Q],[k A A E,k A A G,k A A K,k A A Q,k I O K,k I R D,k D M K,k I A R,k D L E,k A A O,k D M A,k D J O,k G L Q,k F I E,k G D B,k D R B]), ([N E F I],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A K,k A A L,k A A Q,k I O K,k I R D,k I S O,k J A J,k B Q S,k B K J,k A A O,k B B J,k B E L,k D A K,k D B K,k D E D,k D F A,k D L D,k G S A,k B B I,k D E E,k E F I,k E J O,k G I I,k G I T,k D M O,k A T Q,k A F I,k A K A,k F D D,k E G G,k B S R,k B R T,k F L B,k F M T,k F Q B,k E K K,k D M G,k E K S,k G L B,k J A M,k B A O,k B O S,k B S F,k B T J,k B S G,k D S R,k E Q M,k B M J,k J A O,k D Q O,k E A D,k F E O,k F F F,k G D K,k D J O,k B T S,k E K I,k E Q L,k G E M,k B L R]),
  ([P F L M,P G K L,P D L M,P L M S,N L M O,N F L Q],[k A A A,k A A B,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k I O K,k I R D,k I S O,k J A J,k J A Q,k B E I,k B K J,k B Q R,k D Q O,k B S K,k B B J,k B E L,k B E M,k D L D,k E G K,k D T A,k B B I,k B B M,k A O M,k A O R,k B T K,k G E Q,k D D Q,k D D R,k D F R,k G J I,k G I G,k B O D,k D F I,k F L I,k A G I,k I T A,k B S R,k B T Q,k E L D,k F E R,k D J S]), ([P K Q R,P L M S,P D L M],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k J A J,k J A Q,k B E I,k E O Q,k B K J,k B Q R,k D L R,k A A O,k D L M,k D Q O,k B B J,k B E L,k B E M,k D L D,k D L L,k E G E,k B G J,k B J I,k B B I,k B B M,k B A I,k D M D,k E O J,k D D Q,k D D R,k B S J,k B K A,k B I A,k E O L,k E K O,k B I D,k E L I,k B I L,k D K K,k J A R,k G I S,k G K B,k D F I,k A O I,k B R T,k B T G,k A O G,k F L I,k F E L,k A G I,k D I B,k B S R,k I T A,k E L D,k B T Q,k D J S,k F E R]),
  ([P F I L,P J K Q,P D L M,N F L M],[k A A A,k A A B,k A A J,k A A M,k A A Q,k I R D,k J A J,k J A Q,k B Q R,k A A O,k A I S,k E F T,k E G A,k E I D,k G R R,k G S R,k B T S,k D M Q,k I J K]), ([N F L M,N B D L,N K Q R,P D L M],[k A A A,k A A D,k A A G,k A A K,k A A L,k A A M,k A A Q,k I O K,k I S O,k J A J,k B K J,k A A O,k B B J,k B E L,k D L D,k B B I,k B B M,k D D Q,k D D R,k G I S,k D J O,k J A T,k G J G,k G J I,k B E E,k D K T,k B R T,k B E D,k E L B,k D E B,k B S R,k F R I,k A G I]),
  ([P L M S,P D L M],[k A A A,k A A B,k A A E,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A A Q,k I R D,k I S O,k J A J,k J A Q,k J A S,k B Q R,k D L R,k D Q O,k E L K,k E G E,k J B A,k B A I,k E G K,k G J A,k B S J,k A O M,k D K J,k D F T,k J A R,k E K O]), ([N I L M,N L M S],[k A A A,k A A E,k A A G,k A A J,k A A L,k A A M,k I O K,k J A Q,k D L I,k I A R,k B Q R,k D L M,k E F S,k B I S,k D I A,k G R R,k G T E,k D M A]),
  ([N L M S],[k A A A,k A A B,k A A D,k A A E,k A A G,k A A J,k A A L,k A A M,k J A J,k J A Q,k J B D,k D K L,k D L I,k I A R,k B Q R,k B B J,k E L K,k B F M,k A I S,k E F S,k E F T,k B B I,k D M G,k E I D,k D I A,k B A K,k D I E,k D D Q,k B E O,k B A J,k G I G,k I T M]), ([P I L M],[k A A A,k A A D,k A A E,k A A G,k A A I,k A A K,k A A L,k A A M,k I O K,k I S O,k J A J,k J A Q,k J B E,k B F J,k B K J,k B B J,k B E L,k E L L,k J B B,k D K J,k D L D,k B B M,k A M D,k G J I,k D D R,k A M F,k B R T,k F L I])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N I L S],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k J A J,k J A Q,k J B E,k B K J,k B Q R,k D L R,k A A O,k B B J,k B E L,k B E M,k J B B,k D L D,k E G E,k B E K,k G S A,k G T O,k B B M,k A T T,k D M O,k D D R,k B S F,k G T S,k F O T,k D E L,k F O G,k D I K,k G J S,k I A B,k B R T,k I B I,k F O R,k E B R,k G R Q,k F R T,k D E B]), ([],[k A A A,k A A D,k A A G,k A A J,k A A K,k A A L,k A A M,k A A Q,k I O K,k I R D,k I S O,k J A J,k J A Q,k J B E,k J B F,k J B G,k B K J,k B Q R,k D O A,k A A O,k B B J,k B E L,k J B B,k D L D,k E G B,k E O K,k B B M,k F Q B,k G J I,k B D T,k B S R,k B R T,k D D T,k D Q E,k F M J])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.leaf rs3))) (.node (.node (.leaf rs4) (.leaf rs5)) (.node (.leaf rs6) (.leaf rs7)))) (.node (.node (.node (.leaf rs8) (.leaf rs9)) (.node (.leaf rs10) (.leaf rs11))) (.node (.node (.leaf rs12) (.leaf rs13)) (.node (.leaf rs14) (.node (.leaf rs15) (.leaf rs16)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [N I J K] := ⟨N I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [N J K L] := ⟨N J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P G I J] := ⟨P G I J, List.Mem.head _, p2⟩
  have he3 : EvalCl fn [P K L M] := ⟨P K L M, List.Mem.head _, p3⟩
  have he4 : EvalCl fn [N Q R S,N M O Q] := by by_contra hne; exact p4 ⟨(by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨N Q R S, by simp, hv⟩ hne), (by cases hv : fn 10 11 12 <;> first | rfl | exact absurd ⟨N M O Q, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N Q R S] := ⟨N Q R S, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 12 13 14 <;> first | rfl | exact absurd hv p5⟩
  have he6 : EvalCl fn [P I L O] := ⟨P I L O, List.Mem.head _, p6⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7.1⟩
  have he8 : EvalCl fn [P O R S] := ⟨P O R S, List.Mem.head _, p7.2⟩
  have he9 : EvalCl fn [P I L Q] := ⟨P I L Q, List.Mem.head _, p8.1⟩
  have he10 : EvalCl fn [P E F G] := ⟨P E F G, List.Mem.head _, p8.2⟩
  have he11 : EvalCl fn [N R S T,N J K M] := by by_contra hne; exact p9 ⟨(by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨N R S T, by simp, hv⟩ hne), (by cases hv : fn 7 8 10 <;> first | rfl | exact absurd ⟨N J K M, by simp, hv⟩ hne)⟩
  have he12 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p10⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact he0
    · exact he1
    · exact he2
    · exact he3
    · exact he4
    · exact he5
    · exact he6
    · exact he7
    · exact he8
    · exact he9
    · exact he10
    · exact he11
    · exact he12
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2.main
