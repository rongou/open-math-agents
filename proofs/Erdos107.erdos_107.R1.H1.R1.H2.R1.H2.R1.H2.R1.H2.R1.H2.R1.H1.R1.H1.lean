import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-- Part 1 of the decision list. -/
def H1 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  h 1 2 3 = true ∧ h 11 12 13 = true →
  h 2 7 8 = true ∧ h 6 8 10 = true →
  h 8 12 13 = true →
  cupCap6 h

/-- Part 2 of the decision list. -/
def H2 : Prop :=
  let C := Fin 16 → Fin 16 → Fin 16 → Bool
  let packet (h : C) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)
  let cupCap6 (h : C) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)
  ∀ h : C, packet h → h 6 7 8 = true → h 7 8 9 = true →
  ¬ (h 0 1 2 = false ∧ h 1 2 3 = false ∧ h 2 3 4 = false) →
  ¬ (h 11 12 13 = false ∧ h 12 13 14 = false ∧ h 13 14 15 = false) →
  ¬ (h 4 5 6 = false ∧ h 9 10 11 = false) →
  h 4 5 6 = false →
  h 1 2 3 = true ∧ h 11 12 13 = true →
  h 2 7 8 = true ∧ h 6 8 10 = true →
  ¬ (h 8 12 13 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4
  by_cases c0 : g 8 12 13 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1


namespace OMACombCase1


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2323 original clauses, 483
learned clauses, 15338 unit-propagation hints, max 88 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [P D J K], [P I K M], [P K Q R]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m2F A B D F, .m3F A B D F, .m3T A B D F, .m1F A B D J, .m2F A B E F, .m2F A B E J, .m2T A B F I,
  .m2F A B F J, .m3F A D E F, .m2F A D E J, .m1T A D F J, .m3T A D F J, .m3F A D J M, .m3F A D J Q, .m2F A D M Q,
  .m1T A E F G, .m3T A E F G, .m1T A E F I, .m3T A E F J, .m3T A E F L, .m3T A E G L, .m3T A E I L, .m3F A F J M,
  .m3F A F J Q, .m3F A F O Q, .m3T A G I L, .m3F A J K M, .m3F A J K Q, .m1T B D E F, .m3T B D E F, .m3T B D E G
]
private def sp1 : List (OrigSpec) := [
  .m3T B D E I, .m1T B D E J, .m3T B D E J, .m3T B D E K, .m3T B D E L, .m3T B D F G, .m1F B D F I, .m3F B D F I,
  .m1T B D F J, .m3F B D F J, .m3T B D F J, .m1F B D F K, .m2T B D F L, .m1T B D G J, .m3T B D G J, .m2T B D G L,
  .m3T B D G L, .m2F B D I K, .m3F B D J M, .m1F B D J Q, .m3F B D J Q, .m2F B D K M, .m3F B D K M, .m2F B E F K,
  .m3F B E F K, .m3T B E G L, .m3T B E I L, .m2F B F J Q, .m3F B F J Q, .m3F B F K Q, .m3T B G I M, .m1F B J K M
]
private def sp2 : List (OrigSpec) := [
  .m3F B J K M, .m3F B J K Q, .m1T D E F G, .m2F D E F G, .m1F D E F I, .m2F D E F I, .m2T D E F I, .m2F D E F J,
  .m3F D E F J, .m2F D E F K, .m3F D E F K, .m1F D E F L, .m2F D E F M, .m2F D E F O, .m3F D E F O, .m2F D E F Q,
  .m3F D E F Q, .m1F D E G I, .m2F D E G I, .m2F D E G J, .m1F D E G L, .m1T D E G L, .m3T D E G L, .m1F D E G M,
  .m2F D E I K, .m1T D E I L, .m2F D E I L, .m2F D E J K, .m1T D E J L, .m2F D E J M, .m2F D E J O, .m2F D E J Q
]
private def sp3 : List (OrigSpec) := [
  .m3F D E J Q, .m2F D E K M, .m1F D E K Q, .m1F D E L M, .m2F D F G I, .m3F D F G I, .m2T D F G L, .m3T D F G L,
  .m3F D F G M, .m3T D F G R, .m1F D F I J, .m2T D F I K, .m2T D F I L, .m1F D F I Q, .m3F D F I Q, .m3T D F I Q,
  .m1T D F J K, .m2F D F J K, .m3F D F J K, .m1T D F J L, .m2F D F J M, .m3F D F J M, .m1T D F J O, .m1F D F J Q,
  .m1T D F J Q, .m2F D F J Q, .m3F D F J Q, .m1T D F J R, .m1F D F K Q, .m2F D F K Q, .m3F D F K Q, .m3F D F M O
]
private def sp4 : List (OrigSpec) := [
  .m3F D F M Q, .m3F D F Q R, .m3T D G I L, .m1F D G I M, .m1T D G J K, .m2F D G J K, .m2F D G J M, .m1T D G J Q,
  .m2F D G J Q, .m2F D I J Q, .m3T D I K M, .m2F D I K Q, .m3F D I K Q, .m2T D J K L, .m3T D J K L, .m1T D J K M,
  .m3F D J M O, .m2F D J M Q, .m3F D J M Q, .m3T D J M Q, .m2T D J M R, .m3F D J O Q, .m2T D K M O, .m3F D M Q R,
  .m1F E F G I, .m2F E F G I, .m3F E F G I, .m1T E F G J, .m2F E F G J, .m1T E F G K, .m3T E F G K, .m2F E F G L
]
private def sp5 : List (OrigSpec) := [
  .m2T E F G L, .m1T E F G O, .m2T E F G O, .m1T E F I K, .m2T E F I L, .m3T E F I L, .m2T E F I M, .m3T E F I M,
  .m1T E F I O, .m3F E F J O, .m1F E F J Q, .m2T E F K L, .m2F E F K M, .m2T E F K M, .m1T E F L O, .m2T E F L O,
  .m3T E F L O, .m2T E F L R, .m2T E F Q R, .m3F E F Q R, .m1T E G I L, .m2F E G I L, .m2T E G I L, .m3T E G I L,
  .m1T E G I M, .m3T E G I M, .m1T E G I O, .m2T E G I O, .m2T E G I R, .m3T E G I R, .m2T E G I S, .m3T E G I S
]
private def sp6 : List (OrigSpec) := [
  .m1T E G J K, .m2T E G K L, .m3T E G K L, .m2F E G L M, .m2F E G L O, .m2T E G L O, .m2T E G L R, .m3T E G L R,
  .m2T E G M O, .m2T E G Q R, .m3T E I J K, .m2T E I K L, .m2F E I K O, .m3F E I K O, .m2F E I K Q, .m3F E I K Q,
  .m2F E I L M, .m1T E I L O, .m2F E I L O, .m2T E I L O, .m3T E I L O, .m3T E I L R, .m1T E I M O, .m3T E I M O,
  .m3F E I O S, .m2T E J K L, .m2T E J K M, .m3F E J K Q, .m2T E J M O, .m2T E J O R, .m2T E J Q R, .m2F E K L O
]
private def sp7 : List (OrigSpec) := [
  .m2T E K M O, .m1T E L M O, .m2T E L M O, .m3T E L M O, .m1F E L O R, .m3T E L O R, .m1F F G I J, .m3F F G I J,
  .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M,
  .m1F F G I O, .m1F F G J K, .m1F F G J M, .m1F F G J Q, .m1F F G K Q, .m1F F G L M, .m3F F G L M, .m1F F G L O,
  .m3T F G M Q, .m1F F G M R, .m1F F G O Q, .m1F F I J K, .m1T F I J K, .m2T F I J K, .m3T F I J K, .m1F F I J M
]
private def sp8 : List (OrigSpec) := [
  .m2F F I J Q, .m2T F I K L, .m1F F I K M, .m2T F I K M, .m3T F I K M, .m2F F I K O, .m1F F I K Q, .m2F F I K Q,
  .m3F F I K Q, .m2T F I L O, .m2F F I L Q, .m3F F I L Q, .m3F F I M R, .m2F F I O Q, .m2T F J K L, .m3T F J K L,
  .m2T F J K M, .m3F F J K M, .m3T F J K M, .m3F F J K O, .m1F F J K Q, .m2F F J K Q, .m2T F J K Q, .m3F F J K Q,
  .m3T F J K Q, .m3F F J K R, .m1F F J K T, .m1T F J K T, .m3F F J K T, .m1F F J L O, .m3F F J L O, .m1F F J L Q
]
private def sp9 : List (OrigSpec) := [
  .m2F F J M O, .m3F F J M Q, .m1F F J M T, .m3F F J M T, .m2F F J O Q, .m3F F J O Q, .m2F F J Q R, .m2T F J Q R,
  .m3F F J Q R, .m3T F J Q R, .m2T F J Q S, .m1F F J Q T, .m1T F J Q T, .m3F F J Q T, .m3T F J Q T, .m3F F K L M,
  .m3F F K L T, .m1T F K M Q, .m2F F K M Q, .m2F F K O Q, .m2T F K Q R, .m3T F K Q R, .m2T F K Q T, .m3T F K Q T,
  .m3T F L M O, .m2F F L O Q, .m2F F L R S, .m2F F M O Q, .m3F F M O T, .m3F F Q R T, .m3T F Q R T, .m3F F Q S T
]
private def sp10 : List (OrigSpec) := [
  .m2T G I J K, .m3T G I J K, .m2T G I J L, .m2F G I J Q, .m3F G I J Q, .m1F G I J R, .m1T G I K L, .m2T G I K L,
  .m3T G I K L, .m3T G I K M, .m3T G I K O, .m2F G I K Q, .m3F G I K Q, .m1T G I K R, .m1F G I L M, .m1T G I L M,
  .m2F G I L M, .m3T G I L M, .m1T G I L O, .m2F G I L O, .m2T G I L O, .m3F G I L O, .m3T G I L O, .m1T G I L R,
  .m2T G I L R, .m3T G I L R, .m1T G I M O, .m2T G I M O, .m3T G I M Q, .m2T G I M R, .m1T G I O R, .m2T G I O R
]
private def sp11 : List (OrigSpec) := [
  .m2T G I Q R, .m2T G I R S, .m2T G J K L, .m3T G J K L, .m2T G J K M, .m1F G J K Q, .m3F G J K Q, .m1F G J L O,
  .m2T G J M O, .m3F G J M Q, .m2T G J Q R, .m1F G K L M, .m1T G K M O, .m2F G K M O, .m3F G K M S, .m2T G K O R,
  .m2T G K Q R, .m2T G K R S, .m1T G L M O, .m3T G L M O, .m3T G L M R, .m2F G L O Q, .m1T G L O R, .m3T G L O R,
  .m1T G L Q R, .m3T G L Q R, .m1F G M O Q, .m2F G M O Q, .m1T G M Q S, .m2T G M R S, .m3T G O Q R, .m2T G O R S
]
private def sp12 : List (OrigSpec) := [
  .m3T G O R S, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O, .m1T I J K Q, .m1T I J K R,
  .m2T I J L O, .m1T I J M O, .m2T I J M O, .m3T I J M O, .m1T I J M Q, .m3T I J M Q, .m2T I J O S, .m2T I J Q R,
  .m3T I J Q R, .m1F I K L M, .m2F I K L Q, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m1T I K M Q, .m3T I K M Q,
  .m1T I K M R, .m2T I K M R, .m3T I K M R, .m2T I K M T, .m3T I K M T, .m3F I K O Q, .m2T I K O R, .m3T I K O R
]
private def sp13 : List (OrigSpec) := [
  .m2T I K O S, .m2T I K Q R, .m3T I K Q R, .m2T I K R S, .m1F I L M O, .m1T I L M O, .m2T I L M O, .m3T I L M O,
  .m1F I L M R, .m3T I L M R, .m2F I L O Q, .m1F I L O R, .m3T I L O R, .m2F I M O Q, .m3T I M O Q, .m1F I M O R,
  .m2F I M O R, .m2T I M O R, .m3F I M O R, .m2F I M O S, .m2F I M Q S, .m3F I M Q S, .m3T I M Q S, .m2T I M R S,
  .m3T I O Q R, .m2T I O R S, .m2F I R S T, .m3T J K L M, .m1T J K L O, .m3T J K L R, .m1F J K M O, .m2F J K M O
]
private def sp14 : List (OrigSpec) := [
  .m3F J K M O, .m1T J K M Q, .m2F J K M Q, .m3F J K M Q, .m3T J K M Q, .m1F J K M R, .m3T J K M R, .m2F J K M S,
  .m2F J K M T, .m2F J K O Q, .m1F J K O R, .m3F J K O R, .m2T J K Q R, .m3T J K Q R, .m1F J K Q S, .m2F J K Q S,
  .m3F J K Q S, .m2F J K Q T, .m3F J K Q T, .m3F J K R T, .m2F J K S T, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q,
  .m1F J M O R, .m3F J M O R, .m1T J M Q R, .m2F J M Q R, .m1T J M Q S, .m2F J M Q S, .m2F J M Q T, .m2T J O Q R
]
private def sp15 : List (OrigSpec) := [
  .m3T J O Q R, .m2T J O Q S, .m3T J O Q S, .m1T J Q R S, .m2F J Q R S, .m3F J Q R S, .m3F J Q R T, .m2F J Q S T,
  .m3F J Q S T, .m2F K L M R, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L R S, .m1F K M O Q, .m2F K M O Q,
  .m3F K M O Q, .m1F K M O R, .m2F K M O R, .m3F K M O R, .m2F K M O S, .m2F K M Q R, .m1T K M Q S, .m2F K M Q S,
  .m2F K M Q T, .m2F K M R S, .m2F K M R T, .m3T K O Q R, .m2F K O Q S, .m3F K O Q S, .m2T K Q R S, .m1T K Q R T
]
private def sp16 : List (OrigSpec) := [
  .m3T K Q R T, .m2F K Q S T, .m2T K Q S T, .m3F K Q S T, .m3T K Q S T, .m1T L M O Q, .m2F L M O Q, .m1T L M O R,
  .m2F L M O R, .m2T L M O R, .m3T L M O R, .m1T L M Q R, .m2T L M R S, .m1F L O Q R, .m2T L O Q R, .m3T L O Q R,
  .m2T L O R S, .m3T L O R S, .m3T L O S T, .m2T M O Q R, .m3T M O Q R, .m1F M O Q T, .m1T M O R S, .m3F M O R T,
  .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m2F M Q S T, .m2T M Q S T, .m1T O Q R S, .m2T O Q R S, .m3T O Q R T
]
private def sp17 : List (OrigSpec) := [
  .m2T O Q S T, .m3T O R S T, .m1T Q R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F,
  .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I,
  .k5 A B D F K, .k5 A B D F L, .k5 A B D G I, .k5 A B D G L, .k5 A B D I L, .k5 A B D K L, .k5 A B D M O, .k5 A B E F G,
  .k5 A B E G L, .k5 A B E G O, .k5 A B E I L, .k5 A B E I O, .k5 A B E L O, .k5 A B E L R, .k5 A B F G L, .k5 A B F I L
]
private def sp18 : List (OrigSpec) := [
  .k5 A B F K L, .k5 A B G L R, .k5 A B J K L, .k5 A D E F G, .k5 A D E F L, .k5 A D E G L, .k5 A D E I L, .k5 A D E I O,
  .k5 A D F G L, .k5 A D F K L, .k5 A D F K M, .k5 A D F L O, .k5 A D F L R, .k5 A D G K L, .k5 A D G L R, .k5 A D G M O,
  .k5 A D I L O, .k5 A D J K L, .k5 A E F G L, .k5 A E F I L, .k5 A E F K L, .k5 A E F L O, .k5 A E F M O, .k5 A E G I L,
  .k5 A E G I R, .k5 A E G L S, .k5 A E G M O, .k5 A E I K L, .k5 A E I K M, .k5 A E I L O, .k5 A E L M O, .k5 A E L O R
]
private def sp19 : List (OrigSpec) := [
  .k5 A E L O T, .k5 A F J K L, .k5 A F J Q R, .k5 A F J Q T, .k5 A G I L O, .k5 A G L M O, .k5 A I J K L, .k5 A I J K M,
  .k5 A J K L O, .k5 A J K M R, .k5 A J K Q R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F L, .k5 B D E F O,
  .k5 B D E G I, .k5 B D E G L, .k5 B D E G M, .k5 B D E G O, .k5 B D E I K, .k5 B D E I L, .k5 B D E I M, .k5 B D E I O,
  .k5 B D E I R, .k5 B D E J Q, .k5 B D E K L, .k5 B D E K M, .k5 B D E K O, .k5 B D E L O, .k5 B D E L R, .k5 B D E M O
]
private def sp20 : List (OrigSpec) := [
  .k5 B D E O R, .k5 B D E Q R, .k5 B D E Q S, .k5 B D F G L, .k5 B D F G M, .k5 B D F G O, .k5 B D F I L, .k5 B D F I M,
  .k5 B D F I O, .k5 B D F I R, .k5 B D F J M, .k5 B D F J Q, .k5 B D F J T, .k5 B D F K L, .k5 B D F K M, .k5 B D F K Q,
  .k5 B D F L O, .k5 B D F M O, .k5 B D F Q R, .k5 B D F Q S, .k5 B D F R S, .k5 B D G I L, .k5 B D G I M, .k5 B D G I O,
  .k5 B D G I T, .k5 B D G K L, .k5 B D G L M, .k5 B D G L O, .k5 B D G L R, .k5 B D G L T, .k5 B D G M O, .k5 B D G M R
]
private def sp21 : List (OrigSpec) := [
  .k5 B D G O R, .k5 B D G Q R, .k5 B D I K L, .k5 B D I K M, .k5 B D I L O, .k5 B D I L R, .k5 B D I M O, .k5 B D I M R,
  .k5 B D I O R, .k5 B D I Q R, .k5 B D J K L, .k5 B D J Q R, .k5 B D K M R, .k5 B D L M O, .k5 B D L O R, .k5 B D L O S,
  .k5 B E F G L, .k5 B E F I L, .k5 B E F K L, .k5 B E F K M, .k5 B E G I L, .k5 B E G K L, .k5 B E G L O, .k5 B E G L R,
  .k5 B E I M O, .k5 B E L M O, .k5 B E L O R, .k5 B E L R S, .k5 B F G L O, .k5 B F G M R, .k5 B F G O T, .k5 B F I K L
]
private def sp22 : List (OrigSpec) := [
  .k5 B F I L O, .k5 B F I L R, .k5 B F I M O, .k5 B F I Q R, .k5 B F J K L, .k5 B F J Q R, .k5 B F L O R, .k5 B F L R S,
  .k5 B G I L O, .k5 B G I L R, .k5 B G L M O, .k5 B G L O R, .k5 B G L R S, .k5 B G M O R, .k5 B J K M O, .k5 B J K M R,
  .k5 B J K Q R, .k5 B J Q S T, .k5 D E L O R, .k5 D F G K L, .k5 D F G L O, .k5 D F G M R, .k5 D F I K L, .k5 D F I L O,
  .k5 D F I L R, .k5 D F I M O, .k5 D F I M R, .k5 D F I O R, .k5 D F I Q R, .k5 D F J K L, .k5 D F J K M, .k5 D F J K O
]
private def sp23 : List (OrigSpec) := [
  .k5 D F J M O, .k5 D F J Q R, .k5 D F K M O, .k5 D F K M R, .k5 D F K Q R, .k5 D F K Q S, .k5 D F L O T, .k5 D F M O R,
  .k5 D F Q R S, .k5 D F Q R T, .k5 D G I J K, .k5 D G I J Q, .k5 D G I K L, .k5 D G I K M, .k5 D G I L O, .k5 D G I M O,
  .k5 D G I M R, .k5 D G I O R, .k5 D G I Q R, .k5 D G I R S, .k5 D G J K L, .k5 D G J K M, .k5 D G J Q R, .k5 D G K M O,
  .k5 D G L O R, .k5 D I J K L, .k5 D I J K M, .k5 D I J Q R, .k5 D I K M O, .k5 D I K M R, .k5 D I K Q R, .k5 D J K M O
]
private def sp24 : List (OrigSpec) := [
  .k5 D J K M R, .k5 D J K M T, .k5 D J K O R, .k5 D J K Q R, .k5 D J K R S, .k5 D J K S T, .k5 D J L O R, .k5 D J M R S,
  .k5 D J O R S, .k5 D J Q R S, .k5 D J Q S T, .k5 D K M O R, .k5 D K M R S, .k5 D K Q S T, .k5 D L M O R, .k5 E F G K L,
  .k5 E F G L O, .k5 E F G M O, .k5 E F G M Q, .k5 E F G M R, .k5 E F G O R, .k5 E F G Q R, .k5 E F G R S, .k5 E F I J K,
  .k5 E F I K L, .k5 E F I K M, .k5 E F I L M, .k5 E F I L O, .k5 E F I L R, .k5 E F I M O, .k5 E F I M T, .k5 E F I O R
]
private def sp25 : List (OrigSpec) := [
  .k5 E F I O S, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K L, .k5 E F J Q R, .k5 E F K M O, .k5 E F K M R, .k5 E F K O R,
  .k5 E F K Q R, .k5 E F K R S, .k5 E F L M O, .k5 E F L O T, .k5 E F L Q R, .k5 E F L R S, .k5 E F M O R, .k5 E F M Q R,
  .k5 E F M R S, .k5 E F O Q R, .k5 E G I J K, .k5 E G I J Q, .k5 E G I K L, .k5 E G I K M, .k5 E G I K S, .k5 E G I L O,
  .k5 E G I L R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R, .k5 E G I M T, .k5 E G I O R, .k5 E G I O S, .k5 E G I Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 E G I R S, .k5 E G I R T, .k5 E G J K L, .k5 E G J K M, .k5 E G J Q R, .k5 E G K L O, .k5 E G K M O, .k5 E G K O R,
  .k5 E G K Q R, .k5 E G L M O, .k5 E G L O R, .k5 E G L O T, .k5 E G L Q R, .k5 E G L R S, .k5 E G M O R, .k5 E G M O S,
  .k5 E G M O T, .k5 E G M Q R, .k5 E G M R S, .k5 E G O Q R, .k5 E G O R S, .k5 E I J K L, .k5 E I J K M, .k5 E I K M O,
  .k5 E I K O R, .k5 E I K O S, .k5 E I K Q R, .k5 E I L M O, .k5 E I L O R, .k5 E I L O S, .k5 E I L O T, .k5 E I L Q R
]
private def sp27 : List (OrigSpec) := [
  .k5 E I L R S, .k5 E I M O R, .k5 E I M O S, .k5 E I M Q R, .k5 E I M R S, .k5 E I M S T, .k5 E I O Q R, .k5 E I O R S,
  .k5 E I O R T, .k5 E I Q S T, .k5 E I R S T, .k5 E J Q S T, .k5 E K M O R, .k5 E K O Q R, .k5 E K Q R S, .k5 E L M O Q,
  .k5 E L M O R, .k5 E L M O S, .k5 E L M O T, .k5 E L M Q R, .k5 E L M R S, .k5 E L M R T, .k5 E L O Q R, .k5 E L O Q S,
  .k5 E L O R S, .k5 E L O R T, .k5 E L O S T, .k5 E L R S T, .k5 E O R S T, .k5 F G K Q R, .k5 F G L M O, .k5 F G L M R
]
private def sp28 : List (OrigSpec) := [
  .k5 F G L R S, .k5 F G M O R, .k5 F I J K L, .k5 F I J K M, .k5 F I J K O, .k5 F I J Q R, .k5 F I K M O, .k5 F I K M Q,
  .k5 F I K M R, .k5 F I K O R, .k5 F I K O S, .k5 F I K Q R, .k5 F I L M O, .k5 F I L M R, .k5 F I L O R, .k5 F I M O R,
  .k5 F I M O S, .k5 F I M Q R, .k5 F I M R S, .k5 F I O Q R, .k5 F I O R S, .k5 F J K L O, .k5 F J K M O, .k5 F J K M R,
  .k5 F J K Q S, .k5 F J O R S, .k5 F J Q R S, .k5 F J Q S T, .k5 F J R S T, .k5 F K Q R S, .k5 F L M O R, .k5 F L M O S
]
private def sp29 : List (OrigSpec) := [
  .k5 F L M O T, .k5 F L M Q R, .k5 F L M R S, .k5 F L O Q R, .k5 F L O R S, .k5 F L O R T, .k5 F O R S T, .k5 G I J K L,
  .k5 G I J K M, .k5 G I J K O, .k5 G I J Q R, .k5 G I K M O, .k5 G I K M Q, .k5 G I K M R, .k5 G I K M S, .k5 G I K M T,
  .k5 G I K O R, .k5 G I K O S, .k5 G I K Q R, .k5 G I K R S, .k5 G I L M O, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T,
  .k5 G I L Q R, .k5 G I L R S, .k5 G I M O R, .k5 G I M O S, .k5 G I M O T, .k5 G I M Q R, .k5 G I M Q S, .k5 G I M R S
]
private def sp30 : List (OrigSpec) := [
  .k5 G I O Q R, .k5 G I O R S, .k5 G I O R T, .k5 G I O S T, .k5 G I Q R S, .k5 G I R S T, .k5 G J K L O, .k5 G J K M O,
  .k5 G J Q S T, .k5 G K M Q R, .k5 G K O Q R, .k5 G K O R S, .k5 G K Q R S, .k5 G K Q S T, .k5 G L M O Q, .k5 G L M O R,
  .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M R S, .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T,
  .k5 G L Q S T, .k5 G L R S T, .k5 G M O Q R, .k5 G M O R S, .k5 G M O S T, .k5 G O Q S T, .k5 G O R S T, .k5 I J K L M
]
private def sp31 : List (OrigSpec) := [
  .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R,
  .k5 I J K M S, .k5 I J K O R, .k5 I J K Q S, .k5 I J K Q T, .k5 I J L M O, .k5 I J M O R, .k5 I J M Q R, .k5 I J M S T,
  .k5 I J O Q R, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R, .k5 I K M O S,
  .k5 I K M O T, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T, .k5 I K M R S, .k5 I K M R T, .k5 I K M S T, .k5 I K O Q R
]
private def sp32 : List (OrigSpec) := [
  .k5 I K O Q S, .k5 I K O R S, .k5 I K O R T, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T,
  .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R, .k5 I L M R S, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T,
  .k5 I L O S T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R, .k5 I M O R S, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q S T,
  .k5 I O R S T, .k5 J K M Q S, .k5 J O Q S T, .k5 K M O Q R, .k5 K O Q R S, .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S
]
private def sp33 : List (OrigSpec) := [
  .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T,
  .k5 L O R S T, .k5 M O Q R S, .k5 M O Q R T, .k5 M O R S T, .k6 A B D F G I, .k6 A B D F I J, .k6 A B D F I K, .k6 A B D F J K,
  .k6 A B D F J M, .k6 A B D F J O, .k6 A B D F J Q, .k6 A B D F J R, .k6 A B D F J S, .k6 A B D F J T, .k6 A B D F K M, .k6 A B D F K Q,
  .k6 A B D F M Q, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F Q R, .k6 A B D F Q S, .k6 A B D F Q T, .k6 A B D F S T
]
private def sp34 : List (OrigSpec) := [
  .k6 A B D G I J, .k6 A B D G J Q, .k6 A B D G K Q, .k6 A B D I J Q, .k6 A B D I K Q, .k6 A B D J M O, .k6 A B D J M Q, .k6 A B D J M S,
  .k6 A B D J M T, .k6 A B D J O Q, .k6 A B D J Q R, .k6 A B D J Q S, .k6 A B D J Q T, .k6 A B D J R S, .k6 A B D J S T, .k6 A B D K M Q,
  .k6 A B D K Q T, .k6 A B D M S T, .k6 A B D Q R S, .k6 A B D Q R T, .k6 A B D Q S T, .k6 A B E F I J, .k6 A B E F J Q, .k6 A B E F J T,
  .k6 A B F G I J, .k6 A B F I K Q, .k6 A B F I M Q, .k6 A B F J M Q, .k6 A B F J M T, .k6 A B F J Q S, .k6 A B F J S T, .k6 A B F Q R S
]
private def sp35 : List (OrigSpec) := [
  .k6 A B F Q S T, .k6 A B I K O Q, .k6 A B J K M Q, .k6 A B J K Q S, .k6 A B J Q R S, .k6 A B J Q R T, .k6 A B J Q S T, .k6 A B M Q R S,
  .k6 A B Q R S T, .k6 A D E F J T, .k6 A D E G I J, .k6 A D E I J Q, .k6 A D F G I J, .k6 A D F I J Q, .k6 A D F J S T, .k6 A D F M Q S,
  .k6 A D F M Q T, .k6 A D F Q R S, .k6 A D F Q R T, .k6 A D F Q S T, .k6 A D F R S T, .k6 A D G I J T, .k6 A D I K Q S, .k6 A D J M S T,
  .k6 A D J O R S, .k6 A D J Q R S, .k6 A D J Q R T, .k6 A D J Q S T, .k6 A D M Q R S, .k6 A E F G I J, .k6 A E F I J T, .k6 A E F J M Q
]
private def sp36 : List (OrigSpec) := [
  .k6 A E F J M S, .k6 A E F J M T, .k6 A E F J Q R, .k6 A E F J Q T, .k6 A E F J S T, .k6 A E F K M Q, .k6 A E F K S T, .k6 A E F M Q T,
  .k6 A E F Q R S, .k6 A E F R S T, .k6 A E G I J S, .k6 A E G J S T, .k6 A E G K S T, .k6 A E I J S T, .k6 A E J K M Q, .k6 A E J Q R S,
  .k6 A E J Q S T, .k6 A F J K M O, .k6 A F J K M Q, .k6 A F J K O Q, .k6 A F J K Q S, .k6 A F J K Q T, .k6 A F J K R S, .k6 A F J O Q S,
  .k6 A F J Q R S, .k6 A F J Q R T, .k6 A F J Q S T, .k6 A F M O R S, .k6 A F M Q R S, .k6 A F Q R S T, .k6 A G I K R S, .k6 A G I K S T
]
private def sp37 : List (OrigSpec) := [
  .k6 A I J Q S T, .k6 A J K M O Q, .k6 A J K M Q S, .k6 A J K M Q T, .k6 A J K Q S T, .k6 A J M O R S, .k6 A J M Q R S, .k6 A J M Q R T,
  .k6 A J Q R S T, .k6 A K M O R S, .k6 A M Q R S T, .k6 B D F G I J, .k6 B D F I J Q, .k6 B D F I J T, .k6 B D F I K Q, .k6 B D F J K M,
  .k6 B D F J K O, .k6 B D F J K Q, .k6 B D F J K T, .k6 B D F J M Q, .k6 B D F J M T, .k6 B D F J O Q, .k6 B D F J Q R, .k6 B D F J Q S,
  .k6 B D F J Q T, .k6 B D F J S T, .k6 B D F K O Q, .k6 B D F L O Q, .k6 B D F Q R S, .k6 B D F Q R T, .k6 B D F Q S T, .k6 B D G I J Q
]
private def sp38 : List (OrigSpec) := [
  .k6 B D G I J T, .k6 B D G I Q S, .k6 B D I K O Q, .k6 B D I K Q S, .k6 B D I K Q T, .k6 B D J Q R S, .k6 B D J Q R T, .k6 B D K M O Q,
  .k6 B D K M Q S, .k6 B D K M Q T, .k6 B D K M S T, .k6 B D K O R S, .k6 B D K Q S T, .k6 B D M Q R S, .k6 B D M Q R T, .k6 B D Q R S T,
  .k6 B E F G I J, .k6 B E F I K Q, .k6 B E F J M Q, .k6 B E F J M S, .k6 B E F J Q R, .k6 B E F J Q S, .k6 B E F Q R S, .k6 B E G I J Q,
  .k6 B E G I J T, .k6 B E G I K Q, .k6 B E I J Q T, .k6 B E I K O Q, .k6 B E J K M Q, .k6 B E J K Q S, .k6 B E J K Q T, .k6 B E J K R S
]
private def sp39 : List (OrigSpec) := [
  .k6 B E J M O Q, .k6 B E J Q R S, .k6 B E J Q R T, .k6 B E J Q S T, .k6 B F I K O Q, .k6 B F J K M Q, .k6 B F J K Q S, .k6 B F J K Q T,
  .k6 B F J K R S, .k6 B F J Q R S, .k6 B F J Q S T, .k6 B F M Q R S, .k6 B F Q R S T, .k6 B J K M O Q, .k6 B J K M Q S, .k6 B J K Q S T,
  .k6 B J M O Q S, .k6 B J M O R S, .k6 B J Q R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E F G I J, .k6 D E F G I Q, .k6 D E F I J Q,
  .k6 D E F I J S, .k6 D E F I J T, .k6 D E F J K M, .k6 D E F J M Q, .k6 D E F J M S, .k6 D E F J M T, .k6 D E F J O Q, .k6 D E F J Q R
]
private def sp40 : List (OrigSpec) := [
  .k6 D E F J Q S, .k6 D E F J Q T, .k6 D E F J S T, .k6 D E F K M Q, .k6 D E F K O Q, .k6 D E F K Q S, .k6 D E F K Q T, .k6 D E F Q R S,
  .k6 D E G I J Q, .k6 D E G I J S, .k6 D E G I J T, .k6 D E G I K Q, .k6 D E G J K Q, .k6 D E G J Q S, .k6 D E I J Q S, .k6 D E I J R S,
  .k6 D E I J S T, .k6 D E I K O Q, .k6 D E I K Q T, .k6 D E I M Q T, .k6 D E J K M O, .k6 D E J K O Q, .k6 D E K M O Q, .k6 D E K M Q S,
  .k6 D E L R S T, .k6 D F G I J Q, .k6 D F G I J T, .k6 D F G I K Q, .k6 D F G I O Q, .k6 D F G K R S, .k6 D F G M O Q, .k6 D F G Q S T
]
private def sp41 : List (OrigSpec) := [
  .k6 D F I J S T, .k6 D F I K O Q, .k6 D F I K Q S, .k6 D F I K Q T, .k6 D F I K R T, .k6 D F I M O Q, .k6 D F J K M Q, .k6 D F J K Q S,
  .k6 D F J K R S, .k6 D F K M O Q, .k6 D F K M O R, .k6 D F K M Q S, .k6 D F K Q S T, .k6 D F M O R S, .k6 D F Q R S T, .k6 D G I K Q T,
  .k6 D I M Q S T, .k6 D J M Q R T, .k6 E F G I J Q, .k6 E F G I J T, .k6 E F G I K Q, .k6 E F I M O Q, .k6 E F J K M Q, .k6 E F Q R S T,
  .k6 E G M O R S, .k6 E J K M O Q, .k6 E J M O R S, .k6 E K M R S T, .k6 F G I J O Q, .k6 F G I J O R, .k6 F G I J O S, .k6 F G I J Q S
]
private def sp42 : List (OrigSpec) := [
  .k6 F G I J Q T, .k6 F G I J R S, .k6 F G I K O Q, .k6 F G I K Q S, .k6 F G I K Q T, .k6 F G I K R S, .k6 F G I L M Q, .k6 F G I L O Q,
  .k6 F G I L O R, .k6 F G I L Q S, .k6 F G I L R S, .k6 F G I M O Q, .k6 F G I M O R, .k6 F G I M Q R, .k6 F G I M Q S, .k6 F G I M R S,
  .k6 F G I O R S, .k6 F G J K M O, .k6 F G J K M Q, .k6 F G J K M T, .k6 F G J K O Q, .k6 F G J K Q S, .k6 F G J K Q T, .k6 F G J K R S,
  .k6 F G J L M Q, .k6 F G J L O Q, .k6 F G J M O Q, .k6 F G J O R S, .k6 F G J Q R S, .k6 F G J Q R T, .k6 F G J Q S T, .k6 F G K L M Q
]
private def sp43 : List (OrigSpec) := [
  .k6 F G K L O Q, .k6 F G K L O R, .k6 F G K L R S, .k6 F G K M O Q, .k6 F G K Q S T, .k6 F G L M Q S, .k6 F G L O R S, .k6 F G M O R S,
  .k6 F G M Q R S, .k6 F G O R S T, .k6 F G Q R S T, .k6 F I M Q S T, .k6 F I Q R S T, .k6 F J K M O Q, .k6 F J K M O R, .k6 F J K M Q S,
  .k6 F J K M Q T, .k6 F J K M R S, .k6 F J K O Q S, .k6 F J K O R S, .k6 F J K Q S T, .k6 F J K R S T, .k6 F J M O R S, .k6 F J M Q R S,
  .k6 F J M Q S T, .k6 F J M R S T, .k6 F J Q R S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 I L O R S T, .k6 I M O Q S T, .k6 I M O R S T
]
private def sp44 : List (OrigSpec) := [
  .k6 J K M O Q S, .k6 J K M O Q T, .k6 J K M O R S, .k6 J K M O R T, .k6 J K M O S T, .k6 J K M Q R S, .k6 J K M Q R T, .k6 J K M Q S T,
  .k6 J K M R S T, .k6 J K O Q S T, .k6 J K O R S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L M Q R T, .k6 K L O Q S T, .k6 K L O R S T,
  .k6 K L Q R S T, .k6 K M O Q S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G D F B E, .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B F,
  .j44 A I D F B E, .j44 A I D F E G, .j44 A J B D E F, .j44 A J B F E G, .j44 A J B F E I, .j35 A J B E G I, .j35 A J F B D G, .j35 A J F B D I
]
private def sp45 : List (OrigSpec) := [
  .j35 A J F B E G, .j35 A J F D E G, .j35 A J F D E I, .j35 A J F D G I, .j35 A J F E G I, .j44 A K D F E I, .j35 A K F B D G, .j35 A K J B D F,
  .j35 A K J B D I, .j35 A K J B G I, .j35 A K J D E I, .j35 A K J D G I, .j35 A K J E F I, .j35 A K J F G I, .j44 A L G J B D, .j44 A L J K B D,
  .j44 A L J K B E, .j44 A L J K D E, .j44 A M B D E G, .j44 A M B F D J, .j35 A M B E F J, .j35 A M F B D G, .j35 A M F B D J, .j35 A M F B D K,
  .j35 A M F G J K, .j35 A M J B D F, .j35 A M J B D K, .j35 A M J D F K, .j35 A M K B D F, .j35 A M K B F I, .j44 A O B M E G, .j35 A O F B D J
]
private def sp46 : List (OrigSpec) := [
  .j35 A Q B E F J, .j35 A Q F B D G, .j35 A Q F B D J, .j35 A Q F B J K, .j35 A Q F D G I, .j35 A Q F E I J, .j35 A Q F F M O, .j35 A Q F G J K,
  .j35 A Q J B D F, .j35 A Q J B D K, .j35 A Q J B F I, .j35 A Q J D E K, .j35 A Q J D F K, .j35 A Q J E F K, .j35 A Q J E F O, .j35 A Q J F K M,
  .j35 A Q J J M O, .j35 A Q J K M O, .j35 A Q M B D F, .j35 A Q M B D J, .j35 A Q M B F I, .j35 A Q M F J K, .j44 B I D E F G, .j44 B I D F E G,
  .j44 B J D E F I, .j35 B J F D G I, .j44 B K D E G I, .j44 B K D F G I, .j44 B K F J G I, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J E G I
]
private def sp47 : List (OrigSpec) := [
  .j35 B K J F G I, .j44 B L D E E J, .j44 B L D F E G, .j44 B L D G E I, .j44 B L F I E G, .j44 B L J K D F, .j44 B L J K F J, .j44 B L J K G J,
  .j44 B M D F E G, .j44 B M D F F J, .j44 B M D F G I, .j44 B M D F G L, .j44 B M D I E G, .j44 B M D I E L, .j44 B M D I G L, .j44 B M D K E G,
  .j44 B M D K E I, .j44 B M D K F L, .j44 B M D K G L, .j44 B M F G E L, .j44 B M F K E L, .j44 B M J K D G, .j35 B M J D F K, .j44 B O D K E I,
  .j44 B O D K E L, .j44 B O D K G L, .j44 B O F I I K, .j44 B Q D F F J, .j35 B Q F D F J, .j35 B Q F D G I, .j35 B Q F D G K, .j35 B Q F D I K
]
private def sp48 : List (OrigSpec) := [
  .j35 B Q F D K M, .j35 B Q F D K O, .j35 B Q F E G K, .j35 B Q F F K O, .j35 B Q F G J K, .j35 B Q J D F I, .j35 B Q J D F K, .j35 B Q J D G I,
  .j35 B Q J D G K, .j35 B Q J D I K, .j35 B Q J D K M, .j35 B Q J D K O, .j35 B Q J D M O, .j35 B Q J E F K, .j35 B Q J E G I, .j35 B Q J F J K,
  .j35 B Q M D F J, .j35 B Q M D K O, .j35 B R Q D K M, .j35 D J E F G I, .j35 D J F E F I, .j35 D J F E G I, .j35 D J G F G I, .j44 D K F G E I,
  .j44 D K F J E I, .j44 D K I J G I, .j35 D K F E G I, .j35 D K J E F G, .j35 D K J E F I, .j35 D K J E F J, .j35 D K J E G I, .j35 D K J F G I
]
private def sp49 : List (OrigSpec) := [
  .j44 D L F G E F, .j44 D L F K G I, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J, .j44 D L J K F G, .j44 D L J K F I,
  .j44 D L J K F J, .j44 D L J K G I, .j44 D L J K G J, .j44 D L J K I K, .j35 D L J E F J, .j35 D L J F G I, .j44 D M F G E L, .j44 D M F I E G,
  .j44 D M F I E L, .j44 D M F K E G, .j44 D M F K E I, .j44 D M F K E L, .j44 D M F K G L, .j44 D M F K I L, .j44 D M G I E L, .j44 D M G K E I,
  .j44 D M G K I L, .j44 D M I K E F, .j44 D M I K E L, .j44 D M I K F G, .j44 D M I K F L, .j44 D M J K E F, .j44 D M J K E G, .j44 D M J K E I
]
private def sp50 : List (OrigSpec) := [
  .j44 D M J K E L, .j44 D M J K F G, .j44 D M J K F I, .j44 D M J K F L, .j44 D M J K G I, .j44 D M J K G L, .j44 D M J K I L, .j35 D M F E G J,
  .j35 D M F E G K, .j35 D M F E J K, .j35 D M F G J K, .j35 D M J E F I, .j35 D M J E F J, .j35 D M J E F K, .j35 D M J E J K, .j35 D M J F G I,
  .j35 D M J F J K, .j44 D O F G E L, .j44 D O F I E L, .j44 D O F K E I, .j44 D O F K E L, .j44 D O F K G I, .j44 D O F K G M, .j44 D O F M E G,
  .j44 D O F M E I, .j44 D O F M E L, .j44 D O F M G I, .j44 D O F M G L, .j44 D O F M I L, .j44 D O G M E I, .j44 D O I M E L, .j44 D O J K E F
]
private def sp51 : List (OrigSpec) := [
  .j44 D O J K E G, .j44 D O J K E I, .j44 D O J K E J, .j44 D O J K E L, .j44 D O J K F G, .j44 D O J K G I, .j44 D O J K I L, .j44 D O J M E I,
  .j44 D O J M E J, .j44 D O J M E L, .j44 D O J M F I, .j44 D O J M G I, .j44 D O J M G J, .j44 D O J M G L, .j44 D O J M I L, .j44 D O K M E I,
  .j44 D O K M E L, .j44 D O K M G I, .j44 D O K M G L, .j35 D O F E I J, .j35 D O F G I K, .j35 D O J E F I, .j35 D O J E I K, .j35 D O J G I M,
  .j44 D Q F M E I, .j44 D Q F M E J, .j44 D Q F M E K, .j44 D Q F M G I, .j44 D Q F M G L, .j44 D Q F M G O, .j44 D Q F M I L, .j44 D Q G J E K
]
private def sp52 : List (OrigSpec) := [
  .j44 D Q G M E J, .j44 D Q G M I O, .j44 D Q G M L O, .j44 D Q J M E K, .j44 D Q J M F I, .j44 D Q J M G I, .j44 D Q J M I L, .j44 D Q J M I O,
  .j35 D Q F E G I, .j35 D Q F E G J, .j35 D Q F E G K, .j35 D Q F E G O, .j35 D Q F E I J, .j35 D Q F E I K, .j35 D Q F E J K, .j35 D Q F E K M,
  .j35 D Q F E L M, .j35 D Q F E L O, .j35 D Q F G I J, .j35 D Q F G I K, .j35 D Q F G I M, .j35 D Q F G I O, .j35 D Q F G K M, .j35 D Q F G K O,
  .j35 D Q F G L M, .j35 D Q F G L O, .j35 D Q F I L M, .j35 D Q J E F I, .j35 D Q J E F J, .j35 D Q J E F K, .j35 D Q J E F M, .j35 D Q J E F O
]
private def sp53 : List (OrigSpec) := [
  .j35 D Q J E G I, .j35 D Q J E G K, .j35 D Q J E G O, .j35 D Q J E I K, .j35 D Q J E I M, .j35 D Q J E I O, .j35 D Q J E J K, .j35 D Q J E K M,
  .j35 D Q J E K O, .j35 D Q J E L M, .j35 D Q J E L O, .j35 D Q J E M O, .j35 D Q J F G I, .j35 D Q J F G K, .j35 D Q J F G M, .j35 D Q J F G O,
  .j35 D Q J F I K, .j35 D Q J F I L, .j35 D Q J F I M, .j35 D Q J F I O, .j35 D Q J F J K, .j35 D Q J F J O, .j35 D Q J F K M, .j35 D Q J F K O,
  .j35 D Q J F L M, .j35 D Q J F L O, .j35 D Q J F M O, .j35 D Q J G I K, .j35 D Q J G I M, .j35 D Q J G I O, .j35 D Q J G K M, .j35 D Q J G K O
]
private def sp54 : List (OrigSpec) := [
  .j35 D Q J G L M, .j35 D Q J G L O, .j35 D Q J G M O, .j35 D Q J I K O, .j35 D Q J I L M, .j35 D Q J I L O, .j35 D Q J I M O, .j35 D Q J J M O,
  .j35 D Q J K M O, .j35 D Q K F I O, .j35 D Q M E F J, .j35 D Q M E J K, .j35 D Q M E J O, .j44 D R F J G I, .j44 D R F O G I, .j44 D R F Q E F,
  .j44 D R F Q E L, .j44 D R F Q G I, .j44 D R F Q G M, .j44 D R F Q I L, .j44 D R F Q K O, .j44 D R F Q L M, .j44 D R G I E L, .j44 D R G I E O,
  .j44 D R G K E O, .j44 D R G Q I M, .j44 D R G Q L M, .j44 D R I K E O, .j44 D R J K E L, .j44 D R J K E O, .j44 D R J K F G, .j44 D R J K F I
]
private def sp55 : List (OrigSpec) := [
  .j44 D R J K G I, .j44 D R J M F I, .j44 D R J M G I, .j44 D R J M G L, .j44 D R J M I L, .j44 D R J O E J, .j44 D R J O F G, .j44 D R J O F I,
  .j44 D R J O I K, .j44 D R J Q E G, .j44 D R J Q E J, .j44 D R J Q E L, .j44 D R J Q E O, .j44 D R J Q F G, .j44 D R J Q F I, .j44 D R J Q F K,
  .j44 D R J Q F L, .j44 D R J Q G I, .j44 D R J Q G J, .j44 D R J Q G K, .j44 D R J Q G L, .j44 D R J Q I J, .j44 D R J Q I L, .j44 D R J Q K O,
  .j44 D R K M E L, .j44 D R K M E O, .j44 D R K O E L, .j44 D R K Q E L, .j44 D R K Q E O, .j44 D R K Q F I, .j44 D R M O E L, .j35 D R F I L M
]
private def sp56 : List (OrigSpec) := [
  .j35 D R J E F O, .j35 D R J E G I, .j35 D R J E G O, .j35 D R J E L M, .j35 D R J F I M, .j35 D R Q E F I, .j35 D R Q E F J, .j35 D R Q E F K,
  .j35 D R Q E I K, .j35 D R Q F I K, .j35 D R Q F I M, .j35 D R Q F I O, .j35 D R Q F K M, .j44 D S J Q F J, .j35 D S F G I Q, .j35 D S F G K Q,
  .j35 D S F G K R, .j35 D S F G L Q, .j35 D S F I K Q, .j35 D S J E F M, .j35 D S J E F R, .j35 D S J E J M, .j35 D S J F G Q, .j35 D S J F I Q,
  .j35 D S J F K M, .j35 D S J F K Q, .j35 D S J F K R, .j35 D S J F M Q, .j35 D S J G K Q, .j35 D S J G K R, .j35 D S J I K Q, .j35 D S J I K R
]
private def sp57 : List (OrigSpec) := [
  .j35 D S J K O R, .j35 D S M F K Q, .j35 D S Q E F J, .j35 D S Q F I M, .j35 D S Q F I R, .j35 D S Q F K R, .j35 D S Q F Q R, .j35 D S Q M Q R,
  .j44 D T J K F J, .j44 D T K Q F J, .j35 E K J F G I, .j44 E L F K G I, .j44 E L I K F G, .j44 E L J K F G, .j44 E L J K F I, .j44 E L J K G I,
  .j44 E M F I G L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M G K I L, .j44 E M I K F L, .j44 E M I K G L, .j44 E M I K K L,
  .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M J F G L, .j35 E M K F G I, .j44 E O F K G L, .j44 E O F K I L
]
private def sp58 : List (OrigSpec) := [
  .j44 E O F M G L, .j44 E O F M I L, .j44 E O G K I L, .j44 E O G M F L, .j44 E O G M I L, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M G L,
  .j44 E O J M I L, .j44 E O K M G L, .j44 E Q F G L O, .j44 E Q F M G L, .j44 E Q J M I O, .j35 E Q F G I J, .j35 E Q F G I K, .j35 E Q F G L O,
  .j35 E Q F G M O, .j35 E Q F I L M, .j35 E Q J F I K, .j35 E Q J F L O, .j35 E Q J G I K, .j35 E Q J G I L, .j35 E Q J G L O, .j35 E Q J I L M,
  .j35 E Q J I L O, .j35 E Q J I M O, .j35 E Q J K L O, .j44 E R F I G L, .j44 E R F I G O, .j44 E R F J L O, .j44 E R F K G O, .j44 E R F K L O
]
private def sp59 : List (OrigSpec) := [
  .j44 E R F Q G L, .j44 E R F Q I L, .j44 E R F Q L O, .j44 E R G K F O, .j44 E R G K I O, .j44 E R G K L O, .j44 E R I K G O, .j44 E R I K L O,
  .j44 E R I L G O, .j44 E R I L L O, .j44 E R I M G O, .j44 E R I O F L, .j44 E R I O G L, .j44 E R J K G O, .j44 E R J K I O, .j44 E R J M L O,
  .j44 E R J O F G, .j44 E R J O I L, .j44 E R J Q G L, .j44 E R J Q G O, .j44 E R J Q I L, .j44 E R J Q I O, .j44 E R J Q L M, .j44 E R J Q L O,
  .j44 E R K M G L, .j44 E R K M G O, .j44 E R K O G L, .j44 E R K Q G L, .j44 E R K Q G O, .j44 E R M O G L, .j44 E S F L L R, .j44 E S G R I O
]
private def sp60 : List (OrigSpec) := [
  .j44 E T F J G I, .j44 E T F J G L, .j44 E T F J G O, .j44 E T F J L O, .j44 E T F J M O, .j44 E T F J Q S, .j44 E T G I F J, .j44 E T K O F J,
  .j44 E T L O F J, .j44 E T M O F J, .j44 E T O R F J, .j44 F L J K G I, .j44 F M I K G I, .j44 F M I K G L, .j44 F M J K G I, .j44 F M J K G L,
  .j44 F M J K I L, .j35 F M I G J L, .j35 F M J G I L, .j35 F M K G I L, .j44 F O J K G I, .j44 F O J K G L, .j44 F O J M G I, .j44 F O J M G L,
  .j44 F O J M I L, .j44 F O K M G I, .j44 F O K M G L, .j44 F O K M I L, .j35 F O J G I K, .j35 F O M G I L, .j44 F Q J M G I, .j44 F Q J M G L
]
private def sp61 : List (OrigSpec) := [
  .j44 F Q J M I L, .j44 F Q J M K O, .j44 F Q K M G I, .j44 F Q K M I L, .j44 F Q K M I O, .j35 F Q J G I J, .j35 F Q J G I K, .j35 F Q J G I L,
  .j35 F Q J G I M, .j35 F Q J G I O, .j35 F Q J G K M, .j35 F Q J G K O, .j35 F Q J G L M, .j35 F Q J G L O, .j35 F Q J G M O, .j35 F Q J I K O,
  .j35 F Q J I L M, .j35 F Q J I L O, .j35 F Q J I M O, .j35 F Q J J K M, .j35 F Q J J K O, .j35 F Q J K L O, .j35 F Q J K M O, .j35 F Q K G I J,
  .j35 F Q M G I J, .j35 F Q M G I L, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G L O, .j35 F Q M J K M, .j35 F Q M J K O, .j35 F Q O G I K
]
private def sp62 : List (OrigSpec) := [
  .j35 F Q O J K O, .j44 F R I L G I, .j44 F R I M G L, .j44 F R I O G I, .j44 F R I O G L, .j44 F R I Q L M, .j44 F R I Q L O, .j44 F R J K I L,
  .j44 F R J M G I, .j44 F R J M I L, .j44 F R J M I O, .j44 F R J O G I, .j44 F R J O G L, .j44 F R J O I L, .j44 F R J O I M, .j44 F R J Q G I,
  .j44 F R J Q G L, .j44 F R J Q G O, .j44 F R J Q I J, .j44 F R J Q I K, .j44 F R J Q I L, .j44 F R J Q I M, .j44 F R J Q I O, .j44 F R J Q K L,
  .j44 F R J Q K O, .j44 F R J Q L O, .j44 F R J Q M O, .j44 F R K M G I, .j44 F R K M G L, .j44 F R K M G O, .j44 F R K M I L, .j44 F R K O G I
]
private def sp63 : List (OrigSpec) := [
  .j44 F R K O G L, .j44 F R K Q G I, .j44 F R K Q G L, .j44 F R K Q G M, .j44 F R K Q G O, .j44 F R K Q I L, .j44 F R K Q I M, .j44 F R K Q I O,
  .j44 F R K Q J Q, .j44 F R K Q L O, .j44 F R K Q M O, .j44 F R M O G L, .j44 F R O Q J Q, .j35 F R J G I J, .j35 F R J G I K, .j35 F R J I L M,
  .j35 F R J I L O, .j35 F R Q G I J, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I M, .j35 F R Q G I O, .j35 F R Q G J K, .j35 F R Q G L M,
  .j35 F R Q G L O, .j35 F R Q G M O, .j35 F R Q I K O, .j35 F R Q I M O, .j35 F R Q J K M, .j35 F R Q J K O, .j35 F R Q J M O, .j35 F R Q K M O
]
private def sp64 : List (OrigSpec) := [
  .j44 F S I R G I, .j44 F S J Q G I, .j44 F S J Q G L, .j44 F S J Q I R, .j44 F S J Q L O, .j44 F S K O I R, .j44 F S K Q G K, .j44 F S K Q G M,
  .j44 F S K Q I R, .j44 F S K R I O, .j44 F S M Q I R, .j44 F S M Q L R, .j44 F S Q R L O, .j35 F S J G I Q, .j35 F S J G K Q, .j35 F S J G K R,
  .j35 F S J G L R, .j35 F S J G O R, .j35 F S J I K Q, .j35 F S J I K R, .j35 F S J I L Q, .j35 F S J I L R, .j35 F S J I M Q, .j35 F S J I Q R,
  .j35 F S J K M Q, .j35 F S J K M R, .j35 F S J K O Q, .j35 F S J K O R, .j35 F S J L M Q, .j35 F S J M O R, .j35 F S J M Q R, .j35 F S K I L Q
]
private def sp65 : List (OrigSpec) := [
  .j35 F S M J K Q, .j35 F S M J K R, .j35 F S M J Q R, .j35 F S Q G I J, .j35 F S Q G I K, .j35 F S Q G I M, .j35 F S Q G I O, .j35 F S Q G I R,
  .j35 F S Q G J K, .j35 F S Q G L R, .j35 F S Q I O R, .j35 F S Q J K M, .j35 F S Q J K O, .j35 F S Q J K R, .j35 F S Q J M R, .j35 F S Q K L R,
  .j35 F S Q K O R, .j35 F S Q M O R, .j35 F S R J K M, .j44 F T J Q R S, .j44 F T O Q G I, .j44 F T Q R G I, .j44 F T Q S J K, .j35 F T J G I J,
  .j35 F T J G I K, .j35 F T J G I S, .j35 F T J G K M, .j35 F T J I K Q, .j35 F T J I Q R, .j35 F T J I Q S, .j35 F T J K M Q, .j35 F T J K Q S
]
private def sp66 : List (OrigSpec) := [
  .j35 F T J L R S, .j35 F T J M O Q, .j35 F T J M Q S, .j35 F T J O Q S, .j35 F T J Q R S, .j35 F T M J K M, .j35 F T M J Q R, .j35 F T M J Q S,
  .j35 F T M Q R S, .j35 F T Q G K Q, .j35 F T Q J K M, .j35 F T Q J K O, .j35 F T Q J K Q, .j35 F T Q J K R, .j35 F T Q J K S, .j35 F T Q J R S,
  .j35 F T Q O R S, .j35 F T S I K Q, .j35 F T S J K Q, .j35 F T S J Q R, .j35 F T S M Q R, .j44 G M I K K L, .j44 G M J K I L, .j44 G M J K K L,
  .j44 G O J M I L, .j44 G O K M I L, .j44 G Q J M I L, .j44 G Q J M I O, .j44 G Q J M L O, .j44 G Q K M L O, .j35 G Q J K L O, .j35 G Q J K M O
]
private def sp67 : List (OrigSpec) := [
  .j44 G R I K L O, .j44 G R I K M O, .j44 G R I M L O, .j44 G R I Q L M, .j44 G R I Q L O, .j44 G R I Q M O, .j44 G R J K L O, .j44 G R J K M O,
  .j44 G R J Q I L, .j44 G R J Q I O, .j44 G R J Q K L, .j44 G R J Q L M, .j44 G R J Q L O, .j44 G R K Q I O, .j44 G R K Q L M, .j44 G R K Q L O,
  .j44 G R K Q M O, .j44 G S I Q M R, .j44 G S J Q I R, .j44 G S J Q L R, .j44 G S K Q L R, .j44 G S K Q O R, .j35 G S J L M Q, .j35 G S J M O R,
  .j44 G T Q S O R, .j44 I Q J M L O, .j44 I Q J M M O, .j44 I Q K M L O, .j44 I Q K M M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K M O
]
private def sp68 : List (OrigSpec) := [
  .j44 I R J M L O, .j44 I R J Q L M, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K M L O, .j44 I R K Q L M, .j44 I R K Q L O, .j44 I R K Q M O,
  .j44 I S J K M R, .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J Q L R, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J Q Q R,
  .j44 I S J R L O, .j44 I S J R M O, .j44 I S K M L R, .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K O L R, .j44 I S K O M R, .j44 I S K Q L O,
  .j44 I S K Q L R, .j44 I S K Q M R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S K R M O, .j44 I S M O L R, .j44 I S M Q L M, .j44 I S M Q L R
]
private def sp69 : List (OrigSpec) := [
  .j44 I S M Q O R, .j35 I S J L M Q, .j35 I S J M O Q, .j35 I S J M O R, .j35 I S K L M Q, .j44 I T J K O R, .j44 I T J M R S, .j44 I T J Q K O,
  .j44 I T J Q L O, .j44 I T J Q R S, .j44 I T J S O R, .j44 I T J S Q R, .j44 I T K M L O, .j44 I T K M O R, .j44 I T K M R S, .j44 I T K O R S,
  .j44 I T K Q O R, .j44 I T K Q R S, .j44 I T K R O S, .j44 I T K S O R, .j44 I T M O R S, .j44 I T M Q O R, .j44 I T M Q R S, .j44 I T M R L O,
  .j44 I T M R O S, .j44 I T M R R S, .j44 I T M S O R, .j44 I T O Q R S, .j44 I T Q S O R, .j44 I T R S M O, .j35 I T J K Q S, .j35 I T J K R S
]
private def sp70 : List (OrigSpec) := [
  .j35 I T J L R S, .j35 I T J M O Q, .j35 I T J M Q S, .j35 I T J M R S, .j35 I T J O R S, .j35 I T J Q R S, .j35 I T K Q R S, .j35 J R Q K M O,
  .j35 J R Q K M Q, .j44 J S Q R K M, .j44 J S Q R K O, .j44 J S Q R L O, .j44 J S Q R M O, .j35 J S M K O Q, .j35 J S M K O R, .j35 J S O M O Q,
  .j35 J S Q K M O, .j35 J S Q K M Q, .j35 J S Q K M R, .j35 J S Q K O R, .j35 J S Q M O R, .j35 J S Q M Q R, .j44 J T Q R O S, .j44 J T Q S K M,
  .j44 J T Q S M O, .j44 J T Q S M R, .j44 J T Q S O Q, .j44 J T R S K M, .j44 J T R S M O, .j44 J T R S Q S, .j35 J T K Q R S, .j35 J T M K Q S
]
private def sp71 : List (OrigSpec) := [
  .j35 J T M Q R S, .j35 J T Q K M O, .j35 J T Q K M Q, .j35 J T Q K M R, .j35 J T Q K M S, .j35 J T Q K O S, .j35 J T Q K Q S, .j35 J T Q K R S,
  .j35 J T Q M R S, .j35 J T Q O R S, .j35 J T S K M O, .j35 J T S K M Q, .j35 J T S K O R, .j35 J T S K Q S, .j35 J T S M Q R, .j44 K R O Q M O,
  .j44 K S Q R L O, .j44 K S Q R M O, .j44 K S Q R M Q, .j35 K S M L O R, .j35 K S Q L O R, .j35 K S Q M O R, .j44 K T Q R L O, .j44 K T Q R M O,
  .j44 K T Q R M Q, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S M O, .j44 K T Q S M Q, .j44 K T Q S O Q, .j44 K T Q S O R, .j44 K T R S L O
]
private def sp72 : List (OrigSpec) := [
  .j44 K T R S M O, .j35 K T M L R S, .j35 K T Q L O S, .j35 K T Q L R S, .j35 K T Q M O R, .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S,
  .j35 K T S L O R, .j35 K T S M O R, .j44 L S M Q O R, .j44 L T M O R S, .j44 L T M Q R S, .j44 L T O Q R S, .j44 L T Q S O R, .j44 M T Q R O S,
  .j44 M T Q S O Q, .j44 M T Q S O R, .j35 M T Q O R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.node (.leaf sp7) (.leaf sp8))))) (.node (.node (.node (.leaf sp9) (.leaf sp10)) (.node (.leaf sp11) (.leaf sp12))) (.node (.node (.leaf sp13) (.leaf sp14)) (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17)))))) (.node (.node (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21))) (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.node (.leaf sp25) (.leaf sp26))))) (.node (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30))) (.node (.node (.leaf sp31) (.leaf sp32)) (.node (.leaf sp33) (.node (.leaf sp34) (.leaf sp35))))))) (.node (.node (.node (.node (.node (.leaf sp36) (.leaf sp37)) (.node (.leaf sp38) (.leaf sp39))) (.node (.node (.leaf sp40) (.leaf sp41)) (.node (.leaf sp42) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))) (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.node (.leaf sp52) (.leaf sp53)))))) (.node (.node (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))) (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.node (.leaf sp61) (.leaf sp62))))) (.node (.node (.node (.leaf sp63) (.leaf sp64)) (.node (.leaf sp65) (.node (.leaf sp66) (.leaf sp67)))) (.node (.node (.leaf sp68) (.leaf sp69)) (.node (.leaf sp70) (.node (.leaf sp71) (.leaf sp72)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P O Q S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k E S O,k A A F,k D O G,k E A S,k G L L,k F D L,k A D R,k E K B,k E R T,k G K L,k G L Q,k I E A,k B L S,k E O I,k A S F,k F A M,k I D M,k D K G,k D A K,k G L F,k A I I,k D A J,k I I S,k J E G,k G J T,k D E J,k D J I,k D S K,k J M A,k I I M,k D K S,k E E Q,k F F A,k K F S]), ([N F M Q,P D G I,N E G I,P R S T,P B D F,P A B D,P Q R S,P G I Q,P F J Q,P F J K,P J K M],[k A A L,k I K I,k J Q K,k F F G,k F A F,k K G A,k K G E,k F O G,k K O L,k G R R,k E F O,k I R Q]),
  ([P I R S,P D G I,P A B D,P G I M,P B D F,P F J K,P J K M,N M Q T,P R S T],[k A A L,k K Q B,k K O L,k I L T,k K G G,k F F L]), ([P D G I,P Q R S,P J K M,P F J K,P R S T,P A B D,N E G I,P G I M,P B D F,P G I Q,P F J Q],[k A A A,k A A B,k A A K,k A A L,k B B Q,k G K G,k L B T,k D O G,k B K S,k G K J,k E T L,k F A F,k F G B,k G J O,k L D A,k E F O,k I S R,k I T Q,k G K F,k G Q R,k F A J,k F M K,k K A J]),
  ([P K M Q,P B D G,P A B D,P F J K,P J K M],[k A A A,k A A B,k A A G,k F L R,k E K R,k G M L,k A T B,k D T T,k G G R]), ([P Q R S,P J K M,P F J K,P R S T,P A B D,N G I L,N E G I,P G I M,P B D F,P F J Q,P F I Q],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k G J J,k E E R,k E A S,k E F M,k A T D,k L D B,k D M A,k L D D,k F A F,k F O G,k G K J,k G S A,k J Q I,k G M L,k D T T]),
  ([N K M O,P G I M,P B D F,P A B D,P Q S T,P D E I,P I L O,P R S T,N G I L,N E G I,P F J K,P F J Q,P F I Q],[k A A A,k A A G,k A A L,k A A M,k E T A,k E I D,k L D E,k F A T,k B M B,k I L K,k G G L,k F F J,k D D F,k K A J,k F A J]), ([P K Q T,P B D G,P A B D,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A M,k E K R,k E A S,k A T B,k F M A,k G I B,k G M L,k D T T]),
  ([N I M O,N G I L,P F J Q,P R S T,P F J K,P F G Q,P A B D,P D E I,P B D F,P Q S T,P I L O,N E G I,P F I Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k E F F,k E A F,k F B S,k L D F,k G J K,k E A O,k I F M,k I F T,k E I R,k D M A,k K T Q,k L D G,k G J G,k L B B,k E I T,k J T T,k F M K,k A D E,k G Q Q,k G M M,k I S F,k D O B]), ([P B D G,N A F J,P R S T,P D E I,P I M O,N J Q R,P A B D,P Q R S,P F J K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k G M L,k L D G,k E I A,k E K R,k E O D,k A A F,k D T T,k A T B,k I D B,k F D L,k A E A,k K K J,k B T M,k G G T,k E A R,k L B D,k F D M,k K K M,k K K S,k K A B,k I L J,k F F J]),
  ([P F Q R,N K Q T,N E G I,P R S T,P D G I,N J Q R,P A B D,P Q R S],[k A A B,k A A K,k A A L,k F M K,k G E L,k D O G,k E F A,k G Q R,k I L S,k I T Q,k K O Q,k E F O]), ([N D F Q,N K Q T,P R S T,N E G I,P D G I,N F Q R],[k A A L,k I R Q,k E F A,k E F O,k I L S,k K O Q]),
  ([P I R S,N K Q T,P R S T,P I M O,P F J K,N F Q T,N I K O,N I K S],[k A A A,k A A G,k A A K,k K O M,k B M S,k A A F,k K G I,k G K A,k E A R,k K K M,k L B D,k F D M]), ([N K Q T,P D G I,P I M O,P R S T,N D J O,N E G I,P A B D,P B D F,P Q S T,N D F J,P Q R S],[k A A A,k A A B,k A A G,k A A K,k A A L,k A K B,k E E R,k E T I,k D S K,k A A F,k E F A,k B D D,k I J T,k G K G,k L D K,k J T Q,k J T R,k L D L,k F F K,k F F L,k K D T,k L D M,k E F O,k I R K,k I R L,k I S O,k K G M,k K G O,k K G K,k K L Q,k F A Q,k F D Q,k K A K,k K O R,k I J A,k E F L]),
  ([P D G I,P Q R S,P B D F,P A B D,P I M O,P R S T,N D J O,P Q S T,N D F J,N E G I],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I K D,k L D O,k D S K,k A A F,k E F A,k E A S,k E F G,k F D L,k G E M,k G J T,k K G J,k B O K,k K L D,k F F L,k F D M,k I M A,k K M G,k E F K]), ([P Q R S,P I M O,P A B D,P R S T,P D E I,N G I L,P B D F,N D J O,P Q S T,N D F J,N E G I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k L D Q,k E E R,k D S K,k A A F,k A J O,k E A S,k D M A,k A T D,k B A K,k F D L,k D S T,k B D D,k L D G,k K K J,k B B B,k G K G,k B T M,k G J J,k L D J,k D T R,k A D E,k F L S,k F M K,k E A R,k L B D,k F D M,k K K M,k K K S,k K A B,k B F S,k D T T,k F F Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N F Q R,P O S T,P F J K,P J K R,N E G I,P B D F,P A B D,P I O R,N Q R S],[k A A G,k A A L,k D T E,k K A A,k E F A,k F F L,k E F L,k J T R,k K G K,k K O R]), ([N F G L,P A B D,P B D F,P R S T,P Q S T,N D F J,P E L M,N D F O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L B S,k B K R,k D S K,k E A F,k E I A,k E K R,k E O D,k A T I,k A T J,k F E J,k A A F,k A D L,k A J O,k D O G,k E A S,k B K Q,k B A K,k A J G,k A T B,k F D L,k I D O,k D S T,k B D D,k G J T,k B A Q,k D S D,k A M O,k A M T,k B B B,k A T S,k A O I,k D J Q,k D K A,k D K G,k I D A,k I J S,k E E T,k L D I,k E T O,k G G I,k K K J,k F G F,k E F I,k B T M,k L D R,k G F R,k D A L,k D D L,k E J L,k F A T,k B L T,k E A T,k F D M,k K T Q,k B O O,k F D Q,k L D S,k F F J,k I L J,k I L K,k I L S,k E T R,k E I F,k D M A,k L A F,k F M F,k G I K,k G M L,k I K M]),
  ([P I M O,P D L O,P A B D,P F J Q,N I K O,P M O R,N D F Q,N Q R S,N D G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B L T,k A K G,k B L A,k D T G,k E I A,k G G J,k A A F,k D B T,k D O G,k E A S,k E J L,k F A T,k K T Q,k D S K,k B L G,k A T D,k D M B,k A D Q,k A D R,k F B F,k F D Q,k G J K,k F S O,k I L L,k A S G,k J F I,k D K I,k D K A,k I L J,k I L K,k E T R,k E I F,k L A F,k F M F,k G I K,k G M L,k I K M]), ([N B D G,N Q R S,N E G K,N D F Q,N G K L,N D G I],[k A A G,k A A J,k A A L,k A A M,k D M F,k E G A,k D M A,k A A F,k F E A,k F A T,k K T O,k G G D,k B M D,k E I K,k I M B,k E G B,k J E T,k K T Q,k F B F]),
  ([N Q R S,P G I K,P F J K,N D F Q,P F J Q,P A B D,P D E G,P E L O,P F G K,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k D D L,k E S O,k A A F,k F D J,k F E A,k F E F,k E R J,k F A T,k K T O,k F D M,k G F R,k G I O,k I L Q,k I L G,k B M D,k I L S,k A D T,k L E B,k D O M,k F F R,k L D D,k L E A,k E A M,k G I S,k K T Q,k E I R,k F B F,k I F D,k J E T,k D K A]), ([P B D G,N J Q R,N D J Q,N I J Q,N L M R,P R S T,P A B D,P F J K,P Q R S,N A F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k D O I,k E A I,k E L A,k L D G,k D I R,k G M L,k B A K,k A A F,k E A S,k A D R,k G M M,k A T B,k A K T,k A L D,k D T T,k A T E,k F D L,k A G S,k I O B,k A T S,k J Q I,k A Q O,k G J G,k G K J,k F A F,k B T M,k G G R,k G G T,k E A M,k E A O,k E A R,k G I S,k L B B,k L B D,k F B J,k F D M,k J E T,k K K S,k D K A,k D O B,k I F D,k I S F,k E I T]),
  ([N I M O,N J K M,N L O R,N G J K,P R S T,N B D G,N E G I],[k A A G,k A A K,k E R D,k E F F,k A A F,k I F T,k D M A,k K I B,k B O A,k F B E,k F B L,k G L R]), ([P I M O,N B D G,P B D F,P A B D,P Q R S,P R S T,N D J O,P Q S T,N D F J,N E G I],[k A A G,k A A J,k L D Q,k A A F,k D M B,k F D L,k G G I]),
  ([P O R S,P Q R S,P R S T,N D F M,N B D G,P D E G,P F J K,P J K M,P F G O],[k A A G,k A A J,k A A L,k G J F,k A A F,k D M O,k F D L,k G J K,k F A B,k G K I,k L B R,k I I D,k G J O,k E G S,k F A F,k I K K,k G K J]), ([N E G I,P F Q R,P R S T,P F G O,P B D F,P Q S T,N D F J,P E L O,P F O Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L B S,k B A G,k A A R,k F F J,k D S K,k E A F,k A A F,k D J O,k A J O,k D G Q,k D O G,k E F A,k E A S,k B A K,k A S S,k F D L,k D S T,k A A T,k A T G,k B D D,k B B B,k L E D,k F I M,k F M K,k G J G,k G J J,k G K G,k K G E,k A D E,k A D F,k G Q R,k G Q S,k F F G,k G M M,k G Q M,k I T F,k D O F,k A R F,k A L F,k D K Q,k A I M,k J K B,k J K D,k L E E,k A E K,k D M Q,k L E G,k G T D,k I A T,k A L E,k B L S,k E F F,k B I R,k L E F,k F A M,k D M F,k G J K,k L D E,k L E I,k I M D,k K J E,k D B Q,k F B L,k D B O,k K I F,k E I O,k I G E,k J F R]),
  ([N O R S,N K M O,N A F Q,N G L R,N J Q R,P D G L,P A B D,N D F M,N L O S,N I K O,N L O R],[k A A B,k A A J,k A A K,k D B O,k F A Q,k E S A,k F D I,k D O G,k D R J,k I I I,k I J R,k G Q R,k G R B,k J A D,k G Q D,k I A F]), ([P J K M,N D F M,P D G L,P F J K,P R S T,N A F Q,N G L R,N J Q R,P A B D,N I K O,N L O R,N K Q S,P E G I,N E F Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A F,k D O G,k F D L,k A D R,k G J K,k I G F,k E O I,k F A B,k J E M,k J G L,k E Q A,k K M D,k L E K,k G K I,k L B R,k I I I,k G J O,k E R T,k K K I]),
  ([P Q R S,N I K O,P F J K,P A B D,P R S T,N K Q S,P E G I,P E L O,P E G L,P D G I,P B D F,P E G M,P F J Q,P F Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k G K G,k F M K,k G F D,k K G E,k E T G,k E O D,k A A F,k D G Q,k D O G,k A D E,k F F G,k F D L,k A A T,k A D R,k G Q R,k G M S,k J G O,k G Q S,k I T G,k A S L,k D K Q,k A I M,k J J R,k J K D,k D G L,k L E L,k D R L,k I G A,k B J R,k E R M,k E S A,k G L R]), ([N I M O,P D G I,P F J K,P A B D,P R S T,N K Q S,P E G I,P E L O,P E G L,P B D F,P E G M,P F J Q,P F Q R],[k A A L,k A A M,k F F J,k B L S,k L E M,k F A T,k B M B,k I L S,k I L T,k E O I,k E Q I,k K T Q]),
  ([P M O R,P E G L,P F J K,N D F Q,P D G I,P F J Q,P R S T,P I M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k E O D,k A A F,k D B T,k D O G,k E A S,k K L D,k I L R,k A D R,k I L S,k K K S,k I L L,k E O I,k G K G,k G J K,k K T Q,k J F G,k E R O]), ([P F Q R,P A B D,P R S T,P E L O,P B D F,N D F J,P F G O,P Q S T,P F O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k F F J,k L E J,k D S K,k E O D,k A A F,k D O G,k E A S,k I D A,k F D L,k A D R,k B D D,k G J T,k A D M,k D J Q,k D J R,k I L L,k J E M,k D M A,k L E O,k L E Q,k E R M,k F A B,k J F G,k G J K])
]
private def rs2 : List (List Lit × List Cid) := [
  ([P J K M,P J M O,N F Q R,P F J K],[k A A G,k A A J,k A A L,k B B Q,k A A F,k K A L,k F D L,k F A B,k G J K]), ([N M O R,P I M O,P A B D,P R S T,N D F J,P B D F,P Q S T,N J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k L B S,k B K T,k E O E,k A A F,k D B S,k D O G,k E T K,k E R M,k F B E,k F D L,k F D M,k E T L,k A D Q,k G G I,k D D L,k B S B,k F S O,k B G L,k F G F,k A S G,k D K I,k A I I,k J F G,k J F I,k D J Q,k D K A,k I D A,k L D R]),
  ([P I M O,P A B D,P B D F,P R S T,N F Q R,P F G M,N D F J,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k D S K,k E A F,k E I A,k E K R,k E O D,k A A F,k A D L,k D O G,k B K S,k A J G,k J T Q,k B O B,k F D L,k I B T,k A D R,k B O D,k K K G,k I E A,k B S B,k A S F,k G F J,k D K G,k B L G,k A I I,k L E S,k J F I,k L E T,k D K A,k K A F,k K A I,k K K M,k B D F,k B E B,k K K S,k F J I,k I L J,k F F L,k K G M,k K L Q,k E G M,k E R O,k I E M,k J E O,k D G A]), ([P D E G,N F K M,P A B D,P B D F,P Q S T,P R S T,N J K O,N O R S,P F G L,N F Q R,P E L O,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k D S M,k E K T,k E O F,k A A F,k A J O,k I D S,k I I O,k E A S,k B A K,k A T B,k I D A,k F D M,k D S T,k I E Q,k E G F,k A R A,k B D D,k B B B,k B A B,k K A E,k A T S,k K A F,k L F A,k F B L,k B O A,k J F T,k J L S,k D K A,k L D I]),
  ([P M O R,N J K M,P E L O,P B D F,P A B D,N F Q R,P R S T,P Q S T,P F G L,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k D S L,k E O E,k E T A,k E T D,k E S M,k A A F,k A D L,k A J O,k E A S,k J T Q,k G L R,k K A M,k B T R,k I D K,k I D R,k I F K,k B E M,k K A K,k E E G,k A O K,k L F B,k B A A,k D K I,k D J O,k D J Q,k L F A,k A G F,k A I I,k J E I,k J E Q,k J G A,k E O T,k E Q I,k E S A,k J E S,k J I K,k J I R,k D K A,k A G O,k I I Q,k A G M,k A R S,k F F L,k K G J,k K G M,k L B A,k K L O,k E S D]), ([N J K M,P A B D,P B D F,P E L O,N F Q R,P R S T,P Q S T,P F G L,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k L F D,k B K T,k A A F,k D O G,k L E T,k E T K,k F B E,k F D L,k A D Q,k E I Q,k F S O,k I F M,k A S G,k D K A,k D K I,k J F I,k A I I]),
  ([P O R S,P G I L,P R S T,P F G L,P F J K,P J K M,N E G L,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k D D L,k E S O,k A A F,k G L M,k F D L,k E G G,k G J K,k F A B,k G K I,k L B R,k J M K,k G J O,k F B K,k F A F,k J Q J,k G K J]), ([P D E G,P E I L,N F Q R,P E L O,P F G L,P F J K,N I K O,P R S T,P J K M,N O Q S],[k A A B,k A A G,k A A I,k A A K,k I D S,k I D T,k A Q B,k A D O,k J T S,k L F F,k D O A,k F A Q,k K A K,k I I O,k I J B,k A R A,k F B L,k K A E]),
  ([N J K O,N G I L,P B D F,P A B D,P E L O,N F Q R,N J M R,P R S T,N J M O,P E I L],[k A A A,k A A B,k A A I,k A A K,k A A L,k A D L,k D O G,k I I S,k B K S,k I I M,k A D Q,k A D R,k A O M,k G S Q,k I I R,k A S F,k A S J,k D K G,k D K M,k A I I,k J G B,k E Q A,k E Q B,k J I R,k J J M,k K B J,k A G O,k A I K,k A G M,k F G B,k G R R,k E T L,k F O G]), ([P E I L,N I K O,P R S T,P F J K,N F Q R,P B D F,P A B D,P E L O,P F G L,P J K M,N O Q S],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A R,k B B Q,k K A J,k L E S,k F A O,k L F G,k E S R,k A D K,k D O G,k B K S,k F A J,k D J O,k A B A,k A D R,k E T K,k G K F,k I E A,k A S F,k D K G,k A I I,k J E M,k L F I,k J Q L,k K A K,k B T I,k F A Q,k E Q A,k G K I,k L B R,k J F Q,k F L D]),
  ([P O R S,N G I L,N D F J,P A B D,N I M O,P B D F,P Q S T,P D E I,P R S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L B S,k B K R,k D S K,k E K R,k E O D,k E S O,k F B S,k A J O,k I D T,k B L S,k E A S,k D D L,k B K Q,k B A K,k A T B,k G L M,k G J K,k D S T,k F A M,k B D D,k A R I,k E I J,k F A B,k B B B,k A T S,k D K G,k L B R,k L D I,k A I I,k G J O,k I D A,k F A F,k K K I,k D J Q,k G K J,k E R T,k J Q L,k J G A]), ([N G I L,N D F J,P R S T,P A B D,N I M O,P B D F,P Q S T,P D E I,P E L O,N F Q R,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L F K,k B K R,k D S K,k E K R,k E O D,k A J O,k I D T,k B K S,k B L S,k E A S,k B K Q,k B A K,k B B Q,k K A J,k A T B,k D S T,k F A Q,k B D D,k A R I,k F A J,k B B B,k K A K,k A T S,k D K G,k G K F,k I I Q,k A I I,k A R S,k K K O,k L D I,k E S A,k I D A,k J G A,k D J Q]),
  ([P A B D,P E L O,P R S T,P B D F,P Q S T,P F O Q,P F L O,P F J T],[k A A B,k A A G,k A A I,k A A L,k L B S,k F F I,k F F A,k A A F,k D S K,k A S S,k B F E,k L D T,k B A A,k B A D,k L E R,k L F A,k L F E,k B L S,k L F J,k D K A,k L F L,k A Q A,k J T S,k L F F,k E I O,k J J F,k D B O,k D B Q]), ([P Q R S,P E G J,P D E G,P G I L,P I L R,P A D F,P F Q R,P F J Q,P R S T],[k F J Q,k G K G,k I L F,k K J E]),
  ([P G I L,N E I L,P D E G,P R S T,P J K O,P B D F,P J K M,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k A Q A,k E K R,k E S S,k A T J,k J L I,k A A F,k D G Q,k E A S,k A T B,k F O M,k L F F,k E G F,k E I I,k F D L,k B D D,k A B J,k B G L,k G G B,k G J K,k B M A,k F A M,k F A Q,k G G T,k B R I,k K A K,k E F R,k G K A,k B T K,k E I O,k L F O,k F A T,k F D R,k B M B,k G G K]), ([P F J K,N Q R T,N M Q R,N I K O,P J K O,N F Q S,P J K M],[k A A J,k A A L,k K E J,k F E G,k F A S,k G J K,k L B M,k F A D])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N J Q R,N Q R T,N M Q R,N I K O,P J K O,N Q R S,P J K M,P M O R],[k A A L,k K R G,k K R D,k F A S,k F A D,k L B M]), ([N Q R S,N I M O,P B D F,P M O R,P Q S T,P F Q R,P E L O,P D E L],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k I I L,k A A F,k F E A,k D G Q,k I I S,k B L S,k F A T,k A S S,k I L Q,k I O G,k B M B,k I F O,k F Q K,k F Q L,k F K I,k G E O,k D D F,k F A J,k D A A,k L F R,k L F S,k D S K,k F Q B,k J O B,k J O E,k E O I,k E Q I,k K R O]),
  ([N F J K,P Q R S,P R S T,N I Q R,P B D F,P B D K,N B F Q,P D E G,P E L O,P D E L,P F K O,P K O R,P F K M,N A F Q],[k A A B,k A A G,k A A J,k A A L,k B B M,k D I Q,k D Q T,k A A F,k D A I,k B B L,k A D E,k F D L,k I A S,k J S E,k J Q B,k D F O,k K S O,k I J O,k F I J,k I A O,k J M Q,k F A F,k G L J]), ([N I M O,P F Q R,P R S T,P E L O,P D E L,P B D F,P D E G,P B D K,P Q S T,N O R S],[k A A G,k A A J,k A A K,k A A L,k A A M,k I I L,k F B T,k A A F,k F B S,k I I S,k B L S,k B E T,k A L G,k L F T,k A S S,k F A M,k F A Q,k B F A,k F M K,k F Q J,k F T J,k I F O,k A K L,k A J I,k I E S,k I G T,k B B B,k G J J,k L G A,k G J K,k J Q L,k I J O,k G K J,k I A O,k F A F]),
  ([N K M O,P I M O],[k A A L,k B L T,k B M A]), ([P F Q R,N O R S,P D E L,P R S T,P E L O,P D E G,P B D K,P Q S T,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k L G B,k E O D,k A A F,k L G D,k F O I,k A S S,k F D L,k F D M,k I E L,k I F G,k I F O,k K L D,k K T M,k G J K,k K R D,k A L J,k D S K,k F Q B,k J O L,k J O R,k I E O,k A E D,k A J K,k F O L,k F Q R,k F Q J,k F Q K,k E L G,k K T Q,k L A F,k E S J]),
  ([P K M O,N F Q R,P B D F,P R S T,N A B D,P E L O,P F J T,P M O R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k B T S,k K A M,k A A F,k D E E,k D E F,k D E J,k D B T,k B T R,k A S S,k I D S,k I D T,k I I S,k I E S,k I F G,k I F O,k K A K,k A J O,k F T K,k G K S,k K R D,k B D I,k E D S,k D F R,k G T A,k F Q B,k J L G,k B E J,k A S T,k B F L,k G D E,k F J A,k E G K,k E I O,k I B B,k B F D,k J S Q,k J S R,k J T A,k I S B,k A J B,k A J J,k D E S,k D E T,k G S L,k F Q T,k E O R]), ([P J Q R,P G I Q,P R S T,P B D F,P D F J,P B D K,P D K M,P G I K],[k A A G,k A A L,k A A M,k F Q B,k J O B,k F A T,k F T R,k K S O,k I B G,k F O T,k F A F,k J M L,k G L J]),
  ([N F J Q,N E G I,N O R S,P B D F,P D F J,P Q S T,P F G O,N J Q R,P F J T],[k A A G,k J R Q,k J R M,k B K O,k E G T,k A Q K,k E F O,k B K M,k A Q G,k B Q F,k J K M]), ([N O R S,P E L O,P B D F,P Q S T,P F J T,P R S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L B S,k E O D,k A A F,k A D K,k A D L,k D E E,k D E F,k D E J,k A L L,k B K S,k F O I,k A S S,k F D M,k F R O,k I D T,k I I S,k A L K,k I G Q,k I F O,k D F A,k L F Q,k L G E,k L G F,k B M A,k E O I,k F A D,k I J O,k F A Q,k I D L,k J T R,k A F B,k B R I,k K A K,k D I D,k B M Q,k D S K,k E D S,k A B Q,k E F M,k J L B,k L G G,k K F A,k L G I,k A K G,k F K S,k G Q O,k I R G,k F Q L,k K T D,k F R L,k K D T,k E T L,k B M S,k F K M,k E F O,k J R E,k K T E,k F A J,k I B R,k F J E,k K R G,k K R J,k B M O,k J M B,k E F L]),
  ([P D F J,P F J Q,P E L M,N K O R,N A B D,P O R S,N E F O,P Q R S,P B D F,P R S T,P F J T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k F Q E,k I B O,k E T F,k E O D,k E S R,k A A F,k D E E,k D E F,k D E J,k J E E,k K T F,k F T T,k F O O,k F O I,k F D L,k I D S,k I D T,k I F G,k I F O,k B R Q,k F A F,k E D S,k L A S,k B T M,k K S R,k A O F,k E G K,k E I O,k L B R,k J R I,k J R J,k J R K,k F A B,k A J D,k F T K,k K S Q,k A J B,k A J J,k D E S,k D E T,k F Q R,k E O O,k G S L,k D T S,k I F B,k K O T,k G G I]), ([P F J K,P E L O,P R S T,P D E L,P B D K,P O R S],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A F,k A J Q,k D G Q,k I I S,k A S S,k F D L,k A J R,k I F O,k A B J,k G J K,k B M A,k F A B,k F A M,k G K I,k L B R,k J Q L,k I I F,k F J O]),
  ([N K M O,N F J Q,P R S T,P B D F,P B D K,P E L O,P D E L,P D E G,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k I J O,k L G L,k E O D,k A D K,k I I S,k B K S,k B M A,k E O I,k F A B,k D S K,k E D S,k J L I,k F R O,k G L G,k I D L,k G L I,k B M M,k D I D,k B M L,k B M Q,k A B Q,k E F K,k E F M,k J M B,k L G G,k F K Q,k J R M,k K O B,k E F O]), ([N I K O,N O Q T,P R S T,N F J Q,N G I R,P D E G,N K O R],[k A A G,k A A K,k B M M,k E O O,k B M L,k I D L,k E F K,k E F O,k J O F,k K Q I]),
  ([P E L O,N E F O,P R S T,P B D F,P F J T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A O M,k L B S,k E O D,k A A F,k E E Q,k A L L,k F O I,k A S S,k F D L,k L F M,k A L K,k D E E,k D E J,k L G J,k D F A,k I E L,k I F G,k I F O,k I I S,k D D L,k L G L,k A E Q,k G L G,k D S K,k L G K,k J O L,k L G M,k B J K,k G K Q,k J Q B,k E R G,k I E S,k F Q G,k J S M,k L G O,k B B A,k F Q R,k I A G,k A E B]), ([N F J Q,P I K O,N E L O,P R S T,P B D F,P F J T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k B E L,k B K R,k E K R,k E O D,k E S O,k E S Q,k A A F,k D K K,k E K B,k D G Q,k B L S,k B M A,k E A S,k B K Q,k F O I,k G F O,k B T G,k B D D,k G F R,k J O M,k D S K,k E D S,k E E T,k D Q M,k D S B,k F F A,k J L E,k A E B,k F O K,k D E E,k L A B,k F Q R,k I D S,k I F G,k E G F,k E J O,k E J Q,k J L K,k G K M,k K K S,k K T Q,k D R T,k E K E,k F K G,k K R A,k I M O,k K I T])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F J K,P I K O,P F J T,N E K O,P B D F,P F J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k B K R,k D S K,k E D S,k E O D,k E J K,k B K Q,k F E R,k F Q E,k J L D,k G F R,k D E E,k K O D,k E E T,k G B E]), ([P I K O,N E L O,P R S T,P Q S T,P F J T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L G R,k B K R,k E K R,k E O D,k E S O,k E S Q,k A A F,k D K K,k E K B,k B L S,k B M A,k E A S,k B K Q,k A S M,k F D L,k B T G,k L G S,k G F R,k B A I,k F O Q,k G J K,k D T J,k E E T,k E O K,k I F O,k I D A,k E J O,k A I B,k D E E,k B T R,k L E Q,k K A G,k F F J]),
  ([P F Q R,N D I L,P A B D,P L O R,P F J Q,P D E I,P Q R S,P R S T,P B D F],[k A A A,k A A B,k F M K,k G E L,k G K G,k E A F,k E I A,k A D E,k I L J,k G M M,k K K R,k D M T]), ([N I J Q,P K M R,P A B D,P F J K,P R S T,N D I L,N E L M,P L O R,N J Q R,P I L M],[k A A K,k A A M,k E A I,k K K R,k K K Q,k E A S,k D M T,k E J T,k G M M,k L B B,k F M A]),
  ([P K M O,N G L O,P R S T,P F J K,P B D F,P A B D,P I L M,N E L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B A K,k E A F,k E I A,k E O D,k A A F,k D K K,k E A S,k A T E,k F D L,k B D D,k G J K,k E A O,k I F O,k I G B,k E J O,k E J Q,k A I F,k G L R,k K T Q,k E K E,k G K G,k L I A,k L I B,k J T Q,k B F T,k B L B,k F F S,k I L J,k B G I,k D M T,k F F L,k K K L,k K G F,k B D F,k L B A,k K G M,k E K G,k K L O]), ([P I J Q,N G I L,N E L O,P R S T,P M O R,P F J K,P J K M,P B D F,P A B D,P G I K,P D G I],[k A A A,k A A B,k A A K,k A A L,k B B Q,k B F Q,k B L B,k I D F,k E S R,k D O G,k B K S,k I L R,k B M D,k G E M,k F F S,k B L K,k F F J,k G J O,k L A S,k F G B,k K A J,k L B R,k E Q F,k F A J,k E K E,k G K F,k K K T,k I S T,k D M T]),
  ([P D F Q,P D I L,N J M R,P A B D,N G I L,P R S T,P Q R S,P J K M,P F J K,P B D F],[k A A A,k A A B,k A A K,k A A L,k F F L,k G R R,k E S R,k D O G,k B K S,k K G G,k F O G,k L A Q,k E T L,k E Q F,k F G B,k I S T]), ([N I L O,N F Q R,P B D F,P A B D,P J K M,P F J K,N G I L,P R S T,N B D I],[k A A A,k A A B,k A A G,k A A L,k A A M,k B B Q,k K A J,k E Q B,k D M T,k E S O,k E S R,k A A F,k F A J,k K T O,k B T J,k E O T,k G K F,k E Q E,k L I F,k I M G,k I R S,k E Q F,k L A Q,k L B J,k K G A,k G J O,k F F G,k F A F,k I K L,k G K J]),
  ([N F Q R,N B D I,P A B D,P B D F,P Q S T,N I M O,P R S T,P J K M,N E L O,P F J K,N G I L],[k A A I,k A A L,k F E M,k K A J,k L I G,k A R R,k K K T,k D K D,k E K E,k L F K]), ([N B D I,P J K M,P F J K,P R S T,N I J Q,P D G L,P A B D,N I K O,P E G I,P B D F,P G I K,P D G I,P Q S T,N I M O,N E L O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A R,k E S R,k A A F,k A D K,k D O G,k I E F,k E A S,k B T J,k A B A,k E O T,k L I I,k B D D,k G J T,k E Q E,k F F J,k I L S,k F A T,k F L E,k F M K,k G K G,k K G E,k G Q R,k F F G,k I T T,k L E L,k K K R,k D M T,k I K L,k I M G,k J A B,k G K J,k E Q F,k F A F,k L B J,k G J O]),
  ([N D E G,P F J K,P R S T,N I K O,P B D F,P Q S T,N E L O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k E A F,k E S O,k A A F,k D E E,k D J O,k D J S,k D K K,k E A S,k A S M,k A Q T,k A I A,k D K J,k A I I,k J E M,k A K R,k E O T,k L I D,k B L T,k E A J,k E A M,k E O I,k F A B,k L I E,k L I J,k F F T,k G M M,k F A T,k F L R,k G S A,k F A F,k F O G]), ([P M Q R,P Q R S,P J K M,P F J K,N E G L,P B D F,P A B D,P R S T,P L O Q,P F G L],[k A A A,k A A B,k A A G,k A A K,k A A M,k F O G,k G K J,k E O D,k E S Q,k E S R,k D O G,k D A A,k E A S,k J Q J,k J Q E,k G L O,k G R S,k B T F,k B D D,k G S A,k E G J,k G K G,k L E E,k D M I,k I K J,k I T T,k F F G,k E G K,k K G A,k L A Q]),
  ([P D G L,P G L R,P J K M,P Q R S,P R S T,P A B D,N D J M,P F J K],[k A A B,k A A K,k A A L,k A A M,k I S S,k B B Q,k D O G,k E A S,k G K F,k B D D,k F A J,k G K G,k K A J,k I T T,k F M K,k G Q R]), ([P G L O,P E G J,P D E G,P B D F,P A B D,N J Q R,P L O R,P F G L],[k K J J,k K A E,k I L F,k F F J]),
  ([P Q R S,P J K M,P A B D,P B D F,P F J K,P R S T,P D E G,N E L O,N O Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k F E M,k E K D,k B A K,k E K R,k E O D,k E S R,k A A F,k A J Q,k D O G,k I D S,k B K S,k E A S,k A T B,k I D A,k F D L,k D S T,k E G F,k B D D,k G J K,k B B B,k G K G,k L G D,k E F F,k L D E,k A T J,k L F F,k L I L,k E K E,k E T L,k F A F,k F G B,k G G R,k G J O,k L D D,k E F R,k L I O,k D M I,k L I M,k E G K,k L A Q,k L B J,k K G G,k I M E,k F F L]), ([P J K M,P A B D,P B D F,P D E G,P F J K,P Q S T,P R S T,N E L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B B Q,k L B S,k B A K,k E K R,k E S O,k A A F,k E K B,k L I Q,k A T E,k B A M,k F D L,k E R J,k F A T,k G I O,k G J K,k B M B,k B M D,k G J I,k L D D,k D D F,k D M F,k F A J,k K A J,k F F J,k I L G,k I M B,k E G B])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N B D G,P A B D,P B D F,P D E G,N J Q R,P L O R,N J K M,P R S T,N D J O,P Q S T,N D F J,P Q R S,N G K L],[k A A A,k A A B,k A A G,k A A K,k D M F,k E O E,k A A F,k I D S,k A L A,k I D A,k E G F,k E F R,k L E G,k I G A,k E F F,k D M I,k I F T,k L I O,k D M A,k A T J]), ([N F I L,P A B D,P L O R,P F J Q,P Q R S,P R S T,P B D F,P G J K,P L M R,N D F L,N E F I],[k A A A,k A A G,k A A I,k A J J,k A O A,k E D G,k E D D,k A M T,k K K K,k A T B,k D K A,k K A B,k L I A]),
  ([P A B D,P F J K,P B D F,P R S T,P D E G,P Q S T,N E L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k F E M,k L I R,k B A K,k B K R,k E K R,k E S O,k E S Q,k A A F,k A D L,k D K K,k E K B,k A J Q,k A L L,k D O G,k I D S,k E A S,k E A M,k E A O,k A T E,k A T B,k E T J,k I B T,k I F O,k B T G,k D S T,k A J S,k E G F,k B D D,k D A A,k G I O,k E J O,k E J Q,k B R F,k A T T,k E J S,k G L R,k K T Q,k F G F,k G I E,k E K E,k G J G,k G K G,k L I S,k L D G,k L B B,k E J T,k K J I,k F F Q,k D T T,k L I T,k A T I,k K A D,k F M K,k G Q Q,k G R D,k I S G,k G O L,k D O K]), ([N J K M,P L O R,P Q R S,P R S T,P F J K,P B E I,N E L O,N E G I,P I L M],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k E I B,k E T A,k E T B,k A A F,k D K K,k I G B,k E F A,k E A S,k G L S,k I F O,k A I G,k B D D,k D I L,k E J Q,k E J S,k G K G,k A D B,k G G B,k E F D,k K K L,k K K R,k K L B,k G K A,k G R A,k G F T,k F M K,k L B A,k J T R,k E K G,k K M I]),
  ([N F Q R,P J K M,P F J K,P R S T,N E I L,P Q R S,N E G I,P L O R],[k A A A,k A A B,k A A G,k A A L,k K A J,k E S Q,k A A F,k K K T,k G L O,k E I I,k E F D,k E I M,k G G B,k J T S,k J Q F,k E I O,k G K J,k L B J,k F A F,k G J O]), ([P L O R,P B D G,P Q R S,P R S T,P F J K,P D E G,P D E I,P B D F,P B E I,N E L O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k B A K,k E I A,k E K R,k E O D,k E S Q,k A A F,k A J Q,k D G Q,k I D T,k E A S,k A T B,k G L O,k A J R,k D S T,k E I I,k B D D,k E I M,k A B J,k I D A,k B B B,k G K G,k L J B,k G J J,k L J D,k E F M,k F J Q,k F T J,k I L J,k I A K,k K K R,k D T L,k G G B,k J Q F,k G K J,k F A F,k G G R,k G J O,k E F R,k L B J,k L F O,k E I O]),
  ([P J K M,P O R S,P R S T,P K M Q,P F J K],[k A A G,k A A J,k A A L,k G J O,k A A F,k L B R,k F D L,k F A B,k G J K]), ([N L O R,P F J K,P R S T,N E L O,N E I L],[k A A G,k A A J,k A A K,k A A L,k D R R,k E K E,k E I J,k A A F,k E K B,k K K I,k L J F,k E A M,k I F O,k G L R,k E J O]),
  ([N J K M,P L O R,P R S T,P F J K,P B E I,N E L O,N E G I,P I L M],[k A A A,k A A G,k A A I,k A A K,k A A M,k L J B,k E T A,k A A F,k D K K,k K T Q,k I F O,k E J Q]), ([N Q R S,P F J K,P J K M,P A D F,P L O R,P G I M,N E L O,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E S O,k F E F,k I D T,k F A T,k K T O,k G J K,k B M B,k E I K,k E K G,k E I D,k F A D,k G G K,k K K T,k I L K,k L B M,k K A J,k F J R]),
  ([P F J K,N E L O,P R S T,P B D F,P Q S T,N I K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L I K,k E I A,k E O D,k A A F,k A J Q,k D G Q,k E A S,k L J A,k F D L,k A J R,k B D D,k A A O,k D E F,k A B J,k I D A,k D F J,k I D T,k A F G,k E I I,k L J G,k L J I,k G J K,k B L T,k E F F,k L J J,k G K G,k L J D,k L J E,k F J Q,k D E R,k I L J,k I E F,k K K R,k E F D]), ([N K M O,N D F Q,P L O R,P D E G,P D E I,N G I L],[k A A K,k A A L,k A A M,k E I D,k E O I,k I L K,k I D L,k K L B,k E F D]),
  ([P F Q R,P Q R S,P R S T,N A B D,P D E L,P J K M,P L O R,N G I L,P D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k F M K,k F T J,k G E L,k B K R,k E O D,k E S R,k A A F,k A A O,k D E E,k D E F,k D B M,k B E T,k I A J,k B F R,k B K Q,k B T I,k E O T,k F D L,k I D S,k L J L,k I L Q,k B F A,k B I R,k E G F,k B T Q,k J Q B,k D F J,k A F K,k A K L,k G L E,k G T T,k I E T,k E J T,k D E S,k K J L,k K L A,k I A L,k J O B,k D G K,k D T J,k F K A,k G Q T,k K R A,k K I S]), ([P I K Q,P B D G,P R S T,P G L M,N M R S,P Q R S,N B J Q,P D E L,P B D I,N F J Q],[k A A A,k A A B,k A A G,k A A L,k I B F,k E O D,k J O B,k I F G,k D T K,k E J T,k F Q O,k I B D,k K R A,k K I S]),
  ([N I K Q,P L O R,P D E G,N G I L],[k A A K,k A A M,k E O R,k K L B,k I D L,k E F D]), ([P K M O,P Q R S,N A B D,P D E L,P L O R,P I K Q,P R S T,P Q R T,P B D F,P D F J,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k F O M,k B K R,k E O D,k E S O,k E S R,k A A F,k A A O,k D E E,k D E F,k D G Q,k B M B,k D I Q,k J L I,k B K Q,k F O I,k G L M,k B T I,k I D S,k E O T,k L J M,k F D M,k B T Q,k D F E,k E G F,k K A M,k K R D,k G L E,k F K F,k F M E,k F T R,k I M T,k J O B,k E I T,k E E T,k B O E,k F S E,k I B L,k K Q O,k K R A,k E G K,k K I S,k K I T,k E J T,k D R T,k I E S,k J S R,k I B B])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P Q R S,P L O R,P J K M,P L O T,P E F J,P B D F,P D F J,N G I L,P R S T,N A B D,P D E L],[k A A B,k A A G,k A A I,k A A K,k A A L,k D E A,k L J M,k A A O,k D E E,k I D S,k L J Q,k D F E,k L J R,k E O I,k L G D,k F S F,k J O B,k E F D,k E F F,k F Q E,k K K T,k J T T,k K S S,k K Q D]), ([N K M O,P I L O,P L O T,P J K M,P K M R,P B D F,P D F J,P D E G,P L O R,P D E I,N G I L],[k A A A,k A A B,k A A G,k A A L,k A A M,k L G D,k L J L,k L J Q,k E S O,k E O I,k L A B,k G B I,k J O B,k F Q K,k E F F,k F Q E,k J T T,k K S S,k K Q D]),
  ([P L O R,P J K M,P D E L,P L O T,P B D F,P D F J,N G I L,P E F J,P R S T,N A B D,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L J S,k L B S,k E S O,k A A F,k D E E,k D E F,k D G Q,k F A T,k D D L,k K T O,k L A B,k B M D,k F D M,k D B R,k E Q B,k G L B,k K K T,k F D R,k L J T,k G K T,k K R D,k E J Q,k F K G,k I O F]), ([P K M O,P I K Q,N I K O,P B D F,P D F J,P O R S,P R S T,P J K M,P M O T],[k A A G,k B Q O,k K S Q,k G L G,k F Q E,k E O O,k J O B]),
  ([P I K Q,P K M T,P D E I,P O R S,P R S T,N I K O,P B D F,P D F J,P J K M,P M O T],[k A A L,k L K B,k E I D,k F A B,k G B R,k L B R,k D A E]), ([P J K M,P L O T,P B D F,P R S T,N I K O,P M O T,P Q S T,N E L O,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L J K,k B L A,k E S R,k A D L,k D E E,k D E F,k D E J,k E K B,k D S K,k E D S,k J L I,k B T J,k I D R,k I D T,k L K A,k E Q E,k D I M,k E I J,k E K E,k B O G,k A B T,k K K I,k K O J,k G L D,k L K D,k B L B,k B M R,k E O R,k K O E,k I D L,k F K S,k J O F,k E F K,k B M L,k K M O,k G L G,k J O E,k B Q L,k E F F,k B L G]),
  ([P G I K,N E L O,P J K R,P R S T,P K M O,P M O S,P B D F,P D F J,P A F J,N G I L,P I K Q,P D E G],[k A A G,k A A M,k G B I,k G F T,k J O B,k K T Q,k E F D,k L B A,k A D E,k F Q E,k E K G,k F M K,k K T D,k J T R,k K M I]), ([N E L O,P F J T,P B D F,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k L G T,k B K R,k E O D,k A A F,k A D K,k D K K,k E A S,k L J K,k B K Q,k F O I,k A S R,k F R O,k D I Q,k D S K,k E D S,k J L I,k F F A,k A M I,k J L E,k J L F,k D E E,k L K E,k G B J,k I D S,k E A M,k I F O,k E G F,k D I L,k E J O,k E J Q,k I G A,k J L M,k A D A,k G L R,k K T Q,k D E S,k D R T,k E K E,k K J B,k L J Q,k L K F,k B G G,k D T J,k E E T,k B G T,k F Q M,k F Q O,k G M K,k K K R,k K R A,k F I T,k K I T,k I B D]),
  ([P D F J,N G I K,P B D F,P K O Q,P R S T,P K M O,P Q S T,P F J T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k F F A,k L K G,k B K R,k A A F,k A L L,k J E E,k B G F,k E O K,k E A S,k A A O,k D E F,k D E J,k L G J,k B K Q,k A S S,k A L K,k F O R,k B R F,k I D T,k I I S,k I F G,k I F O,k D F A,k E D S,k F Q A,k D F G,k G L G,k G L E,k A E Q,k E O O,k E Q M,k F I Q,k F Q R,k F S I,k A E B,k A E D,k D I I,k A B D,k D Q M,k I E O,k A B R,k J O M,k J R L,k F K S,k K T F]), ([N G I K,P K M O,P K O Q,P R S T,P B D F,P Q S T,P F J T],[k A A A,k A A B,k A A I,k A A K,k A A L,k L K G,k L K I,k E O D,k A D L,k E F A,k L G Q,k D S K,k I D R,k I D A,k I I M,k A O O,k D E E,k J Q O,k L F M]),
  ([P K M O,P I K Q,P B D F,P R S T,P Q S T,P F J T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L K G,k A A F,k A D L,k A L L,k B M D,k E A S,k L G Q,k A S S,k F D L,k A L K,k B Q R,k A G L,k B T M,k B S B,k A G K,k L K J,k A T G,k G F R,k J O B,k J Q M,k A T F,k F F I,k F O L,k D E E,k D E J,k D F A,k L G J,k G B I,k I E O,k I F O,k L G L,k D S K,k F Q A,k F Q E,k L K B,k K T F,k J R I,k J R L,k E F O,k E F I,k K O T,k G G I]), ([P I K Q,P F J T,P B D F,P Q S T,P R S T],[k A A B,k A A G,k A A I,k A A K,k A A L,k L K G,k L K K,k A D K,k A D L,k B M B,k L G Q,k E L B,k E O I,k F A B,k L G D,k I D R,k F R Q,k J Q M,k A O O,k A O E,k L F M,k A S D,k D E F,k L G J,k G B S,k L B R]),
  ([N A B D,N K M O,P B D F,P R S T,P Q S T,P F J T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L B S,k L K G,k L K L,k E T A,k E O D,k A D K,k D E E,k D E F,k D E J,k A L L,k E O I,k F A B,k L G J,k L G Q,k F A T,k F R O,k I D T,k I I S,k I J O,k A L K,k I D L,k F T S,k L B R,k A M Q,k L F Q,k D F A,k D I D,k F R F,k L G L,k L G M,k G Q L,k F A F,k D S K,k F J D,k I B O]), ([N K M O,P F J T,P B D F,P R S T,P Q S T],[k A A B,k A A I,k A A J,k A A K,k A A L,k L K G,k L K M,k A D L,k B M A,k L G Q,k F F A,k I D R,k F A M,k I I M,k D S K,k A O O,k J Q O,k L F M]),
  ([P A B D,P J K O,P K O Q,P B D F,P F J T,P D F O],[k A A B,k F F A,k F F I,k D S K,k J Q O]), ([N F J Q,N I K O,P R S T,N K O R,P D E G,N O Q T,N J Q R],[k A A G,k L G O,k J R M])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P F J T,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L B S,k L K G,k L K L,k L K O,k A A F,k A D L,k A L L,k E A S,k L G Q,k B L B,k E O R,k F A T,k A S S,k F D L,k A L K,k A G L,k I I M,k B T O,k A G K,k B Q R,k B T M,k B S B,k B M K,k L K Q,k D E E,k D E F,k D E J,k D F A,k L G J,k I D L,k I D T,k I F O,k G L G,k L G L,k F M Q,k G K Q,k L F Q,k D S K,k E D S,k G O K,k D I D,k F Q A,k J L B,k A B O,k K E T,k G R L,k F O E,k L K R,k F K S,k K O F,k K T F,k E F O,k J R I]), ([P O R S,N I K O,P R S T,P D E L,P B D F,P D E G,N F J O,N J Q T,P K M O],[k A A A,k A A G,k A A J,k A A K,k A A L,k K T F,k G L R,k A A F,k B K S,k J R I,k E J O,k F D L,k E T K,k I F O,k B Q L,k F T K,k K S Q,k G L G,k E L F,k E O O,k G S K,k I D L,k I E O,k E F O,k J R L,k K O T,k E F I,k G G I]),
  ([N O R S,P K M O,P R S T,N J Q R,P B D F,P D F Q,N A B D,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k B K R,k D I Q,k D S K,k E D S,k E K R,k E O D,k J L I,k A A F,k D E E,k D E F,k D E J,k E A S,k B K Q,k A T B,k F O I,k F D M,k I D S,k I D T,k A M J,k K R D,k E G F,k G B J,k I F O,k I G A,k J L M,k A S S,k E J Q,k D E S,k D G E,k D R T,k A R Q,k E K E,k K T Q,k E J D,k K J B,k L J Q,k F J Q,k L K F,k K A A,k D T J,k B G T,k F Q M,k K K R]), ([P K M O,N J Q R,N A B D,P R S T,N J Q T,P B D F,P D F Q,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k L L A,k D S K,k A A F,k D E E,k D E F,k D E J,k B K S,k G L R,k K T F,k F D L,k I D T,k D B S,k E J O,k B T O,k E T L,k I F G,k I F O,k B T M,k B S B,k F T K,k K S Q,k F Q A,k G T A,k L B I,k L K T,k E I O,k F Q R,k J R K,k D E T,k A J J]),
  ([P O R S,P J K M,N J Q T,P B M Q,P R S T,P M O R,N O Q S],[k A A L,k L B R,k D D L,k K S R,k F T T,k F A F]), ([N K M Q,P A M Q,P R S T],[k A A L,k A A M,k B M D,k F A F,k F A T,k F O G]),
  ([P E L O,N B Q R,N E G I,N J Q T,P R S T,N I K S,N F J M,P B D K,P J O R,N K M O,P D E L],[k A A G,k A A K,k A A L,k I J O,k I I S,k I B R,k B R G,k F A J,k K T D,k K T E,k B M S,k J R E,k E F O]), ([P Q R S,P I L O,N E G I,N J Q T,P R S T,N O R S,N E I L,N I K S,N F J M,P B D K,P J O R,N K M O,P D E L,P A B Q,N F J T],[k A A A,k A A G,k A A L,k E F B,k L G D,k F J E,k K F T,k E T A,k E F F,k L L F,k J T R,k J T T,k A R Q,k E K E,k E J D,k K K L,k K K T,k K A A,k K T D,k K S S,k E F L,k K M I,k K Q E,k E K G]),
  ([N F J K,P F J Q,P R S T,P Q S T,N A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k B D E,k L B S,k L K S,k D S K,k E D S,k E O D,k J L I,k A D K,k A D L,k D E E,k D E F,k D E J,k A L L,k D G Q,k B E I,k B E K,k A K G,k F Q B,k I B O,k F R O,k I M J,k I R G,k I D T,k A L K,k B F M,k L L B,k A B L,k D F A,k K D S,k B M A,k E A M,k E O I,k F A B,k F A D,k L G D,k A B M,k B L A,k I D L,k K D T,k L L D,k L L E,k D I D,k E F D,k E F F,k E T Q,k B Q R,k G L D,k A B Q,k B L E,k F O S,k G Q O,k L L G,k D D F,k K R I,k K R J,k F A J,k J M B,k K S S,k E F L,k B L L,k B M O,k K R G,k I I S,k E K G,k K Q E,k K S B,k J T T,k B F K]), ([N K M O,N O R S,P R S T,P F J K,P D E L,P B D F,P D E G,P B D K,P Q S T],[k A A K,k A A L,k L G D,k B M A,k F A Q,k L J K,k I I S,k L G B,k K A K]),
  ([N O R S,P F J K,P B D F,P Q S T,P R S T,P D E L,P D E G,P B D K],[k A A A,k A A B,k A A G,k A A J,k A A K,k L L J,k B K R,k E O D,k A A F,k A J Q,k B K Q,k F D L,k F D M,k A J R,k G J K,k K T M,k I D A,k I F O,k E E T,k A S S,k G F R,k L J K]), ([P F J K,N E I L,P R S T,P B D K,P D E L,P B D F,P Q S T,P D E G],[k A A A,k A A B,k L L K,k E S O,k L G L,k G L M,k L J G]),
  ([P O R S,N E L O,N F J Q,N A B D,N F J T,P R S T,N E F L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k E O D,k E S O,k E S Q,k A A F,k D E E,k D E F,k D E J,k E K B,k K F D,k G L M,k I D S,k I D T,k B T G,k K Q T,k D I M,k A R Q,k A D A,k E J B,k J O F,k E F K,k G M B,k I D L,k E O I,k E O R,k G L R,k E J O,k I F G,k F Q R,k F Q T,k E O O,k L B D]), ([P B J Q,P F L O,P K O S,N F J Q,N E L O,P J Q R,P A B J,P Q S T],[k A A M,k F J A,k F J B,k L A F,k K A T,k E K G]),
  ([P J K M,P K O S,P R S T,N E L O,P Q S T,N A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L K G,k B K R,k E O D,k A A F,k A D L,k D E E,k D E F,k D E J,k E K B,k A L L,k B K Q,k F D L,k I D R,k I D S,k I D T,k A L K,k E G F,k D F A,k L L L,k D S K,k E D S,k J L I,k L L I,k L L M,k E K E,k L J Q,k L K A,k J O B,k D I O,k E E I,k E G I,k E E T,k E O I,k E O K,k A D A,k F Q I,k J S F,k J T F,k J O K,k J Q B,k G L E,k G M B,k G M K,k A J B,k L L O,k D E S,k I B B,k L J O,k I E S,k K T Q,k E J Q]), ([N J K M,P L O R,N F J Q,N I J T,P R S T,N G I O,N D F G,N A B D,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k E M B,k E O E,k B K R,k J L I,k A A F,k D E E,k D E J,k J O A,k B K Q,k I D S,k L J Q,k I F O,k E G F,k J O B,k D I L,k E J Q,k I G A,k J L M,k D T J,k E E T,k A D A,k K T Q,k D E S,k D R T,k G M K,k K R A,k B G T,k K I T,k K K R,k I B D,k F I T])
]
private def rs8 : List (List Lit × List Cid) := [
  ([N E L O,N A B D,P R S T,P Q S T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k L K G,k B K R,k E O D,k E S Q,k A A F,k A D L,k D E E,k D E F,k D E J,k E K B,k A L L,k B K Q,k F O I,k K F D,k I D R,k I D S,k I D T,k B T G,k A L K,k A R Q,k D F A,k E J B,k L L L,k D S K,k E D S,k J L I,k L L I,k J O F,k L L M,k E K E,k L J Q,k L L R,k J O B,k L K A,k L L Q,k E E T,k E O L,k D I O,k E O Q,k B T T,k A D A,k E J Q,k G M B,k I F G,k F Q R]), ([P B D I,P J Q R,P J K M,P Q S T,N G I K,P D I K,P I K Q],[k A A B,k A A G,k A A J,k A A L,k A A M,k I B F,k A A F,k B M D,k E O I,k F D L,k B T M,k F T K,k F Q R,k D F R,k E O Q,k F I T,k F J A,k K T Q,k L A F,k F D Q]),
  ([N B D I,P A B J,P Q S T,N F J Q,P B D F,P D F K,P I L R,N D F L,P E G I,N A B D],[k A A B,k A A G,k A A I,k A A K,k A A M,k D E T,k G M B,k D E E,k A J J,k I D S,k A T I,k J T A,k D I F,k I B B,k K A R,k F J B]), ([P I K Q,N A B D,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k L L S,k B K R,k A A F,k D E E,k D E F,k D E J,k A L L,k B M B,k B M D,k B K Q,k A S S,k F D L,k I D T,k I I S,k A L K,k I F G,k I F O,k B T M,k E I I,k D F A,k A L J,k L L L,k A L I,k L L I,k J O B,k J O E,k E E T,k E O I,k E O K,k F T K,k J Q B,k G L E,k D F R,k G T A,k I E S,k E Q M,k A K J,k B O E,k L M A,k F Q R,k L L T,k E O O,k L L A,k G L G]),
  ([P O R S,N J Q R,N F J Q,P D E G,P R S T,N I K O,P B D F,P B D K,P D E L,P E L O],[k A A G,k A A J,k A A K,k L G M,k J R M,k A A F,k I I S,k A S S,k F D L,k G L G,k I F O,k L G O,k G K Q]), ([N J Q R,N F J Q,P D E G,P R S T,P B D F,P B D K,P D E L,P E L O,N I K Q,N F J T,P F G K],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k E O D,k J R M,k A A F,k E O R,k F O I,k A S S,k F D L,k I D L,k I G Q,k I E L,k E F O,k E F Q,k J R Q,k J O L,k K O L,k B Q G,k K F G,k K F F,k B J J,k A Q M,k E R G,k A Q L,k B M K,k L M D,k B Q F,k E G T,k A S E,k A Q G]),
  ([N A B D,P B D F,P R S T,P Q S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L K S,k L L S,k L M B,k A A F,k A D L,k D E E,k D E F,k D E J,k A L L,k B M R,k E L I,k E O R,k F A T,k A S S,k F D L,k I D T,k A L K,k B M Q,k A T E,k I D J,k I D L,k I F O,k D F A,k E D Q,k E F M,k L L L,k D S K,k L L I,k L M E,k F T R,k L G G,k I B A,k I J O,k I G R,k G K Q,k J Q B,k I E S,k I B B,k J S Q,k J T D,k E F O,k E F K,k K Q I,k J O F]), ([P E L M,P K M O,P A B D,P B D F,N F K M,P D E L],[k A A G,k A A J,k A A K,k I E S,k A A F,k I F O,k G O D,k F D L,k F M Q]),
  ([P K M O,P D E L,N F J T,P A B D,N F J Q,P B D F,P J Q R,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B K R,k E K R,k A A F,k E A S,k B K Q,k F E K,k F D L,k B D D,k D S B,k J Q B,k J L I,k L M G,k E O T,k A S S,k E J O,k E J Q,k B T S,k G L R,k K T Q,k D A A,k E K E,k F O E,k K F T,k E J S,k A D J,k G R E,k J O O,k G O M,k D S D,k D O K,k K L B,k I S A,k K F I,k E J T,k L B B]), ([P F I L,N E L M,P Q R S,P R S T,N F J Q,N F J M],[k A A A,k A A B,k A A G,k A A K,k A A M,k E S Q,k A A F,k E A S,k G L O,k B D D,k J L I,k E O T,k E Q E,k J O O,k J M O,k E J S,k G L J]),
  ([N E L M,P M O R,P R S T,N F J T,P F K M,N I K Q,N D F I,N F J Q,N F J M],[k A A G,k A A J,k A A L,k A A M,k A A F,k F A T,k A S S,k L M J,k E K B,k D S D,k K K I,k K L B,k K F L,k E K E,k L B R]), ([P O R S,P L O Q,N F J T,P F K M,N G I L,P M O R,P R S T],[k A A A,k A A B,k A A L,k L B R,k E S O,k K F L,k G L M,k K K I,k E Q A]),
  ([N I L O,P F K M,N F J T,N L M Q,P R S T,N G I L,P Q R S,N D F Q,N F J M,N B D I,N E F I],[k A A A,k A A B,k A A G,k A A L,k K F T,k D M T,k E D I,k E S Q,k E S R,k E D F,k I R S,k G L O,k A T E,k E Q F,k E Q E,k L A Q,k L B J,k J M O,k K F G,k K F L,k G L J,k E R F]), ([P F I L,N F Q R,N D F Q,N B J Q,N L O S,N G K O,N K M O,P D E L,P R S T,N F J M,P I L O,N F J Q],[k A A J,k A A L,k D L R,k D T E,k D T F,k I R O,k J M E,k J O Q,k F D I,k F A B,k D D S,k E K B,k B S D,k G L I,k L M F,k I J O,k G L J,k D B O,k E R I,k F A F,k D Q I,k I R T,k F G M,k I A E]),
  ([N O R S,P B E L,P A B D,N A J Q,N F Q R,N D F Q,N K M O,P D E L,N D J M,N G K O,N L O R],[k A A J,k E R I,k E K E,k F D I,k I R T,k I J F,k I J O,k I A E,k G R O,k G Q G]), ([P D E L,N F J Q,P R S T,P Q S T,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L K S,k L M F,k E K R,k A D L,k D G Q,k D O G,k E A S,k A A R,k L M I,k F E K,k A A T,k B D D,k B M A,k E A J,k E L B,k E O I,k F A B,k D S K,k J L I,k F A M,k A T E,k I D J,k J O B,k F E O,k J O I,k B M R,k F A T,k B M Q,k F I T,k F O E,k K F T,k K S O,k D S J,k A D J,k G R E,k F G E,k G R G,k G O D,k G O E,k I R O,k D S R,k D S T,k L M K,k K F M,k I L O,k L M M,k K L B,k K M D,k L M O,k D Q Q,k K M E,k D Q I,k L M Q,k G L I,k L M L,k I J F,k E K B])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N K M O,P Q R S,P R S T,N D J M,N F J M,N F J T,P A B D,N A J K,P O R S,N D F K],[k A A A,k A A B,k A A G,k A A J,k A A L,k D S R,k E O D,k E A J,k F A B,k K F D,k G O E,k G L I,k L B R,k K Q T,k J M B,k K F L,k D O E,k E Q O,k F A F,k I L D,k G L J]), ([P O R S,N F J Q,P R S T,N F J T,P A B D,P E L R,P B D F,P J Q R,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k A A R,k D D L,k B K R,k E K R,k E O D,k A A F,k A D K,k D O G,k E A S,k F O E,k K S O,k B K Q,k F E K,k K F D,k F D L,k A B A,k B D D,k A D J,k B D S,k F G E,k D S B,k K Q T,k J L I,k G O D,k D S I,k E O T,k D S T,k L M S,k A T O,k G R K,k B T O,k G L R,k G R Q,k J Q B,k G J F,k B T M,k G L S,k E R M,k G Q J,k J E S,k J O M,k J E R,k D T D,k D K A,k D J Q,k K F Q,k I E R,k E I S,k B O K,k J O F,k B I L,k E F K,k L G O,k I D G,k L B D,k E O R,k K F I]),
  ([P I K Q,N F Q R,N D F Q,P M O R,N I Q R,N E G M,P D E G,P A B D,P K M R,P R S T,N F J T,P F I K,N F J Q],[k A A A,k A A B,k A A G,k A A L,k K F I,k E O D,k J O B,k L B B,k D T K,k E F A,k E G R,k F F O,k I L E,k I R R,k K J A,k D M L]), ([P Q R S,P K M R,P A B D,P R S T,N F J T,N F J Q,N F K M,N O R S,P E L O,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k K F T,k F O E,k K S L,k B K R,k E K R,k E O D,k E S M,k A A F,k A D L,k D A A,k E A S,k G R E,k B D J,k B K Q,k F E K,k K F D,k B E M,k F D M,k I D R,k A D J,k I R M,k J L I,k D S B,k K R A,k A O I,k G O D,k A O R,k E O T,k D K G,k D K Q,k A G F,k A G M,k J E S,k J I R,k D K A,k E S A,k I E R,k B J S,k E I S,k J E R,k J O E,k D J Q,k I E Q,k L O A,k E O R,k K L D,k I D G,k E F F]),
  ([P K M O,N F J Q,N F J T,P E L O,P A B D,P R S T,N O R S,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B K R,k E K R,k A A F,k A D L,k D O G,k B K Q,k F E K,k F D L,k F D M,k F G G,k D S B,k J Q B,k B T S,k K T M,k L O B,k J O M,k E M K,k F A T,k K T Q,k B B B,k I M K,k J O B,k E R O,k F D Q,k E E T,k E O Q,k J E R,k L A F,k D J Q,k K F J,k I M O,k E Q T]), ([P E G L,P G L O,N D K O,P A B D,N A J Q,N L R S,P D E M,N E J M,N F Q R,N E F Q,N K M O],[k A A J,k J G D,k J I O,k J G F,k F D I,k D R J,k A I Q,k G R O,k I A F,k G Q G]),
  ([N F J Q,P J Q R,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L B S,k L K S,k L M F,k L M R,k B K R,k E K R,k A D L,k D O G,k E A S,k D K K,k D K L,k B K Q,k F E K,k A D Q,k F G G,k B D D,k L M T,k D S B,k G S Q,k D S K,k J L I,k L O D,k A T E,k A S F,k F E O,k F E S,k B M A,k E I D,k E O I,k L G D,k D K G,k F A M,k F A Q,k J O B,k J T L,k I O E,k F A T,k B M Q,k A S O,k F O E,k K F T,k K S O,k D K M,k A D J,k G R E,k F G E,k G O D,k I R M,k I R T,k A I K,k D S R,k A O Q,k A O R,k K F O,k D K Q,k E Q F,k A G M,k J I Q,k J I R,k D K A,k E S A,k G O G,k L O E,k D G A,k I D G,k E F F,k E F M,k J O E,k J M L,k G L J,k F A F,k G R M,k J O G,k K F L,k E A D,k K Q B,k G O B,k E F O,k D M A,k I R Q]), ([P D E G,N D F Q,P F J Q,N Q R S,N D F J,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k L B S,k L M F,k B K R,k D S K,k E O D,k B K Q,k B A K,k L J A,k I D A,k A T E,k E E T,k L E D]),
  ([P J Q R,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L K S,k L M F,k L O F,k E S T,k A A F,k A D K,k A D L,k D O G,k B E E,k F E R,k G K G,k J T E,k J T J,k F R T,k F G G,k B E B,k D S K,k F A T,k F E A,k J L A,k A K E,k I M K,k I M M,k B D G,k D K R,k L O G,k B E O,k A G M,k D J O,k D J Q,k D J S,k J E I,k J G L,k J G M,k A M R,k E O T,k E O I,k L E R,k L I D]), ([N D F J,P F O Q,P R S T,P Q S T,P B D F,P I L M,P K M O,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k L K S,k L M F,k D S K,k E O D,k A A F,k A D L,k A A R,k I D A,k F D L,k I D K,k I D R,k F I E,k A D M,k D J Q,k D J S,k G J K,k A M O,k J K Q,k J K R,k D M K,k D Q L,k I G A,k B J S,k E R M,k L I D,k L E R,k L F D]),
  ([N G I K,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k L K S,k L M F,k L O I,k B K R,k E K R,k A A F,k B G F,k D T K,k E F A,k E O I,k E O J,k E O K,k E O R,k A A R,k B K Q,k F E K,k F D L,k I E F,k B M B,k D S B,k B T M,k E O T,k B O K,k B B E,k F I F,k K F I,k B B K,k L B B,k L O J,k E Q M,k F E R,k B A O,k J O M,k J S A,k E O O,k D Q R,k L B D,k K K S,k F D M]), ([N O R S,N F J Q,N D F I,P E G L,P I L M,P D E F,N J Q R,P K M O],[k A A A,k A A B,k A A G,k A A K,k E D T,k E O D,k A A F,k I D K,k J O A,k F D M,k J S G,k K R D,k I F K,k J L O,k J F O,k D S D,k E S A,k K K R]),
  ([N F J Q,P K M O,P B D F,P A B D,P E G L,P R S T,P I L M,N J Q R,N B D G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k D S Q,k E K R,k A A F,k A D L,k F E M,k F E K,k F D L,k I D R,k L O L,k J Q B,k A M O,k G L R,k J R O,k E R M,k D M J,k J L M,k I E T,k F M Q,k G O D]), ([P K M O,P E G I,P Q S T,P B D F,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L M F,k L O I,k L O K,k A A F,k D O G,k E A S,k I D L,k F D L,k A D R,k A D M,k D J Q,k B T O,k I E A,k B Q R,k A S F,k B S B,k D K G,k A I I,k J E M,k E O T,k L O M,k B D T,k F E R,k L O J]),
  ([P F J Q,P E G I,P B D F,P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k L B S,k L K S,k L M F,k L O K,k L O O,k E S T,k A D L,k D O G,k E A S,k B E K,k F E R,k I D L,k B M A,k E A M,k L G D,k I D R,k A D R,k K T B,k A J O,k D S K,k A D M,k D J Q,k D J R,k A G D,k B D G,k L I K,k A M O,k J K O,k B E O,k D M E,k I D Q,k L E O,k L F J,k L F L,k D K A]), ([P O R S,N K M O,P A B D,P B D F,N F J T,N G I L,P R S T,P F G L,N F J M],[k A A A,k A A B,k A A J,k A A L,k E T A,k E S O,k F A B,k G L M,k G L I,k L B R,k E Q A,k J M D,k E R T,k K K I,k L M L,k F M S,k D S R,k G O D])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P M Q T,P K M Q,P A B D,N K M O,P B D F,N F J T],[k A A A,k K F L,k E T A,k D S R,k F M S,k G O D]), ([P F I L,N M Q T,P R S T,N G I L,N F J Q,N J Q R],[k A A G,k J R T,k A A F,k E Q F,k E O T,k L B J,k J O O]),
  ([P K M Q,N K M O,P E G L,N J Q R,P R S T,N G I L,N F J Q,P A B D,P B D F,N F J T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A R,k L O S,k E K R,k E O D,k A D K,k A D L,k B M A,k F A B,k L O T,k F E K,k J O A,k A B A,k I D R,k L B R,k D S D,k A M O,k F A Q,k K K R,k J S E,k E S A,k J F L,k J M G,k F L A]), ([P E G I,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L K S,k L M F,k L O I,k L O K,k L O O,k L O Q,k E K R,k E S R,k A D L,k B K S,k E A S,k A A R,k I D L,k K F E,k D S Q,k E M G,k F E K,k B T J,k I D R,k B D D,k D J Q,k F E O,k F E Q,k K R B,k J L I,k A M O,k D S J,k E Q E,k L Q A,k L O R,k F A F,k L L E,k E M F,k B S I,k G L J,k G R T,k B S E,k J M O,k J M D,k D Q O,k E R T,k K K F]),
  ([N F J Q,N K M O,P A B D,P R S T,P B D F,N F J T,N E G I,N J Q R],[k A A A,k A A G,k A A L,k L G D,k B E F,k D S Q,k E M G,k E E R,k J R M,k E F A,k E F F,k F E O,k J T K,k E F O,k A T G,k J O E,k B L M,k K O L,k K Q B,k E F M,k K F G,k L O S,k J M L,k E R F,k G L J]), ([N K M O,P B D F,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L G D,k L B S,k L K O,k L M F,k L O I,k L Q B,k E T A,k A L L,k D O G,k B M A,k F A E,k E A S,k D J O,k L Q D,k A D R,k F A M,k I D S,k B D A,k F E R,k B E S,k A G D,k A J S,k D S K,k F F I,k J K T,k B B Q,k L I R,k B D R,k A S Q,k J K S,k B F J,k L D T,k D T B,k E G I,k B A D,k L E J,k K A E,k L F G,k D K A,k E I J,k L F L,k J M K]),
  ([P F J Q,P B D F,P R S T,P Q S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L K S,k L M F,k L O Q,k L Q E,k A A F,k A L L,k D O G,k E A S,k F E R,k D J O,k F D L,k A D R,k B D A,k A J S,k D S K,k B T O,k A G D,k G J K,k L J A,k B E R,k A S S,k J K S,k B F I,k D T B,k F F I,k L D T,k B A D,k L F E,k L E J]), ([P G I M,P D E I,P B D F,P A B D,P Q S T,P K M O,N F J Q],[k A A G,k A A J,k A A K,k A A L,k A A M,k J O E,k A A F,k E A S,k B M B,k F D L,k B D D,k F A T,k B T O,k J Q B,k J L L,k F M Q,k G L A,k G O D,k E I S,k I E R]),
  ([P B D F,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k L K S,k L M F,k L O I,k L O K,k L Q B,k L Q E,k L Q F,k E O D,k A A F,k K F E,k E M G,k J R M,k J O A,k K F D,k F D L,k K R B,k A Q K,k E F M,k A Q J,k D K E,k L Q G,k B I J,k E F F,k B O K,k K K S,k J O F,k F D M,k E F K,k K Q T]), ([N E G I,N F J T,P A B D,P K M O,P R S T,N F J Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L Q I,k E E R,k A A F,k D J O,k D O G,k E F A,k E A S,k K F D,k F D L,k I D S,k I D M,k J O B,k B D D,k B T O,k J Q B,k A E A,k D K S,k D K T,k F A T,k J L I,k D L L,k J O L,k G L S,k K F T,k A Q B,k D M A,k D O T,k E F E,k D L R,k K Q O,k E G K,k J R O,k J S R,k F G G,k F O E,k A K K,k I R E,k G R J,k G R F,k G L T,k G T M,k D F G,k E G L,k G T O,k K L D,k E I S,k E F F,k I Q J]),
  ([N M R S,N A J Q,P A B D,N B D F,P G L M,N D K M,N F K Q,N E F I,N G L R,N I M S,N L M S],[k A A B,k A A G,k A A K,k A A M,k D L M,k B Q D,k D B J,k A J Q,k E D R,k D R J,k J L I,k G T R,k E Q F,k G R F,k J T A,k J A K,k D L B]), ([P D F I,N O Q T,P R S T,N E F I,N D K Q,P F I O],[k A A M,k I R F,k J A K,k K Q I,k E D R]),
  ([P G I M,P J Q R,N F J Q,P A B D,P K M O,P R S T,P Q S T,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L O F,k E S R,k J O E,k A A F,k D O G,k B G F,k J L J,k E A S,k B M B,k F D L,k A D R,k F G G,k I D M,k B D D,k B M R,k F A T,k B T O,k J Q B,k I O B,k I R E,k D K S,k J L I,k J L L,k F O E,k J E Q,k J E G,k B G M,k B G Q,k G K Q,k G L D,k D J I,k B Q B,k K M L,k I D J,k I M K,k J S R,k L Q K,k G L E,k B T Q,k D O J,k B M L,k B T I,k G R F,k E D M,k E Q A,k L Q L,k D L B,k J O Q,k J S L,k L B K,k E Q F]), ([N D F I,N D J Q,P J Q R,P R S T,P K M O,N G I M,P Q S T,N F J Q,P E G I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L O I,k A J A,k A A F,k D O G,k E A S,k D L B,k D L D,k D L E,k G S D,k D K S,k D K T,k F D L,k A D R,k B D D,k J O L,k J O R,k J Q B,k I O B,k J L I,k B I G,k E Q G,k E Q I,k D L L,k J E K,k E O T,k B T S,k G L R,k K T Q,k D J I,k J O O,k D A A,k E Q Q,k F O E,k E Q K,k E R R,k J T D,k G R J,k I M K,k A B F,k J E R,k J E S,k D F E,k D G B,k G M E,k I M T,k D Q E]),
  ([N E F I,N K Q S,P D F I,N D J Q,N F I O,N F I M],[k A A G,k A A L,k A A M,k E D M,k E D K,k A A F,k E D F,k I O O,k K L D,k K M G,k F D M]), ([P G L M,N I Q R,N D K M,N M R S,P E F I,N B D K,N D J Q,P F M Q,N E I K,N B D G,P M O R,P E G I,N A D F,N F I K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k E B J,k E K R,k E O D,k J F B,k J L K,k D A A,k D J Q,k D G E,k F J G,k I M O,k K I S,k K J A,k E M R,k J F A,k D F T,k G A A,k D O O,k E B Q,k F I A,k I O L,k D F E,k E G Q,k G T M])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N I Q R,N B D K,P E F I,N M R S,N D K M,N D J Q,P F M Q,N E I K,N B D G,P M O R,P E G I,N A D F,N F I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k L Q R,k B K R,k A A F,k E R S,k B K Q,k E K L,k J E J,k D J I,k I D R,k I M I,k E E G,k J R A]), ([N A J Q,N F I K,N D J Q,N G K L,N E I K,P K M O,N I J T,P R S T,P E F I,N M R S,N B D G,P M O R,P E G I,P A B D,P D F K,P F K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k G E G,k A K L,k G R J,k E O D,k E S M,k A A F,k D B T,k B E Q,k A K K,k J F D,k I R E,k G R F,k D K G,k L Q S,k K R A,k E J L,k E R J,k K T Q,k G R I,k E M M,k E R O,k J F A,k J L K,k D F T,k D G E,k G A A,k I O K,k E B M]),
  ([P I O R,P I M O,P K M O,P J Q R,P R S T,N I J T,P E F I,P E G I,P A B D,P F K Q,P D F I,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k B O M,k K Q T,k B K R,k E O D,k A I T,k A A F,k D O G,k I E D,k K Q S,k B K Q,k F F O,k I E F,k F D L,k F D M,k A D R,k F G G,k B A Q,k B G D,k K L D,k I E A,k D L K,k I O O,k A S F,k A K L,k D K G,k A K K,k A I R,k A I M,k J I F,k D K B,k I M S,k L Q T,k F O E,k E R J,k K T Q,k E M M,k E R O,k J F A,k J L K,k D J L,k D K S,k G A A,k I O K,k E B M]), ([N L R S,N G O R,N F K O,P R S T,N D J Q,P F K Q,N B D F,N F I O,N I O R,N E I O,N B G L,N B F L],[k A A A,k A A B,k A A G,k A A I,k A A K,k E L T,k D R J,k D R D,k E O D,k J Q T,k J J I,k D K S,k D J L,k G A A,k I M K,k E B T,k E E D,k I I T,k G L G]),
  ([P I M O,P F K Q,P R S T,N F J T,N B D F,P A B D,P J Q R,P K M O,N O Q S,P E G I,P E F I,P D F I,P I O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k D L J,k E O D,k A A F,k D G Q,k D O G,k I E E,k K F D,k B O B,k F D L,k A A T,k A D Q,k F G G,k B B L,k L R A,k B T O,k K Q Q,k A B B,k I O S,k I R E,k D L K,k B T M,k E L T,k J Q S,k A K L,k I Q D,k D D L,k G K K,k G K M,k B I M,k A K K,k F L M,k F O E,k E M L,k E R M,k J I F,k G R F,k G R J,k D K B,k G T Q,k G T R,k I O A,k D R B,k L R B,k K F O,k L B K,k D G J,k I Q F]), ([N I L R,P G L M,P K M R,P R S T,N B D G,N F I M,P I L M,N F I L],[k A A G,k A A K,k B O E,k J Q Q,k E L R,k B I E,k G L E,k D M J,k I G A]),
  ([P M R S,P G L M,N O R S,N G M O,N D J Q,P I M Q,N B D G,N B D F,N I M O,N F I M,P G L R,P K M R,P R S T,N I J T],[k A A A,k A A B,k A A G,k A A I,k A A K,k D L D,k E D K,k G F I,k G L E,k K Q S,k E O D,k A I T,k A M F,k D K I,k I G A,k J Q R,k I F T,k A I I,k D M I,k D K S,k J F G,k K I R,k I F Q,k D J Q,k E M T,k E B Q,k F J G,k I F L,k G A A,k J F S,k D F T]), ([N F G L,N M R S,N A J Q,N D J Q,P M O R,P K M O,N I J T,P R S T,P E F I,P B F I,P E G I,P A B D,P F K Q,P D F I,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k D K S,k B K R,k E K R,k E O D,k E S M,k A I T,k A T I,k I D M,k B K Q,k G S E,k F J J,k F F O,k E O R,k K I A,k B A Q,k I E A,k I O O,k D G F,k A S F,k L Q T,k D K G,k A R M,k I M S,k A R L,k G S B,k G R I,k D F L,k G M D]),
  ([P G L M,P E F I,N A J Q,N D J Q,P M O R,P K M O,N I J T,P R S T,P E G I,P A B D,P F K Q,P D F I,N B D F,N G M O,P I M Q,N I M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k B T S,k G L R,k I O R,k B O L,k E O D,k A I T,k A A F,k D O G,k I E D,k E A S,k B A S,k D Q R,k I R E,k F F O,k A D R,k E L J,k D L L,k I O B,k L R E,k A K L,k K Q O,k A K K,k G R F,k G T R,k D R J,k L R F,k L R G,k J E K,k J L K,k D J I,k I D J]), ([P F K Q,P J Q R,P R S T,P A B D,P K M O,N F J T,N F J Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B B T,k B D B,k K F M,k L B S,k L O F,k L Q J,k E O D,k A A F,k D O G,k B B M,k L Q M,k K F D,k F D L,k A D R,k F G G,k B B L,k B T O,k I O B,k L Q O,k D L K,k B E R,k A I T,k K F R,k E Q L,k B O K,k I O R,k I O S,k I Q K,k L Q Q,k L R D,k B I I,k E L M,k E L O,k B T S,k G L R,k K T Q,k D A A,k F O E,k K R A,k G R J,k L R I,k B J R,k E K L,k E R R,k E S A,k J E K,k D J I,k I D R,k I M I,k E E G,k J R B,k I Q E,k D G I]),
  ([P F G L,P E F I,N B D F,N I J T,P R S T,N D J Q,P K M O,N M Q R,N I Q R,N F I M],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k A A F,k D O G,k E A S,k A D R,k I O B,k J E K,k D J I,k I D J,k I D R,k I M I,k J L K,k E E G,k B J S,k E R M,k E R R,k G L R,k I Q E,k E S A,k D L O,k J R B]), ([P M R S,P G L M,N D J Q,P I M Q,N B D G,N B D F,N F I M,P G L R,P R S T,N I J T,P K M O,P D F G,N G I R],[k A A G,k A A J,k A A K,k A A L,k K Q S,k A A F,k I D M,k B I K,k F D L,k E O K,k D M M,k G L E,k I Q R,k I F Q,k E K Q,k B O R,k G L R,k L R F]),
  ([P E I K,P B F I,N A J Q,N F G L,P I K Q,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A R M,k I M S,k E K R,k A R L,k G S B,k G S E,k D F L,k I E A,k G M D,k A S F,k G R I,k D K G]), ([P F G M,P B E G,N A J Q,P A B D,N D K M,N M R S,P D F G,N F K Q],[k A A G,k A A K,k A A L,k A A M,k I D M,k I F I,k J S S,k E O R,k E G R,k A L J,k G T M,k A L I,k G R F]),
  ([P E F I,N D J Q,N A J Q,P A B D,N F K Q,P I M Q,N B D G,N F I M,P R S T,N I J T,P K M O,P Q S T,N F I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k K Q R,k L Q I,k E K R,k E O D,k A A F,k E E E,k E M K,k J S Q,k E L J,k F D L,k D D G,k K R A,k I R E,k B I O,k L R K,k D K S,k E K L,k I D M,k I O J,k E O K,k E O R,k K I S,k L R E,k B B D,k K Q L,k K Q O,k D Q S,k E K O,k L R M,k L R L,k J F B,k E M R,k D J Q,k J F A,k D J L,k G A A,k A M K,k D O O,k E D A,k I M Q,k F I A,k D F E,k L R O,k B A E,k E B Q,k B K I,k K J A,k I O M,k F D M,k E B T,k K K A]), ([P J Q R,N F J T,P A B D,P K M O,P Q S T,P R S T,N F J Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k L Q J,k L R J,k E O D,k A A F,k D O G,k L Q M,k E E E,k E M K,k K F D,k F D L,k F G G,k F O E,k B T O,k L Q O,k G L S,k A I T,k I E D,k E Q K,k F F O,k B O K,k I O R,k I O S,k L R Q,k A G B,k A M S,k E D K,k E D M,k I M S,k K Q T,k K L D,k F D M])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P F I M,P E F I,N M O R,N E K M,N D J M,N F J Q],[k A A G,k A A I,k A A J,k I G I,k A A F,k D J I,k F D L,k J F K,k G F A,k E Q G]), ([N F I M,N G O R,P R S T,N D J Q,N F K O,N B D F,P F K Q,N B G L,N B F L,N I J T,P K M R,P A B D,N E J Q,N M O R,N A D F,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k D L D,k E L M,k E L Q,k E O D,k A A F,k A I T,k I E D,k D R G,k F B E,k F D L,k F D M,k F F O,k B O K,k J I F,k K Q T,k L R E,k I O S,k D K B,k K Q O,k I O A,k L R B]),
  ([P F K Q,N F I M,N D J Q,P R S T,P A B D,N M Q R,N F J T,N I Q R,P E G I,N J Q R,N L M R,P K M O,N G I R,P D F Q,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k E L Q,k D O I,k A K F,k K F M,k L O O,k B K R,k E O D,k A A F,k B A S,k F A F,k A D R,k B B T,k D L D,k B K Q,k K F D,k F D L,k B E Q,k D L L,k I T G,k J L I,k A I T,k I E D,k B O K,k B T M,k I T M,k A S L,k B G D,k E O T,k F F O,k I O S,k I Q D,k D K Q,k L Q Q,k A I M,k L R K,k D K S,k E K L,k F J J,k I D M,k I T K,k E O K,k E O R,k L R E,k J J T,k K Q O,k D K A,k E K O,k I M S,k I T T,k J J R,k L R L,k A E O,k D J Q,k E M R,k A E M,k F J G,k J F A,k D F T,k E E K,k G A A,k I M K,k I M L,k I T O,k E B M,k E E F,k E E O,k A E J,k I O K,k K Q M,k B A F,k E B Q,k K I Q,k F D M,k L R T,k K K A]), ([N F G L,N F K Q,N D J Q,N J Q R,N F J T,P Q S T,N G Q R,N L M R,N F I M,P I M Q,N B D G,P R S T,P K M O,N G I R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k D O I,k E K M,k L Q I,k B K R,k E O D,k A T I,k A A F,k E E E,k A D R,k D K S,k B K Q,k K F D,k E L K,k F D L,k I T G,k I D M,k I T K,k A S L,k E E T,k E O K,k E O R,k D K Q,k L R E,k K Q L,k A I M,k K Q O,k J J T,k E K O,k D K A,k J J R,k L R L,k I M S,k D J Q,k E M R,k F J G,k J F A,k D F T,k G A A,k A M K,k A M L,k E D A,k E D B,k I M Q,k K B B,k G D M,k B K K,k B J Q,k B K J,k K B D,k K Q M,k B K I,k E B Q,k I O M,k K I Q,k E B T,k F D M,k K K A]),
  ([N F I M,N D J Q,N I J Q,P R S T,N J Q R,P K M O,N M Q R,N I Q R,N F J T,P Q S T,N G Q R,N G I R,P A B D,P E G I,P D F Q],[k A A B,k A A G,k A A J,k A A K,k E O G,k E L Q,k L Q I,k A K F,k A A F,k K F D,k D L D,k F D L,k A I T,k I E D,k B O K,k F F O,k E L J,k I O S,k K K Q,k L S A,k L S B,k I E B,k L R K,k D K T,k E D K,k E D M,k J O L,k K K S,k K Q T,k E S I]), ([P D F I,N O Q T,P R S T,N E F I,N D J Q,P F I O,N J Q R],[k I O S,k I T L,k K Q I,k E D R]),
  ([N M O R,P F G L,N F J Q,N J Q R,N B D F,N E F I,N D J Q,P K M O,P R S T,N I M R],[k A A B,k A A G,k A A I,k A A J,k A A K,k E D T,k B O Q,k A A F,k D J J,k E D M,k D B G,k E R M,k F D L,k I D K,k D B F,k J L I,k J L M,k E Q A,k G K Q,k L S E,k D L B,k J O Q,k J R T,k L B K,k E Q F]), ([N J K M,P F I M,N B D F],[k A A B,k A A G,k A A K,k A A F,k D O G,k I F R,k A E G,k D L B,k I E E,k B B L,k D L K,k A J Q,k J L I,k J L O,k E O T]),
  ([N D J Q,N F J T,P K M O,P R S T,N F J Q,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k L Q I,k L Q J,k L R R,k E A F,k E O D,k A A F,k D O G,k B E F,k E B F,k J R M,k J A A,k J O A,k F D L,k A D R,k B E D,k B G A,k B L M,k B T O,k I R E,k I E A,k D L R,k B J G,k G L S,k A L M,k A S F,k L S D,k D K G,k J O R,k J S A,k L S G,k G D B,k K R D,k E Q G,k L R S,k I G M,k L S F,k D K S]), ([P D F G,N I K R,P R S T,N J Q T,P F G R],[k A A G,k A A K,k I D M,k I S L,k E O S,k K T D]),
  ([P J K M,P F I R,N D J O,N B D F,N J Q T,P R S T,N F J Q,N J Q R,P K M O],[k A A B,k A A G,k A A J,k D I S,k K R D,k K S Q,k A A F,k F L Q,k F D L,k F D M,k J L I,k D D A,k K T F,k L O T,k I T D,k D L B]), ([N E F I,N J Q R,N B D F,N D J O,N J Q T,P R S T,N F J Q,P K M O,N B D G,N G R S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k E D T,k E O D,k A M G,k A A F,k D J J,k E D F,k J O A,k E D B,k I D K,k J R S,k K O F,k L S J,k E D R,k D K S,k L S K,k J L M,k L S G,k E R M,k E D K,k K K S]),
  ([P K Q T,N J Q T],[k A A K,k A A M,k B R Q,k E A S,k B R R]), ([N J K M,N J Q T,P R S T,N J Q R,N D J O,N F J Q,N G R S,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L S M,k E M G,k L S G,k E O E,k E T B,k E T D,k A A F,k D O G,k E A S,k D L D,k J O A,k G L S,k L B B,k F D L,k A D R,k B D D,k I E D,k E L Q,k I E A,k E L J,k B O K,k A S F,k K K Q,k J O F,k D K G,k E M R,k E R S,k A I I,k J L M,k J F E,k D K S,k D J L,k I F Q,k G A A,k E B Q,k E D B,k B I I,k I T B,k K K S,k K T F,k F D M]),
  ([P D F G,P F L M,P K O Q,P D E I,N G R S,N K O R,N D J O,N J O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k I T B,k E O D,k I D M,k E D B,k E O O,k G A A,k G B Q,k D J L,k J F A]), ([N F J T,N F J Q,P K M O,P R S T,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L Q I,k L R R,k L S I,k E O D,k E S R,k A A F,k D G Q,k D O G,k E A S,k J R M,k J O A,k F D L,k F K I,k A D R,k F G J,k B D D,k B T O,k K A Q,k K E S,k K O F,k L S M,k J L I,k B Q R,k B T M,k D L T,k B I Q,k D T S,k L A S,k B S B,k F F O,k E Q F,k F G F,k L S L,k L S O,k B Q O,k K R D,k E M L,k E R M,k F D M,k G L G,k K T F,k I T A,k A S K,k D K O,k A I L,k J J Q,k D K A,k L S Q,k A J F,k D K S,k J J O,k J L K,k D J I,k I D J])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P E F I,N M Q R,P R S T,P F G L,N B D F,N D J Q,P K M O,N D J M,P A E F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k E K R,k E O D,k A A F,k F K L,k F K K,k D J I,k I D J,k I G I,k J L K,k L R K,k E R O,k K R A,k K T Q]), ([N G L M,P F I K,N D J Q,P R S T,P K M O,P J Q R,P Q S T,N F J Q,N E I L,N M R S],[k A A G,k A A M,k E R S,k A A F,k E G F,k E I I,k A O T,k B G O,k K L A,k L Q O,k I O O]),
  ([N F I M,P I O Q,N D J Q,N K Q S,N E F I,N B D F],[k D L D,k I O S,k L Q Q]), ([N K Q T,P J K M,P A B D,P D G M,P R S T,P F G L,P K M O,P Q S T,N F J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B Q O,k D A S,k L Q I,k L S R,k E T I,k B K R,k A A F,k D O G,k I E B,k B Q M,k D L I,k B E J,k B E L,k B D D,k B K Q,k F D L,k A E A,k D K T,k F G A,k I E E,k J E F,k B F B,k F G J,k E D S,k J L I,k B T O,k G F F,k J Q B,k J O L,k B B L,k B F D,k I R E,k D M A,k E O T,k B T M,k J E K,k D L L,k D J I,k I Q D,k F J F,k I M K,k D G T,k D O R,k E E B,k E E D,k J E S,k F I D,k D A A,k G L E,k G L G,k D F G,k L S S,k E S I,k E D E,k K R D,k L S T,k J E R,k J O J,k D F E,k D G A,k F D R,k A I D,k F O E,k I O I,k G R F,k G R J,k G T M,k G T O,k D I G,k A S B,k E I S,k E J B,k I Q J,k L T A,k I O R,k J O R,k G M F,k E F F]),
  ([P F K Q,N D F I,N M Q R,N I M O,N D K M,N B D F,N F J Q,P F J T,N F K M,P G L M,P A B D,P K Q T,P D E F],[k A A B,k A A G,k A A K,k B B T,k B E L,k D L L,k G B B,k A J A,k D O G,k E D S,k J L I,k A K L,k D O S,k J E R,k A E A,k F G J,k A K K,k F I D,k A Q B,k D M A,k F G O,k D F E,k D F G,k G S D,k G T O,k E F F,k E I S,k I Q J]), ([N D F I,P J Q R,P K M O,P R S T,P Q S T,N F J Q,P A B D,N M Q R,N I M O,P G L M,P K Q T,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A M,k L O I,k L R R,k F B S,k D O G,k E A S,k D L B,k J Q B,k F G G,k B D D,k I R E,k J L I,k L T D,k J T A,k E F E,k L Q M,k L Q O]),
  ([P J Q R,P F I M,P A B D,N F J Q,P K M O,P R S T,P Q S T,N E F I,N M Q S,P F G L,N M Q R,P G L M,P K Q T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L R R,k A A F,k D J J,k D O G,k B A T,k D A M,k E A S,k F D L,k F G G,k B D D,k J O R,k I R E,k E D S,k L T E,k A F T,k G D T,k I E D,k I O R,k I D T,k B M Q,k D O Q,k E D J,k E I S,k E Q K,k E D Q,k F I D,k K M M,k L Q M,k A J L,k D F G,k A O T,k G T O,k E G K,k F G O,k J S R,k A K K]), ([P F I M,P G L M,N E F I,P F G L,P K M O,P R S T,P J K M,P A B D,P Q S T,N F J Q,P K Q T],[k A A B,k A A G,k A A J,k A A K,k A A M,k L Q I,k L S M,k A A F,k D O G,k D A O,k F D L,k F G J,k B T O,k G L B,k G L D,k L T F,k J S A,k K R D,k L S F]),
  ([P G L M,N E F I,P F G M,P F G L,P K M O,P R S T,P J K M,P A B D,P Q S T,N F J Q,P K Q T],[k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L Q I,k L T G,k A A F,k E D F,k A O D,k D L D,k E D K,k J E O,k F D L,k A O B,k G D S,k D J Q,k J O L,k E O R,k K L D,k I D L,k E G L,k A Q E]), ([N E F I,P J K M,P K M O,P Q S T,N F J Q,P R S T,P F G M,P F G L,P A B D,P K Q T],[k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L S M,k L T I,k A A F,k D O G,k E D F,k D A O,k E A S,k E R L,k E R M,k A D Q,k F G J,k B D D,k B T O,k B T S,k K R D,k J L I,k G L B,k G L E,k F S R,k E O T,k E R R,k L S T,k J I D]),
  ([P J K M,P F G L,P R S T,P K M O,P Q S T,N F J Q,P F G M,P A B D,P D G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k B Q O,k L Q I,k L S R,k L T B,k E K R,k A A F,k D O G,k B Q M,k D L I,k B E L,k D A O,k L T J,k F D L,k F G A,k I E E,k F G J,k B T O,k G F F,k B B L,k G L B,k J E K,k L S S,k D J I,k D G T,k G A F,k I G I,k G B B,k L R K,k E M K,k K R A]), ([N D F G,N F J Q,P K M O,P Q S T,P R S T,P A B D],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L Q I,k L S R,k A A F,k D O G,k E A S,k A E A,k D K S,k D K T,k D L I,k B E L,k F D L,k A D R,k B D D,k I E E,k F G J,k J O L,k J Q B,k J L I,k B B L,k I O B,k I R E,k D M L,k D L L,k D M A,k E O T,k J E K,k A L M,k L T K,k D J I,k E A O,k I F T,k J L M,k J L O,k L S G,k I D R,k D A A,k B I G,k B J R,k E R M,k D L B,k E E G,k E Q O,k G L R,k I F S,k I O S,k E S A,k D L O,k J T F,k G E J,k I M K,k L Q Q,k D G T,k L S S]),
  ([N E F G,N F G M,N D J Q,P D F G,N K Q S,N G K L],[k A A G,k A A J,k A A M,k E B Q,k E B R,k E B M,k A A F,k I O K,k F D L,k K J O,k B K I,k F D M,k I O M,k K K A,k E B T]), ([N J K M,N D J Q,P K M O,P R S T,P D F G,N K Q S,N G K L,N B D G,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k E O E,k E T G,k I O J,k A A F,k I E B,k I F Q,k G D G,k I B S,k E K L,k L T M,k I O B,k I G A,k G A A,k D M I,k D J L,k J F E,k B F E,k E M L,k E M M,k G L R,k K T Q,k E M T,k K R A,k K I T]),
  ([N Q R S,P J Q R,P K M O,P E F I,P R S T,N F I M,P I O R,P E G I,P A B D,N I J T,P D F I,N B D F],[k A A M,k E M K,k K T Q,k L R A,k E L O]), ([P M O R,N D J Q,P A B D,P I M Q,P E F I,P R S T,N I J T,P K M O,P Q S T,N F G L,N M R S,P B F I,P E G I,P D F I,P J K M],[k A A A,k A A B,k A A G,k L Q I,k I O R,k K R D,k E O D,k A I T,k A T I,k E L R,k F F O,k B O O,k L T Q,k F O E,k L R G,k L R Q])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F J Q,P K M O,P A B D,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L S R,k L T L,k B K R,k E O D,k E S M,k A A F,k A L L,k D O G,k B E L,k A J A,k I D M,k I E B,k B K Q,k G D G,k I B S,k F D L,k I E K,k F G J,k A I T,k I E D,k E F A,k E O J,k E O K,k E O R,k K I A,k E K L,k I E A,k E O T,k F F O,k B T M,k B M B,k I O O,k K Q L,k A S F,k I O R,k D Q M,k E D E,k L T O,k D K G,k L R E,k B Q O,k G L E,k I O E,k K Q O,k L T R,k E K O,k E M L,k F D M,k G L G,k E L F,k J K G,k A R J,k I Q S,k D J Q,k A R K,k I F I,k F J G,k J F A,k L T M,k D F T,k G A A]), ([P E F G,N D J O,N J Q T,P R S T,N J Q R,P K M O,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L S M,k E O D,k A A F,k D O G,k E A S,k G A A,k G E R,k F D L,k A D R,k D E D,k D J L,k K K Q,k B T O,k I E A,k B Q R,k A S F,k F G B,k D K G,k A I I,k J E G,k E O K,k L B B,k E B D,k E M R,k J F A,k J F E,k A I E,k B R A,k K R D,k K T D,k F D M,k E O S,k K T F,k I T E]),
  ([P E F I,N J Q R,P K M O,N J Q T,P R S T,N B D F,P A B D,P B D Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L S M,k E K R,k A A F,k D O G,k E A S,k F D L,k A D R,k B T O,k I E A,k B Q R,k A S F,k B S B,k D K G,k F G F,k A I I,k J E L,k E L J,k L T T,k D J I,k G A D,k I D J,k I K A,k E T R,k K K Q,k K O F,k E L E,k E L S,k F G R,k L B B,k J B A,k E R S,k K A O,k J L K,k B I Q,k D K S,k E D B,k G D J,k I T B,k K T F,k F D M,k K K S,k K R D,k B I I,k I F Q,k E B Q]), ([P M O R,P B D Q,P R S T,P K M O,N B D F,N J Q T,N J Q R,N E F I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k K R D,k E D D,k E O D,k A A F,k D J J,k K T M,k E D F,k E A S,k L S G,k I D R,k B R F,k B A R,k D L D,k E D K,k E E G,k G F J,k D L L,k K K M,k K K S,k I F S,k B L G,k A J Q,k K T D,k F J K,k G D F,k D E Q,k D G E,k J L M,k E R O,k K M J,k K R J,k J B F,k F G R]),
  ([P K M O,P A B D,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k L Q I,k L T S,k B K R,k E S R,k A A F,k D O G,k E A S,k B K Q,k F D L,k A E E,k A E G,k B T O,k A F J,k I A I,k I E E,k B Q R,k B T M,k A F I,k A K F,k B B L,k B S B,k A E S,k F G G,k F G J,k D L K,k F G F,k L S M,k M A A,k A J Q,k L A S,k D J J,k E D E,k M A B,k E D S,k J L I,k E R M,k F D M,k G A L,k E Q F,k K T F,k L B D,k J R K,k D L B,k G D Q,k I T D,k E O O,k E D R,k I D M,k D K S,k J L M,k J R J,k K S Q,k E G K,k K O T,k J E O,k G E A]), ([P O R S,P D F I,P R S T,N D J O,N E F I,N J Q T,P M O R],[k A A A,k A A L,k K T F,k L B R,k B K S,k I T D,k B S L,k E D R,k K O B]),
  ([P G L O,P B D Q,P R S T,N J Q R,P D F K,P K M R,P F G L,N F J M,N K M O],[k A A L,k J M D,k J M G,k F A D,k J B J,k K R J,k F R M]), ([P D Q R,N G L O,P M O S,N M Q R,P A B D,P B D Q,P R S T],[k A A A,k A A B,k A A M,k F G R,k F G S,k E S O,k L B M,k K T O,k E S D]),
  ([P F I R,P D F I,P A B D,P R S T,N J Q R,P D F K,P F G L,N K M O,N J Q T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k I T L,k L G D,k E T A,k A I T,k A J Q,k D G Q,k D O G,k I E D,k I S M,k E I D,k E L B,k E O I,k F A B,k F A D,k E A S,k I E F,k E D S,k A A T,k A D Q,k A E T,k G R S,k K T D,k A B B,k L L E,k B Q R,k F L L,k K R E,k K S R,k F G B,k J E G,k L B R,k I S Q,k D J I,k K T E,k A F T,k G A I,k I D J,k F A J,k E D I,k E D K,k K S S,k M A F,k B G R,k M A G,k E Q Q,k J B E,k J B G,k J B I,k K M I,k E D O,k E S D,k K Q E]), ([P D F I,N J Q T,P F G L,P R S T,P A B D,N J Q R,P D F K,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k L G D,k M A I,k E T A,k A J Q,k D O G,k I E D,k B K S,k E L B,k E O I,k F A B,k E D S,k A D R,k B L F,k I E A,k E T O,k A S F,k F G F,k D K G,k A I I,k J E G,k D J I,k I D J,k D G S,k E D I,k E D K,k E D R,k M A E,k B B J,k K O B,k E B E,k K Q F,k F K Q,k K S S,k F A J,k K K T,k K T E,k E S A,k B S E,k J M D]),
  ([N J Q T,P G L M,N K M O,P A B D,P R S T,N J Q R,P I L R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L S M,k L G D,k E T A,k E S O,k D O G,k B K S,k E O I,k F A D,k E A S,k A D R,k A E G,k B L F,k I D M,k I E A,k I E E,k E T O,k D K S,k A S F,k B B L,k D K G,k D L K,k A I I,k A J Q,k M A J,k J E G,k E D S,k J L I,k D L B,k D L E,k D J I,k J R D,k J R T,k G A L,k K T D,k I M J,k J R K,k A E T,k G R S,k K T F,k L L E,k B Q R,k K R E,k G A I,k J R F,k K T E,k F A J,k M A F,k B G R,k E S A,k M A G,k J B B,k J B J,k J T O,k E E A,k E Q B,k J B D,k L A R,k K B F,k E Q S]), ([P J Q T,N K Q T,N J Q R,N E F I,P R S T,N B D F,P G I K,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A K,k E T I,k E S R,k D J J,k D O G,k L A S,k A E G,k F G J,k I O T,k E D S,k J L I,k G A Q,k E Q F,k J O B,k J R T,k K O Q,k D L B,k E D R,k I T L]),
  ([N K Q T,N J Q R,P A B D,P R S T,N B D F,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k E T A,k E T I,k E S R,k A A F,k D O G,k E L B,k E O I,k F A D,k L A S,k A D R,k A E G,k I D M,k I E A,k I E E,k D K S,k A S F,k B B L,k D K G,k D L K,k A I I,k A J Q,k J E G,k E D S,k J L I,k D J I,k E O T,k E Q F,k I D J,k M A L,k M A J,k M A K,k D L B,k B J S,k J R T,k I M J,k A E T,k G R S,k L L E,k B Q R,k K R E,k G A I,k M A G,k J R F,k J B B,k K T E,k J T M,k E R S]), ([N D F I,N G I O,P R S T,N J Q R,N F J Q,P L O Q,N B D F],[k A A A,k A A B,k A A G,k A A K,k A A M,k D L B,k D L E,k E S O,k E A S,k J O Q,k J S B,k B D D,k E Q Q,k J L I,k G L M,k E Q A]),
  ([N G L O,N J Q R,P Q S T,P J K M,N I J Q,N E F I,N D J Q,P F I M,P R S T,N F J Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k L Q I,k E D T,k D J J,k E R T,k G A G,k J L I,k B G R,k E Q O,k M A O,k I E D,k I O R,k I O S,k E D I,k E D M,k K K I,k K K R,k G L D,k E S A,k K M O]), ([N J Q R,P A B D,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L Q I,k M A D,k E S R,k D O G,k B K S,k E A S,k E A M,k E L B,k E O I,k F A B,k L G D,k M A M,k A D Q,k A E E,k A E G,k I D M,k B R R,k G F T,k L S M,k F S L,k F T D,k I E E,k A E A,k D K S,k B L B,k F G J,k J E G,k E D S,k J L I,k B B L,k D J I,k D L K,k G A Q,k I D J,k J R O,k E D K,k D M J,k M A Q,k J M G,k I Q B,k F A F,k B S I,k B S F,k I J K,k F G E,k B R E,k K O B,k L A Q,k E D R,k E Q F,k I T L,k J R T,k D L B])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N D F I,N D J Q,P R S T,N K M O,N F J M,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k D L B,k D L E,k D L G,k E T A,k E S O,k E S R,k A J A,k D O G,k E O I,k E A S,k I E E,k B B Q,k B T J,k A E A,k A D R,k B B L,k J L I,k I O B,k D L K,k D M A,k E Q E,k J E G,k I Q I,k J M O,k D J I,k F A T,k G L J,k F A F,k I Q B,k E E A,k J M F,k J M I,k I M K,k E Q A,k J T D,k G L M,k E Q Q]), ([P A B D,P Q S T,P R S T],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L Q I,k M A D,k M A R,k D O G,k E A S,k E A M,k E L B,k E O I,k L G D,k A D R,k A E G,k F G G,k I D M,k I E E,k I O B,k I O T,k A E A,k D K S,k B B L,k J E G,k E D S,k J L I,k D L K,k D J I,k D M A,k I D J,k I Q I,k E D K,k B M R,k F A T,k B M Q,k K S O,k E D Q,k F G E,k G A K,k M A S,k I E D,k I K T,k I O R,k E D I,k G L J,k K L B,k F A F,k G L D,k I Q B,k J M F,k J M G,k E Q O,k E S A,k I O S,k K M O,k E D M]),
  ([N D J Q,N A B D,P A E F,N G I K,P Q S T,P D F L,P F L R,P D F I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k I T O,k B K R,k A A F,k D E D,k E O R,k B K Q,k I D R,k I O O,k E E G,k E D E,k I F J,k I F S,k G M A,k L L T]), ([P J Q R,N G I K,N A B D,P A E F,P Q S T,P D I K,P J K M,P E F J,P D J Q],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k F K R,k G M G,k A A F,k I E I,k E O I,k E O R,k F R A,k F R B,k L L T,k F D J,k K T Q,k G M A,k F D Q,k E D E,k L A F,k J O M,k E O Q]),
  ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k L Q I,k M A T,k B K R,k E O D,k A A F,k A A S,k D E D,k D E F,k D E L,k D E M,k D E O,k D E Q,k B K Q,k F D L,k G A A,k I D R,k I D T,k G D G,k I D M,k I E B,k I E D,k A J Q,k E E G,k E I I,k B G F,k E O I,k E O J,k E O K,k D G R,k D F M,k E D S,k I F J,k I F S,k B T M,k B Q O,k G L E,k E Q M,k B O E,k K Q O,k E E K,k M B A,k M B B,k K R D,k F D M,k G L G,k E O O,k F Q R,k F S T,k G M A,k E D E]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B D,k E S O,k A A F,k D G Q,k D O G,k D D S,k A D R,k D D M,k D E A,k F B A,k A B G,k D D O,k K T O,k B M D,k F D Q,k F B O,k K T R,k L A E,k K T Q,k B O D,k F D S,k D D J,k E A M,k E I D,k E O I,k F A L,k G E T,k J O B,k K R F,k D J I,k B E E,k G A M,k B E B,k A B S,k E D S,k F L R,k K E R,k A B I,k F L F,k F J T,k A O S,k A K Q,k J G Q,k I L K,k D K A]),
  ([N A B D,P L M Q,N O R T,N D F Q,P L O Q,N D J Q,P E I K],[k A A B,k A A G,k A A I,k A A K,k A A F,k D E E,k D E F,k D E J,k I D T,k I L K,k I L Q,k E I I,k E K F,k G G B,k L J Q]), ([N G I L,N I K Q,N O R T,P G I K,P I M Q,N D F Q,N I M O,N B D I,N D J Q,N E J Q,P L M Q,N B D G],[k A A G,k A A I,k A A K,k A A M,k B O L,k D M A,k A A F,k D B B,k I L T,k E O T,k E F F,k I M G,k I D L,k D M T,k D J Q,k K L B,k J I B,k E S B]),
  ([N I K Q,P L M Q,N B D G,N O R T,P L O Q,P G I K,P I M Q,N I M O,P B D F,P A B D,P J Q R,P F J Q,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k B E E,k F B B,k E A F,k E S M,k A T G,k A A F,k D O G,k E A S,k F A T,k F B A,k B E B,k G I M,k A D Q,k F G G,k F M E,k K G S,k F F J,k D M F,k F S K,k F S Q,k G M M,k F F M,k M B G,k J B M,k G G D,k J E M,k F B M,k D J O,k K J M,k I D S,k D M I,k E G F,k I M E]), ([P K M Q,P F J K,P G I K,P J Q R,N Q S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k F L R,k F T A,k G E B,k G F B,k G J M,k J O S,k B F Q,k B Q I,k A T G,k A A F,k D G Q,k D O G,k F D K,k D J K,k F D A,k F D S,k B E E,k A T D,k F D L,k A E E,k F K F,k D B A,k G I M,k B E B,k G G R,k G J K,k A K E,k G B D,k D T T,k E I D,k F A B,k L G D,k L B Q,k M B F,k G M L,k D M F,k M B I,k I M B,k B G J,k J G L,k E G B,k B G I,k D J O,k I L G]),
  ([P G I L,N B D G,N D F S,N J M Q,N Q S T,N J M O,P E G J,N D F M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A M,k E S R,k D O G,k E A S,k B T J,k A D R,k B Q Q,k I G F,k J E M,k D J O,k I D S,k I G D,k E G J,k K I E,k K I G,k F B K,k F B Q,k K I J,k J B Q,k D M I]), ([P G I Q,P A B D,P M Q R,N D F M,P D G I,N J M Q],[k A A B,k A A K,k A A M,k M B E,k I K I,k I L A,k D O G,k F D K,k G Q B,k F M J]),
  ([N L O Q,P E G L,P K O Q,P F J K,N Q S T],[k A A B,k A A I,k A A J,k A A K,k A A M,k F E D,k E R T,k D O G,k E A S,k D A K,k G J R,k A D Q,k D A J,k J G A,k F S K]), ([P A B D,N J M Q,N K M Q,P K O Q,P F J K,N Q S T,P G I K,N J M O,P E G J,P F S T,P F M S,P D G J,N A F J],[k A A A,k A A B,k A A I,k A A K,k A A L,k A A M,k M B E,k G M L,k B F Q,k E A F,k E S R,k A J Q,k D O G,k B K S,k B M D,k F A F,k F D K,k G M M,k B T J,k A J R,k B M R,k A E G,k B M Q,k F F F,k F F M,k M B K,k D M A,k E Q E,k M B L,k E F M,k I D A,k D J Q,k M B M,k K K F,k D M T,k I K L,k I L B,k F M J,k G Q B]),
  ([P G I L,P D E G,P E G J,P M Q S,P A D F,N J M Q,P I L Q],[k A A G,k K I G,k J Q F,k I G D,k F J M]), ([P F J K,N Q S T,P G I K,P J Q R,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k B B Q,k M B J,k B F Q,k E S R,k A A F,k B S M,k A J Q,k D G Q,k B K S,k E A S,k F D K,k B M D,k F A F,k F A G,k A T D,k B T J,k F D L,k B S O,k A J R,k B D D,k F B A,k F B B,k G K D,k B T O,k A B J,k F M E,k K D R,k K G S,k G I A,k B S A,k B M A,k D T T,k E F R,k F A M,k M B O,k D E E,k D E F,k D E J,k I D A,k I D T,k E I M,k M B Q,k E F D,k K K F,k E K B,k F E D,k I I S,k G J R])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N J M S,P D E I,P O Q S,P K O Q],[k A A A,k A A J,k A A K,k A A L,k K R K,k B K S,k I I Q,k K L G,k E J B]), ([N A B D,P J M Q,P O Q S,P E L O,P D E F,P E F J,P K O Q,P Q R T,P G I Q,P O R S,P M Q S,N D J M,N K M O,N D F G],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k D E L,k G A B,k D E E,k D E J,k F D I,k A L L,k I D K,k E O I,k I J F,k I J O,k A L K,k J L I,k I D L,k F T O,k D F A,k D I D,k F R E,k A B Q,k F A F,k J M R,k K T L,k I A B,k F K T,k I G T,k K D G]),
  ([N K M Q,P D E I,P A B D,N Q S T,P K Q S,P G I Q,P K O Q,P O Q S,P D E F,P E F J,N D J M,P J M Q,P Q R T],[k A A B,k A A G,k A A K,k A A L,k A A M,k D D R,k J M R,k A L L,k D O G,k F A F,k I G K,k I E J,k F O B,k K T L,k E E E,k B B L,k F G L,k G A R,k J D F,k K B K,k K D L,k D L K,k E J F,k G Q F,k I K E]), ([P B D F,P K M Q,P M Q S,N K M O,P A B D,N A J K,P D F J],[k G O D,k F E T,k D S R,k K D E]),
  ([P D E G,P G L O,N D J Q,N F K L,P M Q S,P D F J,P J K M,N Q S T,P K Q S,P K O Q,P O Q S,P E F J,P Q R T,P E L O,P O R S,N G I L,N I Q R,P G I K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A F,k I D L,k I D M,k I D S,k F D L,k D I D,k E F M,k A F R,k A F S,k A Q B,k G K O,k A B Q,k D K A,k M B S,k F K O,k J M L,k A L R,k M B T,k M D A,k F M R,k M D B,k D K S,k D L K,k J M G,k G E I]), ([N L O Q,P E F J,P Q R T,P J O Q,N D J Q,N F K L,P D F J,P J K M,N Q S T,P K Q S,N G I L,N I Q R,P G I K],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k I Q A,k F E D,k A A F,k E K B,k E R T,k D O G,k E A S,k J M J,k D D K,k D B A,k F D L,k A D Q,k A D R,k F A M,k F D S,k G K O,k F S K,k I E A,k M D D,k J E G,k A S F,k D E E,k D J Q,k D J I,k D K G,k J G A,k J G F,k I D R,k K R K,k G D D,k A M O,k F G D,k G A J,k F A F,k J M G,k J M D,k I G K,k B S A,k D G T,k J F L,k K T L,k K D G,k F K T]),
  ([P J M Q,P D G L,P A B D,N F K L,N Q S T,P K Q S,P I L Q,P F I L,P M Q R,P D E F,P E F J,P F K M,P Q R T,N D J Q],[k A A B,k A A K,k A A M,k D D R,k F O D,k G E Q,k K T L,k D O G,k I G K,k G A R,k F G L,k E E E,k K B T,k K D L,k J D F,k E S E,k D L K,k I K J,k G Q F]), ([N K M Q,P A B D,P K Q S,N F K L,P J K S,P D F J,P E F J,N Q S T,P Q R T,N D J Q,P G I K,N G I O,N G I L,P L O Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k B F Q,k E S O,k E S R,k D O G,k B K S,k E L D,k F A F,k K K I,k E A S,k B T J,k A D Q,k B G T,k D T L,k E Q A,k E Q E,k F S K,k F F O,k J E G,k D M I,k D J I,k I D J,k E D I,k I E D,k J M S,k M D F,k J M O,k F E O,k G A J,k I G J,k D L E,k D L K,k B R D,k E T M,k A E R,k K T S,k F G Q,k E Q Q,k J D Q,k J T D]),
  ([N O R S,P E G L,N F K M,N M Q R,P I L M,N F J Q,N D J Q,P D E F,N E F I,P F G O,N I K Q],[k A A M,k M B E,k E S L,k F E E,k J S T,k K L B,k I M K,k E D I,k J E R,k J O O,k E R R]), ([N E F K,P O R S,P J K M,N F K M,P E G L],[k A A G,k E E A,k J E R,k A A F,k G K R,k E R M]),
  ([N M O R,N F K Q,N E F I,N B D F,N F J Q,P L O Q,N D J Q,N G I L,P E G L,N L M R],[k A A G,k A A M,k D B F,k A A F,k D B K,k E Q A,k E R M,k E Q E,k J O Q,k J E O,k B O G,k D L B,k J T B,k I O S,k B O Q,k E D M]), ([N F I L,P F I M,P K M Q,P J K M,P F I Q,N Q S T,N G L O,N E F I,N I K Q,N D J Q,P I O Q,P A B D,N B D F],[k A A B,k A A K,k A A M,k E D I,k D L B,k D O G,k K L B,k I O R,k I O S,k E S B,k E D M,k K Q A,k K Q J,k K T I,k J D D,k F G L]),
  ([P E G L,N B D F,N Q S T,N G I L,P D E F,N F J Q,P L O Q,P K M Q,P J K M,P F I Q,N G L O,N E F I,N I K Q,N D J Q,P A B D,N F K M,P F G O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k B G R,k F B B,k E S O,k E S R,k A A F,k I D R,k F A T,k E Q O,k B T J,k E O T,k G L A,k E Q E,k K L A,k M D I,k M D J,k G B A,k M D K,k G K R,k K L D,k E D K,k M D L,k I E D,k J M I,k D L E,k E Q A,k J T D,k J T F,k E Q R,k D I A,k L B E,k L B L,k F L B,k K D M]), ([N B D F,P K M Q,N I K Q,N Q S T,P D E F,N F J Q,P L O Q,N G I L,P J K M,P F I Q,N E F I,N D J Q,P A B D,N F K L,N D F G],[k A A I,k D L K,k D K S,k D L A,k I Q B,k J O K,k M D M,k D J Q,k E G G,k L J Q]),
  ([P L O R,P A B D,P B D F,P K M Q,N F J S,P J K M,N Q S T,N F J Q,N E F I,N G K Q,N I K Q,N G I L],[k A A G,k A A I,k A A M,k L J Q,k A A F,k E R J,k K J M,k K L B,k A D M,k E O T,k G L A,k E D I,k D M I,k J O O,k E R R,k F D S,k F M R,k K D E,k G O D,k I E T]), ([N G L O,N F K M,P J K M,P K M Q,P A B D,P B D F,N Q S T,N L O R],[k A A G,k A A I,k A A J,k E G G,k E S A,k E S B,k A A F,k A D K,k A D L,k M D J,k F D L,k A F E,k A G G,k A F D,k A G F,k A E I,k G O D,k F G M,k F M Q,k F M R,k E B I,k L B Q])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F K M,P K M Q,P J K M,N Q S T,P A B D,P B D F,N F J Q,N F J S,N G I O,N I Q R,P G I K,N E J Q,P L O Q,N L O R],[k A A G,k A A I,k A A K,k A A M,k M B E,k M D R,k J O B,k A A F,k F E E,k J I B,k D J Q,k I D L,k E F K,k E F M,k K B K,k K Q J,k F D O,k G K R,k K L D,k D S R,k E F F,k G O D,k J O E,k F M R,k F D A]), ([P A B D,N F J Q,P G I K,N D J Q,N Q S T,P J K M,N I Q R,N E J Q,P L O Q,N G I L,P D F J,N F K L,P J K S,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k E S O,k E S R,k A T G,k J O B,k A A F,k I D M,k E A S,k J I G,k B T J,k A T F,k F B A,k F B B,k F D L,k A S I,k D K G,k E Q E,k J E G,k B O G,k D J I,k J O F,k I D J,k M D G,k E D Q,k I O D,k M D O,k F E T,k K B L,k M D Q,k F E E,k M D S,k A O J,k B A R,k F F B,k J Q B,k K D E,k J O R,k E J J,k F D A,k K D K,k L B Q,k J O E,k E S B,k E F F,k J F O,k I D G,k D J Q]),
  ([N Q S T,P G I K,P J K M,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M B R,k B F Q,k E S R,k B S M,k D G Q,k D O G,k I D M,k E A S,k F D K,k B B M,k D I Q,k D S K,k E D S,k J L I,k B T J,k B S O,k G F K,k A D Q,k B T A,k F K F,k B B L,k F M E,k E Q E,k F S Q,k B R L,k J O B,k B M R,k F B A,k F B B,k B M Q,k M D E,k B O G,k M D T,k J O F,k D E E,k D E J,k I D L,k I D S,k L J Q,k I O G,k E F D,k E F K,k E F M,k E G G,k E K F,k K K I,k B M L,k I Q Q,k J O K,k K Q J,k D E S,k D G E,k K B K,k F Q Q,k F J L,k K T I,k K T J,k K Q A,k B Q L,k J O E,k B L G,k D T M]), ([P F K M,P E L O,P Q S T,P D E L,P J Q S,P B D K,P K M Q,P J M O,P O R S,N F J S,N F K L,N D J Q,N F J Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A F,k A D S,k A S S,k F D L,k I O D,k I F O,k J Q B,k E J J,k I J O,k F T Q,k I B G,k A F O,k F J B,k D F R]),
  ([N I M O,N F J S,P J Q R,P J K M,P Q S T,P K M Q,N A B D,N F K L,N F J Q,N L O R,N E G I,N E F I],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k B Q S,k G L D,k J O S,k E F F,k D E J,k F B S,k A L L,k D G Q,k D D T,k F D K,k F E E,k B Q R,k J L I,k A T M,k J O E,k A L K,k F K G,k B T A,k B D Q,k D I D,k E F E,k J O L,k K M O,k D F A,k K M M,k E F K,k E K I,k J M B,k A T A,k M E B,k J M F,k F T K,k G K R,k D F R,k E G L,k J A L,k F I T,k G O R,k I B J]), ([N F J Q,N I K Q,P F I K,P J K M,P B D F,P J Q R,P Q S T,P K M Q,N A B D,N L O R,N E G I,N E F I,P F L Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k J O S,k B D M,k A A F,k D E F,k D E J,k B S M,k D G Q,k E I G,k F B A,k F E E,k D S K,k B B L,k F D L,k B T B,k F K E,k B T D,k I K B,k F Q F,k M E D,k B L T,k J O R,k K L D,k F T K,k E J O,k G S K,k I E O]),
  ([N I K Q,P K M Q,N L O R,P Q S T,P J K M,P J Q R,P D E F,P F I K,P B D F,N E G I,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k B Q S,k B A L,k A M F,k A A F,k D E F,k D E I,k D E J,k D B L,k D G Q,k I D R,k F A T,k F E E,k B Q R,k A T B,k F D L,k I D T,k E E J,k F K F,k G I J,k E I J,k M E E,k A L R,k I O D,k B J F,k F M E,k D I Q,k B B Q,k G J K,k G J T,k E J J,k G K B,k I J F,k K I E,k A T A,k E F E,k E K I,k K M E]), ([P I K Q,P D E I,P J Q R,P J K M,P G I K],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k M B E,k J O B,k A A F,k D G Q,k F D K,k F D L,k F K F,k F M E,k I M S,k D I Q,k E I D,k G J K]),
  ([P F J Q,P D E L,P B D K,P K O Q,P Q S T,N E G I,P G I O,P E L O,P I L Q,P M Q R,P D E G,P O R S,P M O R,P M S T,P J Q R,P D E F],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M B E,k B E E,k G A M,k E E R,k D G Q,k I I S,k B K S,k B R J,k D A A,k D D T,k F D K,k B E B,k E D S,k A T D,k B R B,k F M F,k D D G,k G J S,k J Q L,k G G T,k B B Q,k A B I,k F T I,k E F R,k G K B,k G K D,k I J F,k M B Q,k F K D,k G O S,k E F E,k F I M,k K L F,k I A Q,k E K I,k J A G]), ([N J M O,P B D K,P K O Q,P D E L,P E L R,P M Q R,P O R S,P E F J,P A E F,P M S T,P G I O,P E L O],[k A A G,k A A K,k A A M,k M B E,k J M B,k I I S,k F D K,k F K O,k G O T,k K R L,k F J D,k J A G,k I B Q]),
  ([N A B D,N L O R,P J K M,P J Q R,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M E A,k B F Q,k A T G,k A A F,k D E D,k D E E,k D E F,k D E J,k B S M,k D B L,k A L L,k D G Q,k I D M,k E A S,k F D K,k F E E,k D D T,k A T F,k F D L,k G A A,k I D L,k I D T,k M E G,k A L K,k D E L,k F K E,k B T B,k E I J,k E I M,k B M R,k E I G,k D F A,k M E F,k B T D,k B M Q,k I K B,k B T O,k F A F,k F A I,k K K I,k E F M,k F A M,k F A B,k D D I,k E K B,k J M R,k I J O,k A F B,k F R G,k A F A,k K L S,k E F K,k M E I,k B D D,k J O D,k J O F,k D S K,k E D S,k D I D,k E F E,k E J B,k F Q F,k A B Q,k K L R,k E K I,k M E J,k F T Q,k A F M,k I A B,k D F R,k I G S,k F I T,k K D I,k I B I,k J A G]), ([P E L O,N A J M,P G I K,P O R S,N D J S,P I L O,N D J M,N F J Q,N D J Q,P K O Q,N K M O,P A B D,P D E L,N F M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k I J F,k I J O,k I O G,k I I F,k E T A,k J M K,k A A F,k I D M,k F A B,k B D O,k G Q G,k E M S,k E R T,k G Q F,k A D I,k G F G,k B D K,k B J S,k A E A,k D K S,k G O Q,k B B L,k D M A,k J F J,k J M G,k D L K,k D F S,k G Q I,k I Q D,k J D E,k I G K,k K L S,k E E D,k J F L,k J F M,k J D O,k A I B,k I D L,k D O T,k E F K,k G L T,k I Q K,k D F G,k E J B,k I A D]),
  ([N K M O,P D E L,P A B D,N D J Q,P J K M,N F J Q,N L O R,P G I K,N D J S,P K O Q,P Q S T,N F J S,P J M O],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k L G D,k B Q L,k J O B,k F D I,k A L L,k E A J,k E L B,k F A B,k F E E,k J O T,k I R D,k A I J,k F O A,k K D K,k D S K,k J L I,k G D A,k A D I,k E Q A,k J E G,k G O E,k M E L,k D J I,k A T A,k E K B,k I D J,k E K I,k I R A,k J O Q,k K K I,k E D K,k D O A,k G L D,k K M E,k K M M,k I O R,k D L B,k F F A,k G O D,k K F M,k D S T]), ([N E L O,N M O R,N D J Q,N M Q S,N B D I,P I L O,N L O R],[k A A G,k A A I,k A A J,k M B E,k A R R,k A T A,k D Q G,k A A F,k E K B,k D K D,k E K I,k E J O,k F D L,k I R A,k G T K,k D O A,k I R B,k K M M,k E I Q,k I M T]),
  ([P G I M,P I R S,N M Q S,N D J Q,P G L O,N B D F,P G I K,P L R S,N F J Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k A T M,k J O E,k A A F,k D G Q,k D O G,k I D M,k F A G,k J L J,k E A S,k A T L,k K M M,k F D L,k A D R,k D E L,k B D D,k L S G,k I O B,k A A T,k J L I,k J E G,k F I R,k B I F,k D R F,k E F E,k D J I,k B I E,k G T G,k G S M,k I D J,k I Q G,k D Q D,k E D J,k J F O,k I E D,k I M L,k D L F,k K B G]), ([P L R S,N B D I,N D J Q,P G I K,N A J K,N M O R,P B G M,N M Q S,P G L O,N B D F,N F J Q,N F J S],[k A A B,k A A G,k A A J,k A A K,k A A M,k M B E,k A A F,k I D M,k D J G,k B J S,k F D L,k D K S,k B D D,k K B O,k J L I,k B I D,k E R A,k M E Q,k A F L,k E Q G,k G O F,k I R B,k D F Q,k G T L])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P D E L,N F J Q,N D J Q,P G I K,N F J S,N L O R,P A B D,P J K M,P Q S T,N D J S,P K O Q,P J M O],[k A A B,k A A G,k A A J,k A A K,k A A M,k M B E,k B Q L,k M E M,k J O B,k A A F,k I D M,k F E E,k J O T,k B T L,k E A L,k F D L,k G K R,k J L I,k G L D,k F M Q,k J Q B,k E B L,k E J O,k E Q A,k G O E,k A I S,k I E L,k L M G,k M E O,k I O I,k J O L,k D K S,k I O G,k D R K,k E G L,k E R T,k M E R,k E S F,k J K K,k J T I,k A I B,k I Q G,k I D L,k G T E,k D O T]), ([N M O R,N B D F,P B E G,N D J Q,N G M O,P G L R,P F G L],[k A A J,k E G L,k J T I,k E S G,k G T E,k I Q G]),
  ([N B D F,P G L O,P A B D,P J M O,P O R S,N D J Q,P G L R,N F J Q,P G I K,N D J S,P I L R,P K O Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k D L I,k J O B,k A A F,k D O G,k I D M,k E A S,k I E E,k B J S,k F D L,k A D Q,k A E A,k D K S,k D K T,k B D D,k B B L,k F S O,k G J B,k J S R,k J O L,k J L I,k J L M,k D L K,k J F J,k B O J,k D M A,k I Q D,k J D F,k D J I,k J S O,k K M G,k I M K,k J D O,k J F L,k J F M,k D J Q,k I D L,k D O T,k E F K,k M E T,k I Q K,k F O A,k G K R,k E J B,k E E A,k I J Q,k G Q I,k G Q G,k G L T,k I A D,k D F G]), ([P M O R,P G L O,P G I K,P O R S,P Q S T,N F J Q,P I L O,P A B D,P B D F,P J K M,N E K O,N F J S,P J M O],[k A A B,k A A G,k A A I,k A A J,k A A M,k G K R,k K D K,k F O A,k G K B,k J O B,k A S O,k A D I,k G Q F,k B B Q,k D K M,k G O D,k D S K,k A G J,k D S T,k F F A,k J F O,k J F Q,k K F M,k D J Q,k D K A,k K M G,k I D G,k I I E,k E F K,k E J B,k J O F]),
  ([N L R S,N F J Q,P A B D,P Q S T,P G I K,P J K M,N F J S,P J M O,N D J Q,N D J S,P K O Q,N L O R],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k B Q L,k M E S,k J O B,k A A F,k D O G,k E S F,k F B R,k F E E,k J O T,k D B D,k F D L,k A D Q,k B K D,k B O J,k D S K,k B J T,k B O F,k F D T,k G S Q,k M F A,k A S F,k F F A,k D K G,k I O E,k M F B,k F A B,k F M Q,k J Q B,k G O D,k A G F,k D S T,k J E R,k J E S,k K F M,k D J Q,k D K A,k K M F,k I D G,k L Q G,k E F I]), ([P B D F,N F K M,P L R S,P Q S T,P I L M,N I K Q,P A B D,N A J K,P D F J],[k A A M,k G O D,k F F A,k E A L,k D S T,k I F A,k G O E,k K F M,k D O A,k K M E]),
  ([N M O R,P L R S,P G I K,N D J Q,N F J Q,N F J S,N L O R,P Q S T,P A B D,P F L R,P J K M],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k J O B,k A A F,k D B S,k I D M,k F A B,k E A S,k E A L,k E R M,k F B E,k F D L,k F A F,k B D D,k F M Q,k G F F,k J Q B,k G L D,k D S K,k G O E,k J E G,k K B I,k M F E,k D J I,k D K T,k I M L,k J O L,k E E L,k D R K,k I Q G,k M E R,k G T I,k D R I]), ([N F K M,N B D F,P J K M,P Q S T,N D J Q,P F I M,P I L O,P L R S,N E F I,N K M O,P F G L],[k A A J,k A A L,k J M I,k J M G,k D L B,k E D J,k E R T,k I O R,k K K I,k K M M,k G L D]),
  ([N B D F,P I L O,N D J Q,P D E F,N D J M,P J K M,P Q S T,P F I M,P L R S,N E F I,N K M O,N D E L,P K O Q,N F J S,N F K L,N D F G],[k A A I,k A A J,k A A L,k D L K,k D K S,k D K L,k I Q D,k K B O,k M F G,k A R B,k I G K,k I Q B,k A R D,k K K I,k J F L,k E R T]), ([N F J Q,P J M O,P A B D,N D J Q,P J K M,P Q S T,P G I K,N L O R,P J S T,P J O Q],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k B Q L,k A M A,k B E A,k A T G,k J O B,k D O G,k I D M,k F E E,k B Q J,k A L O,k B B S,k J M J,k A T F,k E A L,k A D R,k F G L,k B D L,k D S K,k E D S,k J L I,k F A M,k I G L,k B B L,k E Q A,k J E G,k D J I,k G A R,k I D J,k I D R,k M E S,k M F D,k D K L,k J K L,k B F G,k J B T,k A O Q,k M F F,k F O A,k G K R,k K D K,k K L D,k A D I,k E D K,k G O E,k M F I,k F F A,k G O D,k G Q F,k D S T,k I I J,k K F M,k D O A,k K M E]),
  ([P J M O,N L O R,P J Q R,P G I K,P J K M],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k M B E,k M E A,k M E K,k A A F,k B S M,k D O G,k F D K,k F E E,k D D T,k F D L,k B S O,k F G G,k B T B,k B T D,k M F J,k F M E,k D I Q,k B B Q,k G J K,k G K B,k F A B]), ([N G L O,P I L O,P L R S,N D J Q,P G I K,N B D I,N K Q S,N L O R],[k A A J,k B G S,k E A E,k E R T,k B I A,k I R A,k A K R,k D O A,k I Q I,k K M E]),
  ([P I L R,N B D G,N D J Q,P G I K,P L R S,N K Q S],[k A A G,k K M E,k G G G,k I Q I,k D M A]), ([P I K Q,P D G K,N K M O,N D J Q,P G I K,N E J Q],[k A A I,k A A L,k B G J,k J G T,k B M D,k B G I,k D J O,k I Q L,k I M Q,k E G B]),
  ([P G I L,P D G K,N K M O,N D J Q,P L R S,N K Q S,P Q R T,P F J M,N B D G,N J M O,N L O R,P E G J,N D F M],[k A A A,k A A B,k A A I,k A A J,k A A K,k A A L,k M B E,k A K A,k E T A,k D O G,k D E B,k A K E,k A D R,k I G F,k J E M,k D J O,k I D S,k I G D,k E G G,k K I E,k F B K,k I M F,k K I J,k D M J,k G K D,k K J T,k F A F,k I L G,k I M B,k E G B]), ([P F J Q,P L R S,N J M O,N L O R,N K M O,P A B D,P G I K,P Q S T,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M B E,k F E R,k B F Q,k E A F,k E S R,k E S S,k A T G,k D O G,k F A B,k B R J,k E A S,k D D T,k F E E,k D S K,k D S O,k A T D,k B T K,k G I R,k F G G,k F M F,k K G B,k G J T,k G I D,k G M M,k F F G,k D T T,k E F R,k G M L,k D M F,k M F M,k M F Q,k D O A,k E Q A,k I I J,k I J L,k F M I,k G Q B])
]
private def rs19 : List (List Lit × List Cid) := [
  ([P L R S,P B D F,P A B D,P Q S T,N J M O,N L O R,P G I K,N K M O,P J Q R],[k A A A,k A A B,k A A G,k A A K,k A A M,k M F R,k E K R,k E A S,k J O B,k F E K,k B D D,k D S K,k J L I,k F E O,k F F A,k E Q A,k J M E,k D S E,k K M E,k F M T,k K F M,k G O D,k D S T]), ([P K Q S,P B D F,P A B D,P Q S T],[k A A B,k A A K,k A A M,k E A S,k F M T,k G J T,k G O D,k D S K,k D S T,k F F A,k K F M]),
  ([N F J K,P G L O,P O R S,N J M O,P G I K,P A B D,P B D F,P Q S T,P J Q S],[k A A B,k A A G,k A A I,k A A K,k M F T,k D I Q,k D S K,k A D L,k F M G,k F E O,k I D R,k J O B,k J M B,k J M D,k K M G,k A M O,k E F K,k D J Q,k I D L]), ([P E G L,P F J K,P O R S,P G L R,N E K O,P G L O],[k A A I,k A A K,k J K G,k D K J,k G J S,k A I I,k J G A]),
  ([P B D F,P A B D,N J M O,P G I K,N K M O,P J Q R,P Q S T,N L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M F T,k M F S,k B F Q,k B S M,k D O G,k B M A,k F A B,k E A S,k F D K,k F E E,k E S F,k F B R,k A T D,k A D Q,k A D R,k F G G,k F A M,k B T A,k B K D,k B O J,k G I I,k G I J,k F S Q,k I E A,k M G A,k B J D,k B J B,k A S F,k B D D,k F E M,k B I R,k D T T,k E F R,k D K G,k F M E,k K D R,k I O E,k G M L,k F F F,k M G B,k D M F,k D J Q,k M F O,k I D A,k I G D,k K M G,k K I E,k E F K,k D M A,k I I G,k I J I,k F M I,k G Q B]), ([N E G L,N F K O,P F G L,N F J K,N J M O,P G I K,N L O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k M B E,k A M M,k E G G,k E D S,k J L I,k D J Q,k B K S,k F E E,k D J L,k J M A,k J M D,k I D L,k G A J,k E F E,k K R L,k K L F,k J S O,k E G K]),
  ([P G L O,N B D F,N E F I,P F G L,P Q S T,N D J Q,P D E F,P D F K,N D J S,P E F J,N F K O,P E G L,N K M O,N J M O],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M B E,k A G E,k J F L,k J G D,k J M D,k B K S,k E A S,k I M K,k J D A,k G A K,k J S Q,k J S R,k K S M,k E R A,k E S F,k K B E,k K L F,k D L F,k E D J,k I E D]), ([N L O R,P G I K,P J K M,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M E A,k M E K,k M F K,k B F Q,k A T G,k B S M,k D G Q,k D O G,k I D M,k B K S,k E A S,k F D K,k F E E,k D D T,k A T F,k G F K,k A A T,k A D R,k F G G,k E T K,k B T B,k B L G,k F I T,k I O B,k G K R,k B T D,k B L S,k A F Q,k J E G,k M G D,k F G L,k F A M,k D J I,k A E E,k D K S,k D L A,k I D J,k G T B,k I B M,k E D K,k B B L,k E D S,k J L I,k D L K,k G A R,k E Q A,k I Q D,k K B Q,k M G E,k M G F,k B K B,k E R T,k E S F,k K K I,k M F G,k I Q B]),
  ([P O R S,P F I O,P I O Q,P J K M,P Q S T,P D F K,N D J S,P L O R,N L M Q],[k A A A,k A A B,k L B G,k E S O,k G L D,k K T S,k J M T,k J D E]), ([N B D F,N L M Q,P E G O,P I O Q,P J K M,P Q S T,N D J S,P L O R,N D J Q,P K R S,N D F I,P B G I,P G I K],[k A A G,k A A I,k A A K,k A A M,k M B E,k D L E,k G S I,k G S G,k A T O,k J D G,k M G I,k A I I,k E S L,k J E G,k J I L,k J S T,k D J I,k I M K]),
  ([N F J K,P L R S,P I L Q,N D J Q,P E G O,P M R S,P I L M,P F I L,P L O R,P Q S T,P J K M,P K R S,P B G I,P G I K,P A B D,P J Q S],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k B B I,k I O Q,k G S J,k B T E,k D S K,k E M A,k G S G,k D B M,k D G Q,k D O G,k F D K,k B B G,k F T G,k B T D,k A I I,k B O G,k A A T,k B F F,k J O O,k F G L,k J E G,k F J B,k M G J,k D J I,k A D K,k F E O,k F E T,k M F T,k I M M,k J M O,k K D A,k K T T,k A M R,k E S L,k J J E,k J K J,k J S T,k I B K,k J E S,k K D F,k J K F,k I O D,k F A F,k F O B,k K D L,k G Q F,k I K G]), ([P L R S,P A B D,N D J Q,P E G O,P I L Q,N I K Q,P L O R,P B G I,P G I K,P J K R,P Q S T,P J K M,P I L M,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k E A F,k E S O,k E S S,k G S G,k D O G,k B R K,k E L I,k F A T,k K L A,k K L B,k B T K,k A I I,k F D T,k J E G,k D J I,k I D J,k E D I,k M G K,k A J Q,k B B Q,k B D D,k F M B,k G J Q,k G J T,k K D Q,k G S I,k A K F,k G M M,k K T T,k F F F,k D M T,k E S L,k I K L,k J K F,k J K J,k I L M,k F A F,k F M J,k G K D,k G Q B,k I K S]),
  ([P F J K,P E G L,P Q R T,N D J Q,P D E F,N D J S,P G L R,P J K R,P K R S,P J K M,P M R S],[k A A B,k A A I,k A A K,k A A L,k A A M,k M B E,k G E E,k K D Q,k B B Q,k G J Q,k B Q K,k D O G,k I D S,k J K I,k D E B,k A K E,k J B S,k J K E,k B T J,k A D R,k D E E,k B K F,k I E A,k J G I,k A S F,k D K G,k I L M,k F A F,k F M J,k G K D,k G Q B,k I K S]), ([P E G L,P Q S T,P J K R,P J K M,N D J Q,P L O R,P G I K,N E J Q,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k B T E,k B Q K,k E S O,k A T G,k A A F,k D B M,k D O G,k I D M,k I D S,k B R K,k D D T,k F D K,k B T D,k B T J,k A T F,k G I Q,k J I B,k J I G,k A D M,k D E E,k D J O,k D J S,k A S I,k D R T,k D K G,k D M F,k D M I,k F G L,k J G T,k J E G,k J E M,k B M R,k K L B,k D J I,k B G R,k E O T,k E Q E,k F B D,k D R E,k I D J,k E Q O,k K L A,k J D K,k M G L,k E D I,k F D T,k B J O,k E Q F,k E S F,k I E D,k J T A,k B J T,k B K E,k J K I,k M G M,k I M K,k I Q O,k D S K,k E D S,k J E R,k M G J,k G A R,k F E O,k K D F,k J M M,k J K E,k I O D,k F A F,k F O B,k K D L,k G Q F,k I K G]),
  ([N F J K,P G I K,P L O R,P D E G,P Q S T,P J Q S],[k A A B,k A A G,k D I Q,k J L I,k F M G,k L J Q,k J O B]), ([P I K Q,N A F J,P D G J,N G K L,N K M O,N D J Q,P G I K,N E J Q],[k A A I,k A A L,k M F O,k E I D,k D M F,k I M S,k G M L,k D E F])
]
private def rs20 : List (List Lit × List Cid) := [
  ([P A B D,N K M O,N D J Q,P Q S T,P F J M,P D E G,P I O R,P E G J,N D G I,N G K L,P F M S,P B D F,P D G J,N A F J],[k A A J,k A A L,k A A M,k M B E,k F E O,k F F F,k G M L,k B Q E,k F D K,k A K E,k I G D,k D M D,k D M F,k K I I,k K J K,k G K D,k I L G,k F A F,k E G B,k I M B]), ([P G I K,P J K M,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M E A,k M G G,k B F Q,k E I A,k E S O,k E S R,k A T G,k A A F,k A L L,k D G Q,k D O G,k B R J,k E A S,k F D K,k D B M,k A T D,k B T J,k G I Q,k F D L,k A L K,k A D Q,k B T A,k F K F,k G I J,k F S Q,k B J B,k M G O,k D T T,k E F R,k D J Q,k M G Q,k B B Q,k B D D,k B D F,k G J K,k G J T,k I O T,k A K F,k F M E,k F T F,k K D R,k B E B,k E I D,k K T T,k A E G,k M G R,k D D Q,k E K J,k F D E,k K L B,k L J Q,k I E F,k M G S,k D E F,k D E K,k D F A,k M B F,k I D T,k D B I,k D I K,k E I M,k F D T,k G M J,k J Q F,k G J Q,k F I M,k A K O,k J A F,k I G D,k I A O,k K I G,k F A F,k G K D]),
  ([P E L M,P D K Q,P B D F,P I K Q,N B J Q,N F K M,P D E L],[k A A L,k I E S,k I F G,k A K J,k I B B,k I B F,k B B D,k A E D,k A J M]), ([P L O R,P B D F,N A B D,P F G K,N F J S,N F J Q,N D J Q,P K M O,N M Q R,N B J Q,P I K Q,N K Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k E O D,k E S O,k A A F,k D E E,k D E J,k D E K,k F O I,k K T T,k F D L,k I D S,k E K J,k J Q B,k E G F,k J A J,k M I A,k E J R,k E J S,k L A O,k I Q O,k J O J,k K B M,k D E S,k D R T,k I S E,k K J M,k I B E]),
  ([N B D F,N A B D,N B J Q,P I K Q,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k D E L,k D E M,k D E Q,k E O D,k A A F,k D E D,k I E B,k I O O,k G A A,k I D R,k E D F,k D G R,k E E G,k G M A,k I F J,k I B F]), ([N E L M,N A B D,N B J Q,P F G K,N F J Q,N D J Q,P K M O,P J K M,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k E J S,k E O D,k A A F,k D E D,k D E E,k F A F,k A S S,k D I L,k E J O,k E J R,k G A A,k I D R,k I D S,k J O S,k G K R,k K T G,k A B T,k E E G,k E G F,k E D S,k J L I,k E K E,k I Q E,k J O J,k F K T,k L J Q,k D E Q,k E B O,k M I B,k K J M,k K B L]),
  ([N A B D,P I K Q,N B J Q,N F J Q,N D J Q,P K M O,P J K M,N M Q R,N G K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k M I D,k E O D,k A A F,k D E J,k F O I,k F D L,k D R S,k J Q B,k M I E,k I F G,k M I A,k A L J,k A L I]), ([N L O R,N E F G,N F J Q,N F J T,P F I Q,N D F K,N D J Q,P E G I,N K Q S,P K O R,P J K M,P K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k M B E,k D T A,k E O D,k A A F,k D J I,k F E E,k D B D,k F D L,k I M K,k G K R,k F D T,k J Q B,k F D O,k D G G,k M D J,k L A L,k F J J,k D J Q,k K F K,k I E Q,k I M O,k E G L,k K J Q,k J O L,k D S A]),
  ([P B D F,P E L M,N F J Q,P J K M,N G I K,P I L M,P A B D,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M B E,k E K R,k E O D,k A A F,k A D K,k A D L,k B L Q,k E F A,k E O I,k E O J,k E O L,k E O R,k F D K,k F E K,k F D L,k F R O,k J O S,k D S B,k B T M,k F M Q,k J Q B,k D S K,k B B E,k J O M,k G O D,k L M G,k F E T,k F F A,k B B D,k E O O,k D K K,k K B R,k K D D,k I M K,k M I G,k J E S,k D K A,k I M S,k J J D,k K B S,k D A F,k L A O,k F D T,k E R Q,k J E R,k K I S,k D J Q,k I M O]), ([P D E G,N F I K,P F G K,N B D F,P L O R,N D J Q,N B D G,N D E L],[k A A L,k A A M,k A G T,k D M G,k D M I,k J L K,k K J M,k D K S,k I O K]),
  ([N D E L,P F G K,P K M O,P J K M,P A B D,N B D F,P L O R,N D J Q,N B D G,P I K Q,N F J Q,P I O Q,P I L M,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k A G I,k E S O,k A A F,k D K K,k D B M,k D O G,k D L O,k F D L,k J Q A,k J T F,k J Q B,k D L K,k I M K,k J E S,k J I M,k D K A,k I O A,k A R S,k J O Q,k D L B,k I O O,k M I J,k D J Q,k J E R,k E R Q,k K T G,k L A O,k F G L,k J D G]), ([N D E G,P G O R,N D J Q,P D E F,N E F O,N F K M,P G L M],[k A A I,k A A M,k D J Q,k D J S,k J E R,k A M R,k I M K,k J S T]),
  ([N F G L,P F G K,N D J Q,P L O R,N E F G,N B D F],[k A A M,k E B O,k D K S,k K J M,k I O K]), ([N E F G,P L O R,N B D F,N D J Q,P I K Q,P E G I,P K M O,P J K M,N M Q R,P E L M,P A B D,N B D G,N F J Q,P I O Q,P I L M,P J R S,N G K L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k E B M,k A A F,k D J I,k D B M,k D O G,k M I M,k F D L,k I D R,k M I K,k F G K,k J O K,k J Q B,k I O F,k I O G,k J A S,k E R R,k A O L,k D B F,k J L K,k G K R,k I O O,k E S L,k G S D,k M I L,k D Q B,k I D S]),
  ([P D E G,P L O R,N D J Q,P D G K,N F I K,N B D F,P A B D,P E L M,P K M O,P J K M,N M Q R,P E F L,P I K Q,P D G I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k A G Q,k E O D,k A A F,k D O G,k I D R,k I M S,k F F O,k D J M,k J F A,k E M L,k E M O,k E M Q,k G K R,k K T G,k L A O,k I O F,k E O B,k F G L,k M I J,k J D K,k E K K,k J I S,k I M Q]), ([P L O R,N B D F,P I K Q,N E J Q,N D J Q,P A B D,P E L M,P K M O,P J K M,N M Q R,P D G I,P E G I,N F J Q,P I O Q,P I L M,P J R S,N G K L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k E O D,k A A F,k D K F,k D B M,k F F O,k G B T,k D M F,k M I O,k A M E,k G A A,k J E K,k J G R,k D J L,k E K L,k M I Q,k D J Q,k J F B,k J I B,k I M S,k D Q J,k G S B])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P G O R,P F G Q,P D F G,P O R T,P A B D,P I K Q,P J K O,P O R S,N G K Q,N G K R],[k A A A,k A A B,k A A G,k A A K,k K K A,k B J M,k E O D,k D O G,k K T J,k G D G,k F G L,k K Q L,k J D B,k K K E]), ([P E L M,N B J Q,N D J Q,N G K L,N E J Q,N F J Q,P J K M,P J R S,N G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k M B E,k B G B,k B K R,k E K R,k E O D,k A A F,k B G F,k D T K,k E F A,k E O I,k E O K,k E O L,k E O R,k B K Q,k E O T,k F D L,k B Q O,k D A A,k B M B,k M I F,k B O K,k M I I,k M I R,k D B D,k F E E,k F D T,k G K R,k D A F,k E M L,k E Q G,k E R M,k F D O,k I R B,k J I F,k J O R,k D K B,k D L D,k I M S,k I O O,k J F A,k J F B,k E D E,k J L K,k D J L,k D K S,k G A A,k D O O,k E B M,k F I A,k G D K,k I O K,k D F E,k B J O,k E D A,k M I S,k E B T,k I O M,k B K I,k B A E,k E G Q,k I F I,k G T J,k F F T]),
  ([N G L M,N F K R,P G O R,N D J Q,N B D F],[k A A B,k A A G,k A A I,k A A K,k A A M,k A A F,k D O G,k E A S,k E G F,k E K L,k A D R,k I D S,k I E B,k I O B,k D J S,k D L A,k J E K,k J I L,k J S T,k D J I,k I M K]), ([N B D F,P F O R,N D J Q,N G K L,N D J S,P L O R,N B D G,N M Q R,N F J Q,N E L M,P G O R,P K R S,N F K L],[k A A A,k A A B,k A A G,k A A I,k A A M,k D M F,k E J S,k D L K,k E O D,k J D K,k J D G,k M J A,k A Q S,k I Q O,k J O J,k D J R,k D M I,k D K S,k K J M,k I M Q,k I O K,k J I S,k E B M,k D J M,k G A A]),
  ([P J K M,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M G T,k B K R,k B Q I,k E K R,k E O D,k A A F,k D G Q,k D O G,k F D K,k D T K,k E O I,k E O J,k E O M,k E O R,k B K Q,k K I A,k F D L,k A D Q,k F K F,k I E F,k G L A,k K S I,k F M Q,k F T K,k G J K,k F S Q,k E O T,k D F R,k B B M,k D I Q,k D S K,k F I T,k B B L,k F M E,k J Q B,k M I F,k M I T,k F F O,k A R O,k A S S,k D Q F,k E J O,k E J R,k E J S,k D K B,k G O O,k G K R,k K T G,k L A O,k J O O,k I M S,k E K E,k E O B,k E S L,k F G L,k M J B,k A A R,k F E K,k F E T,k G O D,k D S B,k F I F,k K B S,k J J B,k K I O,k D F F,k D M I,k G S T,k I E T,k E G F]), ([N F J Q,P K R S,P L O R,P B D F,P Q R T,P J Q R,P A E G,P D E G,P L M Q],[k A A A,k A A B,k A A G,k A A K,k A A M,k M B E,k M J D,k B K R,k E K R,k E O D,k E S M,k A A F,k D G Q,k I D S,k B R J,k E A S,k D E B,k E A M,k B K Q,k A T B,k F O I,k G L K,k F K G,k E G F,k B D D,k G I D,k J O J,k D S K,k J L I,k K I D,k D G E,k D R T,k L J Q,k D R S,k K J M,k J O B,k E E T,k K I O,k F L G,k G M K,k I M O,k F I T,k K I T,k K O I,k F J L,k K B L,k K B S,k M I B,k D S B,k F E K]),
  ([P A B D,P I O R,N E G K,N G J K,N J K M,P K R S,N D G I,N G K L,P F S T,P B D F,N A F J],[k A A G,k A A K,k E A A,k E F S,k A Q R,k D Q A,k F F M,k A A F,k G M L,k G M O,k E G F,k D M A,k D M F,k I G A,k K I B,k J B O,k E I I,k J I T,k G S S,k D F I]), ([P I K Q,N B F Q,N G K M,N G J K,N J K M,P K R S,N G K L,P F S T,P B D F,N A F J,N D J Q,P D E G,P L O R,P G I Q,P G I K],[k A A B,k A A G,k A A I,k A A K,k M B E,k B G I,k I Q I,k E R B,k G F S,k G G A,k A A F,k I M Q,k K T T,k E K J,k F D E,k M J F,k D E F,k D E K,k D E R,k I D T,k I S I,k I A L,k E I I,k I A M,k I F E,k D E T]),
  ([N E L M,P L O R,P D E G,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k M J D,k B K R,k E K R,k E O D,k E S O,k A A F,k D B M,k D G Q,k I D S,k E A S,k F D K,k E A M,k E A O,k B K Q,k A T B,k D I L,k D Q F,k E J M,k E J R,k E G F,k F K F,k D A A,k G I J,k A D A,k A F F,k L A D,k L A O,k I G A,k E J S,k B J B,k K I L,k K I M,k M J E,k D T T,k E F R,k B E E,k F M E,k F T F,k K G S,k B E B,k G M Q,k G M T,k G M I,k E E T,k F I M,k G G A,k B M Q,k E F M,k M J G,k L J Q,k A T J,k G G B,k E I I,k I D T,k D E F,k D G D,k F F M,k G M L,k D M F,k D M I,k J B O,k G J B,k K J M,k F D E,k I A R,k J I T]), ([N I K Q,P L O R,P J Q R,P B D F,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k M J D,k L J Q,k M J I,k E K R,k E S O,k E S R,k D B M,k D G Q,k I D S,k B M R,k B R J,k E A S,k E L I,k F A T,k F B A,k J L I,k I F O,k A T B,k B T J,k F B D,k A T E,k F K F,k B D D,k D E J,k D K K,k E G J,k F M B,k G I D,k G I O,k A K F,k K G S,k B K A,k D T T,k F F M,k I L I,k G M L,k A R A,k D M F,k K J M,k J B O,k I L G,k J J A]),
  ([P G I L,P A B D,N E G K,P B D F,P J Q R,P L O R,P G L O,P I K Q],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k M B E,k M J D,k E K R,k E S O,k A T J,k J L I,k A A F,k D B M,k I E F,k E G E,k F D K,k E A M,k A T B,k G J B,k J O K,k A T Q,k G I J,k F D E,k F M E,k G I O,k B J A,k K I B,k F B G,k L A D,k L A O,k K G S,k M J F]), ([P E G I,P F I Q,P B D F,P A B D,P L O R,P G L O,P D E G,N D J Q],[k A A A,k A A B,k A A M,k M B E,k I M O,k E O D,k F D K,k K I T,k I D A,k K D D,k F E T]),
  ([P L O R,P D E G,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k M J D,k M J I,k M J J,k B K R,k E K R,k E S R,k D B M,k D G Q,k I D S,k E A S,k F D K,k I F O,k B K Q,k A T B,k B T J,k F K F,k D E J,k D K K,k G I J,k E G J,k F E K,k B J B,k B K A,k D S B,k D T T,k I M R,k B B E,k A R A,k K J M,k M J L,k I M Q,k E E T,k M J K,k I Q I,k J O B,k D M A,k F M E,k G M L]), ([P G I K,P I K Q,P J Q R,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A K,k A A M,k M B E,k B G J,k B F Q,k J O B,k D O G,k F D K,k B G I,k A T D,k F G G,k F M E,k G I J,k I Q I,k B J A,k D M A,k D T T,k G M L]),
  ([P I K Q,N G I L,P A B D,P J Q R,P D E G,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k M B E,k M J D,k M J O,k M J M,k B K R,k E K R,k E O D,k A A F,k D O G,k B M D,k E A M,k I F L,k D T K,k E F A,k F E E,k B K Q,k F E K,k D B D,k F D L,k F G G,k A G Q,k F F O,k I D A,k D S B,k F D T,k B T M,k I M O,k I M S,k F E R,k F E T,k F F A,k B B E,k J O M,k K B R,k B B D,k E I E,k L A A,k F F D,k K D I,k E G L,k F D O,k I I B,k L A L,k D M M,k K F K,k K J Q]), ([P D G I,N I K Q,P B D F,P A B D,P M R S,N E G I,P I O Q,N D J Q,N J K M],[k A A B,k A A G,k A A K,k A A M,k I Q K,k A A F,k I F T,k B M R,k E A S,k E F K,k E F F,k E F I,k B M Q,k K L D,k K M F,k E F M,k F D O,k M F T,k K O O,k K Q J,k J B L,k K B K,k F F M,k F E T,k K G R,k D S K])
]
private def rs22 : List (List Lit × List Cid) := [
  ([N G I L,P A B D,P B D F,P J Q R,P D E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k M J D,k M J M,k M J Q,k E K R,k A A F,k D O G,k I D S,k B R J,k F D K,k E A O,k B M R,k E O R,k A T B,k D B D,k F D L,k F G G,k A Q B,k D A A,k B M Q,k F B D,k I D L,k F D T,k D K A,k G I D,k E F M,k I F M,k D T T,k E I S,k B O K,k M J R,k D M A,k G M L,k F M B,k F M E,k D S K,k J L L,k J O F,k F E T,k D T M,k D T O,k D T Q,k K B K,k K L D,k K M F,k F D O,k M F T,k K Q J]), ([P A B D,P D E G,P J Q R,P B D F],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k M B E,k M J D,k M J M,k M J S,k E K R,k A A F,k I D S,k E A S,k F D K,k E A M,k E A O,k F E E,k A T J,k J L I,k A T B,k F D L,k E G F,k D A A,k G I J,k B G L,k B J B,k G G I,k K I B,k B O A,k F B E,k F B I,k F B M,k L A A,k G J A,k G J T,k L B Q]),
  ([P D E G,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M J D,k M J M,k M J T,k E I A,k E K R,k E O D,k A A F,k I D S,k B R J,k E A S,k F D K,k E A M,k E A O,k E A Q,k F E E,k D E F,k D E J,k A T B,k D B D,k E G F,k D A A,k I D T,k I F O,k G I J,k I G A,k A S S,k D I L,k E J O,k E J S,k E K A,k B J B,k D E S,k E K F,k A D A,k A D B,k L A A,k D A G,k E F R,k L B F,k B R S,k B R T,k F L I,k F L K,k K K B,k K K D,k K M S,k L B Q,k F M T,k F T M,k G J T,k I A A,k J L L,k D G M,k D T M,k F K A,k G O I,k K Q L,k E O R]), ([P I K R,N D J S,P K R S,P A B D,P B D F,P J K R],[k A A A,k A A B,k A A L,k J D M,k B K R,k E A F,k E K R,k D M S,k B K Q,k F E K,k G M M,k D S B,k F M B,k K B S,k D S K,k F E T]),
  ([P Q S T,P I L M,N D J Q,P D E I,P E G O,P K R S,P A B D,P B D F,P J K R,N E I M,P K M O,P M O R,P J Q T],[k A A B,k A A K,k A A M,k M B E,k M F T,k B T D,k D O G,k L A A,k F G L,k E S L,k M K B,k J J G,k J J B,k I M S,k K L A,k K M F,k F D T]), ([N O R S,N I K Q,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M J D,k M K A,k E A F,k A A F,k A D L,k D O G,k B M R,k B R J,k E L I,k F E E,k D E E,k D J O,k A D Q,k F B D,k I D J,k K L B,k F S M,k E D I,k J E M,k E O T,k I G B,k J L O,k D M T,k F M B,k G M M]),
  ([N O R T,N I K Q,P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k M J D,k M K A,k M K E,k E K R,k A A F,k D O G,k B M R,k B R J,k E O R,k E A M,k E A O,k A D M,k D E E,k D J O,k D J Q,k D J R,k F D O,k A D Q,k F B D,k D A A,k A A R,k F E K,k F O F,k G F E,k K L D,k L A A,k F S M,k D S F,k M F T,k J E M,k J F F,k J F G,k G Q K,k E O T,k E Q K,k B J R,k E R R,k E R T,k E S B,k M B I,k K L B,k J O O,k D Q O]), ([N I K Q,P B D F,P J Q R],[k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M J D,k M K A,k M K E,k M K F,k A A F,k D O G,k B M R,k B R J,k E O R,k E A M,k E A O,k D E E,k D J O,k D J Q,k A D Q,k F B D,k D A A,k F S M,k J E M,k J F G,k E O T,k D J A,k E R M,k E R R,k A D G,k L A A,k L B F,k M F T,k F M M,k L B Q,k K M T]),
  ([P B D F,P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M J D,k M K A,k M K G,k B K R,k E A F,k E K R,k E S Q,k A A F,k D G Q,k D O G,k B R J,k E A S,k F D K,k E A M,k D E E,k D J O,k D J Q,k D J S,k B K Q,k B L R,k A D Q,k A D R,k F K F,k F E K,k F S Q,k I O B,k D S B,k J I A,k J F G,k B B E,k E O T,k E R M,k E R Q,k B B D,k J F I,k L A D,k L A O,k D K A,k B T B,k I F M,k M K D,k L A I,k K B R,k F E T,k D S K,k B B T,k F L T,k K G S,k G M M,k F F M,k D M R,k J B R]), ([P O R T,P M O R,N J K M,N F J K,N E I K,N G I O,P I K Q,N B D F,P A B D,N Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k D D D,k B B R,k E M B,k E M D,k L B Q,k E I B,k J L I,k A A F,k D O G,k D I J,k E A S,k B B O,k L A I,k L A T,k L B F,k D A A,k E O T,k D L L,k B R R,k B R T,k F G L,k F L K,k J D F,k J D L,k K M Q,k J T G,k E M Q,k D L Q,k J F A,k J D I,k D J L,k E E M,k I F F]),
  ([N L M Q,P M O R,N D J Q,N G K L,N J K M,N B D F,N E I K],[k A A A,k A A G,k A A I,k A A K,k A A L,k A A M,k L S G,k E O E,k E T D,k E I G,k D L D,k D A A,k I O O,k E M Q,k E R R,k J F A,k J L K,k D J L,k D K S,k G A A,k I F Q,k E B M,k E B Q,k I O K,k K J O]), ([N E F G,P D F G,N D J Q,P M O R,N F G M,N G K L],[k A A M,k E B Q,k E B M,k K J O,k I O K]),
  ([P G L M,N O R T,N Q S T,P A B D,N E J Q,N J K M,N D J Q,P M O R,N G K L,P E G I,N B D F,N E I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k L S G,k M K K,k E O E,k E T A,k A A F,k D J T,k D O G,k I G A,k J F B,k E I G,k D L D,k D B A,k A G R,k D J Q,k I O O,k F F O,k F J G,k G B F,k I M O,k J L K,k D M F,k D M I,k D K S,k I F Q,k M K L,k G A A,k D F T,k J F A,k J G S,k E M O,k E O A,k L A D,k L A I,k K I T,k K J M,k K O I,k J D J,k F G L]), ([P M O R,P A B D,N B D F,N J K M,N D J Q,N Q S T,N E J Q,N G K L,P I K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k L S G,k E K S,k E T A,k B K R,k A A F,k D B T,k D O G,k B M B,k E A S,k B A S,k D L D,k B K Q,k A E G,k B O K,k A S I,k D L L,k A I T,k I E D,k I O O,k I O T,k I Q I,k I Q K,k E L J,k E D E,k E E T,k J F I,k D K A,k I M S,k M K J,k M K M,k B J S,k E K L,k E R Q,k E S B,k J E J,k L A D,k L A I,k D J I,k G A E,k I D R,k I M I,k E E G,k I F S,k D L O,k J R B,k J T F,k K O I,k J D F,k F G L]),
  ([P A B D,P I K Q,N Q S T,N D J Q,N G K L,N B D F,N J K M,N G I M,N E J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k E B G,k L S G,k M K O,k E K S,k E O E,k B K R,k A A F,k D O G,k E A S,k F D K,k D L D,k E L M,k B K Q,k E J O,k E M L,k E R M,k F D L,k F D O,k A S I,k B S T,k A I T,k I O O,k I F O,k J F E,k J F G,k F G K,k I Q I,k E D E,k J L K,k D K K,k D J L,k D J Q,k E E T,k D K S,k G A A,k G A E,k J A Q,k K M R,k E S K,k F E D,k I O M,k J G G,k E B T,k B I M,k K K E,k K O G,k J D B,k F G L]), ([N A B D,N J K M,N B D F],[k A A B,k A A G,k A A I,k A A K,k D E Q,k A A F,k D E D,k I F S,k I D R,k E E G])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N M O R,N E F G,N G K L,N B D F,N J K M,N G I M,N E J Q,N D J Q,N E F M],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A M,k M K R,k E E L,k E O E,k A A F,k D O G,k E A S,k E R M,k F D L,k A E G,k I Q G,k I O T,k J L M,k D K S,k A J E,k G D G,k I D M,k L T M,k E O R,k K Q L,k M K Q]), ([P K Q S,P Q S T,P D E F,N B J K,N F I M,P M O R,N I J S,N E F M,P F L O,P D F K],[k A A A,k A A B,k A A M,k M B E,k G E J,k E K R,k D R O,k J T F,k J T G,k F M T,k F E E,k D I B,k K M S,k E D K,k F K L,k G O J,k K Q L,k E L I]),
  ([P Q S T,P F G K,N D J Q,N J K M,N B D F,P M O R,P D E F,N B J K,P J Q S],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k M B E,k L S G,k M K R,k D R L,k D R M,k B T E,k E K S,k A A F,k D B T,k D O G,k I D I,k I D R,k I F K,k B A S,k D L D,k D A A,k B T D,k E E G,k D L L,k E L Q,k F G L,k G D O,k I F S,k B O K,k D L O,k I O S,k M K T,k L A A,k L Q Q,k E S L,k F E E,k I D J,k M I M,k J L K,k E R Q,k M J A,k L A O,k J D G]), ([P D E F,N B D F,N J K M,N D J Q,N E J Q,N G K L,N B J K,P J Q S,N G I M],[k A A A,k A A G,k A A K,k A A M,k L S G,k M K R,k E O E,k I F K,k G A A,k E B M,k M K S,k M L A,k M K O,k E L I,k K L D,k I D J,k E D K]),
  ([P J Q R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M J D,k M K I,k B K R,k E K R,k E O D,k A A F,k D G Q,k D O G,k E A S,k F D K,k E A M,k L S G,k M K R,k A T B,k E T J,k A D Q,k A D R,k A E G,k B T A,k F K F,k D L D,k A A T,k J L Q,k F S Q,k I O B,k I O T,k A I T,k F I T,k B I R,k J L L,k F F O,k A F Q,k D M F,k M L B,k D J I,k D J L,k D J M,k G E S,k J E G,k J E K,k J F E,k E O R,k E K L,k B F E,k E M L,k E M O,k M K Q,k I G A,k J F G,k L A O,k B T E,k K Q L,k D M I,k D J Q,k B T D,k L A A,k F G L,k E M T,k E O B,k J D K,k K J M,k J I S,k I M Q]), ([P E F G,P A B D,P Q S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k M L D,k B K R,k E O D,k A A F,k D O G,k B K Q,k G E R,k G E S,k A D R,k K K S,k I E A,k B L S,k A S F,k D K G,k A I I,k J E G,k J E K,k B G G,k D T J,k E O I,k E O R,k E K L,k F F O,k K R D,k K Q L,k I G A,k L A A,k D M I,k F E E,k B G T,k K K R]),
  ([N O R S,N J K M,N B D F,P D E F,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M B E,k M L D,k L S G,k E K S,k E O E,k A A F,k D O G,k I D R,k E S L,k F D E,k F D K,k F E E,k B A S,k D L D,k E E G,k D L L,k I E D,k I F S,k A J Q,k D L O,k E D S,k J S F,k I M J,k A E T,k F G R,k F G T,k J B I,k B B F,k K K R,k F J K,k G A D,k G D F,k D O Q,k E D K,k D G E,k F I B,k J L M,k E G F,k E R Q,k G S R,k K Q K,k D F F,k J D T,k J I J]), ([N J K M,P A B D,P M O R,P Q S T,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M L E,k L S G,k E I B,k E T A,k A A F,k D G Q,k E A S,k D J I,k B A S,k D L D,k A A T,k I D R,k I F K,k M L F,k D L L,k A F T,k E E G,k L A A,k I F S,k F I S,k K T K,k D L O,k G B O,k M K T]),
  ([P K Q S,N D J Q,P Q S T,P J K M,P A B D,N B D F,N K M O,P D E F],[k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k L G D,k A A F,k D G Q,k D O G,k E A J,k E L B,k E O I,k E A S,k A A T,k A E E,k A E G,k I D J,k I D M,k B R O,k F M T,k G J T,k K S M,k K T K,k A B E,k I E E,k E D K,k D K S,k D L A,k B R M,k G O E,k J L I,k F G E,k F G L,k B B L,k F M G,k E O T,k D L K,k J R O,k J R Q,k G E J,k E S F,k E S L,k E E E,k I G K,k J M F,k M F G,k E Q O,k D M T,k E D I,k E Q A,k I Q T,k I E D,k M G I,k D L E]), ([N D J Q,P D E F,N B D F,P Q S T,P J K M,P A B D,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M L I,k E S O,k D O G,k B M A,k E L B,k E O I,k E A S,k A E G,k F A M,k I D J,k I D M,k I E E,k I O T,k D K S,k D L A,k B B L,k E D S,k J L I,k D L K,k I M J,k I Q D,k J O B,k J R M,k J R O,k J R Q,k E R A,k E S F,k E S L,k K M E,k K T T,k E D J,k E F E,k E Q A,k I E D,k I D L,k J O Q,k D L F,k D J Q,k E R T,k K B E,k J F L,k I M K]),
  ([N I L R,P M R S,N D J R,N J Q S,N F Q S,P D E F,N B D F,P I L O,N J M O,N E F I],[k A A A,k A A B,k A A G,k A A K,k A A L,k M B E,k B O I,k E D J,k E S R,k D O G,k B K S,k F B R,k F D E,k A T I,k I E D,k J M E,k A E E,k E T K,k K E M,k K E F,k D E M,k D L F,k K E L,k G T F,k K E Q,k D L K,k A L T,k A J T,k J M K,k A J Q,k F G B,k B I D,k E D S,k E T L,k E R A,k A M D,k K A S,k I R G]), ([P J M Q,P I L R,N J Q T,P J K M,N E F I,N J M O,P F I M,N D Q S,N L O R,N B D F,P F G L,P D E F,P A B D],[k A A B,k A A K,k A A L,k M B E,k B O J,k D O G,k A E G,k F G B,k I G O,k E D S,k G A I,k J M D,k J M E,k B K D,k E S B,k D L B,k E S F,k I J G,k J D S,k K L R,k E D M,k K S T,k K Q G]),
  ([N L O R,P D E F,N J Q S,N D Q S,N J Q T,P J K M,N B D F,P A B D,N D J R,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M B E,k M L D,k D B E,k D O G,k B K S,k F D K,k F E E,k K R D,k F D T,k A E G,k K R T,k E L B,k E O I,k L G D,k I E E,k I D J,k I D M,k B B L,k E D K,k D K S,k D L K,k A J Q,k E D S,k J L I,k J D R,k E Q A,k B E G,k M L K,k M L L,k B L K,k E T L,k K L J,k J E D,k E S F,k I R G,k J R O]), ([P I L O,P F I M,N D J R,P J K M,N J Q S,N B D F,P L O R,N F J R],[k A A L,k M B E,k J T O,k K K T,k D L B,k K R R,k J A T,k F D B]),
  ([P A B D,N B D F,P M O R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k M L D,k M L E,k M L G,k E O D,k E S O,k A A F,k D O G,k E A S,k F D K,k D J I,k K R D,k A E G,k E L B,k E O I,k L G D,k M L J,k I E E,k I D J,k I D M,k A E T,k A K D,k F G I,k F G J,k B B L,k E D K,k D L A,k F G R,k F G T,k K T B,k D L K,k J E B,k A J Q,k J T Q,k J T R,k E D S,k J L I,k F A A,k F B D,k J B B,k E O T,k F G K,k J E A,k M L M,k K T T,k M L O,k E S L,k E D I,k E F D,k J R Q,k J T M,k I D L,k I R G,k F D T,k D J S,k J E D,k K R R,k J I L,k F A F,k J S K,k G A S]), ([N B D F,P M O R,P Q S T],[k A A G,k A A K,k A A L,k M L D,k M L Q,k D E L,k M K R,k I D M,k K R D,k E O I])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N A B D,N I L O,P E I K,P Q S T,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M L D,k B F Q,k E S O,k D E E,k D E F,k D E K,k D G Q,k E A S,k A T D,k I D L,k I D T,k E F D,k D I K,k E I J,k E I L,k I E F,k J L I,k L A M,k A J Q,k G J T,k G O A,k K T T,k E K J,k I S D,k I S K,k I T J,k G I D,k K E K,k F K I,k E F R,k F J S,k I L F,k K J E,k K J R,k A S A,k E J G]), ([N F M Q,N E G O,P I O Q,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k E S R,k J Q F,k J Q G,k B T J,k A Q I,k E I M,k D K D,k I D T]),
  ([P M Q R,P D J Q,P A B D,P F M Q,N J Q S],[k A A B,k A A K,k A A M,k M B E,k D O G,k F D K,k F M J,k K S A,k G Q B,k A L S]), ([P K M Q,P D E G,P A D F,P I O R,N D G I,P J K M,P A B D,P F J K],[k A A A,k A A B,k A A G,k A A K,k M L D,k F T A,k L D D,k D T G,k D O G,k D M D,k A T D,k A E E,k K A A,k K J F,k G G R,k F F J,k E F R,k I L F]),
  ([P G I L,N J Q S,P A B D,P J K M,N K M O,P G O R,P K O R,N I L O,P A D F,P I O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k E A F,k E K R,k E S R,k J L I,k B K L,k B Q E,k D O G,k I E F,k F D K,k A T B,k B T J,k B B Q,k A D R,k A T R,k I E A,k A S F,k D K G,k A I I,k J E M,k D J O,k M M B,k B M D,k F A F,k B L B,k G J E,k G K D,k B L O,k B K G,k F A A,k F G K,k J A R,k A R E,k M L T,k D K M,k F M J,k A D D,k G Q B,k G M M,k A I K,k D M T,k J G J,k I L B,k D K D,k E I M,k I D T]), ([N J Q S,P G O R,P J K M,P A B D,N I L O,P B D F,P F O R,N K M O,P K O R,P I O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k M B E,k M L D,k A A R,k E A F,k E S O,k A A F,k A D L,k D O G,k E O I,k A A Q,k A D R,k M M D,k D I T,k D R E,k E F D,k E O T,k E Q D,k G S G,k I D L,k L A M,k A I I,k D J S,k F M L,k J J K,k J J S,k B L D,k A I O,k F A A,k A I M,k F G K,k J A O,k A M R,k J R Q,k F E R,k A K I,k D S K,k F M B,k K D Q,k K E K,k G M M,k F F F,k F F K,k D M T,k I K F,k J A M,k M M A,k F D T,k F A F,k G J Q,k I L M,k J K F]),
  ([P L O R,N I L O,P Q S T,P J K M,P B D F,N K M O],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k M L D,k E K R,k E S O,k E S R,k D G Q,k D O G,k E I D,k E O I,k E A S,k A T B,k B T I,k A D R,k M L S,k A B G,k M F T,k K T T,k E O B,k E S L,k F D E,k M M E,k F L O,k G I L,k J J S,k E A B,k K J F,k D J S,k I D L,k M G Q,k E F D,k B D D,k I E F,k F M G,k D M D,k G M L]), ([P J Q S,P L R S,N K M O,P G I L,N K Q S,P F J M,N J M O,N L O R,N D F M,N G K L,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A K,k M B E,k M L D,k A K A,k E K R,k D G Q,k D D T,k D S Q,k A T B,k F K I,k F M G,k G I L,k E A B,k E F T,k G M L,k D M F,k M F Q]),
  ([N B D G,P A B D,P B D F,P D E G,P L R S,P F G L,N J Q S,N J M O,P G L O,P L O Q,P J K M],[k A A B,k A A K,k J Q J,k D O G,k F F E,k A E L,k I G G,k E F R,k I G D,k K I J,k F G B,k I J K,k D M J,k K E F,k K J S,k F F K,k I L F]), ([N I L O,P J K M,P Q S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M L R,k E K R,k E S O,k A A F,k F B K,k A L L,k D O G,k F D K,k K R D,k A D L,k A T B,k B O B,k A D R,k E I D,k E L B,k E O I,k M M F,k I E A,k A T E,k I D J,k M L S,k B O J,k E B B,k E L L,k E Q A,k F B L,k A S F,k G I O,k E D K,k M F T,k F B R,k G I F,k A T I,k J L I,k D K G,k A T K,k B B Q,k A I I,k G K B,k J E M,k D J O,k I D S,k E G G,k J Q J,k F F E,k M M G,k M M I,k L D D,k F A F,k F M J,k G J E,k A D D,k G Q A,k G M L,k I K R,k D T T,k D O L,k G Q E,k G O L]),
  ([P G I L,P B D G,P A B D,P I L O,N J Q S,P J K M,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k B I A,k E A F,k E K R,k G G E,k J L I,k J M K,k D O G,k F D K,k A T B,k F E E,k B B Q,k L D D,k A D R,k F M I,k G G O,k K R T,k A T R,k F A F,k A D D,k G Q A,k G Q B,k G J D,k G J E,k G M M,k I J L,k I K O,k D O E,k D O A,k I K Q,k J J T,k E J B,k D K A,k I I K]), ([N D J M,P F J K,P A B D,P J K M,N I O R,P M Q R,N J M Q,P G I O,P D E I,N J M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k M B E,k B B Q,k I J D,k E A F,k F D K,k E J B,k I L D,k J Q G,k D O E,k F M J,k G M M,k A D D]),
  ([N K M Q,P D E I,P K O Q,P A B D,P J K M,P B D F,N D G I,P J O Q,N K Q S,N J Q S,P I L O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k B T L,k D A B,k D O G,k B K S,k B M D,k F A F,k F A G,k F D K,k F A B,k K L B,k B S I,k B S K,k K L T,k K S A,k F E E,k B S F,k D T R,k K L I,k J M L,k D T Q,k F E O,k D S K,k M M L,k G Q B,k F M J,k J Q G,k J Q L,k E J B,k I I Q]), ([P B D G,N J Q S,P M O R,N K Q S,P I L O,P B D F,P A B D,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k M L D,k A A R,k M M K,k E T G,k E O D,k A D M,k K R D,k F F O,k I D S,k B M A,k A Q B,k B L A,k F A M,k D K A,k E T O,k M M M,k B Q R,k L D D,k D Q T,k D S K,k F I I,k F E R,k J O A,k K K R,k F E E,k K L L,k K R T,k D T Q,k J M B]),
  ([P D F J,N J Q S,P A B D,P G I K,N E F I,P I L O,N K Q S,P M O R,P B D F],[k A A A,k A A G,k A A I,k A A K,k A A M,k M B E,k M L D,k F E O,k F E R,k B F Q,k E D D,k J O B,k J R M,k J O A,k F E K,k K L B,k E R A,k F E E,k K A S,k K L L,k K R T,k J M B,k J M E,k E F K,k D S E,k I D L,k K L J,k D J Q,k E S F,k J I I]), ([P L R S,P D E I,P Q S T,P J K M,P F J K,P B D F,P I L R,N J Q S],[k A A A,k A A B,k A A L,k K L J,k E I A,k K L R,k I L J,k K E I,k F Q L])
]
private def rs25 : List (List Lit × List Cid) := [
  ([N I O R,P G L R,P G I K,N E I O,N G I O],[k A A I,k A A K,k J J J,k E F K,k D J Q,k I D L]), ([P L O R,P D E I,P J K M,P F J K,P B D F,P I L O],[k A A A,k A A B,k A A K,k A A L,k A A M,k M B E,k M L D,k F O M,k E I A,k D G Q,k K K T,k F D K,k K K R,k A B J,k K A J,k I L J,k F J Q]),
  ([P J M Q,N J M O,P Q S T,P J K M,P F J K,P I L O,N J Q S,P B D F,N B D G,P A B D,N K M O],[k A A A,k A A B,k A A I,k A A K,k A A L,k M B E,k B B Q,k E A F,k E I A,k D O G,k E O I,k G K E,k A D R,k A E L,k F G B,k F A G,k I J E,k I J J,k I J L,k F L R,k A S J,k B J E,k G M M,k D K M,k D M L,k D O A,k A I K,k A L B,k J G E,k K I E,k D K A,k D M A,k I J D,k M M R,k M M T,k I J I,k E S F,k F E E,k M M S,k K L L,k K L S,k I L J,k K E I,k F F K]), ([N E G I,P D G I,P K O Q,P B D F,P F J K,P A B D,N J M Q,N I O R,N I Q R],[k A A A,k A A K,k A A L,k E F K,k E F M,k B K S,k I J A,k E T L,k J Q L,k M B L,k F F E]),
  ([P E G L,P M Q R,P A B D,P F J K,P K O Q,P D E M,P G L O,N J M O],[k A A B,k A A I,k A A K,k A A M,k M B E,k J G D,k D G Q,k D O G,k E A S,k F D K,k A I K,k A D R,k A B K,k G Q B,k F K J,k F M J,k I R I,k J Q L,k J G A]), ([N J M O,N J Q S,P A B D,P M O R,P Q S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M L E,k M L Q,k M M J,k E O D,k D O G,k B K S,k F D K,k K R D,k D J I,k M F T,k A D R,k B L I,k B M A,k E L B,k E O I,k M M O,k E T O,k F A M,k I D J,k A E L,k F G F,k M M Q,k I E G,k A K B,k D S K,k B I R,k M O A,k D M F,k B L K,k B S G,k B S J,k E T L,k K K F,k A L A,k B L O,k K K R,k K L M,k E R T,k E F R,k F A A,k F E E,k F G K,k K L I,k A L T,k A M D,k I R J,k A S J,k D K M,k M O D,k D J Q,k I D A,k M O B,k D M A,k J M K,k K I E,k A K M,k I G D]),
  ([N J Q S,P A B D,P M O R,P Q S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k M B E,k M L D,k M L E,k M L Q,k M M J,k M O E,k E O D,k D O G,k K R D,k D J I,k M F T,k K R T,k E L B,k E O I,k F A E,k M M O,k F E E,k I D J,k K S J,k G G E,k K K R,k K K T,k M M Q,k F G K,k D M A,k D S K,k A K I,k I L R,k K A J,k A K Q]), ([P G I L,P F J M,P J Q S,N K Q S,N K M O,N J M O,N L O R,N D F M,P A B D,P Q S T],[k A A A,k A A B,k A A G,k M B E,k M L D,k E K R,k E S R,k A T B,k G I L,k K J E,k K J G,k F B R,k M M G]),
  ([N E G I,P D G I,P A B D,N J M O,P K O Q,P B D F,P F J K,N I O R,N I Q R],[k A A B,k A A K,k E F K,k M O B,k D O G,k I J I,k F G B]), ([P F J K,P A B D,P M O R,P Q S T,P J K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M L Q,k B B Q,k G J L,k M M J,k M O F,k D J B,k E A F,k E K R,k E O D,k E S R,k D G Q,k D O G,k E A S,k F E M,k M F T,k B M A,k E O I,k B S S,k F M O,k A T B,k F K I,k A D Q,k B D D,k F A M,k G F Q,k K K R,k G I L,k F S S,k F M G,k K G D,k B L M,k F E E,k E A B,k K J G,k G M M,k F F G,k G K B,k G M L,k M G R,k M O G,k K M G,k D M A,k G M S,k M O I,k I D A,k D J Q,k J J R,k D G L,k E S F,k M F L,k I I I,k I J K,k F M I,k G Q B]),
  ([P A B D,P J K M,P Q S T,P M O R],[k A A A,k A A B,k A A G,k A A K,k A A L,k M B E,k M L D,k L B S,k M L Q,k M M J,k M O F,k M O J,k D J B,k E K R,k D G Q,k K R D,k M F T,k B S Q,k B T E,k D I Q,k D S K,k F M O,k F E K,k F K I,k E O I,k B S R,k B T D,k F M G,k F E O,k K K R,k J O B,k F E E,k M F J,k J M E,k M G A,k D S E,k B K D,k K M E,k E S F]), ([N D J Q,P I L R,N K Q S,P D E L,P E I K,P D E I],[k M B E,k M L D,k I M S,k I T I,k K M E,k E K I]),
  ([P E L R,P E F J,P A E F,P B D F,P D F J,N J M O,P B D K,P K O Q,N E G I,P D E L,N I K R,N J Q S,N L O R],[k A A A,k A A G,k A A K,k A A L,k A A M,k M B E,k A T A,k B K S,k F D K,k F E E,k I I S,k K R S,k B M L,k J A G,k E F K,k I B Q,k J M B,k F K M,k G O T,k E T L,k F J D]), ([N F J K,N K Q S,N E G I,P J K M,N J M O,P B D F,P F I K,P D E L,P B D K,P K O Q,P I L O,P G I M,P G I K,P Q S T,P E I K,P D E I],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k B A J,k I D E,k A R G,k E D S,k A M F,k J L I,k D G Q,k I D T,k B K S,k F D K,k A M G,k D I D,k E F E,k E T K,k A B Q,k M O L,k M O K,k A K D,k F K I,k A A O,k F Q J,k F Q L,k D F G,k J T R,k J T T,k K E A,k F D B,k K R R,k K K T,k F E E,k M O M,k E K I,k K L F,k K L J,k K L R,k F K O,k F O J,k F S G,k J M B,k K S T,k E F K,k K E G,k K Q G,k I G R,k E K F]),
  ([P G I L,P O R S,P M O R,P K O Q,N A B D,P I L O,N J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k K I E,k E K R,k G G D,k J M K,k D E E,k D E J,k A T B,k E K B,k G E K,k I I S,k I G D,k G G T,k E F R]), ([N K Q S,N J M O,P J K M,P M O R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k M L D,k M L R,k M M J,k M O K,k E K R,k A A F,k A L L,k D G Q,k K R D,k D E E,k D E F,k D E J,k A T B,k A L K,k B M A,k E I D,k E L B,k E O I,k L G D,k D F A,k F A M,k I D L,k E F F,k M O O,k M M T,k D B D,k F E E,k F D T,k M O Q,k G G M,k D I D,k E F E,k B M E,k M O L,k F B D,k F K I,k M M R,k E K I,k A T A,k I S J,k I I S,k F T E,k G I D,k K E K,k G J S,k E F R,k J A G,k G M I,k I A Q,k F I O])
]
private def rs26 : List (List Lit × List Cid) := [
  ([N J M O,P J K M,P Q S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M L R,k M O K,k M O R,k E O D,k A L L,k E A S,k K R D,k D E E,k D E F,k D E J,k D A S,k F O I,k A L K,k B R O,k F T M,k G J T,k K S M,k E I D,k E L B,k E O I,k L G D,k I D S,k D A Q,k D F A,k B R M,k D I Q,k D S K,k J L I,k I D D,k G S K,k I D L,k F R J,k M G Q,k F M G,k F O T,k G I T,k D I D,k E F E,k E F F,k J A I,k E G G,k J M B,k E G E,k J O E,k E K I,k E F K,k F L J,k K L R,k K M M,k J S B,k B J L,k G L D,k I G R,k K I K,k E K B]), ([P K Q S,P L R S,N M Q S,P G I M,N E G I,P Q S T,P J K S],[k A A B,k A A G,k A A K,k A A M,k B R M,k E A S,k G J T,k D I Q,k J L I,k F M G,k E F E,k J O E,k K M M]),
  ([P J Q S,N K Q S,P M O R,N E G I,P J M O,P D E L,P E I K,P D E I,P I L O,P Q S T],[k A A A,k A A B,k A A G,k A A K,k M B E,k M L D,k A R G,k A A F,k D G Q,k G B L,k B O D,k F K I,k K K R,k M O L,k F E E,k E F E,k G K B,k J L R]), ([N J Q S,P J K M,P B D F,P D E I,P D E G,P I L O,P M O R,P J M O],[k A A G,k A A K,k A A L,k A A M,k M B E,k M L D,k K R T,k F D K,k K R D,k F E E,k E O I,k L G D,k G G E,k K K T,k I D L,k L J L,k K R R,k E F F,k F Q J,k F D B,k J T T]),
  ([P J K M,P M O R,P Q S T],[k A A B,k A A I,k A A K,k A A L,k A A M,k M B E,k M L D,k M L R,k M M J,k M O K,k M O S,k D G Q,k E A S,k K R D,k D E E,k D E F,k D E J,k B S F,k E I D,k E O I,k L G D,k M Q B,k B S I,k I D L,k B R L,k F K I,k F A F,k E F F,k M Q A,k I T I,k G L D,k E K I,k M O T]), ([N D E L,N E J Q,P Q S T,P M O R],[k A A I,k A A K,k M B E,k M L D,k M L R,k M Q D,k D E J,k D K K,k E A M,k M F T,k J K D,k L A A,k F E E]),
  ([N O R S,P J Q S,P Q S T,N J K M,P L M Q,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A K,k M B E,k M L D,k D J D,k E K S,k E O E,k A A F,k D G Q,k D O G,k E K J,k E S L,k F D E,k F E E,k F M O,k A T B,k F K I,k A D Q,k K K R,k G I L,k I T J,k F S S,k K J J,k D E K,k J J S,k J K A,k D J S,k D K D,k I D S,k I D T,k E G F,k E I I,k I G A,k G G B,k D M I,k D T L,k F F O]), ([P J Q S,P M O R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M L D,k M L R,k M Q D,k D J B,k E O D,k D O G,k E A S,k E A M,k E A O,k F M O,k A D Q,k D A A,k K K S,k F S S,k M Q E,k I F O,k E J S,k M Q F,k L A A,k G J T,k M F T,k J L L,k D E E,k E F F,k G B G,k I D L,k K Q L,k E O R]),
  ([P K Q S,N J Q S],[k A A K,k A A M,k B R M,k E A S,k B R O]), ([N I L O,P G L M,N J K M,P J K R,P K R S,N E F G,P B D G,N G I L],[k A A A,k B I B,k D T L,k E O E,k B G T,k G S F,k E B O,k F T E,k J L M]),
  ([N A B D,N J K M,P E O R,P B D F,P Q S T,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M L D,k E I B,k E O E,k E T A,k E T D,k A A F,k A D K,k D E E,k D E F,k D E J,k D E K,k D A A,k F R O,k I D S,k I D T,k I F O,k I S K,k E G F,k E I I,k E J R,k E J S,k I G A,k L A O,k G G B,k D E S,k M Q J,k K K R,k F Q M,k I L J,k I S D,k F Q L,k K E D,k K E K,k K Q K,k J L L,k D T M]), ([P I L O,P B D F,P Q S T,P A B D,N J K M,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k M B E,k M L D,k M F T,k E I B,k E O E,k E T A,k K K L,k B K R,k E S O,k A A F,k D O G,k K K R,k B K Q,k K T T,k B O D,k A D R,k J O A,k J Q D,k F D M,k I E A,k F E R,k F F D,k A S F,k D S K,k D K G,k A G F,k A I I,k J F I,k D K A,k F J I,k I L J,k F F J,k F F K,k K A M,k K E K,k F B D,k L A O,k J T R,k E R Q,k E E T,k J E R,k G B E,k D G A]),
  ([N E I L,P G I L,N I L O,N J K M],[k A A A,k A A G,k A A I,k A A K,k A A M,k A R T,k E T D,k A A F,k A R S,k D A A,k E I I,k D K K,k G G B,k I F O,k E J S]), ([P D E G,P F J K,P L O R,P A B D,P B D F,P I O R,N J K M,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k M B E,k M L D,k F E M,k B A K,k E K S,k E O E,k E T A,k E S O,k A A F,k D B M,k I D S,k A T E,k F E L,k A T B,k I D A,k E G F,k G I O,k D S D,k E F D,k I G A,k A Q Q,k A T I,k M Q M,k D K G,k I D T,k A I I,k D K D,k J F I,k J J L,k F B G,k L A O,k F M B,k G I D,k D T T,k E F R,k G M L,k L I O,k D M I]),
  ([P F J K,P A B D,N I L O,N J K M,P G O R,P L O R,P B D F,P I O R],[k A A A,k A A B,k A A G,k A A I,k A A K,k M B E,k M Q O,k E A G,k E S O,k A A F,k D O G,k D J O,k D J S,k A D R,k I E A,k A S F,k D K G,k A I I,k J E M,k J J K,k E O T,k E Q D,k I G B,k L A M,k D M T,k F M B,k G M M]), ([P M O R,P Q S T],[k A A A,k A A B,k A A G,k A A K,k M B E,k M L R,k M Q D,k M Q G,k E K R,k A A F,k E A M,k M Q I,k L A A,k E K J,k E S L,k F D E,k F E E,k M Q K,k F E K,k M Q L,k D S D,k M Q Q,k J L I,k J L O,k E O T])
]
private def rs27 : List (List Lit × List Cid) := [
  ([P D F J,N E F I,P Q S T,P D E G,N E F G,P I M O,P G M O,P B D F,P A B D],[k A A A,k A A B,k A A G,k A A J,k M B E,k M L D,k M Q R,k A E F,k A A R,k F E R,k F F A,k M F T,k E D D,k B K R,k E O D,k A A F,k F E K,k J R R,k B K Q,k F I E,k J O A,k D B G,k F D L,k B L M,k F D T,k J O L,k J O R,k D S J,k D Q K,k D S G,k K F K,k K L K,k K M F,k K J Q,k F G I,k J O B,k I M O,k E E T]), ([P J Q S,P G I K,P A B D,N G I M,P I K Q,P Q S T,P F J Q],[k A A A,k A A B,k A A G,k A A K,k M L D,k M Q G,k F M G,k B F Q,k A A F,k D G Q,k A T D,k E R M,k F K I,k G I L,k B G L,k I Q I,k E A B,k D M A,k G M L]),
  ([P B D F,P A B D,P D E I,P Q S T,P D E G,N E F G,P I M O,P G M O],[k A A A,k A A B,k A A G,k A A J,k A A K,k A A L,k M B E,k M L D,k M F T,k M Q R,k B K R,k E I A,k E K R,k E O D,k A A F,k D B S,k F E I,k B K Q,k A T B,k F E K,k D B G,k E R M,k F D L,k F D O,k F A F,k A G A,k F D T,k G G I,k B T M,k M Q S,k B G L,k A J O,k D S K,k D S Q,k I D A,k E E T,k E F I,k G F R,k K L E,k K M F,k K M B,k B G J,k M Q T,k K L K,k B F S,k I L J,k F F K,k F F L,k K D T,k K E E,k K E J,k K G L,k D T T,k E A R,k K O S,k F F Q,k K E O,k E F K,k D M A,k I I A]), ([N J K M,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M Q R,k B K T,k E K S,k E O E,k E T E,k A A F,k D O G,k E T K,k A T B,k D B G,k E J O,k E M L,k E R M,k F B E,k F D L,k A D Q,k F D T,k I F O,k G I G,k F S O,k D A F,k D E J,k B I T,k A S G,k B J I,k D K I,k A I I,k J F E,k J F G,k J F I,k D J L,k D J Q,k D K A,k G A A,k I F L,k I F M,k E B M,k E G L,k E I Q,k M R A,k L S G,k B A S,k D L L,k A J Q,k J L M,k D K S,k G D F,k G D G,k G D K,k G D L,k I D M,k E B S,k B G K,k E O R,k B I K,k K Q L,k K L K,k L T M,k F G I]),
  ([P J Q S,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k M L D,k B T E,k L B S,k M Q G,k M R B,k E K R,k E S R,k A A F,k D G Q,k D O G,k B K S,k K S K,k B T D,k B S Q,k F A B,k A T B,k D B G,k E J O,k F D L,k A A T,k F K I,k A D Q,k E T K,k B S R,k G I L,k D B F,k G J K,k F J B,k F S S,k K J G,k D I Q,k F M G,k M F J,k M I T]), ([N D J Q,P L R S,P G I K,N M O R,N A J K,N M Q S,N B D I,N B D F,P I L O,P D G M,P E F J,P D F J,N J Q S],[k A A B,k A A G,k A A J,k M B E,k J B K,k M Q I,k D J E,k A A F,k F E I,k B E G,k F D L,k K T T,k D L S,k I Q R,k M F L,k A K F,k D R K,k M E R]),
  ([N B D F,P O S T,P J K O,P A B D,N M O R,N A J K,N M Q S,P I L O,P E F J,P D F J,N J Q S,N K M R,N F K L],[k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k D J F,k D L K,k A A F,k D O G,k B M G,k E A K,k E L E,k E O K,k F A B,k F A G,k A J Q,k F D L,k B M F,k G O E,k I D M,k J L I,k B T M,k G E F,k G F F,k D O D,k A E A,k D K S,k G F R,k E E B,k J S I,k J E G,k D M A,k J S J,k E R A,k D J I,k A K S,k E S F,k G A T,k I D J,k M R E,k F G J,k K T A,k K B A,k K M A,k D L F,k E D J,k I E D]), ([P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k M B E,k M Q R,k M R B,k M R D,k E S O,k A A F,k D B S,k F A B,k F E I,k M Q I,k D B G,k F D L,k F A F,k B Q O,k K R O,k K T T,k F D T,k F M Q,k G J K,k G L D,k F D Q,k K R R,k B B M,k D S K,k E D S,k J L I,k B B L,k E Q A,k M R F,k F E R,k G O D,k J Q B,k D S S]),
  ([N J Q S,P D E G,N D K M,P D E L,P M R S,P J K M,P K M O],[k A A B,k A A G,k A A J,k A A K,k A A L,k M B E,k K R R,k K R O,k A A F,k B M G,k E O K,k J A E,k F D L,k B M F,k I D L,k E K I,k G J K,k E F I,k J L I,k G G I,k E F E,k K M K]), ([P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M Q R,k M R B,k M R G,k E K R,k A A F,k A L L,k D G Q,k E A S,k D B S,k F A B,k A A O,k D E E,k D E G,k D E J,k A T B,k D B G,k E J O,k F D L,k A L K,k F A F,k I D S,k A B G,k G G Q,k F D T,k F T K,k G J K,k D F A,k G L D,k D F E,k B I S,k D F R,k D I Q,k J L I,k F R D,k B I R,k M R I,k B R L,k B S S,k F J B,k F K I,k F L O,k F M G,k I T I,k M I F,k M I T,k D F K,k E K I,k G S M,k G S O,k E F E,k G T S,k K M E,k J O L,k M O T,k E G L,k A Q F]),
  ([P K M O,P J K M,P B D F,P J Q S,P D E L,P F I K,N E G I],[k A A B,k A A G,k A A J,k M L D,k M R J,k A A F,k K R D,k F D L,k E J O,k F T K,k G J K,k G K O,k G S K,k D S K,k F D D,k I E O,k F Q D,k J O F,k J S A,k E F K,k B O Q]), ([N D J Q,N I M Q,P J K M,N E G I,N F J Q,P D E L,P I L Q,P J O Q,P Q R T,N I Q R,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A L,k M L D,k M R J,k E F M,k E S R,k J O B,k J O D,k D J O,k D R A,k D S Q,k E D T,k F D A,k J S D,k F B B,k A Q D,k E F D,k L J Q,k M D E,k E G G,k B O G,k I O G,k K K I,k J O K,k J O F,k E K F,k F T L,k E F K,k G S O,k K Q A,k K Q J,k D F L,k K T I,k K B K,k F I L]),
  ([P I O R,P E F J,P D E F,P G I Q,P J K M,N I M Q,N L O R,N K M O,P Q R T,P D J Q,N A B D,N I K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k M R J,k G A G,k B M L,k G A B,k A A O,k D E E,k D E J,k A L L,k B K S,k E O I,k D E B,k F E E,k F D A,k D Q T,k D F D,k I D S,k A L K,k B L J,k K L I,k E G G,k D F A,k E T T,k F R S,k F R I,k F S A,k J M L,k A M B,k A L Q,k D F B,k F R K,k F A F,k F R E,k F T L,k I J O,k G S O,k E K B,k E K F,k J O K,k K Q A,k K Q J,k D F L,k K T I,k K B K,k F I L]), ([N F J Q,N K M O,P J K M,P Q R T,N A B D,N I K R,N I Q R,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M L D,k M R J,k L G D,k B F Q,k E S R,k J O B,k D E D,k D E E,k D E F,k D E J,k A L L,k B K S,k B M A,k F A B,k E A S,k E D T,k J R M,k B T J,k G A A,k I D L,k I D T,k A L K,k B L F,k F A M,k B D D,k D I E,k E F F,k E F M,k E I M,k D F A,k E T O,k J L I,k A B Q,k J O E,k L J Q,k F D A,k M R L,k M R M,k E F K,k J L T,k J O F,k E J B,k F D D,k I J M,k K R K,k F R E,k F K O,k F A F,k J M B,k B S I,k B S F]),
  ([N L O Q,P F J K,P K O Q,P D E L],[k A A J,k A A K,k M R J,k E K B,k F E D,k I I S,k G J R]), ([N O R T,N I O R,P F J K,P D E I,N I K O],[k A A K,k M B E,k E J E,k F A R,k F D E,k I I Q,k G J S])
]
private def rs28 : List (List Lit × List Cid) := [
  ([N I O R,P L O Q,P J K M,P F J K,P M O R,P D E I,N I K O,N E G I],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M R J,k M R R,k E F K,k E S R,k I D T,k L B Q,k B T J,k G J M,k E I M,k K K I,k B I B,k E I J,k G G F,k L B L]), ([P O R T,P A D F,P D E G,P I L Q,N E G I,P L O Q,P J K M,P F J K,P I O R,P M O R],[k A A A,k A A B,k A A G,k A A L,k A A M,k M B E,k M R J,k B B Q,k E E R,k K O K,k F D K,k L B Q,k A T D,k G J M,k G G S,k F A F,k K K I,k E F R,k G K D,k E F D,k M B Q]),
  ([P M Q S,P A D F,P D E G,P I L Q,N E G I,P L O Q,P J K M,P F J K],[k A A A,k A A B,k A A G,k A A K,k A A L,k A A M,k M B E,k M R J,k B B Q,k G J M,k E E R,k E A S,k F D K,k B M D,k F A F,k K K I,k A T D,k F B B,k G K D,k E F D,k G I A,k M B Q,k E F R]), ([P J K M,N A B D,P J Q S,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M R J,k B F Q,k E I A,k E S R,k A T G,k A A F,k D E E,k D E F,k D E J,k D G Q,k I D M,k B S S,k G F M,k B T J,k A T F,k I D L,k I D T,k D E L,k G B M,k E T S,k E I I,k E I M,k M R K,k B L M,k K K Q,k B M A,k F A B,k L G D,k F D T,k F A M,k E F F,k G G M,k B M E,k M R O,k F Q D,k A B J,k D S K,k M R Q,k M R S,k M S A,k B M L,k M R T,k F D S,k G G B,k E F D,k K K R,k E K F,k F E E,k I I S,k G J S]),
  ([N A B D,P G I K,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M L D,k M R J,k M S B,k B F Q,k A A F,k D E E,k D E F,k D E J,k E A M,k E A O,k G F M,k I D L,k I D T,k I F M,k I F O,k D A A,k E I I,k A S S,k E J O,k E J R,k E I S,k E J S,k K K S,k L A I,k G G B,k E F F,k G F S,k G G L,k L J Q,k L B Q,k E K F]), ([N G I L,P F J K,P A B D,P K M O,P M O R,N I J Q,N D G I,N E G I],[k A A B,k A A G,k A A K,k A A M,k M B E,k M L D,k D M A,k D T I,k D T L,k E A S,k A T D,k K K R,k F E E,k L A A,k F L T,k G I A,k G M L,k D T T]),
  ([N E G I,P B D F,P A B D,N J K M,N O R T,P L M Q,N I J Q,N D J Q],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M B E,k M L D,k M R J,k E E S,k E T A,k A A F,k D J O,k E A S,k A T D,k D B A,k F D O,k I D S,k K K S,k E G F,k E F F,k I G A,k I F T,k J L L,k M S E,k A T J,k G G B,k G G D,k F B G,k F B M,k L A I,k M Q O,k F L T,k G I A,k F D E,k D T T,k G J B,k G M L,k D M I]), ([N O R T,N J K M,P A B D,N I J Q,N D J Q,P L M Q,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M L D,k M R J,k E A G,k E T D,k A T G,k A A F,k D O G,k E A S,k D A A,k A T F,k D B A,k F D O,k A D R,k K K S,k I O B,k I T G,k J E G,k A S L,k D J I,k D K Q,k I D J,k A I M,k E D K,k L S G,k A A R,k M S F,k I D L,k J E M,k J F F,k J G T,k D J Q,k E O T,k E Q K,k F B B,k J I B,k I G B,k F I G,k E S B,k K K R,k D M T,k D Q O,k G M M,k J L O,k F L T]),
  ([P K Q S,P F J K,P A B D,N D J Q,N J K M,N E G I,P M R S,P I O Q,P B D F,N G I M,P G I K],[k A A A,k A A B,k A A G,k A A K,k A A M,k B F Q,k G F S,k E A S,k A T D,k M J R,k F L T,k G I A,k D M B,k D T T,k G M L]), ([N K Q S,P D E I,N D J Q,N I K O,P O R T],[k M R J,k F B B,k L A L,k I M S,k E I E]),
  ([N J K M,N M Q S,P J Q S,P G I K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M L D,k M R J,k F D F,k M S D,k B F Q,k E S M,k A T G,k A A F,k D O G,k E A S,k B S S,k F D A,k F D S,k G F M,k F D L,k A D R,k F G I,k G F Q,k G I M,k B O K,k B T M,k L B O,k I O B,k I T G,k M S G,k B L M,k G F R,k D D O,k J E G,k A S L,k L B Q,k F D Q,k D J I,k D K Q,k E R M,k F B E,k D D B,k I F K,k A I M,k J F G,k J F I,k D J Q,k D K A,k I D L,k I F M,k M S J,k E F M,k E I Q,k G F S,k G G I,k M K S,k A A R,k M J R,k M S I,k D Q T,k D S K,k F I K,k F E T,k J O F,k K B K,k D T Q,k K Q J]), ([N F J K,P L O Q,P G I K,P J K M,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M L D,k M R J,k M S B,k B F Q,k B B M,k D S K,k E D S,k J L I,k D O G,k E A S,k B S S,k B B L,k A D R,k F G I,k B R L,k G F Q,k I O B,k I T G,k B L M,k J E G,k A S L,k D J I,k D K Q,k G A O,k A I M,k M D T]),
  ([N M Q S,P G I K,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M L D,k M R J,k M S D,k M S K,k B F Q,k E A F,k E S M,k A T G,k A A F,k D O G,k F A G,k E A S,k F D A,k F D S,k A T D,k F D L,k A D Q,k A D R,k F G I,k D B A,k G I M,k G G R,k B T M,k F S J,k I T G,k M S L,k D T T,k G F R,k A S L,k B D D,k F L R,k G J K,k L D D,k I T R,k D K Q,k A K F,k G M M,k B L T,k F A B,k D M F,k B J G,k A I M,k L B Q,k D M Q,k M F O,k A L E,k M B G,k G G D,k J E M,k F B M,k D J O,k K J J,k I D S,k D M I,k E G F,k I M E]), ([P J K M,N D F M,P Q R T,P A B D,P F J K,P G I K,P G I L,P O R S,P M Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M R J,k B B Q,k G J M,k B F Q,k E S R,k A T J,k A A F,k D O G,k E A S,k D E B,k B M D,k F A F,k A T D,k B T J,k F D L,k A D R,k F B B,k B S I,k D B S,k G K D,k B T O,k I G F,k F L T,k G I A,k K D O,k B S F,k B M A,k J E M,k D T T,k E F R,k F A M,k D J O,k G M L,k M B O,k I D S,k I G D,k K G T,k E G J,k K I E,k I K J,k F B K,k D M I,k J Q J]),
  ([P G I L,P F J K,P G I K,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k M L D,k M R J,k M S D,k M S M,k B F Q,k E A F,k A T J,k A A F,k A J Q,k D G Q,k D O G,k I E F,k E A S,k A T D,k G F M,k A J R,k A A T,k A D R,k F G I,k E T S,k A E G,k I O B,k J E M,k D J O,k I D S,k E G F,k B G L,k G J A,k G G L,k B M B,k F B B,k F I S,k F L T,k G I A,k K D O,k G M M,k D T T,k E F R,k F F F,k G M L,k G B K,k D M D,k K J E,k K J F,k D O A,k F D E,k M S O,k D R M,k I G B,k D A A,k F B I]), ([N J K M,P F J K,P M Q S,P G I K,P A B D,N D J Q,N I J Q,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A M,k M B E,k M L D,k B F Q,k E A G,k E I B,k E T A,k E T D,k E T E,k A A F,k A J Q,k D O G,k E A S,k F D K,k A T D,k D A A,k D A D,k E O T,k F D L,k A J R,k A D Q,k D D E,k F L T,k G F S,k G I A,k I G B,k A E G,k F S K,k G M M,k D T T,k J F I,k D M T,k G M L,k D K A,k K K R,k D M A,k G M R,k I F M,k E I S,k B O K,k M J R,k I D A,k D G A,k J F G,k B J S,k D J A,k E R M,k E R R,k E S B,k A D G,k K M T,k L B F,k F M M])
]
private def rs29 : List (List Lit × List Cid) := [
  ([P F J K,P G I K,P J Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M B E,k M L D,k M R J,k M S D,k M S M,k M S Q,k B F Q,k E A F,k E S R,k A A F,k A J Q,k D O G,k B K S,k E A S,k F D K,k B S S,k A T D,k G F M,k B T J,k F D L,k A J R,k F G I,k G F Q,k E T S,k E Q E,k A E G,k M S R,k B L M,k B B Q,k G J K,k G J M,k B M A,k F A B,k B M D,k F A F,k F A M,k F B B,k B S I,k G K D,k F L T,k G I A,k K D O,k B S F,k G M M,k D T T,k E F R,k F F F,k G M L,k M B O,k D M A,k K G T,k M B L,k I K L,k E F M,k D M T,k I D A,k K K F,k D J Q,k M B M]), ([N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k M R J,k E O D,k A A F,k E T O,k B K S,k F D G,k F D L,k G F L,k B L I,k K R M]),
  ([N J Q S,P M Q S,P J K M],[k A A L,k M R J,k M Q I,k K R Q,k F B B,k B M D]), ([P J Q S,P G I K,P J K M,N F J K,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A K,k M L D,k M R J,k M S T,k M S L,k B F Q,k B B M,k D I Q,k D S K,k E D S,k J L I,k D O G,k B S S,k F E B,k F E D,k B B L,k F G I,k G F Q,k F M D,k B L M,k J M J,k M D E,k F A M,k D A J,k D A K]),
  ([P G I K,P A B D,P J K M,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k M R J,k M S T,k M T B,k B F Q,k D S K,k E D S,k E K R,k E M A,k J L I,k A A F,k D O G,k I D M,k B K S,k F D K,k D R Q,k E M I,k E T T,k K S D,k K S G,k M Q I,k M T A,k A E S,k F E R,k B L K,k G E R,k B M J,k D D O,k L A G,k F G R,k D K S,k D J I,k B M I,k F D Q,k E Q D,k G A D,k G A I,k J B B,k K R O,k E D L,k E M J,k F A B,k F A E,k F G K,k L B Q,k K S E,k M L O,k J M D,k E S B]), ([P A B D,P J K M,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M L D,k M R J,k M T D,k B Q I,k E D S,k E O D,k J L I,k A A F,k D O G,k B F O,k B G F,k D T K,k E O I,k E O M,k E O R,k K I A,k E O T,k F D L,k A D R,k D T T,k F F O,k B Q O,k K R D,k K S D,k G K O,k D M F,k D B G,k E J O,k E M L,k E Q G,k E R M,k F D M,k F D O,k F G I,k E S K,k F E D,k D B F,k B M T,k I T G,k I T R,k I T S,k A S L,k B J G,k D K Q,k A I M,k J I E,k D K A,k I M S,k J F A,k J F B,k D J L,k E G G,k G A A,k G A O,k E B M,k E D A,k J O K,k M I I,k D K S,k I O K,k I O M,k M I S,k E B T]),
  ([P K Q S,P A E F,N A B D,P I K Q,P D F I,P D I K],[k A A L,k G D R,k F Q S,k E D F,k G M A]), ([P J Q S,N A B D,P F G K,P J K M,P I L M,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M L D,k M R J,k M S D,k E O D,k A A F,k D E D,k D E E,k D E J,k B L Q,k B G F,k E O I,k E O J,k E O R,k G F M,k F D L,k G A A,k G A O,k I D S,k K R D,k K K Q,k B T M,k G K O,k E J O,k E Q G,k F D O,k D B F,k F E D,k I F G,k J O R,k E G G,k I E O,k J O K,k D G R,k M T F,k L A L,k E O O,k F Q R,k G D Q,k G M A,k E D E]),
  ([P J K M,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A L,k A A M,k M B E,k M R J,k M S T,k M T E,k B K R,k E D S,k E K R,k E O D,k J L I,k A A F,k B K S,k F D K,k A A O,k D E D,k D E E,k D E F,k D E J,k B K Q,k E O T,k G A A,k I D S,k B G D,k D F D,k D F E,k E B M,k M T G,k E J I,k E T T,k K S D,k K S G,k M T A,k A O G,k B L K,k F S D,k G D F,k B M J,k D D O,k F S B,k F R R,k E F D,k D E L,k B M I,k F D Q,k F O J,k E F J,k K R O,k J T T,k F A B,k F D B,k L B Q,k M Q B,k K R R,k J M B,k F A K,k K K T,k E F K,k K S F,k E K F,k J R G,k I G R]), ([P G I K,P A B D,P D F J,N F G L,P I K Q],[k A A G,k G D I,k J O B,k D K S,k F E R]),
  ([N K Q S,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k M L D,k M R J,k E M E,k M T I,k B K R,k D S K,k E O D,k J L I,k A A F,k D O G,k E R K,k F B B,k B Q T,k E A M,k J L L,k B K Q,k F D L,k A D R,k L A I,k B G D,k B T M,k I E A,k E J R,k E Q J,k E R Q,k A S F,k I F O,k J L M,k D K G,k D E J,k A I I,k M T J,k J F G,k D T J,k E E T,k D J Q,k F F O,k G B E,k D M F,k E T T,k K K S,k F G I,k F D O,k I M Q,k I Q M,k L A L,k E G D]), ([P I K Q,P A B D,P K Q S,P D F J,N J K M,N G K L,N G I M],[k A A A,k A A B,k A A I,k A A K,k M L D,k M R J,k M Q I,k E K S,k B K R,k D O G,k B K Q,k A D R,k F G I,k I T G,k A S L,k D K Q,k A I M,k M K Q,k F E K,k F E T,k D S B,k K B R]),
  ([P A B D,N J K M,P D F J,N G K L,N G I M,P K Q S],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M L D,k M Q I,k M T L,k E T D,k A A F,k D G Q,k D O G,k E A S,k B M R,k E L I,k E O R,k D A A,k A A T,k A D Q,k A D R,k F G I,k B M Q,k M S K,k E Q K,k F I S,k F S K,k I T G,k B Q A,k J E G,k A S L,k B O T,k D J I,k D K Q,k I D J,k I D R,k A I M,k E E G,k M L B,k F E T,k K B K,k K D B,k K D J,k E F M,k E R R,k I D L,k J E O,k D J Q]), ([N F J K],[k A A A,k A A B,k A A G,k A A I,k A A K,k A A M,k M L D,k M R J,k M T I,k M T K,k B K R,k D S K,k E D S,k E K R,k E O D,k J L I,k A A F,k E A O,k J L L,k M Q I,k B K Q,k A T B,k E O T,k D A A,k B G D,k A M J,k M T M,k D E E,k D E J,k M K R,k M S D,k G B K,k I D S,k I F O,k F O I,k E E T,k E G F,k A S S,k E J O,k E J S,k G B F,k J L M,k K M Q,k D R T,k L B Q,k K J J,k E K F]),
  ([N J K M,N K Q S,P D E L],[k A A A,k A A G,k A A K,k M R J,k E T A,k A A F,k I F O,k L A I,k E J R]), ([N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k M R J,k M T O,k B K R,k E O D,k E S O,k A A F,k D E E,k D E F,k D E J,k A J Q,k B K Q,k F D L,k I D T,k A J R,k D E O,k I D A,k E E T,k M S D,k M Q I,k L A G,k M T Q,k E I L,k G J K,k M T A,k M M T,k B M A,k F A B,k F E E,k L B Q,k E K F,k F A R,k I I S,k G J S])
]
private def rs30 : List (List Lit × List Cid) := [
  ([P J K M,P D E Q,P K M S,P K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M R J,k M T O,k M T R,k E K R,k E O D,k A A F,k D O G,k F T A,k G J M,k K E I,k A T B,k F D L,k A E E,k G G R,k G J K,k F F K,k E F R,k E O I,k A G M,k M S M,k E R E,k E T T,k I L F,k J G K,k D J O]), ([N K Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k M B E,k M R J,k M T O,k M T R,k B K R,k E I A,k E K R,k E O D,k A A F,k D O G,k D A T,k E B K,k F B B,k A J Q,k B K Q,k A T B,k F D L,k A D R,k D A R,k B M D,k A J R,k I E A,k E B A,k B T M,k L A J,k A E G,k A S F,k L A K,k D D J,k D K G,k D D O,k F A L,k A I I,k A I R,k F D Q,k D A D,k M T S,k E A M,k L A I,k E R Q,k F B G,k J F G,k J F I,k D J Q,k D K A,k I D A,k I F L,k I F M,k E E T,k E G O,k E J A,k M S K,k B O S,k E T T,k I L J,k F F J,k F F K,k J T R,k K E B,k K E E,k K F B,k F B D,k E F K,k K E K,k K O A,k K J D,k F D O]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A K,k A A L,k A A M,k M L D,k M T O,k M T R,k M T T,k B K R,k E A F,k E O D,k A A F,k D O G,k E A S,k B A K,k M Q I,k B K Q,k F D L,k A D Q,k F L T,k F T B,k G E D,k G F M,k M S S,k F S K,k G M M,k A E E,k B G E,k E E T,k E O I,k E O R,k D M R,k E O T,k I D A,k G J K,k F K B,k J B R,k D J Q,k I G B,k F F M,k J F G,k D G O,k K G Q,k B J S,k E R M,k K K R,k L A T,k E S B])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.node (.leaf rs3) (.leaf rs4)) (.node (.leaf rs5) (.leaf rs6)))) (.node (.node (.node (.leaf rs7) (.leaf rs8)) (.node (.leaf rs9) (.leaf rs10))) (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.leaf rs14))))) (.node (.node (.node (.node (.leaf rs15) (.leaf rs16)) (.node (.leaf rs17) (.leaf rs18))) (.node (.node (.leaf rs19) (.leaf rs20)) (.node (.leaf rs21) (.leaf rs22)))) (.node (.node (.node (.leaf rs23) (.leaf rs24)) (.node (.leaf rs25) (.leaf rs26))) (.node (.node (.leaf rs27) (.leaf rs28)) (.node (.leaf rs29) (.leaf rs30)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [P D J K] := ⟨P D J K, List.Mem.head _, p7.1⟩
  have he9 : EvalCl fn [P I K M] := ⟨P I K M, List.Mem.head _, p7.2⟩
  have he10 : EvalCl fn [P K Q R] := ⟨P K Q R, List.Mem.head _, p8⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.main

end OMACombCase1


namespace OMACombCase2


/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,true)],[(1674,true)],[(2253,false)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blk (j : Nat) : Nat :=
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x401003b2e0410021000f30e600dcb840400f100dcb810400ef00dca860400ed00dca840400eb00dca810400e900dc8750400e700dc8730400b800dcb640400b600dcb6204012800ba96604012600ba9620400bd00dc8670400bb00dc86304007100da86204006f00da86004006d00ca86404006b00ca86004006900ba86404006700ba86204006500ba8600402c0369d90100900ca7640402803e1d88100800e8760040180361d8010046402a1d80100000003c10a5009876404006f00dcb520400e100ba95204007f009875604007d00987540403002a19481002e402ea5081001c0037210c1001d40261d181001cc0261d10100000027c100a86420400af00c65450400ad00c65410400ab00b65450400a900b65410400a700a65450400a500a65430400a300a65410400a1009654304007f009654104007d008654504007b00865410400790076541040000007f040372cc81001cc02ea4d01001c402ea4c8100f009873404006e006543704006c006543504000000af04037208c101300c872204044400987240403c000007c1009872204030021d494100a008742504070019509c101a006542504060019508c100000023c1008732504040024c850100e00932120403001cc848100a005321404020014c8481006004321204010010c84010000001bc10032102040000005f04000013c1 (cond (Nat.blt j 2) 0x401ff0dcb5380402710ba953804022f09875380401a809865380401f70dcb4380402690ba943804022709874380401a009864380402630fba9280402200db97280401fe23f0ba972804022a0eb87280402280ca87280402260ba8728040143f4036e60410030fc00cb9810402201f30b987280401fe1f10a987280401a00ba86280401691ed098762804022b0ba95280401e9098752804016209865280402250ba94280401e3098742804013c098642804013a09865180401bd09874180401fb0ba93180401f90ba921804008f0021a80021e10021e7007806cc261c8601004b026188601007b436cc8601007ac2e8c8601007a42e4c86010079c260c8601007942d8c86010078c298c860100784258c8601006fc2d4c8601006f4294c8601006ec254c8601006e4194c8601006dc2d0c8601006d4250c8601006cc190c8601006c4150c8601005c4261d0201006bc2ea4c201005e85b4261c8201005ac261c42010059826084201006942cc842010068c28c842010068424c84201005fc18c84201005f414c84201005ec10c842010049c03b72d010049403b72c810048c03b72c01004840372e981003fc0372e501003f40372e481005bc03eea501005b403aea501005ac036ea501005a4036ea4010059c032ea401003f803f72141003f003b72141003e803b720c1003e003b72041 0x1007fbb2dc8241007f3fa9c8241007e81c72e9c8241003db9d9082410038dd94c824100ce7721c424100cdf72104241003bb9d90424100dec2edd9504241002e5d94c424100693f9c842410068bf5c8424100683b5c84241005fbb1c84241005f371c84241005ebe9c84241005e3a9c84241005db69c84241005d329c8424100295d9484241002d1d908424100bb03fb72e0100ba83f72e60100ba03b72e60100ce83faea60100ce03b6ea60100cd8b88372ea60100b803f72da0100af83b72da0100af0372e5a0100cb83aea5a0100cb036ea5a01009ec3faa1a01009e43f6a1a01009dc3b6a1a01009d43b2a1a01009cc372a1a01009c43aea1a01008dc3b69da01008d43729da01008d832a1da0100a903f72d60100a883b72d60100a80372e560100bc83eea560100bc03aea560100bb836ea5601009e0372d960100ba82ea59601008e43aa19601008dc36a19601008d432a19601008cc2ea19601007f0a80261d9601009a83f72d201009a03b72d20100998372e520100ae03aea520100ad82ea592010089432a192010088c2ea19201002239007ac9bc261d9201008e4372d520100aac2ea55201008d43f72ce01008cc3b72ce01008c4372e4e0100a8c3eea4e0100a843aea4e01009fc36ea4e01008a4372dce010089c372d8e01009e42ea58e01007a02ea18e01006c48d4261d8e01)) (cond (Nat.blt j 4) 0x1008b76a1d5241012eff7195241012e7b7195241012dfb2d95241012d7f2995241012cfb2995241012c772995241012bc5e72e995241012b7b2595241012af6e595241012a72e5952410129faa595241012976a5952410128f2a59524101287fa195241011fff6195241011f7b6195241011ed0cf72195241011e46e7f9d95241011dc6df71d95241011d46d7dd950e41011cc6cf9d950e41011c46c75d950e410109fb7210a410109772190a41011ac6afdd950a41011a46a79d950a410119c69f5d950a41009bbfb60ca41009b0fefb720ca41009abfaa0ca41009a3b6a0ca4100fd77218ca410079bf9d8ca41005e7dd94ca41005df9d94ca41005d75d94ca4100faf7210ca410068bdd90ca41006839d90ca41005fb5d90ca41010ac5add950ca41003cfb2e9c64100effb721c64100babb6e1c641003b72ea1c64100ee7721d064100fff6995064100ff76195064100fec4ef5d95064100ec77218c64100fdc4ddd950c64100eb7f720864100eafb7208641007fbfb5c864100e9f7218864100783f5d88641004afdd948641004a79d9486410049f5d94864100f94495d9508641002b7b2e9c24100de7f721c24100ddfb721c24100a8fb2e1c241002972ea1c24100dc7b721024100dbf721d024100583f5d8c241004935d90c24100893fb5c82410088bfb1c824100883b71c8241 (cond (Nat.blt j 5) 0x64f21ca81016f58f21ca8100ae6eb210a81016e656e1ca81016dd52e1ca81016d64ee1ca81016cd8ee1ca81016c54ee1ca810178d9529cac1016b65aa1ca81016ae56a1ca81016a596a1ca810169e52a1ca810169592a1ca810168d52a1ca81016864ea1ca81015fd8ea1ca81015f54ea1ca81015ed0ea1ca81013f656a18a81013ed96a18a81013e552a18a81013de4ea18a81013d54ea18a81015bd5899661ca81015b55819261ca81015ad4f95261ca81015a54f18e61ca810159d4e94e61ca81015954e10e61ca810158d5dd9521cac10158594e1cac1014fd90e1cac100ac594dd0ac100b8190dd0ac100deb1cb506c1008d6e8b1c6c1014a10a61c68101591d64c868100a95949d06c10158158d518c868100c8a5d2a02c100db1c86902c1013f14a61c281013e8ca61c281013e14661c281013d88661c281014d59521c2c100c99885d02c1009c594dc42c100a8190dc42c100ae18dd04281007d7fb2ea24100bd3fb72624100ba3fb6a5e4100b9bb72a5e41012effb721e41007afb2ea1e41012dffb721a41012d7fb72124100797b2ea1241012c7f721d241012bfb721d24100eebb6e1d24100ee7b2e1d241006ef2ea1d2410129fb721924100aeb2e615241008efb71d5241008e72e5d5241008dffa1d5241008d7b61d5241008cd1ef721d5241008c7ea1d5241008bfaa1d5241 0x165ba84a04072765ba74a04072565b874a0404734e4975a84b040721965a84b0406ff965a74b0406fd65a874a04066b95a864a0406b86f9659874a0403e1cbae73b0406adc85d83b040433765d83b040431765d43b0404fab5d873a0403b7ba6c73b0403b5ba5c73b0403b3ba4c73b0404f23b1bac873a0404f0b9c873a0404eeb6c873a0404ecb5c873a0404eaa5c873a0404e895c873a0404e654c873a0403a3bac653a0406b695ba93a0404e096b873a0404be95b873a0404bc65b873a0406af654a83b0406ad654a73b0404b696a873a0404b495a873a0404b265a873a0404b094a873a0405f395a863a0405f194a863a0405ef54a863a0404a863c659873a0404a663a649873a0404a4638549873a0404a2677654873b04062ddc8e72b040539cb8e72b04047ad83e72b04047ba73e72b040639c7e872a040623c84da2b040621c86d72b0405ffc85d72b0405fdc84d72b04046ca83d72b0405f9c85d42b040468a83d42b0403e8763d42b04046483da42a040323ba8c72b040321ba6c72b0404fbb85c72b0402fdba4c72b0402fbba3c72b0404384f5b83c72b04043683ca72a0405f7b9c872a0405f5a9c872a0405f3b6c872a0405f196c872a0405efa5c872a0405ed95c872a0405eb65c872a0405e994c872a0405e774c872a0405e564c872a0405e3b3c872a0405e1a3c872a0405bf))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x425508601421870b079d084241a9c842a042e003f32e5067a9c865a040626eb9fd8b0407efedcfa8b0405feed9fa8b0405fedc9fa8b0405feeb9fa8b0405fadc9ea8b0405fadb9ea8b0405f8cb9ea8b0407e1dc8fe7b0407bfdc8fc7b0407bddc8ec7b0407bbdc8ea7b0406e6db8ea7b0406e5cb8ea7b0404e7ba8c87b0407b3dc8f76b040769dcfa86a0404e1cbae76b0407addc8e76b0406b9cb8e76b040761dcea86a04073fdbea86a04073dcbea86a04073bb9ea86a040724dbe876a040722cbe876a040735c9da86a040733b9da86a0406fccad876a0406fab9d876a0406f8a9d876a04072bb9ca86a0406f44a3bac876a0406f2b9c876a0406f0a9c876a0405a0b98c75b04047bbac875a040479bac865a040765dc8f74b0407abc65ed4b0407a9a65ed4b0407a7d65e84b04073ddc8e74b040668db8e74b040667cb8e74b04077fd65e74b04077dc65e74b04077ba65e74b040731c87dc4b04072fc87da4b040775965da4b04072bc86d74b040729c85d74b04076fc65d74b04076da65d74b04076b865d74b04076965dba4a04062db87ca4b04042fba5c84b040763b65c84b040761a65c84b04073f965c84b040427ba8c74b040425ba6c74b040423ba5c74b040737b65c74b040735a65c74b04073365ca84a0405f7b8c874a04072f65c874a0403f7bac864a04072b965b84b040729 (cond (Nat.blt j 8) 0x13849f72b9dac100e75450418d0851f42e550e01b9c875a041c0294fb54fdb82cf190a810a673b01bb16e568d1fc1d41d8fdc4bd2dc26150e01eda854904032a1501366675532635601832643c72b04032951c16773ee35bf4d899acb06edcae74b07b7295241edca8790403729541060d960ba543804be7b7150a4100ca64205b12707700dca65043f0ff12b8ef9ac41e1cb41b2cf194a8106c01af51c019819fb72a524106871b0723bb07172001aed1b8190195493b7294e411f1a53c72b05a0603b872f6f36f106c6fd6ab1b653ca65c73b06a571cec106c5e20fda658043f6a560124eda9e74b04b06d01acd5a1199c7403b71dc100edca5043fb69a01703f72960158188f22c6f132c63b00a954104d4e53ad6f26a01ab0635b9064a96c74b045a99dd8c4d98ca02e9482017226e252f2697190e811025908601062063a5c842a043e80a64d72b042e990e01edc6429056011acc9c29697219281006c4a8daa80203f729a014337f75ea5bf21b0e16b809542080564b646e37e005432004010c81c166f62bec74309044f4250ced56780ed58067b0fdca98050b6a5720ec16b100c8730043f71ce014e0a95c72b0490fdca3805b942548420118bd594a1c6c10ba6538068f194a81bafdc6a04eb4063d2d1f01c004b76205e057123ba93c72b05290db1afdac58ffb71d0241a95c74b046 0x10ff01d958c1ac57f13e03b83bd6b881d898f81ba419018fd4643ea2781a427677306d76f3be36a3b86e10fdc638052cd2843faa4e010c6521804e8d1e7aa1d024172d521740b0407b57ad3ba33e6e343e7806a4062cc352907028b31dd85f45e54b50f41edcc08dd00a006e47b00e7645053a93f03d1b943d9eac3a82803ac06a6064a5ed1df83cd2fcaec18f813d66d5ed101e45373017c99c98a13c857b377d7774be2ba2b8b4ca83a044edca1a902e81dee72196815ea3700b952180407376245ee4ea0e00e146217a5a06a30a652206d06e0620a90ca543804e062ac1a002550d0100b965406e571cac1b9ca85a05da85c41bd4850c4ddcdc48ad52a1c6817230fda5380439ee72996810954108076979d2c10e6edca64905c5a577a0b952a641a06cf294a8101ca4e99ad59812f02c82cd5cad0f1cac15bf6252418446ac62b0743a307577e76273c5ab2a123d63342700da96507b6a592416f807f0bf07d017c92f09283144062739b5ca83a04029088d908d1cb401ff95a874a05e63213c3a22405ed00cb6410402d90d8172c37767a1fb6a552411f80fda93804dfc8b9c643a05cbdc94cf3b6a1d2415c7dd8ac4d4dec2e594e01019f0190dcf6a79dac172b4be0c03736a25f32c307d076681a59e81ccdc6d7190e81729018e4183b00ca65604dc19fd2f96a98fde9772b9d6c1)) (cond (Nat.blt j 10) 0x1061f1f85fd59d95d0415ce419794e0466183060d41833060bd0e8fc0fb8f81cf5cedcc4e1ea1f0220401893c03a65aa1d68100187a7bf6744be1fc7f3065dd1905b95c8032e0cc100b873005cd4032e1c4115af5a843fb2e6012fc7ed3ea7351e44fa1ea29c00b9651053a4b3f37a60965218041e807b97ec065c10f401d0c80143e66c4b643273b7391f62e80b96438042f8192dfea954904a0fecb3807b2e5524117e00fea8505376e3e94ad07b2a511dfb2fa1d681072fe87409040065952f82e5d4a01cb9e87b0406614ab7b63af0fec938053d0ea9ec4036e4d0114b1731710fedb680437258e01b6dc93a05081ed407603e71b2faa4e8127a0fecb6805c80adcff5ec807a363853612c6ef6a066463a12d5ec0f106900fdca404194190d10193a4a12b72b51e17b67b04273fb3a70aa6fe7c9dc69fb72a1241fea8749059ec02fc7e172d6467b33020022b3171017a803fa9d41fe74329042d8300fd41e5bf8022d7290e81843a72b04ef890b401dd9dd1b898b54a43fc4816fd960bcdee0fcdc883a42c919d9cd985206585ec1eb9ea8bbee571cec100b543404aa6d72a4e8167e716a91c8db5c843a040210c9c1ea84329044a2d72a12810ac3a62682ba3b096a874a04032a540100ca65006d7258e817750e20fdc958043f719601dc9e76b043914bc1b80739062a53b86e026108601 (cond (Nat.blt j 11) 0x107b1c19ed5345384ba2724623761e40629c18674647af57426407c09fbd1b9107d5640a60f6060840060d89c478c19ec007421205bf83cd5a9ffc3d01ed0a972304ea1ff92c1a65e42b07f90842410018ea060bddd1ec418635e20720737a706c060841fc35c7f0b07426cb5c874a04bd5cfd0ed2b52bc18a00653479c0772061852a0ca8f060fc1a9ecdebd6a9823013c1018a5061bc186b6ac3ac94b863a047863e72b0405a72297b87fc7ac060f97d42c002d50c010f47decc197600cb6440403b2d9412a0192a1ce9ce32fa196814fbdcafe8b04246401c6c18766b775fe3a1bdd2c1006c4627ddcfea6a04006080183447b7a26b55b31a91c1f818b40607ae2fd00965360418311403b2a04172b22347d47f1a11260dc6538048e0b9018c7a889828dddd363b542a0407fb76060182f47677f77d5ae1a40fec738041a4400fe87507aa3f9ec13a10680f8781942ec073c6b651df5e95fa5de4182b574fe7532904498494032e98c100cba510402e94d813dd8dcb9900ba93004192e14d8cbad0cc1830cbea65a0418635bc0770bc1d0c086a4282e990a01ea6f74b0405a312b4e3fea870905bfa52ea0e8146b060a81cb2d79d2c10b54218064ed50a81060ec687dd0842410ca842807aa3dd2c101ca95883d4021d5141063f1dc81ac2a56bc1a83e83daa179d2c10b50b22bcfdca879040 0x100b8430065b210e81063802594c601060bd4ee10a81531870b0610a9c6c10963108041508420163b421a05bfb2d39cac100de9ea0186f268063061063cc18b524a7a665f9402e550813f9062f872bbb9c874a04ebadb21d281062a13cc44ef343088cc03d200dd5e8c4aca0ac013d018233c389ca93e8e7ba4b256c0018773f3062e13cc18223732616818aeecb95390402e5940177d063a9a77f06089aac9857c5bcc3eb2e79dac1472db9d2c1cb9e74b072db9cec1061f93a44242202edc8d3cc77b34ab56500db1de818614e41220b64218046ac89829c2a02a40a94e72b06a5b9d2c10b94218042e590a016fc00f9418aa0fea9580503620e04eac96e74b042c4006198deb2d79cec123100e732505b8800a80af0fecb5804dd8192656023422e6aa060ced4f1cac1123062d8ef43e9badafc18a20ed0e800e7425045e80060f9bcd7c479c1942f018727e07dca4a0819f653d0d38c9f4dbc2ec5981868371461061b02d12dd69dee82dd6b4701e881e83901e44888a98a05c05bc000ecb95052d819f353a4e027a1635a40818af4b47b70b45aa100060f0183b067c82913854e49e429419b10a821c95ef857f40fa571060983ec48d0bc37254e011fcdcfea9a06a5790ac1206001837067b82812f54d49d428419ad0a40750b6491b4ca42a03fc18220a60f70a70018697a57707366fa)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x1064f86895ff2a39d2c12763e80ba84280729b9d2c106089800dca64043c829d5e4180196e7772b0c64e72b042a807b500ecba5045ecb5329054e4032e95c10dca538040064ac192946a43e7fc0dca95806a5b20ec1330ca9e76b0419202bb6a90018ed7a26a02760f416b0b00800ab080157a97b93f0196106494192346443042e7f67f47ec2f42fa32a0818a55200e70c4f16b80063b1fd41aa20b816b1aa5ad0b96218052e9a2ac0b20b8a96e42b042e400668818e767a12a12b060fc187506b060dc1a6b08193f064f419394f852812c2be2245bc2b475fe05b55995a0cf01a060643b63b46b40660018e606685e95606a7e7067e8187467912912a060f8680288032e10c100cba550402e94c81188816e1fd118819250c18fb4f45641282ba00b653204abddb41a2d76116819bec00648d09256e10e811ac2b795ba84a05da85a4042b523063d80065e018bd062f94e802590d81063b81e8eed0fd9bc3fc4801834727643b72b041a82590c6010668c18340dc64380402e98c0163ba72a058ee10a814f96e926e1f322d64ca82a0402d908c1821a70b05643b821a04183c00196c3ae5419330dc965805dd5ec5eec183e6630f300b8530041a2600b9643050a45865ae1d28196c874a0548c18ec1e96e52a3279ea74329065b2a128113095ba74a04be8bf986f86760608dec84cd96e10e81 (cond (Nat.blt j 14) 0x13b13737ab1ba23c06bb57cc82f6000190c9411a393a642a04dc0197b1b7277017ac18f40feca3804824bb8ca8cac1a347a666e33e33c2f206ba17c0c8818fd1f5fc74329050bcc90bf4bc0b642870b04f985c52ab71b9d2c1065d28f190a8100196a065a01f9ffdbf4bcc5c47a01ac4a91fc1a2f7a16693377b3064f119d412b061d419e00668819a02247e94751f91fa322203fb296010feca68043fb2a6012fa2bb2ef2be062c69931cac15bd4e30ba54280419a72e22712e006fbafec6a0400659019610658dfe1bd8bb05a87841dc19048d1e1de81a287ac124066e4cc1b80d92d7218e810086327058861c2c17bf0fe1a6065e07b01976060e40329ccc1ca5e73b043729520114197f4ba4a60b9541804954a621a0729b9cac1001937064e5fb9bb0b885806dc1b5a0f946e6384363266b6061901b00372a5010a906976f067f5e843e419ae1f21e71e82f0064a9edc3e85f819701e433900c7425046d1c88792d72192815b926295a643a05d0dca65804600ba64104f0ba4218043fb6d6012ad772928100fbad931cac12a5b96c74b043a02e5946010db96580596908681dbfec9a072939cac10fdb65806db7292810036d90e010b7579385bf6e7b1ac1dbfec6a043f6e560101efc19bf06784197e00ecba304b00edba704922500ca873057cbb2a1c241062a8ba419f9060fc182f47b 0x10b85fe653a72b047b87181a780dca968043067ec02594d015334e52ef018a8bb9af019b963ba82a046a0196043f1e0005ccd2ed23306ce8006791ddcdb47ac18bd1050b15f7181aa526122a3036e3eca8749053d989819f1003ac79818bb00eca710403a9c8c10ad5f30dca638041981aa0066c52f12e06871d39cac11e02e60e30e443747d5819f0298ea10a810db653804dccdd02ec1a2e0fdb93806e4f1cac10003b72801064f01a770db9538042e550a01b9dca6a07b2a552412bc612c4ac80066d0197b066c553b406417162e064dc1a746f607a1d60678c398372a5201141a2a067d019f0531527523063941c86a1a9c2dc1cf2ba196811f70e027953a621a042e54c6010019ae066bc197640ebdf16cca6e73b058a019317603361b428e4a800a9543058bc02990c015037290e013e73a94650a37e16a93771f0064e08c2e571d2c1ca5e74b042e54c2010b653a420a054e990a816400669019242dcdccb4031d8d4100c764607b1d0ca412ba064bca6a03be0019a0060fc196876b2b200e762504e8105fa0648db8802a595810b10dca9380403b2994100cba6705cb8c9068803b1c8c143910acc29033b73794356793671e028192822026206690fcd7eee7194e8101aecbccc9c2817f44e807622a937800ca6430440c02e995812f03242b45f85f62f2062e08f42906ed6e99a80375)) (cond (Nat.blt j 16) 0x11f90fbd86e73b048c03ec90a40ac00b9536076fb2a681062d42e4c42010fedb48064e988681b4da63a0769b9cac10018e77bf4336b14792fab9d865a04196c3a52e98e8194ba53a076fa196815ed0db5318041f8029edfb2bddac100fedc60772bddac1062f9ed90a9aa11c1a80da0cec36d50e01a54c72b06e7729681dbeca5a043fb6e601001a230638818b87b63ac22a2a11370ba068dd9f819a76110a939f89aa32d94ca41006532505a88da90881bb93bd0b20a50701401950841677eca642904206b90fb01868061f81a777ea0a93313380ac37a001abf1225fb56f0a8068f00066ad1919e019a106af8e802e452a33eacafe76a044829721d2810fca538044f404600b5064b19d0197d06ae84841c84a18f81d7b2a1c6410fc6ed3e523e061dcb805e418d90a1c6c14f200b671065e81ba0065f81a387716750a773907900a653204e904910c9bd0f8819a377227b061d04a01b81a6707993a542a040067cc18a87a637c1fa2711270aa0689c866e065dc197506ad0032a0cc106ac4037298810fa4c2f82a8d881b2b538670672068cc1b791f510be03d4197f4ee06ad8ef8031d0d412f8060e5db49d8186f711a41a62089b48d92bd75560ef005f4894193f227018c41a200096434054e01b6415a0019ec066d199ddfcdd47cc18e5301aab06ab41b8d56d3ed00ca823041f14643d0d (cond (Nat.blt j 17) 0x57f87d1bc01ae90ca531804fbc9d0192d062bc19eb094310804284006ab81aaf06ab1c9419f872d06784183d0fed768041c6b06588186043606cfd506dc818e45818f606c8c1ae506b8c1ae100543260459c192f064ac02550d815fe5f800b54310402950c4100d7325058b45a16d45a4937b0d95418045b2e5760ec10a35836e992010dba41806576e8e815ac66806acd068c8281632870b040064d4806d9418e96f7067a90ec1f81dc182b0780640650ef09ccc18c0063e81934060b1281bf939819b20cf4836e9520163d164001a01e81aae535cec106a0b941080652988681001b34069e4192e6f00678d0d01dc1c018240710e86f8066a8182c2bc2bd067c41c282be17d6a45ea06e06adc1864001b3369bcc1d9bdc19ab763064b4182547900cb863052f9bb81b81b3c062b81866063801ae16bf71c42415c6d14ee94a8153b862a048d5ae40294c8c100a5421041ba4066e98dd8d458bb6ea1e410dba3180436e90e010dba638040298c48162c2818380d95438042550c20109543180767b2d68143a621a043fb64e0112806ae50e88428193dba2a05bc0006af01aa612554b863a042d18c61c2c10953108040069841a3e00653230418f406c9018a8a63c72b0418756b96b5066a0fe5c55fa5600dca92043fb6a6010ab0e0481aee066fad531cac140182606acc1a79069dc18ba5b0 0x6576e92811ac6bb31a420a040db5e74b043a0bc8006ebc1a7406bd1f0615c19a906ea03c950eb0629ccdcce01a6c3395391b0081b2c779775062c5c941cac070b81a21741a761e12e72b86c1b78069903c4bc439c006eb81af3066a018a6336337069acce18e019fc66c067f94d1e06e9c3c540ea76e62c63606da41b270c954280419f362766f531070901b341e81e206df12ec2ec03fb2941101ca922806ab5c9bb6ea02412287b33617a5db9e87b04c014b49d49d022a63a12771f206784076a069e5d8819a03382a4770728068b87c40069b01aec5d93d99419a106e803a8d0e306e901b7e2f4452e5000ed8730773a1d68162f0dc54280419f26246b806cadd981a75241b3f06c841afd62c5f0067a86e54a13d86fc78c36d8860106dcb6e7b1ec14b07aa00ea873041aa2721fdba80905de82e5d0a0100b9744041c7b27a26a065d836d90a01001a6106b842fc2e12b8197606dd403fb214100fe877041be628c00875350548c5e8706dd8b9803ae1cc100fec7504186f46500c753505d81cf1bb01c7306fd419e8068f46a0ab89fc36d50a0106cfb6fb1d6810b6018c419e34f906ef42c0032a1c411e86241fa06bbc799cf02f41c6f002d02b427894a3001a3506ad9cb019ff065a818624b67344fc0678819e606fbc01d94c4100753270401d50841071a82c02a45fc032995012f0))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x44a8fc2d76192817e506f535067b418613fc3f13ec3f4065e50ca1c2c13f14f906cccc8c4fd4c81841c26066a93d6a4f5cac17a112547d22d27123122ca43c72b057eb69b9d2c1b5da43a042e994601b5da63a076939cac10fd95a421a05458c82810b95108040134067ac18c192506e8149d5060d41b28581bfb065fc196d06b062cd4dc2841bea07712d7b17b706ae81c70069a41a634f26f35ef3cff8be86806c06a002e54d011a02221b90f906efc19b206cfd8c10d43e83fde924ea10a810e493a821a043fb6ce01222064d4706e80acd4d88428113bfe842190698b1c6c11bfda6e84b06cf698a810019ab4e41ed536421a04d883de99320ac1b5da64a043dc0066f550609c1ab6741cd2aceb95e418a55297a956f068ec1c627a306ab04a04981afa4f9201bed065c418f7064fc1bbc06906eb01a78125072b1306f181aaa0fc1f3102e10a1da52fc1b7a066e538036d48601b5c842a0400dba5380457755bf6e31a017512e1e52a5001bbe77e06e94bac1ba71201217a4068d9fb819b86018a052456a070f41aa7065d90063c81b6d4f4fec710904182106bd3fb1d0a4106f98196a064e02ac1b08fc2b8b89d982bc2c5b9836e996010b15bb6bf17c145c47841b722a112a5fb5e90d95428052854ee90a810b642a210a042ddea02e400bc0d953180400c84001066b52c657219281 (cond (Nat.blt j 20) 0x1276d6eca4a05d841804c0000cb96706e5b212c126e4f2001b7b06de01a2f0a7061e41b6c0af5c1941bf0067f430f356d068950d019f906eb81bb217856b07a070fc19e3066c4395bcc9a85dc1cac610a47950a9bdd4c81bbc42742442c098ed88dba53ad2dc9ac799c26f789c4184006ddc1b7a177068b8298187806dad5a81e47634249a41cab06406eb43901bb10ae581bef067f03c85d971e46f642656c068910cd0a01bbb42342b066c1942953106ff4fc41c64067e1be8035d0941070f419e16f106a8d406e89d153bc9b10ad3b2a5b5d2c100b9636052cc4eed8f1cac12a62667977d975c01ec41ad2c4984006dc41b74263781ba70be06eac2a1006fa419f60ec170446f9bc01bb5068a01c25067c8cc418f0574072948c84e908127f61c28019aa061c90b508908d4ac8fd3b829908601069d4d30006dbc1b72261701ba5068981f8187006d8c2981be7067c0ccc1ca30bc06ea4e067d03a85b8f1bc6ee06ecdfbad7250e81dc9e74b06d7724e8107080cb018eb56f22d1353fb35fc6d7590e810669109cff0ff5495bb85ad4f81b5b981a7800ca932041b6606af802a58dc14bf93c821a0504e1ed821090699360ac1d64e72b0538aebfb5a81001b6306d982c1006df41e803fb5d0106ee819e70bd161b95d73b046b9b801ba5233067e01bf506788c841b77063815901c75222 0x41bb43a45b5069b41bfa1e05b30e207491cec1c76da8e74b05a67a06bc003b2a10173f0f0070892b0806b857ecad96a463fb47b3f9001c7a066069d03b018be0aa070d51e4bed6c83d01a3e76606ec4e841a6a738076a909c1bf7067d86f46d81d2e728060a9cb81c214ab2a0688070fc03b728c13fd16e0ee181abf36b5f906b9cad10a569cd9f6db9d2c1b6ca84a043d6a139cac1b6c842a0402fa2fb463001a6d0e55ab0a3070b81a630749c3b41a3773f72106fe937271b6062dc1baa5a90b86794727310768d0801bf0067bc1c79454495c060d642180657590e81060acb0d964380767b29a81001bb3069a0196653c07e06fa5af9a722071d07881beb0e0071e019fc062c81c2946d72c2d3f49f0c9019ea075f8fecc355ad6981a3e074883a01a3273a6fc06fd4e1b106e956902cd9d0f40ac05f0aa5706ad111630dba5180596a10e810711a806f94ac886701ddd0aa0259442010d9651805468c8281d9ecb6a05dc83fb6560112a004f58e01b4d38006eac1baa45be41a3f064f41c6b1b907506f882dc1c6f067cc18a907081191c8d4cc02a594014f32722fa067801d743f100ca8430596a10a8153f57a068c81cf60bc06899cb9bc01be9643a72b046901b785770a6667feca879076fb29a812a116d27a201aa595ba83a044cc1bb7361db5e73b04036d94010db6518043fb59601)) (cond (Nat.blt j 22) 0x4192406ae01922060f01d744c1c3d061f81ba7060e8d981bbf134edba84907b6e9524138c0c1c75071cc187a060b836e58e0106dc18fc006f8ca00a98430418ff06acc18fd072c87f04fc6073b65ae94e816f2070bd194182c06dddfb0446e0087403058a41a390db652805ab80062f52ec4cc1be6627064a40241aae06af9485f901d6e3ae57212c1219840a041a34001aab072a87d04dc606df8196b073fcaedb9549053f41d6a01b9c1aa9063cc1dac101c2e061bc1ca81f21350cb9538048f52f18c93edba01b6f061b01c67092d119018a8125130001bbe46506484490006fc41aa6066915e9da81afc13c126065b97c83f81a28063c02f01c67070a41c27062c12adbf01e0929cf929002ea540106bdc1af1dbae76b04506a8969ce9ee7210a81db9e76b0436e4860100186806ddc18263a2562b9c864a041827061b55940076d81c2b5a076600a06f0b3070807981a7d0f50639c1bba5b90e8066cd2d0217806bbc3a5b8da8c186b2b4001be70b206ffc19b24b3101a7c065e95c01bfd6f22402e9940106bbc1b43ec1c3c06995d9c7903cc18e506ee16dc39819fd73f06bc41ce306ca4ca0bb4186906b9d5f9584206207353d2ba53a2bc1af00a620378430060e80071fc1be506f901a79065dd5b42bc1bfa6ef06fe03e41c3a0698ce881ac18c036e94010feda58043bc18e147c2fe (cond (Nat.blt j 23) 0x54e908681724060982c05b03b654e01001c61181af607106fa418e03e223f238071ec18bc073d468819b6075a9cf874fa4295f8218b81ae07e2074981aaa069e01de906fc41da34fc008642704c8484a8073c819b9075ac6d01ae35683bc067cd7a41bee2714e73342b82a75b72aa2f4073a8ab0c5508281a65c82b048a17b48aae9b5cac1001c3c06bc41b01c76062dc1cf023a17d06f9019b107595ce432594e014f4423062e97ca5721d281073fc1aa300542120419ec5e206f9c9a8295086016f50ba5218040294c8417fb06ee97b1194ae81ba64bd001c37065071bc18b006ee41bbd062d024235ec077b54d4006fb81901ae92d2b08c41cff072e0272d064cdd9d9cdd941c6253c070f818ad061d41bb06757292b84b400a230072dc4881db2063071b418ae06edc186a06ba01ce723117406eec19a8074f01dbd071d48a832994e015e156266f069a41a21064c57fc1c2400a874407f9d086416a1101ca2071f96f41871b3c842a056f41ba1120b3d652a043a59f405e5063b00210c941070a2e7210e815e5070d4abc3e00681c64062941bae36d06afc1cbe22816b06ec8197f074cc1db42211c1971667702994c2010698019285fa5f606dfc4980150c081063a41bfa06ed84a01869fe7430905b901c7967821a540a056f8182d0dba218040516cc206bb46dddbc1867070d806fc 0x1076941cb6063dc2c08b0b98ef80071ec1b300ab078941cbd070a49e49c81cb5063d81d2f1bc0708c19f007691de01854d118c1899a1485bb03d019c3dc1a6a073959b05e81d6006b901ab2068b9890ab01bff2f073814fdc2594c2015818f9078881c2a17717653a842a05ce98c43981ceb53a210a048c88d01923001c770a7072c418f206cb01d2b2751b806ffc19ec07681dd1d53043f3f3068a98801c252a8076e418c18f6078841cb926e074a4fe1f06062e5324bf734781d3c66a66406b80fb41af62f6139cac1200254c84153e0d9521806e57612c12700c1d34a84c72b04ed08885bc5ed0060d40074b01b267f2102841cab063b01d2526f1b206fe419e6075e9752a4393ed2aa7418f02684b020700a8425042d883be67748ad4fc09281bea001d2a06c901fc1bf7063b8fc09b49981ca9063a81d231b0067901d7876c554a10dd899663c06bb9fc0032e08c1077e01cb006ff1984f925729d281074c81ab6552d41daf5283e92a6341cf106ef49a8800cba81041d2d95ca84a048edca709042c210a9c2c13b76702cab8fa6d971cac163b821a041be1001c66181cea26306ed81afb07606fb818e53e726423d0728018e1073e869c19bb075bdd8cc4ff42e5fd358cc1ae57e7074ac1aaf068d41a7d067e57bc1bf42773dc8cf8836594e01441ded06fd49ec3864eea0a811f4161160))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1301d78078fc1cf70718cab0284ee5a894ec3d5c985065d9f069a18f8b981cef66d74ef018bc2650b11b20b0772001cb4078e0ac8280391ec56f01b69075a07d41c3c068a41dbd0e8075809e4b075df6a3b1ec1eda8719041cfc1b1078e81c62064c53634eda870904d944b40255090106c0698d8e41c3e2e1074881cfc63d3602bda82c71b058f5da9db01b02e994a010965208064ee94a8123c76d52a210a043e01936265267001caa07594aa0a842e81c32064a4b62c1547a72e3072f16c81b3f068f58cc1c382bb071f01d81d3e7c3adb946e81bfa1ddb432a102014e34ad008420105ab7faa082414bb06463f073e40071e1be5daff9d08241672003073d87062c508c1a75679073bbfa9c4241012eea10842414bc3ec6a806fecb99d800072801d3b282c01cba063ec1b35074d09f87841c28067d41da977d0665394682b9072c81a33629070b8ac41c7206c078a81ce2277067069bd9cd9c59b41cea3f617f52651bc40329c4c13bb0c3892f94986bd50748c1bef3fe27c3ea93b842a041bf8073c1cf52dcb8d2e5a940071f41b320ad0789c1cbf070ac9ec9d01cb7063e01d311be0709419f207699de818d4d91941919a948dbb81e25070b47069b0a9c1ab4070841a306262ae6335a5074f8c843d83089e81d212e9071732073bd8b0cb5ce0006806cc41d3027a1bd0ac0709019f1 (cond (Nat.blt j 26) 0x437250e01560063d818f406381df81c61070dc2508420177972506bdc02e595815ed330065a82b01e7d001d7f073901b79075e01a77527528070f0b882c0c0678d4a4fa04947d159486ad081d38074d8193d063c43941c34723001d7e0738c3cc2bcb2e106de01d7706788f9c4907cd59076ea328067a01ca9069d949949c1c3b528081cf5063c81c3d062c9dd87f01b20280075f41ce20f2073f0193d0ae28b801b77075d819e13e61231f256319aaccb01c760768c1a75525526070e949c1e6a2f60608c1e3906e9ee57292c1062b019ee5f4edca409043d61d6902c1219750a0400ed073dc193806dc82a452bb075c419bc3e10fe1ed53e6a44a5075f98b579019e20728c1e6c1ac5352ba078f01da807585bc018bc7f05a05e5074ac1cebfec95490419350ec963805dc818ac06be0fcd886102c1001cb90a50e9071841938079841c690798c1cfb2b72b006db81a6c6620719ded8ba978418da298ec21a82b6074f5bd1be17d81af006aa1a98c94db54fdde9ca99a04c9dd02b41d2b0749d998da599c1c2b0ac174730003a01c60064dd925ed57801d01c660a406db41d6c2b61f9068b41de1079881cfa2af0ec075909f4f075ecef04d076a553e729101d2a66515998036e4c8127112476c66693a652a043a01c2c001cb50e57b25bd06da81d692b31f6070f41a2a076f83a41d6127a 0x41cba076d1e1307f17c184021509c107377877006b66f2f306599ba9106bf819be06be81e77071c1894cb58bc1d1ce003219141ed8f76b04197c073ac1caf068881bb052a871a058c493e66791b2bb5da81b9ed76a043b2a4e01064ca9d76b044001c81806ca5d74b046ebfdcaa046060001bcdebaf76b07fb5c42417614b5c6c1b9ed85a04006a076941af80768c1d7b065071ec192c34e06306f99da01da7075fc193a3dd81b63f064d9ae81cbb075c50077d01cb506aa019ac6af2c196e060981ca1071fdaf2ebb21a81baedc6a0447b27b666ebaed86a05ae3fb61c641001941d76060071d8192707681c44035d08c1baed76a07b23f5ec1fed4209041b333e166776f00181b06f99ed83ad94e01072a81d7a06bb41d78075c01c70064840321d1c100c874505606ee5cec1d7a075c8192d0edb93805cc8d631064a1ab01cadb3c742a041d7a3d5077edab5efc3b729a0153cdca871905aa98fc63c9ebfdc6a07aff29a817a1ca8fd7b07f5d0ca41014305cffb5d0a4100fecb405df83fae4e01180401d37065b81c7795b874a057c83ae54e01feda879047b9eda6a041dec07088197067e7b0778b9eca6a07fb5d0241ca8ed7b0407e8075841966071bc1d6306ad97cd6e0196c5fd06ff97ac02ea1cc1006076901d3d065881d3f065901d61065981d3b0678819bc066d8032e1cc14b0)) (cond (Nat.blt j 28) 0x123a073e01ef9077f01b6f6b6066b4025949810962108042e81dfc077d019af0a466f7b5070edef41941cf0077f81df0077e003b6a1410eda63804a0ed8658041dae7b61a81067fdcb42ac1b750aa67106fd45b3ca62a05e62a841a07fb2a1241001de80b2073a01979078fc1f6b077c81b65054310804183a06afb71d0c641066074981a75002d01ded067c81dbd0095302042b81c2f07bac1dee06d85aa198dec41de407390197506aa41eae6ac4428c1a47101d64073f81a27068effb5d06410667fa067b3c852a0400b00ab073841de106bb9ff81b6c4403b5d141665862d41b046002b41de4067a41cec226073881ee5077a01b3b6a263d076f82a01cbe065bc1aa3073d81e3507d841de6067accc2e7b5d68163f5d4ca41753d41b041b6806cb81b7c660073d5ac3fb50424106b9dedee7b21a81067c87ed4b0509c3fb18e0107585be003298c81dc74109041828001e37076e819bf073887f01cba07e072d01de2076d01dbc0720c1b2306dc41cee6a906af41aa1ebafd8b0454c1e62181aaa6f4001f01de0070076e019bd073807e81cb806ff41cb2076c81dba506b3c862a058aff61886410678c1df2ecafd8b05bc0f0eca638041aa5001cb3078e81aba73a335074b4d241b6e28007b076076e01db0065ac1801db606ca41dac072b0193d069c41e7667406fdc1c21076c819b7 (cond (Nat.blt j 29) 0x1001e2e0f8074b819bf07a941b3f078d01a39074f01e320edca98042b5dcc1b320ec07099b9ee7b1da81003e81e2f067a81d75078ac3d41d2b066f01ea2071d81e3506ea01e31078cc1f326ef06799aa9b7f8713067f81a2c0f406f906074ec1cf0068f01a3e73f101f01acf061a01bb6079b43c82e9ac02341d02ac1cc3a800f307ae5dac1db4062b7f5d042410750ba0e3061f03883b83a000f70f107adc1e30073b41a3b769068e54ec1e3207d06df42ea10e01075c403aea1010f0078c81e2a067942e9fac3a41c717f3078981d26066dc1e7d078d01ee31c1daa062a771d086410e10b6061e02ec3ab2a35d2c10e3fd7421907aff5da81003c03ac1e2d0b507ca01e2b06df9b95a81f983901c6c7ee078841d21066c81e78078bd406ea9a984081dab076941b42f41874074003bc1e7906abcadca874905407f0be003b41a2f7320e8071a41f25078a01b7b6e267d7eb077f81cfe066bc1e7507e85807891e863d42b043902b01c1ff0187006bc160fea63805700feca6042e81d3b063fec87490400e80788c1b766bd0e3078941dfd066e02b41df9073e419aa079c81dff068901d27077dc1cff26123fb608641fed87490428403b61d4107cd01dec074d9d0f20ac10bb081d7537706ec81b400be073d01df4077f01a277346e9060b43b718e0107b79cd01866001df8067f41d20 0x41a34129079d41d75068981eec073801e7d06b069f96a0d081df913d07106188183a135001de4163079e81a7f079b00258c081079cc4f41d73068901b38076ac1e7b06a801da900a953704029d4cc1075fcae41d77079f44941eea072f01fbb06c801ec1bf806aa0f06ad01aec076ad006df8772b009652404183d060d428428828c40b70b90b812f00eca85043bc3af72a55241001e6d137075b41da706de82f42be98b506c10f50a10a27ad12b0a5004e818f406db8f0eda93804f001db9138079b41a28076cc1e69133075a419fa07b801fec079c41a763bb06cb81da1dc75319041ee1079b81a7357a075d81e66068ec4c418c1d78074b41bf7069ed10617220b96308044bea5b1d6c1063bc0194c08106f061d81bec654dd0428100ed985041943b658e01b3ca82a0470a800da41306a0b506c1753a41b041cbf96da75a07fb69d241001e3b125074ec19ec061b01aea06c801d730798c03b691411c1ce3da75329040127079801e3c068ac4841cfd069ac1fbb078f81a6356a075a01be7076893069855ac19f7078e04881d38067a41afd075c01eaf0728c1a653aa07b841ebffd8632905b07bb01e79fed42190769d4c641081db90fd4418220f5001da6078e01a27078d03f81d34067941c7f078e81a3f00a8743041f003b261410fec868044a444c1cb47fefeca74905baa5b29d681))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x41f290ba103945bc0076d41dfd00eba85041eb6201ae107f91507ab85e01dae068fc1f270b90f10ea13716d7effeb8749041938001eb41c5d81eb807f885801ba9073dc1eb6070a5dc040bc0bd181abf06ee41eb206adc1dba2f4076c81eac076b01a3d07c9430b70e81350ed863805fb02ac017907ac01ab5076e0bc85d01eb607f804f8186f16d0bd141ba7073d41eb40709ddbb2e5486410b90ba0c1876076bc1ea9076a41a3a0e9082a8017707ac01abb07ab81ab3076d8bc01dae07aa05c81da8068e41eff079f81e2c16e0a40638c2d5fa41c2d07cdc017607ac41c2476b17107acc1fbd13b0789d0a41c640e30ff005d45c01eb207ef04e8186b073c4187307a981da6068dc1efd07ab81ab3076f01aaf5b90df953079f01e2a7380a21697ee7448aa575d2c116c16b001df817306ab56dc5b81eb007ee84e01869073bc187100b9837041da9281ea30768c1a3407be81eab06ac01db90a0981ead070802f41ea1069b0599aa95d72b06a5750ac1071e01b05a0b0fd6f151fa6a5720ac1a95c42b0403fb29010b9070c7fb108641076f43f6e1fb12c10feb83804016907a881aa7076c01ea006a941ea406fdc6065210805ee01a7e068d01a6213b73d16206a891076a41d3e5ac079c41aac1dccc1c81836863d72b041f01c6f0630f3a95ed4b041c6a6e7ea8fd7b04013f07a841e79 (cond (Nat.blt j 32) 0x10bb07c841b620a50e9dca4219042b0294299d4e90ac112c0a90a70aa0759801b307ba0c06adc1ac1ee41ae077901a7506ea41dfc07cec1d2f07bb040a0b81b73071ac1b7b06bec1f75075addf87f418b10a10e60b8164060a83fae1a0106bfae1fb52c1129006c01eeb07ba41aee077dc196e06bd81aea5f407b94906b881ab407b846ac1de1069c81f38074b01eb7079942f418294eb0b54bd1a34ed07bec4062b818a65671781a407af41b2047d1a50096426054883c41c791280869c4ed4b01c7b16e006b86a41dbf07afc6945885183d401ad07b88606ac46a01dbe07b901ae9077b01ebe07b9802ea58417777ea06bc01b3433f07ea41da2075f8b1a01a31600eda6580729b5d2c1a62d71b043c001a807b841ae6077bc1ee3070d81dbf1440ddcc1af006bb02823075f81d7a077e5dac7fed7439045ed406f001ee1070d03081fed06af019667c190007ef5de9cd401a417f07b841feb169076ec1ebd06b881deb07afc1c3241de447f4069f86e2e575cac106b941cab075e6ea3b5ec1001ebc070bcd77617c07af81fe816606ebc1cfd2838838cc081ae35e5006801eb9305ec1ebd07f9c5941bae073f01ebb070b9dd490e10e22c1ae407adc1abc076fcbe41db707ac41db1069881f2807ca86077fc40c3c4207a9c1e35064f05dc2b5fc82f84e84ec017f5c1eb017a076c01a61 0x118407fa5ddc3ae99601072d41969436210a054f41e3d070d8007bf81881aed0c1da1071fc7901d6f07be81dfa06aac1f710a1f41f24071dc4d0e078e84d4196b07c88282506cac1b2d62d1ab4b600eba64054ec19660079c1ef81e2077e01aa907dbc287b07c881c75132301e3813307bb81efc06006bac1d633c18c18e507db46edef01af907bf890ec1af1019bfaea1e41073b86f4a068d93c1ddddc46d818361241bba63d72b0401e407be5d06ba06fc1d6007bfc1c723018018e26e607bcf72a086411ab075a41ef4077d01aa507dac287712e201e3412f065941e7807da46ddee01ec1f2207bf01fa507e8c1db926395ba82a041b2406c981832626060d069018331af0659803ae19017e71b71b1eb8fd7b046a43bc192a006fc1ef01ba077c01aa107d9c287307be81c6d12a101e3012b07bd1806b8c1ef606bec1dfe07be0032a5941060d4196200dc723041ce5701f7d076cc182f06c840077906f06dc1d3807bdc1c6a118062e8025d504107bc1406afc1cc1eec077b01a7d07d8c1b7b071cc1ba30ee0974108041f7c075c82fc5ac1831241b26284c80078e86e41eee481abd07107ba86d01dea069ec1f610a1b41ef206bdd0f01baf0788828c1fb407d8c1d3507bc01af5077e01ee806bcd7f470098650041be8067d019780a4065c81bf600b9634043ae58e010a10f1071b81928)) (cond (Nat.blt j 34) 0x133406de40250c48107d840250c08107a981e6c064dc1bed1f0076cc1df907f84bf41ea2403b219601381b7c201f2d5b806095e9c0371914120186f73150035d9141ca9d74b047c41d3b0ed178fed870907b63dd2c12e800dc84104022f06db41cb3079d87b42fc1d37001ef322e063064bb1935cac100d7213041d70fed2109047ab193b4ac15aa01e07b816dc1d7f72301d2286c1b68079dc192806ef81dea07ef8507afc1e7b067981d7e074b81cb0079bde987986ec6c41b66074c06f07e01eff069f2a535cac17796a1843d71b06e7b61281019065a81c700c183e01853e7ae061f41d79d742109041eb9065a00581ff30768c8841ebe6f0064841bb71ba00dca61041dfc0098654041eb0075cc26148601079a41c70071b01b381bc1b1edaf76b041e2a074947b439402a54d41069b82b2a761968107bd80254c4817a61a3074e86c214f5cac1854d72b06d3214e817f00b43108041cb800a1f5181de7077ac1e6006be41b27073cc7a41d15e41cfd4a4379069952883b6a56010eda94805df81d3343d5285a20c1b2d57b00b9544041d3043b00bb13fc1b37066bc01f0141de607fb41f3b0789c606bd01b22063c01cee07de01ba6574074e81d6c4fa069c83ae4c60147e00307be401c840410028a007c9c1f2107bf41c7a1371e7077f41d6806ab81f7406506bf947e1465441e3d138 (cond (Nat.blt j 35) 0x5df01ef337906798027f0074325041f33b5c743a046e01e3f07fc800a1b81f2327c0b10a38c1eaf362701e6a079c028f77f20c1ff1070e01c36fedca89041a8cc8dd0007c94286c0af27a681e680a3d5fc01f01f2b077b81f41aec00c865004035d894106ee01ee706dd8fc41f6b0a2f41f630a2fc1eab0a1d402e99501078e43b7196017e72240edca38043b729601187f418c282a06fd0db68f218a810ba510805db818ed5f6a5c621a041871b610a81002906d04a57c41b0192d07c988801de523f7ed6e906b8c1adf8610f5cac100288283f26d0a2d01ea007ca81bc1efe077841c0d078ec1e6307ae01bab073c41bb5073b41eb400a9530041cc1dac204d03b694e0107107ffc7d3b73ddac10799857f67fa7f5068064a0306db0186c074b01d6d32a4e811f71fa2391ff1f5075c41abb071073009a039c28c1d7023806aea9535cac11fd061a41bc1d29071072001ec1b600f60e5076b0007a26506e8c1eac07ac01ce507bd81db9078dc286223906906cfee76996817f0002835079b01de5078263078e419bf00c7645041cc1ef3076d802619481078bc1eac07fc5cc01961baec76a0419be06fd80321d0c10769c02a590c1078801dba1f707bcd5a2e5b1cac106afde0096320041a1c337073a9a7e8060c4412400edca405f00dca93041cba7ab07cc4007b801e6223906e07bd99 0x1068e81f0d06f881bf046e6a5076f0ac84f6ea3b1ec1661064e01c73070ec4cc1de5078942e98860107ae01e7e078e11801b2c064cc3a418671e1ca6d72b04407ec81bf95605f00f7077ed1d2d3298e810e5063dc1d7c0ca64380418ae0e906fcc0b5ca63a043cc1c2d46363f46406fc5188ec839f2935cac100a643404182100da6450690f5cac10028a42b207aa028af47621c068b81c81ea007a901ea60a3e41f6f2770660a4f81fad07ea490b707afc1bec3ad1c1c642a6b5da93a043b6d4a010c1f65b5c742a041c41e71066cd55f60028a02ae0e307a9028ab4721028f527306e079f029292418240a0e2e761d2810669d291ca0007ccc287e0e12ac0a2a5607a891c3fb6ea2410a3c89c1f07e982c01eb806f94e981beb07be81fa206badfec1f680a4dc0254c40106a079e108c1f7d06898dc01e7e17212006698c159c41da8129071801c2c076c89e01e6c07da4290fddfef2a75cac108283f0a607bf01d316c8c800bd2a8070a81f6763662a06fb858818e61ed0639418e27a40648c1e2a7610a810028780bb07abc292107ebc1be607007bd428ed07ae4286a066079d01e7c06e91ff06077b01dea00fd875048909d4206fac289eccdf88c42901c800b907cec1ef700b8642041df9076a5bf48bc02e5918100287307aa82d81841e6f0a3f1fdc28e807ad0fb4600f7645041d28)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x12e2001c797680a58c1dc03baedcfeab0403b8068e803b7068ec03b6ed8fa7b0403b416b00ecc6dc03b233b00ec7b6bdd2c100ebfb67dd2c100eb45f401e1621a70b0401bf421a70b0401bd0748801bc074a401bb72a006e81a20006e41d2a006e0192700e884a003a1074c403a0074d8037f37300df81d3800df41d3900df3fb6a124100de89c003792b400de3fb610a4100dd8d900375077a40374fed4329040372078e8037126d00dc3fb69c24100db84f4036dfeda40904036bfeda209040369079c4017d36813e005f01eab005ec1eac005e81eaf005e41eb0005e01eb3005dc1eb4005dbdd484241005d01eb3005cff5084241005c7b5084241005bf71084241005b769084241005af61084241005a4ddc0168060bc01671310059a9d084241005901ea50028ab00dba810400a2a8e90007eb07e8007e8c036a5d410028a63240028f90e7001efe00f765504032400fed430400a281c84007e88036611c10028f1009864204007c981f8007c943a4007e8802a60dc1001fbb009853004007ee00360c841001fb9531001fb800c732504007ed8029cc941001fb1673001fb006188007ec801d0c9c1001ef4007541704007ebc2fc007eb8025c8441001fac007521204007ea9dd8007ea401d08401001fed00a72030400f500421030402be0f30ef07ac01eb207ad01f2907ddc28bb (cond (Nat.blt j 38) 0x480748a4e9d0a81136a1d0241401fae06507e883b724e0106fc41aef0a3b04074dc19e6280070f01afc2760777f5072b830a3dc19e5074e01d30341fa006fc028eb074d820a9cc1df613407eb0b0a10028a81c1dc6001c34074f0182c0a3bc1e01bf007ee80070e41af92730fd3028767be0c1c33074ec1fe50a3b802a58d41066d81fb80767c1932281caa0737f100bd01af70a3c819e0074cc1d2b201f7b06fac28e6074c42834078a4af41f04184bc2d9486010a9b6db21d681006874a40b05b0a52e106cd4006d06e7eb0a1fc1de868b801b3496da72a0428c1a0007206e5d2e818790779bea1d024107294287c06b065e40070b89a03842fc40a3a419b7074a828330c282b074a028bd06f881f7207006ba95c84b05b98006e881dfe06f2b2001c25074b41fb70a3801aed06f85cc01fab06800388283307ef81fbc07ed84ace0a1f41d30076c028bf073b0206bb01be072f07ea819c00e107ed41fbd12a34287c076bc1cbf1ac073ac1ffc0a0c81d2f0a3881be90a2f87e029710680769c1ee906f07ea41902f4cb019380a2b8025884817e10ed92180428a400d9321045375202070d09f9d9800a5ac1e252e92428780ff0fa07e07c36f00ed325041c3e06ea803b50d410a433b18400296807888296a1828750fc138ca9d42b041e42902884ecce4cfaebfb22810feb95807b1ff52c1 0x44cc2db23b5d281343ec1cb907fd43d02cc2e82e25b690a81060f40072d7213b4ac11770f9001c370a7a470aae828b00a9901e01da153ada7432907e9d0ca4100a7425044b01ff60a717b066e818b2b6ed84a043c610f68ac1072a019ac001c81d7b534079dc5d428ee7029e30a7841e2f0ba077e41b7906dec1f3b0e10f50a3a01ffb07ed44804882d84bc2ddd8c0290c9413428260ed965804196220cd862818320688aa5b10ac1075e8cec292d3690668819f607fa823373b00e6072c01fe80bd0ea0680af00cdffb290241b5ca73a042b05880077e81fea0eb9658050841b2f3e23640028e54c1f320789828bf0ae14193b07ff829b80ec0b107eb1ce82b4296f077c05b01a428af0a2b41d34074a02867060ac34203ff3af3e1368079ab2a761ac12f23bc0029b80b6079b0e9cdd0ea219750ac10bd00f078882a270a3841f2e0a2ec2a88bc29b40e80ad07ea1cd85a01b6e0f506db03cc1fb20a1d429b60b4077b02a64075881c68642929075a89e42873b6ca75a0403729c41101d2e064b81d240a1842869066d81d660a3eedb2a4e812ed3ba3f918efc2e41ca11edb214e81001d650a1b81fad077bcc981fbf0ae07ee46a85c42b04ce42ea14e0132a3b6069ccfd419b1b95ed4b04ee82d214f50ac1001fb6b6ca85a0729fb52c1a85d42b042bc00a2cd70f7073901cee0a0c41b20)) (cond (Nat.blt j 40) 0x10e6060dc2a2813c7aa0aaf01de257b077981afa06ae9eec40a9801bfe074881f7e0fb7f70c182f95c643a0428670a1950e10dc9c800660e40b70778028e57b306bdd48d7d9cadcb400650e33018640fe07fe42d81dbf06bddee0183406adc2a251392612627a70a6f02a230ff0aae55e01de306aedfec90a5d01dbb077851c01aef47346a0028342c18630a8904e03f41ff87a60a888036a1cc10630b416916a06fa453e146b0c3dc186593c842a04ea01ba642b001860dca8709041f70429004a83ac3cc036a10c1061800060f03d828370699029b243a07fec29fd1310a7ec3dc182b7f30eb643805e8c6f81976091911a51a8ac11b048c043d43c43e26712d01a0abb41c320ab0aab81db456d076e020f30f216b062981d62062a828a5066801b700028251660a8b590abb01c310a3882a760b70aa0aab41db356c076dc1cb30a6c0283307fdc1fed0edc748041bf206db84b0197e068ec1801cfa076a01db400ba8360429660a4e819bf068bc6e419e400a63270491819ec063904b6ca74a0513c03ea1d41201af4004abb2bf5ec1066dc49019bc072f800a2072ac19b9441dab564137139ecaf74b045066d3fb29c241402f8007f072a0e0ab841c26068c41daa0a4f419b60aa881da8561076b01974075f82a6b07a90d9d0d43fad96011ed729d2811236c19b1066d82a651641019e2132 (cond (Nat.blt j 41) 0x10790ec965807aff72681c96d72b0400a10acd01c79241a69061c43c81a018a013a0ff0a29c2af5077ed6d01dff0679c1af03be0623d9982e594a010086525044c818b206a881dfb0a6b829c2a220fb96580429ff077b8283c070e028780a8f04e01c32ba8fd7b04bc25aa10a8116e070130a96d72b0419292e0b6eda4a058f48807f419fe0018018780a8e45b44c8282d7bb0790acb02ab60ea0abb49068bd55350a9c41d3307ebc4b023300a7f028e82e3760003a42aec0780acac2ab5201a2e534502a7007eb84adf061dc4c4282c0f60619c1aea0609c2a3816c074c81eba077c81b2a7eb0a7b42836070c83b6d960100db96104b00dc96705edc286f0a8cc4bd6a01df31651382a1069f029a4077ac28f47e295a621a04ce54c58e4dd1ce59461c2c193a651a0406018700a8c45944a828257b30a8bcf0710e217806fdc207e9c4f028613ef451e405c186f1290a0b8032e5841101bc5d46af727ddac10bf17506fd02a2e1620a089ec02a2c304886e020a0f8ec503b43ec437476003fc29641210be06d17406fcc5cd4061b02a2d1611260a085ebc2a2b1270eb070858d428bc36d2e01ff4750f93eb013061ac2a2c1601250a081eb829e10a0901b02f42a8317217326ea35d2c106fc41fa10ff298cc2aa40a2e83dcaf8fa51cc00bb07b811061a448c2a24f218a810edc958041ffc068 0x400c2b6f0020adc001200ac8c1f25078a57881e2d0af0ad881ca70a2d46077ac1a3d0acb828fe0a3f019f50a3e81be91680a2a425e006d841b214a047f06aa8ae8292e06ad81e250a6f800ff0ac881e285e1078b02b82b610729828b4141a3c067d01dea0acb428f906fa059c28a80a9c18fc28fd072886d41c34085881fbe17942c4a04b606c901b3847733d078a88c029bd003f82b46d01c331b30ac841e275e0078ac2b600729428b3101a3b067cc1de90acb028f806f9c59828a70a3f01e250a4d07dc2078a429bc068d81a372b30ab981bf14761394b542b003f42b06cc1c321b21e80ac801e265bf078a82b3f0729028b20c1a3a067c81de80acac28f706f982a6e0a3ec1ca006cd836994e0147d1311761373ab13d23d0a68800aa0acf41ca20a2c04a03ec2afe078916f41e28071062a458d2067c01af93e706b2821b113e3f0062b00242a449c2b3c0728428af0fa0abf41e235bc0789d1067bc1af8077e42c41c018a81620a19c1c630a9a45f42a670670ab981a3f064dd4ccfb01f670c5f05ed2e48f4183e06d852801f6dbb2128100706e062982a6717b0a70ace82ae4068f54c402ea1101061c03dc2afa078816e41e243819ec077d81934071f87204fc49028ac06bd4f8c19c4e418b90a2801dfe06aa41e220a6d58c819e00ae0a1901c600a9905808a41a2a22c3727b69281))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x50906841d6e7b6928132b6ab26c6a9069a89a4023916306ff41c7b4bb17e66f1b50a2fd2d81aec2f10029f30a7dc2b38078f97dc1e62067d81f3a2380addc296d1620a9c428be0a28828780ad066c81aeb1b8142ab40aac01f36071a82a6f1a74e810206cd83071e92d018ab2ef0a3880481e3d5f6078ec60acdc1e6107ce48dc2b76072ec28e9161062c81b32069c43acd94907e8481d7e92e93cc1878002b36078f17d41e6006ce08d85801b74060d41f38068a01b345f306fe018b0061e13c939429d3c13904f8023513f0aa1b5078ec1b730a1d418340acd57d01e3f07cdc2b74072e428e74e03fe4aa06cc01b7213d0689c1b330a2fd1c818772ec06cdc023413e0a9b42a46d02b34078e97cc1e3e0adcc1cb80a3992c81b36092fcff4187606cbc1b3200e2330adc81e39067c42a6c0a2e419ad0a1cc287d5f2078dc02e50d010acc81e3c07cd01cb60a3903a0a06890398d801a6c2f2101f7c2a90bdb9ec84a048b06c06bc6b92d08061c828a74edda84329057cc024a22f0adb81cb30a3848c0025d05410abd41a705ab96a843a042c41d65074ff72a10a41b9ec83a04fc08986a428a31a80a600eda25041d7a0a2a06b000aca41e2f5e8078cc1b2b2291330a9881f86a41b670a1a418280a1cc1f2b06fac18a443306c9d7984c418a3061ac19ef07a07b0050a6ac01088c01029b7 (cond (Nat.blt j 44) 0x1311ed1f402e551810a2cc9cc5f43a07cc990c0a8e01fe506cb1f882b360a3e42bb2073dc29252740660ace81ab5208e42b3e0a6a81cf50639402e59101b5ca64a0402e9910107f801fbc36106fc818e600da9450421eb0769ca841aa5069fcb989f8cbd3905dc04be4bd1760eca958053892fc00660a2b028f228292626c0aeac1cf00a3f89b5f0accc1aae00d86450422fa0ef06a84b887a8eb81aa5628002ba9073b828fc32b071d01aa41b93ad0018c191af08d42a6a2dee028a92691730be1e923ab94c73b042a2d074802ab60a3b860a3f829770a7942b290ae9c1cec0a3e89a5b0acbc1aaa1b81b51bf468073c81cf0b9d843a05ab878caccad8306bd0f2ff06da41b6506d881aa1350c06b729b612c13373a0273001fb1079bc5e2e761928101e2630ae881ce716d0ad8c1e6962206e841e67079b520c6a028a306189ad9ec81e65009653204b1b20c1cec2801fe065b93dc28e901b682b60079997fc1e6a06d8898530ac9c1aa20a9f43906b41e643c19fe06df81f6226016a0adfc2a610a39828aa0a2802d419ba06bcc1a76060fc7802aae0edb958046d90fc5b86ec7801a70622b9da84a043068c032590e0106ced7e99a0187f06cf8bd468c2b818304f60688c5953a805c8f05981e6206de8287c060ec28e25fb07980b0adec1ce00a3b818b706cdc1a76a96d84b0418b70ef 0x400a92ae1b8187cc28f8073d028ee0a4d02afa22e1c28f00a4e829720afb41978076981b350eba538042a7206fac1fff07f8c1fbf07acdfe95071ec3ad50e01070b803ad9501ebfdc5a051f932280020a494aa42be8071b41c293a3074a402a80af9c1d2c0a4e819829fd0a588296022e087bc7b47ac1c76071c01c285f906580197207888193e00294288aa0a801ebd0ad9019429fc22d36e0a4f429610a8902b682a70af981d2b1b10aaa029670a4b428e70fc227278343b6e520107507aa82a6f076a8297709be5fd418f206bd81d7a06ddc1da00a2a01ee0325079d87b0fa4286846f7b33783e02221e57ad7b42b32b0002801d01ea90a9b81fad07ec402e50d810a6cc2b650a4d81ab706be01af306bf5fecc942a63070986dc6d9fb41fe4076801da20eda5480461ff076e694f5cac1b9c853a06d3294e8136ccaed85a053e440d3c53d0007906d07a882a6707ea93b93b43fae52010eca948053c53b8027b1a50f01fb26c0a3941ce10a2ed90a4d540a9801fed181aea33d07ec421fa4fd3be062b81e6106d8400750a2eae7150e81c54d72b041dacbaedc5a041e6b06cf400700710a2d89d86803ac7d899cf0a8ec28fc5029302770690acf41ab86e9391fc2aee0c1cb86ac0829ad06c8c18e934292032532d001c1f901fe507f853dd3b07c45f41dad33506aacbb0006e06f48292a)) (cond (Nat.blt j 47) (cond (Nat.blt j 46) 0x10b1941b630779c28b5074cc8cc3003b5d0c1daa2370abcc29360a99c29ac0a6a81b61070d49e1d941b624bb077993a50d428b40a9ac9848c84d256a10a81003ac1da80acf09c2e7218e812e4082bb006cf8fa4c078d4064296a081f7a0a2c02a6722e0cb9000ea0e80abf1a10292f0a4ec1da507e9c1ab5077842aac07bd418fc1400e90e70abed90c292e0a5a01da40b0ac7d81d70074b256a10e810aaa81ef3063e830039550768828a607db88a82a636a427c072e80508b8293307e8c2a3c0acd49a450a98828af22b06ae18a55bfaff21a81575c87fd4b0719750ac126d0101ef278074ac1cf356b572002fc29600abcdcdd3076e03f428a62230050af940142f42c40182a380082418f60070a8e80202e80250c4c10070b9009421304014afc0109bc00c2c2c0020b0b400b12b60afd47801d3a3c2ae50a5885a8e0ac887ec8d829200a3d8193106ed01930082bb607af19d41bf407b8018b51277293b3064a41cf8002c8e0a4c480a1dc2ae40eb921804c1f90a3d04b9c862a047c82aff2330a4fc2b743ad077e41b220eb9518043ac00af0ac28292d115bc90abf48c4ac8aa81ee70adb8ac42bf0074d42ae01651bb1f60a3c4192c06ebc2bf2237378077e4a8ae5b1cec10a9a429360a3c8293c0a5d0dc41ff0074c81dac06fb82a7507f89ff42822070c856003ae150118ed1822d 0x15b85a20c1afca65c72b041c625a95a806756a2b5001d84981de30addcaacbf01b3e0aba82c2707ffc3fae5a015a41eb27e079987b02a80067124074077842b75301fe30a8d8aa4be81b3c0aba1a601f3124af02aa2074bcad90eae729d6811e307ee02a7b0a3b89a8fbc2b7627426d0a5c860b0901af64b0093ad3fc9cc7ac297e0019c1c84882c23070841dbf07f841aef067c43b2a5a01b9ca53a0429f297b52c12780798079829000fe06e076ec1fbd0a9d832b60a9f028e9265064c82b6f2a32f406cd81b7706ab01af2073942abc4fa07bb41ee3b9ca63a041c3806fad5f9d5602ab003f01b01930076e42b6d2a12f206cd09982b6f00d8743040371d0c1074b41da352257c06dcc1aa8070d41ce10aae01d7f0759d6a94fc5b13c48fc18ea003e5d069076d82b6a27e2ef2630a6902aff7710e00ac07c801df206fbc2abf4e7077f87088a0ac4c1000f806606877007bfc2abe077f42c6f06db41db52620ada49f4bb81bee4e6077c4186c0a68c2b6b0a9da569d0a810748828e22684f32a923d2b60a5d07072f86a419bb1aa06cb06b13854e89c01e3a0a5c899c9d07c88e400f606668bc42d40361d0410a9ccab0ab84b9da74a0400632a923806cc45940583c8188bb419a50b14e922fb9ca83a041cb81251aab9fd74a06e7b60e81272078b8296a26922822f078d800ee79d981ef5) (cond (Nat.blt j 48) 0x42a2a33107688c8cd9c2ae9b9f743a06a1fb52c117d074801d302765655e3002e02bd716850d65b702ab0078fc2b2647b07cdc1b060ab98bfcc80490cd81fc3142be54ebdc6f74b04bac3fc00b420599a402d85901f39b9da43a0430ab8cbf09f90ecb84a88aa8ea00245902d02a971664d5082ae22fc078ec2b2207ccc1a11dd79d5cc1c6b2710b64a40a05be01216340d217594078e82b2107cc819d1d81fec0a4b8ad0aa420afe97995c83ecdc49c0b90dc96f401cf44588292d2a80abc8fb41e390ac8003618941334081e7a4e40780051602d034a4d1078dd1cc2afe0aaa0b8c99ce949b56a0015212600540025948810030a7cc00c2b61005078fc018a8c0142ba90040aea80102afc00407b13506f9c00c4d01df100513666b0050a6fc01429e00040a78400c2aa50020afb800c2001f01cc50a0cc1d3b0a98029eb2e40aaa81f3d07ef42af007894007b0a6e0297c0a5c09e09d4bccbb41da2077e82aef0c9cc8ec2a710a7a01f38081aff07ab81abb072f09841b382f80aaa4b88023c07fac2aa22742712b32272ee075f49801aba001bc296e276273073c81c300b0a01d660a5e8bac1df60ab9c2b76066e419f807be019e4063dc1ea8075a99fd8a0ad0006b12807807ef41de50adec2b7907f9c9c8ab42aa02fe79c401b600abb01f35064f0d2e00aa981fb10a3cc9e49bcfd05 0x400830661a416300320b8000cdf400c3c4ce000c3c0b9400c2afd0030682fa0020672ee003a01943881843801901c03b1506b7818c30ac802afa5e2334081b73235071f1ec91855a91c8cc0b9c29cce001c1b85f540eb06c06a7418820abe4ccc1d625aa2a80ed47f1ec0b72e05f50a60060690ea7419d306d06b5a80a08c2075848d95d8a9d7d0015e481981801b429642bf56107692a7b61a8106af8cdc8ac8c41a3c091b8ba0bd49ccae801777039ccdcbf8dbc7a96d42b0453220019018818180e30e5385d41981a02bf80b090bf0db6e729ce8114cac2af207ff4282553c0a8ce19750ec12302e92ff2c8f429ea0a7c3a9ff52c156eb9ea73a057ac9f800644d506025f1700b70afc4aed1985365865d72b06a5b5cec10a8b42b2c1a34f100fd743042901d7c0180bc16c4db7c5742be918bc0bbd2d003f5d181))))))

theorem ok : empty (outer blk 49 700 50 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 49 700 50 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2253 : CC8.value h 2253 = h 8 12 13 := CC8.value_turn h 8 12 13
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · revert h678
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert h789
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert hl
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v18, v291, v564]
      cases h 0 1 2 <;> cases h 1 2 3 <;> cases h 2 3 4 <;> decide
    · revert hr
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021, v3294, v3567]
      cases h 11 12 13 <;> cases h 12 13 14 <;> cases h 13 14 15 <;> decide
    · revert c0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110, v2475]
      cases h 4 5 6 <;> cases h 9 10 11 <;> decide
    · revert c1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1110]
      cases h 4 5 6 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2253]
      cases h 8 12 13 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

end OMACombCase2


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_case2Proof
