import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1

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
  ¬ (h 2 7 8 = true ∧ h 6 8 10 = true) →
  ¬ (h 2 7 8 = true) →
  ¬ (h 7 8 10 = true) →
  h 4 10 12 = true →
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
  ¬ (h 2 7 8 = true ∧ h 6 8 10 = true) →
  ¬ (h 2 7 8 = true) →
  ¬ (h 7 8 10 = true) →
  ¬ (h 4 10 12 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 4 10 12 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1


namespace OMACombCase1


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1962 original clauses, 387
learned clauses, 12598 unit-propagation hints, max 89 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [N D J K], [N J K M], [P F M Q]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m2F A B D J, .m2T A B D J, .m3T A B D J, .m1F A B D M,
  .m2F A B D M, .m3F A B D M, .m1T A B E F, .m2F A B E F, .m3T A B E F, .m1T A B E G, .m3T A B E G, .m3T A B E I,
  .m3T A B F G, .m1F A B F J, .m1F A B F M, .m2T A B G I, .m1F A B G J, .m3F A B J M, .m3F A B M Q, .m3F A D E F,
  .m3F A D E J, .m3T A D E J, .m1T A D E K, .m1T A D F G, .m3T A D F G, .m1F A D F J, .m3F A D F J, .m3T A D F J
]
private def sp1 : List (OrigSpec) := [
  .m2F A D F K, .m2F A D F M, .m3F A D F M, .m1F A D G J, .m3F A D G J, .m1F A D I J, .m2F A D J K, .m3F A D J K,
  .m3T A D J L, .m3F A D J M, .m3F A D M Q, .m3T A E F G, .m3T A E F I, .m3T A E F K, .m1T A F G L, .m2T A F G O,
  .m3T A F G O, .m1F A F I J, .m3T A G I K, .m3T A G I L, .m3T A G I O, .m3T A G K L, .m3F A G L O, .m3F A J K Q,
  .m1T B D E F, .m3T B D E F, .m1T B D E G, .m1T B D E J, .m3T B D E J, .m1T B D F G, .m3T B D F G, .m1F B D F J
]
private def sp2 : List (OrigSpec) := [
  .m3F B D F J, .m3F B D F M, .m2T B D G I, .m1F B D G J, .m3F B D G J, .m3F B D G K, .m1F B D I J, .m3F B D J K,
  .m3T B D J L, .m2F B D J M, .m3F B D J M, .m3F B D J Q, .m3F B D M O, .m1F B D M Q, .m3F B D M Q, .m3F B D M R,
  .m3T B E F G, .m2F B E F J, .m3T B E F J, .m1F B E G J, .m1F B E I J, .m2F B F G J, .m3T B F G L, .m3T B F G M,
  .m1F B F I J, .m2T B F I L, .m3T B F I M, .m3T B F I O, .m3T B F J O, .m3T B G I L, .m3T B G I O, .m2F B J M Q
]
private def sp3 : List (OrigSpec) := [
  .m3F B J M Q, .m1F D E F G, .m1F D E F I, .m3F D E F I, .m1F D E F J, .m2F D E F J, .m3F D E F J, .m2F D E F K,
  .m1F D E F M, .m2F D E F M, .m2T D E G I, .m1F D E G J, .m3F D E G L, .m1F D E I J, .m1F D E I Q, .m1F D E J K,
  .m1F D E J M, .m3F D E J M, .m1F D E K M, .m1F D E M Q, .m2F D E M Q, .m1F D F G I, .m3F D F G I, .m2F D F G J,
  .m3T D F G J, .m3T D F G K, .m2T D F G L, .m3T D F G L, .m3T D F G O, .m1F D F I J, .m1F D F I K, .m3T D F I K
]
private def sp4 : List (OrigSpec) := [
  .m2T D F I L, .m3T D F I L, .m2T D F I O, .m3T D F I O, .m1F D F J K, .m3F D F J K, .m2T D F J L, .m1F D F J M,
  .m1T D F J M, .m3T D F J M, .m3T D F J Q, .m3T D F J R, .m1F D F K M, .m3F D F K M, .m1F D F K Q, .m3T D F M Q,
  .m1F D F M R, .m1F D G I J, .m2T D G I L, .m2T D G I O, .m3T D G I O, .m2T D G J K, .m3T D G J L, .m2T D G J O,
  .m3T D G J O, .m1F D G K M, .m2T D I J K, .m2T D I J L, .m1F D I J O, .m1F D I J Q, .m2F D J K M, .m3F D J K M
]
private def sp5 : List (OrigSpec) := [
  .m1F D J K O, .m3F D J K O, .m2F D J K Q, .m3F D J K Q, .m2F D J M O, .m3F D J M O, .m2F D J M Q, .m3F D J M Q,
  .m2F D J O Q, .m2F D J O R, .m3F D J O R, .m2F D J Q R, .m2T D K M Q, .m1F D M O Q, .m3F D M O Q, .m3F D M O R,
  .m3F D M O S, .m1F D M Q R, .m2F D M Q R, .m3F D M Q R, .m2F E F G I, .m3F E F G I, .m3T E F G J, .m2T E F G L,
  .m3T E F G L, .m2T E F G O, .m3T E F G O, .m1F E F I J, .m1F E F I K, .m2T E F I L, .m3T E F I L, .m1T E F I M
]
private def sp6 : List (OrigSpec) := [
  .m3T E F I M, .m1T E F J K, .m2F E F J K, .m3F E F J K, .m2T E F J L, .m2F E F J M, .m3F E F J M, .m3T E F J M,
  .m2T E F K L, .m3F E F K M, .m2T E F M Q, .m1F E G I J, .m3F E G I J, .m1F E G I L, .m1T E G I L, .m2T E G I L,
  .m3T E G I L, .m2T E G I O, .m3T E G I O, .m2T E G J L, .m3T E G J L, .m3T E G L O, .m2T E I J K, .m3F E I L O,
  .m3T E I L O, .m3F E J K M, .m3F E J K O, .m3F E J K Q, .m3T E L O R, .m3T E L Q R, .m3F E M O Q, .m3F E M O R
]
private def sp7 : List (OrigSpec) := [
  .m2F E M Q R, .m3T E O Q R, .m1F F G I J, .m3F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L,
  .m3F F G I L, .m1F F G I O, .m3F F G I O, .m1T F G K L, .m2F F G K L, .m3F F G K O, .m3F F G L O, .m1F F I J K,
  .m2T F I J K, .m1F F I J L, .m1F F I J M, .m2F F I J M, .m1F F I J O, .m1F F I J Q, .m2F F I K M, .m3F F I K M,
  .m3F F I L O, .m2F F I M Q, .m2F F I O Q, .m2T F J K L, .m3T F J K L, .m1F F J K M, .m2F F J K M, .m3F F J K M
]
private def sp8 : List (OrigSpec) := [
  .m1F F J K O, .m3F F J K O, .m2F F J K Q, .m3F F J K Q, .m2F F J K S, .m3F F J K S, .m1T F J M Q, .m2F F J M Q,
  .m3F F J M Q, .m2F F J M T, .m3F F J M T, .m1F F J O Q, .m2F F J O Q, .m3F F J O Q, .m2F F K M Q, .m3F F K M Q,
  .m2F F K M S, .m3F F K M S, .m3T F K O S, .m3F F K Q R, .m2F F L M Q, .m1F F M O Q, .m3F F M O Q, .m3F F M O R,
  .m2T F M Q R, .m3T F M Q R, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m2T G I J L, .m3F G I J M, .m1F G I J O
]
private def sp9 : List (OrigSpec) := [
  .m3F G I J O, .m1T G I K L, .m2T G I K L, .m3T G I K L, .m2F G I K M, .m1F G I K O, .m2T G I K O, .m1F G I L O,
  .m1T G I L O, .m2T G I L O, .m3F G I L O, .m3T G I L O, .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m2T G I L R,
  .m3T G I L R, .m2T G I O R, .m2T G J K L, .m3T G J K L, .m3T G J K O, .m1T G K L O, .m3F G K L O, .m1T G K M O,
  .m2T G K M O, .m2T G K O R, .m1T G L M O, .m3T G L M O, .m3T G L M Q, .m3T G L O Q, .m2T G L O R, .m3T G L O R
]
private def sp10 : List (OrigSpec) := [
  .m3T G L Q R, .m2T G M O R, .m3T G O Q R, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m1T I J K O, .m3T I J K O,
  .m3T I J K Q, .m3T I J K R, .m1T I J L O, .m2T I J L O, .m1T I J L Q, .m2T I J L R, .m1F I J O Q, .m3F I J O Q,
  .m2T I J O R, .m2F I K L M, .m2F I K L O, .m2F I K L Q, .m1F I K M Q, .m2T I K O R, .m3T I K O R, .m2F I L M Q,
  .m3T I L M R, .m1F I L O Q, .m1T I L O Q, .m2F I L O Q, .m2T I L O Q, .m1T I L O R, .m2F I L O R, .m2T I L O R
]
private def sp11 : List (OrigSpec) := [
  .m3T I L O R, .m2T I L O S, .m3T I L O S, .m1T I L Q R, .m2T I L Q R, .m2T I L R S, .m3T I L R S, .m2T I M Q R,
  .m2T I O Q R, .m3T I O Q R, .m1F I O Q S, .m2F I O R S, .m1T J K L M, .m1T J K L Q, .m1F J K M O, .m3F J K M O,
  .m1F J K M Q, .m3F J K M Q, .m2F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O R,
  .m1F J K Q R, .m3F J K Q R, .m2F J L O Q, .m3F J M O Q, .m1F J M O R, .m2T J M Q R, .m3F J M Q R, .m3F J M R S
]
private def sp12 : List (OrigSpec) := [
  .m2F J O R S, .m2F K L M R, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m2T K M O R,
  .m1T K M O T, .m2F K M O T, .m3T K M O T, .m2T K M Q R, .m3T K M Q R, .m1T K M Q T, .m3F K M Q T, .m2T K M S T,
  .m2F K O Q S, .m2T K O Q T, .m3T K O Q T, .m2F K O R S, .m2T K O R S, .m2F K Q S T, .m1T L M O R, .m2T L M Q R,
  .m1F L O Q R, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m1F L O Q S, .m2T L O R S, .m2F L Q R S, .m3F L Q R S
]
private def sp13 : List (OrigSpec) := [
  .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O Q T, .m3F M O Q T, .m3F M O R S, .m2F M O R T,
  .m3F M O R T, .m2F M O S T, .m2F M Q R S, .m3F M Q R S, .m3F M Q R T, .m2F M Q S T, .m1T O Q R S, .m2F O Q R S,
  .m1T O Q R T, .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m1F O R S T, .m1T O R S T, .m2F O R S T, .m2T O R S T,
  .m3F O R S T, .m3T O R S T, .m1F Q R S T, .m2F Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G
]
private def sp14 : List (OrigSpec) := [
  .k5 A B D E I, .k5 A B D E J, .k5 A B D E L, .k5 A B D E O, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D G I,
  .k5 A B D G L, .k5 A B D I L, .k5 A B D I O, .k5 A B D J L, .k5 A B D J O, .k5 A B D J Q, .k5 A B D J R, .k5 A B D M R,
  .k5 A B E F G, .k5 A B E G I, .k5 A B E G L, .k5 A B E G O, .k5 A B E I L, .k5 A B E I O, .k5 A B E J L, .k5 A B F G L,
  .k5 A B F G O, .k5 A B F I L, .k5 A B F J L, .k5 A B F K L, .k5 A B G I L, .k5 A B G I O, .k5 A B G K L, .k5 A B G L O
]
private def sp15 : List (OrigSpec) := [
  .k5 A B G L R, .k5 A D E F G, .k5 A D E F I, .k5 A D E F L, .k5 A D E G L, .k5 A D E I L, .k5 A D E I O, .k5 A D F G L,
  .k5 A D F G O, .k5 A D F I L, .k5 A D F I O, .k5 A D F I R, .k5 A D F J L, .k5 A D F J O, .k5 A D F O S, .k5 A D G I L,
  .k5 A D G I O, .k5 A D G J L, .k5 A D G L O, .k5 A D G O R, .k5 A D I J K, .k5 A D I L O, .k5 A D J M O, .k5 A D J M Q,
  .k5 A D J O R, .k5 A D L O R, .k5 A E F G K, .k5 A E F G L, .k5 A E F G O, .k5 A E F I L, .k5 A E F K L, .k5 A E G I L
]
private def sp16 : List (OrigSpec) := [
  .k5 A E G I O, .k5 A E G I R, .k5 A E G K L, .k5 A E G L O, .k5 A E G L R, .k5 A E I L O, .k5 A E I O R, .k5 A E J K L,
  .k5 A F G K L, .k5 A F G L O, .k5 A F G M O, .k5 A F G O R, .k5 A F I L O, .k5 A F J K L, .k5 A F J K Q, .k5 A F L O R,
  .k5 A G I K L, .k5 A G I L O, .k5 A G I L Q, .k5 A G I L R, .k5 A G I O R, .k5 A G I Q R, .k5 A G I R S, .k5 A G J K L,
  .k5 A G J L O, .k5 A G J M O, .k5 A G K R S, .k5 A G L O S, .k5 A G L R S, .k5 A G O R S, .k5 A I J K L, .k5 A I J K Q
]
private def sp17 : List (OrigSpec) := [
  .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F L, .k5 B D E F O, .k5 B D E G I, .k5 B D E G L, .k5 B D E G O,
  .k5 B D E I L, .k5 B D E I O, .k5 B D E J L, .k5 B D E J M, .k5 B D E J O, .k5 B D E K L, .k5 B D E M Q, .k5 B D F G J,
  .k5 B D F G L, .k5 B D F G O, .k5 B D F I L, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O, .k5 B D F J Q,
  .k5 B D F K L, .k5 B D F K O, .k5 B D F M O, .k5 B D F M Q, .k5 B D F Q R, .k5 B D G I L, .k5 B D G I O, .k5 B D G J L
]
private def sp18 : List (OrigSpec) := [
  .k5 B D G J O, .k5 B D G L O, .k5 B D I L O, .k5 B D I L Q, .k5 B D I O R, .k5 B D J L O, .k5 B D J O R, .k5 B D J Q R,
  .k5 B D K O R, .k5 B D L O S, .k5 B D O Q R, .k5 B E F G L, .k5 B E F G O, .k5 B E F I L, .k5 B E F I O, .k5 B E F I R,
  .k5 B E F J L, .k5 B E F J M, .k5 B E F J O, .k5 B E F K L, .k5 B E F K O, .k5 B E F M Q, .k5 B E G I L, .k5 B E G I O,
  .k5 B E G J L, .k5 B E G L O, .k5 B E I K L, .k5 B E I L O, .k5 B E I L R, .k5 B E I O R, .k5 B E J K L, .k5 B E J L O
]
private def sp19 : List (OrigSpec) := [
  .k5 B E J O R, .k5 B E L O R, .k5 B F G K L, .k5 B F G L O, .k5 B F G L Q, .k5 B F G L R, .k5 B F I K L, .k5 B F I L O,
  .k5 B F I L R, .k5 B F I O R, .k5 B F I O S, .k5 B F I Q R, .k5 B F J K L, .k5 B F J O R, .k5 B F L O R, .k5 B F M Q R,
  .k5 B F M Q T, .k5 B F O R S, .k5 B G I J K, .k5 B G I K L, .k5 B G I L O, .k5 B G I L Q, .k5 B G I L R, .k5 B G I O R,
  .k5 B G I O S, .k5 B G I Q R, .k5 B G J K L, .k5 B G J L O, .k5 B G J O R, .k5 B G K R S, .k5 B G L O R, .k5 B G L O S
]
private def sp20 : List (OrigSpec) := [
  .k5 B G L R S, .k5 B G O R S, .k5 B I J K L, .k5 B I J K O, .k5 B I J K R, .k5 B I L O R, .k5 B J K O R, .k5 B J K O S,
  .k5 D E J K L, .k5 D F G K L, .k5 D F G L O, .k5 D F G L R, .k5 D F I J K, .k5 D F I L O, .k5 D F J K L, .k5 D F J K O,
  .k5 D F K L O, .k5 D F K L Q, .k5 D F M Q R, .k5 D G J K L, .k5 D G L R S, .k5 D G O R S, .k5 D I J K L, .k5 D K O Q R,
  .k5 D K O R S, .k5 D M O Q R, .k5 D M R S T, .k5 E F G K L, .k5 E F G L O, .k5 E F G L R, .k5 E F I K L, .k5 E F I L O
]
private def sp21 : List (OrigSpec) := [
  .k5 E F I L Q, .k5 E F I L R, .k5 E F I M O, .k5 E F I O R, .k5 E F I Q R, .k5 E F I R S, .k5 E F J K L, .k5 E F J K O,
  .k5 E F J L O, .k5 E F J M O, .k5 E F J O R, .k5 E F J Q R, .k5 E F K M S, .k5 E F L O R, .k5 E F L Q R, .k5 E F M Q R,
  .k5 E F M Q S, .k5 E G I J K, .k5 E G I K L, .k5 E G I L O, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G I O R,
  .k5 E G I O S, .k5 E G I Q R, .k5 E G I R S, .k5 E G J K L, .k5 E G J L O, .k5 E G J O R, .k5 E G K R S, .k5 E G L O R
]
private def sp22 : List (OrigSpec) := [
  .k5 E G L Q R, .k5 E G L Q S, .k5 E G L R S, .k5 E G O Q R, .k5 E G O R S, .k5 E I J K L, .k5 E I J K O, .k5 E I J K Q,
  .k5 E I J K R, .k5 E I K O R, .k5 E I K Q S, .k5 E I L O R, .k5 E I L Q R, .k5 E I L Q S, .k5 E I L R S, .k5 E I O Q R,
  .k5 E J K O R, .k5 E J K O S, .k5 E J L O T, .k5 E J O Q R, .k5 E J O R S, .k5 E L O Q R, .k5 E L O R S, .k5 E L R S T,
  .k5 E M O Q R, .k5 E M O R S, .k5 E O Q R T, .k5 E O R S T, .k5 F I J K L, .k5 F I J K O, .k5 F I J K Q, .k5 F I J M S
]
private def sp23 : List (OrigSpec) := [
  .k5 F I K M O, .k5 F I K O R, .k5 F I K Q R, .k5 F I L O R, .k5 F I L O S, .k5 F I L Q R, .k5 F J K L O, .k5 F J K L Q,
  .k5 F J K L R, .k5 F J K L S, .k5 F J K O R, .k5 F J K O S, .k5 F J K Q R, .k5 F J K R S, .k5 F J M Q R, .k5 F J O Q R,
  .k5 F K M O R, .k5 F K M Q R, .k5 F K O Q R, .k5 F K O Q T, .k5 F K O R S, .k5 F L O Q R, .k5 F L O R S, .k5 F M Q R S,
  .k5 F M Q R T, .k5 F M Q S T, .k5 F M R S T, .k5 F O Q R T, .k5 F O R S T, .k5 G I J K L, .k5 G I J K O, .k5 G I J K Q
]
private def sp24 : List (OrigSpec) := [
  .k5 G I J K R, .k5 G I K M O, .k5 G I K O R, .k5 G I K O S, .k5 G I K Q R, .k5 G I K Q S, .k5 G I K R S, .k5 G I L M O,
  .k5 G I L O Q, .k5 G I L O R, .k5 G I L O S, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L R S, .k5 G I L R T,
  .k5 G I M Q R, .k5 G I O Q R, .k5 G I O R S, .k5 G I O S T, .k5 G I Q S T, .k5 G I R S T, .k5 G J K L O, .k5 G J K L Q,
  .k5 G J K L S, .k5 G J K O R, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q T, .k5 G J K R S, .k5 G J L O R, .k5 G J L Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 G J L Q S, .k5 G J L R S, .k5 G J M Q R, .k5 G J O Q R, .k5 G J O R T, .k5 G K M O R, .k5 G K M O S, .k5 G K M Q R,
  .k5 G K M R S, .k5 G K O Q R, .k5 G K O Q T, .k5 G K O R S, .k5 G K Q R S, .k5 G K Q S T, .k5 G L O Q R, .k5 G L O R S,
  .k5 G L O R T, .k5 G L O S T, .k5 G L Q R S, .k5 G L Q S T, .k5 G L R S T, .k5 G O Q R S, .k5 G O Q R T, .k5 G O Q S T,
  .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K O Q, .k5 I J K O R
]
private def sp26 : List (OrigSpec) := [
  .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K R S, .k5 I J K S T, .k5 I J L O R, .k5 I J L O S, .k5 I J L Q R,
  .k5 I J L Q S, .k5 I J L R S, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M Q T, .k5 I J M R S, .k5 I J M S T,
  .k5 I J O Q R, .k5 I J O R S, .k5 I J Q R S, .k5 I J Q R T, .k5 I J R S T, .k5 I K M O R, .k5 I K M Q R, .k5 I K M Q T,
  .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O R S, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T, .k5 I K R S T
]
private def sp27 : List (OrigSpec) := [
  .k5 I L O Q R, .k5 I L O R S, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T, .k5 I L R S T, .k5 I M O R S,
  .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 J K O Q T, .k5 J K O R S, .k5 J L O Q R, .k5 J M O Q R,
  .k5 J O Q R T, .k5 J O R S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T, .k5 K O Q S T, .k5 L M O Q R, .k5 L M O R S,
  .k5 L M O R T, .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 O Q R S T
]
private def sp28 : List (OrigSpec) := [
  .k6 A B D F K M, .k6 A B D F K S, .k6 A B D F M O, .k6 A B D F M R, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D F O Q, .k6 A B D F S T,
  .k6 A B D G K M, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J K Q, .k6 A B D K M Q, .k6 A B D K M R, .k6 A B D K M S, .k6 A B D K M T,
  .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D O Q S,
  .k6 A B D O Q T, .k6 A B D O R T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F J M, .k6 A B E F K M, .k6 A B E F L M
]
private def sp29 : List (OrigSpec) := [
  .k6 A B E F M S, .k6 A B E F O Q, .k6 A B E J K M, .k6 A B E J M Q, .k6 A B E J M T, .k6 A B E J O Q, .k6 A B F J K M, .k6 A B F J M Q,
  .k6 A B F J M S, .k6 A B F J M T, .k6 A B G J K M, .k6 A B G J L M, .k6 A B J M Q S, .k6 A B M O R S, .k6 A B M Q R S, .k6 A B M Q S T,
  .k6 A B M R S T, .k6 A B Q R S T, .k6 A D E F J M, .k6 A D E F K M, .k6 A D E F M S, .k6 A D E F M T, .k6 A D E I J M, .k6 A D E J K M,
  .k6 A D E J M S, .k6 A D E Q R S, .k6 A D F G I J, .k6 A D F G I O, .k6 A D F J K M, .k6 A D F K M R, .k6 A D F K M S, .k6 A D F K M T
]
private def sp30 : List (OrigSpec) := [
  .k6 A D F M S T, .k6 A D J K M Q, .k6 A D J K M R, .k6 A D J K M S, .k6 A D J K M T, .k6 A D J K O Q, .k6 A D J K O S, .k6 A D J K Q R,
  .k6 A D J K Q S, .k6 A D J K R S, .k6 A D J L O Q, .k6 A D J L Q R, .k6 A D J M O Q, .k6 A D J M O R, .k6 A D J M Q R, .k6 A D J M Q S,
  .k6 A D J M Q T, .k6 A D J M R S, .k6 A D J M S T, .k6 A D J O Q S, .k6 A D J O Q T, .k6 A D J O R S, .k6 A D J Q R S, .k6 A D J Q R T,
  .k6 A D K L O Q, .k6 A D K O R S, .k6 A D M O Q T, .k6 A D M O R S, .k6 A D M Q R S, .k6 A D M Q R T, .k6 A D M Q S T, .k6 A D M R S T
]
private def sp31 : List (OrigSpec) := [
  .k6 A D Q R S T, .k6 A E F G I J, .k6 A E F G I M, .k6 A E F J K M, .k6 A E F J M T, .k6 A E G J K M, .k6 A E J O Q T, .k6 A E M O R S,
  .k6 A E M Q R S, .k6 A E M R S T, .k6 A F J M R T, .k6 A F J Q R T, .k6 A F K Q R S, .k6 A F M R S T, .k6 A I M O R S, .k6 A J Q R S T,
  .k6 A M O R S T, .k6 A M Q R S T, .k6 B D F G I J, .k6 B D F I K M, .k6 B D F J K M, .k6 B D F J M Q, .k6 B D F K L M, .k6 B D F K M R,
  .k6 B D F K M S, .k6 B D F K M T, .k6 B D F K R S, .k6 B D F M R S, .k6 B D F M R T, .k6 B D F M S T, .k6 B D G I J M, .k6 B D J K M Q
]
private def sp32 : List (OrigSpec) := [
  .k6 B D J K M R, .k6 B D J K M S, .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K O R, .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K Q T,
  .k6 B D J K R S, .k6 B D J K S T, .k6 B D J M O Q, .k6 B D J M Q R, .k6 B D J M Q S, .k6 B D J M Q T, .k6 B D J M R S, .k6 B D J M R T,
  .k6 B D J M S T, .k6 B D J O Q S, .k6 B D J O Q T, .k6 B D J O R T, .k6 B D J Q R T, .k6 B D K L O Q, .k6 B D K O R S, .k6 B D K O S T,
  .k6 B D K Q S T, .k6 B D M O R S, .k6 B D M O R T, .k6 B D M O S T, .k6 B D M Q R S, .k6 B D M Q R T, .k6 B D M Q S T, .k6 B D M R S T
]
private def sp33 : List (OrigSpec) := [
  .k6 B D Q R S T, .k6 B E F G I J, .k6 B E F J K M, .k6 B E F J M S, .k6 B E F J O Q, .k6 B E F K M T, .k6 B E G I J M, .k6 B E G J L M,
  .k6 B E I O Q T, .k6 B F J K M Q, .k6 B F J O R S, .k6 B F M R S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E F G I J, .k6 D E F I J M,
  .k6 D E F I K M, .k6 D E F I K Q, .k6 D E F I L M, .k6 D E F I L R, .k6 D E F J K M, .k6 D E F J L M, .k6 D E F J M O, .k6 D E F J M Q,
  .k6 D E F J M R, .k6 D E F J M S, .k6 D E F J M T, .k6 D E F J O Q, .k6 D E F K M R, .k6 D E F K M S, .k6 D E F K M T, .k6 D E F K Q R
]
private def sp34 : List (OrigSpec) := [
  .k6 D E F M S T, .k6 D E G I J M, .k6 D E G I J R, .k6 D E G I J T, .k6 D E G I K M, .k6 D E G I K O, .k6 D E G I K R, .k6 D E G I O R,
  .k6 D E G J K M, .k6 D E I J M T, .k6 D E I K M Q, .k6 D E I K M R, .k6 D E I K O Q, .k6 D E I K Q R, .k6 D E I K Q S, .k6 D E I L M Q,
  .k6 D E I L M S, .k6 D E I L Q S, .k6 D E I O Q S, .k6 D E I O Q T, .k6 D E J K M Q, .k6 D E J K M R, .k6 D E J K M S, .k6 D E J K M T,
  .k6 D E J K O Q, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J K R S, .k6 D E J L O Q, .k6 D E J M O Q, .k6 D E J M Q R, .k6 D E J M Q S
]
private def sp35 : List (OrigSpec) := [
  .k6 D E J M Q T, .k6 D E J M S T, .k6 D E J O Q S, .k6 D E J O Q T, .k6 D E J O R S, .k6 D E J Q R S, .k6 D E J Q R T, .k6 D E K L O Q,
  .k6 D E L O R T, .k6 D E L O S T, .k6 D E M O Q T, .k6 D E M O R S, .k6 D E M O R T, .k6 D E M O S T, .k6 D E M Q R S, .k6 D E M Q R T,
  .k6 D E M Q S T, .k6 D E M R S T, .k6 D E Q R S T, .k6 D F G I J M, .k6 D F G I J O, .k6 D F G I J Q, .k6 D F G I J S, .k6 D F G I J T,
  .k6 D F G I K M, .k6 D F G I K O, .k6 D F G I L O, .k6 D F G I L R, .k6 D F G I M S, .k6 D F G I O Q, .k6 D F G I R S, .k6 D F G J K M
]
private def sp36 : List (OrigSpec) := [
  .k6 D F G J L M, .k6 D F G J M S, .k6 D F G K M T, .k6 D F G K R S, .k6 D F G L O Q, .k6 D F G L Q R, .k6 D F G M R S, .k6 D F G O R T,
  .k6 D F I J M R, .k6 D F I K M R, .k6 D F I K M S, .k6 D F I K M T, .k6 D F I K O Q, .k6 D F I K Q R, .k6 D F I K Q S, .k6 D F I L M Q,
  .k6 D F I L M S, .k6 D F I M Q R, .k6 D F I M R S, .k6 D F I O Q T, .k6 D F I O R S, .k6 D F I O R T, .k6 D F J K M Q, .k6 D F J K M R,
  .k6 D F J K M S, .k6 D F J K M T, .k6 D F J K O Q, .k6 D F J K Q R, .k6 D F J K Q S, .k6 D F J K R S, .k6 D F J L O Q, .k6 D F J L Q R
]
private def sp37 : List (OrigSpec) := [
  .k6 D F J M O Q, .k6 D F J M Q R, .k6 D F J M S T, .k6 D F J O Q S, .k6 D F J O Q T, .k6 D F J O R S, .k6 D F J O R T, .k6 D F J Q R S,
  .k6 D F J Q R T, .k6 D F J Q S T, .k6 D F K L O Q, .k6 D F K O R S, .k6 D F K Q R S, .k6 D F K Q S T, .k6 D F M O R S, .k6 D F M O R T,
  .k6 D F M R S T, .k6 D F Q R S T, .k6 D G I K M T, .k6 D G I L R S, .k6 D G J K M R, .k6 D G J K M S, .k6 D G J K M T, .k6 D G J K Q S,
  .k6 D G M O R T, .k6 D I L Q R T, .k6 D I O R S T, .k6 D I Q R S T, .k6 D J K M O Q, .k6 D J K M O R, .k6 D J K M Q R, .k6 D J K M Q S
]
private def sp38 : List (OrigSpec) := [
  .k6 D J K M Q T, .k6 D J K M R S, .k6 D J K M R T, .k6 D J K M S T, .k6 D J K O Q S, .k6 D J K O Q T, .k6 D J K O R S, .k6 D J K O R T,
  .k6 D J K O S T, .k6 D J K Q R S, .k6 D J K Q R T, .k6 D J K Q S T, .k6 D J K R S T, .k6 D J M O Q S, .k6 D J M O Q T, .k6 D J M O R S,
  .k6 D J M O R T, .k6 D J M O S T, .k6 D J M Q R S, .k6 D J M Q R T, .k6 D J M Q S T, .k6 D J M R S T, .k6 D J O Q S T, .k6 D J O R S T,
  .k6 D J Q R S T, .k6 D K L O R S, .k6 D K L O S T, .k6 D K L Q S T, .k6 D K L R S T, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G I J M
]
private def sp39 : List (OrigSpec) := [
  .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I K M, .k6 E F G I K O, .k6 E F G I L M, .k6 E F G I L O, .k6 E F G I L Q, .k6 E F G I O Q,
  .k6 E F G J K M, .k6 E F G J L M, .k6 E F G K O T, .k6 E F G O R S, .k6 E F I O R S, .k6 E F J K M R, .k6 E F J K M T, .k6 E F J K Q R,
  .k6 E F J L O Q, .k6 E F J L Q R, .k6 E F J M O Q, .k6 E F J Q R T, .k6 E F K L O Q, .k6 E F K L Q S, .k6 E F K O R S, .k6 E F M O R S,
  .k6 E F M R S T, .k6 E G I J M T, .k6 E G I J R S, .k6 E G J K M T, .k6 E I L O Q T, .k6 E I O R S T, .k6 E J L O Q T, .k6 E J M O R S
]
private def sp40 : List (OrigSpec) := [
  .k6 E J O Q S T, .k6 E K L O R S, .k6 E K L Q R S, .k6 E M O R S T, .k6 E M Q R S T, .k6 F G I J M S, .k6 F G I J M T, .k6 F G I J O Q,
  .k6 F G I J O R, .k6 F G I K M S, .k6 F G I K M T, .k6 F G I L O Q, .k6 F G I L R S, .k6 F G I O Q T, .k6 F G I O R T, .k6 F G J K M R,
  .k6 F G J K M S, .k6 F G J K M T, .k6 F G J L O Q, .k6 F G J L Q R, .k6 F G J M S T, .k6 F G K L O Q, .k6 F G L O R T, .k6 F G M R S T,
  .k6 F G O R S T, .k6 F I L O R S, .k6 F I Q R S T, .k6 F J L Q R S, .k6 F J O R S T, .k6 F K O R S T, .k6 J K O R S T, .k6 J L M Q R T
]
private def sp41 : List (OrigSpec) := [
  .k6 J M O R S T, .k6 J M Q R S T, .k6 K L M R S T, .k6 K L O Q S T, .k6 K L O R S T, .k6 K L Q R S T, .j44 A G D F B E, .j44 A I B D E F,
  .j44 A I D E B F, .j44 A I D F B E, .j44 A I D F E G, .j44 A J B D E F, .j44 A J B D E G, .j44 A J B D E I, .j44 A J B D G I, .j44 A J B E G I,
  .j44 A J B F E G, .j44 A J D E B G, .j44 A J D F B E, .j44 A J D F B G, .j44 A J D F E G, .j44 A J D F G I, .j44 A J E F B G, .j44 A J E F G I,
  .j35 A J B E F I, .j35 A J D B E F, .j35 A J D B E G, .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I, .j35 A J D D E I, .j35 A J D E F I
]
private def sp42 : List (OrigSpec) := [
  .j35 A J D E G I, .j35 A J D F G I, .j35 A J F B E G, .j35 A J F B G I, .j44 A L D F B E, .j44 A L F J B E, .j35 A M B D F K, .j35 A M B D J K,
  .j35 A M B E F J, .j35 A M B G I J, .j35 A M D B D K, .j35 A M D B E F, .j35 A M D B E J, .j35 A M D B F K, .j35 A M D D J K, .j35 A M D E F K,
  .j35 A M D E G J, .j35 A M D F J K, .j35 A M D G I J, .j35 A M D G I K, .j35 A M E B F J, .j35 A M E B J K, .j35 A M E D F K, .j35 A M E D J K,
  .j35 A M F B D G, .j35 A M I D J K, .j44 A O D J G L, .j44 A O F G E F, .j44 A O G I E G, .j35 A O M D J K, .j44 A Q F J G K, .j35 A Q B D J K
]
private def sp43 : List (OrigSpec) := [
  .j35 A Q D B E J, .j35 A Q D D J K, .j35 A Q M B D F, .j35 A Q M B D O, .j35 A Q M B E F, .j35 A Q M B J K, .j35 A Q M D E F, .j35 A Q M D F K,
  .j35 A Q M D F O, .j35 A Q M D J K, .j44 B J D E F I, .j44 B J D E G I, .j44 B J D F E F, .j44 B J D F E G, .j44 B J D F E I, .j44 B J D F G I,
  .j44 B J E F G I, .j35 B J D D F I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B J F E G I, .j44 B K D E E F, .j44 B K D E G I,
  .j44 B L D I E F, .j44 B L D J E G, .j44 B L D J E I, .j44 B L D J G I, .j44 B L D K E F, .j44 B L D K E G, .j44 B L D K E I, .j44 B L D K G I
]
private def sp44 : List (OrigSpec) := [
  .j44 B L F J E G, .j44 B L F J E I, .j44 B L F J G I, .j44 B L F K E G, .j44 B L F K E I, .j44 B M D E G K, .j44 B M D E G L, .j44 B M D J G L,
  .j44 B M E J G K, .j44 B M E J G L, .j35 B M D D J K, .j35 B M D E F J, .j35 B M D E F K, .j35 B M D E I J, .j35 B M D E I K, .j35 B M D E J K,
  .j35 B M D F I K, .j35 B M D F J K, .j35 B M D G I J, .j35 B M D G I K, .j35 B M D G J K, .j35 B M F D J K, .j35 B M J D J K, .j44 B O D J E I,
  .j44 B O D K F I, .j44 B O D M E I, .j44 B O F J G L, .j44 B O F K E I, .j44 B O G J E I, .j44 B O J M G L, .j35 B O D F G L, .j35 B O M D J K
]
private def sp45 : List (OrigSpec) := [
  .j35 B O M E I J, .j44 B Q D J G L, .j35 B Q D D J K, .j35 B Q D E J O, .j35 B Q M D F K, .j35 B Q M D I K, .j35 B Q M D I L, .j35 B Q M D I O,
  .j35 B Q M D J K, .j35 B Q M D J L, .j35 B Q M D J O, .j35 B Q M E F K, .j35 B R D E F M, .j35 B R D F K M, .j35 B R M D I L, .j35 B R M D J K,
  .j35 B R M D J L, .j35 B R Q D J K, .j35 B R Q D J O, .j35 D J E F G I, .j35 D J F E G I, .j35 D J F F G I, .j44 D L F I E F, .j44 D L F J E I,
  .j44 D L F J G I, .j44 D L F K E F, .j44 D L F K E G, .j44 D L F K E I, .j44 D L F K G I, .j35 D L K E G I, .j35 D L K F G I, .j44 D M F G J K
]
private def sp46 : List (OrigSpec) := [
  .j44 D M F J J K, .j35 D M E F J K, .j35 D M F E I J, .j35 D M F G I K, .j35 D M F G I L, .j35 D M J E F J, .j44 D O F G E L, .j44 D O F I E L,
  .j44 D O F J E L, .j44 D O F J G I, .j44 D O F J G L, .j44 D O F J J L, .j44 D O F K E G, .j44 D O F K E I, .j44 D O F K E L, .j44 D O F K G I,
  .j44 D O F K J L, .j44 D O F M E I, .j44 D O F M E L, .j44 D O G J E L, .j44 D O G J J L, .j35 D O F G I K, .j35 D O J E G I, .j35 D O K E G L,
  .j35 D O K F G I, .j35 D O K F I L, .j35 D O M E F J, .j35 D O M E F K, .j35 D O M E F L, .j35 D O M E G I, .j35 D O M E G K, .j35 D O M E G L
]
private def sp47 : List (OrigSpec) := [
  .j35 D O M E I L, .j35 D O M F G I, .j35 D O M F G K, .j35 D O M F G L, .j35 D O M F I K, .j35 D O M F J K, .j35 D O M F J L, .j35 D O M F K L,
  .j35 D O M G I K, .j44 D Q F J J K, .j44 D Q F K G I, .j44 D Q F K I L, .j44 D Q F K J O, .j44 D Q F M E F, .j44 D Q F M E L, .j44 D Q F M E O,
  .j44 D Q F M G I, .j44 D Q F M G L, .j44 D Q F M G O, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q F M J K, .j44 D Q F M J L, .j44 D Q F M J O,
  .j44 D Q F M L O, .j44 D Q I L E O, .j44 D Q J L E O, .j35 D Q E J K O, .j35 D Q F G I K, .j35 D Q F J M O, .j35 D Q J J K M, .j35 D Q K E G O
]
private def sp48 : List (OrigSpec) := [
  .j35 D Q M E F J, .j35 D Q M E F K, .j35 D Q M E G J, .j35 D Q M E I L, .j35 D Q M E I O, .j35 D Q M E J K, .j35 D Q M E J L, .j35 D Q M E J O,
  .j35 D Q M E L O, .j35 D Q M F G I, .j35 D Q M F G L, .j35 D Q M F G O, .j35 D Q M F I K, .j35 D Q M F I L, .j35 D Q M F I O, .j35 D Q M F J K,
  .j35 D Q M F J L, .j35 D Q M F J O, .j35 D Q M F K L, .j35 D Q M F K O, .j35 D Q M F L O, .j35 D Q M G I K, .j35 D Q M G I L, .j35 D Q M G J K,
  .j35 D Q M J K M, .j35 D Q M J K O, .j35 D Q M J L O, .j35 D Q M K L O, .j44 D R F J E L, .j44 D R F O I K, .j44 D R F Q G I, .j44 D R F Q G L
]
private def sp49 : List (OrigSpec) := [
  .j44 D R F Q I L, .j44 D R F Q J K, .j44 D R F Q J O, .j44 D R F Q L O, .j44 D R G M I L, .j44 D R I L E O, .j44 D R I O E L, .j44 D R J L E O,
  .j44 D R J O E L, .j44 D R M O F I, .j44 D R M O I K, .j44 D R M Q J O, .j44 D R M Q L O, .j35 D R M E I J, .j35 D R M E I L, .j35 D R M E J K,
  .j35 D R M E J L, .j35 D R M E J Q, .j35 D R M E K Q, .j35 D R M F G I, .j35 D R M F I L, .j35 D R M F J L, .j35 D R M F J Q, .j35 D R M G J L,
  .j35 D R M J K Q, .j35 D R M J L O, .j35 D R Q E I L, .j35 D R Q E J K, .j35 D R Q E J O, .j35 D R Q F G K, .j35 D R Q F I K, .j35 D R Q J K O
]
private def sp50 : List (OrigSpec) := [
  .j35 D R Q J M O, .j35 D S F J K M, .j35 D S M F J K, .j35 D S M F J R, .j35 D S M J K Q, .j35 D S M J K R, .j35 D S M J O Q, .j35 D S M J O R,
  .j35 D S Q J K M, .j35 D S Q K O R, .j35 D S R J K Q, .j35 D S R J M Q, .j35 E J F F G I, .j35 E K J F G I, .j44 E L F J G I, .j44 E L F K G I,
  .j44 E L J K F G, .j44 E L J K G I, .j35 E L J F G I, .j35 E L K F G I, .j44 E M F J G I, .j44 E M F J J K, .j35 E M F G I K, .j35 E M F G J K,
  .j35 E M J F G I, .j35 E M J F G K, .j35 E M J F G L, .j44 E O F J G I, .j44 E O F J G L, .j44 E O F J I L, .j44 E O F K G I, .j44 E O F K G L
]
private def sp51 : List (OrigSpec) := [
  .j44 E O F K J L, .j44 E O F M G I, .j44 E O F M G L, .j44 E O F M I L, .j44 E O J K F L, .j44 E O J K G L, .j44 E O J K I L, .j44 E O J M F G,
  .j44 E O J M F L, .j44 E O J M G I, .j44 E O J M G K, .j44 E O J M G L, .j44 E O J M I K, .j44 E O J M I L, .j35 E O F G I K, .j35 E O J F G K,
  .j35 E O M F G I, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F J L, .j44 E Q F J G L, .j44 E Q F J G O, .j44 E Q F J I O, .j44 E Q F K G L,
  .j44 E Q F K G O, .j44 E Q F K I L, .j44 E Q F M G I, .j44 E Q F M G O, .j44 E Q F M I L, .j44 E Q F M I O, .j44 E Q F M L O, .j44 E Q I L F O
]
private def sp52 : List (OrigSpec) := [
  .j44 E Q J K F O, .j44 E Q J K G O, .j44 E Q J M I L, .j35 E Q J F G K, .j35 E Q J F G L, .j35 E Q J F G O, .j35 E Q K F G O, .j35 E Q M F G I,
  .j35 E Q M F G K, .j35 E Q M F G L, .j35 E Q M F G O, .j35 E Q M F I K, .j35 E Q M F I L, .j35 E Q M F I O, .j35 E Q M F J K, .j35 E Q M G L O,
  .j35 E Q M J K O, .j35 E Q M K L O, .j44 E R F I G L, .j44 E R F I I M, .j44 E R F J G L, .j44 E R F J G O, .j44 E R F J I O, .j44 E R F K G L,
  .j44 E R F M I L, .j44 E R F Q G L, .j44 E R F Q J L, .j44 E R I L F O, .j44 E R J K G L, .j44 E R J K G O, .j44 E R J M F K, .j44 E R J M I L
]
private def sp53 : List (OrigSpec) := [
  .j44 E R J O G L, .j44 E R J O I K, .j44 E R J O I L, .j44 E R J Q I K, .j44 E R J Q I L, .j35 E R M F G O, .j35 E R M F I L, .j35 E R M F J K,
  .j35 E R M K L O, .j35 E R Q F J K, .j44 F L J K G I, .j35 F M J G I J, .j35 F M J G I K, .j44 F O J K G I, .j44 F O J K G L, .j44 F O J K I L,
  .j44 F O J K K L, .j44 F O J M G I, .j44 F O J M G K, .j44 F O J M G L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O K M G I, .j44 F O K M G L,
  .j44 F O L M G I, .j35 F O J G I K, .j35 F O J G I L, .j35 F O K G I J, .j35 F O K G I L, .j35 F O M G I J, .j35 F O M G I K, .j35 F O M G I L
]
private def sp54 : List (OrigSpec) := [
  .j35 F O M G J L, .j44 F Q I L G O, .j44 F Q J K G L, .j44 F Q J K G O, .j44 F Q J K I L, .j44 F Q J M G I, .j44 F Q J M G L, .j44 F Q J M G O,
  .j44 F Q J M I K, .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q K M G O, .j44 F Q K M J K, .j35 F Q J G K M, .j35 F Q J I K M, .j35 F Q M G I J,
  .j35 F Q M G I K, .j35 F Q M G I L, .j35 F Q M G I M, .j35 F Q M G I O, .j35 F Q M G J K, .j35 F Q M G J L, .j35 F Q M G J O, .j35 F Q M G L O,
  .j35 F Q M G M O, .j35 F Q M I J M, .j35 F Q M I K M, .j35 F Q M I K O, .j35 F Q M I L O, .j35 F Q M I M O, .j35 F Q M J K M, .j35 F Q M J K O
]
private def sp55 : List (OrigSpec) := [
  .j35 F Q M J L O, .j35 F Q M J M O, .j35 F Q M K L O, .j44 F R J K G I, .j44 F R J K G L, .j44 F R J K G O, .j44 F R J K I L, .j44 F R J K I O,
  .j44 F R J M I L, .j44 F R J M I O, .j44 F R J O G L, .j44 F R J O I K, .j44 F R J O I L, .j44 F R J O K L, .j44 F R J Q I K, .j44 F R J Q I L,
  .j44 F R J Q I O, .j44 F R K Q G O, .j44 F R K Q I O, .j44 F R M O I K, .j44 F R M Q G I, .j44 F R M Q G K, .j44 F R M Q G L, .j44 F R M Q G O,
  .j44 F R M Q I K, .j44 F R M Q I L, .j44 F R M Q I M, .j44 F R M Q I O, .j44 F R M Q J K, .j44 F R M Q J L, .j44 F R M Q J O, .j44 F R M Q K M
]
private def sp56 : List (OrigSpec) := [
  .j44 F R O Q J O, .j35 F R J I L O, .j35 F R K G I O, .j35 F R M G I J, .j35 F R M G I K, .j35 F R M G I L, .j35 F R M G J L, .j35 F R M G L O,
  .j35 F R M I L Q, .j35 F R M J K Q, .j35 F R M J L Q, .j44 F S K R I O, .j44 F S M Q I R, .j44 F S M Q J K, .j44 F S M Q J R, .j44 F S M R K Q,
  .j35 F S K J K M, .j35 F S M G I K, .j35 F S M G J K, .j35 F S M I O R, .j35 F S M J K M, .j35 F S M J K Q, .j35 F S M J K R, .j35 F S M J L R,
  .j35 F S M J O Q, .j35 F S M J O R, .j35 F S M J Q R, .j35 F S M K O R, .j35 F S M K Q R, .j44 F T M Q J K, .j44 F T M Q K M, .j44 F T M Q O R
]
private def sp57 : List (OrigSpec) := [
  .j44 F T M Q O S, .j35 F T M I O Q, .j35 F T M J K M, .j35 F T M J K Q, .j35 F T M J K S, .j35 F T M J O Q, .j35 F T M J O R, .j35 F T M J Q R,
  .j35 F T M J Q S, .j35 F T M K O S, .j35 F T M K Q S, .j35 F T M K R S, .j35 F T M O R S, .j35 F T M Q R S, .j35 F T S J K M, .j35 F T S K Q R,
  .j44 G Q I M L O, .j44 G Q J M L O, .j44 G Q K M L O, .j44 G R I O I J, .j44 G R I Q L O, .j44 G R J Q L O, .j44 G R K Q L O, .j44 G S I O O R,
  .j44 G S K O O R, .j44 G T O R K M, .j44 I Q J K L O, .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J K L Q, .j44 I R J M L O
]
private def sp58 : List (OrigSpec) := [
  .j44 I R J M L Q, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O, .j44 I R O Q K M, .j44 I S J K L R, .j44 I S J K O R,
  .j44 I S J M L R, .j44 I S J M O Q, .j44 I S J M O R, .j44 I S J O O R, .j44 I S J Q L R, .j44 I S J Q O R, .j44 I S K M L R, .j44 I S K M O Q,
  .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q L O, .j44 I S K Q L R, .j44 I S K Q O R, .j44 I S K R L O, .j44 I S L Q Q R, .j44 I S M Q L R,
  .j44 I S M Q O R, .j44 I S O Q L R, .j35 I S J L O R, .j35 I S J M O R, .j44 I T J K O Q, .j44 I T J K O R, .j44 I T K M O R, .j44 I T K M O S
]
private def sp59 : List (OrigSpec) := [
  .j44 I T K M Q R, .j44 I T K M R S, .j44 I T K Q O R, .j44 I T K Q O S, .j44 I T K Q R S, .j44 I T K S Q R, .j44 I T M Q O S, .j44 I T M Q R S,
  .j44 I T M S Q R, .j35 I T J L O Q, .j35 I T J O Q S, .j35 I T J O R S, .j35 I T J Q R S, .j44 J R M Q K M, .j44 J R M Q K O, .j44 J S M R L O,
  .j35 J S M L O R, .j44 J T M O K M, .j44 J T M S O Q, .j44 J T M S Q R, .j44 J T O Q K M, .j44 J T O R K M, .j44 K R M Q L O, .j44 K S M O L R,
  .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S M R L Q, .j44 K S O Q L R, .j44 K S Q R L O, .j35 K S M L O Q
]
private def sp60 : List (OrigSpec) := [
  .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M Q L O, .j44 K T M Q L R, .j44 K T M Q O R, .j44 K T M Q O S, .j44 K T M Q R S,
  .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S L R, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q R S,
  .j44 K T O R R S, .j44 K T Q R L O, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S O R, .j44 K T R S L O, .j35 K T M L O Q, .j35 K T M L O R,
  .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S, .j44 L S M Q O R
]
private def sp61 : List (OrigSpec) := [
  .j44 L T M Q O R, .j44 L T M Q O S, .j44 L T M Q R S, .j44 L T M S Q R, .j44 L T O Q R S, .j44 M S O Q Q R, .j44 M S O R Q R, .j35 M T Q O R S,
  .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.node (.leaf sp15) (.leaf sp16)) (.node (.leaf sp17) (.leaf sp18))) (.node (.node (.leaf sp19) (.leaf sp20)) (.node (.leaf sp21) (.leaf sp22)))) (.node (.node (.node (.leaf sp23) (.leaf sp24)) (.node (.leaf sp25) (.leaf sp26))) (.node (.node (.leaf sp27) (.leaf sp28)) (.node (.leaf sp29) (.leaf sp30)))))) (.node (.node (.node (.node (.leaf sp31) (.node (.leaf sp32) (.leaf sp33))) (.node (.node (.leaf sp34) (.leaf sp35)) (.node (.leaf sp36) (.leaf sp37)))) (.node (.node (.node (.leaf sp38) (.leaf sp39)) (.node (.leaf sp40) (.leaf sp41))) (.node (.node (.leaf sp42) (.leaf sp43)) (.node (.leaf sp44) (.leaf sp45))))) (.node (.node (.node (.node (.leaf sp46) (.leaf sp47)) (.node (.leaf sp48) (.leaf sp49))) (.node (.node (.leaf sp50) (.leaf sp51)) (.node (.leaf sp52) (.leaf sp53)))) (.node (.node (.node (.leaf sp54) (.leaf sp55)) (.node (.leaf sp56) (.leaf sp57))) (.node (.node (.leaf sp58) (.leaf sp59)) (.node (.leaf sp60) (.leaf sp61))))))

private def rs0 : List (List Lit × List Cid) := [
  ([N E G I,N D J O,N K M S,P O Q S,N E I L,P K M T,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D I D,k D O R,k B G A,k E R A,k F A S,k A S T,k B F T,k G B R,k D O S,k D Q J,k G B I,k G F I,k J G O,k B S A,k D R O,k G M E]), ([P O Q S,N K M S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E A L,k E F I,k A A F,k G D T,k E K D,k E E M,k E I Q,k B D D,k I Q L,k I Q O,k E G Q,k F S D,k G A Q,k A M Q,k A M R,k D E K,k D M E,k J M K,k E R A,k F I E,k A D F,k I J B,k I J D,k B T A,k J O I,k F F T,k G S D,k J J I,k E B R]),
  ([N I O Q,N E I L,P K M T,P E G I,N J M O,N D M O,N E M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D M D,k D R B,k D E F,k D M G,k D R O,k E B R,k B K D,k A J L,k B D D,k G S L,k I J G,k I J Q,k I O R,k B K B,k F I E,k G R R,k B Q O,k D D Q,k B B I,k D I M,k F F I,k B B G,k E O A,k D O D,k E L B,k B S A,k F M G,k G J M]), ([P D J O,P B E I,P K M T,P I L O,P A B D,P I O Q,P O Q T,N E J K,N E J O,P E G L,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F E F,k F S E,k J I K,k D M D,k D R B,k D S K,k E A L,k A A F,k D R T,k A M O,k E L G,k E R A,k I M Q,k B K B,k A M K,k E K D,k I A E,k G K A,k G F J,k F Q I,k F R M,k D J B,k D B D,k I G Q,k B R Q,k G J S,k A E K,k D M T,k F L T,k J D R,k E L B,k D E S,k G J M,k I Q B,k F M G,k E T A,k D O D]),
  ([N D J O,P E G L,N I J M,P Q S T,N K M Q,P O R S,N E J K,P I L O,N B D K],[k A A J,k A A L,k A A M,k A M Q,k A M R,k A M O,k D G F,k I J B,k J K I,k E E M,k F S A,k J F J]), ([N D E G,N E I O,P O R S,P R S T,P K M T,P I L O,P I O Q,P O Q T,N E J K,N E J O,P Q S T,N A D E],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k B T A,k B T D,k J I K,k D M D,k D R B,k A A F,k B Q O,k A M O,k B K B,k E K D,k A M M,k F G G,k B O B,k E L O,k B O A,k F Q Q,k J O M,k A M K,k J O L,k F Q I,k D I L]),
  ([N E I L,P K M T,P R S T,P O Q T,P E G I,P O R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D M D,k D R B,k E A L,k E F I,k A A F,k D E F,k A M O,k B K D,k E R A,k F A S,k G E A,k E K D,k A J L,k B K B,k G F M,k G J T,k D R J,k B D D,k F R M,k A J Q,k F I E,k F G G,k I Q L,k F J I,k D B E,k E G I,k E G Q,k F S L,k E T D,k J O K,k F G T,k J O O,k F F T,k J J G,k J J J,k E E M,k D I L,k G S O,k G F J,k B R S]), ([N I L O,P K M T,P O Q T,P E G I,N L O R],[k A A A,k A A B,k A A I,k A A J,k A A M,k E B G,k B G A,k E I Q,k I G R,k E G B,k F I E,k G A M,k D E I]),
  ([N D E J,P E F M,P J M T,N E M O,N J M O,P B G J,N I O R,N G I L],[k A A A,k A A B,k A A G,k A A I,k E A L,k G J J,k B S K,k D K E,k G E R,k I J Q,k I O R,k D D Q,k B B I,k E Q B,k B B G]), ([P K M T,P E G I,P O R S,P R S T,P O Q T,P Q S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J O Q,k D R B,k E A L,k E F I,k E F K,k A A F,k A M O,k B K D,k A R L,k A R J,k G E A,k E K D,k A M M,k B K B,k G A J,k J O R,k B D D,k B O B,k F R M,k G A G,k D K I,k A S E,k G A K,k I I T,k I Q L,k I Q O,k B O A,k E G I,k G A L,k E E M,k E G Q,k F Q Q,k F S L,k G A T,k G S O,k J O S,k B Q O,k F I E,k F I T,k E L O,k I J B,k J O M,k F R B,k F S E,k J K L,k I M S,k E B M]),
  ([P B D F,N J O R,P O Q T,P A B D,P D F M,N B D J],[k A A A,k A A B,k A A G,k A A J,k E K S,k E L B,k A F O,k E A L,k D J L,k I Q L,k J E B,k E G Q]), ([P B E F,P D F I,P I K O,N B D O,P E F J,P F J M,N B D J],[k A A A,k A A B,k G L J,k B G A,k D S K,k A G K,k B F T,k G J S,k G T A,k D M M]),
  ([P E G I,P O Q T,P O R S,P R S T,P Q R S,P Q S T,N O Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J O T,k B G A,k D S K,k E A L,k E F I,k E F J,k E F K,k A A F,k A M O,k J M L,k J M M,k B F T,k A S S,k J M D,k G E B,k J M J,k E K D,k E F O,k E F R,k E I Q,k E G E,k B D D,k F R M,k A M R,k F R B,k A M T,k I A B,k I S B,k I Q L,k I Q O,k F S E,k D T S,k E E G,k E I I,k B E S,k E G Q,k E B M,k I Q M,k A O F,k E S A,k F B S,k D B Q,k D J T,k G F Q,k G F R,k G E M,k G J J,k D A S,k D B F,k E M F,k J Q A,k A D F,k F I T,k I J I,k I O S,k G J O,k D I Q,k I J O,k A D M,k F O A,k B S R,k D O I,k I T K,k I T L,k B T G,k J Q B,k B R Q,k D G T,k G G K,k G S J,k E S I]), ([N B D F,N D F J,P F K M,P K M T,N E G I,N F K O],[k A A A,k A A B,k A A G,k A A I,k A A M,k D F G,k D O R,k D E B,k E Q O,k A S T,k G B R,k D L T,k D Q J,k A J J,k G J L,k F I E,k B R R,k D I M,k G E S]),
  ([P O Q T,P O R S,P R S T,P Q R S,P Q S T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k A A F,k B F T,k A S S,k E K D,k B D D,k B O B,k F Q K,k B O G,k F Q T,k J O J,k J Q D,k A Q A,k D E B,k D O S,k I Q M,k E I I,k F R B,k E F O,k G D L,k J M L,k E R A,k G B I,k G B R,k J G Q,k D D E,k D M T,k D Q E,k A D T,k A T G,k G B L,k I O L,k I Q D,k G D F,k D R O,k F M G,k J D S,k B T T,k J Q E,k F A G,k G R K,k G R L,k D Q T,k B Q Q,k G T S,k E L B]), ([P K M T,N D F J,P O R S,P B D F,P R S T,P O S T,N O Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B O T,k B G A,k D L M,k D S K,k E A L,k E F I,k A F F,k B K D,k E R A,k F A S,k G Q Q,k J K A,k B F T,k I S M,k J D S,k A S S,k G E A,k J D L,k B A M,k B L L,k G B R,k E G B,k B O L,k F A G,k F E B,k B L R,k D D E,k F Q T,k B L S,k A D T,k I S O,k E D G,k G D L,k G R Q,k I I Q,k A E F,k B R J,k D E I,k D A G,k E L B,k A D F,k I A E,k I A F,k D A F,k E E M,k E I Q,k G D K,k I I O,k I Q K,k B T A,k B T O,k G Q A,k G R G,k D O S,k D Q E,k F O S,k J G Q])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N D F J,P B D F,P R S T,P O R S,P Q R S,N O Q T,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k J Q G,k B G A,k D L M,k D S K,k E A L,k A A F,k A M I,k J M L,k J M M,k B F T,k A S S,k E K D,k E F O,k E F R,k B D D,k I S O,k B A T,k I A B,k I S A,k I Q L,k E I I,k J L O,k E G Q,k I Q M,k E D L,k B B K,k D B Q,k D O S,k E B D,k J A K,k G F B,k G Q A,k E T R,k B Q O,k G J F,k E L B,k I D L,k J E K]), ([P B D J,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k E A L,k A A F,k A M O,k E L G,k F A S,k B F T,k E K D,k B Q O,k J M L,k B D D,k F B I,k E F O,k F A T,k G M O,k E I I,k F E K,k I Q M,k E G I,k D O S,k F F R]),
  ([P B D F,P O R S,P R S T,P Q R S,N O Q T,P O S T],[k J Q J,k J Q I,k A F Q]), ([N A B D,P E G I,P R S T,P O R S,N I O R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J Q J,k B G A,k E A L,k A A F,k B Q O,k B F T,k G E M,k E K D,k D B Q,k D D A,k F Q K,k F G A,k G S L,k E I B,k F S L]),
  ([N I K M,N M Q R,P O R S,P R S T,N K M T],[k A A G,k A A J,k A A L,k A A M,k A A O,k E I D,k A A F,k B B M,k B L M,k E K D,k B B O,k J O E,k F Q K,k D T Q]), ([P G I K,P A B D,P O R S,P R S T,N B D F,N K M T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k J M L,k E F K,k A T D,k A A F,k I R Q,k E F O,k J M J,k A T B,k E K D,k B D D,k I Q M,k E I I,k E R B,k I D G,k I S O,k F S M,k D B L,k D O D,k I O I,k J Q M,k A D L,k E B M,k B I A,k F S S,k I O K,k J A G,k D D Q,k B T G,k F E Q,k D G L,k G L J,k E L Q,k E L T,k J J E,k J O E,k D O B,k I E G]),
  ([P K O Q,P D F I,P I K O,N B D J,P J K O,P D E J],[k A A A,k A A B,k A A G,k A A L,k F L K,k F I F,k B G A,k D R B,k D S K,k E A L,k E R B,k B F T,k G K A,k A D F,k D J D,k D M M,k G F K,k G J S,k B S E,k I G Q,k B R Q,k B S R,k G F J,k A I S,k D I I,k F G K]), ([N M O R,P A B D,P F G K,N B D J,N J O R,N G I K,N O Q T,P R S T,P I K O,P J K O,N B D F,P I L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D R B,k D S K,k E A L,k A A F,k B M S,k A M I,k A M O,k B F T,k E K D,k J A B,k J A G,k D J T,k B D D,k F Q K,k D E S,k G J J,k I Q L,k E E B,k J Q Q,k E G Q,k J L O,k D K L,k E B D,k I E I,k I T T,k E L Q,k D M M,k G L S,k G J S,k E G I,k E R K,k F I L,k G L F,k I I G,k B R Q,k E O B,k G F J,k I M R,k D I I]),
  ([N K O Q,N D M O,N J O R,N B D J,P D F J,P A B D,P M Q T,N G I K,N E M O,P F G K,P B G K,N O Q T,P R S T],[k A A A,k A A B,k A A I,k A A L,k D T T,k E E I,k E J K,k J L O,k B G A,k D S K,k E F I,k A L A,k I J R,k G T B,k E B D,k B F T,k G T E,k D D Q,k D O D,k G S J,k G S I,k D G T,k I T J,k G J S,k D M M]), ([P A B D,N K M T,N O Q T,P R S T,P O R S,N B D F,P D F J,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J M L,k J Q J,k J Q O,k B G A,k E A L,k E F K,k A L A,k A M O,k E F O,k B D J,k E A S,k B F T,k G K A,k J M J,k A M R,k B E T,k B D T,k D J T,k F S E,k B E S,k E B M,k G J J,k D I S,k A J Q,k J Q R,k E T Q,k F J J,k F S L,k J O E,k G I L,k G F L,k B S M,k J Q S,k I S J,k J Q Q,k A K O]),
  ([N K M T,P D F J,P R S T,N B D F,N O Q T,P O R S,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J Q J,k J Q T,k B G A,k E A L,k A A F,k B R A,k B F T,k G E M,k E K D,k F K E,k D B Q,k F Q K,k J J J,k F K F,k D D A,k E I B,k G S R,k F S L]), ([N A B D,N G I L,P R S T,P O R S,P E F J,N B D F],[k A A A,k A A B,k A A G,k A A I,k J Q J,k B R A,k E A L,k B Q M,k G E J,k F K E,k F E M,k J J J,k A E J,k J Q L,k D A O]),
  ([P J K O,N J M O,N B D F,P K O Q,P K M T,P D F J,P M Q T,N E M O,P O R S,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k F M I,k G D M,k J Q J,k D M D,k D S K,k A L A,k A M R,k I D G,k B K D,k F Q Q,k D J K,k I O I,k A S S,k A M K,k F S M,k B K B,k A I B,k F Q I,k D O O,k E I D,k J O S,k G B I,k E A S,k I S J,k J Q Q,k A K O]), ([P M O R,P K O Q,P R S T,P Q R S,P Q S T,N B D F,P O R S,P K M T,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G A T,k G D Q,k J O E,k J Q J,k D S K,k E A L,k E F I,k A M O,k B K D,k E R A,k F M G,k F Q Q,k J R D,k G K A,k G E A,k B K B,k A D M,k I O I,k D T I,k I O L,k G B D,k E B G,k J K I,k E B R,k I O O,k F S A,k B T G,k E G K,k J F J,k F S M,k E E M,k I B M,k I O M,k B S E,k B T E,k G F K,k F K E,k D J G,k J J J]),
  ([P D F J,P O R S,P R S T,P O S T,P Q R S,P Q S T,P O R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q J,k J Q F,k B G A,k D S K,k E A L,k E F J,k E F K,k A A F,k A M O,k A F Q,k A S S,k G E B,k E K D,k J R A,k A K E,k E G E,k F Q K,k B K D,k E R A,k F M G,k I S B,k B L F,k B L I,k B K B,k A E A,k G F R,k D O D,k I O I,k B E S,k B L S,k B O E,k G B D,k B T O,k J R B,k D B F,k J R E,k F Q S,k E G I,k E I B,k B L E,k A O B,k B J M,k F R R,k F O S,k F S E,k J K E,k E A S,k E B M,k J Q R]), ([P O R S,P O R T,P Q R S,P O S T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q F,k J R F,k B G A,k D S K,k E A L,k E F I,k A A F,k J Q K,k D L M,k G Q Q,k B F T,k A S S,k G E A,k E K D,k B R D,k D F A,k G J O,k B A M,k E G B,k B D D,k D J T,k I S Q,k I Q M,k J Q O,k E I Q,k E I I,k G B R,k I Q O,k I S O,k D K I,k B S K,k E D G,k G E T,k G D L,k E Q O,k D F G])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N G I L,P G I Q,N J K O,P K M T,N D F J,P F I L,N B E G,N B G I],[k A A A,k A A B,k A A I,k A A M,k A A O,k B E K,k D L O,k D I D,k B S K,k D K A,k D J S,k F T M,k J D S,k I K I,k I S K,k A R K,k G Q A,k D D S,k B F L,k G A J,k D E D,k E Q B,k D K I,k I J B,k G E R,k F I E]), ([N D F J,N J K O,P K M T,N B D F,P Q R S,P R S T,P J O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D L O,k D F A,k D F B,k D F D,k D F E,k D S L,k E A M,k E F M,k E F I,k F T M,k B A M,k J A M,k J A Q,k A S S,k A T R,k B A B,k G J O,k D D S,k F S M,k B D B,k G B R,k G D I,k F F M,k D Q J,k D K G,k G J L,k J R I,k I Q O,k E I Q,k I S S,k D F F,k I G O,k I B T,k J Q E]),
  ([P F I L,N J M R,P L O R,P O R T,P K M T,P D F I,N F J M,P I L Q,P I L M],[k A A A,k A A B,k A A L,k A A M,k I R G,k F L O,k E F I,k B K M,k J M Q,k J K D,k F Q Q]), ([N I L O,P I L Q,P O R T,P K M T,N F K L,N B D F,P I O R,P E F J,P R S T,N K M R,N G I O,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B E G,k D K A,k E B G,k E B I,k J I L,k D R B,k D S K,k E A L,k E F I,k A A F,k A M O,k E R A,k F A S,k B K B,k G J J,k G J O,k J K J,k E B E,k G F R,k A D F,k F I E,k A D M,k F S B,k D B G,k D I M,k I G Q,k B S R,k F F I,k I T G,k B T I,k A I S,k J R K,k D M O,k G F O,k G J S,k D A M,k B R Q,k F F M,k E O A,k G F J,k D I J,k F G O,k I K S,k J M Q,k B K M,k F Q Q,k D T R]),
  ([N M Q R,N F J M,P O R T,P K M T,N A D F,P I O R,N O R S,P I L O,P Q R S,P R S T,N B D K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D T M,k B G A,k D S K,k E A L,k G B M,k A A F,k A G E,k A M O,k E R A,k J A J,k B F T,k I R O,k B E I,k E K E,k G K A,k A O E,k G F R,k B D S,k F R Q,k F S F,k D B F,k J F S,k E E O,k I O T,k B S E,k B T E,k G F K,k F K S,k A I J,k E E E,k D J R,k F Q Q,k J D O]), ([N F J M,P E F J,N J K O,P K M T,P D F I,P Q R S,P R S T,N A D F,P I L O,P O R T,P I O R,N O R S,N B D K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J R M,k D S L,k E A M,k B G A,k A G E,k B A O,k B J O,k E R A,k G D R,k I O J,k B F T,k G K A,k I R B,k J F J,k E E M,k I O M,k B S E,k B T E,k G F K,k F K E,k G O T,k D J D,k J J K,k F I E,k F L J,k D Q G,k I J B,k E A R,k G J T,k I G L,k B R S,k D G J,k G F G]),
  ([N J K O,N B D K,P Q R S,P R S T,P O R T,N O R S,P K M T,N B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G E,k E A M,k E F I,k E F J,k A G E,k B J M,k B K D,k E R A,k E G R,k G E B,k G K A,k J J R,k B K B,k J R J,k B O E,k G B D,k A D M,k F M G,k F Q S,k D B L,k D J K,k D O D,k I O I,k I O L,k I O Q,k E B K,k E B S,k J R L,k I O O,k B T G,k J R O,k E O G,k E T I,k B S E,k J F O,k I O M,k E E O]), ([N K O R,N B D F,P K M T,P F G K,N J M O,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k E E J,k E I J,k B G A,k E A L,k E J O,k B K D,k J J R,k I O S,k B F T,k B D D,k B K B,k B L G,k I Q M,k F T I,k D J T,k D D Q,k G J O,k F F I,k F M G,k D O D]),
  ([N B D F,P K M T,P O R T,P Q R S,P R S T,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D S K,k E A L,k A A F,k A M O,k E R A,k F A S,k A S S,k E K D,k E K E,k A M M,k G F R,k G K A,k G B R,k B D D,k F R Q,k B E T,k I Q L,k B E S,k E G R,k D B F,k J R R,k F R E,k J R J,k J R Q,k A D M,k F M G,k E L O,k I O L,k A A R,k B R A,k G E M,k B S F,k A F A,k F L E,k D D L]), ([N A B D,N G I L,N D F J,N B D J,P E G J],[k A A A,k A A B,k A A I,k G E K,k E A L,k B Q O,k D A O,k G Q A]),
  ([P I L O,P K M T,P Q R S,N K M S,P R S T,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k E A L,k A A F,k E R A,k F A S,k B F T,k A S S,k E K D,k A F O,k A F Q,k G B R,k B D D,k D J K,k D D E,k D Q J,k I Q O,k J D S,k A D T,k J R T,k B T O,k E L B,k D L S,k G T Q,k I A B,k G B A,k J F I,k D E M,k E E M,k A J G,k I I S,k D E D,k G Q A,k D O S,k D Q G,k F O S,k J G R]), ([N D F M,N D F K,N F K L,N E F K,N L Q R,P D G L,P D I L],[k A A I,k A A O,k G T R,k G T T,k D Q Q,k E B K,k G Q I,k I G O,k D E B]),
  ([P K M T,N K M S,P Q R S,P R S T,P O R T,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R S,k D D M,k D S K,k E F I,k E F J,k E R A,k F A S,k A F F,k J S A,k A S S,k G E B,k A E B,k A F O,k A F Q,k G J R,k E I Q,k E I R,k G B R,k D A B,k D J K,k G Q Q,k D L L,k I S S,k D D E,k D K I,k D Q J,k J D S,k B A M,k A T E,k A D T,k A F T,k F A G,k F E B,k G D D,k B T S,k J S B,k E L B,k B R E,k J R T,k G Q K]), ([N B D J,P B D F,N G I L,N A B D,P E G J],[k A F Q,k J R T]),
  ([P B D F,N A B D,N O R S,P E L O,P Q R S,P R S T,P J K Q,N G I L,P O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B Q B,k D S K,k E A L,k A A F,k B Q O,k B Q S,k A M O,k I A B,k A S S,k E T S,k E K D,k E K E,k F J F,k F J G,k A F R,k I S A,k G R D,k B D D,k E E O,k B M L,k F D I,k D Q J,k I Q L,k G S O,k J S E,k E G R,k D Q S,k F A O,k G O F,k F B T,k F E L,k A M Q,k A M R,k J A D,k J A E,k J A M,k D M F,k A K J,k B T E,k D M B,k G R F,k J L B,k A K I,k E Q K,k F B L,k B R F,k I O L,k E G K,k A M A,k F A M]), ([P B D J,N I J M,N O R S,P O R T,P Q R S,P R S T,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B J L,k D S K,k E A L,k A A F,k E L J,k G O F,k A M O,k F A O,k A S S,k E K D,k B Q M,k F E L,k I S B,k F B I,k F E M,k E G K,k B E S,k B B E,k F B L,k D M J,k B B F,k J L B,k I O S,k E E J])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B D,N L R S,P R S T,P Q R S,N G I L,N O R S,P O R T,P J K Q,P E L O],[k A A A,k A A B,k A A G,k A A L,k A A O,k J S F,k D M D,k E A L,k A M T,k A A T,k B R A,k A M L,k F J T,k F Q J,k J S G,k G E M,k G K A,k A E T,k D D B,k B S E,k D D K,k I B G,k J A D,k F S M]), ([N J K O,N A D F,N D M Q,N K M T,P O R T,N A D J,N B D F,N O R S,N B F G,N K Q R,N F J K],[k A A A,k A A B,k A A G,k D S L,k B G A,k D T D,k I O I,k I O L,k B F T,k J M E,k E B S,k E B G,k E E O,k J I M,k I O O,k I O M,k B T G,k B S E,k B T E,k G F K,k F K F,k D J D,k E B A,k I B K]),
  ([P D F J,N D M Q,N J Q R,N B D J,N E M O,P F G K,N O R S,P O S T,P O R T,N K M T,N A D J,N B D F,N K Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D S G,k B Q G,k A D M,k E F R,k E A L,k E F I,k E F J,k E F K,k D S F,k A L A,k A M O,k I B O,k G F R,k G K A,k I R O,k J M E,k J M J,k A O M,k B D D,k I B S,k F R Q,k D O D,k I O I,k A D J,k J S J,k E G S,k D S D,k I Q L,k B T O,k A M R,k F R E,k F R F,k J S I,k E G R,k E A A,k E E J,k E I J,k B M A,k A O I,k I J R,k I O S,k G T F,k A O G,k D D Q,k E B D,k E M G,k G S J,k I A Q,k D G T,k I T M,k J Q B,k A K O]), ([P M Q R,N B D F,P O R T,N O R S,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B O O,k J O D,k E T R,k F E L,k F S M,k G B A,k J R S,k B G A,k D M D,k D S K,k E A L,k E F I,k D F J,k J O B,k J M M,k B F T,k A S S,k J M E,k F O O,k A O M,k A S M,k E F R,k E E O,k E G B,k E I R,k I Q L,k A M T,k G J G,k G O F,k I S A,k I Q Q,k I Q O,k E G R,k A M L,k F S F,k G F R,k G K A,k D K I,k D Q J,k B E S,k F Q J,k A F L,k D B F,k D F L,k J S K,k D E T,k D F D,k G J L,k G J O,k I L M,k J E D,k D I D,k B S K,k D J T,k D K G,k D D S,k G Q A,k G T F,k I K I,k D E D,k E I I,k E Q B,k I D G,k G E R,k I J B,k I B B]),
  ([N D M Q,N B D F,P G L O,P J O R,N M Q R,P D F J,P J K Q],[k A A A,k A A B,k A A G,k A A L,k I E J,k I B O,k E A L,k A M T,k A M R,k A O D,k I O M,k E G K,k D E Q,k F J T]), ([P A D J,P J M Q,P O R T,P K O R],[k A A L,k A A M,k A M O,k E Q R,k E R Q,k J L B]),
  ([N F J K,N J K O,N M Q R,P O S T,P D F I,N I Q R,P O R T,N B D J,N K M T,N B D F,N O R S,P F G K],[k A A A,k A A B,k A A G,k A A M,k A A O,k D O E,k D T I,k D S L,k E A M,k B G A,k D T D,k I O L,k B J M,k G K A,k B F T,k J M E,k E B S,k E E O,k F M B,k J I M,k I O M,k B S E,k D E Q,k F J T,k F K F,k G O T,k E G K,k D O S,k J S O,k G J T,k G F K,k A I J,k D J J,k D J R,k B A G,k J D O,k E B Q,k F I Q,k I I F,k I J J,k D G J,k B R S,k G F G]), ([N J K O,N M Q R,N L R S,N B D F,P A B D,P O R T,P J K Q,P O S T,N I Q R,N K M T,N O R S,P F G K],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E J L,k B G E,k E A M,k E F I,k E L J,k E G R,k J M E,k J A M,k E E O,k E I R,k D F D,k I Q I,k J S M,k E B M,k J A G,k D E S,k J S Q,k B A T,k E Q K,k F M D,k B B E,k J L B,k E G K,k E L T,k F J T,k G L R,k B T E,k G M I,k J A D,k D K Q]),
  ([N B D F,P O R T,N O R S,P O S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R S,k J S L,k B G A,k D M D,k D S K,k E A L,k E F I,k E F J,k E F K,k A A F,k A M O,k J M M,k A S S,k J M E,k G E B,k J M J,k E K D,k E K E,k A M M,k E F R,k D S D,k E I R,k E G E,k E G G,k B D D,k F R Q,k A M T,k I S A,k I S B,k J A L,k I Q L,k I Q O,k A M L,k A M B,k B E S,k D F A,k E G R,k E B M,k J S I,k F Q J,k A M G,k F O D,k J A G,k E L G,k F Q F,k D E S,k G K A,k D I S,k J A B,k J S R,k A M R,k B A R,k B K E,k F R E,k A O I,k D O D,k F R K,k E E J,k E I J,k A O G,k D K L,k B F E,k I O S,k E M G,k G L B,k J Q B,k F J K,k D G L,k I J R,k D D Q,k F E O,k F F E,k E G K]), ([P O R T,P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R G,k B G A,k D S K,k E A L,k E F I,k A A F,k J S S,k B F T,k A S S,k E K D,k E K E,k A F F,k B D D,k B O F,k I Q L,k B O G,k E G R,k F Q T,k J S D,k J M E,k J M M,k D S D,k E E O,k E I R,k E F R,k I Q O,k I A B,k I S A,k J S F,k A F R,k D K I,k A A S,k E L B,k E L G,k A B J,k J E D,k A F O,k A F Q,k A F T,k A I K,k D J K,k D F L,k D J R,k E S T,k J D T,k G R G,k J D O,k I I K,k E B S,k E L T,k D E D,k J I S,k G Q A,k I D B,k D O S]),
  ([P G L O,N F K O,N D F K,N B D G,N K Q T,P O S T,N O R S,N J Q R,N D F J,N D M Q,P E G J,N E F K],[k A A A,k A A B,k A A G,k A A I,k A A O,k I I O,k B G A,k E A L,k D E D,k B F T,k G Q A,k I A S,k D O S,k J F B,k I R Q,k E I R,k J I T,k I Q K,k D Q F,k D F L,k G R O]), ([P K O S,P A B D,P B D F,P Q R S,P R S T,N O R S,N D F K,N B D G,N K Q T,P O S T,N J Q R,P E G J,N L O S,P F K Q,N B D J,P B D M,N F M T],[k A A A,k A A B,k A A I,k A A O,k A F Q,k J E G,k J E L,k B G A,k A F G,k B B M,k E G D,k J L D,k G R Q,k E L T,k A G F,k I A R,k D G G,k J T A,k E E O,k I D T,k I E K,k G I S,k E T R]),
  ([P A B D,N B D J,P R S T,P B D F,P J O R,N O R S,P O S T,N L O S,P Q R S,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A F O,k A F Q,k D S K,k A M T,k I A B,k D J K,k G Q Q,k G T G,k A S S,k F S F,k A F R,k E L B,k B A M,k B A S,k I S A,k J D T,k J E L,k E K Q,k D K I,k D Q J,k A F T,k J T B,k B M A,k E D L,k I D R,k J A K,k G I S,k E T R]), ([N B D J,P B D F,P R S T,P J O R,N O R S,P O S T,N L O S,P Q R S,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A F Q,k J T D,k B G A,k D S K,k A A F,k I A B,k B R J,k E G D,k A S S,k E K D,k A F R,k G R J,k I S A,k B D D,k J A M,k D Q J,k F D K,k J R T,k I D I,k I Q O,k E I Q]),
  ([P J K O,P B M Q,P B D M,P Q S T,P Q R S,P R S T,N G K R,P B D J,N E J O,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F E L,k J Q J,k J S T,k E A L,k A A F,k A M R,k E L I,k F A T,k F B A,k A M O,k D S A,k E K D,k B Q O,k E E G,k E I I,k J L Q,k G O S,k J A M,k F B I,k D D I,k D Q M,k E O R,k I Q G,k G S M,k A D D,k A E S,k F D J,k G G G,k E G J]), ([P B D F,P J K Q,P Q S T,P Q R S,P R S T,P O S T,N L O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J S T,k B J L,k D S K,k E A L,k E F I,k A A F,k A M T,k A M O,k I A B,k B Q A,k A S S,k E T S,k E K D,k A F R,k I S A,k I S B,k B D D,k B E S,k I Q L,k D L G,k E G R,k J T E,k A F K,k A G E,k A G J,k E L G,k F A O,k G O F,k F D Q,k A A Q,k B Q O,k B Q S,k F E L,k I F K,k J A B,k J A M,k J K D,k J T F,k D S D,k E E O,k E D I,k G R D,k G R F,k F D E,k J L D,k J A E,k F A A,k G S E,k F B L,k D R A,k I O L,k B R S,k E G K,k A R S,k F E D])
]
private def rs4 : List (List Lit × List Cid) := [
  ([P B D J,N B D F,P Q S T,P Q R S,P R S T,P O S T,P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J Q J,k B J L,k D S K,k E A L,k A F K,k E L J,k G M S,k G O F,k A M O,k F A O,k G L I,k A S S,k B Q M,k B R A,k F D Q,k F E L,k I S B,k F E M,k F J T,k F K A,k B E S,k E G K,k E G R,k D M J,k B B E,k F B L,k I F K,k I F L,k B A T,k J L D,k J T F,k D T J]), ([N A B D,N K M T,P R S T,P Q R S,N B D J,N B D F],[k A A A,k A A B,k A A G,k A A O,k B R L,k B R A,k B G A,k D M D,k E A L,k B F T,k A M L,k G E M,k F Q J,k D B Q,k D D B,k F K F,k I B G,k J I R,k F S M,k D D D,k J A A]),
  ([P K M Q,N F I O,P O S T,N K M T,N I M O,P A B F],[k A A A,k A A B,k A A L,k A A M,k A A O,k B L M,k D S K,k E Q R,k B B M,k D J Q,k G F K,k B B O,k A I I,k D J I,k B A D,k J I O]), ([P D F G,N J K O,P F G K,P O S T,N M Q R,N K M T,N I M O,N O R S,N J Q R,N B D J,P J K Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E A M,k E F Q,k B G A,k E F I,k A M O,k B J M,k F J T,k F K B,k G K A,k G O T,k B F T,k J M F,k E G K,k B B E,k B A T,k D O J,k I O I,k I O L,k E B I,k E B S,k J F S,k I T Q,k E E O,k I O M,k B S E,k J T K,k E E E,k E I D,k J L D,k F K F,k E R Q,k F I Q,k D O S,k I I G,k I J J,k G J T,k D G J,k B R S,k G F G]),
  ([N K M Q,P B G L,P A B D,N J K O,P F G L,N B D F,P J O R,N M Q R,P D F J,P J K Q,N O R S,P O S T],[k A A A,k A A B,k A A M,k A A O,k E F Q,k E F I,k J A M,k J L D,k J K D,k E E O,k G M I,k I O M,k J S M,k G L R,k E L T]), ([N J K O,N M Q R,N O R S,P A B D,N B D F,P J O R,N J Q R,P J K Q,P O S T,N L R S,P F G K,N K M T,N I M O,N B D J],[k A A A,k A A B,k A A G,k A A M,k A A O,k J T L,k E A M,k E F I,k J A M,k D E Q,k I R O,k J M F,k D F D,k J A D,k D K Q,k J T M,k F M D,k I O I,k I O M,k E B I,k E E O,k J F S]),
  ([P K M Q,N M Q R,N K M T,N I M O,P O S T,N B F G,N O R S,P G L O],[k A A G,k A A L,k A A M,k A A O,k E J E,k B J R,k B B M,k E A E,k F Q L,k B B O,k F R G,k I Q D,k I Q E,k E B S,k B S E,k I T S,k J T K]), ([N F G L,N M Q R,N O R S,P F G K,N J Q R,P B F J,N K O S,P I K M,N B F G,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B M A,k B S E,k D E Q,k B G A,k D S K,k E A L,k A A F,k A M O,k F K F,k B F T,k F J T,k F K B,k E K D,k E A T,k E B D,k E G K,k J F R,k J A F,k E O E,k E E J,k D J D,k I O S,k G F K,k E R K]),
  ([N F J M,N M Q R,N B D J,N J Q R,P B G L,P G L M,P G K M,P Q R S,P R S T,N K R S,P D E J,P M O R,P I K M,P G L O,P F G L],[k A A A,k A A B,k A A G,k A A O,k G L E,k B M R,k I O T,k B G A,k D R B,k D S K,k I O K,k B B D,k E R K,k F I L,k I F Q,k B F T,k E B D,k G L G,k I I I,k E S Q,k I T M,k D M M,k G J S,k B R Q,k G F J,k G I Q,k D I I,k I M T]), ([P D E F,P E F I,N M Q R,P E F J,P F J M],[k A A A,k A A B,k F F E,k D S K,k E G K,k F E O]),
  ([N G I K,P D E M,P O S T,P F G K,N M Q R,P E F J,P F J M,N O R S,N J Q R,N K O S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k B M A,k E A T,k B G A,k E A L,k A A F,k E B D,k B F T,k I R O,k E K D,k J A F,k J F R,k F T S,k D M M,k E E J,k J T T,k D D Q,k F S O,k I J R,k E G J,k F J L]), ([N M Q R,N B D J,P O S T,N O R S,P Q R S,P R S T,P M O R,N B D F,N K M T,P J O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k B M R,k J M M,k J T J,k D S K,k E A L,k E F I,k E F K,k D J O,k J A M,k E F R,k A S S,k G K A,k I R O,k J M F,k J M J,k A M T,k B J L,k A I E,k F S F,k I S B,k I S F,k J F T,k B E S,k D I S,k J A B,k J T O,k A M R,k B A R,k B K E,k F R F,k I E J,k D J K,k D O D,k I O I,k F R K,k E B I,k D K L,k J F S,k E E O,k B F I,k J T Q,k E E E,k E I D,k G L B,k J T R,k J A D,k D D K,k D K Q,k A E T,k A I L,k G J J,k J T S,k K A A,k G G T,k I Q G,k A E I,k E I J,k E S Q,k I F O]),
  ([N G L O,N D M Q,P J K Q,N L O S,N B D F,N J Q R,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A O,k E E O,k B G A,k E A L,k E E M,k E G D,k I R O,k I S Q,k J F S,k D F A,k E B I,k I B O,k I O I]), ([N F J K,P D E F,N B D J,N B D O,N B D F,P I L R,N J Q R,N D M Q,P G L O,P F G L],[k A A B,k A A G,k A A J,k A A L,k D G E,k I O M,k B A K,k D O D,k A A F,k D G I,k A O D,k I D G,k B A J,k I A Q,k E K D,k A O L,k D T S,k E E G,k E I I,k A T J,k I T O,k B K J,k G S J,k D E S,k I O S,k D G T,k J Q B]),
  ([P F G L,N D M Q,P J K Q,P O S T,P G L O,N B D F,N A M Q,N I Q R,N B D J,N B D O,N J Q R,N L R S,N O R S,N E M O,N F M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k G M M,k D S G,k I J S,k J B E,k B G A,k D S K,k E A L,k D G I,k A F L,k B D E,k D D Q,k E I R,k B F T,k A S S,k A O L,k I Q O,k I S A,k D F L,k E B M,k D D E,k D K I,k D Q J,k K A E,k B A T,k I B O,k B A S,k G J L,k G J O,k I A R,k D I D,k B S K,k D J T,k D K G,k G Q A,k A D A,k G T F,k I K I,k D E D,k G J B,k E I I,k I I O,k I D G,k D L E,k I J B,k J E G,k I B B,k E Q B,k G E R]), ([N K M T,P O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k J M M,k J S T,k B G A,k D M D,k D S K,k E A L,k E F I,k E F K,k A A F,k E F R,k B Q A,k B F T,k J M F,k J M J,k E K D,k E K F,k A M T,k I A B,k J T G,k B D D,k A M L,k F S F,k J T I,k I Q L,k F Q J,k G K A,k J T J,k E G Q,k E G R,k A O F,k K A B,k B O J,k E T R,k F S M,k G B A,k B O I,k G I T,k G J G,k A O L,k K A D,k A S M,k F O Q,k K A F,k A T E,k B S E,k D E Q,k D E S,k G F K,k G S R,k D J D,k E B R,k I B K,k I B M,k E B A,k D J I,k F K F,k J I O])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N F G L,P O S T,P R S T,P Q R S,P K M T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k E A L,k A T E,k A T F,k A A F,k A M O,k B K D,k E R A,k F A S,k B F T,k A T R,k E K D,k B K B,k G F R,k G K A,k B D S,k F Q K,k B S E,k D B F,k B L I,k G F K,k B O G,k D J D,k D J E,k F Q T,k J S A,k D E Q,k D E S,k D F A,k F K E,k F K S,k G O T,k F L J,k F M G,k J J K,k E E D,k F I E,k E A R,k D J K,k D O D,k D J J,k F R R,k I G L,k E O G,k B A G,k A Q F,k D G J,k I O R,k A Q E,k G F G,k B R S,k G J T,k D Q F,k D Q G,k J J D,k I B G,k F Q Q,k F S M,k E E E]), ([N M Q R,P F G O,P K M T,N O R T,N K M Q],[k A A O,k E E E,k J A E,k J F G]),
  ([P G L O,N B D F,P F G L,P K M T,P Q R S,P R S T,P K O Q,N O R T],[k A A G,k A A J,k A A L,k A A M,k A A O,k A T M,k A A F,k J K B,k E K D,k F Q K,k I Q E,k J D M,k F Q Q,k K A J,k F S M,k I D G,k I O M,k J R J,k F M G]), ([P M Q R,N B D F,P F G L,P K M T,P Q R S,P R S T,P J O R,P L O Q,P K O Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k F S M,k G D R,k D R B,k D S K,k E A L,k E F J,k B K D,k E R A,k F A S,k I D G,k G E B,k B K B,k J R J,k G B D,k A D M,k F M G,k J F J,k D O D,k I O I,k D K A,k E B K,k G J J,k A D F,k F I E,k I G Q,k B S R,k F F I,k I R G,k B T G,k D M O,k A I S,k G J S,k I A T,k B R Q,k D I J,k G F J]),
  ([N B D F,P K M T,P O S T,P Q R S,P R S T,P K O Q,N O R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K A I,k B Q A,k D R B,k E A L,k E F I,k E F J,k A A F,k A M O,k B K D,k E R A,k F A S,k J K B,k K A K,k I R O,k G E B,k E K D,k A M M,k B K B,k E E M,k E E O,k F Q K,k G B D,k K A L,k E G K,k J A M,k J K D,k A O E,k B B E,k D F D,k B B M,k F Q Q,k I S M,k F S F,k A D M,k B B O,k J D Q,k I O I,k J F S,k I Q D,k B T M,k E B E,k D B R,k D K A,k E B I,k E B S,k G E M,k G J J,k F S I,k J M R,k I T Q,k E L K,k A D F,k F I A,k B D A,k A K T,k I G Q,k D O M,k B S R,k G K K,k A I S,k B R Q,k F G O,k G F J,k D I J]), ([P O S T,P Q R S,P R S T,P Q S T,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J S T,k K A G,k D D M,k D S K,k E F I,k E F J,k A A F,k B O Q,k E R A,k F A S,k K A I,k A S S,k G E B,k E K D,k A E B,k G B R,k F Q K,k D D E,k D K I,k D Q J,k B L F,k B L I,k A D T,k A F T,k B L S,k B O G,k K A M,k F Q T,k A F F,k A F O,k A F Q,k J S A,k D J K,k G Q Q,k D A B,k E I Q,k J D S,k B A M,k I S E,k I S S,k F A G,k F E B,k B T S,k J S B,k E L B,k B R E,k J R T,k G Q K]),
  ([P K M T,N G L O,P B D F,N L Q R,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D D M,k D S K,k E F I,k A F F,k E E M,k E R A,k F A S,k A S S,k I S S,k A E B,k A F O,k A F Q,k G B R,k D A B,k D J K,k G Q Q,k D D E,k D K I,k D Q J,k J D S,k B A M,k A D T,k A F T,k F A G,k F E B,k B T S,k J S B,k E L B,k B R E,k J R T,k G Q K]), ([N A B D,N D F K,N G L O,N F K L,N B D J,P E G J],[k A A I,k G E K,k B Q O,k D A T,k G Q I]),
  ([P F J K,N G L O,P R S T,P B D F,P Q R S,N I L O,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D D M,k D S K,k E F I,k E F J,k E F K,k A F F,k B M J,k I S M,k A S S,k G E B,k I S S,k J K D,k K A Q,k E T R,k F E L,k J M J,k J M M,k E F R,k B A T,k G J G,k G O F,k I A B,k I S A,k B A S,k A E B,k D D E,k D Q J,k G O A,k G O J,k D A B,k A D T,k K A R,k B T S,k E L B,k G I S,k J E L,k I D O,k I D Q,k D Q S,k E B M,k G Q I,k I G O,k D E B]), ([N I L O,P B D F,P R S T,P Q R S,P F G L,N O R S],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k E I R,k E F I,k E F J,k E I Q,k G E B,k I S E,k K A Q,k K A S,k J M M,k D J K,k D T K,k A F O,k F A O,k G O F,k J K D,k F E L]),
  ([N G L O,P I L O,P R S T,P Q R S,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E E O,k E A L,k E E M,k I R O,k J F I,k J F S,k A M T,k F S F]), ([P B D J,P B D F,N L R S,P I L R,P F G L,P J O R,P Q R S,P R S T,P G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E A L,k A A F,k A M O,k E L G,k F A S,k I S E,k E K D,k B Q O,k B Q Q,k B Q S,k J M M,k D S B,k F B I,k E F R,k I O T,k G M S,k G O F,k F D Q,k F E L,k I F I,k J A D,k J A M,k D Q S,k G R F,k A R M,k F A B,k F F R,k E G K]),
  ([N M Q R,N L R S,P G L O,N D F J,P F G L,P J O R],[k A A O,k J A D,k J A M,k D M A,k G R I]), ([P B D F,P F G L,P J O R,P Q R S,P R S T,N O Q T,N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K A T,k B G A,k D S K,k E A L,k A A F,k A F F,k K B A,k B F T,k A S S,k E K D,k I S E,k B D D,k J O A,k I Q O,k E B M,k K B B,k A F O,k A F Q,k D J K,k K B D,k E T R,k F E L,k J O F,k F Q T,k J S A,k J M M,k E F R,k B A T,k G J G,k I A B,k I S A,k B A S,k D D E,k D Q J,k G O J,k A D T,k J R T,k B T O,k E L B,k G I S,k J D T,k J E L,k I D M,k I D R,k I D S,k E D L,k G I I,k J E J,k D D K,k I M E,k D E D,k G Q A,k D O S,k D Q I,k I A K,k J J A]),
  ([P M Q R,P A B D,P R S T,P J L R,P J K Q,P G L O,N B D F,P F G L,P I L R,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k B O J,k B Q K,k E T R,k F S M,k G B A,k B G A,k D M D,k D S K,k E A L,k A A F,k A M T,k E L J,k D F J,k I S E,k B O I,k B Q J,k B F T,k A S S,k E K D,k A M L,k F S F,k G K A,k F O Q,k K A O,k I S A,k A O M,k A S M,k B D D,k F Q J,k A F L,k J B B,k B O S,k D K I,k D Q J,k I J S,k I Q L,k D F L,k J O A,k D D Q,k E G Q,k A O F,k G I T,k K A E,k I B O,k G J L,k G J O,k D I D,k A I L,k B S K,k D J T,k D K G,k G Q A,k D K Q,k G T F,k I K I,k D E D,k E I I,k I D G,k I J B,k I B B,k G E R,k E Q B,k G J D,k J E L,k I M G]), ([P F J K,P D M Q,P R S T,P A B D,N G J K,P B F J,P E F J,N E Q R],[k A A M,k I O G,k F E G,k G L R,k E D L,k E L T,k J L E])
]
private def rs6 : List (List Lit × List Cid) := [
  ([P J M Q,P F J M],[k A A O,k B B F,k B B E]), ([P F J M,P D F I,P E F J,N M Q R,P A B D,N O R S,P B G I,P J K O],[k A A A,k A A B,k A A G,k A A I,k A A J,k K B I,k B G A,k D S K,k E A L,k A A F,k E G K,k J J M,k B F T,k E K D,k F S O,k G L S,k E I J,k D D Q,k E L Q,k F E O,k G T A,k D M M]),
  ([P A B D,P J K Q,P R S T,P M O R,P G L O,P F G L,N O R S,P J O R,N B D F,N L R S,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D S K,k E A L,k A A F,k B M T,k A M T,k E L J,k A M O,k F Q L,k I S E,k E G G,k A S S,k B F J,k B D D,k F S F,k I Q E,k E I Q,k I S A,k I Q O,k E B M,k K B F,k J A D,k J A G,k J A M,k J A O,k K B D,k D K Q,k D Q S,k D E S,k J S M,k A I L,k G L D,k G M I,k I I K,k G J J,k A J T,k F J S,k K B G,k I O M,k B K E,k K B J,k F R K,k I O T,k B K K,k F S B,k E E F,k E I F,k J T S]), ([N K M T,P G L O,P F G L,P Q S T,P R S T,P Q R S,N B D F,P M O R,N O R S,P J O R,N L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J M M,k E A L,k B M T,k A M O,k E F R,k K B K,k B R A,k J T J,k F J T,k F B I,k G O F,k I O T,k F E L,k K B I,k E G K]),
  ([P G L O,P F G L,N O Q T,P Q R S,P R S T,N O R T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B Q F,k E A L,k A A F,k I S E,k E K D,k E K E,k J O A,k B D D,k F Q K,k I Q L,k E G R,k K B E,k K B L,k B L F,k K A K,k B L S]), ([P M Q R,N A B D,P Q R S,N B D F,P R S T,P F G L,P J O R,P L O Q,P K O Q],[k A A A,k A A L,k F E L,k K A L,k J M M,k J T J,k E F R,k G O F]),
  ([N A B D,N I L O,P L O R,P Q R S,N B D F,P R S T,P F G L,P J O R,P L O Q,P K O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k B R D,k K B O,k E A L,k E F I,k J K D,k F A O,k F M D,k G E M,k I O I,k D B R]), ([P I L R,P B E J,P Q R S,P R S T,N J Q R,P D E I,N I L O,N A D J,N E F G,N B D J,N M Q R],[k A A A,k A A B,k A A O,k D R B,k D S K,k J A G,k D M O,k G J S,k B R Q,k G F J,k D I J,k I F I,k I O A,k E S Q,k G I Q]),
  ([N M Q R,N I L O,P R S T,P Q R S,P F G L,N B D F,N O R S,P A B D,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D R B,k E A L,k E F I,k E F J,k E F K,k A A F,k A M O,k E L G,k J K D,k G E B,k E K D,k A M M,k B B M,k B J R,k E Q R,k F Q Q,k I A M,k I S M,k F Q K,k E L K,k B B O,k B A S,k F S F,k D B L,k I O I,k I Q D,k A D L,k D K A,k E B E,k E B S,k G J J,k I T Q,k A D F,k F I A,k B T I,k D I M,k I G Q,k B S R,k A I S,k K B R,k E B M,k F S K,k J M S,k B D A,k F G O,k D O M,k D I J,k G K K,k G F J,k B R Q]), ([N F J K,N A D J,N I L O,N D M Q,N B D J,N B D F,N J Q R,P F G L,P J K Q,N L R S,N L Q R],[k A A A,k A A B,k A A G,k A A I,k D E T,k D O D,k D R B,k D S K,k E A L,k I O I,k A D M,k D K A,k E B K,k E B M,k G J J,k A D F,k I B B,k I G Q,k B S R,k I A Q,k I T O,k B T G,k D M O,k A I S,k G J S,k I A T,k B R Q,k D I J,k G F J]),
  ([P F G L,P Q R S,P R S T,N O Q T,N O R T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B Q F,k K B M,k B G A,k D S K,k E A L,k E F I,k E F J,k E F K,k E E M,k E E O,k K B A,k A S S,k G E B,k B K S,k I S S,k B G I,k K A T,k E G E,k E G R,k D F F,k I S B,k K B Q,k E L G,k K B S,k G K A,k E T R,k F S M,k G B A,k K A L,k A F L,k J M J,k J M M,k D F O,k E D R,k E F R,k A M T,k G J G,k I D E,k A M S,k F S F,k D Q J,k A L M,k K B T,k F O R,k B A T,k I B O,k I L M,k B A S,k D F A,k G J L,k G J O,k D D S,k G J E,k I S Q,k D K A,k I A R,k D G T,k I G O,k B R R,k G E S,k G J A,k D I O,k I M I]), ([N B D F,P F J K,P Q R S,P R S T,N F G L],[k A A A,k A A B,k A A G,k A A M,k D E Q,k D S K,k E A L,k B A O,k A S S,k F J T,k G Q B,k K B I,k F K O,k F M G,k E G K,k J M M,k F S M,k E D J,k I B O]),
  ([P M Q R,N E G I,P R S T,N G I L,P F J K,P Q R S,P B D F,P A B D,P I L O],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E T R,k J O F,k D O R,k B G A,k G I S,k F Q T,k A S T,k B F T,k J S A,k D O S,k J M M,k I R Q,k E F R,k G J G,k I A B,k I S A,k E L B,k D D E,k J D T,k J E L,k A D T,k J J A,k B T O,k D Q I,k I D M]), ([P F J K,N B D J,P Q R S,N F G L,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K D B,k B G A,k D K S,k D S K,k E A L,k A T E,k A T F,k I S M,k A F G,k A F Q,k B F T,k A G D,k G J R,k A K R,k D L L,k G Q D,k A K Q,k A Q E,k B R G,k D E D,k G Q A,k D O S,k K D D,k I R Q,k B L K,k D L S,k J A A,k B L J,k E L B,k D Q I,k E F R,k J J A,k J D T]),
  ([P A D J,N M Q R,N B D J,N F G L,N O R S,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K D E,k B G A,k D S K,k E A L,k E F I,k A T E,k A T F,k A E E,k A M O,k E Q R,k E Q S,k D J K,k B F T,k G K A,k A E D,k E I D,k J K D,k B L J,k A F O,k B D S,k E A D,k D T K,k D E Q,k D E S,k D I S,k A F E,k G I R,k F J T,k F K F,k G O T,k E T O,k E S Q,k E G K,k J T R,k E R Q,k E R D,k J L E,k D T L,k E B D,k I F J,k I F M,k I J A,k D M M,k D D T,k G J S,k F E M,k D G J]), ([N K M Q,N M Q T,P D F G,N I K R,P R S T,N M Q R],[k A A G,k E I E,k J L E,k F K F,k E B D])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N E F G,N B E G,P E F J,N A D J,N F G L],[k A Q F,k D G J,k A Q E,k G F G,k B R S]), ([P E F G,N I K R,P D F G,P R S T,N M Q R,P A B F,P G I M],[k A A A,k A A B,k A A G,k A A M,k E A L,k E S S,k I I F,k F J T,k G O T,k A B I,k E G K,k E M T,k F I Q,k D I M,k K D G,k F I A]),
  ([N M Q R,N B D J,P R S T,N F G L,N O R S,P Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D E,k K D F,k B G A,k D S K,k E A L,k J A A,k D B L,k D O D,k B F T,k G K A,k A D L,k B S E,k B T E,k G F K,k F K E,k D J D,k J J K,k J A F,k D J J,k B A G,k E B Q,k K D J,k K D I,k G J T,k D O S,k D Q I,k F K F,k J J E,k E I D,k F Q Q]), ([P A D J,N G J K,P Q R S,P R S T,N A M Q],[k A A L,k A A M,k G J G,k E R A,k E D J,k J M M]),
  ([N B D J,P Q R S,P R S T,N F G L,N O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K D E,k B O O,k K D K,k B G A,k D S K,k E A L,k A T F,k D J K,k D O D,k E T R,k F S M,k J O B,k B F T,k A S S,k G K A,k A F O,k A O M,k B D S,k A I D,k D I T,k D E Q,k D I S,k F K E,k F K O,k G O T,k I B G,k G S S,k J J K,k K D L,k E E G,k D Q G,k J F A,k A D F,k I D G,k G J T,k D J M,k K D I,k F E M,k B S T,k I J A,k F I E,k I B B,k J M M,k D T K]), ([N A D J,P B D J,P R S T,N M Q R,N D Q R,N F G L,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A B A,k A D M,k B G A,k D S K,k E A L,k A T E,k A M O,k E L G,k F A O,k B T E,k B F T,k B T G,k B Q M,k F J T,k F E M,k E G K,k D A J,k F B L,k G F F,k K D G,k D M M,k I F M]),
  ([P Q R S,P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K A O,k B G A,k D S K,k E A L,k E F I,k A A F,k A M O,k B O S,k B Q D,k B F T,k A S S,k E K D,k B Q F,k K D A,k B D D,k K D M,k I Q L,k E L G,k F A O,k F A S,k E G R,k A A Q,k B Q M,k B Q S,k J M M,k F E M,k E F R,k A Q F,k F B E,k G M S,k G O F,k I S A,k A Q E,k F D Q,k F E L,k B R S,k J A A,k J A M,k J K D,k D S D,k G R F,k K D O,k G I O,k E O R,k G O R,k E D L,k J L E,k E R Q,k E G K,k F E D,k D O S,k D Q I,k I R Q,k J J A]), ([N A B D,P G L Q,N J K Q,N D M Q,N G L O,P E G I],[k A A A,k A A G,k A A I,k A A M,k E A O,k B Q M,k B Q O,k F E M,k G Q A,k D M K,k I B I,k I Q S,k B R A,k F A A]),
  ([P A D J,P Q R T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E A L,k E F J,k E J F,k E K I,k E R A,k G G M,k E A E,k I R O,k I R T,k J M G,k E S L,k E G S,k E E S,k E I T,k E S E,k I R R,k A M T,k J F I,k B E G,k D K A,k D O T,k G J J,k K D R,k F J D,k E L G,k G J T,k G K A,k G M R,k D I G,k D I T,k B S O,k I L A,k I Q S,k G F T,k D D Q,k E T J,k F F A,k I K A]), ([N L Q R,P D E F,N B D J,P E G L,P Q R T,P D G L,P F G L,N J K Q,N Q R S],[k A A A,k A A G,k A A J,k A A M,k A A O,k E E S,k E I T,k B G F,k E A O,k E K I,k G T R,k I Q S,k I R R,k E G S,k J F I,k F F A,k D B R,k D K A,k I K A,k G E M,k F O F,k J E E,k G J O,k E L B]),
  ([P F J K,P K M T,N I L Q,P G O Q,N J K Q,N F K L,P E G I,P D E F],[k A A A,k A A I,k A A M,k E A O,k B A O,k F M G,k B A M,k G Q A,k F F M,k D E E,k I G O,k I K R,k D K B,k F I E,k G J J]), ([N E F G,P E G I,N J K Q,P Q R T,N B D J,P F G L,N Q R S],[k A A A,k A A B,k A A I,k A A J,k A A O,k K D S,k D D O,k E A O,k E F I,k E F J,k D D Q,k E F B,k E K I,k A E B,k G F Q,k G J T,k I S E,k I S S,k J F I,k A F I,k D A T,k D A B,k D F R,k K D T,k F Q G,k J M G,k K E A,k D O D,k I Q T,k A Q I,k D G K,k A Q G,k G F G,k B R T]),
  ([N F J K,P E J K,P Q R T,N Q R S,P F G L,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k K D S,k D B M,k I Q S,k E A O,k D T E,k E F B,k A D L,k E E S,k I Q T,k J M G,k B T F,k F I E,k G O T]), ([P E G I,N J K Q,N Q R S,P Q R T,P F G L,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K E B,k B G F,k E A O,k E F J,k E A E,k I G Q,k E G S,k F D R,k I G K,k K E D,k A F F,k F T T,k F T M,k D F E,k J M G,k G Q R,k E E S,k F J O,k I L G]),
  ([N J K Q,N B D J,P Q R T,N Q R S,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D S,k K E E,k D S M,k E F I,k E F J,k E J F,k E K I,k A S S,k I R T,k I S S,k J F I,k D A Q,k D O T,k I O I,k I R R,k B A O,k E I T,k B A M,k J M G,k F M G,k G B R,k D D E,k D Q J,k A D T,k G F A,k B T Q,k E Q O,k G Q K]), ([N B D J,P F G L,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D S,k K E F,k B G A,k D S K,k E A L,k E F I,k E F K,k E K I,k A M O,k B J K,k E A E,k F R I,k I A B,k B F T,k I R O,k I S E,k I S S,k F R T,k G D O,k B L A,k E E K,k E I K,k J K M,k E G S,k A T J,k A T K,k E E S,k E I T,k I R Q,k D D J,k D K O,k B F K,k I R R,k D B Q,k D J T,k A F B,k G L D,k E B I,k G E M,k G J J,k F J O,k I S K,k J F J,k A D F,k I L F,k G G S,k B S R,k E S L,k F E O,k D M M,k I B K,k B T G,k D E S,k A D L,k E L B,k G I M,k J E E])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P F G L,N Q R S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E G,k E A L,k E F J,k E K I,k E A E,k E L G,k F A S,k G L I,k I R O,k I S E,k J M G,k F D L,k E G S,k E E S,k E I T,k F D A,k I R R,k A M T,k J F I,k K D R,k D O T]), ([P Q R T,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D Q,k B G A,k E A L,k A M O,k E A E,k E J F,k E K I,k K D S,k K E I,k B F T,k F R T,k I R T,k G F R,k D B G,k B E G,k J F I,k J F J,k F R I,k F S O,k E I K,k A Q F,k I R Q,k A Q E,k D O S,k D E D,k F F R]),
  ([N D F J,N A D I,N F G L,P J K Q,P L O Q,P I L O,P A B D,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k D A A,k B G A,k D K S,k D L M,k E A L,k A T E,k E L J,k G T G,k I A B,k A K L,k B F T,k A G D,k B B E,k A K R,k D E S,k J F J,k A K Q,k A F F,k E K T,k G K F,k J B G,k A Q E,k E I K,k D E D,k I R Q,k F F R,k D O S]), ([N A D J,P I L O,P M Q R,P L O Q,N F G L,P A B D,P J K Q,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k B G A,k D D M,k D S K,k E A L,k A T E,k A T F,k E L J,k F Q M,k B F T,k A E B,k G F R,k G K A,k J F K,k B D S,k K E K,k D B G,k B S E,k D B F,k A D M,k J E S,k G F K,k B T E,k B T G,k D J D,k F J T,k F K F,k G O T,k B A E,k J F J,k D O S,k F L R,k F I M,k F M R,k G J T,k J E Q,k I I G,k I I A,k K D I]),
  ([P A B D,P J K Q,N Q R S,P L O Q,N F G L,P M Q R,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k B G A,k E A L,k E L J,k A M O,k B F T,k G K A,k D I T,k B E G,k K E L,k E R E,k E R M,k E I K,k J F J,k I R Q,k F S O,k D O S,k A Q F,k F F R,k A Q E,k D E D]), ([P I J M,P J K Q,N Q R S,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k B G A,k D S K,k E A L,k A T F,k B Q O,k B F T,k A S S,k F F R,k I S A,k D A O,k D O S,k D Q J,k I R Q,k G E K,k E I K,k F B B]),
  ([P J K Q,N F G L,P Q S T,P L O Q,N Q R S,P M Q R,N G I O],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K E M,k E A L,k A M O,k B Q M,k K E O,k F E M,k D A J,k D M K,k B E G,k J F J,k B B E,k F B J,k B A T,k G E J,k D O D]), ([N F G L,N G I O,P L O Q,P Q S T,N Q R S,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K E Q,k E A L,k J F I,k B E G,k D I T,k D M K,k G K A,k F E M,k E L G,k B Q M]),
  ([P E G I,N I J M,N J M R,N Q R S,N L Q S,N D M Q,N A B D,N G L O,N J K Q,N D K L],[k A A I,k K D R,k B Q O,k E E S,k G Q L,k J F Q,k E B L]), ([N I J M,N I L O,N L Q S,N Q R S,N D K L,N A B D,N J M R,N D M Q,N G L O,N J K Q,P D F M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k E G M,k K E S,k B G A,k B Q Q,k F O Q,k D O T,k E G F,k G Q M,k I O I,k I R R,k B R A,k D R L,k E I T,k F A A,k J B I,k G Q E]),
  ([N J K Q,P B D J,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k E A O,k E F S,k B G A,k E F I,k E F J,k A G E,k A M O,k B J R,k E L G,k F A Q,k F A S,k B Q I,k D S I,k E F D,k E J G,k E K J,k F D F,k A A Q,k B Q O,k B Q Q,k B Q T,k J L G,k J M I,k I R T,k F D B,k J F I,k A O K,k I A O,k G T O,k F B O,k E G F,k B E G,k B R T,k K E T,k F E D,k F J T,k D O T,k B R A,k I O I,k I R R,k F A K,k F A A,k D R L,k E I T,k G Q E,k J B I]), ([P B D J,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K E J,k K F A,k E F I,k B Q I,k E A F,k E J G,k E K A,k E K J,k F B B,k I R T,k F A T,k J K M,k K E Q,k E F Q,k I S E,k J L S,k E E R]),
  ([N A B D,P J K Q,P L O Q,N K M Q,N Q R S,N G I O,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A O,k B G A,k D S K,k E A L,k B Q O,k B Q R,k B F T,k A S S,k G E M,k I S A,k D B Q,k D Q J,k I R Q,k G E K,k E I K,k D A Q,k F I G,k F G A,k I G R,k J F K,k D B R]), ([P G I L,P E G I,N Q R S,N F K L,P J K Q,N G K L],[k A A B,k A A G,k A A I,k A A O,k I G O,k B D R,k I O I,k I R Q,k B A T,k E I K,k B A S,k F T O,k F F O,k D D S]),
  ([P F J K,P B G I,P A B D,P J K Q,P K Q R],[k A A A,k A A B,k A A L,k A A O,k F M J,k J B G,k E A L,k I A B,k G J O,k E K T]), ([N F J M,N A D J,N E F G,N I L O,P G O Q,N J M Q,P I L Q],[k A A A,k A A B,k I R E,k I R G,k D S K,k D A K,k D M O,k G F O])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N G I L,N I L O,P R S T,P J K Q,P Q S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k B E J,k D B R,k D K A,k E B F,k E B I,k E B J,k K E J,k K F B,k E A L,k E F I,k E F L,k F R J,k A M O,k B Q I,k E A F,k E F D,k G E M,k G J J,k J L R,k B L B,k F Q M,k K E Q,k B K G,k E R E,k F I G,k I F F,k K F F,k E B L,k J K F,k A D F,k D I M,k I G Q,k D O D,k F S A,k B S R,k K F G,k A R D,k F F F,k A R B,k B J S,k J K J,k E M A,k E S O,k G L J,k G G K,k B R Q]), ([P G I L,P J K Q,N Q R S,N G I O,P A B D,N K M Q,N F K L,N G K L,P D G I],[k A A A,k A A B,k A A G,k A A O,k B D R,k K F E,k G Q K,k D S K,k I O I,k I R Q,k D I E,k A S S,k I R K,k E I K,k I S A,k E K Q,k F M J,k D Q J,k G J L]),
  ([P K Q R,P F J K,N F J L,P J K Q,P A B D],[k A A L,k A A O,k F M J,k J B G,k I A B,k D F A,k E K T]), ([P F J K,N F J L,N Q R S,N Q R T,N G L O,P J K Q,P A B D],[k A A A,k A A B,k A A J,k A A O,k K F K,k E F I,k E J T,k J K M,k I S O,k E E R,k E F Q,k J L S]),
  ([N K Q R,P D F I,N B D J,N Q R T,N G L O,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k E I L,k B G A,k E A L,k E F I,k E J T,k I R Q,k B F T,k J K M,k B D I,k D J T,k E E R,k G J J,k J L S,k E A T,k E D I,k J Q Q]), ([P I K Q,N E F G,N A D J,N B D J,P K Q R,P D F I],[k A A A,k A A B,k A A I,k F L L,k B G A,k D R B,k D S K,k D D Q,k B F T,k A I S,k D M M,k F G L,k G J S,k D I I,k B R Q,k G F J]),
  ([N L O S,P A B D,P K O Q,P M Q R,P I K M,P D F I,N K Q S,N B D J,P K Q R,P F G L,P J K Q,N G I L,N G L O],[k A A A,k A A B,k A A I,k A A L,k D K O,k E E R,k E A L,k E R E,k I F F,k A I L,k G J J,k A D F,k F I G,k I G Q,k B S R,k K F O,k A I S,k D R I,k E B B,k F G J,k G L T,k E L R,k E M B,k I D G,k J L F,k D R R]), ([P J K Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k B J L,k D S K,k E A L,k E F I,k F R J,k A M O,k B Q I,k E A F,k E J G,k E J Q,k E K A,k E K J,k A S S,k F Q M,k I R T,k G B E,k I S S,k I S A,k I S B,k K E Q,k K F D,k D K I,k B E S,k I S E,k A F T,k D F M,k K F J,k K F I,k B G J,k I S K,k J F K,k I S Q,k K F L,k D J K,k A F O,k D E S,k K F M,k E R E,k K F Q,k J G S,k J K F,k K F O,k F S A,k F S O,k J F J]),
  ([N F J K,N A D J,P Q S T,N I L O,P E J K,N J K Q,N B F G,P G O Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k I Q T,k D S M,k E A O,k D T E,k I O I,k B S F,k D K A,k G F K,k G J J,k D J E,k F I E,k I R A,k J M I,k E B L]), ([P F J K,P D F J,P R S T,P L O S,P Q S T,P E F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E J,k E A L,k E F I,k E F J,k F M D,k F M E,k F M G,k G Q R,k B Q I,k E A F,k E J G,k E K J,k I G K,k J K F,k J K J,k J M I,k F T E,k F J Q,k F J R,k K E R,k I L R,k I O E,k I L G,k I G T,k E E S,k E B L,k J F M]),
  ([N F J K,P L O S,P R S T,P Q S T,N I J M,P E J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k D T D,k D T E,k E A L,k I O I,k A M O,k B Q I,k E A F,k E F D,k E J G,k E K J,k B J Q,k G K A,k I R T,k J F I,k E G L,k K E R,k K F S,k B O L,k I Q S,k E Q S,k E R A,k E R S,k E E S,k J K J,k J M I,k B K O,k E B L,k J F Q]), ([P L O S,P E F G,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K E J,k K F R,k D S K,k E A L,k E F J,k B J K,k B Q I,k E A J,k E K J,k A S S,k F D R,k F E M,k F S O,k I G K,k J F I,k F T G,k A F F,k D E A,k I K Q,k K G A,k F T M,k K F T,k J M I,k D F A,k G J O,k E D Q,k D K A,k F T R,k F T D,k E I T]),
  ([P E F G,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k K E J,k K F R,k K G B,k B G A,k E A L,k E J G,k E K J,k E G D,k F T E,k J F I,k B I S,k E B I,k B I R,k I G S,k D K F,k F I K,k G J J]), ([N L O S,N E F J,N G I O,P G I L,P L O Q,N I L O],[k A A A,k A A B,k A A O,k B I S,k B G A,k B I R,k E G D,k D Q F,k I S Q,k I G M]),
  ([N F J L,P D J L,P Q S T,P L O Q,P M Q S,P G I L,P B G I,N E F J],[k A A B,k A A M,k G K S,k D O F,k D O D,k I D I,k G L R,k F D M]), ([P J L Q,P D F K,P F K M,P L O S,P R S T,P B G I,P F J L,P L Q R],[k A A A,k A A B,k A L L,k F M O,k J B I,k E A L,k E F I,k F O Q,k G J O,k J K J,k F A E])
]
private def rs10 : List (List Lit × List Cid) := [
  ([P B G I,P G I L,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G D,k B G A,k D K S,k E F I,k E F J,k I O I,k A M O,k I R R,k E J G,k E K J,k G K J,k B J R,k D D Q,k A G D,k B A O,k A M M,k E J A,k B I G,k I R T,k I S S,k F F A,k A F S,k B A M,k K G E,k G Q K,k J K F,k K G F,k K G G,k E G F,k F S J,k J M I,k G K O,k G Q M,k F A G,k E L O,k B R A]), ([P K M T,P A D F,N F K L,P G I L,N G I O],[k A A A,k A A B,k A A G,k A A L,k A A M,k D S K,k I O I,k E R A,k A S S,k B A O,k G B R,k B A M,k D D E,k E Q O,k A D T,k G Q K,k B T Q]),
  ([P D F J,P F J L,P Q S T,P L Q R,P F J K],[k A A A,k A A B,k A A M,k F M O,k B G A,k E F J,k F M G,k E G F,k J M I]), ([P J L Q,N D F J,P G I L,P L O S,N G I O,P A B G,N F K L,P R S T,N J L O,P F J L,P L Q R,P D J L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J B I,k E R J,k D S K,k E F I,k G Q Q,k I A D,k A S S,k B A M,k F O Q,k G B T,k J K J,k D D F,k D K J,k A D T,k G E T,k B T Q,k E Q L,k G Q K]),
  ([P F J L,P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K E J,k K F B,k K G I,k B A K,k B G A,k D S K,k E F I,k E F J,k I R R,k E J G,k E K J,k A S S,k E J A,k I R T,k I S Q,k I S S,k K G K,k B S L,k D G B,k E G D,k K G L,k E G F,k J M I,k G B R,k K G J,k D K I,k G E T]), ([P K M T,N F J L,N F K L,P G I L,N G I O],[k A A B,k A A G,k A A M,k K G J,k I O I,k B T K,k F M G]),
  ([P G I L,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K E J,k K F B,k K G D,k K G I,k K G M,k E A L,k E F J,k A T F,k I O I,k I R R,k E J G,k D D Q,k B A J,k G K A,k E J A,k I R T,k F F A,k B S L,k K G O,k I G M,k A B Q,k J M I,k A R S,k D I E,k E O D,k D R L,k A R R,k G K Q,k G K R,k D E G,k D Q R,k B S B,k G Q E,k F L B,k E Q K,k G E D]), ([P F J K,P L Q R,P I L Q,P D F M,P R S T,N I L O,P L O S,P D F J,P D E F],[k A A A,k A A B,k A A M,k D R B,k E F I,k F F A,k F M E,k A Q J,k J K J,k D M O,k F O Q,k J B F]),
  ([N F J K,P I L Q,N I L O,N E F G,N J K Q,N B D J,P G O Q],[k A A A,k I R A,k I Q T,k D S M,k D M O,k D G K,k G J S]), ([P D F J,P I L Q,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G D,k K G Q,k E A L,k E F I,k A L A,k A M O,k B Q I,k E F D,k E J G,k E K J,k B G F,k E F S,k D D Q,k A L E,k I R T,k J F I,k E G S,k F O L,k B E G,k D B R,k D K A,k D O T,k E B I,k K G S,k G E M,k G J T,k B A O,k F F A,k F M E,k K G R,k D I G,k B A M,k G J Q,k J K J,k E E S,k I K A,k I K E,k I F D,k G L K,k E M A]),
  ([P I L Q,P Q S T,P R S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G Q,k K G T,k D K S,k E A L,k E K J,k E F S,k G Q Q,k A G D,k J F I,k B A M,k D B R,k D F S,k D K A,k G E M,k G T T,k G J O,k E K Q,k E L B,k G T J,k J E I]), ([P Q S T,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K E J,k K F B,k K F R,k K G D,k K G Q,k K I A,k E A L,k E F I,k E F J,k E F D,k E K J,k D D Q,k D K B,k D Q A,k E B L,k I S S,k G J J,k G J T,k J M I,k E R A,k F I E,k K E A,k I K R,k D O D,k I Q T,k B R T,k D G K,k G F G]),
  ([N F G O,N E F G,P R S T,P E F J,N I L O,N B E G,N B D J,N G I L],[k A A A,k A A B,k A A L,k A A M,k A Q I,k D G K,k E B I,k D S K,k E F I,k E F K,k A M O,k A Q G,k G J S,k B R T,k D M O,k E M L,k G F G,k E Q S,k E R A,k J K J,k J M J,k E R R,k E B M,k I T F]), ([P B E F,N B D R,P K Q S,P R S T,P I L R,P F I L,N B E G,N B D M,P F K M,P E F J,N A D J],[k A A J,k A A L,k A A M,k A A O,k K I B,k G L K,k G L J,k G F G,k A M O,k B Q J,k I T F,k B R T,k E F D,k F S B,k I K F,k I K J,k J B O,k G O K]),
  ([P D E F,N B D J,N I L Q,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I B,k B A K,k B G A,k D L M,k D O D,k D T D,k D T E,k D T G,k E A L,k I O I,k A A F,k A M O,k B Q J,k E A G,k E J B,k B A J,k B G K,k A J A,k B G T,k F E M,k B E M,k D B S,k D Q A,k E B E,k E F D,k E J G,k E K J,k F Q O,k B L B,k E G T,k E I L,k E D A,k G E M,k G J T,k B I G,k B M K,k B J I,k K I D,k I Q R,k I Q T,k I R J,k F E S,k B K F,k E R E,k F I G,k I F F,k I G I,k F R K,k D I M,k E M K,k B L D,k A G O,k E B M,k K I E,k B R Q,k D G M,k D G T,k J B J,k F F K,k J K J,k E S O,k F S B,k G G K,k I M M]), ([N B D J,N I L Q,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I B,k K I F,k D S K,k D T D,k D T E,k D T F,k E A L,k I O I,k A M O,k B Q J,k E J B,k D D Q,k D D R,k D E A,k B G T,k G K A,k B E M,k D K B,k E A J,k E F D,k E J G,k E K J,k E I L,k B E L,k G J J,k I K O,k B I G,k B M K,k D J A,k A J Q,k I G Q,k E Q E,k F I B,k F I E,k F I G,k J K J,k J M J,k I Q T,k F J R,k E B M,k B S F,k I O D,k D J E,k G E F,k G F K,k I E M,k A E G,k E S O])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N B M R,N I L Q,P A E F,N F J K,P I L R,P D I L,P B D J],[k A A L,k A A M,k G O M,k G O O,k E L G,k I T D,k G E E,k D M Q]), ([N I L Q,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I B,k K I G,k D O D,k D S K,k D T E,k D T F,k D T G,k E A L,k I O I,k A M O,k B Q J,k E J B,k E L G,k F A Q,k F A S,k G M D,k D S I,k E F D,k E J G,k B L B,k B Q M,k B Q T,k J K K,k J M J,k B I G,k F B D,k F E M,k I A G,k F B M,k E B M,k I Q T,k D A K,k K I I,k E O Q,k A D B,k G G F,k G F F,k I T F,k D M O]),
  ([P I L O,P B D J,N Q S T,P L O Q,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J F J,k J F I,k B G A,k E A L,k E L G,k F B D,k B F T,k B Q O,k E I M,k F F R,k I R Q,k D O S]), ([P B D J,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J Q J,k K F B,k K I J,k D T D,k E A L,k I O I,k A M O,k E L G,k F A Q,k B O M,k B Q J,k E A G,k B Q M,k B Q O,k E J I,k E K K,k B Q K,k F B K,k F E M,k I R T,k K I K,k B E G,k D O T,k E B I,k D M K,k F F R,k J K J,k J K M,k F B M,k F B B,k J F Q,k I Q S,k E E S]),
  ([N J K Q,N I L O,P R S T,N F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K I B,k K I J,k K I L,k D S M,k E A O,k D T D,k I O I,k A M O,k B Q J,k I R A,k G K A,k B E J,k D K A,k E B I,k B Q K,k E F D,k D J E,k B E G,k G J J,k I Q T,k K G S,k D I T,k B S F,k F S O,k I G Q,k I Q S,k G F K,k F I B,k E E S,k J K J,k J F Q,k E R R]), ([P E F I,P B E J,P I L R,P D M R,P R S T,N I L O,N A D J,P F K M,N E F G,N B D J],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k D R B,k D S K,k E F I,k D D Q,k E I Q,k A M O,k G F O,k G J S,k F E T,k I S S,k B R Q,k D T A,k D A M,k G F J,k F F K,k D I J,k J K J,k E S O,k F S B,k G G K,k I M O]),
  ([N I L O,N F J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I L,k K I M,k B A K,k D O D,k D T D,k D T G,k E A L,k I O I,k A M O,k B Q J,k E A G,k B A J,k G K A,k I R O,k B E J,k D B R,k D K A,k D O T,k E B I,k E B J,k B O R,k E F D,k F Q O,k E G T,k B E G,k G E M,k G J J,k G J T,k J L R,k J L T,k B O T,k B K F,k D I T,k E R E,k F I G,k I F F,k I G I,k E B T,k F R K,k A D F,k D I M,k I G Q,k E M K,k B L D,k B S R,k K I D,k A G O,k E B M,k I R J,k K I O,k D M O,k K I E,k B R Q,k D G M,k D G T,k J B J,k F F K,k J K J,k E S O,k F S B,k G G K,k I M M]), ([P M R S,P I K R,P I L O,P L O R,P D M R,P R S T,P D F M],[k A A A,k A A B,k A A G,k A A L,k A A M,k E S O,k F O Q,k B G A,k E A L,k A M O,k J B A,k B F T,k F S B,k D B Q,k J F O,k G G S]),
  ([N F J K,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I B,k K I L,k K I Q,k B A K,k B G A,k D J K,k D L M,k D S K,k D T D,k E A L,k A M O,k B Q J,k E A G,k B A J,k B F T,k A F O,k G K A,k I R O,k A L E,k B O R,k B Q K,k E A F,k E F D,k E J G,k E K J,k J O G,k F Q O,k E G T,k B O T,k B G M,k I R T,k I S K,k J F I,k J F K,k B G J,k D E S,k B K F,k K F D,k F R K,k K E M,k I S E,k E E O,k E E R,k K F M,k J I B,k E R E,k I F F,k K I R,k J J O,k J K J,k F L F,k F L G,k J F J,k D J D,k I G J,k G F K,k E M K,k B S F,k B S J,k I R J,k G O L]), ([P I L O,N Q R S,N Q R T,P F J K,N Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D S K,k E J F,k E K I,k B A O,k E A E,k I S M,k I R T,k I S K,k J F I,k K B I,k A T R,k K I K,k K F D,k K E M,k K F L,k I S E]),
  ([P J K Q,N B D J,N G I O,N K M Q,N I L O,P F J K,P K Q R,P L O Q,N Q R S],[k A A A,k A A B,k A A G,k A A L,k A A O,k J B G,k K F D,k A T Q,k E A L,k E F I,k I A B,k K F F,k A T A,k G K A,k I S S,k E K T,k D K A,k G D B,k A F L,k K F J,k D F M]), ([P G I L,N D F J,P E G J,N G I O,P A B D,P F K M,N F K L,N E F K,P D G I],[k I G O,k G Q K,k D I E,k E K Q,k G J L]),
  ([P K M R,P A B D,N J K Q,N I L O,N G I O,P G O Q,N F K L,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k D S M,k E A O,k A M O,k B A O,k F M E,k F T L,k A S S,k A M M,k B A M,k D D S,k G B O,k E L L,k F F K,k A M B,k D Q J,k A G B,k D F M,k K J B,k D K A,k D O T,k G J J,k G Q A,k F I B,k D E E,k I K R]), ([N D F J,N E F K,P A B D,P R S T,N J K Q,P B G I,P A G I,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k E A O,k E F R,k E F I,k A M O,k B Q J,k G F B,k G J J,k G J O,k G Q A,k B O R,k B Q K,k E F D,k E J G,k E K J,k A J Q,k D E E,k B O T,k K I T,k I R T,k I S S,k I K F,k I K J,k I K R,k E I S,k K J D,k B B T,k A J G,k J K J,k A D S,k E L B,k E S O,k J E J,k I E O,k E F T]),
  ([N D M R,P I L R,N I L O,N A D F,N B E G,P I O Q,N E F J,P G O Q,P F I L,P J Q R,P D F J],[k A A I,k I F A,k I F D,k I K B,k I K D,k B R T,k D E G,k G E G,k I E M,k D I J]), ([P A B E,P I L R,N I L O,N F M R,P B E F,N A D M],[k A A A,k A A B,k A A L,k A A M,k G G J,k D R B,k G G M,k I M F,k G F J,k D I J])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N E F K,N B E G,N J K Q,P R S T,N G I L,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k D I D,k B G F,k D R E,k E A O,k E F I,k E F K,k A M O,k B Q J,k A Q T,k B Q K,k E F D,k E G T,k E J G,k E K J,k A Q J,k K I T,k I R T,k I S S,k D B R,k D K A,k D M O,k E B I,k D G T,k K J D,k K J E,k J K J,k A L E,k E Q K,k F M G,k F O Q,k J M J,k E B M,k K J F,k E M A,k E S O,k K J G,k B R T,k G E O,k I K R,k G L O]), ([N B D M,P I L R,N E M R,P F J K,N I L O,P B G I,P E F K],[k A A A,k A A B,k A A I,k A A M,k A Q S,k D K S,k E A L,k B A O,k G L R,k G J J,k B A M,k A I F,k E Q E,k G L K,k D J E,k G J Q,k I O D,k F F A,k B S S]),
  ([P A B E,P I L R,N B F G,N I L O,N E M R,P G O Q,N E K Q,N D M R,P F J K,P B G I,P E F K],[k A A A,k A A B,k A A I,k A A M,k A Q S,k D K S,k E A L,k B A O,k E M S,k G J J,k B A M,k A I A,k E Q E,k E M M,k D I J,k G J Q,k I E M,k F F A,k B S R,k B S S,k I L D,k I O D,k B S F,k D J E,k G E F]), ([N G I L,P A B D,P R S T,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k B G A,k E A L,k E F I,k E F K,k A M O,k B Q J,k B A O,k B D L,k G K A,k I R O,k B Q K,k E F D,k E J G,k E K J,k B A M,k E G T,k K I T,k I R T,k I S S,k D K A,k D O T,k E B I,k G J J,k G J T,k J K M,k A J O,k A J Q,k K F F,k K J D,k K J I,k J K J,k A J E,k A Q S,k F J R,k E K Q,k F I E,k G J O,k J M J,k E B M,k E D R,k K J J,k E M A,k I E Q,k I E R,k I E S,k I F D,k K J K,k B R T,k B S D,k I K B,k A G R,k F D S,k E O D,k B R Q,k B S F,k I L B]),
  ([P I L R,P A B D,P G I L,P M R S,P R S T,P D I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K G Q,k E F G,k F K J,k J B B,k B Q J,k G D S,k G Q O,k E T L,k F O Q,k E J G,k B I F,k G D E,k I R T,k G R A,k I E A,k D F M,k G I F]), ([P K M T,P A E G,N F K L,P G I L,N G I O,P F J K],[k A A A,k A A B,k A A G,k A A M,k K G J,k D S K,k F M G,k A S S,k G F A,k G B R,k D Q J]),
  ([N D F J,N G J L,P L O Q,P E I L,P D E I,P B E G,N B D F],[k A A O,k G Q E,k G J L,k I S Q,k D Q K]), ([N D M R,P E I L,N B D J,P L O R,N E I O,N E F J,P B E G,N A D F,P D F J,P J L R,P G I R],[k A A G,k I F B,k I E T,k D O F,k G E D,k I F G,k B S B,k G K I]),
  ([P A B E,P B E G,N A D J,N A D F],[k A A A,k A A B,k A A G,k A A M,k G F I,k G E D,k D S K,k D Q J,k A S S,k F K O]), ([N E F K,P A B D,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K J L,k B G A,k D K S,k D S K,k E F I,k E F J,k E F K,k A M O,k B Q J,k A Q T,k B A O,k I S M,k I R R,k A G D,k A S S,k A M M,k B Q K,k E F D,k E J G,k E K J,k B A M,k B G T,k E J A,k E J B,k D F T,k K I T,k I R T,k I S S,k E I K,k B M F,k B M K,k I G O,k K J A,k A R S,k D A Q,k D I E,k K J D,k A R R,k K J O,k J K J,k D E G,k J M J,k K J M,k E G G,k B J D,k D R M,k B J B,k G Q J,k D Q I,k A L K,k E K Q,k F O Q,k J B D,k K J Q,k E Q K,k K J R,k E M A,k E S O,k G L R,k A E G,k K J S,k B S B,k G K R,k G L A,k F M M,k G G L,k D Q K,k G E Q]),
  ([N A B E,P D F J,N B D J,P R S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K I B,k K I S,k K J L,k K J T,k B G A,k D K S,k E A L,k E F I,k E F J,k E F K,k B Q J,k B A O,k F M E,k F M G,k G Q R,k I R R,k A G D,k I R O,k E A F,k E J G,k E K J,k B A M,k J M J,k E J A,k E J B,k D F T,k E G T,k E G G,k B M F,k J K K,k F J R,k K J M,k I O F,k D R M,k I G T,k B R Q,k F D S,k G L K,k E L R,k E M A,k I F B,k I F D,k D O F,k I K D,k I D I,k B S B,k G K I]), ([P D F J,P A B D,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A F Q,k K I B,k K I S,k K J L,k K J T,k K K A,k B G A,k D S K,k E A L,k E F I,k E F J,k E F K,k D F J,k B Q J,k B A O,k F M E,k F M G,k G Q R,k I R R,k A S S,k E J G,k E K J,k B A M,k J M J,k E J A,k E J B,k I R T,k E M M,k E G G,k B M F,k J K K,k F J R,k F O Q,k I O F,k J B D,k I G T,k D D Q,k F F A,k D G Q,k G J Q,k F M M,k I F B,k B S L,k D K J,k E S O,k G F D,k G G O]),
  ([N B G J,P D G J,N F M R,P R S T,N J L O],[k A A A,k A A B,k A A G,k A A M,k D K J,k B G A,k D K I,k D S K,k E F K,k F Q D,k A S S,k J M J,k J B D,k E G G]), ([P A B E,P E F K,P M R S,P R S T,P G I L,N D F J,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k D S K,k E A L,k E F J,k E F K,k A A F,k B J K,k G Q Q,k I R R,k B Q J,k A Q S,k A S S,k G Q B,k E K D,k B A M,k E J B,k E J G,k E J Q,k E K J,k J O G,k E M S,k B D D,k A R G,k E M M,k G A B,k I R T,k I S D,k G A F,k A F F,k A F L,k D E R,k D F A,k D F F,k D F I,k G J O,k D F Q,k I S Q,k A I M,k B S L,k D I O,k K K D,k D K R,k E O J,k G E T,k A D S,k E Q O,k G I D,k E S O,k J M J,k E T G,k E D R,k I O B,k I E Q,k D D Q,k G E R,k E O T]),
  ([N B D F,N A B E,N G I O,N D F J],[k A A A,k A A B,k D R B,k E A L,k G J M,k G J O,k A B O,k B S B,k B S L,k A B T,k A R R,k A B L,k G I K]), ([P A B D,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K I B,k K I S,k K J L,k K J T,k K K B,k E A L,k E F I,k E F J,k B Q J,k B A O,k I S M,k I R R,k G K A,k B Q K,k E F D,k E J G,k E K J,k B A M,k B G T,k E J B,k K I T,k I R T,k G A A,k E I K,k B M K,k K J A,k K J D,k J K J,k K K E,k K K F,k A F F,k E K Q,k G K D,k A J E])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N D F J,N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K K G,k B G A,k D M D,k D R B,k D S K,k E A L,k E F I,k E F K,k G Q Q,k B Q J,k B Q O,k B Q Q,k B Q T,k B R D,k B R K,k G E L,k A S S,k G E M,k B A M,k B O R,k B Q K,k D S I,k E J G,k E J Q,k E K J,k G Q A,k A M K,k B O T,k K I T,k G T O,k I R T,k I S D,k I S S,k D B B,k D B R,k E I S,k A F R,k A L T,k D A Q,k G Q E,k G Q J,k A M F,k G E K,k K J O,k I S Q,k F A E,k J M J,k D Q K,k J K J,k E G G,k F D O,k I F E]), ([N B D J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K K G,k K K I,k B G A,k D S K,k E A L,k E F I,k B Q J,k B A O,k A A Q,k B Q M,k B R M,k A F Q,k A L A,k F M E,k B F T,k A S S,k G E M,k G K A,k I R O,k B Q K,k E F D,k E J G,k E K J,k B A M,k F E M,k A A T,k B R A,k D B Q,k E G T,k K I T,k I R T,k F O I,k B R Q,k B S F,k F K O,k F K F,k A O J,k D B R,k I B J,k D Q J,k E I F,k A O R,k G E K,k F D O,k D A Q,k G L K,k I G O]),
  ([N B D F,N L R S,P F I L,N D M R,N D K L,N A B D],[k A A G,k B R A,k B R B,k G Q M,k I F A,k E B M]), ([P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K I B,k K I S,k K K J,k B G A,k D R B,k D S K,k E A L,k E F I,k E F K,k B Q J,k B A O,k A G E,k E L G,k F A Q,k F A S,k G L I,k G M B,k A S S,k B O R,k B Q K,k D S I,k E J G,k E K J,k B A M,k B Q M,k B Q O,k B Q Q,k B Q T,k J M J,k B O T,k K I T,k I R T,k F D B,k I S S,k F F A,k E G G,k E I S,k A Q J,k J K J,k D M O,k F D O,k F E J,k K K K,k J B D,k F A A,k G Q A,k D A Q,k D O T,k I R R,k J B B,k E I T,k D R M,k G Q E,k G Q J,k I S Q,k J B I,k D Q K,k I A I,k G F A,k G O Q,k G G D,k E O Q]),
  ([N L R S,N I L Q],[k A A J,k K K L,k E J D,k E K O,k B I T,k B M M,k J I D]), ([P B D J,P A E G,P B D F,N D F J,P D E O,P L O Q,P D E I,N I L Q,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K K M,k B G A,k D S K,k E F I,k E F J,k A F K,k F A O,k F A R,k G L I,k G Q Q,k E K O,k A S S,k I S S,k J K D,k J K Q,k B A M,k J K R,k F D K,k D S J,k D R K,k E G E,k A S R,k G Q E,k G Q J,k I B D,k I S B,k G T O,k I S Q,k D Q K,k D R S,k G F A,k J L I,k G G D,k E Q Q,k E O M,k J D E,k G O G,k I E E]),
  ([N G I O,P L O Q,N A B D,P B D F,N D F J,N D M R,N I L Q,N I L R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k B G A,k D L M,k D S K,k E A L,k E F I,k E F J,k B Q O,k B Q Q,k B Q T,k E K O,k I S M,k A S S,k G Q A,k D A Q,k D Q E,k B I O,k J K D,k K K O,k A O T,k B R J,k G E K,k I D I,k D Q J,k D Q K,k G B Q,k I S B,k J K R,k E G E]), ([P G I L,N D M R,N D F J,N A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B G A,k E F I,k A A F,k B Q Q,k G Q Q,k I R R,k E K D,k B A M,k K K M,k B D D,k G B K,k I Q O,k E I Q,k I S S,k K K Q,k I R T,k B J G,k D R O,k E J J,k A S F,k G Q E,k G Q J,k I S Q,k F A F,k E G B,k J K Q]),
  ([P L O Q,P K Q S,N A B D,N D F I,P I L O],[k A A A,k A A L,k A A O,k D L K,k J F I,k I S K,k F B D,k A K R,k A T R,k B R J,k A L D]), ([P G J K,P Q R T,P B D F,P D F M,P J K S,P D G J],[k A A A,k A A B,k A A G,k A A M,k A A O,k D S K,k F Q B,k A S S,k I S A,k J B S,k E F R,k F A L,k J L L]),
  ([P L R S,N G I L,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B G A,k D M D,k D S K,k E A L,k A A F,k B Q O,k B Q S,k B F T,k A K L,k A S S,k E K D,k G Q A,k B D D,k D A O,k D O S,k D O T,k D Q B,k I Q L,k I R Q,k J G D,k E G Q,k J G T,k I S D,k K K S,k D S B,k E K J,k G R F,k G R S,k G R T,k K K T,k D Q J,k G E K,k G F A,k F A R,k F B D,k F B G,k E D J,k E D K,k J L L,k B M B,k E Q Q,k E K K,k J D F]), ([N F M S,N L O Q,P A D F,P F K M,P B D J,P M Q S,P D E L,P E L O,P E L R,P F J O,P K O R,P O R S],[k A A A,k A A B,k A A G,k A A J,k J D G,k J D J,k E A L,k I E F,k G R M,k I Q J,k G G D,k E G Q,k F B R,k G O I,k E K K,k E O O]),
  ([N L O Q,P E G J,P A E G,N I K Q,P B D J,P O R S,P F J O,P K O R,P B D F,P D F M,P A D F,P F K M,P M Q S,P D E L,P E L O,P E L R],[k A A J,k A A L,k A A M,k A A O,k A D S,k K L B,k E K I,k E K J,k F B A,k E T B,k F A R,k A D R,k E Q Q,k B F A,k J L K,k J L L,k E E A,k E D J,k F E I,k J A M,k G O F,k G E Q,k E O M,k A B S]), ([P L O Q,P B D J,P B D M,P I L O,P M Q S,N J M Q,P E L O,P D E L],[k K I K,k I B F,k F D M]),
  ([N F M S,N L O Q,P A E G,N D F J,P B D J,P M Q S,P D E L,P E L O,P E L R,P K O R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k G R F,k J D J,k D S K,k E A L,k G Q Q,k J D G,k A S S,k I Q J,k B A M,k E G Q,k K L B,k I S D,k G F A,k D Q L]), ([P B D J,P D F M,P K O R,P B D F,N I K Q,P A E G,N D F J,P M Q S,P D E L,P E L R,P B D M,P I L O,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k A L F,k A L G,k D S K,k F B A,k F B F,k F A S,k F B K,k B A M,k A S S,k B G E,k J F L,k E G Q,k A S K,k E K L,k I S D,k G R F,k K L E,k G R T,k E K J,k K L F,k F A L,k B L O,k E G A,k K K T,k D Q J,k G F A,k K L D])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N D M R,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k B R O,k K K R,k B G A,k D L M,k D R B,k D S K,k E A L,k A A F,k B Q O,k B Q Q,k B Q S,k D M I,k E K O,k K L A,k B F T,k A S S,k E K D,k G Q A,k I E L,k B M M,k D S E,k B D D,k D A O,k D O S,k D O T,k E I A,k B M O,k I D K,k I Q L,k I Q M,k I R Q,k A S L,k J B M,k B G J,k E G Q,k E I I,k G T M,k I S D,k I S O,k F A J,k E F O,k J B A,k E I O,k K L G,k B R J,k G E K,k G R J,k G S A,k I F G,k D Q J,k D Q L,k E K L,k F Q B,k I S A,k J D G,k E F R,k J F I,k F A L,k E K J,k J L L]), ([N L O Q,N B D J,N A B D,P B D F,N D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k B R J,k B G A,k D S K,k E A L,k A A F,k B Q S,k B M J,k D S B,k E I Q,k E J M,k E K J,k A M J,k A S S,k E K D,k E K L,k G R F,k B D D,k G R S,k I Q L,k I Q O,k I Q Q,k E G Q,k A L S,k J R T,k I S D,k A M D,k D Q J,k D Q L,k F Q B,k I S A,k J D G,k E F R,k F A L,k J L L]),
  ([N E G J,P L O Q,P D J L,P B D M,P D G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K L,k B G A,k D Q J,k D S K,k E F J,k E K O,k F Q A,k F Q B,k A S S,k J K R,k I S A,k E G E,k E F R,k I S B,k B L J,k D Q K,k F D K,k I D I]), ([N B D J,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B R J,k B R K,k K L J,k D L M,k D S K,k E A L,k E F I,k E F J,k A A Q,k B Q O,k B J K,k G Q Q,k A T Q,k A S S,k I S S,k B K S,k G Q A,k B A M,k I S J,k B R R,k B G D,k E G Q,k I A E,k I S D,k A F R,k A M E,k A M F,k A G A,k K L K,k B R E,k F E E,k G E K,k J R T,k D A Q,k G Q F,k G Q K,k I R T,k I S Q,k F A F,k B J G,k E D M,k E J J,k J K Q]),
  ([N I L Q,P L O Q,N E G I,P B D F,N D F J,P D E O,P B D J,P D E I,N G J K],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K K M,k B E T,k E D D,k E D E,k E D F,k F A R,k E K O,k I S S,k B L D,k J K R,k D R K,k G Q E,k G Q J,k I S Q,k F A I,k E D M,k J K Q,k K K O,k E J J,k D A Q,k J A S]), ([P L O Q,N G J K,P B D F,N D F J,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k K K L,k K L L,k B G A,k D M D,k E A L,k B Q O,k B Q Q,k B Q T,k B F T,k A K L,k G Q A,k D O S,k K L M,k I R Q,k B I J,k I R R,k I R T,k D O T,k D Q E,k J F I,k K K S,k F B B,k J I A,k J G A,k E K L]),
  ([N L O Q,N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L I,k K L J,k B G A,k E A L,k A A F,k B Q O,k B Q S,k D S B,k E I Q,k F A Q,k G L I,k B F T,k E K D,k G Q A,k E J S,k B D D,k D O S,k G R S,k I Q O,k I Q M,k I R Q,k A L Q,k F A J,k D A O,k K L A,k E I I,k A L J,k J A T,k J B A,k D S E,k F A T,k E I A,k E I O,k E F O,k J B M,k K L G]), ([N A B D,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L L,k K L Q,k B G A,k D S K,k E A L,k E F J,k B Q O,k B Q Q,k E K O,k F A R,k K L O,k A S S,k G Q A,k J K R,k F G F,k I S A,k E G E,k J F I,k I S B,k D O T,k D Q K,k I R R,k I S Q,k D R K,k G Q E]),
  ([N K M S,N E G O,N D F K,N F K L,N I L R,N I L Q,P L O R],[k A A G,k A A I,k A A J,k A A O,k K K L,k D L Q,k D L R,k E K O,k J K Q,k J K R,k E J J,k D R K,k B J G,k G Q J,k I R T,k D E G,k A R R]), ([P G I L,P L O Q,P A B D,P B D F,P F K M,P F J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k E K Q,k D K S,k D S K,k E F I,k E F J,k A T F,k G B J,k A F G,k A M O,k E L G,k I R R,k A S S,k I S S,k I S E,k A M M,k A G D,k K K M,k G Q G,k G Q K,k D F S,k G B K,k A R F,k D E L,k A J E,k I G O,k D E B,k G Q I,k A S B,k D Q O,k K L S,k E L M,k G B Q,k I F R,k J D A,k A M B,k E L E,k E L A,k A G B,k J E M,k D F M,k D F R,k I R T,k J S B,k E J G,k J M G]),
  ([P L Q R,P L O Q,N D F J,P B D F],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k D L M,k E A L,k E F J,k E F K,k A M O,k G Q Q,k E K O,k B L A,k A M M,k B A M,k G A S,k J K R,k F R G,k K L T,k D E L,k I F R,k J D A,k J F I,k A J S,k E L E,k E L A,k D O T,k J E M,k A J G,k G Q A,k J M G,k D E E,k E F D,k I K J]), ([P K M S,P L O Q,N J M Q,P I L Q,P A B D,P B D F,P F K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B B R,k D D M,k E A L,k B K A,k E Q T,k B B Q,k B J T,k A E B,k E L A,k G B B,k G T T,k J F J,k D A B]),
  ([N I L O,N K M S,P B D F,P I L Q,N D F J,N G I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k D B R,k D K A,k D O T,k E B G,k E B J,k D K S,k D L M,k E A L,k E F I,k G Q Q,k E K O,k E L G,k I S M,k G F B,k G J J,k G Q A,k J K Q,k J M B,k B A M,k A G D,k J K D,k D E E,k E F F,k E K Q,k D F S,k G T J,k G T T,k A D S,k E L A,k E S K,k J D D,k J D K,k I M L,k E F R,k I B B]), ([P E G L,N F M T,P F J Q,P I L R,N K Q S,P K O R,N L O R,N E J K,N J K R,P L O Q,N E M Q],[k A A A,k A A G,k A A O,k K K L,k I M K,k I L O,k E A Q,k E F A,k E E Q,k I R O,k J M A,k J G K,k J E F]),
  ([P L O Q,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k K M A,k B G A,k D K S,k D L M,k D M D,k D R B,k D S K,k E A L,k E F I,k E F J,k A F G,k G Q Q,k E K O,k A A S,k E L G,k B F T,k E G E,k I S M,k A S S,k I R O,k I S S,k B K S,k B A M,k K B I,k E O D,k B K I,k I S O,k E K Q,k K L T,k A I F,k B G O,k E F O,k E F Q,k G Q G,k E B K,k B I J,k K M B,k I R T,k K M D,k B G J,k I S K,k J F I,k J F J,k I S Q,k A Q L,k D J F,k A M T,k B A T,k I A B,k I S A,k A R A,k D E F,k A M L,k A F R,k E L A,k E L B,k D K I,k D E I,k E Q D,k A J M,k J D B,k J D I,k A F T,k J F S,k D F L,k E K L,k B L T,k J K I,k J D D,k E L S,k A K A,k I B B,k K M E,k B T A,k F F R,k D O S,k D Q E,k I D B,k J I A]), ([N E G I,N F M S,N G I L,N B D J,N D F K,P Q R T,N F M T,P F J K,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k A R Q,k A L B,k D O R,k B G A,k D S K,k A A F,k B A O,k J D A,k B Q L,k A R O,k A S T,k B F T,k E K D,k A T S,k D E F,k D O S,k B D D,k I S L,k I R Q,k J B R,k I Q M,k D Q D,k E I I,k I S O,k E F O,k J D J,k D F G,k G R L,k K L L,k D R O,k I R T,k D Q E,k J G E,k J G Q,k J I A,k J B S,k J E A,k B E A,k J D B,k A M B,k J J B,k E D J,k E L F,k D Q G,k J D K,k D F L,k G T I])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P K O R,P F K Q,P D E F,P G L O,P E G L,P A B D,P B D M,P O R S,N F M S,N K M Q],[k J D J,k J K I,k I I O,k E L S,k I A R]), ([P D F M,N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k A L G,k A F R,k K L R,k K M F,k B G A,k D L M,k E A L,k E F K,k A A F,k A F F,k A F G,k B A M,k E K S,k E K T,k E L A,k E L B,k E L G,k B M J,k E A B,k E E M,k E I Q,k E K J,k B F T,k I S M,k E K D,k F D S,k E K Q,k I Q L,k E A I,k E K L,k I Q O,k E L Q,k E G Q,k E M A,k K M G,k G S K,k G J T,k G Q A,k A F I,k D E D,k D F L,k A Q E,k I I K,k B B L,k J D F,k J D G,k B B K,k D G D,k E L D,k G T K,k K M I,k E F O,k I S O,k E I I,k J K L,k G S B,k E F A,k D J T,k I M Q,k J A D,k G J J,k A O T,k I B E]),
  ([P K M S,N E G I,P Q R T,N D F M,P F J K,N G I L,P A B D,P B D F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D O R,k B G A,k A M O,k I F R,k J B Q,k I A B,k A S T,k B F T,k A M M,k E L E,k E K R,k E F R,k G B Q,k D O S,k E L M,k J E M,k J E O,k A M B,k G B G,k A G B,k J I Q,k D F L,k D Q G,k G T I]), ([N D F J,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K L R,k K M F,k K M J,k B G A,k D K S,k D L M,k D R B,k D S K,k E A L,k A A F,k A F G,k A M O,k E L G,k B M J,k E E M,k E I Q,k E K J,k A L O,k I A B,k B F T,k A S S,k E K D,k G T L,k A G D,k E K L,k E F R,k B D D,k I A L,k A R I,k I Q O,k D E M,k A J G,k I I S,k I I T,k D E D,k D E F,k G Q A,k G Q S,k G R R,k D O S,k K M K,k D R O,k J L L,k I A A,k D G A,k J G I,k J G Q,k E R S,k G D A,k G Q T,k D D G,k B T O,k A D T]),
  ([N E G I,N D F G,N F J K,P B D J,N F M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B G A,k A Q A,k I O I,k A A F,k E L G,k F A R,k B F T,k D O T,k E K D,k B Q S,k B R A,k D M M,k D O S,k B D D,k I R Q,k J B A,k I Q M,k E I O,k E I I,k F B F,k F A T,k J F L,k I O L,k E K L,k D Q E,k I T E,k J G Q,k J I A,k E T T,k G R E,k K K S,k D S B]), ([P G I K,P O R S,N D F G,N E F G,N F J K,P E G I,P B D M,P B D J,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k B D K,k D B L,k D T D,k I O I,k A A F,k A M O,k E L G,k F A O,k F A R,k E K O,k E K D,k B Q O,k B Q S,k J K Q,k F B I,k F F R,k F G A,k F G B,k F G D,k E B G,k E G I,k E I D,k E I G,k J G Q,k E I I,k E I O,k J F K,k F D G,k F B Q,k F A T,k F B F,k E E M,k G S L,k I O O,k I S T,k I O M,k E B R,k A K J,k B T E,k D L J,k A K Q,k A D L,k B E O,k B R G,k G G E,k J G F,k E O M,k D S E,k G O E,k I E D]),
  ([P J K O,N D M O,N F K L,P F G K,P D E F,P E F J,P O R S,P M O R,P B D J],[k A A J,k A A L,k A M R,k F A T,k G M O,k A O A,k D T S,k E E G,k E O L,k G S J,k I O S,k D A M,k G G F]), ([P O R S,P D F J,P B D J,N D F G,N E F G,N F J K,N F K L,P D E F,P E G I,P B D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M O,k D B L,k D O D,k D T D,k E A L,k I O I,k A A F,k A L A,k A M I,k A M O,k E L G,k F A O,k F A R,k E K O,k E K D,k A K G,k B Q O,k B Q S,k J K Q,k F B I,k F F R,k E B G,k E G I,k F D G,k G S L,k K M Q,k E B R,k D T I,k D T J,k I O O,k J K I,k B L T,k F B K,k F B F,k E G K,k J F J,k I S T,k E E M,k E K J,k I O M,k A K J,k B T E,k D L J,k A K Q,k A D L,k B E O,k B R G,k G G E,k E O M,k G O B,k G O E,k E B A,k J L L,k E R S,k J G F,k J G I,k D S E,k I E D]),
  ([P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M L,k E A L,k E F G,k E F I,k E F J,k A F F,k A F G,k A M O,k E K O,k A F Q,k A L A,k F A A,k E T S,k F D R,k A L E,k A G I,k E L G,k F A O,k F A Q,k F A R,k F A D,k D B L,k I O I,k B Q O,k B Q T,k E J S,k J K R,k F A J,k F B M,k E B K,k K M M,k F F R,k K M R,k D S J,k E F F,k E J J,k E K L,k F G E,k J F O,k J K D,k B E G,k E B J,k D L I,k J L I,k J M B,k F B Q,k F B F,k I T A,k I T B,k I T E,k E F A,k A K K,k B T F,k J G F,k A K S,k A D L,k I E B,k B R I,k G G E,k G O D,k E O M]), ([P B D J,P E O R,N G I O,P G O Q,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k D S K,k E A L,k E F I,k E F J,k B M J,k A G E,k A M O,k E L G,k F A O,k F A R,k G L I,k G M D,k E K O,k F D B,k B Q M,k B Q T,k B R A,k B R B,k J K D,k J K R,k F E M,k F J T,k G Q M,k F B J,k F D K,k E B K,k J F J,k I B J,k I B L,k B E G,k E B J,k D A K,k D M O,k D M K,k J L I,k G E E,k G F F,k I B I,k F B Q,k A D B,k B F Q,k E O M,k E F A,k G O D,k J G F,k I E B]),
  ([P D F G,N E F G,N I L O,N B D J,P I L Q,N D M Q,P G O Q,P D G I],[k A A A,k A A B,k I B J,k A K B,k D S K,k D G K,k I B L,k G J S,k D M O]), ([N D M S,N A D F,N D F I,N D M Q,P I L Q,P D I L,N B E G,N E F J,P G O R,P I O R,P E G L,P D F J,P J R S],[k A A I,k B T G,k I F T,k I M A,k I M B,k I M D,k B F M,k B R T,k D E G,k J A R,k G E G,k I A T,k D I J]),
  ([P D E F,N B E G,N I L O,P I L Q,P A B D,P M S T,N D M Q,P G O R,P I O R,P A D K,P D F K,P B G I,N K M R,N J K R,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k B I I,k A D Q,k B G G,k D L A,k D R F,k E A Q,k J F M,k B G A,k A F I,k B F S,k I D F,k I R R,k E K O,k I R T,k E I A,k A G D,k F E M,k G J O,k E G E,k D F L,k B E G,k D F S,k I B Q,k K O A,k D I G,k D E R,k I R J,k I T B,k E Q K,k F F A,k I B O,k A Q J,k D G Q,k E F R,k D M O,k E T K,k I B L,k K O B,k E M D,k G L K,k I K F,k I K G,k B R T,k D I J,k G E G]), ([N G I L,N D M Q,P F O R,N I L O,N E M Q,P G O R,P I O R,P D F K,N B D J,P A D J,N K M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k B E J,k D K A,k D O T,k E B J,k A B B,k E A L,k E F I,k E F J,k B F S,k A E E,k A M O,k E Q S,k E K O,k B E G,k A B D,k G J J,k G J T,k G K A,k J L I,k J M B,k J K R,k D I T,k E R S,k E R G,k E B K,k K O D,k D D Q,k D D R,k D E A,k F S O,k I G Q,k I L G,k I L I,k I L K,k E Q E,k B F Q,k B S F,k D J E,k E F A,k G E F,k J G F,k I A T,k I M J]),
  ([P D F J,P E I L,N B D J,P I O Q,N D M Q,N D F G,P A D J,P G O R,P G I L,N E F J,P J L Q],[k A A B,k A A G,k A A M,k A A O,k I B Q,k D O D,k I R R,k I R T,k D O F,k I G M,k E Q K,k B I K,k A R S,k D I E,k E R I,k A R R,k G E D,k G K I,k B S B]), ([P A D J,N K M S,P G O R,P F O R,N I L O,P I O R,N B D J,P L O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k A B B,k B G A,k D S K,k E A L,k E F I,k E F J,k B F S,k B J G,k B M J,k A E E,k E Q R,k G G M,k G I E,k E K O,k A B D,k A S S,k G K A,k I R T,k I S S,k E S F,k J K D,k J K R,k A F L,k D F F,k E S K,k E T F,k E G E,k D F M,k I L R,k K O E,k I S B,k G Q M,k I D D,k I G T,k I O I,k D E R,k D R K,k D D Q,k I R J,k F F A,k K O F,k D F A,k K K F,k I S Q,k D Q K,k K J B,k A Q R,k E O T,k E M S,k A D G,k D I O,k I B D])
]
private def rs16 : List (List Lit × List Cid) := [
  ([N D F J,P G I L,N D M Q,P J L Q,P G O Q,P F G O,P M Q R,P A B E,N G I O,P D G I,P F K M,P L O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k K M S,k I B J,k G Q F,k I D D,k D L M,k E A L,k E F I,k A A Q,k E K O,k D E O,k I S Q,k K K M,k G J O,k I S S,k G D J,k I S B,k F O T,k B S L,k D F F,k D K J,k D Q K,k B J A,k G E T,k K J B,k D K G,k G I D,k A Q S,k E T F,k E M S,k I L E,k D I O,k D D Q,k I B D,k E O T,k G E R]), ([P G I L,N D F G,N G I O,P M Q R,P G O Q,P A B E,P J L Q,N D M Q,P D G I,P F K M,P L O Q],[k A A B,k A A G,k A A I,k A A J,k A A M,k K K L,k K M S,k I O I,k E K O,k D E R,k K O I,k E Q K,k G Q R,k I B Q,k G E D,k F J M,k D I E,k I L I,k I G M,k D D Q,k F F A]),
  ([P D F G,N D M Q,N A D J,N I L O,N B F G,N L Q R,P G O Q,N D K L,P D G I],[k A A A,k A A B,k A A G,k I B J,k A K B,k D S K,k G Q M,k B S F,k E B K,k G F K,k I B L,k D J E]), ([N F J K,N D M Q,N F K L,P A B D,P F G O,P G O R,N K M S,P M Q R,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k I T B,k D O D,k D T D,k E A L,k I O I,k B F S,k A M O,k E K O,k D K A,k E B J,k I B J,k I Q T,k F R S,k G J J,k J L I,k J M B,k D E Q,k F R G,k I R E,k I B B,k I G B,k I T R,k I G Q,k E M D,k D D Q,k G L J,k I A R,k D G T]),
  ([N G I L,P F K M,N I L O,N A D J,P A B D,N D M Q,P G O R,P I O R,P F J K,P D F K,P F G O,P M Q R,N K M S,N B D J],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k B E J,k D K A,k D O T,k E B J,k B G A,k D D M,k D R B,k E A L,k E F I,k E F J,k B F S,k A M O,k E K O,k B E G,k B D L,k A E B,k G F Q,k G J J,k G J O,k G J T,k J L I,k J M B,k J K R,k D A B,k D A T,k A D F,k A J Q,k A D M,k I B O,k F M L,k E B K,k E D O,k F J M,k E F R,k B G G,k I B Q,k I L I,k F O K,k E I A,k B S R,k F F A,k A Q J,k D G Q,k D M O,k I B L,k K O B,k E M D,k G L K,k I K F,k I K G,k B R T,k D I J,k G E G]), ([N D M Q,N A D J,N I L O,N B D J,P G O R,P I O R,N K M S,P L O S,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k B G A,k E A L,k E F I,k E F J,k B F S,k B J G,k B M J,k I D F,k E K O,k G K A,k I R T,k I D J,k I S S,k J K D,k J K R,k A F L,k D F F,k E G E,k D F M,k K O K,k B R A,k D E R,k I R J,k K O L,k K O M,k I D D,k K O J,k D R K,k K K F,k G Q R,k I B Q,k F J M,k I L I,k B R Q,k F D S,k D O F,k I G M,k I D I,k A J I,k G K I,k I B A,k B S B]),
  ([P G I L,N B F J,N A D M,P F K M,P L O Q,N A B E,N G I O,N B D M,N L Q R,N E K L],[k A A A,k A A B,k A A G,k A A O,k K M S,k B G A,k D S K,k E F I,k I G T,k I R R,k K K F,k E G E,k A S S,k I S S,k B R Q,k D R K,k I S B,k G L K,k I G O,k A R S,k D A Q,k A R R,k B S B,k G K R,k G L A,k F M M,k G G L,k D Q K,k G E Q]), ([P F J K,N A B E,P G O R,N B D J,N I L O,N G I O,N L Q R,P D M Q,P L O R],[k A A A,k A A B,k A A M,k A A O,k K K L,k K M S,k B M G,k E A L,k E F I,k B A O,k I S M,k E K M,k K K F,k B A M,k J K D,k G Q R,k E S K,k F D K,k F J M,k G L R,k I L R,k K O Q,k D B R,k D O T,k E B J,k G E O,k G J T,k J M B,k G L O,k B R T,k F M L,k I M L]),
  ([P M Q R,P E F J,N A B E,N A D J,N I L O,P G O Q,P I L Q,P F G L,P B E J,P D M Q],[k A A B,k A A J,k A A L,k A A M,k K K L,k A M O,k E K O,k F D K,k F R S,k G L O,k I G Q,k B R Q,k K F G,k G L J]), ([N A B E,N A D J,P G O R,N I L O,P D M Q,N B D J,N L Q R,N G I O,P L O R],[k A A A,k A A B,k A A G,k A A J,k A A O,k B E G,k K O R,k E A L,k B F S,k D O D,k I O I,k G F R,k G K A,k D B R,k D O T,k E B K,k D B G,k G E O,k G J T,k K O S,k B R T,k J A E,k A Q G,k B S F,k G I J,k A B I]),
  ([N M Q R,P D E J,P A B E,P F G L,N A D J,P G O R,P L O R],[k A A A,k A A B,k A A M,k A A O,k E F I,k J A E,k J K D,k F I A,k I S M,k I G Q,k D O D,k D G K,k G F G]), ([N F J K,N J M S,N I J M,P I L Q,N E M Q,N A D J,N B E F,N B F G,P F G L,N J K R,P I O R,P G O R],[k A A A,k D S O,k I T A,k I T E,k I T B,k B F M,k D G M,k B S F,k J F L,k I L K,k G F K,k D J E]),
  ([N G I L,N A D J,N I L O,N B F G,P I O R,P G O R,P A B E,P D M Q,P L O R,N K M S],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k B E J,k D K A,k E B J,k D D M,k D R B,k E A L,k E F I,k E F J,k A A Q,k A M O,k E K O,k B E G,k G F J,k G J J,k J L I,k J M B,k J K R,k D I T,k D I J,k A D F,k A J Q,k E B K,k K Q A,k I K K,k E L R,k E S K,k F J M,k F R S,k G L S,k G G J,k I K S,k G J Q,k F I R,k G G K,k D I M,k F I J,k K Q B,k F F A,k G G R,k B S S,k A E R,k I L K,k D B K]), ([P E F G,N A D F,N G I O,P M Q R,P G I K,P L O Q,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K K L,k B D K,k E F I,k I G T,k I O I,k E K O,k A S T,k F J E,k I L R,k F T F,k G K E,k F J M,k D K I,k B S L,k G Q R,k G E T]),
  ([N K M S,N I L O,P L O R,P I O R,P G O R,N B D J,P L O S,P F O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k K M S,k K O G,k B G A,k D S K,k E A L,k E F I,k E F J,k B J G,k B M J,k E K O,k D F J,k K O O,k A S S,k G K A,k B G S,k I R T,k I S S,k J K R,k B E D,k E G E,k K O T,k B F D,k I S B,k K Q D,k B D R,k I O I,k B A O,k I S M,k B A M,k J K D,k E S K,k A D S,k K J S,k K Q E,k D I E,k D D Q,k I G O,k F F A,k E M M,k G G O,k I G M,k G J Q,k I S Q,k B S L,k D K J,k G F D]), ([P F J K,N I L O,P D G I,N F K L,N G I O,P K M S],[k A A A,k A A B,k A A M,k K M S,k D M D,k E A L,k B A O,k F M F,k D F F,k A L R,k B A M,k G J O,k F Q B,k E Q M,k B S L,k D K I,k G E T])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N F G O,N B E G,N A D J,P E F J,N E F G],[k A Q I,k D G K,k A Q G,k G F G,k B R T]), ([N I L O,P G O R,N B D J,P L O R,P I O R,P F O R,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k E I S,k E A L,k E F I,k B F S,k B J G,k B M J,k A M O,k E K O,k K Q F,k G K A,k I R T,k I S S,k B K A,k E Q T,k A F L,k B E G,k B J T,k D F M,k D I T,k K Q G,k D O D,k I O I,k D K A,k D O T,k G J J,k G J T,k A D F,k F I D,k I G Q,k B S R,k K Q I,k F F G,k J A E,k I R E,k F R S]),
  ([N E F G,P I K Q,P I L O,P L O Q,P G O R,N A D J,P E F J,N B E G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q I,k B G A,k D S K,k E A L,k D D Q,k A M O,k I R Q,k I S K,k E K O,k J A E,k B F T,k D E S,k F R S,k D B Q,k J F J,k F E O,k G G S,k D M M,k E S K,k I B K]), ([N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K K L,k K M S,k B G A,k E A L,k B Q G,k D S J,k E A K,k E F F,k E J J,k E J R,k E K L,k E K O,k B F T,k I R O,k B Q E,k B F S,k B J G,k G B F,k B M J,k I R T,k K M T,k G K A,k K Q J,k B E I,k B G J,k J F I,k J F S,k B D S,k I S Q,k A M T,k F R G,k D I S,k D F A,k E S D,k J G A,k F O E,k G F R,k I R Q,k B A T,k D J T,k D O S,k D O D,k G J J,k G J T,k F J B,k K Q K,k A S J,k I K T,k I G Q,k J F D,k D B G]),
  ([P G O R,P I L O,N A D J,P E F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k B G A,k D S K,k E A L,k A Q B,k F T B,k A A F,k A M O,k E K O,k F T J,k B F T,k A S S,k F E M,k F S O,k F S R,k G F R,k E K D,k A T I,k D E R,k B D S,k B Q M,k D D T,k J I I,k A E Q,k F Q K,k J F E,k G O T,k D B F,k E L G,k B F M,k B M D,k A E O,k B J J,k A J Q,k A T L,k G K A,k B F O,k E K G,k F K M,k B F F,k J F F,k B S F,k A F D,k B E R,k D B I,k B L T,k G F K,k A E M,k J G I,k F L D,k F K T,k D J D,k D B O,k F K R,k B F R,k B F G,k F R O,k F R D,k I J F,k I J A,k F I R,k F I A,k F I D,k J K I,k E I G,k F I O,k F K F,k E D S,k J E R,k F J M,k E K J,k I L J,k J L L,k E B A]), ([P D E J,P E J K,P F G K,P E F G,P Q R T,P M Q R,P E J M,P J M S],[k A A A,k A A M,k B O K,k A J R,k F I R,k F I D,k F J O,k B O L,k J L L,k I L F,k E F R,k E E L,k F I I]),
  ([N D E J,P B F J,P J M S,P G L O,N J M O,N F I L],[k A A A,k A A B,k A A G,k A A I,k K M S,k D S K,k E A L,k G J I,k G O T,k B S G,k D E Q,k E O F,k I O T]), ([P D E J,P J M S,P E F G,P F G K,P M Q R,P E J M,N L O Q,P J O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k K Q L,k E Q F,k F I R,k E A L,k E A B,k E K J,k F J A,k F E M,k B O K,k K Q O,k I J O,k B S T,k B O L,k E E G,k I J A,k E K K,k F R A]),
  ([P I O R,P M Q R,P F G K,P E F G,P E J M,P I L O,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k B G A,k D S K,k E A L,k A Q B,k B M S,k A M O,k E K O,k B F T,k F S O,k F S Q,k F T K,k G A O,k F R S,k J G I,k B G Q,k B A A,k B A F,k J F J,k D F D,k E E M,k K Q R,k G J J,k K Q Q,k D J T,k D J K,k F S S,k F M F,k J G Q]), ([N D E J,P M Q R,P G L O,P E F G,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k B G A,k D L F,k D S K,k E A L,k A Q B,k A F K,k D E J,k B M S,k E K O,k B F T,k A S D,k A S S,k G J J,k G O T,k G K A,k F Q L,k G A O,k A Q K,k F T F,k B S K,k D J T,k D E Q,k D D E,k D K I,k A B Q,k F S T,k I J S,k I O T,k I Q E,k A D A,k G E R,k E I I,k A S O,k E T E,k F J J,k A S Q,k G I A,k G I B,k E Q G,k D J K,k I A J,k G Q R,k D L D,k G E T,k G A D,k G I D,k D F G]),
  ([P M Q R,P I L O,P E F G,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K Q L,k K Q M,k B G A,k D S K,k E A L,k A Q B,k F T B,k B M S,k A M O,k E K O,k B F T,k F E M,k F S O,k G F R,k F R O,k F R S,k B D S,k B Q M,k D B J,k J F J,k D B F,k E L G,k I J E,k E E M,k G K A,k K Q S,k K Q T,k A J Q,k F J J,k F J M,k I J Q,k I J S,k E B R,k B S E,k I L L,k G F K,k D J G]), ([N F G L,P D E J,P E F G,N M Q R,N K Q R,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k E F R,k B G A,k D S K,k E A L,k A T E,k A T F,k A A F,k B D G,k D J O,k B F T,k E S R,k F E M,k F S O,k G F R,k D E S,k E K D,k E A I,k B D S,k B Q M,k E G K,k D B F,k E L G,k B B E,k K B I,k G K A,k B A T,k B S E,k A B I,k G F K,k A I I,k F L S,k B J E,k D J J,k B A G,k E B Q,k I I F,k E M T,k F I L,k F I O,k D I M,k I O S,k F I A,k E E G,k J K I,k F I F,k D T I]),
  ([P D E J,N M Q R,P E F G,N K Q R,N A D J],[k A A A,k A A B,k A A G,k A A M,k A A O,k K K L,k K R B,k E A L,k E F K,k I G Q,k J A D,k F S O,k A S G,k F I A,k E F A,k E G K,k J K G,k F I O]), ([P I L O,P E F G,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k K R A,k B G A,k E A L,k F T B,k A A F,k A M O,k B D G,k B F T,k F S O,k F S R,k E K D,k B D F,k E A I,k E G K,k J I I,k F Q K,k D F K,k F Q R,k B B E,k K B I,k B L J,k A L I,k K R D,k A D M,k G J J,k G O T,k A I L,k D J T,k B T E,k D K M,k F S S,k I O T,k E I B,k F R O]),
  ([N B G I,P E F G,N I L O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K L,k K M S,k K Q L,k D K A,k D J S,k B G A,k E F G,k E F I,k E I Q,k E K O,k F T A,k I G T,k I O I,k I G K,k B G R,k G A R,k I L R,k I S M,k E G B,k E I D,k F T Q,k F J M,k D F A,k G Q R]), ([P E F G,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K Q L,k K R E,k E A L,k E F I,k E I Q,k K R F,k G F R,k G J J,k A J O,k F J E,k I G T,k B E J,k E B G,k B E G,k J K Q,k D B G,k F I D,k I G Q])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N A B E,P Q R T,N M S T,P D F I,P I L M,N J M Q,N F J M,N I L O,N B D K,N D K L,N B D J,N E I O,N E F G],[k A A A,k A A B,k B S B,k B R Q,k D S K,k G K M,k G J S,k D M O,k F L Q,k I R G,k J M T,k D R K]), ([N I L O,P F G L,P E F J,N J M Q,N A D J,N K M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K Q L,k D A E,k K R G,k D R B,k E A L,k E F I,k A A F,k E I Q,k A M M,k D D Q,k I S E,k A J D,k F F A,k A J B,k I O I,k A D M,k B E F,k D B R,k D O T,k E B E,k E B G,k E B J,k E B R,k F S G,k J K Q,k J K T,k B K A,k F A R,k F Q T,k B J T,k G E M,k G J T,k B O L,k F F G,k E L M,k K Q I,k I R D,k I R I,k I R E,k E E T,k B T I,k E F D,k E F E,k A I S,k F G S,k K R I,k G F G,k G F J,k D G M,k D I J,k F E S,k F G Q,k F G R,k J M T,k D T B]),
  ([N F J M,P I L O,N J M Q,N J M O,P F G L],[k A A A,k A A B,k A A G,k A A J,k I O T,k E A L,k E E M,k I O J,k J F J]), ([P A D M,P J K O,P D E F,P E F K,P M Q R],[k A A J,k A A L,k K K L,k K Q L,k B M S,k E K O,k E S J,k E S K,k G S J,k I D G,k D T S]),
  ([P J K O,P A B E,P F G L,P D E J,P E J M,N F J O,P D E F,P E F K,P M Q R],[k A A A,k A A B,k A A J,k K K L,k K Q L,k K R L,k E F K,k D T O,k G G K,k D I M,k A S I,k F I F,k F I S,k F J A,k J K L,k I T I,k E F A]), ([P A B E,P F G L,P M Q R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k G F G,k K R G,k D S K,k E A L,k B M S,k A M O,k B J K,k F Q M,k E K O,k D F J,k D I B,k D D Q,k F R O,k F R S,k F O M,k A J D,k F F A,k F F B,k K R J,k I Q L,k B A J,k K R K,k E G Q,k D G T,k A R B,k F F J,k K R M,k I O M,k I O O,k E E M,k D G L,k J F J,k F E O]),
  ([N J K O,P B D M,N D M Q,P D E F,N J M Q,P I L O,N K M Q,N L O R,N F J K,P F G L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K K L,k K M S,k D T I,k I O O,k I O M,k D S L,k E A M,k B G A,k I O I,k D E S,k B F O,k D Q O,k E E M,k E E Q,k B F T,k E F A,k A R Q,k J F I,k J F J,k J F K,k F E O,k F F R,k D M M,k D M R,k B Q O,k F L I,k I B K,k J L K,k J G T,k E M D,k I G A]), ([N D M S,P F G L,N F J O,N K O Q,P D J O],[k A A A,k A A B,k A A J,k K K L,k K Q L,k E F K,k D T O,k I G E,k I G D,k I T I,k J K L,k E F A]),
  ([P F G L,P M Q R,P E F J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k K R G,k K R O,k B G A,k D S K,k E A L,k E F K,k B M S,k A M O,k B J K,k F Q M,k E K O,k D F J,k D D Q,k B R Q,k B F T,k F R O,k F R S,k F O M,k F F A,k F F B,k G J K,k K R J,k I Q L,k I O I,k B A J,k A D M,k K R K,k B G J,k E G Q,k A T J,k F D T,k G L J,k F E A,k J J Q,k F D G,k F D K,k I A Q,k K R Q,k A M R,k I D G,k K M Q,k E E G,k E I I,k E K A,k K R R,k G J S,k G S S,k D M M,k B R A,k G T A,k E M D,k B T G,k J J S,k J J T,k J L M,k I T O,k E B O]), ([P F J M,P J K O,P E F J,P D E F,P F G K,P M O R,P A E F,P D M S,N I J M,P B E F],[k A A L,k K Q L,k F F G,k G G F,k G L J,k E G O,k E O L,k E M D,k G M O,k G E J]),
  ([P J K O,P D M S,N J M Q,P E F J,P D E F,P F G K,P M O R,P A E F,N E F I,N I J M,P B E F],[k A A A,k A A B,k A A G,k A A J,k A A L,k K Q L,k K R T,k B G A,k B M T,k F R D,k B F T,k B K J,k D M M,k I O R,k I Q A,k E B R,k B I D,k I R I,k B I B,k D M T]), ([N E G I,P I O R,P Q R T,P D F G,N F J M,N G I Q,N I M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K Q L,k D Q G,k D Q D,k B G A,k F K K,k B F T,k J J F,k D O S,k F Q T,k F K F,k J G Q]),
  ([N F J M,P I O Q,P B E G,P D F G,N I M O,N E F I,N J M Q,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A M,k K Q L,k D M S,k I R I,k B G A,k E A L,k I R B,k A M O,k B A O,k A T T,k D M T,k B F T,k J G I,k K S B,k D M M,k G J T,k I R F,k F A R,k F B Q,k J I A,k J L L,k F B D,k D T K]), ([P I O Q,P D F I,N E F I,P M Q R,P E F J,P B E F,P D E F,P B E G,P D F G,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k E A L,k B M S,k A M O,k B Q L,k F J T,k F K D,k F R T,k J I J,k K S D,k F D T,k G L J,k J G I,k F D K,k D M T,k I B M]),
  ([P M Q R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K R G,k K R S,k B G A,k D S K,k E A L,k B M S,k A M O,k E K O,k D D Q,k A T E,k A T F,k D A J,k D E Q,k D G J,k K D I,k B F T,k G F R,k B O D,k F R S,k F F A,k D E S,k G F O,k F J T,k B D S,k D M O,k D B F,k J F J,k E K J,k K S E,k E B R,k G S R,k I O L,k A O Q,k K S A]), ([P B D M,P G L O,P F G L,P D E F,N F J K,N J Q R,N J M S,P A B D,P D O Q,P L R S,N F J O,P J K O,P M Q S],[k A A B,k A A G,k A A J,k A A L,k K M S,k E L S,k D T F,k I O I,k D T O,k A M R,k E L I,k I D G,k J K L,k K R R,k E M E,k E M D,k K A E,k J J S,k E B O,k J L M])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N B D M,N E F I,N M Q R,N G I L,P E F J,P F J M],[k A A A,k A A B,k A A O,k G L J,k K B I,k E A L,k D G L,k E G K,k J A G,k G L S,k D K D]), ([P F J M,P D E F,N M Q R,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K B I,k F F D,k F F F,k F F G,k J T T,k B G A,k E A L,k E F I,k E F K,k F F A,k E G K,k J J L,k E J O,k B K L,k B F T,k I O I,k B G B,k F J T,k B L J,k B D D,k D M M,k B D S,k K S I,k B R A,k D E Q,k D T K,k I Q L,k I S I,k E L Q,k J A D,k A M T,k E G Q,k J K D,k G S I,k E F A,k A O F,k E B G,k J K G,k E L S,k K R Q,k I D G,k K S G,k E E G,k B F B]),
  ([N G L O,P J K O,P B D M,N I M Q,N E F I,P D M Q,N I O R,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K K L,k K Q L,k B E F,k E A L,k E F J,k E F K,k A Q B,k E E M,k E K O,k F R D,k D D A,k D M K,k B K S,k F D K,k B K T,k F A T,k J A D,k E B G,k G E M,k E F A,k I S K,k E L S,k D M R,k J I E]), ([P A B D,N I O R,P E F J,N A D J,P G L O,P D J O,P B D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K R G,k K S F,k E A L,k A A F,k E L G,k D D Q,k E K D,k K S J,k E L Q,k A O A,k I O R,k I O T,k D Q E,k K D I,k G J T]),
  ([N B D J,N A B D,N G I L,N E F I,N M Q R,P E F J],[k A A A,k A A B,k A A O,k G E J,k E A L,k D A L,k G E M,k J A G,k D B T]), ([P J K O,N E F I,P E F J,N A D J,P B D M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K Q L,k K S F,k B G A,k A A F,k D D R,k A M R,k A M O,k F R D,k D O O,k B F T,k E K D,k F F A,k K S J,k A Q Q,k D M M,k I O I,k D T M,k J A I,k A T A,k J A F,k A O E,k B J E,k B I B,k A O D,k D O A,k B A G,k K S K,k K S L,k K S M,k F A T,k F B I,k E E G,k I O S]),
  ([P B D J,P K O R,P J M Q],[k A A L,k A A M,k K Q L,k A M O,k F A O,k F B K,k J K I]), ([N E F I,P B D M,P E F J,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K K L,k K Q L,k K S F,k K S O,k B G A,k E A L,k E F K,k D D R,k A M O,k B D G,k D O O,k J A A,k E F O,k B F T,k A J D,k F F A,k K S J,k A G G,k A M M,k E A I,k A Q Q,k E D B,k D M M,k A J B,k I O I,k I O L,k B B D,k D T M,k F Q R,k J A I,k A D M,k A I Q,k A O E,k K S Q,k B K R,k B J E,k A I O,k A O D,k K S M,k B M E,k D O A,k A G L,k E L S,k E B K,k B A G,k E A G,k J B K,k J K I,k B I E,k J I F,k E M J,k B T J,k D G O,k E L K,k I R M,k J M O,k D M T,k D Q E,k I G F,k I G G,k G F G,k E B G,k G J T,k G M F,k G S G,k B R S,k D J F,k I L S,k J G M,k E F A]),
  ([P A B E,P D E I,P L R S,N G I L,P J K Q,P B D M,P D M Q,N A D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K Q L,k A G M,k B G A,k D R B,k E F I,k E F K,k A A F,k A A Q,k B F T,k G F J,k E K D,k E L S,k D I I,k E L Q,k E A G,k J K G,k E M J,k F R J,k F G I,k I G F,k J K S,k J G M,k E B G,k D I K,k G S Q]), ([P B D M,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K K L,k K R G,k K S F,k K S R,k D S K,k E F K,k A M O,k D D Q,k G F O,k A I T,k F E O,k F F A,k D A J,k E G K,k I O I,k J A D,k A O E,k B J Q,k E F A,k A O D,k K S S,k B R Q,k G J S,k F A O,k F B K,k J K G]),
  ([N M Q S,N B E I,P L R S,P D E F,P E F I,P J M Q,P A B E,N G I L,P D E J,P F G K,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K Q L,k A I T,k B G A,k E F I,k E F K,k A A F,k A M O,k B B E,k E A G,k B F T,k J K G,k E B E,k E K D,k F R J,k D I I,k F I A,k I R L,k F E S,k F Q K,k J K S,k F G I,k D I M,k E E B,k D S T,k D S Q,k E M T,k F R O,k F E R,k I J L,k J G T,k D I K]), ([N J M O,N Q S T,N K Q S,N F I K,N L O R,N E J M,P E I K,N F J M,P F G L],[k I J K,k I O T,k D S R,k E E Q,k J M A]),
  ([P E F I,N F J M,N M Q R,P D E J,N G I L,N A D J,N E F G,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k D T M,k B G A,k D R B,k D S K,k E F I,k A A F,k D D Q,k A M O,k E A E,k B J Q,k B F T,k G F O,k G J S,k E K D,k A I T,k F R G,k D A I,k D A J,k B R Q,k J A D,k G F J,k E F A,k D I I,k K T A,k F I O,k F Q O,k F S A,k E I D,k J K D,k F E Q,k D S S,k F G M,k K T B,k B J M,k F R L,k F R D,k E K B,k D S R,k F G K]), ([P F I L,N Q S T,P I L O,N F J M],[k A A G,k A A J,k A A L,k A A M,k A A O,k I Q B,k A A F,k A M O,k I S K,k E K D,k E K K,k F R L]),
  ([P J M O,P D F I,N B D J,P D E J,N E I K,P L R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q L,k E F K,k A A F,k A M O,k B J M,k E K D,k F R D,k F R L,k D R G,k J K L,k J Q Q]), ([P M Q S,N L O R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K K L,k K R G,k K S F,k K S T,k B G A,k E A L,k A M O,k F Q O,k D D Q,k G L I,k B F T,k B L K,k E I D,k A J D,k F F A,k K S J,k B L J,k A J B,k D B L,k I O I,k D T M,k I O K,k A D M,k E B G,k K T D,k F S A,k D J T,k D O S,k E B A,k D M M,k K T E,k G F L,k G J T,k G L Q,k A Q M,k B T G,k D G L,k K D I,k B S G,k A Q L,k F L M,k G F G,k J A D,k A B R,k B S A,k B S Q,k E F A,k E O K,k G L M,k K T F,k G M L,k I Q A,k E E Q,k D R G,k J M A])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N J M O,N M Q S,P E F J,N A D J,P I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k K K L,k K Q L,k D A D,k K R G,k K S F,k K S T,k E A L,k E J O,k D O Q,k D D Q,k J A A,k A G I,k B D D,k A J D,k K S J,k E D B,k I Q O,k I O R,k I Q B,k J B K,k K T D,k A Q O,k D G L,k D M R,k I L T,k G F G,k B J E,k D O A,k B A G,k J I E,k J I F,k E F A,k D Q E,k I L S,k G J T,k B R S]), ([N L O R,N A D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k K R G,k K S F,k K S T,k K T G,k B G A,k E A L,k E F K,k A A F,k B M I,k A M O,k A Q D,k D D Q,k J A A,k G L I,k B F T,k G F R,k E K D,k E G E,k A J D,k F F A,k K S J,k E D B,k F Q K,k I S B,k I O I,k B B D,k J B K,k B E S,k E B G,k K T D,k D B F,k K T I,k D G O,k F R O,k G F G,k E E B,k E I B,k I R L,k I O K,k J K G,k D O S,k E F A,k G J T,k I L S,k B R S]),
  ([N A D J,P E F J],[k A A A,k A A B,k A A L,k A A M,k A A O,k K Q L,k K S F,k K T J,k E F I,k J K D,k J K S,k B J R,k F Q O,k F R J,k E A G]), ([N E F I,N F J M,P A D J,N J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K M S,k K Q L,k D T M,k B G A,k E A L,k E F I,k D D R,k A M O,k B A O,k E Q T,k G I G,k B M S,k B F T,k I O J,k I O I,k J K Q,k E R L,k E T M,k D M M,k E B G,k I O R,k I R F,k J F J,k K R K,k E B R,k E K J,k D E Q,k I R I,k A I R,k K S D,k D M T,k D I D,k J G I,k J G Q,k E R S,k F G A,k J L L,k E B A]),
  ([N F J M,N B D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K T K,k B G A,k D K S,k D S K,k E A L,k E F I,k A A F,k A M O,k B A O,k E K O,k E Q R,k E Q T,k G G M,k B F T,k G K A,k I O J,k E K D,k I O I,k J K Q,k E R K,k B D S,k E B G,k I O R,k D I S,k E B R,k I O S,k E E G,k E R B,k D T I,k J K I,k E R O,k D T M,k I R I,k J F J,k K R K,k K T L,k E S K,k E A B,k B S E,k D E Q,k G J S,k G O T,k A B K,k D G J,k F E M,k D D T,k I J A,k I J F,k E M S,k E Q E,k K Q S,k A I A,k D J G,k D I L,k G E F,k I B A]), ([N F G L,P E F I,P E J M,P E F J,N J M Q,N B E F,N B F G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K T K,k D G J,k A I D,k B S E,k B G A,k D K S,k E A L,k E F I,k A T E,k A T F,k A A F,k E K O,k D E Q,k E Q T,k G G M,k A B K,k B F T,k F E M,k F S O,k A I G,k D E S,k E K D,k G O T,k J K Q,k B D S,k D D T,k E G K,k D J M,k D L B,k D I S,k B M Q,k E S K,k K Q S,k E S J,k G S R,k G S S,k E B R,k E E G,k I B M,k E R B,k D J G,k I J A,k E M S,k E Q E,k A I A,k G E F,k D I L,k I B A]),
  ([P E F G,N E M Q,N J M Q,N L O R,P F G L,N E M O],[k A A A,k A A B,k A A G,k A A J,k I J S,k E A L,k E F I,k E E M,k F S O,k I L R,k J F J,k I G T,k E B G]), ([P M Q R,P F G L,N J M Q,P E F I,P E F J,N B E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K Q L,k K R S,k B G A,k D S K,k E F I,k B M S,k E K O,k E Q T,k G G M,k G I E,k J K Q,k E T E,k E T F,k E G B,k K T Q,k I J T,k D D Q,k B A J,k F E O,k F F A,k D G T,k I O I,k K R L,k E B G,k I O M,k J F J,k E E M]),
  ([N M Q R,P F J M,P E F J],[k A A A,k A A B,k A A G,k A A I,k K B I,k K S J,k E A L,k E G K,k D D Q,k F S O]), ([N J K O,N E F I,P F J M,P E F J,P D E F,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k K B I,k K T K,k K T S,k E A M,k E F I,k F F A,k E K O,k E Q R,k E Q T,k G G M,k I O I,k I O M,k J K Q,k E S K,k E E M,k D K M,k E B G,k A I L,k J F J,k K R Q,k G L S]),
  ([P I J M,P D E F,P E F J,P F J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k K T K,k F F D,k K S J,k D S K,k E A L,k E F K,k G G M,k E J O,k B M S,k F E O,k F J T,k B D D,k E S J,k D E Q,k I Q L,k G S I,k K T T,k E G Q,k A M R,k E R B,k E R T,k E S B,k J K L,k I T I,k E F A]), ([P F G L,P D E F,P F J M,P F G K,P E F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q L,k K B I,k E O S,k G R B,k K S J,k K T K,k L A A,k E F I,k B J K,k F F A,k B M S,k A E E,k A E G,k E Q T,k F F B,k I O I,k A D I,k E S J,k J K Q,k B A J,k G S I,k E B G,k J F J,k E E M,k I O M,k A M R,k E R B,k K R L,k K R R,k A E L,k D G T,k K R T]),
  ([N E F G,N B D J,P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K M S,k K Q L,k K T K,k K T M,k B G A,k E A L,k D D Q,k G G M,k K T S,k B F T,k G K A,k F F A,k F F G,k L A A,k B M S,k I O I,k J G I,k E S J,k B D S,k D I S,k L A B,k A Q F,k D E Q,k D G J,k A Q E,k G S R,k E M L,k D Q E,k B R S,k G J T]), ([N B D J,P E F J],[k A A A,k A A B,k A A G,k K T M,k L A D,k E A L,k A R D,k K B I,k K T S,k A Q B,k F D R,k G K A,k A R B,k K T R,k K T O]),
  ([P E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k K T K,k L A E,k E A L,k E F I,k A A F,k A M O,k E K O,k A E E,k E Q R,k E Q T,k G G E,k G G M,k E L G,k G L I,k E K D,k J K Q,k A A Q,k B Q M,k B Q O,k B Q S,k B R A,k B R B,k E R K,k F E M,k F F A,k F J T,k B R Q,k I O I,k E G I,k E B G,k E O L,k E S J,k G M O,k G S R,k D T I,k D T J,k E B R,k E S G,k K S Q,k B L T,k E G K,k J F J,k E R G,k E O M,k E S K,k E E M,k E K J,k I S T,k G O F,k K R Q,k G S E,k D T K,k D A J,k D M L,k B R S,k J L L,k B E O,k K S E,k E R S,k G E E,k J G F,k J G I,k G O E,k D S E,k I E D]), ([P B D J,P K O R,P D F I,P D F J,P D F G,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k L A F,k K S Q,k D R B,k D S K,k E A L,k A G E,k A M O,k F A R,k G L I,k B Q L,k D O D,k A Q J,k A S S,k F J T,k F D D,k F K O,k E G K,k G S F,k F D K,k E B R,k I B O,k I B M,k E D J,k D M T,k J L L,k J G I,k F B Q])
]
private def rs21 : List (List Lit × List Cid) := [
  ([N D M Q,N B F I,P D F J,P D F I,P Q R T,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A M,k K Q L,k L A F,k E A L,k A A F,k D O D,k F J T,k E K D,k B A O,k F M F,k I B O,k A O M,k E F R,k G S R,k J L L,k E B R,k F M S,k I B M,k J G I,k D J G]), ([N G I O,N I O R,P B E F,N A D M,N E G L,N B D J],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k D Q E,k D R B,k E A L,k E B R,k G G M,k G J T,k B R S,k G F J,k G G J,k D I L,k I K L]),
  ([P G I O,N A F J,P E G J,N E I L,N F K O,N B F K,N G I L,N E F K],[k A A G,k A A J,k A A O,k I I M,k I R T,k D I D,k D R O,k G F S,k G M J,k B S A]), ([N J K O,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K M S,k K Q L,k L A F,k D K T,k D R D,k D S L,k E A M,k E F O,k E F Q,k A T E,k A T F,k A M I,k B J M,k E K O,k D E Q,k D O D,k A Q J,k A S S,k D E S,k D O G,k E Q I,k F J T,k G Q B,k A T O,k A Q M,k D G L,k D M O,k F K O,k A K M,k B A M,k K B I,k F M F,k A Q E,k A Q L,k D Q J,k F O J,k E G K,k E G L,k J F J,k E K J,k L A G,k G K A,k B S E,k A A R,k E O D,k A I F,k L A I,k E L R,k E S K,k G L K,k G G L,k G G R,k L A K,k L A J,k J G I,k J G Q,k F M S,k F K F,k B O L,k J L L,k E K K,k E B A,k B L Q,k F L M]),
  ([N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L A L,k B G A,k D R B,k D S K,k E A L,k A T E,k A A F,k A M O,k D E Q,k D O D,k B F T,k A Q J,k D E S,k E K D,k F J T,k G Q B,k B A O,k B A R,k I S O,k A Q M,k D G L,k B D D,k G T B,k F M Q,k B A A,k E I I,k A Q E,k E G I,k F M A,k F K G,k E S J,k F D G,k D O S,k A G I,k G J T,k L A J,k B R S,k I I R,k G G J]), ([N A B E,N E G L,N E F K,N A D M,N K M S,N B F J,P D F G,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K L,k K Q L,k L A M,k B R S,k D O K,k B G A,k D J K,k D K S,k D S K,k E A L,k E F I,k A K D,k F K L,k A M I,k E K O,k B F T,k B A L,k G G R,k A I F,k A S S,k F J T,k G K B,k G Q B,k J K Q,k E J G,k A K M,k K B I,k F K O,k D O S,k D Q O,k L A I,k E G K,k D K I,k D Q J,k F K G,k F L A,k F D K,k A G T,k E I I,k E I Q,k G L O,k F M I,k F K I,k D R Q,k I J D,k D A O,k F O J,k G E Q,k L A K,k G G L]),
  ([N E G L,N A D M,P B E F,P G I O,N E F K,N K M S,N B F J,P D F G],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K Q L,k L A M,k L A O,k E F I,k E Q J,k A A F,k G G M,k G G J,k J K Q,k E K D,k K J S,k D Q O,k B D D,k F L A,k I I R,k E I Q,k D I D,k F K I]), ([P A B E,N L O R,P E G L,P B E F,N A D M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L A F,k G G J,k B G A,k A A F,k D O D,k E G B,k E K D,k G G R,k B D D,k I I S,k E E M,k I K M,k I S Q,k D I R,k G G B]),
  ([P E G I,P D Q R,N A B E,N B D J,P E G L,P D F J,P D F K,P G I O,N E F K],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K L,k K Q L,k L A F,k I I M,k B G A,k E A L,k E F K,k A A F,k E K O,k D O D,k I I J,k F O J,k B F T,k E K D,k F O B,k E F O,k B D D,k F M I,k I Q L,k E I I,k E G Q,k I Q M,k F M T,k D B Q,k J K L,k G E M,k G E O,k E F A,k E M I,k I M Q,k G M T]), ([P D F G,P B E F,P G I O,N B D J,P M Q R,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K Q L,k L A F,k D S K,k E A L,k E F I,k A K D,k G S R,k A M I,k B J K,k F Q L,k D O D,k A S S,k G Q B,k A O O,k E S J,k F D G,k A K M,k I Q D,k F K Q,k F M F,k A O S,k G L R,k G L K,k J K Q,k L A Q,k E D M,k L A R,k L A S,k A R Q,k B R R,k F K I,k G K Q,k E I Q,k F M M]),
  ([N A D M,P L O Q,P M Q R,P B E G,P E G L,P A B D],[k A A A,k A A B,k A A L,k A A M,k A A O,k K Q L,k L A F,k B G A,k E F I,k A M O,k D O D,k I S S,k A M M,k B A O,k G K T,k G G I,k B A M,k G K L,k G G L,k F S G,k I D J,k E G B,k E L R,k I S Q,k G L R,k B S I]), ([N E G I,N A B E,P E G L,P M Q R,N B D J,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k B R R,k A R Q,k B G A,k E F I,k B M S,k A M O,k E K O,k D F J,k G K G,k A M M,k F O M,k I Q O,k E I Q,k L B A,k E S K,k I D I,k I D J,k E G B,k G K L,k J K Q,k E L M]),
  ([N D F J,P E G I,N A B G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k B G A,k E A L,k E F I,k A A F,k G Q Q,k D F A,k D D S,k G J O,k E K D,k B A M,k B S K,k B D D,k I Q O,k E I Q,k I S Q,k I S S,k E G B,k I G O,k J K Q,k F F L]), ([N A B E,P E G L,N B D J,P G I O,P M Q R,P B E F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L B B,k E A L,k B M S,k D F J,k I I J,k G J T,k F Q L,k F O M,k A B M,k I Q D,k I Q L,k L B D,k E G Q,k A L A,k I B R,k A O T,k E L R,k A O S,k G L K,k L A S]),
  ([P E G I,P A B E,P B E F,P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K M S,k K Q L,k L A F,k B G A,k E A L,k B M S,k E K O,k D F J,k I I J,k B F T,k F Q L,k F O M,k I Q D,k I I R,k I Q L,k E M M,k E M Q,k G G J,k E G Q,k I I M,k E S K,k B B L,k J D J,k I B R,k B B K,k E F O,k G J O,k E M R,k I D G,k D J T,k E I I,k I J M]), ([N D F J,P A B E,P D E J,P L O Q],[k A A A,k A A B,k A A L,k A A M,k A A O,k K M S,k K Q L,k B G A,k E F I,k G Q Q,k D F A,k I S S,k B A M,k I S Q,k D F F,k E G B,k J K Q,k E Q M,k F I D,k G E S,k D I M])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P E G L,P B E F,P M Q R,P G I O,N B D J,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K K L,k K M S,k K Q L,k L A F,k L B E,k D S K,k E A L,k E F I,k A A F,k B M S,k E K O,k D F J,k D O D,k L B F,k A S S,k G K A,k I Q F,k F O M,k A R Q,k D E B,k A F L,k E M O,k I Q L,k I Q O,k A J K,k E G Q,k E I Q,k I S D,k D F Q,k A J J,k L B G,k E Q K,k F M F,k J K Q,k D O L,k L A R,k E S K,k I B F,k I D A,k D I R,k G G A]), ([P A B E,N G I L,N D F G,N A D F,P B E F,P M Q R,P G I O],[k G E D,k L B F,k D I D]),
  ([P A D M,P D J O,P Q R T,P A B D,P D F J,P E I O,P B E I,P M Q R,P M O R],[k A A A,k A A B,k A A J,k A A M,k K Q L,k L A F,k A B E,k E S L,k D R B,k E S J,k D O D,k E O L,k G M G,k F M F,k I B O,k G M Q,k E F R,k E G Q,k J L L,k I B R,k E M D,k D O I,k I G E]), ([P B D M,N A D M,P A B D],[k A B F,k A B G]),
  ([P D F J,P B E F,P M O R,N B D J,P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L A M,k L A T,k B G A,k E A L,k E F I,k B M T,k A L A,k F Q L,k I R T,k D O D,k A K F,k B R A,k B F T,k B D D,k I Q D,k D R O,k E J G,k E Q K,k F M F,k L B I,k I Q L,k J K Q,k E G Q,k D Q O,k E G B,k I S D,k I S E,k I Q Q,k E I Q,k A R T,k I Q O,k A R O,k L B J,k B R S,k B S A,k B S D,k G J T,k G M E,k G M K,k D A O,k D O S,k L B K,k I Q M,k L B L,k E I I,k G L O,k G L R,k G M A,k F M I,k D Q J,k D R Q,k G E Q,k F O J,k G G L,k G M J]), ([N A B E,N E G L,N D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k K Q L,k L A M,k B R S,k D R B,k D S K,k E F I,k A A F,k G J L,k G J M,k A S S,k E K D,k D Q J,k B S A,k B D D,k G B Q,k A R O,k J K Q,k I Q O,k D Q O,k E I Q,k I S E]),
  ([P B E F,N B D J,P G I O,P M O R,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K M S,k K Q L,k L A T,k L B M,k E A L,k B M T,k I R T,k D F J,k A F M,k B R A,k D E O,k D F D,k B D D,k E J G,k L B I,k I Q L,k D E D,k L B O,k E G Q,k G Q A,k I S D,k D F Q,k A J J,k L B G,k E I Q,k I Q O,k D I D,k L B J,k G J L,k D Q J,k D Q L,k F Q B,k I S A,k J D G,k E F R,k E Q Q,k J L L]), ([P G J K,N K M S,P F J O,P E F M,P Q R T,P A B G],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K Q L,k L A F,k D S K,k E A L,k A A F,k E O I,k D D S,k A S S,k E K D,k I S A,k B D D,k E F R,k I Q L,k J L L,k E G Q,k F F Q,k I S D,k J D G,k D K K]),
  ([N F M S,P B G J,P A B G,N D M Q,N B E J,P G I O,P E G I,P F J O,P K O R],[k A A B,k A A I,k A A J,k A A L,k A A M,k K Q L,k L A F,k D I M,k E O I,k F R D,k J D G,k J D J,k D D S,k I I B,k B F A,k D I Q,k I I M,k B A M,k E D T,k E O T,k I B E,k G E R]), ([N K M S,N D F J,P E F M,N B E J,P G I O,P E G I,P F J O,P K O R,P M Q R,P A B G],[k A A B,k A A G,k A A I,k A A J,k A A O,k K K L,k K M S,k L A F,k D I M,k I R T,k E K O,k D F J,k D D S,k E J G,k L B R,k D K I,k G E T,k A D S,k E S K,k L B S,k E Q A,k E Q Q,k G E R,k J L L,k I B B,k E D J]),
  ([P K M S,P A B G,P E F M,P E J K],[k A A A,k A A B,k A A G,k A A I,k A A M,k L A F,k D S K,k F I D,k D D S,k D O D,k A S S,k J D A,k G B Q,k E Q A,k D K I,k G E R]), ([N L O Q,P F J L,P M Q R,P G I O,P E F M,N B E J,P F J O,N B E G,N B G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k B G A,k D I M,k A F J,k B M S,k E I Q,k E J M,k E K I,k E K J,k D F J,k A R E,k D D S,k B F T,k G A E,k L B Q,k B A M,k A J F,k D J T,k I Q O,k F J M,k I Q M,k B S K,k D I D,k E I I,k L D A,k I L Q,k L B R,k E F O,k D K I,k L B T,k G F D,k A L A,k G T D,k F O J,k E S J,k D I A,k G G O]),
  ([N B E F,P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K Q L,k L A F,k B G A,k E A L,k E F I,k D I B,k A G S,k D D S,k D G Q,k D G R,k D G S,k G J Q,k I G K,k B A M,k A G Q,k L D B,k I S Q,k I S S,k E G B,k D G T,k J K Q,k F F L]), ([N I J M,P G I O],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k A A F,k A M O,k D O D,k E K D,k B A O,k I S R,k K B I,k E G I,k E G K,k L D D,k L B Q,k A G I,k E L G,k F D G,k B R A,k G S R]),
  ([P M Q R,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K M S,k L D D,k L D E,k E A L,k B M S,k F J T,k L B Q,k B R A,k E L G]), ([P L O Q,N K M S,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K K L,k K M S,k K Q L,k L A F,k L A M,k L D E,k L D F,k B G A,k D S K,k E F I,k E F K,k I R T,k D O D,k I S E,k B G B,k J A A,k J A D,k A S S,k I S G,k J K O,k J K Q,k I S M,k B E F,k J G B,k E F A,k E D S,k E J I,k D Q O,k E G B,k B L J,k J K G,k G B S,k I S Q,k E F R,k A S A,k D F A,k I G M,k I B O,k D A R,k E S M,k G G Q])
]
private def rs23 : List (List Lit × List Cid) := [
  ([N E G I,N G I L,P L R S,P J K Q,N G I R],[k A A A,k A A B,k A A G,k A A O,k K M S,k L A F,k D I D,k D Q B,k D O R,k B G A,k D O D,k A S T,k B F T,k I S A,k D O S,k D Q J,k I R Q,k G J L,k J G T,k F M K]), ([P D F J,N G I L,P I J M,N I O Q,P L R S,P F J O,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k L A F,k E A L,k E F K,k A A F,k D O D,k F J T,k E K D,k F M D,k I B O,k B R A,k B D D,k J K G,k I Q L,k E L S,k E G Q,k G L S,k F M T,k D K D,k J I G]),
  ([N G I L,P G I O],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K L,k K M S,k L A F,k L A M,k L D E,k L D F,k D M D,k E A L,k I R T,k B G B,k J A A,k J A D,k J G B,k E F A,k B L J,k E F R,k L D I,k I I J,k L D J,k A K L,k G J O,k D E S,k D K D,k J A G]), ([P G I O],[k A A A,k A A B,k A A G,k A A J,k A A O,k L D E,k L D K,k B G A,k A A F,k B G B,k B F T,k E K D,k B D T,k B D D,k G B G,k I Q O,k L D G,k E I Q]),
  ([N D F J,N I L O,N I L R],[k A A A,k A A B,k A A G,k A A J,k A A O,k K M S,k K Q L,k L D L,k B G A,k D L M,k E A L,k E F I,k E I Q,k D F A,k G Q B,k I S S,k I S Q,k A F M,k E G B,k D F M,k J K Q,k K Q G]), ([P G I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K Q L,k L A F,k L D L,k B G A,k E F I,k I O I,k I R R,k B E E,k B E I,k K K M,k E E M,k G B K,k L D M,k F M F,k J K Q,k B I O,k E G B,k D Q E,k F M M,k I G M]),
  ([P I J M,P G L O,P D F J,P M Q T,P B G I,P E G I],[k A A A,k A A B,k A A I,k A A J,k L A F,k L D L,k E A L,k B D O,k F F R,k G L S,k E D T,k B Q O,k D E D,k E L T,k I I K,k I B R]), ([P D M Q,P G L O,N F K O,N I O R,P B E F,P M Q R,P M Q S,P Q S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k L A F,k L A M,k L D L,k E S M,k F D M,k E A L,k B M S,k D D A,k G L I,k F Q L,k G F E,k L A J,k I Q E,k I I O,k G G O]),
  ([N I L R,P D F J],[k A A A,k A A B,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k L A F,k L D L,k L D O,k D R B,k E A L,k E F I,k E F J,k E F K,k A L A,k E J D,k E K O,k D O D,k E B R,k B E Q,k D K D,k D Q B,k E B O,k A Q J,k B D O,k B A O,k E Q K,k F M D,k F M F,k B E O,k G J Q,k D M R,k E D T,k K B I,k J K G,k J L A,k J K Q,k J K R,k J L J,k B I O,k E B G,k E B K,k F M S,k I S K,k E E M,k L D Q,k E G K,k J G G,k E K K,k J K L,k F M I,k E F O,k F O J,k L D R,k I B L,k I B R,k G E I,k I I K,k D B A]), ([P E G I,N D M Q,N A D F,N E I O,N E G L,N J M S,N B D J],[k A A A,k A A B,k A A I,k A A J,k K Q L,k L A F,k D R B,k E A L,k D E D,k D R O,k A Q J,k G J T,k F F R,k B R S,k J G I,k D I L,k D M T,k G E G,k I B M]),
  ([N D M Q,P D F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K M S,k K Q L,k L A F,k L A M,k L D L,k L D O,k L D S,k D R B,k E A L,k E F I,k A A F,k D D S,k D O D,k E B R,k B D O,k E K D,k B A O,k E Q K,k F M F,k I B O,k E D T,k A O M,k A D E,k J K Q,k E F R,k I B R,k B I Q,k I I L,k J F I,k B T B,k E E M,k E K J,k I B A,k G S T,k I I K,k J L L,k B R A,k F M S,k E L G,k L D T,k D I D,k D Q E,k G E D,k J G E,k J G I,k B S A,k I F S,k G L L,k E M D]), ([N E G I,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k K Q L,k L A F,k L A M,k L D L,k L D O,k L E A,k B G A,k D R B,k E F I,k D O D,k D I E,k D Q E,k A R Q,k B F T,k B A O,k E Q K,k F M F,k J G E,k A R O,k D O S,k J G Q,k J K Q,k J B L,k I R Q,k F K F,k D Q O,k J I A,k B R A,k G E D,k I S E,k F M K,k E L S,k B S A,k E K J,k E F R,k G L L,k J L L,k J G I,k F M S]),
  ([N E G L,P I O R,P D F J],[k A A A,k A A B,k A A I,k A A J,k A A M,k K Q L,k L A F,k L D S,k L E B,k D R B,k E A L,k E F I,k D E D,k J G E,k D O D,k A R J,k F F R,k F F S,k B A O,k B B B,k F M F,k F G F,k J G I,k B G Q,k K B I,k B B A,k J K Q,k F M S,k F O B,k E G L,k B I Q,k B A Q,k B O L,k J F J,k B B S,k E K J,k E K K,k J L L,k B L Q,k E D J,k F M K]), ([P I O R,P D F J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K Q L,k L A F,k L D L,k L D S,k L E B,k L E D,k E A L,k E F I,k D O D,k B D Q,k I R O,k F M F,k J G J,k J G L,k J K Q,k B K Q,k B I Q,k G A I,k B G Q,k F O B,k B A R,k I I K,k E F O,k E E M,k E E Q,k J F I,k B A T,k F M K,k F O G,k J M A]),
  ([P I J M,P J L R,P D M Q,P B G I,P A G I],[k A A A,k A A B,k A A G,k A A J,k A A O,k K K L,k K M S,k L A M,k E A L,k E K O,k B D M,k F J T,k G G S,k G J O,k G L S,k I R S,k B R A,k E S K,k L D S,k E L S,k J A D,k J I E,k E F A]), ([P D F J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K L,k K Q L,k L A F,k L D L,k L D S,k L E A,k L E E,k D R B,k E A L,k A M O,k E K O,k D O D,k E B R,k B I L,k B I M,k B J F,k D D A,k D K E,k A Q J,k B D O,k I R O,k J E T,k B A O,k G J Q,k D O A,k E D T,k B G L,k K B I,k B A I,k L E F,k E G K,k J F J,k A O T,k E S K,k F D K,k E E M,k A O S,k A G I,k G E M,k L A J,k E M I,k I I K,k L A R,k B B J,k F M T,k F O B,k G E O,k E K K,k G M T,k F O G,k I M Q,k J G K,k E F A])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N A D F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M S,k L D L,k L D O,k L E G,k B G A,k D S K,k E A L,k A D O,k B T K,k B T L,k K K F,k B D L,k G F B,k G J O,k G Q B,k A T R,k K J S,k D B R,k B S K,k A D K,k D I F,k I S K,k G E T,k B T R,k E K J,k D K I,k F Q B,k I I E,k L B R]), ([N K M S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K M S,k K Q L,k L A F,k L D L,k L D O,k L E G,k L E I,k B G A,k D S K,k E A L,k E F I,k D F J,k D D S,k D O D,k D F A,k D F D,k K K F,k B D L,k B F T,k E Q I,k G J O,k J K Q,k A T R,k B A A,k A F M,k A I L,k B S K,k D J T,k D K A,k D K E,k D F O,k D K M,k B E B,k I R Q,k I S K,k J B T,k J G Q,k E E G,k J I A,k E K J,k E Q Q,k I S O,k J L L,k E F R,k E R F,k F Q E,k D K I,k D Q J,k G F I,k D I D,k F G A,k I I D,k D E D,k E Q A,k I J B,k G E R,k F I I]),
  ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K M S,k K Q L,k L A F,k L D L,k L D O,k L E G,k L E J,k B G A,k D S K,k E A L,k A A F,k D O D,k D F A,k K K F,k E Q T,k B F T,k A S S,k G J O,k E K D,k A T R,k G B Q,k A I L,k B S K,k D J T,k D K A,k B D D,k D Q J,k B E B,k G D G,k G F I,k E E G,k D K M,k D I D,k I S O,k G Q A,k D E D,k I I S,k I J B,k L D A])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.leaf rs9) (.node (.leaf rs10) (.leaf rs11))))) (.node (.node (.node (.leaf rs12) (.node (.leaf rs13) (.leaf rs14))) (.node (.leaf rs15) (.node (.leaf rs16) (.leaf rs17)))) (.node (.node (.leaf rs18) (.node (.leaf rs19) (.leaf rs20))) (.node (.node (.leaf rs21) (.leaf rs22)) (.node (.leaf rs23) (.leaf rs24)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p6.1⟩
  have he7 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p6.2⟩
  have he8 : EvalCl fn [N D J K,N I K M] := by by_contra hne; exact p7 ⟨(by cases hv : fn 2 7 8 <;> first | rfl | exact absurd ⟨N D J K, by simp, hv⟩ hne), (by cases hv : fn 6 8 10 <;> first | rfl | exact absurd ⟨N I K M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [N D J K] := ⟨N D J K, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 2 7 8 <;> first | rfl | exact absurd hv p8⟩
  have he10 : EvalCl fn [N J K M] := ⟨N J K M, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 7 8 10 <;> first | rfl | exact absurd hv p9⟩
  have he11 : EvalCl fn [P F M Q] := ⟨P F M Q, List.Mem.head _, p10⟩
  have hinit : ∀ cl ∈ initClauses, EvalCl fn cl := by
    intro cl hcl; simp only [initClauses, List.mem_cons, List.not_mem_nil, or_false] at hcl
    rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  exact checkProof_sound (mono_of_packet hp) hnc hinit cert_ok

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1.main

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,false)],[(1196,false)]]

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
  (cond (Nat.blt j 22) (cond (Nat.blt j 11) (cond (Nat.blt j 5) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1003bc2a40261d881004f002ea54810039402a1d5c10038c02a1d5410038402a1d4c1001fc0261d581001f40261d5010000001fc100dcb4604012800fca4504012600fca4304012400fca4104012200eca4504012000dca450400fe00dca430400fc00dca410400fa00cba470400f800ca8460400f600ca8440400f400ca8410400f200ca7440400f000ca74104007e00a874704007c00a874504007a00a8743040600261d1010039803295041003a802995041003a0025950c10039802595041003900219514100388021950c10038002195041002f801d950410019802a1cd410019002a1ccc100000007c100987340400af00ca4330400b300654370400b100654350400af00654330404c032a084101400da725040480329c94101000ca7210403802e9c8c100c00ba7210402802a5c9c1001a00321c8c10019802e1c8c100190500a87250400850018400002bc100a872304010029d88410021406c000003c1008762404060021d8841016008752604050021d4901012008752104006100ca4250407c032908c100c008742404028021d084101f006542504074019508c10040087324040000009f04021cc84101000ca41504038032904c1012006541504034014c850100b005321004024010c8501007004321204000000bf04032900c10000001bc10032102040000005f04000013c1 0x10021ba00898780261d920100594372e4e01009c436ea4e0100584372d8e01009b42ea58e01007f06d8261d8e01006d0261d4e01004a026194e01006c0261d0e010049026190e01007c86b0261d8601006a8261d4601003f82619460100698261d0601003e82619060100688261cc601003d82618c601008c42e4c8601008bc2e0c8601008b4260c8601008ac2dcc8601008a425cc86010089c2d8c860100894258c86010088c2d4c860100884254c8601007fc1d4c8601007f4194c8601007ec290c8601007e4250c8601007dc210c8601007d41d0c8601007cc190c8601007c4150c8601006884f0261d8201002c026194201002b82618c201004d8261c4201002a8261842010079424c842010078c1cc842010078418c84201006fc14c84201006f410c84201002bc03f72d01002b403b72d01002ac03b72c81002a40372e481006d4036ea481006cc032ea4010028c0372e18101700da98504054032a614101600ca97104013400ea87504013200ea87104013000da87504012e00da87104012c00ca87504012a00ca87304012800ca87104012600ba8710400e412400a9872040083e000e112100a987004006600dcb6204017200ba96604017000ba9620403c02e6180100d00a9860040340365d90100b00b97640402402e5d801003d40321d801003cc02a1d801003c42ac0261d901) (cond (Nat.blt j 3) 0x100dcccd3aa1c864100dc4ccb6a1c864100dbccc32a1c864100dfbf290864100df3b290864100deb72908641002ab2e90864100c9aa1d08641006a7b69d824100dcbfb29024100dc3f729024100dbbb7290241001fbf2e90241001f3b2e90241003a32e61024100db2a195024100da83c9d950c24100bc7b69c824100bbff29c824100bb7b29c824100baf729c824100ba41b32e9c824100c9cba36a1c824100c94b9b2a1c824100cd3f290824100ccbb290824100cc372908241001832e90824100cb3290c824100cabb290424100ca3290c4241018cba21090402b0ca821090402f12b2a872109040472d08424100bfb29084241007cc3fb72e01007c43f72e601007bc3b72e60100bec3faea60100be43f6ea60100bdc3b6ea6010021f700bd0798372ea601007903b72e201007883f72da01007803b72da01006f8372e5a01006f0372e1a01006e8372dda01006a43f65da010069c3b65da01006943b25da010068c3725da01006843ee5da01005fc3ae5da01005f436e5da01009a43f61da010099c3b61da01009943b21da010098c3721da01009843ae1da01008fc36e1da01008f47dc3a61da01008ec7d43661da01008e47cc3261da01008dc7c42e61da01005d83f72d601005d03b72d601005c8372e5601009f836ea5601005b8372e1601009e82ea59601008a478c261d9601 (cond (Nat.blt j 4) 0x1012f329950e41012eae5950e41012e2a5950e41012db21950e41012d2a1950e41012c88eb5d950e41012c08e31d950e41012b88da9d950e41010d7fb69ca41010cffb29ca41010c7b729ca41010bffae9ca41010b7b6e9ca41011affb61ca41011a7fb21ca410119ff721ca4101197b721ca410118fb6e1ca410118508bfaa1ca41010fd083f6a1ca41010f4ffbb6a1ca41010ecff3f2a1ca41010e4febb2a1ca41010dcfe372a1ca41010d4fd85e32ea1ca4100fcbb7298a410118bfb290a4101183f7290a41010fbb7290a41005bbf2e90a41005b3b2e90a41006e32e610a41005a32e9d0a4100f936a1d0a4100f8b2a1d0a4100780f82a1d50a41010d369950a41010cb29950a41010c2a5950a41010bb21950a41010b2a1950a41010a86ca9d950a41005fbb660ca41006832e60ca41004c32e9cca4100eb36a1cca4100eab2a1cca41006cff9d8ca41004a32e94ca410068b1d94ca41006829d94ca4100fc3f290ca4100fbbb290ca4100fb37290ca41003f32e90ca4100de2a1d0ca41005df1d90ca41005d69d90ca4100fa05c1d950ca4100f83fb29064100efbf729064100ef3b729064100f805a29d95064100da2a1d4c641005929d94c64100d92a1d0c64100d87b69c864100cfff29c864100cf7b29c864100cef729c864100ce42f32e9c864100ddfb61c864100dd72e1c8641 0x595cc8681017acde151cc86810179a90f082c1016ce1cb042c10178a90b042c1016bd5c21ca902c100e8dd86902c1011ae486902c10159a086902c100fb5da8c4281016f0d91951c82c100d8994dc82c100d8d90dc82c100cf9945c82c100cfd905c82c100d9d8c5c82c100ce195d0828100db585cc828100cd195cc428100cc995c8428100cf58dc8428101683fb72924100ac3fb2e924100bebfb26124100be3b726124100be3f6e6124100bdbb6e6124100bd3b2e6124100a93f2e9524100a8bb2e9524100bbb2e61524100bf3b71d524100bebb6dd524100be3b2dd524100bdbfa9d524100bd3b69d524100bcbf29d524100bc3b29d524100bbb729d524100bb09bb2e9d524100babb65d524100ba36e5d524100b9b2e5d524100b93b61d524100b8bb21d524100b83721d524100afbae1d524100af32e1d524100ae92ebea1d524100ae12e3aa1d524100ad92db6a1d524100ad12d32a1d5241014a3b71952410149bb6d9524101493b6995241014888bb2e995241014836e595241013fb2e595241013f32a595241013eb72195241013e32e195241013dbaa195241013d36a195241013cb2a195241013c09e32dd95241013b89dba9d95241013b09d369d95241013a89cb29d95241011cb2a1d4e4101383b7290e41008fb2e610e41011b36a1d0e41011ab2a1d0e41009a11a2a1d50e41))) (cond (Nat.blt j 8) (cond (Nat.blt j 6) 0x406eb6aca87ec2b040474984ec2b040472983ec2b0406a5da7e42b0406a3ca7e42b0406e1d87e42b0406bfc87e42b0406bd67ea87e42b04067bba7dc2b0406b9b87dc2b0406b7678a87dc2b0406ec654dc2b040673ca7d42b0406b1c87d42b0406af670a87d42b0406ad87dba2a0406ab87dc52a0406a987db52a0406a787dc42a0406a587db42a04066886db42a0406a187da42a04067f660a87c72b04042eb98c42b04063b3beba7c42b040679b87c42b040677638a87c42b04063ab86c42b0403b6ba5c42b0403b4ba3c42b04066f630a87c32b04066d87ca52a04063176ca52a040428765b42b04066787ba52a04066587ba42a04062886ba42a040622875a42b0403fe765a42b0404fe973a42b0405fc873a42b040425763a42b0403f6653742b04066c3f4654732b040633872dc1b040662ca4d21b0405f0a87c21b0403ec765c21b04036eba3c21b0403f5763c21b040638a43c21b040636a42c21b0403ef763a41b0406215e2872a41b0403be765a21b0405be873a21b0403e7763a21b0403ef76a531a0403ed76a431a0403eb76a521a0405b487a421a0403e776a421a04062396a321a0406213e376a321a04056c659871a0406203a8654721b0403a6653721b0403a7643721b0403a5642721b0403a0657431a0403ab637521a04037c657421a0403a7637421a0405ed378 (cond (Nat.blt j 7) 0x1016cb6e7aa2c1016c32e7aa2c1016bae7b72281016a367b2e281016aae7b6a2810169367b2a2810169ae7b2a28100efd68367aea28101be568ae772e28101682e772a28101ebaa3b71e8101ecae761da8101ec2e721da8101bbe5f72d68100ec65aea168101fd372bf92c101fcbb2bf52c101e82a1ff12c101fbb72bb52c1015b2e63b52c101deaa1fb52c101593663b12c10159ae63b12c101dd2a1fb12c101fa2597b12c101f8372ba92c1014fae63712c101db2a1f712c1014da617712c1015a2dd7712c10159a5d7712c1015921d7712c101ee2d97712c101eda997712c101ed2597712c101eca197712c1014aae63692c101eb94d9d97692c101eb1976e928101ea99771d28101ea29971d2c101e9a1971d2c1014ba5d6e92c1014b21d6e92c101e82596e92c101dfa196e92c101df1491d96e92c101dea596d52c100cb65aea128100cae56ea128101dd196e9d28101dca5969d2c101dc21969d2c101dba596952c101ad9db19661d28101bd2a1f70ec10138ae6350ec101bc2a1f50ec1012fae6310ec1011bae9f10ec101baaa1f10ec101399d9710ec100bc656ea0e8101b921d690ec101381d9690ec101cd995260ec1019f99661ce81019f19261ce81019e95261ce8101cb99521cec101ad6e9fb4ac101bcdad2a1fb4ac101c8b293b4ac101abee9fb0ac101bb761fb0ac1 0x16f9735753a42b05486902c1ed4210905ab025d48601875d42b04047f0af6343b57be7630fda968043f6a1a010fda85805cc97d910fdca980515b35692612393fd3f34253336ff683f69da0107236406607600dc425040371c9411fa6f8b96dc4b0419d3fda9f2a190a4109642080425908601007420107b10842410ba74080769fb12c1011dd78403b729410feda88043f72a2010fdca78056854dcecc7c5cfcc8deb19d518c18c3f721a01076061582ea192010ba8658050992b84d9ba32190ca412d7bafdc7a0490074213051fc1508420167c67216c4a9d3086c10fb965805d0f086c196ba74a042590c60100e999a0890186f0f01056c6174172219e8900fedaf44ac88cf00dc74507b7108641edc4209057537421a0619710ec116c0653108059ccc5d0828101ca50b43f7216011fa3b66b866a2fe2b8edc210904031084c12622b20fdc76807b71cca41edc7429061531cec1a86c73b06a1b1d2c166a63c2ee2a4054310804043237276b5602e20985408043eea16010fba86806a17712c1ca8543904e9da958c7b710ca412bea85c43b042614c201017abb67f22c1017a3b67ea2c1017aae7fb62810179367fb22810179ae7fb2281016fba7f722810178ae7f7228101782e7faa281016fae7f6a281016dba7f2a281016eae7f2a28100fcfb7eea281016db6e7b22c1016cb727aa2c1)) (cond (Nat.blt j 9) 0x113d7e16e60af4670b1012f94e9580240312001ca81c89ac2b1e8c0064a8184187c4bc7a412b53e7d8b8ef13e9a881f5cdcea76a043f71960109e801882a41a00965c43b04cc02e59420179eed971c82813a8dc7e42b07f9084241001921063f9e9c19206f053506d062bc1b9894ecd400a6421040190818100a84210534b04ee52c6766a56f106400ca760043fa9da0106f0f00b9640805085d239064a001d480c130037261413f1edc9649053d2db21d6810b652080596610a810c965180432594e0137b2fd007320304be02d4c8201b5c873a040063bddd57cce8401d880410b9620805484029d084147e4bc4fa0fdc958043f725a0100ca9600470ac0b96518042e594e010096526043d8db8bc00254c9014e12eb95c873a040965a43b065b29d681739ea753290406376edb9c753a050a0af9c883f24f1d4a810fdc9380406ba00a765505190b887e9ea1db9ca1cc83b2db294e81699c80294c9416e63f268ae1c0018b64bb77f62f63e0eb00fda8405d66f6753f07018285ba4ea4a646813a56c00a642605cbc18630b6edca54906e5f10ec16ff2b96f334ee4441e28b2f1b6c753a042d8c4201016bbb69cca41b9ca76a06db29ce810fb963805bea58e90ac1007215731a40b05d4e906c11e807600ab5b9c03729dc10fdc738041e43f69ce010fda75804e73ca52a046f1ce9086812a9 (cond (Nat.blt j 10) 0x6a371da81067fdc73290468c02ea15011a41a50ba541805fb5efe9531cec14704261a401cb1bf41a003f729c100fcba50403fb2d816fc5ba5aa4b4061b83f6a120112e12d1b90f01c4b018ea7bd7b319efd5a54acab418294d06296e5171865a43b0545d082811717fb2c5c801d4c8c185a731a043cc07237716f03f84ae00a87510418e4098541804196b0636ae00cb98504032e9dc16f242443e965a21b06196886c13fe0ec0985108044f03f619601066bc01d080c1eda7429061529cec15af31fe5e9f2dd0ca41283fb2a2011e55f700eca7505385a431a04c3edb85c74b06e5b1d2c17a30feb858043fbb6190a4100edb8704000a874105df2a171d2c1a85c21b072a10ca41ec74329044e02610c2014257790f486db74a043d76ffb1e811286e12e901ae1ff1ae9b803e159920fdb95805bf83fb6e60147c5340628ca065cd5d03e510fa67c6320e90e84ee3fc4e60fba768043a84edf9dde4192cca85429044b90b10803aaebf70a81eda210905ac256e886810954218043e54420195fdc4a040064ddfc470fdb968054e9ab81ac029d0981082a14943b866272ff0bd0e04bb0ea7bd76f4233b90e801ab1388ea0cf03bbb728ca417a3b96ca3b040730064c01ec03f7290163456453e1e207c062f81f5053000fea45045b4473d07132f00c7651050d11f8488186148c9003721941335 0x14a7235060fc3f6596011b996da74a046e807f90854218054ac3b82ad00668c18f10b527948372a16010dca96805d95ce42d090bc32d32b060dc183f0dc86580436e596014ab4e5282ac2bc18a76a70be0b30b5b95c74b051f86c83881836b86c74b07b2190a410db8658076ffb2281014bc1fc182b060d7b29d0a41eca7439051fc79c1e4187b0a306a67f13a061cc7a41e87abb29cca4107a01fa81f450c6e806ea6bc0a60188c18ab4e74e506284187f4198d10dca8680515fe63c600621062a418ab6ebeda421904289b995893906d01a2106088187e068a4ff801d484c1537210a049065e02594c20106521080436ea1a01ca84219055a03eb6ffb2a812b50b801ef41c1d898803729da01067f85d88061fc35ef6ab1734bb4b9061d41873ca86329058d81e06adb8005f5061f42a081a16b94b94b7061cf2e18ca4100ba866042e99420162a2a81a7fdc42190405f073a062f978019f70a37347387003b729c10feda68045e83fb6a60106f0feca58043fb29a016f952b3697edfdc210904fc1000ba864045e867ba2cd47f57f1a51c1861a9dc76a069b71d68127d19d4f086c12f409653180405247e62e442e5f856e26e0ba65180468c1837fdc432907f71082412eda65c43b05fd068868c07b0096510806a7721a81865c21b0405bb4fb063d1ba509c1b9c954cdfa50dd1c50ccf8d7)))) (cond (Nat.blt j 16) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x41aa20e66aa0c45f0062e8390197863046c16109a902dc6dd3c01ab75260eb3380f10ee1200018246ad6a90e32419250b30b50633439403b2e9410fecb98051a5dc5eec197544a0689c02550d0109543180459018af431720b05b88254c42010ba6538053d006a52360bd6353e30e36f152101a91fb9ab028403fb688107f7eb679065c59cc1aaa07113e07067f0b9602ec8d02063ed8ccf84385bbd3fc06a267e0a80aa603faa1a010677b107e065bdc947067f418d43a1541872a96c74b042e590a010b9643805e4eeca96329049ac2e58c601536016f418a7069f1f9419f306012906285abcbf53cc76e73a7007532107b10c824126e06532080545cc82810ba5e5659843a044d4bf806755b7061dc8d53b402ea18810fdb86805ef418a71071a03ab235236ca84209048c4261086012f9004944904bd9896fa56e1ce810ab062dd1b4066e074067a90061d0dbae76a1a810fc224589b4066c66800feca405dec1a179418794e74e36b7069d99fce9d9e418710638d03c02a195c10b30dba858043faa160100ba650041bc3f6d9601107a48cc2d9086010f4b6da74a04e001a3c062ec02190901061a80190c8414b1ea86329048b818764fa003d189e56e9d2810f2016dc186b4b56710618f29d0ca416380feca9804193a5ab60192900a8545043983a03a42610c60100ec875076bfb1e81 0x5d4e886c12bf00187306799be01c43882c8a072061b16067ed9d99b0192a215d01b2773072a0648866c4ca86439049f8ba019712a00620e0363baedc7a04c80accac406730649d5d5d95efd5941829064ac19215b1569103850d419710b71a70fea848040061b81aeb459c419250d5bc881bcc1b01b58e41a300609d69cb9def558c19e16791200740ac06c98255042012795ae064a00061b01ae906bb9eecf66f065c56dc18f96f10bb067d1994032a18c1066f99d82a87b419b806900fecb40418634b106cd4a9d594183bdc42109049e41afb00a7424053bc2c00290c941a86dc4b061fb71281c86ec4b06e9fb12c1064d019a82cbb036e9da011a10ff2a20f3bafec4a049cee769da8195ba43a045f00060f9b9deb58a41ae80e96e371d063a41f52949e03b419c3bc527b06bc01a613633690ee26e065c43a83b194e10ac10ea6341e61a536e0f600dc423045e3fb50864101b8dafc3e5f064ec1e418d0949d03ec2a5285b85ea5fcc19af5803fb714100fedc707b7f72a81edfdc2a04c9c3b6a1a0100dc4210403721c416a62c1ae506388ef001d0c841dc743290418ab72637e063b83a43e1557c528fed210906197486c1c73d21b06a7b61a810fea95806a571d2c1a95c73b04b34c017d018b46e633c32e52a272fed432907fb5082410ee00dc43304ed43c018e32712720018256ae) (cond (Nat.blt j 14) 0x132e5ec06388021084c13200a8fc42109040210c94106e803e5085b3ed06bf533a7b95dc4b042e54820110c34b42900b76310419b6273066c81a89d15b8af43e4a88dc18b9788e0b5310804e01ad01aab36c1190fd6ec066f82d511c3b654e0195da42a040503b6596013aa96da42a07b6bf12c1001b3c06cfc9d01b742620fedb58043fb6da013fd26800b6536049a0bfc9d4d9179361fb12c1561b5d873a04006cf81b3806ce41b3676500a8426049b41b6d6f0066e210e90ac1061cda941b6423e73d2380e506ba44881aef063898ec8e9413524a0ee6bd066bc5a54e610a812d10db953804995ba42a07657b12c10d9520804073d7373bd3bb3e50eb965804d00db96204026194010fed96805acfb6ff2ac113e001b2b06ca1cdc8b898019e1066fd4d4193b25ff5cd59e53d5ac57ec1b38064e7fb10864113c0eba8680541371382c4e8c3b565ba42a043fae5a01dbaec4b07aff72a810edb96804580ee00067b4dbc3b2a5a010eb9638049dc0063c41b2006bf41aff06c948843ac1ab86242231ec2351a4444a46b98c81a61064b8a1c19b6066d04bd4a98e610a813220b65308057f214e90ac10fecb6806db2a168100b1a8ca7ed4b051dc1a692ac1f827c4e11529c18e236bdbfca8a0478c0206951d44802e58c20126b5e632e1f5ca7fe4b04063aeb87329072e1d0a410648019322e1 (cond (Nat.blt j 15) 0x106990d081fd44cdc05bc6b18f05c0ee85c5a980063ed9ec1c175948dd7d49c1a632f86637ff067c49a42c0e8819bc067fd685fa4192f10dbc5b86ad8ecee5a945c258f70ac116e14d425b71ce81200067f15f9f981ab496da84a0548559431682c3b72a60124000c874704031d0d4114f9cfec7e8937b731c20b04190c4201001aaa1a50a5066c55d81b3226e00dc8450469c9bcfdd8bffb71ca41161141c46aa5b71d28177d743c20b07fb7082415393f701ed01aa63b2edfca9a0403f21d41139fc743290407b66f8066e01bb77b00688819ba2e413d7304b6060886f01b307ea067a81fcdd829cde10f8de4598594069bdc19b706bb81bb60ba573152d51b41b2f7e907d3750c1a2137713c0608419e9378164fec4209045901e004b306cb5cfc1a272610b84eb13e4bf431fec43290407b1069f418fb7a1582d9df418e1661063d57f4193006aa8da068cafcaf802e5948100b965404eacefd0dd7f58ad99589c02e995810b95408041904f41be07f97e11f77f34e9066cc1b2d06894037151411ed761d2814f33c47a30feda58046f8037294011eb1ef33a006b5da84a048d4000b5434042d50c601483f400a8062cc5ac3f0260c420142d76a0e81b5d843a06a0f086c1d84ec2b07fb0842410019a6065f018ac6be06df49dc1a680a176806ad418be53a0638001d884410b96218041bbc 0x41a3a1b817ea75d21b042d944201128b6ca75a0406a66a2624063d0038196d675066a0f807eccdccd83b81ed1bda942e550601070ec186e081872622464060c0a065c80467065ad9d51b50cd58c1a7f061f46159fd8941a6d09bb4ae908d1e4be95fd5ed0ec3882f80067bd0f8cad6a8df7f5084241c87ed4b051e1090006fdccb01835060ad0fc196d14006fd81b7200a8433051841c2a06dfc1a2732a1e900a743305590182806dd019e9065a81926feda4290459c5e10ec1f82b6a0f486c1b5ca83a04006580197b06ba01ae6064b1fe96e8485ab1fa0284f06d98c067b4ecc7b8ca8ca43841b90b19a99e19d01c01c2f061a01c2727a060c01862538060a81a22069d01dc7840369d10106b8c9fedc42904fbf73b21281dce874a04fd02bc03210cc100ed877041bc6fbb5d0ca417ed665229178a96d74b040069ace42b00dc877044e45ccdd85d46c99885d8f805ddab007f1733067cc1b2a0f65af7ef0b84f176b06dac18250bd3b1081a255293b33b41a0788c46843851c42fc07f04f006da9df01a6427e73206ca42ddda82f01bf10f57ee060f13f05dcf948bdf068f003b711810bf17a4690bd001cdcc01b270f3065b5a6427764760b206980781d5264fa001c99602060e59a4be93b45e01b6777927b069840071617063f19f1f981930524066f4be5e66406026a060814a019f2))) (cond (Nat.blt j 19) (cond (Nat.blt j 17) 0x6df614e8153a421a0761790ac1371001aa7071b81d55f41ec2892f41beb0678448c49019fc06e881b2d0679d2d43b6dda0116d141c305a007310dcc3207b002610d014f5001cbc06bb08a818220019e306fd41ec1ad2d41aed0608c006da81ba34b00678819f55780764b81c1c2277006fa002a611c106fec02a5504106f901ab25ac06bb818f0dc8432905606aa43064fd6e419a90776ef1bd4384b10f43b9078b6ca83a04006df81c645ab06afc1aa74ab066f419f006edc0261948106ff1da95c81bee066d8da4a071cc1a742743e70d7d8216e4ec0683721001ae1e2431434433001c61066d01c71272069c8d9d6a019ba067b55c0936e0b65218042d94c601965a42b04db50b41a6b065ad39cfd0f90021d00c16245f2531740b0529cebd0639821a05bd80069f528419b3067981b7c7a97a563d77f4a5463b6c873a04d381aaa1aa14842413bd639852a065b694a810ed96380403dae614a902c13a6317520a040070c41c3a00a8321051dc19a9066f14fc1bbb06fbd6458e401d8c841069f01aa03d1e803b69141feda40907fb695241feda329060ca902c1b7da53a0721f68ec100a532704eb026148601141b68567069fc4b50b2db214e8153a420a0721750ac11a3001a3d32f1bb180770536070c46806dd2a81a7c1bb001979066b15cc1963445dc010c80c146a06bd1db81878534 (cond (Nat.blt j 18) 0x1069e4399dc11c89fc182a1f006a9c1b3c4f6b6d853a041f0006c881c23063e01ab9069dd8801b347a4071883c17e01c7439df8eacca81c3c0a707289fc03f41a3c17e17f06fc5f901aa306f63006d909cc18605402614c010770ba853804f7e61ae2c03b6614100edc87041aa90fed868053bf73fb62811ba06aa403721881069f83ee5860100da96005ade1b29d6817fe96a421a0518d1891911941aef466001bf762406ce1de17b01c6800a740305dc41e81c757e3068bc2073b01aed2ed4604ab1cffd03d258006bf9af9ff1d06cb02a02911802965b294a81340772069e436e486011a77f7b9ca52a06e729d68143b43a43d06b9dae40072d57f01b3006be1ec0eec18bc0087530040214c9c11ba4370085213065b2a1681b9ca85a04036a14810dc9638042e5486010fed858040254c841150b94e108681b9ca73a051e81ad1eedb6a168147616f7a7069a05187010f4ea59bae4f10ac162562906c181ac1a2db69d68116c7a40699436e4c601b97c42b04c65c8281011c8fd14e608681b6d873a045b8599df8006b841cbe00ba73006dcf10ac13ff1ba001c7b068a56c81ae606c06ebc1c3a0a16a407206ba81ae897ca53a04fac1d01a3a068d8ffddddde52941d43f6dda0116006dfc7141af406bcad9728ec1975c43b041ec2e5d460122f001c7822b17c00a7524041bb4002614c601 0x17ad302e90860186a421a04bbc4ad2dc8acc00a852105ccbaebf92c1feba409041ca0063f9f00a5321041b671aafeca32905d690868112f06ad9ffd6c418800718c1ab73403b2e4c122526506b981867072844bd8dc3984f01a7b7a3070d01ab8074f81a7f064ec0150840100eca84055cc3b2a1a014ac06bac18ec06eb07064e81a6a066b8e941ba02bb141aefebfdc8a07721d0a41061a3721cca4106ccc1b654f14f44f300186a233cb87329041b3106d8d3bd3c93c400edca88055cc4d07cc7d4006ff81c3706bc41aab071d84902ec1cb6060918b01ca8131071f02d81cb00b706fa81c2906ab403ae614156b3d2e15c4ca80372a1012f90dca95804be403f710c106ae4f9c187e063801ae1071a81ba006680d9cde51a81b7406da06074b419f2068f0192ceca210904bfc3729d60122706b8cbf7b21d0a41ec8732904183806ce01b264e74e44e60036e586013e1071981bff06a8c1aa15a54e90ac14a86bd06afb6ffaa28100fea4704fc99c59d4bd819f3feca549057001b2706fbc1c28073b84894f41a7c0719c3d42b01ca77f5071b429c1ca10a85fd0698468c6903ec285f8ccbc1925067d55d50f818e10628cec0fd01b6b0fd56f33c62506ce42fff728ca4114ab0ff0a9cfbc1b6867466c1bb52e554c06d01bf3091c82b81a51c41afe1f66f01f40c04384d0ddf06cf47c40)) (cond (Nat.blt j 20) 0x147b06600a432704fd01bef27b081ce70a152a0738dcfca801b6001780c109a81b3f0ed842805cf7b7f2a281229072f8006b956f4926706cf018b973b075f88a3b63f12c1edbfc4b043b614e0185db42a040071b01ca517f073a84901c38071dc1afb06be41ce4172073f84941bc1901b2926864aa1a063141be6181b949d780de41c41c8da803b710c107226aa8eb96a05a06cc53fc1cba076734dbeca8a041b34001ca10759d1b43f4a9c495ab8f9ddc018c1bb6072e92e079400719c1ca0781af406a7c98ca8c1b24062941cbf16d124073fc5e81ce50ff073e44801ab9071c81af606f8512a47310e406cc0e3c9071d018ed00a86550402a59541ebfda8a041c803f69141305b5bcc2b53981b737654e912bb9c852a07fb21524106c99bcdd06997f72952414e40a9001c3f075841d3e065b41888ec5c81c6a06bb8927c72906ca3aff2a281072b003aea10100feba5041b01ae94d1843c40310c94167106e944ac1aad06be02e0025c84810eb9218044141bb3470449d41877072dc3c41cb113f073ac3c94064a41a3b5bb06a3858c289bb52f4aa92fc4adcec1b694bc0a313d0eb9538041ae3225060b01bc0070dc1c70074e41965074d9a00eb964043ad94e0106ebc1ae2310e83a91b03ae58601009861204b22f26f06bc01871072ac4e43c01ceb060e45981cb10eb073943b01aa5 (cond (Nat.blt j 21) 0x10752108040076ec1db8741c6f392f8c2b9069b5fec18ab2e62bd071b5efc1b66074acd2b20972108044d436e5ce01062d5f8419a73ef963c42b0418ae06db53b4025d09010eb9738058f04fdc9749043b725a01062989e01cb7071a9ef94d4f8c6d8adc000fedc6053a4bef25f50ac10120c29084201066dcb80a94006ebc19ba06ce4f00875410418b1074ccf071841c6307780506a941aa97b706ef42069fcaf8f801933061f4a90a94ae0abc9f58e4fa4a9caa4034406aa01aa406a981aa006a88e071817e17d97f8ab01b3f2a927e639742a049fe5f6e928127f00a074bcb06cd15a81d0842010842108040108408106780261042010679419e300a8413041c6e071b04067b0e803b6a5a01073dc19b7feda419041af800206784dfc9c97cc1cf51ab002070e01bb26ac56347c061b81a725b8069881a22074806b40072d81ca806cb01b2a06bbdfdc6c01cf9071a52073c47b57c4ea8dec1b6406cf09f11a8df49c4193f062ec4e9aac1c23201af30765231d7ad7a5500eb9620403b6598127106d98ab018210ed651804308fe41a24067f99a09c4006fcc1e0cb8006ae01abe26f6660019a906ae419fd3f606fc4cb01d81b6237c0a10a2062e41bb906e9d5a159559c0072bc1d751a92c1cea3a35ea376133063e828c1901c623747ea6a226a463275073c87981b3d07c373072841b25 0x57c1fb81befedb8549065ae14a81081c320758c1824068069001881e765f106af50ca5ae1d68143201faccc8be0036b063c90ac196e7ea070b8bdd0bdac10c00068ac1b79072fd0c41e635d381407e6b536e001dfe533072d01828070b81cb2060981cae06bc01ae6060f802e9d88133f0798587c7181c2b0ba753805ff03072f01c2006dda4edd4a814934bc1ac41ad4006fad947e56d065e8192a064b8192c0db86380473220f966b0af2cc4ba34e6b9001df85d4b41cae060881c284e19690ac1072ad90b0060dc1e39078edffc1abf33906ba41ca70075325055dc1e2586ba75a065ae9d68106e841ae006ef402e18c810965208053e614a842c100ca10304656306c881b2606c90be43c19882983f6d8e010fdb938052be4ed94a81fedc41905ab00072ac1bef06d964ee90a81edba41906e93706c14a9fedc10904014182606ae0fc6e72a1a81069e41b3d003073ac0081cf2001b6d064071d9551fa852e33f8074d8206ac81ab0060898901a782fc06ce0af01858a80076f81de106db018d44c42e2071dd3d9fad3901c75062c4bb0b8c18bf2e6081bef5623f01e32e4001be106dac1854063901881c742eb1a74c1c6a863a42b05f9d108b80fd41d33073f8192b7bf32e103069d5e06cd4006efc1801c7244f2bc06da5f4818e2069c1ff818ae2e91a5101bec073f5efa14a906c1))))) (cond (Nat.blt j 33) (cond (Nat.blt j 27) (cond (Nat.blt j 24) (cond (Nat.blt j 23) 0x1fedb54907b7f2e2817fd07098072896dba3a04df81833001e61071e0285806ec8bd0600b96530419b30db621805ce0e06ee81c6e076841976066b81cb65ac077b8e885197896a4183a96ba53a041c28072bc3d58ee94a81065c01c664741d6ac0078f01c690798cb073f41c6b060f4c075f819733535a9077ace3c1cad06194dfca4feedba54904307095cc81836edba409056f40078e41e3f079801c66073808073e874fb28b072a81862071a01d7940183a24c22006ec81bb40669019a8075ed4ed0941df25a6077a03c16065b18ee14a8146f071841b3d5a6063ad6ed5b2db294a81060b036d8820106ff36fa9da81dcfea8a041961001e33078e81c6010507290183c0718818340c6081bae066881d75296801de20778019261d1a819640e106fd5bc9fa88240078c81c3f078e41c2407207184183300765210419a0075cc01d94c411d5f41dbf076f52d419ab065dc02594d010965218041bf8071fc18375a2064fc19610658c3944bda853c3fb7152410bb06fbdbb1f93fb710241521c40b040078ac1a95801ce1072fc18353818fb072d41b420669419d0ec197943a070e40078a41e2f078a81a01c60067068d81a41cbe3418fa072d01b0f8c1bb743c5a00d9630804aec258842012e80e96308041ba5ee90a8153b072f018300785273f1076f81e3b073981ba02074e7321190c41d78 0x13b1077b819e3062b56b91e01e655f9078ec180c502c4fbc1c3c072073066dc90818480a96f3071d819f3001cb806ae018ac064b81cee067d81deb0097631041cfb0963108041cf60ec062c118d0d81cea070dc9d819f0275fea5209041c720b85218076e3a96c1001eab072941ca707a943941cb406299962a070e5d881a9df81de7066f0d3e85cde81cfc5f2078d01ac2e948601177edba3290401d50d410749cdf81c42dd486010a6070c419ac4242fd066a889f6ebf92c100cb75504198029d9441067d41dbe3a30755a046a078dd306196db73a041e94ca902c11fd0719818a3b87c43b041966070a41d2a00ba860045a4962e57a14a1c0079e41e7f0b9072a0187a357f9e77206806fc81cf0076e4df819e207057b465078c818a2063a818e6073a8e076075801c63070fc19e0066e81c27081c2d7363b5061a0a0c06bf066c4196d070a9a8c00b7681c2b36c29cd1bc9e3b3064b2d4f10ac1a53c42b041d2496db53a065f72968186b521a05bc76d790ac157103fb6e924167697dba5a041c22001e6d079cc2b52766701be8073901c7c076b4dc81915bd0e41e263418e2061d81cbe96b853a041a41c36066cc50619d7bf2948424106dc01b7406dca1f72968196dca5a05ac01c2b33e180079a02a01bec7c1bb906384581d9d6d41df700cba5504196a065a0dcb5210905ab4433b) (cond (Nat.blt j 25) 0x15b177edbea86a04fa836d94e013e7001eed12c08e07cd59b9889ae438d6e43e9ec418b33e16a073b42e001eec12b62107c85e88388d6b8070f81c3c065981cfc07cd19b4a5b80c1cad062b018a6062a0e84eb45f10ec1c6c0f6ba7dc4b042f43e0007ba84a57fc1eff7a0078f0b07cc99adad880e05b672400eda840430bb0f6062bee9ff12c137d001ee70bd070dc1961073dc85fc6b307bf03c53c818b137c7693a8edfa86a0597690a810ed6538040102e41c3307cb401d48441007531504007afc1ee50ff0b65e14ab079e01cee077fc2b81da0070e829145a12ca2a6142d1e91df83b658a01072802f003b6e101b85dc4b04007aec3ec2198a01e6a079a02a81c36075f1057d0af066b81cea068a81dfd074c82c81f2c0b163e061c98941c7d07e169074b019ec063913c8007b801eba1589c1e690799c2a41c35075ecf57c0ae070ec1ce90689c2c56f12981e73ba5dc4b04036e94c10ad00da856042b47061b81c79001ebc07ad83d81ce5068942941c31075dcb578066a538803b6e501071a58881e64079882a41d2c077d4ee81df7067b018b65b74a1079b98e81938063772730073e0ba42a83e01801841d260edb538065ae9ce8106807600db8510418a1fed854905ce94868186a521a041c71073c01d3e062da1f714e81065e54cb102c1001eac07ac83b01c5e941d23072ec1dec (cond (Nat.blt j 26) 0x1079b81da32b742f001f2a07c9c1d2916706cd85a57a41ca05c1a18b58fd45720fc6ae064d0192a075f81d62189a819ae4e60096510041d6357806884372546011325a64e16f3072d418f2063c2572a0e81532163073c01ab9070ade941de7073f81da15e84e5064b52f4beff90c8241075b12001f2516463a495b4192f075e418c3dc1927071ec6e579373fb52810fa07dc81c7643f6a7124461063f018b6072ccd5a1074f819ac064a8a98206bd086775e5077900078e81f23074f419ab063a58e1056b064b41d770610f506494026195812ae0f85ee538774a73c42b0656e9ce8185ba73a04036e54815be073e46063a9da1480187c4275fd42a004f16f01c7306bb5ded9c17f01cf44bb07be018e5cb7e42b076df90ac176195db73a043fb65601001ef8073dc1b2413707d9960097651059ec18f7074bd8b0453f064841d6b5b6071b43b52c14887c04cd2dc1ca406feddd41cee5b8062fd7d81833073812d40390c941db8e43b0418fb2f8074ed590ba52ac007bd04cd2543a81c6462907cf0196e6e067507490542f062f818ba1201210728439439818bc0fe072f53fc4c01db4071b81c6c06fe019e606b91dc819a6066b16d57cd4c5c82c1061df6e390ac1069118ee08681101cf92f3001ef006bf04bc3981c60065a81d2045895af0e07c941e627a61440e20fa5224fb4b00f0 0x12fb07b855a91cc1de30779df849bd5e850b016563b6a46655ec077dc1da9068dc19f7067cc031080c10738108cf801eb81fb074bc192e064a90bc7f83b69da01073b5ca73dc2b042881b4007da81f701a807866c53607c8ca0608cbdc1ebd0ac1610dc4218041934064c019240edc428041fb75745647bb074a92d12988b51b47d98fc1de1076f55fd2adaa179a57710e8107cdc1b36071eaeb710a8107687f28842417b0068a10943b6546015ed96dc43a058aa16e88681076cd2074f86947e4192f16b001f6207cfc6841bc2804e19958b99dd5201b6c068d01ce7072f01abc7ba2f517e5aa13407ced1fc196c5bf065901db6077a81d7c6b5068a819ea0679818f04bf00c7321051f0da51a40310c9c1064b329ff52c17abb95c43b043ae196010feb958047f4007cec1f3817a17906d9ce06813163e670251d8db819bf0974218041cbf072d08e83b729a01075cc1ab906accbb32e5d0e4106a995c968169c1d705a2005310205693710c8241dc43109053ac01d0c481064e81d74004181801d018fd063e54f94b88d88cde941cf8143b6e560107bd61d710ec1627079d959caf50d41da9076956b92075ad1066e400c1c41dec06888d8ffb710e4147a063e418f507bc98955951c41afd0e01e5064ac1cf8005b05b41e756c1bc506a99ea81aec5ef076cbb6d0ca41975b43b06596d0ec1))) (cond (Nat.blt j 30) (cond (Nat.blt j 28) 0x11a2073f10f9b841fe167807a881afa065d92f41b6406cc81b3a077901e2c5be4e9206b1184183a4724a753896ba42a0418a397ba43a07a9ff12c10d96218057c01df4d9ea76a0419b1066b42bc1dfb95d873a04007e947901919c42edae89c81a292794a01b23fe5f4623001fa41e36b907ee418c183a07bd9591fd81b2a001fa306ebc789ae01fb8062060e42c1400cba80041ba806bc01b3a076e81e224bf101b2206ca16d13c55891dc1c43b6e1a01346817a419ab077d53994fd106fe418b9462068a7f10c82415ef536001f7f6b407ed1006cdc1dff4bc079d41b2d4b006e955785d59ac1db9076bc1a23066a41cf1434772077cd0bc9073fc2d43ae9da011138c9baedc4a0403b708c1001f7a07e801f7b075b06e999cc06e841e7106ca45c5ac01db5067fc1ced450c0507ec1a060c59f159802e615c1069252fae1b712c106d9769ff12c171f808cdd0089d1b019354b9102c1ec4007dd9aac1da6066801dea16c301db0067e90ac1ce8067f8197c07eac706cb81df64b3079b01b24559892ed4d2e1f712c10c89449819334b70ed8658042b5eb8007dc81f7807dcc5a496a8067dd0a019fb101e6906c842819d14f81f2b48182b2ff63f073cc3b6e16010a800dba43041cd0c8614007dc0f07b89a955ec24ad07ef81df4067d01b34076a8007dbc1f6e07dd01f19c14e81f27381827 (cond (Nat.blt j 29) 0x10ea1350db9548041dbe0db951805a9836e5420107780192d009651204025940810799c55ee5be060b61969cec106fc81cb8074881c66072999c56fd6ed7982e90c60107ff2169d0e81068f19ec1df45e05e15e25e300d1fe06fac3078bc1eb9073ec1cb14f006ab41bb746f074cc1a6306ffd9a41dfb7a17a476f21df18c367b21a81146068e81aa47b80092c7f01e61078b403b28941064c81826073e01cae06aa81d30069801bfc666077b96b5e85db05d9ea86a0436590e010d96318041a35069fdecc0072a81cf47675ef077b01dfa068d01a7e7b200307e880081fa700307f980081fe7001de907ee01fb31f26e867f07fa06a41d23465072061a5176b1c5077b41de3066d41a3b068dc19bd00a7321041e2623c0c197c1b246706181d9d3d99cc24f44ad066c084f75b42d9c82d4afc2e8a30007ec5b981fe60700619cf76967d141deb068d421b1766065ede9069d3891841de1066ec1e25068e41c250648c47ff0b9001faf07ed41fb06e5101de0066e81e24077a81a34068e002194901066c5ac15e81f6706e0619d2881fe406194d76707c846959ec18210ad67076207bfdd91fe49942dc1d7895da73a0419aa070892a53c0007eb01fb21ea0ba6ae57807d941b0186533907bfc3ac25b85a81b706dc52c45fc1e31078953a9bb0007eb01de206ee07ac7a8a259b41ac18722e60b9 0x1071a05062a8606298b10956507a91f952bc1f418217f1002841e22078809c818a136b076a41c6766907cb41c2f73b301d6b073ec1ca700dba73041c26066901aee07fc01f266f37003b61d4100dcb9006e7721a8106284a06e9c1977301a01eb3181e7f10307b941afdc865329041eb6001ec1c3953e076852f5ef81d99c5fa8e67e001e89ac1e41da207180187e6eb7bab96d74b05fd99d918dfe01e3d07acc1c6b06bcc007826926e5b10ec107af57d4182a075f5ee9edc0076077d499c2867071e0d801d7e070f18f802e9d90138187d061e4036e58c1073c3b61cca41065e54d8036595c1069f01e640d9541804196b0f6e58ca4116f07ad8d4b2002063101ea907ed4023f078e99a83f59460106e944156fc1c21008f418126390fd6508056f4036994c100fda64041bfd001a08e42839071a802614dc132f075bc1ef306fd41c2d6baedba4290418f04505ff061881d34073a94a41c7006ad01a72078e036550201a73c21b0729cc4241064f5fbc2fc1e79069c59901e292445c86306f67b29a81ca6532904196907aa528c02310605230739018ea0096434065ae90e817b507ecd7851ac1e22d96ec4b041c2f0d96508041a7206af01d6201b22c079c41cbf06dcc02a19141079d1a98e06ae802610c010096436041d3e7af069b96ec1c2a077f002285c89818e10096532041fa60e9)) (cond (Nat.blt j 31) 0x1072ebb6e88641060e9a90029c8441073901b6607c8000e52b607aa4280196f67e101cef72532d07980dd61cee8ac10788f6ebb0ac1065bd4941eaf06abc1af5003882b41de406bb81de807ad03bc1fc281adc4fa1d370ac16e206bdc00e02b10bf077a01ca66a80638818e45b6073a9f9049c1eb26aa061901f400bf2af2b01790779c1ca50a0bc5c86f81e6817407b8402594c010620638803b6e541076ac1d6100fedb4041b2a244cd3b87b9ec76a0419b595dc74a041cea066981ef007c88186d073e01de07fab97dc4b05ff018311320b4072ad8ac1e7d067d4182f060f40078e4aa5dc81de007d981da2074c81cbe067c01c3e0a0a1cac3fb6e20169b06f84288400edc7306e771da81070bc1ce5066841eeb07bf41868781cf3060e5fd43cc1a7f060b41e791be5ec00a941c720b406ef81fc1dbc071e818b857706af803b71dc13ee5b1cec1865c73b06e571cec107ac81eea7ff46706cc019aa076d81ee60ab5dfcc00af27e076dc1c7567707cec1c3d3cd07bdc1db106ae4c075bc1c290709fb6550e41070803fb5da0146457600d965404010c4001d9ec76a04407fe84f41e7c070c3b5cc42416fcb95d73b04066000ca7330418a2fec7329055a000788c293b654ca4107bac1da907ab4db41eb95b852309bd84e1e57a07fe01cb94b0061fd59800a20788c9cc1c6007ae1cf01daa (cond (Nat.blt j 32) 0x402f612606fc819ac7790e10049428bd2f6078b41ceb312981f2306cfc1f2707bc496ed07ec41fa3072cfb725ce4109ddc29c2a02b41c7807ce801232f42f306b841f67078a5df01b3d07bbc1b3f07c87b6e5ce410bd072a019ac066a03c5c8c70ef005410205a8b29d0424107bb8207cd81f32071d81c6a6bd00bbcbc03fc1b390ba066a5c801efd12800a4321041df6074d08b59981ee8071804366079e400fd2ee2ed101b3707ba41efb078941ce307f901c79070f41b23070d41f3315dc02e08b019a70668c499bf8025d4c81077d01d3266436407b981e77875ba3b0402ea2eb0fa078881ce0301c76070e81c3807cc18bc1fa2b9dca7a043fb69e0176b0b30669819a2078e438c1d2a0759819ea07d801d2eeda4329041dfd0feca780418f233edbeca7a0419711af079c2576dd2811ad06873395d743a043061fc5bc1abf6f453506ca75d3b0ac100197f078c81dedcb73109041b2207b881ebc3a0065f01e2f0028a10ef2e007ee03c01df7072d5adc1f7b071f41846a5845aa107621a40aa1fe065e46804954ba3b041dae074c01f38077c01af87235b7854ba3b0418c1e7a0ab07afc1cf737d335079a000a1f83b0af41df4072c9ad01f78071e9e54e35cfc29c19760b71a61a15e30ed1fb73d07c898859b59bc1eb02028f107cd02e8c420106a9e54ee8ac100a73170729d08641 0x172b075a41ff106cf428c6d9eca7a04ec08881ee300db862041c3f43307c9f63b29e81727079b01b7c7bf2a5761d281005905881dec3fc062dc01633340748403b6e941073e00372a18107ae03f019eb0096536041f62073981f6648e07c8818af081e2e07791ca41b6c07cd19e01bb8004fc28f107d941f2106bec1f790768426150e01073903e41fba1db85bd41f2206dc1b88e98d07ae41eeb874ba2b07b6e8824107607a00a720304029c84c106ea81bba063bd5f216e90e8106c94007be82e9d0e016b885ba74a059b01ee308df81dac077f01b6266d66e001eb06e9076ce1ae9d28106d881efa00c904cc19bd07ce419bf079c836f0067b496b66f507bdc206da41dbb078e4dec1eae076c41c2b6f407bcc06e95f337a07ab40075cc1f37077fc1db55f4072ec20628c1d2307bd5ad019e76b26677aa668074b59a4406cf47d80130070c01ef0076d01b6606bb01e366f26f100c804bc19b90a49c1efb730066ecf079b86101db3070bd7c81ef907bbc1cb9276fb21a81078d036d946010678dac01ef1073fc1ae9062adc9c012c2fb6e96b90679aa194ca41725101db3077f5b84012a2f9074982bdc9026e76b70c19e4076c81dfc6e0004a41dad070a41ef307ba43078bde8818a76aa073eca07bdc01286e5370067881ea36ab076981c2007bb01ef207ba17a545c84281062941e2d)))) (cond (Nat.blt j 38) (cond (Nat.blt j 35) (cond (Nat.blt j 34) 0x107fb81faa0065321041a02972072cc1a310054320041d70079f1ae81d68066898b25b6e9681067ecbd41db30638de8802a14c41064a01b6c0984e206df8287b6780a1dc1c6c001d610dba8180402a0c44106fb56f99d428f3069a428f1001d3e0a4dc1fa67646f6ca85329041cb70086536045008632404017c36d07cb41ea4075881e01fa211fbc1fee066801ca6066981e20071f1d074a81f3c07df84803121063d81cb473e7760e86ee73d00c7655041ab7063fddd00074e01dfe079a01f3c063a41ba67636b207db81bf2005e4da8da41d41d0025d4d8107dd8286d07a801d3e13306889907de8a14197cdb9e76b076e7b1ec16390768803fb1d410029261752a3073e97c9207ef81faa07e881e760a3b402550d4106df41b7f009541205e9daa836e506010a594ba73a041efd72912e07d881d7a4203b807bac016f0a4844a81ac1f75079dc1d3507fddcdc1d6f076841f31067ec1eae096077b4c07ba8edc033f16e129067e01a81f74079d81d3473607681da01d6e076e0f15dbc1b83079801e68315420a041b3d27600cf45b049c19f60ddb41a01f72079d01d32734075f81f2e067e01eab10282b766075b10941ff414ed08981ee7181c6443807cd81f2c1dd46882c1065401e71063a5f90f1c033b16a12506607dc01e72074c1cc81d7c07cb019f607aa419f40d96538042828 0x106cc80470067d8046f96b874a04046b06cd0046bb97dc3b04046a378011a65ae1ce81009d81b78009d7693b0ac1009cee93b0ac1009bf2bb70a81009bee9370ac1009b41c3b010ee5a90c681009a81cac010e41d37010e41d72010e01d730098bfb720a410098599402626280098988802610788c026007890023f07894023efeba42904023c07890023b078940429a9653290402376e1008dc1ebd008d81ebe008d41ebf008d01ee0008cc1f23008c81f24008c41f25008c01f26008b49f0022c4e6008af72884241008ac1f31001de80feba88040077983b6ea201001de46b0001de37e9001de277a001de1065c80077801e00076fc3aea0e01001dbd07e001dbc472001dbb00dba84040076e4036ea081001db722a001f7b060b8007cb0182e00f98036e5c41001db27e0001db17e9001db073d00f8802e595410028b82a00028b700986540400a2d54e40076a402ea110100ee002a591c1001f7b00c764504007de4029d9141001fa1365001f7500754330401bc00ec8250401be00ba4250401b922e00296d1bc00297253b006e00310c841006d4032884c1006c8031c84c100296507a006c0032880c1006b4031c8141006ac031c80c1001d6a1ac079d81c2407e81dc036ea120107a841de5064b15a41d790a3961a9d0e810a399b85cc000759cde86a46a0e281faf0dba83805fe41eb0) (cond (Nat.blt j 36) 0x11833a606b90187e064e41a62064b5cb8200192b7ae00380916f201f2c7ff07fc82b03c06a8193b95dba3a041cb1062f9cae55370ac17ab5dff0016c141f2118293b062e41d41cc1ae795da43a04e800081cff0aad8416a0c1f277fa0e13d007bec1cb137f06b941ee706b84296d7a82ab72706fa40169081f260e3073d81a7007c802a20061a9a88193007bf81efa341ae037e002fc292d0a3e41fe5078e41ced0a2bcf073f402030ab80292c0054310041fe3073ac0185945842f0207ce81da8073b029b30a28828a007af81b7a101eae0ad068f80141f210054312044d849458c4fc28e40e20a0e41fe67b2181ebe07bc03074a820a41210ab0af07be01a3167d07ef028a2072d95b4f9c1ab676442e6b3072981a6200287f1620e10a0e1d1c1b6506da4187f07bcc287d07ff01ab907cecddc187e202cc1936005c01fb80ad1801331220a3845802fc28367f30d95318042abf07ef02c01ce41828f00c2802ac1ef41deb836e9d20107bac1cb3678062cc1ee70a1f44d55a1cfc1ab10036e90e0195dba4a041fb27ec002c81e3107885ea429ac07aec18ea063cc007ae84a42a240a29804a26b800ac8183d01280186701286e7b61a81011fee7b21a81011f5ff8047c1f7011ec1ab2011e91dc0479066b4047806ac4047706ad00476464011d50d404740678c047306398047206cac0471 (cond (Nat.blt j 37) 0x11028360a407ad0d076a8390be910a5c82b2f2af074d81f418620eb9508072e54ca410160e72850a5941da738296f0acb03a4388287e07ac440ee2ac074cc7f4bdcbb0bf0183f063903b654201073aa54f70ac14004c7007210204296128296b0c29ab0788c1e3b0739c28e30ff3818e4ca75329041c3a063901f80402fc38c44fa2018be06bf41eff0a1981a7406dbc3ac3b82d4025d490153f0a02c28730638a1d770ac10638028bf00d14296616c07e893ac1efc06ee01fbc1f41bb069c42a32503a03ac3a839d4f41f96c15902871063801b6e072f80150c0010a2f53a42d1d0f042c1537420a0428bf07ea402429620a4d028bc075e81f2c0818b57f70730a09802029610a2ec1f2b0a4cc1d7907dcdfb41f7d0a8941cb50ab885942afe0a58c1f3b06a942e7fb210a410eca76804286c07dbc1f6b5a906bed4d9dfbfb7086410a1a4cd4ddc8d81cb60a2e938b29d0c6410ac074d418760770954308041a360759a19370ac10a2e401770c28b4081ff407db0293a7e607c90008292b141d7100f175381f320609428a800a9531043ac1e27082bc1aeb3a9775681f29063f828f92ba07bf45ac017330d0ea101f246018fd0b42b9060882a000e31722cc0ef0f10a1e01ff50af0a2e428af062841d270748ca073ec28b3242cc1f2706efc18b57e107bcc1ebb682a3d95a743a042a3e72916c 0x49181b6b06dcdf80533806ac51e32e190a41863a21b04192195b863a056d0fb4007a0600aa94292f0ed0ea0c2af006b84406bbc287d0728c075f0790aa90292e16817f06aadea81aad06bb83b02e02aef07289eec58e5b6dd281fedb72904069c0aa84292b0a6d57e4287906bc81aa87a7dc74309041aa900dc8750439c182a071f44f0193aebfdc7a041b2496eb74a043fa596010135161d50a4b41d77075ec5d19fc197607bf448c4884c44d41b3f5eb0eca8580428770a1b01d340ec8658041a403729d41242826dca742904197b076c4cc02973065dc186207dd42f0197f069fc1d6b061d02923061d418efdc864290418713b25e8063b4ecc0083ec03c1a4e7fd060dc1c02a685ec0a6a828660ea0e512912d0a98018260b2061803e41cfc00dc213055a090759480a5cc2925076cc1d73074b41cff0ac882c83b71da010fec768041f23dca7329041ffe063b55902aa60a9c01dac0a4a029240a3e82926060fbb1d04241864a73b042cc1aac069d8186bda86429041b2d061acea8a90006109fd4182f0a0f82a97901ea806584296807da80181804060b8283d0eb1637f40a90671241200a3cc192b4b457c07cbc1beb1e543a0a1074a42a800c25b9003074e400c490008282f01b4c27ef060a418828380f70a4069fc1f2a00e1428370e50818ed063b028eb07bfc1e2b069f96f43dc0))) (cond (Nat.blt j 41) (cond (Nat.blt j 39) 0x42f5d0f70ac186dba4a042e81ce406bbc9e4192f0a8d3b7f29e8106dce5bb5d281069002e01f7b2e95e80a3f0007b07c06e0b706f07d0a6f81db40680a5d01dbe0a7886f41c7a0b21b22429fe0a7e829310a2d03b2a56011c1b33062fc1e2558187e075f45b018f7edfcb9a05fdc20bb07dd0eed0e44d0d8dfa000790b407816a076cc296b07fd419e410f901f2d4f300db873065b61d281064dc1ae65800760b10771e50aca41db00a5a04fc19f11db06be028b406c984d000a6dc70aaec2abd0a5943062dc1927070d5cfc00730a6d8180296c076d82b6907db0a182aba0a5902372064986d9cf800730ae076b418b6c7431090429640a1b07bc28626305bdfedc70904ef21b71d281001b82a82967076c418fefca742904293e076b01f6c62c5b91380a3b4ee4ae9df87b50c7082c1077c61b710e810a5b0006a1a01a10a88c29ad5c2963076b429b106c8c18af077d42063e8293b07da4183826606decfe060639c1d6d001a9c0690a5881dac0acfc1f6217407690293c33d7340679002a190c11ad00a9433041dae0ad941f787b11a90aab82938066cc438b06dc01b787e50ca181ab7a8642090400670a11640a1c06d418690bc3f37f90019419180660aaac2935075fc29371710dca838041afb06ac41ae606acdec83c81c740018d5075f429350a4ec1da90ad801f737ac17816d1a4 (cond (Nat.blt j 40) 0x41a65078881a252360a3a81b70074c8190187346d3fe95b874a041d25002f81df60a6d87a01e240aa34267c0c00bb0ad9028b707fcc18ad0738c29b9062c81e3f002e82b83dc1f621a513e0a6d01e2222dfedc329041f630f10a0a429f51332260ad888b47e819fc0a8068941fedfca732904186d6254670edb948042938424874dc3b0619370ec10a6c429b316e8f70ac1873dc2b04bd652e1ce81421073e800ee0b10ea7e306ccc8c81960078d418a8002c81dea07e1bc0a6a829f45c1ff22828ba063d01df007fe82afa0659026700c00a2ac1a29078d44f829b106cd419a61c00a20eb1790a6a01dee077d87bc7c41f41be05fb06e90fec1ec30e77e022622f076c01e30078d039819f60a6c0193f86dc73a05ee019ed07f8418af064f0186243c002803a41ff60abd81960843dc2b065bb6128106cc01ff800643230438618f70ac1064e429aa078b828a0062a81937060f50dc00a80a907c0aa0a7ac1fe907fbc29a1077bc2ba6077ac6cc1b610778c1da100a643005fd802a18dc1072fdfc020a5dc1fa52d994fa800a60a50a70797f41f30a49c297e077a02b7b072f06c01de00a5e0de41c600a3cc79c19f10d9903b729e01067f42f419ff06b002902942fc28c1c3e0a3c419ef0a0801dbe0a5d87941b34097bcfbc2f8306bcc1964133073a800a3076f429750a8dc1982ec00a1 0x428f3220078c41e3b07fdc29e90c18b347c18193a064ec193d064f000eb20293017e07eb9b06fe85dc1f34003a43e0700edca60450648c1d3e0a4b85f1907eb819f70edc868041a24003cc39836ab078d81ff20a79040a4b17658421a041feb07eed1e419390a8d419b02c1924002541f3607dd01a2d6b00a8d02836004b1423b1bb1c29fb078dc025d4c41081f3407dc81a2b0a8c828360a0c028f417c63b067f4296f065901c6c0a79800ee0e112a076e41a74078d429f90afa86f42ae222a2291f76a612500ba760041efa075f8be029e451cf50b01cba1a0225b87dc3b0418fa47a1761b83c19fa97da43a041f62065802a2a0a3c000eb1261b41b5381e231c28e507ebc1f2f0a0847cc1cf3061f82a2d182b330a6ec24780c192c064b4192f064b801251b31b416c17416b2300a0d01b6e074c81b6c121002f03a84902a7d065e07fc1f2f07eb47c4187c7381f0072a41976069841cf900dba7104197a060d81f7206da818f5a8dc74a040121247e81f2407ea81f2a1ee061e50901fe4070e90c01dae1670a7e11cc1962002dc39038c48081af071a46cd9f01bf507d9c1fef072acb9c1a200a89c1a6a0a7dc282b0a0945c41c7d6300a59003b619010718029ba14efc19f16273bd2f0071b818774220c282c42e517430a04193f078b4f7f30029bc10bbee3729e81002fc3843ec1fea)) (cond (Nat.blt j 42) 0x4293562452d01c0600a68c1f7e27906694297822606999bf9398d902864005e9022d229105302a3d0880abcc1a337240a1ace0177991790a4074a88a01a641b10aeb07a81ce0fed95490428a322c4501fe0a5ec7ed2ac186d2280f15335429bc005ddc0a4c81f3007fb02b3b3c2a280a5e94a14c01a621ed005d9559b2290dca738048901cb01ee0dba73804c8c5068fc20020a4c81f645240a89001294c4d9bb82861073f4bdc6ca74209057e41be0007e81cb753e7bc01416f1fe2223fe2c2ae8068a1be4abc2860061903068e878088c7c803fb6dc10a5bc016d2f2a753109048ac29fd67c072b429b0004c4b290345ac2b294271353731b71bc1e10a5a0293a2210a1d87fc7ea54e886c10b600fedb5041ca4072c01bba0a5b1de03b6586011eb47b521ea85329047b4183c1f74eb00eda8604a982fc29aa731a20b061f710e810a89c00c9f000c2b7b0050a9a001429f30040a8e800c2ba60020ae9c00f31200644429640a4e4c07cfc79c8e906b8064b81fe907cb529c29f70659c2a632893fc068b81a291c282506a984068b01ce10a7ff6a10ca410a0d8021d0d81065cc1c734a8003c0e35ad41fe64a40610a5841f3c237181a263ea0a8c29971cec10a3dc1e790a4d478c1a2a00531000453f70eb9518042aee1312223e5dc73109052e418eb003e43ac3e0221ac0907f851fc193f (cond (Nat.blt j 43) 0x1205076c828320a1f018f00750afa01d680a7802a722bc42f070902e990e010a0ac1d2da6dc74a0403b6990157a001f41e85c05f41f86e52267641c3606f0cb981d64374068ad0d9cd41b230678c28620a28bb7f29a815780779c1d291b406ffc007b1b7266081c341890a9b0007b17a1b60709c1c2507afc2a675b007e8c1cf73680a7e889c1c7307126a00fba45049941a003f6d08100dba410401691781b20721760aedc1a26061881bf90acac6b428b70709c28a3071ac3e43dc1afc0fe95380657b5d281006bc5988f82872071f029e5073b8ca425cc420108017308ba09c01c220f6001b458c6b0286f72823b073d48fc1e730c491af03d43b618e011a71304395a5224001bc5846a81bfb1a5734079cc193d5a40a8ec8901d2307dc41ceb23eedfeb8a0429ed001b01b45b05b84fc80709429a52335fc5a207ac45082a3d3630a1adcac9b44f41e711a3005b44f81a030a0d09b1c8dd0e886c1074c4006606a0651690a6b41fa82a3066bd3c0398286e067e41aef067dc00691a416a06513b0a6b01fa72a2066b82ae34a70ac8c193a075cc2863db8742904197a074b82a626ffc74d21b04282f073d53b401630662029a90a5f88b08a81a6c06ea03102b200a4f32e1d4a415310a8c400641360a5f08a81a6a17a0e00a1c0980c9000631610a5ec8a41a69315410a04014c40c1081f33 0x400c20ba0758800c7e0a9c00c82390031c1cbd0031f50a1b800c2d41ff500323b003108d801080658000c773a0031a70a1a800c2cd2a800c8e000cbb40082a650023800aa1af0ae2bd2b507fc828b80c29f10a799db01fec2742aa2ae0eb8638041ab363c16d36d5e2006a42a429c6ac2b079c1cb80a7f4aec2a31276074981bee067f44082c7f1c1ab2238074b89f4aa428f20a0070e5bc09b42aaa6260a8ac3e029018bc1600029c2ac29879832752b2075c428b507fbcae82a300a2943ae9ce010d3ac1e41ab0075d08d8197727b0a3c18901eb20a8a4fd818ba32513e0a10a20aaa000a51e40a80a92732b0075bcae02a2e070d41c611c3ae9d6010c20a9e01d72491fc01a80a31e2065d0ddc29f20a6c41d3f065d49e02a736210748c2a260068c6947841cb20a7dc1d2006fa0ad42a2b070c14ac2a720e97538065fae9281074801809d42a235fe006881f770a1f42ba2070b42a6f002886f42801f868c5d42841cdd070e9626c26b))))))

theorem ok : empty (outer blk 44 700 45 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 44 700 45 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1196 : CC8.value h 1196 = h 4 10 12 := CC8.value_turn h 4 10 12
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v632, v1674]
      cases h 2 7 8 <;> cases h 6 8 10 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v632]
      cases h 2 7 8 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1930]
      cases h 7 8 10 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1196]
      cases h 4 10 12 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H4 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_case2Proof
