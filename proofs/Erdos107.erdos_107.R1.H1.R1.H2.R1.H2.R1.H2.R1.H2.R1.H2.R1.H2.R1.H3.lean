import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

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
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  h 1 2 3 = true →
  ¬ (h 8 10 11 = true ∧ h 4 7 10 = true) →
  ¬ (h 8 10 11 = true) →
  h 4 7 8 = true →
  h 13 14 15 = true →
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
  ¬ (h 1 2 3 = true ∧ h 11 12 13 = true) →
  h 1 2 3 = true →
  ¬ (h 8 10 11 = true ∧ h 4 7 10 = true) →
  ¬ (h 8 10 11 = true) →
  h 4 7 8 = true →
  ¬ (h 13 14 15 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro p1 p2 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7
  by_cases c0 : g 13 14 15 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0
  exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 d7 c0

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1


namespace OMACombCase1


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2081 original clauses, 422
learned clauses, 14185 unit-propagation hints, max 86 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [N B D E,N O Q R], [P B D E], [N K M O,N F J M], [N K M O], [P F J K], [P R S T]]

private def sp0 : List (OrigSpec) := [
  .m3T A B D E, .m1F A B D F, .m1T A B D F, .m3F A B D F, .m3T A B D F, .m1T A B D I, .m3T A B D I, .m1F A B D J,
  .m2F A B D J, .m3T A B E F, .m2F A B E J, .m3T A B F G, .m1F A B F I, .m3F A B F I, .m1F A B F J, .m1F A B I J,
  .m1F A B J O, .m3F A B J O, .m2F A D E J, .m3F A D E J, .m1F A D F J, .m1F A D G K, .m3F A D J K, .m1F A D J O,
  .m2F A D J O, .m3F A D J O, .m3F A D K O, .m1T A E F G, .m3T A E F G, .m1F A E F J, .m3T A E G L, .m3T A F G L
]
private def sp1 : List (OrigSpec) := [
  .m2F A F J O, .m3F A F J O, .m3T A G I L, .m3F A J K M, .m3F A J K O, .m3F A J M O, .m1T B D E F, .m3T B D E F,
  .m1T B D E G, .m3T B D E G, .m3T B D E I, .m1T B D E J, .m3T B D E J, .m3T B D F G, .m2F B D F I, .m1F B D F J,
  .m3F B D F K, .m2F B D J K, .m3F B D J K, .m1F B D J O, .m2F B D J O, .m3F B D J O, .m3T B E F G, .m2T B E F I,
  .m1F B E I J, .m3F B F G I, .m3T B F G L, .m1F B F I K, .m2F B F I K, .m3F B F I K, .m2F B F J O, .m3F B F J O
]
private def sp2 : List (OrigSpec) := [
  .m3T B G I L, .m3T B I K M, .m3F B J K M, .m3F B J K O, .m3F B J M O, .m1F D E F G, .m3T D E F G, .m1F D E F I,
  .m2F D E F I, .m3F D E F I, .m1F D E F K, .m2F D E F K, .m2F D E F O, .m2F D E G I, .m3F D E G I, .m1F D E G L,
  .m1F D E G O, .m1F D E I K, .m2F D E I K, .m2F D E I O, .m3F D E I O, .m1F D E J K, .m2F D E J K, .m2F D E J M,
  .m2F D E J O, .m3F D E J O, .m2F D E J R, .m3F D E J R, .m2F D F G I, .m3F D F G I, .m2F D F G J, .m2T D F G L
]
private def sp3 : List (OrigSpec) := [
  .m3T D F G L, .m2F D F G M, .m2F D F I K, .m3T D F I K, .m2T D F I L, .m3T D F I L, .m1F D F I M, .m3F D F I M,
  .m1F D F J K, .m2T D F J K, .m3T D F J K, .m2F D F J O, .m3F D F J O, .m2F D F J S, .m3F D F J S, .m3F D F K M,
  .m2F D F K O, .m3F D F K O, .m2F D G I K, .m3T D G L Q, .m1F D I J K, .m2T D I J K, .m1F D I J L, .m2F D I K M,
  .m3F D I K M, .m2F D I K O, .m3F D I K O, .m2F D I K R, .m3F D I K R, .m2T D J K L, .m3T D J K L, .m1F D J K M
]
private def sp4 : List (OrigSpec) := [
  .m3F D J K M, .m3T D J K M, .m1F D J K O, .m3F D J K O, .m3T D J K O, .m1F D J K Q, .m3F D J K Q, .m2F D J K R,
  .m3F D J K R, .m1F D J L M, .m3F D J L O, .m1T D J M O, .m3F D J M O, .m2F D J O Q, .m2T D J O Q, .m1F D J O R,
  .m2F D J O S, .m3F D J O S, .m2F D K M O, .m3F D K M O, .m3F D K O Q, .m2F D M O R, .m1F E F G I, .m2F E F G I,
  .m3F E F G I, .m2F E F G J, .m2T E F G L, .m3T E F G L, .m1T E F G M, .m2T E F G Q, .m3T E F G Q, .m1F E F I K
]
private def sp5 : List (OrigSpec) := [
  .m2T E F I L, .m3T E F I L, .m1T E F J K, .m2T E F J K, .m2F E F J O, .m3F E F J O, .m1F E F J Q, .m2T E F K L,
  .m2T E F L M, .m2T E F O Q, .m1F E G I J, .m2F E G I K, .m3F E G I K, .m1F E G I L, .m1T E G I L, .m2T E G I L,
  .m3F E G I L, .m3T E G I L, .m3T E G I M, .m3T E G I Q, .m2T E G L Q, .m2T E I K L, .m3T E I K L, .m2F E I K M,
  .m2F E I K O, .m3F E I K O, .m3T E I M Q, .m2T E J K L, .m3T E J K L, .m3F E J K O, .m3F E J K Q, .m1F E J L M
]
private def sp6 : List (OrigSpec) := [
  .m3F E J L O, .m2T E J M Q, .m2T E J O Q, .m3T E J O Q, .m3T E K M Q, .m3T E K M R, .m3T E L M O, .m3T E L Q R,
  .m1F F G I J, .m3F F G I J, .m1F F G I K, .m2F F G I K, .m3F F G I K, .m1F F G I L, .m2F F G I L, .m3F F G I L,
  .m1F F G I M, .m2F F G I M, .m2F F G I Q, .m3F F G I Q, .m2F F G J K, .m2F F G J L, .m1T F G K L, .m1F F G L M,
  .m2T F G L Q, .m3F F G L Q, .m3T F G L Q, .m3T F I J K, .m1F F I J M, .m1T F I K L, .m3T F I K L, .m1T F I K M
]
private def sp7 : List (OrigSpec) := [
  .m2F F I K M, .m2T F I K M, .m3T F I K M, .m2F F I K O, .m3F F I K O, .m1F F I L M, .m2T F I L M, .m3F F I L M,
  .m2T F I L R, .m1T F I M O, .m2F F I M O, .m3F F I M O, .m3F F I M Q, .m3T F I M Q, .m2T F J K L, .m3T F J K L,
  .m1T F J K M, .m3T F J K M, .m1T F J K O, .m3T F J K O, .m3T F J K R, .m3T F J K S, .m1T F J L O, .m3T F J O Q,
  .m3F F J O S, .m3T F L M O, .m1T F L Q R, .m3T F L Q R, .m2T G I J K, .m3T G I J K, .m2T G I J L, .m2T G I J M
]
private def sp8 : List (OrigSpec) := [
  .m1F G I J Q, .m2T G I K L, .m1T G I K M, .m2T G I K M, .m3T G I K M, .m3T G I K Q, .m3F G I K R, .m1T G I L M,
  .m1T G I L Q, .m2T G I L Q, .m3T G I L Q, .m1T G I L R, .m2T G I L R, .m2T G I M O, .m3T G I M O, .m2T G I M Q,
  .m3T G I M Q, .m2T G I M R, .m3T G I M R, .m2T G I O Q, .m3T G I O Q, .m1F G I Q R, .m2T G I Q R, .m3T G I Q R,
  .m2T G J K L, .m3T G J K L, .m2T G J K R, .m1T G J L O, .m2T G J M Q, .m2T G J O Q, .m3T G J O Q, .m2T G K M R
]
private def sp9 : List (OrigSpec) := [
  .m3T G K M R, .m1T G K Q R, .m2T G K Q R, .m2T G L M O, .m3T G L M O, .m3T G L M Q, .m1T G L M R, .m3T G L M R,
  .m3T G L O Q, .m2F G L O R, .m1T G L Q R, .m3T G L Q R, .m2F G M O Q, .m2F G M O R, .m2F G M O S, .m2T G M Q R,
  .m2F G M R S, .m3F G M R S, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m2T I J K M, .m3T I J K M, .m1T I J K O,
  .m1T I J K Q, .m2T I J K R, .m2T I J K S, .m1T I J L Q, .m1F I J M O, .m2T I J M O, .m2T I J M Q, .m3T I J M Q
]
private def sp10 : List (OrigSpec) := [
  .m2T I J O Q, .m3T I J O R, .m2T I J O S, .m3F I J R S, .m1F I K L M, .m2F I K L M, .m1T I K M O, .m2F I K M O,
  .m3F I K M O, .m1F I K M Q, .m1T I K M Q, .m2T I K M Q, .m3F I K M Q, .m3T I K M Q, .m1T I K M R, .m2T I K M R,
  .m3T I K M R, .m2T I K O Q, .m3T I K O Q, .m1T I K O R, .m1F I K Q R, .m2T I K Q R, .m1F I K R S, .m1F I L M Q,
  .m1F I L Q R, .m2F I L Q R, .m2T I M O Q, .m3T I M O Q, .m2F I M O R, .m2T I M O R, .m2T I M Q R, .m3F I M Q R
]
private def sp11 : List (OrigSpec) := [
  .m3T I M Q R, .m2F I M Q S, .m3F I M Q S, .m2F I M R S, .m3F I M R S, .m3F I O R S, .m2F I Q R S, .m1T J K L O,
  .m1F J K M O, .m2F J K M O, .m3F J K M O, .m1F J K M Q, .m2F J K M Q, .m2T J K M Q, .m3F J K M Q, .m1T J K M R,
  .m2F J K M R, .m3F J K M R, .m3T J K M R, .m1F J K O Q, .m2F J K O Q, .m2T J K O Q, .m3F J K O Q, .m1F J K O R,
  .m2T J K O R, .m1F J K O S, .m2F J K O S, .m1F J K Q R, .m3F J K Q S, .m2F J K R S, .m3F J K R S, .m3F J K R T
]
private def sp12 : List (OrigSpec) := [
  .m2F J K S T, .m3F J K S T, .m1F J L M Q, .m2T J L O Q, .m2F J M O Q, .m3F J M O Q, .m1F J M O R, .m2F J M O R,
  .m2T J M O R, .m2F J M O S, .m3F J M O S, .m3T J M O T, .m2F J M Q R, .m3F J M Q R, .m2F J M Q S, .m3F J M Q S,
  .m2F J M R S, .m3F J M R S, .m3F J M R T, .m2F J M S T, .m2F J O Q R, .m3F J O Q R, .m2F J O Q S, .m3F J O Q S,
  .m1F J O R S, .m2T J O R S, .m3F J O R S, .m3F J O R T, .m2F J O S T, .m3F J O S T, .m2F K L M R, .m2F K L O Q
]
private def sp13 : List (OrigSpec) := [
  .m2F K L O R, .m2F K L Q R, .m2F K L R S, .m1F K M O Q, .m2F K M O Q, .m3F K M O Q, .m1F K M O R, .m3F K M O R,
  .m2F K M O S, .m3F K M O S, .m1F K M Q R, .m2F K M Q R, .m3F K M Q R, .m2F K M Q S, .m3F K M Q S, .m2F K M R S,
  .m3F K M R S, .m2F K M S T, .m2F K O Q R, .m3F K O Q R, .m3F K O R T, .m2F K O S T, .m3F K O S T, .m2F K Q R S,
  .m3F K Q R T, .m2F K Q S T, .m2T K R S T, .m1T L M O Q, .m2T L M O Q, .m3T L M O Q, .m1T L M O R, .m3T L M O R
]
private def sp14 : List (OrigSpec) := [
  .m3T L M O T, .m1T L M Q R, .m2F L M Q R, .m2T L M Q R, .m3T L M Q R, .m2T L M S T, .m2F L O Q R, .m3F L Q R S,
  .m2F M O Q R, .m1T M O Q S, .m2F M O Q S, .m2F M O Q T, .m1F M O R S, .m2T M O R S, .m2F M Q R S, .m2T M Q R S,
  .m3F M Q R S, .m2T M Q R T, .m3F M Q R T, .m3T M Q R T, .m2F M Q S T, .m3F M Q S T, .m2T M R S T, .m3T M R S T,
  .m2F O Q R S, .m3F O Q R S, .m2F O Q R T, .m3F O Q R T, .m2F O Q S T, .m2T O R S T, .m3T O R S T, .m1T Q R S T
]
private def sp15 : List (OrigSpec) := [
  .m2T Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L,
  .k5 A B D E Q, .k5 A B D F G, .k5 A B D F I, .k5 A B D F L, .k5 A B D G L, .k5 A B D I L, .k5 A B D I M, .k5 A B D J K,
  .k5 A B D J L, .k5 A B D J O, .k5 A B D K L, .k5 A B E F G, .k5 A B E F I, .k5 A B E F L, .k5 A B E G I, .k5 A B E G L,
  .k5 A B E G Q, .k5 A B E I L, .k5 A B E K L, .k5 A B E L Q, .k5 A B F G L, .k5 A B F G Q, .k5 A B F I K, .k5 A B F I L
]
private def sp16 : List (OrigSpec) := [
  .k5 A B F K L, .k5 A B F L Q, .k5 A B G I L, .k5 A B G K L, .k5 A B G L Q, .k5 A B I K L, .k5 A B J K L, .k5 A D E F G,
  .k5 A D E F I, .k5 A D E F L, .k5 A D E F Q, .k5 A D E K L, .k5 A D F G L, .k5 A D F I L, .k5 A D F I Q, .k5 A D F K L,
  .k5 A D F L R, .k5 A D G I L, .k5 A D G L Q, .k5 A D G L R, .k5 A D I K L, .k5 A D J K L, .k5 A E F G L, .k5 A E F G Q,
  .k5 A E F I L, .k5 A E F K L, .k5 A E F L Q, .k5 A E F M O, .k5 A E G I L, .k5 A E G K L, .k5 A E G L Q, .k5 A E G Q R
]
private def sp17 : List (OrigSpec) := [
  .k5 A E I K L, .k5 A E J K L, .k5 A E L M O, .k5 A F G K L, .k5 A F G L Q, .k5 A F I O Q, .k5 A F J K L, .k5 A F L M O,
  .k5 A G I K L, .k5 A G I K Q, .k5 A G I L Q, .k5 A G I Q R, .k5 A G K M Q, .k5 A G L M O, .k5 A G L Q R, .k5 A I J K L,
  .k5 A J K L Q, .k5 A J K M R, .k5 B D E F G, .k5 B D E F I, .k5 B D E F K, .k5 B D E F L, .k5 B D E F Q, .k5 B D E G I,
  .k5 B D E G L, .k5 B D E G M, .k5 B D E G Q, .k5 B D E G R, .k5 B D E I L, .k5 B D E I M, .k5 B D E J K, .k5 B D E J O
]
private def sp18 : List (OrigSpec) := [
  .k5 B D E K L, .k5 B D E K M, .k5 B D E K O, .k5 B D E L Q, .k5 B D E M Q, .k5 B D E O Q, .k5 B D F G K, .k5 B D F G L,
  .k5 B D F G M, .k5 B D F G Q, .k5 B D F I L, .k5 B D F I M, .k5 B D F I Q, .k5 B D F I R, .k5 B D F J S, .k5 B D F K L,
  .k5 B D F L O, .k5 B D F L R, .k5 B D F M O, .k5 B D G I K, .k5 B D G I L, .k5 B D G K L, .k5 B D G L O, .k5 B D G L Q,
  .k5 B D G L R, .k5 B D G M O, .k5 B D G M Q, .k5 B D G M R, .k5 B D G O Q, .k5 B D G Q R, .k5 B D I K L, .k5 B D I L Q
]
private def sp19 : List (OrigSpec) := [
  .k5 B D I L R, .k5 B D I M Q, .k5 B D I M R, .k5 B D J K L, .k5 B D J K M, .k5 B D J M Q, .k5 B D J O Q, .k5 B D J O T,
  .k5 B D K M R, .k5 B E F G L, .k5 B E F G Q, .k5 B E F I L, .k5 B E F K L, .k5 B E G I L, .k5 B E G K L, .k5 B E G L Q,
  .k5 B E G L R, .k5 B E G Q R, .k5 B E I K L, .k5 B E I L O, .k5 B E I L R, .k5 B E I M O, .k5 B E I M Q, .k5 B E I M R,
  .k5 B E J K L, .k5 B F G K L, .k5 B F G L M, .k5 B F G L Q, .k5 B F G L R, .k5 B F G M O, .k5 B F G M Q, .k5 B F G M R
]
private def sp20 : List (OrigSpec) := [
  .k5 B F G O Q, .k5 B F G Q R, .k5 B F I K L, .k5 B F I L Q, .k5 B F I L R, .k5 B F I M Q, .k5 B F I M R, .k5 B F I Q R,
  .k5 B F J K L, .k5 B F L Q R, .k5 B F L R S, .k5 B G I K L, .k5 B G I K M, .k5 B G I K Q, .k5 B G I L Q, .k5 B G I M Q,
  .k5 B G L M O, .k5 B G L Q R, .k5 B I J K L, .k5 B I M O Q, .k5 B J K L Q, .k5 D E F G L, .k5 D E G I Q, .k5 D E G L Q,
  .k5 D F G K L, .k5 D F G L Q, .k5 D F G M R, .k5 D F I K L, .k5 D F I L O, .k5 D F I L Q, .k5 D F I L R, .k5 D F I M O
]
private def sp21 : List (OrigSpec) := [
  .k5 D F I M Q, .k5 D F I M R, .k5 D F I O Q, .k5 D F I Q R, .k5 D F J K L, .k5 D F J M Q, .k5 D F J O Q, .k5 D F K M Q,
  .k5 D F K M R, .k5 D F K O Q, .k5 D G I K L, .k5 D G I K M, .k5 D G I L Q, .k5 D G I M O, .k5 D G I M Q, .k5 D G I O Q,
  .k5 D G I Q R, .k5 D G K M Q, .k5 D G K M R, .k5 D G L Q R, .k5 D I J K L, .k5 D I K M Q, .k5 D I K M R, .k5 D I K O Q,
  .k5 D I M O Q, .k5 D J K L O, .k5 D J K L Q, .k5 D J K L R, .k5 D J K M Q, .k5 D J K M R, .k5 D J K M S, .k5 D J K O Q
]
private def sp22 : List (OrigSpec) := [
  .k5 D J M Q R, .k5 D J M Q T, .k5 D J O Q R, .k5 D J O Q T, .k5 D K M R T, .k5 D L M O Q, .k5 D M R S T, .k5 E F G K L,
  .k5 E F G K M, .k5 E F G L O, .k5 E F G L Q, .k5 E F G L R, .k5 E F G M O, .k5 E F G M Q, .k5 E F G M R, .k5 E F G M S,
  .k5 E F G O Q, .k5 E F G Q R, .k5 E F I J M, .k5 E F I K L, .k5 E F I K M, .k5 E F I K O, .k5 E F I L O, .k5 E F I L Q,
  .k5 E F I L R, .k5 E F I M O, .k5 E F I M Q, .k5 E F I M R, .k5 E F I O Q, .k5 E F I Q R, .k5 E F J K L, .k5 E F J O Q
]
private def sp23 : List (OrigSpec) := [
  .k5 E F K M Q, .k5 E F K M R, .k5 E F K O Q, .k5 E F K Q R, .k5 E F L M O, .k5 E F L Q R, .k5 E F M Q R, .k5 E G I J K,
  .k5 E G I K L, .k5 E G I K M, .k5 E G I K R, .k5 E G I L Q, .k5 E G I L R, .k5 E G I M O, .k5 E G I M Q, .k5 E G I M R,
  .k5 E G I M S, .k5 E G I O Q, .k5 E G I O R, .k5 E G I Q R, .k5 E G K M Q, .k5 E G K M R, .k5 E G K O Q, .k5 E G L M O,
  .k5 E G L O Q, .k5 E G L Q R, .k5 E G L Q T, .k5 E G L R S, .k5 E G L R T, .k5 E G L S T, .k5 E G M O Q, .k5 E G M Q R
]
private def sp24 : List (OrigSpec) := [
  .k5 E G M S T, .k5 E G Q R T, .k5 E G Q S T, .k5 E I J K L, .k5 E I J K M, .k5 E I K O Q, .k5 E I K Q R, .k5 E I L Q R,
  .k5 E I M O Q, .k5 E I M Q R, .k5 E I M Q T, .k5 E I Q R T, .k5 E I Q S T, .k5 E J K M Q, .k5 E J K M R, .k5 E J K O Q,
  .k5 E J K Q S, .k5 E K M Q R, .k5 E K M Q S, .k5 E K M Q T, .k5 E K R S T, .k5 E L M O Q, .k5 E L M O R, .k5 E L M O S,
  .k5 E L M O T, .k5 E L O Q T, .k5 E L Q R T, .k5 E L Q S T, .k5 E L R S T, .k5 E Q R S T, .k5 F G K M Q, .k5 F G L M O
]
private def sp25 : List (OrigSpec) := [
  .k5 F G L M R, .k5 F G L O Q, .k5 F G L Q R, .k5 F G L Q T, .k5 F G L R S, .k5 F G R S T, .k5 F I J K L, .k5 F I J K M,
  .k5 F I J K R, .k5 F I J K S, .k5 F I K M Q, .k5 F I K M R, .k5 F I K O Q, .k5 F I L M O, .k5 F I L Q R, .k5 F I M O Q,
  .k5 F I M O R, .k5 F I M Q R, .k5 F I M Q T, .k5 F J K M Q, .k5 F J K M S, .k5 F J K M T, .k5 F J K O Q, .k5 F J K O T,
  .k5 F J K Q R, .k5 F J K Q T, .k5 F J K R S, .k5 F J K S T, .k5 F J M O Q, .k5 F J M O R, .k5 F J M Q R, .k5 F J O Q R
]
private def sp26 : List (OrigSpec) := [
  .k5 F J O Q S, .k5 F J O S T, .k5 F J R S T, .k5 F K R S T, .k5 F L M O Q, .k5 F L M O R, .k5 F L M O T, .k5 F L M R T,
  .k5 F L O Q T, .k5 F L Q S T, .k5 F L R S T, .k5 F Q R S T, .k5 G I J K L, .k5 G I J K M, .k5 G I J K S, .k5 G I J O Q,
  .k5 G I J O R, .k5 G I K M Q, .k5 G I K M R, .k5 G I K M S, .k5 G I K M T, .k5 G I K O Q, .k5 G I K Q R, .k5 G I K Q T,
  .k5 G I L M O, .k5 G I L O Q, .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q T, .k5 G I L R S, .k5 G I L R T, .k5 G I L S T
]
private def sp27 : List (OrigSpec) := [
  .k5 G I M O Q, .k5 G I M O R, .k5 G I M Q R, .k5 G I M Q T, .k5 G I M S T, .k5 G I O Q T, .k5 G I Q R T, .k5 G I Q S T,
  .k5 G I R S T, .k5 G J K L O, .k5 G J M O Q, .k5 G J M O R, .k5 G J R S T, .k5 G K M Q R, .k5 G K M Q S, .k5 G K M R S,
  .k5 G K O S T, .k5 G K Q S T, .k5 G K R S T, .k5 G L M O Q, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M R T,
  .k5 G L M S T, .k5 G L O Q T, .k5 G L Q R S, .k5 G L Q R T, .k5 G L Q S T, .k5 G L R S T, .k5 G M O S T, .k5 G M Q R T
]
private def sp28 : List (OrigSpec) := [
  .k5 G M R S T, .k5 G O R S T, .k5 G Q R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S,
  .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K O Q, .k5 I J K S T, .k5 I J L M O, .k5 I J M O Q, .k5 I J M O R,
  .k5 I J M O S, .k5 I J M Q R, .k5 I J O Q T, .k5 I J Q S T, .k5 I J R S T, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T,
  .k5 I K M R T, .k5 I K M S T, .k5 I K Q S T, .k5 I K R S T, .k5 I L M O S, .k5 I M O S T, .k5 I M R S T, .k5 I O R S T
]
private def sp29 : List (OrigSpec) := [
  .k5 I Q R S T, .k5 J O Q S T, .k5 J O R S T, .k5 J Q R S T, .k5 K M R S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M O Q S,
  .k5 L M O Q T, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q S T, .k5 L O R S T,
  .k5 L Q R S T, .k5 M Q R S T, .k6 A B D F I J, .k6 A B D F I M, .k6 A B D F J O, .k6 A B D F J R, .k6 A B D F J S, .k6 A B D F J T,
  .k6 A B D F K O, .k6 A B D F K R, .k6 A B D F M O, .k6 A B D G I J, .k6 A B D G I K, .k6 A B D I J S, .k6 A B D I J T, .k6 A B D I K O
]
private def sp30 : List (OrigSpec) := [
  .k6 A B D I M O, .k6 A B D J K M, .k6 A B D J K O, .k6 A B D J K R, .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J M O, .k6 A B D J M Q,
  .k6 A B D J M T, .k6 A B D J O Q, .k6 A B D J O R, .k6 A B D J O S, .k6 A B D J O T, .k6 A B D J Q S, .k6 A B D J R S, .k6 A B D J S T,
  .k6 A B D K M O, .k6 A B D K O S, .k6 A B D K R S, .k6 A B D K S T, .k6 A B D O Q R, .k6 A B D O R S, .k6 A B D O S T, .k6 A B E F I J,
  .k6 A B E F J O, .k6 A B E G I J, .k6 A B E J K S, .k6 A B E J M O, .k6 A B F G I J, .k6 A B F I J M, .k6 A B F I J O, .k6 A B F I J S
]
private def sp31 : List (OrigSpec) := [
  .k6 A B F I J T, .k6 A B F I L M, .k6 A B F I M O, .k6 A B F I R S, .k6 A B F J M O, .k6 A B F J O S, .k6 A B F J O T, .k6 A B F J S T,
  .k6 A B G I J S, .k6 A B J K M O, .k6 A B J K R S, .k6 A B J K S T, .k6 A B J M S T, .k6 A B J O Q R, .k6 A B J O R S, .k6 A B J O S T,
  .k6 A B J Q R S, .k6 A B J Q S T, .k6 A B O Q R S, .k6 A D E G I J, .k6 A D E J K O, .k6 A D E J K S, .k6 A D E K M O, .k6 A D F J S T,
  .k6 A D F K O S, .k6 A D I K M O, .k6 A D I M S T, .k6 A D J K M O, .k6 A D J K M Q, .k6 A D J K O R, .k6 A D J K O S, .k6 A D J K R S
]
private def sp32 : List (OrigSpec) := [
  .k6 A D J K S T, .k6 A D J M R S, .k6 A D J O Q R, .k6 A D J O S T, .k6 A D K M Q R, .k6 A D O Q R S, .k6 A D O Q R T, .k6 A E F G I J,
  .k6 A E F J M O, .k6 A E F J O S, .k6 A E F J O T, .k6 A E F J R S, .k6 A E F J S T, .k6 A E F O S T, .k6 A E G J R S, .k6 A E J K M O,
  .k6 A E J K R S, .k6 A E J K S T, .k6 A E J O S T, .k6 A F G I J S, .k6 A F J O Q R, .k6 A F J O S T, .k6 A F O Q R S, .k6 A F O Q R T,
  .k6 A G I J O T, .k6 A G I J R S, .k6 A G I J S T, .k6 A J K M O S, .k6 A J K M Q R, .k6 A J K M Q S, .k6 A J K M R S, .k6 A J K M S T
]
private def sp33 : List (OrigSpec) := [
  .k6 A J K O S T, .k6 A J K Q R S, .k6 A J M Q R S, .k6 A J O Q R S, .k6 A J O Q R T, .k6 A K M O Q R, .k6 A K O Q R S, .k6 B D F G I J,
  .k6 B D F I M Q, .k6 B D F J O S, .k6 B D F J O T, .k6 B D F J R S, .k6 B D G I J O, .k6 B D G I J R, .k6 B D I K M O, .k6 B D I K O R,
  .k6 B D I K O S, .k6 B D I K R S, .k6 B D I M O S, .k6 B D I O S T, .k6 B D J K M O, .k6 B D J K M Q, .k6 B D J K O R, .k6 B D J K O S,
  .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J M Q S, .k6 B D J M R S, .k6 B D J O Q R, .k6 B D J O R S, .k6 B D J O S T
]
private def sp34 : List (OrigSpec) := [
  .k6 B D J Q S T, .k6 B D K M O S, .k6 B D K O S T, .k6 B D O Q R S, .k6 B E F G I J, .k6 B E F G I K, .k6 B E F J M O, .k6 B E F J O R,
  .k6 B E F J O T, .k6 B E F J S T, .k6 B E F O R S, .k6 B E G I J S, .k6 B E G I M O, .k6 B E G K M O, .k6 B E J K M O, .k6 B E J K O R,
  .k6 B E J K O S, .k6 B E J K R S, .k6 B E J L Q R, .k6 B F G I J M, .k6 B F G I J O, .k6 B F G I J R, .k6 B F G I J T, .k6 B F G K M O,
  .k6 B F I J M O, .k6 B F I J S T, .k6 B F I K M O, .k6 B I K O S T, .k6 B I K Q R S, .k6 B J K M O R, .k6 B J K M R S, .k6 B J K M S T
]
private def sp35 : List (OrigSpec) := [
  .k6 B J K O S T, .k6 B J M Q R S, .k6 B J M Q R T, .k6 B J O Q R S, .k6 B J O Q R T, .k6 B K M O Q R, .k6 B K O Q R S, .k6 D E F G I J,
  .k6 D E F I J O, .k6 D E F I J R, .k6 D E F I J S, .k6 D E F I J T, .k6 D E F I L M, .k6 D E F I M O, .k6 D E F I R S, .k6 D E F J M O,
  .k6 D E F J O S, .k6 D E F J O T, .k6 D E F J R S, .k6 D E F J S T, .k6 D E F K M O, .k6 D E F K O S, .k6 D E F O R S, .k6 D E F O S T,
  .k6 D E G I J M, .k6 D E G I J O, .k6 D E G I J R, .k6 D E G I J S, .k6 D E G I J T, .k6 D E G I M O, .k6 D E G I R S, .k6 D E G J K S
]
private def sp36 : List (OrigSpec) := [
  .k6 D E G J R S, .k6 D E G J S T, .k6 D E G K M O, .k6 D E G K S T, .k6 D E G L M R, .k6 D E G L Q R, .k6 D E G M R S, .k6 D E I J O S,
  .k6 D E I J Q R, .k6 D E I J R S, .k6 D E I J S T, .k6 D E I K M O, .k6 D E I K R S, .k6 D E I K S T, .k6 D E I M O S, .k6 D E I M R S,
  .k6 D E J K M O, .k6 D E J K O S, .k6 D E J K Q S, .k6 D E J K R S, .k6 D E J K S T, .k6 D E J M R S, .k6 D E J O Q R, .k6 D E J O S T,
  .k6 D E J Q R S, .k6 D E J Q S T, .k6 D E K L Q R, .k6 D E K M Q R, .k6 D E K M Q S, .k6 D E K M R S, .k6 D E K O S T, .k6 D E L Q R S
]
private def sp37 : List (OrigSpec) := [
  .k6 D E O Q R S, .k6 D F G I J O, .k6 D F G I J R, .k6 D F G I J S, .k6 D F G I J T, .k6 D F G I K R, .k6 D F G I M O, .k6 D F G I O R,
  .k6 D F G I O S, .k6 D F G I R S, .k6 D F G J K O, .k6 D F G J K S, .k6 D F G K M O, .k6 D F G K R S, .k6 D F I K M O, .k6 D F I K O R,
  .k6 D F I K O S, .k6 D F I K R S, .k6 D F I M O S, .k6 D F I M Q R, .k6 D F I M Q S, .k6 D F I M R S, .k6 D F J O Q R, .k6 D F J O S T,
  .k6 D F K M O S, .k6 D F K O S T, .k6 D G I J M O, .k6 D I K M O Q, .k6 D I K M O S, .k6 D I K M Q S, .k6 D I K M R S, .k6 D I L Q R S
]
private def sp38 : List (OrigSpec) := [
  .k6 D J K M O R, .k6 D J K M O S, .k6 D J K M Q R, .k6 D J K M Q S, .k6 D J K M R S, .k6 D J K M R T, .k6 D J K M S T, .k6 D J K O Q R,
  .k6 D J K O S T, .k6 D J K Q R S, .k6 D J M Q R S, .k6 D J M Q R T, .k6 D J M Q S T, .k6 D J O Q R S, .k6 D J O Q R T, .k6 D K L Q R S,
  .k6 D K M O Q R, .k6 D K O Q R S, .k6 E F G I J O, .k6 E F G I J R, .k6 E F G I J S, .k6 E F G I J T, .k6 E F G I K M, .k6 E F G I K O,
  .k6 E F G I M O, .k6 E F G I Q R, .k6 E F G J Q R, .k6 E F G K M O, .k6 E F G L M R, .k6 E F G L Q R, .k6 E F G M R S, .k6 E F I J S T
]
private def sp39 : List (OrigSpec) := [
  .k6 E F I K M O, .k6 E F I L M R, .k6 E G I J M O, .k6 E G I J S T, .k6 E G L M R S, .k6 E G L Q R S, .k6 E J K M O R, .k6 E J K M O S,
  .k6 E J K M Q S, .k6 E J K M R S, .k6 E J M Q R S, .k6 E J O Q R S, .k6 E J O Q R T, .k6 E K M O Q R, .k6 E K M Q R S, .k6 E K M Q R T,
  .k6 E K O Q R T, .k6 F G I J M O, .k6 F G I J O Q, .k6 F G I J O S, .k6 F G I J Q R, .k6 F G I J Q S, .k6 F G I J R S, .k6 F G I J S T,
  .k6 F G I K M O, .k6 F G I K O S, .k6 F G I K R S, .k6 F G I K S T, .k6 F G I M O S, .k6 F G I M R S, .k6 F G I M R T, .k6 F G I O R S
]
private def sp40 : List (OrigSpec) := [
  .k6 F G I Q R S, .k6 F G K M R S, .k6 F I K M O S, .k6 F I K O S T, .k6 F I K Q R S, .k6 F I L Q R S, .k6 F I M O S T, .k6 F I M Q R S,
  .k6 F J O Q R S, .k6 F K L Q R S, .k6 F K M O S T, .k6 I J M Q R T, .k6 I K M O Q R, .k6 I K M O S T, .k6 I K M Q R S, .k6 I K M Q R T,
  .k6 I K O Q R T, .k6 I M O Q R S, .k6 J K M O Q R, .k6 J K M O R S, .k6 J K M O R T, .k6 J K M O S T, .k6 J K M Q R S, .k6 J K M Q R T,
  .k6 J K O Q R S, .k6 J K O Q R T, .k6 J M O Q R S, .k6 K L O Q R S, .k6 K L O Q R T, .k6 K M O Q R S, .k6 K M O Q R T, .j44 A G D F B E
]
private def sp41 : List (OrigSpec) := [
  .j44 A I B D E F, .j44 A I B D E G, .j44 A I D E B F, .j44 A I D E B G, .j44 A I D F B E, .j44 A J B D B F, .j44 A J B D E F, .j44 A J B D E G,
  .j44 A J B D E I, .j44 A J B D G I, .j35 A J B E F I, .j35 A J B E G I, .j35 A J D B E F, .j35 A J D B E I, .j35 A J D B F I, .j35 A J D B G I,
  .j35 A J D E F I, .j35 A J D E G I, .j35 A J D F G I, .j35 A J E B F I, .j35 A K D B F I, .j35 A K J B D F, .j35 A K J B D G, .j35 A K J B D I,
  .j35 A K J B E G, .j35 A K J B F I, .j35 A K J B G I, .j35 A K J D E F, .j35 A K J D F I, .j35 A K J D G I, .j35 A K J E G I, .j35 A K J F G I
]
private def sp42 : List (OrigSpec) := [
  .j44 A M D F E G, .j44 A M D J G I, .j35 A M J B F I, .j35 A M K B D J, .j35 A M K D E J, .j44 A O B D F J, .j35 A O B B D J, .j35 A O B E F J,
  .j35 A O D B E J, .j35 A O D B F J, .j35 A O D E F J, .j35 A O D G I J, .j35 A O F B D J, .j35 A O J B D F, .j35 A O J B D I, .j35 A O J B D K,
  .j35 A O J B D M, .j35 A O J B I K, .j35 A O J B I M, .j35 A O J D E K, .j35 A O J D F K, .j35 A O J D F M, .j35 A O J D I M, .j35 A O J D K M,
  .j35 A O J E F I, .j35 A O J E F K, .j35 A O J J K M, .j35 A O K B D J, .j35 A O K B J M, .j35 A O K D E J, .j35 A O K D J M, .j44 B I D E F G
]
private def sp43 : List (OrigSpec) := [
  .j44 B I D F E G, .j44 B J D E F I, .j44 B J D E G I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j44 B K D E F I, .j44 B K D E G I,
  .j44 B K D F F I, .j35 B K D E G I, .j35 B K J D F I, .j35 B K J D G I, .j35 B K J E G I, .j35 B K J F G I, .j44 B L F G D F, .j44 B L J K E F,
  .j44 B L J K F I, .j44 B M D F G L, .j44 B M D G E L, .j44 B M D I E G, .j44 B M D I E L, .j44 B M D I F L, .j44 B M D I G L, .j44 B M D J F I,
  .j44 B M D J F L, .j44 B M D K E G, .j44 B M D K E I, .j44 B M F I E L, .j44 B M F I G L, .j44 B M I K E G, .j44 B M I K E L, .j44 B M J K D G
]
private def sp44 : List (OrigSpec) := [
  .j44 B M J K F G, .j44 B M J K F I, .j44 B M J K G L, .j35 B M J F I L, .j35 B M K D I L, .j44 B O D E F J, .j35 B O D D J K, .j35 B O D E F J,
  .j35 B O D E K M, .j35 B O D G I J, .j35 B O D G I K, .j35 B O D G K M, .j35 B O D J K M, .j35 B O J D F I, .j35 B O J D F K, .j35 B O J D I K,
  .j35 B O J D I M, .j35 B O J D K M, .j35 B O J F G K, .j35 B O J F G M, .j35 B O J F I M, .j35 B O J F K M, .j35 B O J I K M, .j35 B O K D I M,
  .j35 B O K D J M, .j35 B O K F I M, .j44 B Q D M E I, .j44 B Q I M F G, .j44 B Q J M F G, .j44 B Q J O F G, .j35 B Q O D I M, .j35 B Q O D J K
]
private def sp45 : List (OrigSpec) := [
  .j35 B Q O D J L, .j35 B Q O D K M, .j35 B Q O E F M, .j35 D J E E G I, .j35 D J E F G I, .j35 D K F E G I, .j35 D K J E F I, .j35 D K J E G I,
  .j35 D K J F G I, .j44 D L F I E G, .j44 D L I K E F, .j44 D L I K F G, .j44 D L J K E F, .j44 D L J K E G, .j44 D L J K E I, .j44 D L J K E J,
  .j44 D L J K F G, .j44 D L J K F I, .j44 D L J K I K, .j44 D M F G E L, .j44 D M F I E G, .j44 D M F I E L, .j44 D M F K E G, .j44 D M F K E I,
  .j44 D M F K E L, .j44 D M F K G I, .j44 D M F K G L, .j44 D M G I E L, .j44 D M G K E I, .j44 D M G K E L, .j44 D M I K E G, .j44 D M I K E L
]
private def sp46 : List (OrigSpec) := [
  .j44 D M I K F G, .j44 D M I K G L, .j44 D M J K E F, .j44 D M J K E G, .j44 D M J K E I, .j44 D M J K E L, .j44 D M J K F G, .j44 D M J K F I,
  .j44 D M J K F L, .j44 D M J K G I, .j44 D M J K G L, .j35 D M I F G I, .j35 D M J E F I, .j35 D M J E G I, .j35 D M J E G L, .j35 D M J E I L,
  .j35 D M J F G I, .j35 D M K E F I, .j35 D M K E G L, .j35 D M K E I L, .j44 D O J K F G, .j44 D O J K F I, .j44 D O J K G M, .j44 D O J M F G,
  .j44 D O J M G L, .j35 D O E F I M, .j35 D O E I K M, .j35 D O E J K M, .j35 D O I E F K, .j35 D O I F K M, .j35 D O J E F I, .j35 D O J E F J
]
private def sp47 : List (OrigSpec) := [
  .j35 D O J E F K, .j35 D O J E F M, .j35 D O J E G I, .j35 D O J E G K, .j35 D O J E I K, .j35 D O J E I M, .j35 D O J E J K, .j35 D O J E J L,
  .j35 D O J E J M, .j35 D O J E K M, .j35 D O J F G I, .j35 D O J F G K, .j35 D O J F G M, .j35 D O J F I K, .j35 D O J F I M, .j35 D O J F K M,
  .j35 D O J G I J, .j35 D O J G I M, .j35 D O J G K M, .j35 D O J I K M, .j35 D O J J K M, .j35 D O K E I M, .j35 D O K E J M, .j44 D Q F M G I,
  .j44 D Q F M I L, .j44 D Q F O E F, .j44 D Q F O E G, .j44 D Q F O E I, .j44 D Q F O G I, .j44 D Q F O G M, .j44 D Q F O I L, .j44 D Q F O I M
]
private def sp48 : List (OrigSpec) := [
  .j44 D Q I K E L, .j44 D Q I M E L, .j44 D Q I M F G, .j44 D Q I M F L, .j44 D Q I M G L, .j44 D Q I O E G, .j44 D Q I O F G, .j44 D Q I O F K,
  .j44 D Q I O F L, .j44 D Q I O G K, .j44 D Q I O G L, .j44 D Q I O G M, .j44 D Q I O K M, .j44 D Q J K E L, .j44 D Q J K G J, .j44 D Q J M E G,
  .j44 D Q J M E J, .j44 D Q J M E L, .j44 D Q J M F G, .j44 D Q J M F I, .j44 D Q J M F L, .j44 D Q J M G L, .j44 D Q J O E F, .j44 D Q J O E G,
  .j44 D Q J O E I, .j44 D Q J O E J, .j44 D Q J O E L, .j44 D Q J O F G, .j44 D Q J O F I, .j44 D Q J O G I, .j44 D Q J O G L, .j44 D Q J O I J
]
private def sp49 : List (OrigSpec) := [
  .j44 D Q J O I K, .j44 D Q J O I L, .j44 D Q J O I M, .j44 D Q K M E G, .j44 D Q K M E I, .j44 D Q K M E L, .j44 D Q K M F I, .j44 D Q K O F L,
  .j44 D Q K O G I, .j44 D Q K O G L, .j44 D Q K O J K, .j35 D Q J F G I, .j35 D Q O E F J, .j35 D Q O E F K, .j35 D Q O E I M, .j35 D Q O E J K,
  .j35 D Q O E J M, .j35 D Q O E K M, .j35 D Q O F G I, .j35 D Q O F I M, .j35 D Q O F K M, .j35 D Q O G I K, .j35 D Q O I K M, .j35 D Q O J K M,
  .j44 D R G M E Q, .j44 D R I K E L, .j44 D R I K E Q, .j44 D R I L E Q, .j44 D R I M E L, .j44 D R I M E Q, .j44 D R J K E Q, .j44 D R J M E Q
]
private def sp50 : List (OrigSpec) := [
  .j44 D R K M E L, .j44 D R K M E Q, .j35 D R J E F Q, .j35 D R J E G I, .j35 D R J E G K, .j35 D R J E G Q, .j35 D R J E L Q, .j35 D R J F G I,
  .j35 D R J F G O, .j35 D R J F I K, .j35 D R J F I O, .j35 D R J F K M, .j35 D R J G L M, .j35 D R J G M Q, .j35 D R J I M Q, .j35 D R J J O Q,
  .j35 D R J K M Q, .j35 D R J M O Q, .j35 D R O E F J, .j35 D R O E G Q, .j35 D R O F I K, .j44 D S K O F J, .j35 D S J E J K, .j35 D S J F G O,
  .j35 D S J F G R, .j35 D S J F I O, .j35 D S J F I Q, .j35 D S J F K O, .j35 D S J F M Q, .j35 D S J F M R, .j35 D S J G M R, .j35 D S J I K O
]
private def sp51 : List (OrigSpec) := [
  .j35 D S J I L O, .j35 D S J I M R, .j35 D S J K M O, .j35 D S J K M Q, .j35 D S J K M R, .j35 D S J M Q R, .j35 D S K J K R, .j35 D S K O Q R,
  .j35 D S O F I M, .j35 D S O F I Q, .j35 D S O F K L, .j35 D S O F K Q, .j35 D S O F K R, .j35 D S O F M Q, .j35 D S O F M R, .j35 D S O J K M,
  .j35 D S O J K R, .j35 D S O J M Q, .j35 D S O J M R, .j35 D S O O Q R, .j44 E K I J G I, .j35 E K J F G I, .j44 E L I K F G, .j44 E L J K F G,
  .j44 E L J K F I, .j44 E M F I G L, .j44 E M F I I L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M I K F L, .j44 E M I K G L
]
private def sp52 : List (OrigSpec) := [
  .j44 E M J K F G, .j44 E M J K F L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M J F G L, .j35 E M K F G I, .j35 E M K F G L,
  .j35 E M K F I L, .j44 E O G M F L, .j44 E O J M F G, .j44 E O L M F J, .j35 E O J F G I, .j35 E O J F I K, .j35 E O J F I M, .j35 E O J F K M,
  .j35 E O J I K M, .j35 E O K F I M, .j44 E Q F O G I, .j44 E Q F O G L, .j44 E Q F O I L, .j44 E Q I M F L, .j44 E Q I O G L, .j44 E Q J M F L,
  .j44 E Q J M G L, .j44 E Q J M I L, .j44 E Q J O F G, .j44 E Q J O F L, .j44 E Q J O G L, .j44 E Q J O I L, .j44 E Q K M G L, .j35 E Q K F G L
]
private def sp53 : List (OrigSpec) := [
  .j35 E Q O F G L, .j35 E Q O F I K, .j35 E Q O F I L, .j35 E Q O F I M, .j35 E Q O F J M, .j35 E Q O F K M, .j35 E Q O G I J, .j35 E Q O J K M,
  .j44 E R F G L M, .j44 E R F G L Q, .j44 E R F I G L, .j44 E R F K G Q, .j44 E R F M G L, .j44 E R F M G Q, .j44 E R G I L M, .j44 E R G I L Q,
  .j44 E R G M F Q, .j44 E R G M L Q, .j44 E R G Q F L, .j44 E R I K F Q, .j44 E R I L F Q, .j44 E R I M F L, .j44 E R I M F Q, .j44 E R I M G L,
  .j44 E R I M G Q, .j44 E R I O F Q, .j44 E R I Q G L, .j44 E R J K G Q, .j44 E R J M F Q, .j44 E R J O F Q, .j44 E R J O G Q, .j44 E R K M F G
]
private def sp54 : List (OrigSpec) := [
  .j44 E R K M F L, .j44 E R K M F Q, .j44 E R K M G I, .j44 E R K M G L, .j44 E R K M G Q, .j44 E R K M O Q, .j44 E R L Q G I, .j35 E R J F L M,
  .j35 E R J G L M, .j35 E R J I L Q, .j35 E R J K L Q, .j35 E R J K M Q, .j44 E S K M G R, .j44 E S L Q F J, .j44 F L J K G I, .j44 F L J K G K,
  .j44 F L J K I K, .j44 F M I K G I, .j44 F M I K G L, .j44 F M J K G I, .j44 F M J K G L, .j44 F M J K I L, .j35 F M K G I K, .j44 F O J K G I,
  .j44 F O J K G L, .j44 F O J K G M, .j44 F O J K I M, .j44 F O J M G L, .j35 F O I G K M, .j35 F O J G I J, .j35 F O J G I K, .j35 F O J G I M
]
private def sp55 : List (OrigSpec) := [
  .j35 F O J G K M, .j35 F O J I K M, .j44 F Q I M G I, .j44 F Q I M G K, .j44 F Q I M G L, .j44 F Q I O G K, .j44 F Q I O G L, .j44 F Q I O G M,
  .j44 F Q J K G I, .j44 F Q J K G L, .j44 F Q J K I L, .j44 F Q J K I M, .j44 F Q J M G I, .j44 F Q J M G K, .j44 F Q J M G L, .j44 F Q J M I K,
  .j44 F Q J M I L, .j44 F Q J M M O, .j44 F Q J O G I, .j44 F Q J O G J, .j44 F Q J O G K, .j44 F Q J O G L, .j44 F Q J O G M, .j44 F Q J O I J,
  .j44 F Q J O I K, .j44 F Q J O I L, .j44 F Q J O I M, .j44 F Q J O K L, .j44 F Q J O K M, .j44 F Q J O M O, .j44 F Q K M G I, .j44 F Q K M G L
]
private def sp56 : List (OrigSpec) := [
  .j44 F Q K M I L, .j44 F Q K O G I, .j44 F Q K O G L, .j44 F Q K O I L, .j44 F Q K O I M, .j44 F Q M O G I, .j44 F Q M O I L, .j35 F Q J G L M,
  .j35 F Q J I K M, .j35 F Q O G I J, .j35 F Q O G I K, .j35 F Q O G K M, .j44 F R I K G Q, .j44 F R I M G L, .j44 F R I M G Q, .j44 F R J K G I,
  .j44 F R J K G L, .j44 F R J K G Q, .j44 F R J K I Q, .j44 F R J M G L, .j44 F R J M G Q, .j44 F R J O G L, .j44 F R J O G Q, .j44 F R K M G L,
  .j44 F R K M G Q, .j44 F R K O G L, .j44 F R K O G Q, .j44 F R K O I Q, .j44 F R M O G L, .j44 F R M O G Q, .j44 F R M Q I L, .j35 F R J G I K
]
private def sp57 : List (OrigSpec) := [
  .j35 F R J G I M, .j35 F R J G I O, .j35 F R J G I Q, .j35 F R J G K O, .j35 F R J G L M, .j35 F R J G L O, .j35 F R J G L Q, .j35 F R J I K O,
  .j35 F R J I K Q, .j35 F R J I L O, .j35 F R J I L Q, .j35 F R J I M O, .j35 F R J I M Q, .j35 F R J J O Q, .j35 F R J K L Q, .j35 F R J K M Q,
  .j35 F R J L O Q, .j35 F R J M O Q, .j35 F R M G I J, .j35 F R O G I Q, .j35 F R O I L Q, .j44 F S J K I Q, .j44 F S J K L M, .j44 F S J K L Q,
  .j44 F S J K Q R, .j44 F S J O G Q, .j44 F S J O M R, .j44 F S J Q I M, .j44 F S K M I R, .j44 F S K M L R, .j44 F S K O L Q, .j44 F S K Q G L
]
private def sp58 : List (OrigSpec) := [
  .j44 F S K Q I L, .j44 F S K Q L R, .j35 F S J G I J, .j35 F S J G I O, .j35 F S J G I Q, .j35 F S J G I R, .j35 F S J G J K, .j35 F S J G M O,
  .j35 F S J G M Q, .j35 F S J G M R, .j35 F S J G Q R, .j35 F S J I K O, .j35 F S J I K R, .j35 F S J I L Q, .j35 F S J I L R, .j35 F S J I M Q,
  .j35 F S J I M R, .j35 F S J I Q R, .j35 F S J K M O, .j35 F S J K M Q, .j35 F S J K M R, .j35 F S J M Q R, .j35 F S J O Q R, .j35 F S O G I K,
  .j35 F S O G I M, .j35 F S O G M Q, .j35 F T J G M R, .j35 F T J I K S, .j35 F T J I M R, .j35 F T J I O S, .j35 F T J K M S, .j35 F T J K O S
]
private def sp59 : List (OrigSpec) := [
  .j44 G Q I M K L, .j44 G Q I O K L, .j44 G Q I O K M, .j44 G R I K L M, .j44 G R I K L O, .j44 G R I K L Q, .j44 G R I L L M, .j44 G R I M L Q,
  .j44 G R I O L Q, .j44 G R I O M Q, .j44 G R J K L Q, .j44 G R K M L Q, .j44 G R K O L Q, .j44 G R L M O Q, .j35 G R I L O Q, .j35 G R I M O Q,
  .j35 G R J L O Q, .j35 G R J M O Q, .j44 G S I K L Q, .j44 G S I K L R, .j44 G S I K M Q, .j44 G S I M L R, .j44 G S I O L Q, .j44 G S I O L R,
  .j44 G S I O M Q, .j44 G S I O M R, .j44 G S J K L R, .j44 G S J K M R, .j44 G S J K Q R, .j44 G S K M L R, .j44 G S K M M R, .j44 G S K M Q R
]
private def sp60 : List (OrigSpec) := [
  .j44 G S K O L Q, .j44 G S K O M Q, .j44 G S K O M R, .j44 G S K O Q R, .j44 G S K Q L R, .j44 G S K Q M R, .j44 G S K Q Q R, .j44 G S M O L R,
  .j44 G S M O Q R, .j44 G S M Q L R, .j35 G S J L Q R, .j35 G S K O Q R, .j44 G T K R O Q, .j44 G T O S Q R, .j44 G T R S O Q, .j44 I O J K K M,
  .j44 I O J L K M, .j44 I Q J M M O, .j44 I Q J O K M, .j44 I Q J O L M, .j44 I Q J O M O, .j44 I R J K L M, .j44 I R J K L Q, .j44 I R J K M Q,
  .j44 I R J K O Q, .j44 I R J M L Q, .j44 I R J O K M, .j44 I R J O K Q, .j44 I R J O L Q, .j44 I R K M L Q, .j44 I R K M M Q, .j44 I R K M O Q
]
private def sp61 : List (OrigSpec) := [
  .j44 I R K O L M, .j44 I R K O L Q, .j44 I R K Q L M, .j44 I R M O L Q, .j44 I R O Q L Q, .j35 I R J K M O, .j35 I R J L M Q, .j35 I R J L O Q,
  .j35 I R J M O Q, .j44 I S J K L M, .j44 I S J K L Q, .j44 I S J K L R, .j44 I S J K M O, .j44 I S J K M Q, .j44 I S J K M R, .j44 I S J K Q R,
  .j44 I S J M K R, .j44 I S J O K M, .j44 I S J O K Q, .j44 I S J O K R, .j44 I S J O L Q, .j44 I S J O L R, .j44 I S J O M Q, .j44 I S J O M R,
  .j44 I S J O Q R, .j44 I S K M L Q, .j44 I S K M L R, .j44 I S K M M R, .j44 I S K M Q R, .j44 I S K O L Q, .j44 I S K O L R, .j44 I S K O M Q
]
private def sp62 : List (OrigSpec) := [
  .j44 I S K O M R, .j44 I S K O Q R, .j44 I S K Q L R, .j44 I S M O L Q, .j44 I S M O L R, .j44 I S M O Q R, .j44 I S M Q L R, .j35 I S J K M O,
  .j35 I S J K M Q, .j35 I S J K M R, .j35 I S J K O R, .j35 I S J L M R, .j35 I S J L Q R, .j35 I S J M O R, .j35 I S J M Q R, .j35 I S J O Q R,
  .j35 I S K O Q R, .j35 I S Q O Q R, .j44 I T J K O S, .j44 I T J S K R, .j44 I T J S M R, .j44 I T J S O R, .j44 I T J S Q R, .j44 I T M O L R,
  .j44 I T M O Q R, .j44 I T M S Q R, .j44 I T O S Q R, .j44 I T R S O Q, .j35 I T J K M R, .j35 I T J K M S, .j35 I T J K O S, .j35 I T J K Q S
]
private def sp63 : List (OrigSpec) := [
  .j35 I T J L Q S, .j35 I T J M O S, .j35 I T J M Q S, .j35 I T J O Q R, .j35 J Q O K M O, .j35 J R K M O Q, .j35 J R O K M Q, .j35 J R O M O Q,
  .j44 J S M O M Q, .j35 J S K M Q R, .j35 J S K O Q R, .j35 J S O K M O, .j35 J S O K M Q, .j35 J S O K M R, .j35 J S O K Q R, .j35 J S O L M R,
  .j35 J S O M O Q, .j35 J S O M Q R, .j35 J S Q O Q R, .j35 J S R K M O, .j35 J S R K M R, .j35 J S R O Q R, .j44 J T R S K R, .j35 J T M O Q R,
  .j35 J T O K M S, .j35 J T O K O S, .j35 J T O K Q R, .j35 J T O K Q S, .j35 J T O M Q S, .j35 J T S K M O, .j35 J T S K M Q, .j35 J T S K M S
]
private def sp64 : List (OrigSpec) := [
  .j35 J T S K O Q, .j35 J T S K O R, .j35 J T S K Q R, .j35 J T S M O S, .j35 J T S M Q R, .j35 J T S O Q R, .j44 K S M Q L R, .j35 K S O L Q R,
  .j35 K S O M Q R, .j35 K S R L Q R, .j35 K S R M O Q, .j35 K S R M Q R, .j44 K T O S Q R, .j44 K T Q S L R, .j44 K T Q S M O, .j44 K T R S L O,
  .j44 K T R S L Q, .j44 K T R S M O, .j44 K T R S O Q, .j35 K T Q O Q R, .j35 K T R M O Q, .j35 K T S M O Q, .j35 K T S M Q R, .j35 K T S O Q R,
  .j44 L S M O Q R, .j44 L S M Q Q R, .j44 L T M O Q R, .j44 L T O S Q R, .j44 L T R S O Q, .j44 M T R S O Q, .j44 M T R S O R, .j44 M T R S Q R
]
private def sp65 : List (OrigSpec) := [
  .j44 O T R S Q R
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.node (.leaf sp0) (.leaf sp1)) (.node (.leaf sp2) (.leaf sp3))) (.node (.node (.leaf sp4) (.leaf sp5)) (.node (.leaf sp6) (.leaf sp7)))) (.node (.node (.node (.leaf sp8) (.leaf sp9)) (.node (.leaf sp10) (.leaf sp11))) (.node (.node (.leaf sp12) (.leaf sp13)) (.node (.leaf sp14) (.leaf sp15))))) (.node (.node (.node (.node (.leaf sp16) (.leaf sp17)) (.node (.leaf sp18) (.leaf sp19))) (.node (.node (.leaf sp20) (.leaf sp21)) (.node (.leaf sp22) (.leaf sp23)))) (.node (.node (.node (.leaf sp24) (.leaf sp25)) (.node (.leaf sp26) (.leaf sp27))) (.node (.node (.leaf sp28) (.leaf sp29)) (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))))))) (.node (.node (.node (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36))) (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40)))) (.node (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))) (.node (.node (.leaf sp45) (.leaf sp46)) (.node (.leaf sp47) (.leaf sp48))))) (.node (.node (.node (.node (.leaf sp49) (.leaf sp50)) (.node (.leaf sp51) (.leaf sp52))) (.node (.node (.leaf sp53) (.leaf sp54)) (.node (.leaf sp55) (.leaf sp56)))) (.node (.node (.node (.leaf sp57) (.leaf sp58)) (.node (.leaf sp59) (.leaf sp60))) (.node (.node (.leaf sp61) (.leaf sp62)) (.node (.leaf sp63) (.node (.leaf sp64) (.leaf sp65)))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P M O S,P M Q R,P Q R S,P O S T,N M O Q],[k A A A,k A A B,k A A G,k A A L,k A A M,k E E D,k E G K,k A A F,k G B I,k G D B,k E J T,k A T Q,k I R T,k I S A,k E F K,k E I Q,k K A T,k G B D,k J S R,k G A E,k F I D,k J R M,k D A K,k D L B,k E S Q]), ([P J K S,P E G M,N J K M,P G L M,P A D J,P K S T,P D E J],[k A A J,k F A Q,k F M A,k G Q T,k I K T,k D F F]),
  ([P K O Q,N J K M,N F G L,P M Q R,P Q R S,P D F I,P A D J,P K S T,P D E J,N B F G,N M O S,N M O Q,P F G M,P J M O],[k A A A,k A A G,k A A J,k A A M,k A A O,k D K I,k D K K,k E E E,k A A F,k A A I,k K D F,k F E D,k G D F,k G I M,k I S G,k E A M,k J L E,k J L F,k K D S,k E D K,k D K R,k J T G,k A R E,k I B S,k I B R,k D G E,k B T E,k E O S]), ([N J K M,N F G L,P A B F,P O S T,P B F I,P M Q R,P D F I,P F G M,P Q R T],[k A A A,k A A G,k A A J,k A A L,k A A M,k A A O,k E E E,k E G L,k E L F,k A A I,k A T R,k B S R,k E S Q,k G E M,k G I R,k E S K,k K D D,k G D M,k K B F,k E F K,k K D R,k J S M,k K D T,k E E K,k E F D,k G F G,k F D Q]),
  ([N A B D,P E L Q,P K R S,N G I M,P G L R,P A B J,P O S T,P M S T,P I M O,N I J O,N I M Q,P I K M,P A B I],[k A A J,k A A L,k A A O,k A B B,k A B D,k B T E,k F A G,k I A R,k F A I,k G L Q,k J K B,k E T O,k E D K,k J O T,k I F G]), ([P A B D,P I K M,P A D J,P O S T,P M Q R,P Q R S,P I M O,N I M Q,N B F G,N K M S,N F G L,P B D J,P J M O,P D F I],[k A A A,k A A B,k A A G,k A A L,k E R D,k B E T,k E E D,k A R O,k B E S,k E O S,k B A R,k D G E,k D K G,k F O K,k J K O,k D K R,k I A S,k I B S,k E Q Q,k J T R,k D I M,k E R J,k G T T]),
  ([P I K M,P I L R,N I J O,N L Q S,N L Q R,P K R S,N G I M,P A B J,P O S T,P M S T,P I M O,N I M Q,P A B I,P A D J,P M Q R,P Q R S,N B F G,N F G L,P B D J,P J M O,P D F I,N I J T],[k A A A,k A A B,k A A L,k A A M,k A A O,k D K K,k J S L,k E L B,k D S M,k K E D,k J I Q,k K E B,k D K G,k A R E,k I R L,k E D K,k J K L,k J Q B,k I S Q,k B A F]), ([N I K M,N F G L,N D J K,P D F I,N B J K,N K M Q],[k A A G,k E E I,k E G R,k G J I,k G O F,k D G E]),
  ([N E L Q,P I K M,N L Q S,N L Q R,N I J O,N G I M,P A B J,P O S T,P M S T,P I M O,N I M Q,P A B I,P A D J,P M Q R,P Q R S,N B F G,N F G L,P B D J,P J M O,P D F I,N I J T,P E G I],[k A A A,k A A B,k A A O,k A R E,k D K K,k I R D,k E L E,k E D K,k B B K,k B M S,k K E E]), ([N F G L,N G M Q,N G K Q,N G I M,P O S T,P M S T,P I M O,N L Q S,P M Q R,P D F I,P E G I,P A B F,P B F I,P Q R T],[k A A A,k A A B,k A A G,k A A L,k A A O,k A B L,k D E O,k E E D,k E G K,k B S R,k A B O,k E S M,k E S O,k E S Q,k G E M,k E S K,k B R E,k B F L,k J R M,k D K K,k D K M,k K E A,k E T G,k F A J,k G D D,k D I T,k K E F,k J S L,k K E G,k K E D,k K E B,k B Q E,k E J S,k J L D,k B D R]),
  ([N D J O,P F L Q,N I M Q,N B D F,P A B D,P I M O,N K M S,P L R S,P I K M],[k A A A,k A A B,k A A L,k A A M,k B E T,k G T T,k A T O,k B E S,k A T M,k D I M,k D G O,k E Q Q,k G T O,k I A T,k J F L,k D G R]), ([N F I M,P A B F,P O S T,P M S T,P B F I,P M Q R,N L Q S,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B E T,k E E D,k E G K,k A A F,k A A I,k I R M,k B S R,k B E S,k A S K,k E S M,k E S O,k E S Q,k G E M,k G E T,k E S K,k G D M,k B R E,k B A R,k J R M,k E E O,k E F K,k E J T,k D K G,k D M Q,k D S I,k I S S,k I S T,k A M E,k B B O,k D K M,k A R R,k K E I,k I S A,k I T A,k F A J,k F B O,k G D D,k B E J,k E A G,k D I T,k I K E,k B B J,k E K L,k G O L,k D E S,k E J F,k B S T,k G O D,k G O K,k E S T,k E O S,k E R D,k E E I,k D T B,k J S L,k K E J,k E R J,k J Q B,k J T R,k A T F,k I D A,k D G R]),
  ([P A B F,P B F I,P M S T,P M Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E E D,k A A F,k A A I,k D L F,k I R M,k B S Q,k E S L,k E S Q,k G E M,k G E T,k E I F,k B S J,k B S R,k G D M,k E S R,k B S K,k E L M,k K D R,k E T A,k K D F,k E E M,k J S Q,k K E K,k E S S,k G F S,k B G E,k E I Q,k J R B,k F D S,k B G F,k I R T,k I T K,k A S S,k B B A,k F A J,k F B O,k B D E,k D T T,k G F G,k I K B,k E J F,k G O E,k F D O,k D E S,k E S T,k D F F,k G O D,k D S F,k I O I,k J Q I,k E K L]), ([P A B D,N K M R,P O S T,P M Q R,P Q R S,N I M O,N M O S,N E F I,P B F I,P J K M,N D F G,P J M O,P A D J,N A B F],[k A A B,k A A L,k A A O,k J R B,k A B E,k A A R,k A A T,k B G E,k F A J,k D S L,k E T G,k D B K,k D S B,k D I T,k G J Q,k G J F,k E R D,k D B L,k D S F,k I B T,k J R A,k J T R,k E K L,k E R J,k J D E,k G T O]),
  ([P G I Q,P J K M,P O S T,P B F K,P M Q R,P Q R S,N F J M],[k A A B,k A A G,k A A L,k G D D,k I T K,k J A M,k F I R,k J T R,k G M B,k A F S,k E T O,k D B D]), ([P J M Q,N I M O,N M O S,P D E K,P O S T,P A G I,P G I M,P E G I,P F I M,P D E F,P B F I,P M Q R,P Q R S],[k A A G,k A A J,k A A M,k B R Q,k F D S,k F I R,k F R I,k J R B,k J T R,k A A F,k I R T,k B R M,k J T F,k G F S,k G F R,k G K E,k G R K,k G R L,k G R Q,k B M L,k E M K,k G D D,k D S L,k B S T,k B M K,k G K T,k A A R,k K E M,k E R O,k D B L,k I J A,k I E D])
]
private def rs1 : List (List Lit × List Cid) := [
  ([N D J K,N J M Q,N F I L,P J M O,N A B F,N I Q R,P G I K,P E G I,P F I K,P D E F],[k A A B,k A A J,k G O E,k G O D,k D I T,k B S T,k D S L,k A A R,k E R D,k D B L,k I B T]), ([N I M O,N I K M,P O S T,P B F I,P M Q R,P Q R S,N A B F,N M O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B G D,k D L T,k E E O,k E I Q,k K D R,k B F A,k E A T,k E E D,k E G K,k A A F,k D S M,k I R M,k A F R,k A S S,k B B A,k I R T,k J R B,k E L M,k G I R,k K D F,k A F J,k G J D,k B J I,k F L Q,k E I J,k D K F,k I K B,k D E S,k F J O,k K E O,k B D E,k D E J,k D T T,k B D D,k K E Q,k I T Q,k K E R,k F A J,k F F A,k F R F,k G J B,k D A K,k I T M,k B E I,k E K L,k J Q M,k D S F,k G I T,k B T T,k E S J,k G E L,k I M G,k D K A]),
  ([N B D J,P E F I,P I L Q,N J M Q,P J M O,P I M O,N I K M,P D J K,P M S T,P D E J,P M Q R,P Q R S,P G L M,N A B F],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B R Q,k E A T,k E E D,k E G K,k B R M,k G I T,k G J B,k D A K,k I S A,k F A J,k F L Q,k F R D,k A B T,k D K F,k I K E,k J Q J,k B T T,k D B E,k E S J,k G E L,k F J L,k I M G,k J B L,k D K A,k E K L,k J Q I]), ([P E F I,P D J K,P Q S T,N J M Q,P D E J,N A B F,P M Q R,P I M O,N I K M,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B F A,k E G K,k A M E,k A A F,k A A I,k I R M,k B S Q,k B F O,k J L R,k B S J,k B S R,k B F M,k E J T,k E L M,k B S K,k K D R,k K D F,k E I J,k K E T,k A E S,k F F A,k E E T,k I R T,k I S A,k K B F,k K B J,k K D D,k D O M,k D A K,k E D S,k F F E,k F F S,k F F G,k F F I,k E F D,k I A D,k J B O,k J O O,k F E D,k F J D,k I M F,k B D D,k G M F,k D F F,k I D B,k I B O,k D D O,k D J R,k G E J,k E S G,k G I K,k G M K,k D R R,k F G A,k F J E,k D A B,k B S S,k I O S,k E Q J,k E G I,k D I F,k J O J,k B B K]),
  ([P D J K,N J M Q,N A B F,N I K M,P M S T,P M Q R,P I M O,P Q S T,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K F A,k B F A,k E G K,k A A F,k A A I,k D S M,k I R M,k B S Q,k D E T,k B F O,k J L R,k B S J,k B S R,k B F M,k E L M,k B S K,k D S I,k F J O,k K D R,k I S I,k K D F,k F R F,k E I J,k K B F,k I T Q,k E E T,k D S F,k F F A,k F R D,k G J B,k J Q I,k D A K,k E K L,k I T M,k B E J]), ([N G I K,P B I K,P O S T,P M Q R,P Q R S,N K O Q,N I K M],[k E I B,k E G R,k F I J,k K B F]),
  ([P K M Q,P J K O,P O S T,P B F I,P F I M,P M Q R,P Q R S],[k G D D,k K B F,k G K R,k F I Q]), ([N B J K,P B E I,P J K M,P M S T,P I L R,N I K M,N L Q R,N F J M,N J M Q,N A B F,P B J O,P O S T,P G I K],[k A A A,k A A B,k A A G,k A A M,k A A O,k B A L,k D B D,k G J L,k I R M,k E T O,k D A K,k I T M,k B E J,k D E M,k E K L,k A D S,k J Q B,k J Q I,k F D F,k K A F]),
  ([N E F I,N J M Q,P J M O,N A B F,N D J K,N I K M,P Q R S,P M S T,N L Q R,P O S T,P B F I,P M Q R,P I M O],[k A A A,k A A B,k A A G,k A A J,k A A M,k D S A,k A F E,k B F A,k D E T,k A A I,k D S M,k I R M,k A F L,k B F O,k F J O,k E I J,k A F K,k B F M,k I T K,k I T Q,k D S I,k D S F,k G M A,k G M G,k I S I,k F J D,k K F E,k K F D,k D Q K,k K F F,k F I O,k J Q K,k D T T,k K E R]), ([N K M Q,N E J K,N D J K,P E F I,N I K M],[k A A G,k A A J,k E E I,k E G R,k G O D,k I K B,k D E S]),
  ([N J M Q,N I K M,P M Q R,P M S T,P B F I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E L,k B F A,k E E D,k E G K,k A A F,k A A I,k D O A,k B S Q,k A R F,k G I R,k B S J,k B S R,k G D M,k A I M,k B S K,k E D B,k E G A,k E J T,k E L M,k K D R,k K E S,k K D F,k K F B,k G O O,k K F G,k A Q J,k D F Q,k A I D,k K F I,k B J K,k G D D,k I B M,k G R B,k I K R,k I S A,k B D K,k B T E,k D F B,k A A R,k F J E,k D B K,k D R L,k G R D]), ([P K M Q,N G M Q,P E G I,P J K S,P O S T,N A B F,P D E J,P M Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G D E,k K D D,k E G K,k A A F,k A A I,k F M A,k G D M,k E D B,k E G A,k E J T,k I K R,k I S A,k D F B,k D A K,k F J E,k G J B,k D R L,k F F I,k G K Q,k D D B,k G R B,k E T J,k B T E,k A B E]),
  ([N I K M,P B F I,P M Q R,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E L,k K F J,k E E D,k A A I,k D E D,k B S Q,k B L L,k G I R,k B S J,k B S R,k F I S,k F R J,k G D M,k K B A,k B L K,k B S K,k J T G,k J T R,k F I G,k F M F,k K E S,k F D B,k J R M,k I S O,k B B Q,k D T M,k B B O,k K F K,k B J L,k E E T,k A Q M,k A F S,k A K Q,k D B D,k K F I,k E T O,k D S I,k G M A]), ([P F G L,N D F L,N A B F,N K M S,N F K M,N D J K,N L Q R,N F K O,N K O R,N K M Q],[k A A B,k A A J,k A A O,k J D G,k J A O,k E K L,k E A G,k J F L,k G O L,k D B Q,k B S T,k A A R]),
  ([P D E F,N I M Q,P Q R S,N B J O,N A B F,N D J K,N L Q R,N K O R,N K M Q,P I K M,P M S T,N D J O,P E F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G S M,k B E T,k E E D,k E G K,k G O K,k A A I,k B G F,k G M D,k G T T,k A T O,k I R M,k B E S,k F J J,k F J E,k D T B,k B G E,k A T M,k B A R,k D B B,k D I M,k J S L,k D A Q,k D R E,k G L Q,k G M B,k I S K,k I A T,k D S Q,k J K O,k G S Q,k D R R,k K F M,k D A K,k G M J,k G M L,k G G S,k F D T]), ([P J M Q,N D J K,P M S T,N A B F,P I K M,P E F I,P O S T,P M Q R,P D E J,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F I S,k G B J,k G B O,k K B A,k B E T,k D D B,k D Q A,k E E D,k E G K,k G O O,k A A F,k A A I,k B G F,k G A F,k G B L,k I R M,k B S R,k K D O,k B F B,k B E S,k A B S,k F S O,k A Q J,k K D Q,k B G E,k J T R,k K D F,k A F S,k B A R,k D O I,k J R G,k J R M,k D F Q,k J R I,k F A T,k F B S,k D B D,k G T G,k G T T,k I L Q,k E T O,k D I M,k K F O,k G L Q,k B S S,k D E S,k D F B,k E Q J,k E Q M,k I K D,k I Q Q,k D I B,k J S L,k E D S,k E G I,k G T S,k I B A,k J K L,k D I F])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N D E F,N I J O,P O S T,P A D J,N K M S,N L Q R,N J M Q,P D E J,P J R S,P B D J,P J M O,P D G I,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k E D S,k B E T,k E G K,k A R O,k A E E,k B S S,k D F B,k B E S,k D G E,k E Q J,k E R D,k E R M,k B A R,k I B Q,k I D B,k I G E,k D I B,k A Q R,k D I F,k D G A,k B B K,k A I E,k I M E,k B A J,k E G I,k J K L,k J Q B,k G T S,k E R J]), ([P A B D,P F G Q,N J M Q,N F G L,P B D J,P J M O,N A B F],[k E R D,k A A R,k I B S,k D B K]),
  ([N F G L,N J M Q,P E F I,P I K M,P B D J,N A B F,P M S T,P Q R S,P O S T,P A D J,N L Q R,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D A K,k B E T,k E E D,k E G K,k A M E,k A R O,k J L O,k B S D,k G I O,k B E S,k F G T,k F I A,k F I B,k F I D,k B J G,k A G L,k B A R,k E M A,k J S K,k J S L,k K F R,k F J E,k D D D,k D R E,k D R J,k G E I,k F I E,k B D Q,k J K L,k J K O,k E J S,k E D K,k D R R,k G M K,k K F S,k E T K,k B T E,k G D Q,k J O Q,k F E M,k I F G]), ([N D J K,P I K M,P M S T,N A B F,P E F I,P O S T,P D E J,P M Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k G B O,k K F Q,k D D B,k D I T,k E E D,k A A F,k B G F,k F S Q,k G B L,k J L O,k I R M,k B S R,k D Q K,k B G E,k D A M,k B J G,k K D F,k F L Q,k F I F,k K F T,k B F O,k I K E,k B F M,k D E S,k F J F,k F J J,k F J L,k G O K,k J S L,k I T A,k D T B,k B E J,k E A G,k B B J,k E K L,k G O L,k E J F,k B S T,k F J M,k A A R,k A A T,k E R D,k K E J,k I D A,k E R J,k D B Q,k J Q B,k A T F]),
  ([P B F I,P M Q R,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K E L,k K F L,k B E T,k E A T,k E E D,k E G K,k A A I,k B S Q,k F I I,k B E S,k G I R,k B S J,k G B O,k D M J,k D R T,k B S K,k E E T,k K G A,k F L Q,k F A J,k F F A,k A B T,k G I T,k G J B,k D A K,k I K E,k B T T,k D B E,k G E L,k A G E,k D J S,k F L J]), ([N A B F,P J M O,P I L Q,P M Q R,P Q R S,P O S T,N K M Q,N B F I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D A O,k E L F,k E G K,k A F G,k A A I,k A T O,k D E D,k D S M,k I R M,k A R L,k J A Q,k A B J,k A T M,k D A S,k D A Q,k G I S,k G M B,k F L Q,k F I T,k I K E,k J A G,k D E S,k F D B,k F J O,k J T R,k I T Q]),
  ([P I K M,P E G L,N F I L,P F I K],[k A A B,k A A J,k A A L,k A A M,k F O M,k I S R,k D O A,k D G I,k G O G,k E Q A,k B S T]), ([N J M Q,N K M Q,P M S T,P O S T,P J K M,N M O S,N L Q R,N B F I,N F J M,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D O B,k I T M,k B E T,k A A F,k I R M,k B E J,k D L R,k E A G,k B E S,k E K B,k E I J,k E K L,k A O R,k D K S,k G K K,k I T Q,k D L A,k K G E,k J R A,k E G R,k J Q I,k F D O,k F R D,k K A F,k D I T,k G O E,k B S T,k E R K,k G T M,k D G I,k E Q E,k G F B,k J I M,k D O E]),
  ([P L R S,N F I L,P M S T,N A J K,P A B D,N K M Q,P F I M,N D J O,N I K M,P I L R,N M O S],[k A A B,k A A M,k J Q I,k J R A,k D O A,k G T M,k D G I,k E Q E,k G F B,k J I M,k D O E]), ([P G L R,P D G I,P Q R S,P M S T,N F M Q,N I K M,P A B D,N D J K,N D J O,N K M Q,N E K M,N F J O,P F G L,N M O R,N L Q R],[k A A B,k A A J,k A A L,k A A M,k A A O,k B G L,k E G R,k A R A,k J D B,k J D K,k B E J,k A A I,k A T O,k D S M,k B S D,k B G J,k B L F,k I M M,k I M O,k J A B,k J A O,k A T M,k B L S,k D F F,k D E S,k F D T,k G T O,k B L T,k G O E,k D B O,k F J T,k D T M,k G I B,k J G S,k G T R,k I A E,k J R B,k D T T]),
  ([N I L R,P A B D,N D J O,N F M Q,P I L Q,N M O Q,N K M Q,N B D I,N B F I],[k A A B,k A A J,k A A L,k A A M,k A A O,k B I F,k D I Q,k D L A,k A A I,k A T O,k E M Q,k I A F,k I D R,k J A Q,k J B D,k A T M,k F D T,k G T O,k G I B,k D B O]), ([P A B D,N A J K,P M S T,N K M Q,P F I M,N D J O,N M O S,N F J S,N F M Q,N M O Q,N B F I,P Q R S,N D J K,N E K M,N F J O,P F G L],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E B S,k B E T,k A A F,k A T O,k I R M,k B R M,k B E S,k K D F,k A T M,k B R K,k D K S,k E I J,k A S D,k I S R,k I S Q,k D Q B,k D O R,k G F E,k G F D,k K G J,k D I A,k K G I,k E K L,k J G M,k K G G]),
  ([P F G L,N B F I,P M S T,P O S T,P M Q R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B E T,k E G K,k A A F,k A A I,k D E D,k D L F,k I R M,k B S R,k B E S,k G D M,k D K S,k D R B,k E D B,k E J T,k K D R,k I S A,k K D F,k B J I,k G D D,k E I J,k B J G,k K G D,k A B M,k E T A,k K G F,k F D S,k F R I,k F T I,k J T R,k K B A,k A D T,k A K Q,k A L G,k A Q O,k E T B,k E T O,k E T E,k G A E,k D D B,k A K L,k A Q J,k I S R,k J I B,k J R M,k F A T,k D F Q,k E G R,k D L B,k G T G,k K G K,k B S T,k B T E,k B T S,k G O E,k G L R,k D T K,k D T M,k I E B,k I S O,k A R E,k J R A,k E D K]), ([N F J O,N D G I,P D E L,P Q R S,N K M Q,P I L R,N M O S,P G I M,P F G K],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I S O,k A A F,k A A I,k I S Q,k I R M,k J R A,k J R B,k K D F,k D E K,k D B R,k E D K,k D O Q,k A D B,k A R E,k I T S,k I E B,k F D T,k G I E]),
  ([N I K M,N K M Q,P M S T,P M Q R,P A B F,P O S T,P D E L,P Q R S,P I L R,N M O S,P F G K,N I M Q,P B D G,P B E G],[k A A A,k A A B,k A A G,k A A L,k A A M,k E G R,k B F A,k E L F,k D E D,k D L F,k E L Q,k A B M,k E T A,k E T G,k G J J,k D O M,k K G M,k E T B,k E T D,k J T R,k K A F,k I T K,k J Q K,k D O Q]), ([N K M Q,P D E L,P F I K,P I L R,P M Q R,P Q R S,P B D G,P O S T,P B D I,P M S T,P A B F,N M O S,P F G K,N I M Q,P B E G],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K G O,k E G K,k A A F,k D L F,k I R Q,k F E M,k G A F,k I S R,k J L O,k K D F,k D O I,k E T B,k B J G,k F E K,k J T R,k E T A,k J Q B,k I T O,k E D K,k I A Q,k A R E])
]
private def rs3 : List (List Lit × List Cid) := [
  ([N A B D,P M Q R,N M O Q,P Q R S,P O S T,P M S T,N B F I,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k K D R,k B E T,k E G K,k A F G,k A R L,k A R O,k A A F,k A A Q,k B S S,k B T E,k D E D,k B E S,k D A K,k D L A,k E D B,k F J E,k B A R,k D K S,k A A S,k A B A,k A M J,k D K G,k A D A,k G J M,k A M I,k A I O,k A J A,k D A E,k B T K,k B T L,k A E M,k G Q B,k G B E,k K G Q,k G D D,k K B F,k G R B,k I R T,k F A M,k E I Q,k I S I]), ([P I M Q,N I J Q,P Q R T,P M Q R],[k A A A,k A A B,k A A G,k A A O,k B F M,k E G K,k B S R,k K B A,k J R M,k G A E]),
  ([P K M Q,N F G L,N B F I,P M Q R,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B O K,k B E T,k A R L,k A A I,k B S Q,k B O J,k B E S,k B S J,k B S R,k F T O,k G D E,k G D M,k D K S,k B S K,k K B F,k D F R,k I R T,k G B A,k G A T,k F M M,k E I Q,k B F F,k K G S,k D L B,k D T M,k I L R,k I S I,k A M R,k F R F,k G D F,k A M I,k E I B,k D F F,k G O E]), ([P G I K,P E G I,N F G L,N D J K,N E J K],[k A A G,k A A J,k G O E,k I K B,k D F F,k A M J,k A M I]),
  ([P I K M,P A B D,N F I L,P F I K],[k A A B,k A A L,k A A M,k F O M,k I S R,k D O A,k D G I,k E Q A]), ([N D J K,P A B D,P M Q R,N F J M,N M O S,N K M Q,P F G K,P Q R T,N F G L,N B J K,N I K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q K,k B G L,k E G R,k K E F,k D I T,k A R L,k A R O,k B O B,k D O A,k B S R,k B G J,k A E J,k D G I,k F G M,k E Q A,k E Q D,k K I A,k I S Q,k J I B,k D T M,k D O R,k I S O,k J R B,k D T T,k I T K,k J B B,k F D S,k E Q I,k A D T,k I A E,k G F D,k D I A]),
  ([P M Q R,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K G B,k B E T,k E G K,k A A I,k D E D,k D L F,k D O A,k D S M,k I R M,k B S Q,k A F G,k B E S,k B S J,k B S R,k G D M,k B A R,k D K S,k B S K,k D K G,k K D R,k K G L,k A R L,k D A K,k K G R,k K G T,k A B M,k K I B,k E E T,k B F A,k E G R,k E T G,k E L M,k E T A,k K I D,k A E R,k A J F,k A K Q,k E Q R,k F A J,k F R D,k A E Q,k F R I,k J Q K,k D G E,k I T K,k G O A,k D T T,k F L Q,k G J A,k I K B,k A M J,k D J G,k A M I,k G E K,k D A E]), ([P J K M,N F G L,P G I K,P K M Q,P Q R S,P E G I,P D J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k F A K,k F F B,k B A L,k A A I,k G S J,k D S M,k G J A,k F M Q,k I O E,k I K B,k A M J,k D J G,k A M I,k G E K,k D A E]),
  ([P A B E,P B E F,P M R S,P Q R S,P D J K,P K S T,P I M Q],[k A A A,k A A B,k A A J,k A A M,k E E D,k A A I,k D S M,k E S E,k E S F,k G E K,k F A Q,k J O M,k J T I,k D S J,k J A I]), ([P A B D,P D F I,N J O Q,P F G Q,P Q R S,N F G L,P B D J,P D J K],[k A A A,k A A B,k A A J,k A A M,k E Q S,k E E D,k A A I,k E F D,k E O S,k F E D,k D G E,k G I J,k I D J]),
  ([N F I M,N J O Q,P Q R S,P I M Q,P E L R,N I Q R,N I M R,P A E F,P F G Q,N F G L,P B D J,P D J K],[k A A A,k A A B,k A A J,k B I O,k D M R,k D S J,k E E D,k A A I,k K I I,k G E I,k B R F,k B T E,k G D Q,k E E Q,k I F K,k G L Q,k G M M,k A B R,k E T S]), ([N E F G,N E G L,P D J K,P I M Q,N F G L,N G J K,P M R S,P K S T,P E G I,P Q R S],[k A A A,k A A B,k A A J,k A A M,k A A O,k D D D,k D J G,k D R J,k E G K,k A A I,k D S M,k K I G,k D A E,k G J A,k F F I,k J K I,k J K K,k J O M,k J O O,k J T I,k E D K,k D R R,k K I J,k I T J,k J A I,k G M O,k G G E,k E T S]),
  ([P B E G,N M Q S,P D G M,N J O Q,P G L Q,P E F L,N I M R,P A B D,P I M Q,P D E I,P Q R S,P K S T,P D J K,P E G I,P G I K],[k A A A,k A A G,k A A J,k A A M,k A A O,k A G L,k G J G,k B A L,k A A F,k A A I,k E Q K,k E R T,k G J A,k B S G,k I J E,k E Q S,k E R B,k B R I,k I E M,k E F D,k I S E,k E O I,k I Q B,k F E D,k J R S,k E G I,k G I J,k J K E,k I D M,k D I F]), ([N E G L,N F G L,P I M Q,P G L Q,P K S T,P D J K,P E G I,P G I K,P M R S,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A O L,k A O K,k B A L,k E E D,k A R K,k D F F,k A A I,k B S Q,k D F K,k A S A,k E T T,k F K K,k F K T,k G M T,k B S R,k A G L,k J S S,k J L J,k K I K,k A M D,k F J E,k I K B,k B S S,k D B G,k F M A,k E Q J,k J K J,k J K K,k J O M,k J T I,k D I K,k D I J,k A G Q,k K I L,k F M Q,k D J Q,k D J R,k I M T,k J K I,k I D E,k D L D,k E G I,k I Q B,k I E M,k E S A,k F B B,k A F B,k A D G,k G J B,k G E M,k D A K]),
  ([P A D E,P D E J,P Q R S,P E J O,P E J K],[k A A J,k A A M,k G I L,k F A A,k A A I,k E F D,k F E D]), ([N B F G,P I M Q,P Q R S,P D J O,P E G L,N I M R,P B F I,N A D E,N F G L],[k A A A,k A A B,k A A J,k D A K,k D K K,k E E D,k A A I,k G D S,k I Q E,k G E M,k I E M,k A D G,k F B B])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N F G L,N F I L,P D J K,P E G I,P G I K,P Q S T,P M S T,P K M Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k K I E,k B A L,k A A F,k A A I,k B S D,k E O R,k E D O,k B R F,k B S E,k K I F,k B Q O,k E F B,k I R T,k B Q T,k B O R,k E I S,k E D S,k K I M,k A M I,k I K T,k A M J,k A M R,k F G A,k F J E,k A E D,k B S S,k D G E,k G O A,k F M A,k J O M,k J T I,k I M K,k A I G,k K I O,k A I F,k F M Q,k I M T,k D L D,k K I Q,k G J B,k E Q S,k G I J,k E F D,k F E D]), ([N E F I,P F G L,N K M R,P K M Q,N J O Q,N I K M,N K M S,N B D O,N F I L],[k A A B,k A A M,k A A O,k D J J,k D S E,k D S F,k D S M,k J M L,k J Q I,k G L E,k E K L,k J A B,k B E J]),
  ([N F I L,P G I K,N I K M,P E G I,P D J K,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A O K,k K I E,k I K A,k E E D,k A A F,k A A I,k B S D,k A O J,k E M B,k E O R,k B R F,k B S E,k K I R,k B Q O,k E K A,k B Q T,k I S A,k E E M,k F A J,k F F A,k F R A,k F R D,k G S J,k I A A,k I F E,k F M Q,k F R L,k F B B,k F F T,k I O E,k K I S,k D K F,k I K B,k A M O,k G I T,k I O B,k B T T,k J D E,k G E L,k G G F,k E K L,k I M L,k J Q I,k D K A]), ([P G I K,P D J K,N I K M,P E G I,P Q S T,P M S T],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I E,k K I T,k A A F,k A A I,k D S M,k I R M,k E M B,k E O R,k B R F,k E I F,k B Q O,k I S B,k B Q T,k G S J,k I A A,k I F E,k E I J,k F M Q,k F R L,k F B B,k F F T,k I M S,k I O E,k J A G,k A M D,k D K F,k A O B,k G L E,k A O A,k B T T,k G G F]),
  ([P F I M,P D F I,P Q R S,P I M O,P I M Q,P E F I],[k A A J,k G S G,k I M T,k A A I,k F M Q]), ([P E O Q,N J O Q,P D E J,P Q R S],[k A A J,k A Q S,k A A I,k A Q T,k F M Q,k A I G]),
  ([N B F G,P B F I,P I M Q,N I M R,P Q R S,P D E J,P E J K,P D J O,P E F G,N J O Q,N G J K,N J K S,N F G L],[k A A A,k A A G,k A A J,k J K K,k A F I,k D A K,k D K K,k E E G,k E G M,k A A I,k D K R,k J K I,k G E M,k F J E,k I M I,k D L I,k A D G,k D F B,k K I O,k F B B,k I Q B,k G D S,k I E M]), ([P E F G,P D J O,P Q R S,P D J K,P I M Q,P D E J,N J O Q,N G J K,N F G L,N F I M,P M R S,P K S T,P F L M,N J K M],[k A A A,k A A G,k A A J,k A A M,k E G L,k A A I,k F J E,k B S S,k D F B,k I K R,k F M A,k J O M,k D L D,k K J E,k G J B,k E Q S,k G I J,k E F D,k F E D]),
  ([N E F G,N F G L,P D J K,P I M Q,N G J K,P M R S,P K S T,P E G I,P Q R S],[k A M J,k K I K,k A M I]), ([P D J K,N I K M,P E G I,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K I E,k K J A,k E G K,k A A F,k A A I,k I R M,k B S D,k E O R,k B A K,k B B A,k D L K,k D O J,k E G S,k E I A,k B R F,k E I F,k B S E,k E I S,k G I S,k F R B,k B O R,k B Q O,k E G B,k E I R,k E K A,k I S B,k B Q T,k I S A,k E D S,k K J G,k A M D,k F G A,k F J E,k F S A,k A E D,k B S S,k D F B,k D G I,k E Q J,k I K R,k K J B,k F M A,k B F I,k J F F,k J T I,k K J D,k K J F,k D G B,k I D M,k A I F,k D I F,k I M J,k J J T,k B A I,k E G I]),
  ([P E F G,N F G L,P Q R S,P D E K,P I L Q,N D J O,N G I K,P B E J,P O S T,P M R S,P F L M,N E J K,N I K M,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A L,k B B A,k E G S,k B F A,k B E T,k D D R,k E G K,k A R L,k A A I,k B A O,k B E S,k F G A,k F J E,k G D L,k A E D,k D F B,k E J I,k D G I,k I K M,k I K R,k B J F,k J T L,k G D F,k F B S,k E I B,k A Q G,k G T A,k G T L,k A Q F,k D F K,k G I O,k D K S,k I M L,k D A K,k F D T,k G D S,k G G T]), ([N B F G,N K O S,P E L M,N F G L,N D J O,P F G K,P D F I,P M R S,N F I O,N I O Q,N M Q R,N I K M,P B E G,N A J O,P I K O],[k A A A,k A A B,k A A J,k D A K,k D E B,k E E D,k A B K,k G G R,k G K L,k E A O,k I T E,k D K O,k J K S,k G T J,k D G E,k G O T,k E O S,k B T E]),
  ([P I K O,P E F I,P M R S,P B D J,P J S T,N A J O,P K M R,N B J O,N I K M,N M Q R,N B J Q,N E F G,P E L M,N F G L,N D J O,P D F I,N I O Q,N I J T,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A O,k B G D,k A M J,k D D D,k D J G,k G T L,k J S M,k E E D,k A A I,k E O R,k A M I,k G I F,k I R R,k E S E,k G B R,k D F F,k B A T,k D A E,k D R F,k K J K,k G L S,k J K S,k D R M,k G L T,k E A M,k G Q M,k A K I,k G L O,k A K G,k G D Q,k E R O,k G G O,k I J A,k G K G]), ([P E F I,P J S T,N D J K,P F G O,N G I K,P M R S,N F G L,N A J O,N B J O,N I K M,N M Q R,N E F G,N D J O,N I J T,P J Q S,P Q S T,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A O,k B B A,k E G S,k D D D,k D M B,k A G F,k B F A,k D I T,k E E D,k A A F,k A A I,k B S Q,k E O R,k G O D,k B A O,k G E I,k B R F,k B S J,k J S T,k E T R,k E D D,k E J J,k B S K,k K J L,k E E K,k G D F,k B J F,k G S A,k G R B,k D G E,k B T E,k E O S]),
  ([P D F I,P F I O,N G I K,N D J K,P Q R S,N D J O,P F I K],[k A A J,k G S B,k G T L,k A A I,k E I B,k G D F]), ([P J O Q,N G I O,P M R S,N M Q R,N F I M,N G I K,N D J K,N D J O,N F G L,N I K M,N E F G,N I J T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D O J,k A M J,k D D D,k B E T,k E G K,k A R L,k A A F,k A A I,k D O A,k D S M,k B S Q,k E O R,k A M I,k B E S,k A M Q,k B R F,k B S J,k F E A,k F J A,k J S T,k K B B,k J T S,k D F F,k D F K,k E D D,k B S K,k B D A,k F B K,k B B T,k J I D,k D R Q,k K J M,k D R T,k D S K,k K J O,k D G I,k G Q A,k G Q B,k E A O,k B T E,k E Q E,k E Q J,k G G L,k J I L,k I A L,k J K G,k D I J])
]
private def rs5 : List (List Lit × List Cid) := [
  ([N D F I,N G I O,P M R S,N F J O,N J O Q,P O S T,N M Q R,P D E G,N F I M,N I O Q,N F I L,P E L M],[k A A G,k A A J,k D O D,k D G J,k G Q A,k D M S,k G Q B,k A I L,k E A O,k B T E,k J A D,k E Q E,k D M I,k J I L,k J K G]), ([P D F G,N I J T,P O S T,P Q R S,N G I K,N E F G,N D J O,N J O Q,N D J K,P F G O],[k A A A,k A A B,k D Q S,k I D J,k G S A,k B A K,k D R R,k G D F,k B D G,k E I B,k B D F,k J S M,k D R E,k J K T,k G T J]),
  ([N F G L,N F I M,N I K M,N D J O,P Q S T,P E G I,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K I E,k K J I,k E E D,k E G K,k A R L,k A A F,k A A I,k D S M,k B S D,k B S Q,k E E R,k E O R,k D I T,k E E L,k B R F,k B S E,k B S J,k A E J,k A E K,k B I E,k B Q O,k E D D,k E G B,k B S K,k G O O,k B Q T,k A Q J,k D F Q,k A I D,k K I A,k K J J,k A M J,k D E S,k D R J,k A M I,k G S O,k D F F,k F K J,k F K K,k G S S,k J R O,k J S S,k K J Q,k B D A,k K J R,k B B T,k D R Q,k K J S,k D G E,k E O S,k B T E,k G O T,k I D I,k J A D,k A R E,k J L G,k E D K]), ([N F I M,N D J O,P E G I,P M S T,N I K M,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A S R,k K I E,k K J I,k K J T,k E G K,k A A F,k A A I,k D S M,k I R M,k B S D,k A T Q,k E O R,k D I T,k B R F,k E I F,k B S E,k A E K,k B Q O,k E D D,k E F L,k E G B,k E K A,k A T E,k B Q T,k G T F,k A S E,k I R S,k I S A,k I L B,k B J F,k D E S,k G D F,k G O D,k G S O,k D D F,k D S J,k I K G,k I K I,k J Q J,k D F F,k E A G,k D F K,k K A O,k G O E,k J A B,k A G L,k F B K,k E I B,k F D T,k J G G,k J I D,k G T L,k D G I,k G Q A,k G Q B,k E A O,k B T E,k E Q J,k G G L,k D I J,k I A L]),
  ([P B D F,P D G M,N F K M,P D E G,N F O Q,N M Q R,P F K O,N B J O,N A J O,P A B D],[k G L M,k G G L,k G Q D,k I A L,k E A O]), ([N B D F,P B E I,N D F I,N E G L,P F K O,N A J O,P E G I],[k A A B,k A A M,k G I Q,k A T O,k D A E,k A T M,k G E A,k D G O,k G I A]),
  ([P J O Q,P F K O,N M Q R,P D G I,N D F I,P E G I,P I M O,N D J O,P F I M,P M R S,P K M R,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E G K,k A R Q,k A A F,k A A I,k D S M,k I R M,k B S R,k B R F,k F E A,k F J A,k F T K,k K B B,k E I F,k E D D,k E K A,k I L M,k D E T,k F J T,k G S Q,k J G G,k J G Q,k J I A,k J I D,k I K K,k I K L,k D F F,k D F K,k G T B,k D K E,k K K D,k G L M,k G Q F,k B T E,k E Q J,k K K B,k D I J]), ([P F J O,N D J O],[k A A B,k A A M,k A J J,k D O A,k A J K]),
  ([P D E G,P E G M,N D F O,N F O Q,P A B D,P M R S,N G Q R,N M Q R,N I K M,N D J K,P E G I,N D J M],[k I A I,k G Q M,k G Q T,k G O E,k G R L,k D J R,k E G S,k E I S,k F D M,k I A O,k G F E,k G J T]), ([P A B D,N A J O,N D J O,P B D F,N I K M,P E G I,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k G G L,k K I E,k K J I,k K K A,k B F A,k E G K,k A A F,k A E E,k A A I,k A T O,k D O A,k I R M,k B S D,k E O R,k D I T,k A R Q,k E L R,k G O K,k B R F,k A T M,k E Q D,k E Q E,k B S E,k E R E,k B Q O,k E K A,k E L O,k A O E,k J I D,k J I I,k J I K,k B Q T,k A E B,k D F Q,k I A G,k B E O,k B I M,k E I J,k A I D,k A O G,k I A M,k D G B,k A G K,k I L S,k I M A,k D O Q,k D F K,k E Q J,k I A J,k D I J,k D I L,k I A L,k E A O,k K K G,k D F F,k I K O,k I K T,k I L T,k I Q I,k A G S,k A D T,k A J T,k E K L,k G F B,k G F E,k G Q I,k D I Q,k J I M,k J Q I]),
  ([N A B D,N D F I,N M Q R,P F I M,P E G I,N D J O,P M R S,P Q R T,N I K M,N D J K],[k A A J,k A A L,k A A M,k A A O,k K K F,k B S T,k B T A,k A A I,k B S R,k G O E,k A G L,k G D M,k B B A,k E G S,k E I Q,k E I S,k I S I,k J A I,k G D F,k K K E,k J B A]), ([N D F I,P B D F,P E G I,N D J O,N I K M,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K F,k K I E,k K J I,k K K A,k B F A,k A A F,k A E E,k A A I,k D O A,k I R M,k B S D,k B S Q,k E O R,k G O K,k B R F,k B S E,k B S J,k B Q O,k E L O,k K K J,k B S K,k B Q T,k A L K,k E Q D,k K K I,k E I J,k J G Q,k F D T,k B I M,k I T S,k J A G,k J A I,k D O Q,k A M Q,k D M M,k E I S,k D F K,k G R G,k G R L,k G T R,k I D F,k G D B,k D F F,k J R A,k I Q I,k E K L]),
  ([P B D F,N D J O,P E G I,N I K M,P Q S T,P M S T],[k A A J,k K I E,k K J I,k K K A,k K K K,k E O T,k F E F,k B S T,k E I S,k G O E,k B B A]), ([P D E G,P F I M,N M Q R,P E G I,N D J O,P M R S,P Q R T,N I K M,N D J K],[k A A J,k A A M,k A A O,k A G M,k K K F,k G O E,k A A I,k B S R,k A G L,k B B A,k E G S,k B R F,k E I S,k E I R,k J A I,k G T M,k I S I,k K K E,k G D F,k J B A]),
  ([P F I L,N D J O,P E F K,P I L Q,N K O Q,N E K M],[k A A B,k A A G,k A A J,k A A M,k J A T,k A A F,k I R M,k G S Q,k E I F,k D E T,k I L F]), ([N D J O,N I K M,P E G I,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I E,k K J I,k K K A,k K K L,k B F A,k A A F,k A A I,k A T O,k I R M,k B S D,k B S Q,k E O R,k D I T,k A S S,k B R F,k A T M,k B S E,k B S J,k A E K,k B Q O,k E K A,k E L O,k D G O,k K K M,k B S K,k G O O,k B Q T,k G T O,k D F F,k A Q J,k E I J,k I K K,k D F Q,k A I D,k G T G,k I K T,k B J F,k G D B,k G D F,k K K O,k D G I,k G T L,k G T M,k E I B,k I K B,k K I A,k D E S,k G O D,k G S Q,k D S F,k J A S,k J R A,k B E J,k E K L])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N D E G,N F I L,N D J K,N F J O,N I K M,P Q S T,P M R S,P K M Q,P D J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k D D B,k D I T,k E G K,k A A F,k B S T,k D F F,k A A I,k B S Q,k A D G,k A E K,k I S L,k E R J,k G D M,k F B D,k G O O,k E J T,k A Q J,k D F Q,k A I D,k I E R,k I K T,k J T L,k E E J,k E G S,k I Q T,k I K B,k E K L,k D E S,k J Q B,k G O D,k D S F]), ([P D E G,N D J K,N J O Q,N M Q R,P F L M,P E L M,P G L M,N J O S,P M R S,P Q R S,N I K M,N D O Q,P E G I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A G M,k G O E,k B E T,k E G K,k D O A,k G O M,k B B A,k E G S,k B E S,k E T T,k F K G,k J T L,k A Q B,k J Q E,k G Q T,k G R B,k I S A,k D B J,k B B S,k E A O,k B T E,k A I D,k B B R,k I K R,k D B G,k F J E,k D R M,k G R D,k J A D,k D G E,k E Q A]),
  ([N I K M,P E G I,P Q S T,P M S T],[k A A B,k A A G,k A A J,k A A M,k A A O,k K I E,k K J I,k K K Q,k A A F,k A A I,k A T O,k D O A,k I R M,k B S D,k B S Q,k E M B,k E O R,k D D B,k D I T,k B R F,k A T M,k B S E,k B S J,k F R M,k A D G,k A E K,k B Q O,k E D D,k E G B,k E K A,k B S K,k F B B,k G O O,k B Q T,k F A T,k A Q J,k E I J,k K K S,k D F Q,k B S T,k D F F,k A I D,k I E R,k E R K,k I K T,k J T L,k K A F,k E E J,k E G S,k I Q S,k I Q T,k I K B,k E J F,k E K L,k D E S,k J Q I,k G O D,k D S F,k G O R,k J A G,k E Q A,k D G L,k D G O,k J F K,k I F A]), ([P F I L,P D F K,N M Q R,P F G L,P E G L,N D O S,P M R S,N B O Q,P D E F,N M Q S,P I K M,N F O Q,P F L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B R O,k A T B,k E L D,k E L E,k A A I,k I R M,k A S Q,k I J I,k I J T,k A J O,k F K A,k I F A,k I J M,k D J K,k K B D,k E I L,k E K L,k J D M,k I O K,k G M S]),
  ([P E F I,P F G L,N M Q S,P I K M,N J O Q,N J O S,P M R S,P D E F,N D J M],[k A A A,k A A B,k A A O,k G R K,k E E D,k E L D,k F J F,k J L S,k J Q E,k K B D,k J B L,k E K L]), ([P D E F,N D O S,P E G L,N M Q R,P M R S,N B O Q,N M Q S,P I K M,N F O Q,P F L M,P A B D,N J O Q,N J O S,N D J K],[k A A A,k A A B,k A A L,k A A M,k B E T,k D I T,k G O K,k J L O,k A T O,k D O A,k B E S,k A M I,k B J G,k A T M,k E R D,k K L B,k D R T,k I S R,k K G E,k E Q A,k K L A,k D G O]),
  ([P D J O,N D J K,N M Q R,P I K M,P M R S,P A B D,P E G L,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k A L A,k B E T,k D D B,k D I T,k D Q J,k E G K,k A A F,k A A I,k B G F,k B S Q,k E O R,k B J G,k B E S,k A B E,k A D G,k A E J,k A E K,k A F B,k E R G,k E R J,k E R K,k G G D,k G G K,k B R F,k B G E,k B S J,k E R D,k F T R,k F B B,k A B I,k G O O,k E T S,k F D D,k E G B,k B S K,k D Q Q,k B F B,k A Q J,k E S D,k K A K,k F B O,k D F Q,k K L D,k D E S,k D E T,k F R S,k F S F,k I K E,k F S Q,k J L S,k J Q E,k E I S,k D K S,k E B R,k K B D,k F A D,k E E A,k K I Q,k I Q E,k G I O,k I E M]), ([N D J K,P E G R,P E G L,P A B D,P I K M,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I E,k B E T,k D I T,k D Q A,k E E D,k E G K,k G O L,k A A F,k A A I,k G A F,k A T O,k I R M,k B S D,k E O R,k B E S,k A E K,k A E G,k B R F,k A T M,k B S E,k B A R,k D O I,k G O O,k B Q O,k K L E,k D I B,k A Q J,k B Q T,k G T Q,k G T T,k K K F,k G T S,k D F Q,k D I M,k I S R,k E J L,k G T G,k E Q L,k E Q M,k D M J,k J L S,k J R G,k J R O,k J S L,k E O S,k F D T,k I Q T,k I R K,k D G O,k G G M,k E K L,k E E B,k G T O,k I Q O,k J F L,k D E S,k D G R,k G O I,k I B F,k D T B]),
  ([N F J O,N J O Q,P I K M,N M Q R,P F G K],[k A A A,k A A B,k A A G,k A A L,k E G K,k I S Q,k I S L,k E J L,k J L S]), ([N K M Q,P D J M,P M R S,N F J M,P A B D,P O S T,N B D F,P B G K,P F G K,N M Q S,N M Q R],[k A A A,k A A B,k A A L,k A A O,k E J M,k E L D,k F O K,k G L J,k K B D,k D G E,k E S D,k E K L,k I J S,k J B T]),
  ([N D E G,P I K M,P Q S T,P M S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I E,k B E T,k D Q A,k E G K,k A E G,k B S T,k D F F,k D F J,k A A I,k G A F,k J L O,k D L F,k D S M,k I R M,k B S D,k B S Q,k E O R,k B E S,k K L F,k D G T,k B J G,k B S E,k B S J,k B A R,k D E F,k D L J,k A K A,k A K T,k E Q S,k F Q I,k B S K,k G S I,k F R L,k A E O,k G J B,k B F B,k E L R,k F M Q,k D K G,k A K Q,k F A J,k I O A,k F R K,k G E O,k D A T,k K L I,k I F D,k J L S,k F B B,k G G J]), ([P A B D,N G Q R,N E K M,N K M R,N I O Q,N M Q S,P E G I,P K M Q,P G L Q,P D E G,N G M R,P D F I,N A J O,P B D I,P D G I],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k G G M,k E E D,k E G K,k A T O,k I B B,k I B I,k E O S,k E Q J,k A T M,k D J R,k D I F,k D I J,k D G O,k E S G,k I B J,k G S L,k J L G,k J D E,k E G I,k D G E,k I O S,k I B D,k D A B,k D R R,k F G A]),
  ([P K M Q,N M Q S,N K M R,N I O Q,P E G I,P D E G,N K M S,P Q R S,P M R S,N L Q R,P G L M,P I K M,P J L O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A G M,k B E T,k E G K,k A A I,k J L O,k D E D,k A G L,k F L J,k B E S,k E T T,k F K G,k A Q D,k J L S,k A Q B,k F D A,k F D T,k F I T,k F R L,k D B J,k I S R,k A K T,k A L I,k G S S,k G T T,k G T G,k D M J,k D R T,k G O L,k A K L,k J I S,k D I M,k E A G,k J K M,k J K O,k K L K,k B S S,k B T E,k B T S,k F J E,k G S M,k G L R,k I T D,k I F Q,k D R J,k E D K,k J K L]), ([N A B D,P I M Q,N B O Q,P E L R,N I M R,P E G I,P A E G],[k A A J,k G D R,k B T E,k G M M,k I F K]),
  ([P E G I,P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I E,k K K T,k B E T,k E G K,k E L D,k A A F,k A A I,k D O A,k I R M,k B S D,k B S Q,k E O R,k B G F,k K L J,k B E S,k J L Q,k B R F,k B S E,k B S J,k B G E,k A G M,k E T T,k F K G,k F K J,k F K K,k B A R,k B Q O,k E K A,k B S K,k F K L,k F L J,k J R G,k J R O,k J S L,k B Q T,k E I S,k A Q D,k J S S,k A Q B,k K L L,k D B J,k E B R,k E J L,k K B D,k G T G,k F K S,k E D K,k E G I,k E K L,k D D L,k D J M,k G E J,k G E R,k E S G,k A D G,k F A T,k A D F,k F B B,k J Q E,k A B Q,k I E M,k E T S,k I Q B,k K L M,k D A B,k F G A,k D R E,k F O K,k I S Q,k E Q A,k D G E,k G I Q,k J B L,k I E T]), ([P F J O,P D F K,P K M Q,P F G L,P G L R,P Q R S,P J K M,P M R S,P B E F,P O S T],[k A A B,k A A J,k A A M,k A A I,k A J I,k D S M,k F Q E,k G L E,k J T L,k F F T,k J D E,k I F A])
]
private def rs7 : List (List Lit × List Cid) := [
  ([N B D F,P J S T,N M Q R,P A B D,P M R S,N E G I,P F G L,P G L O,P Q R S,P G L Q,P G L R,P J K M,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D T E,k B E T,k A M E,k A A I,k B J I,k A T O,k I R M,k G A E,k B E S,k A M F,k G B S,k G D F,k A T M,k A O R,k D D K,k D J L,k J R O,k D T F,k J A S,k D G O,k A O O,k A D K,k A F D,k D T R,k G A F,k A J R,k F Q G,k E M B,k A J Q,k K L Q,k I S M,k J A B,k J Q Q,k F D T,k F R L,k D T O,k G G O,k G I A,k G I G,k A K S,k G T I,k G T O,k I S O,k D I T,k G D O,k D S R,k E B F,k E R O,k D A G,k I J A,k G K I]), ([P F G L,P G L R,N M Q R,N E G I,P Q R S,P O S T,P G L Q,P G L O,P A B D,P M S T,N F J M,P G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k I S J,k J B T,k B E T,k A M E,k A A I,k A T O,k D O A,k D S M,k I R M,k I S A,k I S F,k B S D,k B E S,k A M F,k G D I,k A T M,k A O R,k D D K,k G D F,k B L S,k B S E,k D T F,k A S D,k A O O,k A D K,k J A S,k B L T,k G A F,k D F K,k F B K,k K L R,k E M B,k J I D,k E Q A,k E Q E,k J B J,k I S M,k J A B,k J I O,k F D T,k J Q Q,k J Q R,k A E A,k G G L,k D T O,k D T T,k I S O,k I A K,k E B F,k D I A,k G Q K,k G F D]),
  ([N A J O,P B D F,N G K M,N M Q R,N E G I,N I K O,P Q R S,P M R S,P O S T,P A B D,P J K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k G G L,k A A I,k B J I,k G I I,k D O A,k I R M,k G D F,k G F B,k E Q D,k E Q E,k A O R,k D Q E,k D O G,k J I D,k A O O,k G F E,k J I O,k D F K,k J Q Q,k J Q R,k D I S,k D T T,k I A O,k I A K,k E B G,k D I A,k G Q K,k G F D]), ([P B D F,N I K R,P O S T,P Q R S,P A B D,N E G I,N F J O,N M Q R,P M R S,P J K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k D T I,k A A I,k B J I,k D O A,k A R K,k G A F,k I S M,k G D F,k E Q E,k I S Q,k E M B,k K L T,k B J M,k F D T,k I T S,k D T T,k B I B,k J Q R,k F D R,k J I O,k G F B,k D O G]),
  ([P J K M,N F J O,N E G I,P Q R S,P M S T,N F G L,P O S T,P A B D,N M Q R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k B E T,k A M E,k A A I,k B J I,k B S D,k B E S,k G D F,k B S E,k D R T,k D T F,k I S R,k I S M,k B G S,k B G R,k D T R,k G A O,k B G T,k K M A,k D G E,k G O F,k G T I,k F R D,k F R L,k J Q K,k I T S,k D T T]), ([N F J O,N F G L,P A B D,P O S T,P Q R S,N E G I,P M S T,N M Q R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M B,k B E T,k A A I,k D O A,k B S D,k E F B,k I R T,k B E S,k B S E,k B O R,k D T O,k D T F,k G A J,k I S M,k J R Q,k J Q Q,k D T R,k I S E,k F D Q,k F R F,k G D F,k G O F,k D G E,k E Q E,k G F B,k J I O,k D O G]),
  ([N F G L,P A B D,P Q R S,N E G I,P O S T,P M S T,N M Q R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K M D,k D T E,k A M E,k A R L,k A A I,k D E D,k D O A,k D S M,k D D F,k F D B,k E Q A,k G G I,k D G E,k F B B,k F M R,k I E S,k J Q F,k D T T]), ([P A B D,N E G I,P Q R S,P O S T,N M Q R,P M S T,P G L Q,P G L O,N F J M,P G L M,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M E,k B E T,k A M E,k A A I,k A T O,k D S M,k I R M,k B S D,k I S A,k I S F,k K L S,k B E S,k A M F,k A T M,k D D K,k D T K,k B S E,k G D F,k B B J,k E K L,k D T F,k A D K,k J A S,k B B D,k G A F,k J Q I,k K A F,k F B I,k I S M,k K M A,k J Q M,k D G O,k F Q G]),
  ([P D J K,P B D J,N E G I,P M S T],[k A A A,k A A G,k A A L,k A A M,k A A O,k F F A,k B S D,k E F B,k I R T,k B S E,k B O R,k D T O,k F F I,k J O M]), ([P I M R,P B D G,P G I K,P E L M,P D E L,P J K M,P M S T],[k A A G,k A A L,k A A O,k G A F,k B S D,k B S E,k G A M,k J Q J,k G Q J,k F I O,k G J J]),
  ([N F G L,N F J O,N M O S,P Q R T,N E G I,N M Q R,P M S T,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B E T,k A M E,k A R L,k A A F,k B T A,k B T E,k A A I,k D O A,k D S M,k B S D,k B S R,k B E S,k D D F,k D S F,k E D E,k G D M,k B S E,k D T F,k G E D,k K M G,k A K M,k G O F,k G R B,k A K L,k A I Q,k D B K,k B J I,k B T S,k A I O,k G D F,k B T K,k K M I,k B I M,k D T O,k D T T,k I S O,k I T S,k J A R,k E B F,k J R A,k F D T,k F I T,k K B B,k E D K,k G I A,k G L R,k F A E,k G Q E,k I F Q,k J I A]), ([N F J O,N M O S,N E G I,P Q R T,N M Q R,P M S T,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M J,k D T E,k B E T,k A M E,k A A F,k B T E,k A A I,k D S M,k I R M,k B S D,k B S R,k A R G,k B E S,k A M F,k E D E,k E K B,k A O R,k D D K,k D T K,k B S E,k K D F,k A M G,k D R T,k D T F,k I S A,k A D K,k E A G,k G E E,k B J I,k J A B,k F F A,k G D F,k F I T,k K B B,k A K M,k G O F,k J A S,k A F T,k F B K,k A K L,k B T G,k B T S,k G J I,k G L M,k G L R,k G Q B,k G Q F,k J G Q,k J I A,k D T O,k I F Q,k I S O,k E D K,k J R A]),
  ([P M S T,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K I E,k K L O,k B E T,k E L A,k A A F,k A A I,k D S M,k I R M,k B S D,k B S Q,k E O R,k A M E,k B E S,k B R F,k A O R,k D D K,k D T K,k B S E,k B S J,k G D K,k G D M,k K D Q,k A M F,k D T F,k B Q O,k E D D,k E K A,k B S K,k E A F,k A D K,k G A F,k B Q T,k B F A,k E M B,k E A G,k E L M,k F B F,k K M F,k B T E,k G E D,k K M G,k A K M,k G R B,k A K L,k G D B,k B T S,k K M K,k F B G,k F B I,k G G E,k J T L,k K A F,k E T S,k J Q I,k G M R,k E D K,k I F Q]), ([P J K M,N I K Q,P I L R,P D E L,N D K M,N J O T,P Q S T,N J O S,P J M Q],[k A A G,k A A L,k A A O,k B J J,k A A F,k J T J,k B S Q,k K A J,k E M K,k K A I,k J Q S,k J M S,k E D K,k E O L,k I F Q,k J T L]),
  ([P F J O,N A B D,N E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k D T E,k B E T,k E L A,k A M E,k A A F,k A A Q,k B S S,k B T E,k A A I,k A T T,k D E D,k D S M,k I R M,k B S Q,k B S A,k A R G,k B E S,k A M F,k E L L,k D A A,k B J G,k A D R,k F J Q,k F J R,k I L J,k D D K,k D T K,k B S R,k G D K,k B R S,k A M G,k D T F,k F G D,k F D E,k A D K,k B Q J,k G E E,k G A F,k E F M,k J B I,k G G E,k B R A,k E M B,k B K S,k E T S,k E O L,k G M Q,k A K L,k B T S,k G M R,k K M M,k G R B,k I R T,k G M O,k D T O,k E F G,k J O M,k B Q G,k F F I]), ([N J K M,P B D J,P O S T,N I K O,P M R S,N E G I,P E L M,P D E L],[k A A A,k A A G,k A A M,k G R B,k I R T,k D T O,k J O M,k J Q Q,k F F I,k B Q D,k B Q B])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P I M R,N A B D,P G L Q,N K O Q,P G I K,P B D K,P O S T,P J K M,P M R S,P E L M,N I K O,N I K R],[k A A G,k A A J,k J Q Q,k B G O,k G A L,k B T E,k F F S,k F I M,k G Q J,k I E G,k G J J,k B T K]), ([N A B D,N E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K M O,k D T E,k B E T,k E L A,k A M E,k A A F,k B T A,k B T E,k A A I,k D S M,k I R M,k B S Q,k B S A,k A R G,k B E S,k A M F,k A O R,k D D K,k D T K,k B S J,k B S R,k G D K,k G D M,k B R S,k B S B,k A M G,k D R T,k D T F,k A D K,k B R J,k B S K,k B Q J,k E D B,k B R G,k G E E,k I S R,k I S M,k K D I,k B R A,k B F A,k E M G,k E A G,k E O L,k E L M,k B O O,k K M Q,k G A I,k B J F,k F F A,k G D F,k A K M,k G O F,k A K L,k B T G,k B T S,k K M R,k B I M,k D T O,k D T T,k I S O,k I T S,k J A R,k E B F,k J R A,k F I T,k K B B,k E D K,k G L M,k G L R,k F B K,k G Q E,k I F Q,k J I A]),
  ([P J O S,N D F G,N M Q R,P A B D,P M R S,N E G I,P G L O,P Q R S,P G L Q,P J K M,P O S T,N M O S,P G I M,N I K R],[k A A B,k A A G,k A A M,k B M L,k D E D,k I R M,k B M K,k F D B,k A O R,k D T K,k I S O,k K M A,k J R A,k D G E,k E A J,k K L R]), ([P F J O,P G I Q,P I L R,P G I K,P A B D,P Q S T,P J K M,P B E F,P D E F],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k A A F,k A A I,k G A F,k A T O,k D E D,k D O A,k D S M,k I T F,k B S Q,k B S A,k G B S,k A T M,k A D R,k E Q A,k F G F,k G L E,k B S J,k B S R,k B R S,k E M E,k B Q L,k F D E,k D G O,k K A J,k E S A,k B S K,k B R A,k J B I,k I E S,k E O L,k J Q S,k D G E,k E K L,k K L Q]),
  ([N I M R,P J K M,N E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D T O,k K M L,k K M S,k B E T,k E L A,k A M E,k A A F,k A A I,k I R M,k B S Q,k E M M,k B S A,k B E S,k A M F,k D E T,k G B S,k A O R,k D J L,k D T K,k B S J,k B S R,k G D K,k K D Q,k B R S,k B S B,k D T F,k B Q L,k E O E,k A F D,k B S K,k E A F,k G B T,k B I M,k B R G,k G A F,k K D G,k B I L,k D T T,k B G M,k E A G,k D T S,k K O A,k I T S,k B M E,k F R L,k K M T,k G T I]), ([P J K M,N E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K M S,k K O B,k B E T,k A M E,k A A F,k A A I,k B J I,k A T O,k D S M,k I R M,k B S Q,k B S A,k B E S,k A M F,k G B S,k A T M,k A O R,k D D K,k B S J,k B S R,k G D G,k B R S,k B S B,k D T F,k B Q L,k A D K,k B S K,k G A F,k B R A,k K D G,k E M G,k E O L,k E A G,k B O O,k G A I,k B G O,k F R A,k J T L,k G O F,k F B G,k I S M,k K M A,k J Q Q,k D G E,k D G O,k J A S,k F Q G]),
  ([N F J O,P A B D,P O S T,N F G L,P Q R S,N E G I,P I M R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k D T E,k B E T,k E A T,k A M E,k A R L,k A A I,k D O A,k I S L,k B E S,k A M R,k J Q E,k D T F,k A M Q,k B M L,k I S M,k D F K,k B M K,k J Q Q,k F L I,k J R O,k D T R,k I S E,k F D Q,k F R F,k G D F,k G O F,k D G E,k E Q E,k G F B,k J I O,k D O G]), ([N E G I,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K M L,k K M S,k K O D,k D T E,k E L A,k A M E,k A A F,k A A I,k D O A,k D S M,k I R M,k B S Q,k B S A,k I R T,k A M F,k A O R,k D D K,k B S J,k B S R,k G D K,k B R S,k D T O,k E A E,k A D K,k B S K,k B Q J,k I S A,k B R A,k E O L,k K O E,k E Q A,k F B G,k D G E,k J Q E,k F M R]),
  ([P D J K,N J K M,P Q S T,P D E J,N G J K,N I M R,P D F I,P F J O,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K K F,k E E E,k E G L,k A A F,k A A I,k A T O,k A T T,k D E D,k D L F,k I R T,k B S Q,k E M M,k B S A,k B A D,k E Q S,k F D A,k B B S,k B S R,k G D M,k E I T,k B A G,k G J B,k B B R,k E J T,k D K O,k I S A,k D A K,k G G G,k F B B,k I E T,k D S J,k G I T,k D J G,k I K Q,k K J F,k I E O,k B Q G,k E F G]), ([N J K M,P D E J,P Q S T,N G J K,N I M R,P D F I,P F J O,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K K F,k K O G,k B F D,k A A F,k A A I,k A T O,k D E D,k D S M,k B S Q,k E M M,k B S A,k D D B,k D I T,k G O O,k B F B,k B A D,k F D A,k I L J,k B S R,k G D M,k B R S,k A D G,k E R J,k A Q J,k B A G,k E J T,k F B B,k D F Q,k K K S,k A I D,k D F F,k I K T]),
  ([N D J K,N I M R,P D F G,P A B D,P D J O,P Q S T,N J O Q,N K M R,P J M O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k B E T,k D D B,k D I T,k D Q J,k E G K,k G O F,k A A I,k I R M,k B S Q,k E M M,k B S A,k B E S,k A D G,k E R D,k F M R,k E G S,k B R S,k B S B,k B A R,k F B D,k G R Q,k J L S,k K L E,k E I S,k E J L,k K B D,k A O L,k D F F,k F O K,k E G I,k D F K,k E T T,k D R E,k I E M,k F J E,k I Q B,k D B G]), ([P D F G,P F J O,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K F,k K M L,k B E T,k E E D,k E G K,k A I L,k A A F,k A A I,k A T T,k D E D,k D S M,k I R M,k B S Q,k B S A,k B E S,k A R F,k F M R,k G O A,k B J G,k F D A,k A O B,k E I F,k B S J,k B S R,k B R S,k B A R,k F O I,k A O A,k J L T,k B S K,k B R A,k F D B,k E O L,k J Q E,k K O I,k F L Q,k J T L,k D K F,k K O J,k E Q R,k G J B,k D K G,k F O K,k E J L,k I F E,k J L S,k E S A,k F B B,k E G S,k G L E,k G G F,k I K B,k B T T]),
  ([P K M Q,P D J K,P F G L,P Q R S,P J K M,P F J O],[k A A B,k A A J,k A A L,k A A M,k I F E,k A A I,k G S J,k D S M,k F B B,k F F T,k F M Q,k A O B,k G L E,k I O E,k A O A,k D K F,k I K E,k G G F,k B T T]), ([P D J K,P F G K,P A B D,P O S T,P M R S,N M Q S,N M Q R,P F G L,P Q R S,P J K M,P F J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A K Q,k K O L,k B E T,k E G K,k B J I,k F A J,k A J G,k A T S,k D S M,k I R O,k E J L,k E M B,k B E S,k B J G,k E Q F,k F S J,k G A F,k D E S,k D L J,k F J O,k G E O,k K L I,k D A T]),
  ([P I K M,N B D F,N F O Q,P F G L,N J O Q,N J O S,N D J M,P A B D,P D J O,N D J K,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k B E T,k D D B,k D I T,k A A F,k A A I,k D S M,k I R M,k B S Q,k B S A,k B E S,k A D G,k A E K,k G B K,k B R S,k B S B,k D Q R,k B A R,k F B D,k B Q L,k E J T,k I E Q,k B R A,k I L B,k E O L,k D E S,k K L E,k I E K,k K L B,k D F F,k D R T,k F O M,k J B F,k G I Q,k E J L,k D J M,k F K S]), ([P F J O,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K K F,k K M L,k K O F,k K O K,k E G K,k E L A,k A A F,k A A I,k A T O,k A T T,k D E D,k D O A,k I R M,k B S Q,k B S A,k A T M,k B J G,k A D R,k F D A,k E Q A,k B S J,k B S R,k G D K,k G D M,k B R S,k B S B,k F S S,k A D Q,k F D E,k A E L,k D G D,k D G E,k D G O,k B R J,k B S K,k B Q J,k E J T,k E L R,k D I A,k B Q Q,k F D B,k B R A,k I S A,k B R B,k E O L,k B J J,k E I O,k J T L,k K O M,k D D B,k D I T,k A D E,k A E J,k E R D,k E R K,k F B B,k F G M,k K O O,k K A J,k I K E,k E E J,k E G S,k E M B,k D E S,k I F B,k I F A,k G O D,k D S R,k J D E,k I E L,k E K L,k J F Q,k J Q S,k D S F])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N I K M,P D J O,N D J K,P Q S T,N F J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k D D B,k E G K,k A A F,k A A I,k I R M,k B S Q,k B S A,k A D G,k I S L,k F A S,k E I F,k B S J,k B S R,k G D M,k B R S,k B S B,k E M E,k F B D,k J L T,k B S K,k E D B,k E G A,k E J T,k B R A,k K D G,k F A T,k E O L,k E I J,k K K S,k J A G,k K K R]), ([P D J O,N D J K,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k A L A,k K M L,k K O Q,k B E T,k D I T,k E G K,k I R M,k B S Q,k B J G,k B S A,k K O R,k B E S,k E R G,k E R I,k E R J,k I S L,k B R S,k B A R,k J M I,k K L G,k E O A,k D M F,k J Q E,k K O J]),
  ([P E G L,N K O Q,N D J M,P F L M,N L Q R,N D K O,N B D F,N E J K,N F K Q,N K Q S,N E I O,N I O Q,N K M R,N E K M],[k A A B,k A A J,k A A O,k E B Q,k I M D,k I Q T,k I E I,k E D S,k E K L,k I K E,k J F R,k D E S,k D G R,k G O K,k I E E,k D T B]), ([P I K M,N E K M,P A B D,N D J M,N E J K,P Q S T,N D J O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A Q E,k K M L,k K O F,k K O Q,k B E T,k D Q A,k E E D,k E G K,k A A F,k A A I,k B G F,k G T T,k A T O,k I R M,k B S Q,k D F L,k B S A,k I S R,k B E S,k I S L,k G B K,k A T M,k B S R,k G B Q,k A G L,k B R S,k B S B,k E B I,k E B T,k B A R,k D I M,k D M J,k B Q L,k E G A,k E Q J,k B G G,k J L S,k E Q L,k E Q M,k E O S,k B R A,k K D G,k D I B,k F D T,k J R O,k J S O,k D G O,k E O L,k G G M,k J R G,k I B E,k I B G,k I B K,k I R B,k J L B,k J L D,k D J F,k D G B,k G G O,k A G T,k K O T,k D F F,k E A G,k K L K]),
  ([P E F K,P L R S,N M Q S,P F I M,N K O Q,N E F I,N D J O,P D E F,P I L Q,N E K M],[k G S Q,k K K O,k J B A,k D S F,k J R D]), ([N K M R,N A J O,P O S T,P A B D,P I L Q,N D J O,P G L M,N M Q S,P Q R S,N D J K,P J S T,N F J O,P E G I,N I K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q L,k B G Q,k D Q D,k E E J,k E G S,k D I T,k A A I,k B O D,k A T O,k D O A,k D S M,k G I I,k B G O,k G O E,k I S M,k A E J,k A E K,k B O T,k A T M,k G F E,k D F F,k F G M,k G O O,k I K B,k A Q J,k D E S,k D F Q,k F J T,k G O D,k G T G,k J I D,k D S J,k I Q T,k E K L,k K Q B,k D S R,k D S S,k G T O,k D G O,k E Q E,k G G L,k J I O,k I A M,k J Q M,k D I Q]),
  ([N E F K,P J O Q,N D J K,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O Q,k K O S,k D I T,k D Q G,k E G K,k A A F,k D F A,k A A I,k A M T,k D S M,k I R M,k B S Q,k B S A,k F J E,k G O K,k A Q K,k E I F,k B S J,k B S R,k F E A,k F J A,k G D K,k G D M,k K A E,k K B B,k B R S,k B S B,k D T A,k A Q J,k B R J,k B S K,k B Q J,k E J T,k E R F,k F J T,k F S T,k D F Q,k K D I,k B R A,k J I D,k J R O,k G T G,k E I J,k E O L,k K Q A,k K Q D,k J I A,k I K K,k I K L,k D F F,k E A F,k E A G,k D F K,k F K K,k G O E,k G S S,k K K M,k A G L,k A T B,k K J Q,k E Q J,k A S E,k I R S,k I S F,k I T D,k J G G,k G D F,k K J O,k D I J,k D S S,k D G I,k K K B]), ([P F G L,N K O Q,N L Q R,N F I M,P G L M,N D J O,P E F K,N D J K,N I K M],[k A A B,k A A J,k A A L,k A A M,k I R S,k D I T,k I S A,k A E J,k F G M,k I K E,k D E S,k G O D,k G S Q,k I K G,k J A S,k E A G]),
  ([N K O Q,N F I M,N D J K,P J O Q,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q O,k K M L,k K O F,k K O S,k K Q E,k D I T,k D Q I,k E G K,k A A F,k A A I,k I R M,k B S Q,k B J G,k B S A,k A E J,k A E K,k B M O,k E I F,k B S J,k B S R,k F E A,k G D M,k A L K,k B R S,k B S B,k E E S,k G O O,k G T D,k B Q J,k B S K,k A E A,k E G A,k E J T,k B I E,k A Q J,k B R A,k K D G,k D F Q,k E O L,k A G J,k G T G,k G F B,k K Q A,k K Q F,k D G E,k K I A,k F O A,k G T I,k K J J,k K J Q]), ([N F I M,P J O Q,N D J K,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O S,k K Q G,k D D B,k D I T,k D Q G,k E G K,k A A F,k A A I,k I R M,k B S Q,k B S A,k A B E,k A E J,k A E K,k E I F,k B S J,k B S R,k F T Q,k G B Q,k G D G,k G D K,k G D M,k K D E,k B R S,k E E S,k A B I,k B S K,k J T I,k D F S,k B G F,k B J I,k I S E,k B Q J,k E G A,k E J T,k B I E,k F B R,k B R A,k I S A,k K D S,k E O L,k K I A,k D F G,k K J J,k F K K,k K J Q]),
  ([P J O Q,N D J K,P A B D,P Q S T],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O S,k K Q E,k K Q I,k D I T,k D Q G,k A A F,k A A I,k I R M,k B S Q,k B S A,k A R Q,k A E K,k B S J,k B S R,k F E A,k F T K,k G D K,k G D M,k K A E,k K B B,k B R S,k B S B,k G O O,k B R J,k J T I,k I L O,k B Q J,k E J T,k E R O,k A Q J,k B L J,k K D I,k A S O,k A S Q,k B R A,k I I D,k D F Q,k A E B,k E I J,k E O L,k A G J,k G T G,k K K M,k D F F,k I K T,k A D T,k B J F,k G F B,k G D F,k K K O,k D G I,k A J E,k G T L,k A I R,k E I B,k I I M,k I K B,k K I A,k B E O,k D E S,k G O D,k G S Q,k K Q B,k J A S,k E K L,k B E I]), ([P F G L,P D E F,N F J O,N J O Q,P G L M,N L Q R,N D J K,N M Q S,N I K M],[k A A B,k A A G,k A A L,k A A M,k A A O,k B A E,k E F O,k J A B,k E M D,k I R S,k I R M,k I S A,k E O Q,k J B E,k B E J,k D O T,k E A G,k J A K,k G O D,k E I J,k B J I,k E O K,k E K L,k G Q I,k I K K,k I K G,k G D F,k K O R,k A G I,k K Q B,k G T G]),
  ([N E F G,N J O Q,P M R S,P A B D,N F J O,P O S T,N M Q R,N D J O,N D J K,P E G I,N I K M,P Q R T,N L Q R,N M Q S],[k A A A,k A A B,k A A G,k A A J,k A A M,k E F O,k B R O,k D Q A,k D Q I,k E E D,k E G K,k I T S,k A A F,k D E S,k I R M,k B R F,k I D O,k J A J,k B A Q,k G O K,k E I J,k E D D,k E K A,k B F Q,k B D L,k A O E,k J A G,k K Q K,k D R Q,k D F Q,k A M I,k A I D,k D F F,k K I A,k F K K,k G S S,k K K M,k K J S,k K J R,k D G E,k E O S]), ([N D J K,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O Q,k K O S,k K Q J,k D I T,k E G K,k A A F,k A A I,k I R M,k B S Q,k B S A,k D Q T,k A E J,k A E K,k I S L,k E I F,k B S R,k G D M,k B R S,k B S B,k B R J,k B S K,k G O O,k J L T,k E G A,k K D I,k A Q J,k B R A,k E I J,k D F Q,k E O L,k A I D,k G T G,k E B R,k J L S,k K Q L,k I K B,k I K E,k K J J]),
  ([N K S T,N F I M,N F G L,P F I K,P E J K,P D E J,N I K O,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B Q G,k K Q M,k B F E,k E L K,k E G K,k A R L,k A A F,k A A I,k B S Q,k E F G,k E R A,k E E L,k B Q F,k B S R,k K B T,k A Q M,k I E O,k G J B,k B O S,k B S G,k I E I,k F M G,k F B B,k D A K,k J M Q,k B M D,k A D I,k E O L,k G F A,k J Q E,k D L D]), ([P E F G,N F G L,P G I K,P Q S T,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K Q M,k B A L,k E L A,k A M F,k A R K,k A R L,k F G B,k F S D,k F S E,k I K B,k A A F,k A A I,k B S Q,k B S A,k A R J,k A S A,k A E D,k B S J,k B S R,k G D K,k G D M,k B R S,k E M E,k D G E,k D G I,k B R J,k B Q J,k E G A,k K I F,k G O A,k K D I,k B R A,k I R T,k E D S,k E O L,k E I Q,k E I S,k K J B,k K Q O,k F M A,k K I M,k J T I,k I M K,k K J F,k A I G,k A I F])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N F G L,P G I K,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O Q,k K Q M,k K Q Q,k E E D,k E L A,k A R K,k A A F,k A A I,k G A F,k B S Q,k B S A,k I S M,k A M J,k D J G,k A S A,k B S J,k B S R,k G D K,k B R S,k E M E,k A M I,k B S K,k B Q J,k K I F,k B R A,k I R T,k E O L,k E I S,k K I K,k B Q B,k E F J,k B Q D,k E F E,k E R A,k J Q Q,k A K T,k G I T,k F R L,k D S J,k J A I]), ([P G I K,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O Q,k K Q M,k K Q R,k E A T,k E E D,k A A F,k A A I,k G A F,k I R M,k B S Q,k B S A,k I S M,k B F A,k B S J,k B S R,k G D M,k E M E,k B R J,k B S K,k E J T,k E L M,k K D I,k I S A,k E I J,k B J F,k E Q R,k F A J,k G S J,k I A A,k I F E,k F R F,k F M Q,k F R L,k F B B,k I O E,k J A B,k J A G,k D K F,k I K B,k B E J,k E K L,k J Q M,k D S F,k G I T,k B T T,k G E L,k G G F,k D K A,k I M L]),
  ([P F G L,N G I K,P Q R S,N M Q R,P D J K,P M R S,N F J O,P G L M],[k A A B,k A A J,k A A L,k A A M,k A A I,k A T O,k I S A,k A T M,k F R A,k I A A,k A S D,k E G S,k F R L,k K L G]), ([P J K M,N J O Q,N M Q R,N F J O,N G I K,P D J K,P M R S],[k A A A,k A A B,k A A G,k A A L,k F R A,k B A K,k E G K,k F A J,k E G S,k B D G,k G E S,k K L G,k B D F,k D D T]),
  ([N E F G,N J O Q,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O Q,k K Q M,k K Q S,k B E T,k E E D,k E G K,k A A F,k A A I,k I R M,k B S Q,k B S A,k B A K,k B E S,k I S L,k E I F,k B S R,k G D M,k B R S,k B A R,k J L T,k E J T,k D R E,k B R A,k I S Q,k E O L,k B A S,k K Q T,k E I S,k D J G,k K J G,k B Q G,k E F J,k E I E,k E R A,k J A F,k G I T,k D R T]), ([P D J O,P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K O Q,k K O S,k K Q S,k B E T,k E E D,k E G K,k A A F,k A A I,k I R M,k B S Q,k B S A,k B A K,k B E S,k I S L,k E I F,k B S R,k F R M,k G D M,k B R S,k D L J,k J L T,k K R B,k E G A,k E J T,k G I S,k B R A,k A M D,k F J E,k K J D,k E O L,k D F B,k K Q T,k K R A,k I K R,k I R T,k E I S,k I M T,k K J F,k B Q G,k E F J,k E F G,k E I E,k E R A,k I E O,k I M R,k G J B,k F B B,k D K S,k D A K,k A D G,k G E M]),
  ([P A B D,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K Q M,k K Q S,k K R D,k B E T,k E G K,k E L A,k A A F,k A A I,k B S Q,k B S A,k B A K,k A K T,k I A A,k B E S,k B S J,k B S R,k G D K,k G D M,k B R S,k E F D,k I R T,k D L J,k D O I,k B R J,k B Q J,k E G A,k E J T,k K D E,k E I Q,k E I S,k G I S,k E Q J,k K D I,k B R A,k I S A,k E O L,k E D S,k K J G,k F G A,k F J E,k F S A,k A E D,k D F B,k D G E,k I K R,k F M A,k B F I,k J K K,k J O M,k J T I,k I D J,k I D M,k D K R,k D I F,k G I O,k J J T,k G T B,k E G I,k I Q B]), ([P B D J,P D J K,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K R E,k B E T,k E A T,k E G K,k E L A,k A A F,k A A I,k F F A,k D S M,k I R M,k B S Q,k B S A,k B S S,k B S T,k B E S,k A O I,k E F A,k I R T,k B S J,k B S R,k G D K,k G D M,k B R S,k F J E,k F K G,k F K I,k B A R,k E I T,k E J A,k B S I,k B S K,k B Q J,k E J T,k E M A,k D R E,k B R A,k I S A,k F K Q,k A S A,k E O L,k D D D,k D R J,k B I T,k B O O,k K J G,k F K M,k F F G,k B Q B,k B Q G,k B B K,k B D I,k B F G,k B Q A,k E F E,k B Q F,k E F G,k B K F,k A K T,k G L D,k B D S,k B I B,k A L D,k B M B,k F F O,k F F T,k D R R,k F F Q,k J Q B,k J Q E,k I E K,k E D K,k J F J,k K I J]),
  ([P D J K,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K R E,k K R F,k B E T,k D Q A,k E A T,k E G K,k A A F,k A A I,k D L F,k I R M,k B S Q,k B S A,k B T A,k B T Q,k B T R,k B E S,k G E F,k G E G,k G J B,k G E B,k B S R,k G D M,k B R S,k A K D,k F R M,k D D Q,k A D S,k D E I,k D A K,k E J T,k F L J,k F Q O,k I S A,k E M B,k D E M,k K O L,k J A B]), ([N J O Q,P F G L,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K R E,k K R G,k B E T,k E G K,k E L A,k E L D,k A A F,k A A I,k A T O,k D E D,k D O A,k D S M,k I R M,k B S Q,k B S A,k A A Q,k B S S,k B S T,k B T E,k G O Q,k B E S,k A T M,k B S J,k B S R,k G D K,k G D M,k B R S,k B S B,k F K F,k F K G,k G O E,k G O L,k B T G,k B A R,k B R J,k B S K,k B Q J,k E D B,k E L R,k D A E,k E A F,k B Q Q,k K D I,k B R A,k G R B,k I S F,k B R B,k E A G,k E O L,k B J J,k G D F,k E A L,k J A B,k E I B,k F D B,k F E I,k G G B,k B G E,k J Q E,k J T L,k K A J,k F F T,k F G K,k E G S,k J F O,k E I S,k J L S,k I E L,k E J L,k K B D,k D D G,k F G L,k E D K,k G G E,k D D L,k E T S,k K L M]),
  ([P F G L,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K R E,k K R G,k K R I,k B E T,k E G K,k E L A,k A A F,k A A I,k D E D,k B S Q,k B S A,k B S T,k B T E,k G O Q,k B E S,k F D A,k B S J,k B S R,k F J A,k F R M,k G D K,k G D M,k B R S,k F K J,k G O L,k B T G,k B R J,k B Q J,k E D B,k J R O,k K D I,k B R A,k E A G,k E O L,k I T D,k G L L,k D M J,k G Q B,k I S R,k K K J]), ([N I K M,P J O Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A O,k K M L,k K O F,k K R E,k K R G,k K R J,k E G K,k E L A,k A A F,k A A I,k B S Q,k B S A,k B S S,k B S T,k F R M,k G D K,k B R S,k F J E,k F K K,k G O E,k G S S,k B Q J,k B R A,k E O L,k K J Q,k K K M]),
  ([P J O Q,P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K M L,k K O F,k K R E,k K R G,k K R J,k K R K,k B E T,k E G K,k A A F,k A A I,k D E D,k I R M,k B S Q,k B S A,k B S S,k B S T,k B T D,k B T E,k A K M,k B E S,k G B K,k F D A,k B S R,k F E A,k F J A,k F R M,k B R S,k F J E,k F K J,k F K K,k A K L,k B A R,k B Q L,k I S R,k G T G,k D D D,k D R J,k J R O,k B T S,k D R E,k B R A,k D R T,k E B R,k G L R,k E O L,k G I F,k B G K,k J R G,k I T B,k J S O,k I F Q,k J L A,k E D K]), ([P I K M,N A B D,P I M Q,P E G I,P Q R S,P M R S,P A E F,P O S T,N M Q S,N M Q R,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B E T,k E G K,k E L D,k B S T,k A A I,k D S M,k I R M,k B E S,k F B E,k F K G,k B A R,k J L S,k D R E,k E J L,k K B D,k K L G,k F K S,k E D K,k F B G,k G G E,k D D L,k J Q E,k E T S,k K L M]),
  ([P Q S T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K M L,k K O F,k K R E,k K R G,k K R J,k K R L,k E G K,k E L A,k A A F,k A A I,k B S Q,k B S A,k A A Q,k B S S,k B S T,k B T A,k B T E,k D D B,k B S J,k B S R,k G D K,k G D M,k B R S,k B S B,k F J E,k F K F,k G O E,k G O L,k G O M,k B R J,k B S K,k B Q J,k E D B,k D D D,k E L M,k D A E,k K D I,k B R A,k G R B,k E B E,k E O L,k B J F,k G D F,k E I B,k B G E,k F G K,k E I S,k K R M,k E G S,k G Q O,k F I M,k J T L,k D B D,k F A T,k E T O,k I D R,k G L O,k B T L]), ([N D J O,P I K O,P D I K,P Q R T,P G L Q,P E L M,N A B D,N L Q R,N J O Q,P I M Q,P E G I],[k A A G,k A A J,k K R O,k K K F,k A K I,k I D Q,k I D S,k B S T,k B T E,k I S M,k B T M,k G S S,k I D I,k E I D,k F E Q,k E D J,k K B K,k J K D,k F E T])
]
private def rs11 : List (List Lit × List Cid) := [
  ([N D J K,N A B D,P A E F,P D I K,P K M S,P Q R T,P G L Q,N L Q R,N J O Q,P I M Q,P E G I,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k D D B,k D Q G,k E G K,k G O S,k A A F,k B S T,k B T E,k A A I,k D S M,k F K F,k F K G,k G O E,k G D J,k G D L,k B Q J,k E D B,k E L M,k E O K,k G R B,k J Q D,k B J F,k F B G,k G D F,k J A I,k E I B,k G Q B,k K R Q,k F A T,k E O I,k B O F,k F E Q,k F O Q,k G D Q,k D R T]), ([N A B D,N F G L,P M R S,P E G I,P Q R S,N J O Q,N M Q R,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R O,k E M B,k B F A,k E G K,k A R L,k A A F,k B S S,k B S T,k B T E,k A A I,k D S M,k E L R,k E E L,k F J E,k F K G,k F K J,k B R F,k D D D,k D R I,k J L T,k J R J,k E D D,k G E D,k E O J,k E O K,k B Q T,k G Q O,k B O M,k F F J,k B O L,k G R L,k E I S,k J O L,k J Q D,k K R R,k F F F,k F F I,k E F F,k K D E,k E F D,k A K T,k F F E,k F F O,k K B K]),
  ([N E F G,P K O S,P D J K,N B E G,P Q R T,N F G L,P E G I,N G J K,P M R S,P I M Q,P Q R S],[k A A B,k A A J,k A A M,k A M J,k D J G,k K J G,k A A I,k D S M,k A M I,k K D E,k D A E,k E F D,k G E K,k F A M]), ([P K O S,P D E J,N J K M,P Q R T,P Q R S,P D J K,P D J O,N J O Q,N G J K,N F G L,P I M Q,P M R S,N F I M,N B E G,P E G I],[k A A A,k A A G,k A A J,k A A L,k A A M,k K R T,k E G L,k A A F,k A A I,k F J E,k G D L,k D F B,k E G A,k I K R,k K J F,k F L R,k K D E,k E F D]),
  ([P D J K,N F G L,N J O Q,P Q R S,P M R S,P E G I,P A B D,N M Q R,P K M Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R O,k B E T,k E E D,k E G K,k E L A,k A R L,k A A F,k A A I,k D L F,k D S M,k B E S,k A R F,k B R F,k G D J,k B Q O,k B Q J,k B Q T,k E O J,k E O K,k E D S,k B O M,k F Q T,k I R T,k E I S,k J O L,k E R A,k A E O,k D J D,k G J A,k G J B,k D G E,k D G I,k D A K,k F M R,k F O J,k G O A,k F Q A,k J Q D,k K S A,k B O F,k J Q O,k E O I,k F A T,k F M E,k G E M,k I M K,k D K S,k D A E,k I L L,k G E K,k D J J]), ([N J O S,N D O Q,N M Q R,P E G I,P M R S,P Q R S,N D J K,N J O Q,N I K M,P K M R],[k A A B,k A A G,k A A J,k J T L,k D I T,k A A F,k A A I,k A E K,k B R F,k G O O,k E D D,k E G B,k E K A,k A Q J,k K K S,k D F Q,k D F F,k A I D,k I K T]),
  ([N K O S,P G M Q,P M R S,N J O Q,N G I O,N M Q R,N F I M,P D E G,N I O Q,N F I L,P E L M,N D J O,P F G K,P M Q S,P A B D,P K M S],[k A A A,k A A B,k A A G,k K K F,k J K R,k B O F,k E E D,k A A F,k J A D,k G T J,k E O I,k D G F,k K J R,k E O S]), ([P D F G,P G O S,N I J S,P Q R T,P A B D,P B D J,N E F G,P I K O,P F G O,N D J O,N J O Q],[k A A G,k I I E,k K K F,k I D J,k E R O,k I T S,k D R R,k J S D,k B D D,k B D E]),
  ([N E G M,P I K O,P A B D,N I J S,P Q R T,P B D J,N E F G,P F G O,N D J O,N J O Q,N I J T,P M R S,N G I O,N M Q R,N F I M,P D E G,N I O Q,N F I L,P E L M,P M Q S,P K M S,N M S T],[k A A A,k A A B,k A A G,k A A M,k A M K,k K K F,k E A O,k E A Q,k B E T,k E E D,k E L B,k A A F,k D O A,k A O F,k J A D,k B E S,k J I R,k A S E,k D R E,k K S E,k J S M,k E O I,k B E M,k K S F,k D G E,k E O S,k E Q D,k D M J,k J G J]), ([N K S T,P A B D,N M Q R,P D E G,P M R S,N I K M,N I J S,P Q R T,P B D J,N D J O,N J O Q,N I J T,N G I O,N F I L,P E L M,P M Q S,P F L M,P D E I,N G I K],[k A A A,k A A B,k A A G,k K K F,k D Q S,k I D E,k B B A,k D T G,k E G T,k E I A,k E G K,k I T S,k J S T,k K D E,k E I S,k B O R,k E T T,k B B T,k E I B,k I D S,k J A I,k G T A,k I K M,k D B G,k F J E,k D R Q,k K S G,k F L D,k G Q M,k B E O,k E Q O,k D J R,k G J T]),
  ([P B D F,N G I K,P M Q S,N M Q R,P K S T,N F I M,P D E G,P A B D],[k A A A,k A A B,k A A M,k B E T,k E E D,k D O A,k B E S,k E O S,k E Q E,k D M J,k G Q A,k J I J,k E A O,k J K A]), ([N E F G,N D J S,P Q R T,P D F G,P Q R S,N J O Q,N I J T,N G I K,N D J K,N D J O,N G O Q],[k I D J,k D R Q,k D R R,k I I E,k K J S,k J L L]),
  ([N F G L,P E G I,N I K M,N J O Q,N M Q R,P M R S,P Q R S],[k A A A,k A A B,k A A G,k A A J,k K R O,k E M B,k K R S,k B F A,k B E T,k E G K,k E L A,k A R L,k A A F,k A A I,k K S B,k E L R,k B E S,k B R F,k G D J,k D I T,k B Q O,k E D D,k E G B,k B Q J,k A E K,k B Q T,k E O J,k E O K,k G O O,k K J D,k E D S,k E E M,k B L O,k A Q J,k D G B,k I O D,k B L M,k D F Q,k B F Q,k E R L,k A I D,k A L M,k K I A,k B B A,k D O I,k E G S,k E I S,k K S D,k J O L,k E R J,k A I F,k I D L,k K K F,k I M K,k I M L,k B B T,k J A I,k D F F,k D F K,k E T T,k F K J,k F K K,k G S S,k K S I,k B K R,k K S J,k B K Q,k D G E,k E R O,k K S K,k F J E,k D B G,k I K M,k I M J,k F L L,k E G G,k J J S]), ([P F G L,N M Q R,N J O Q,P G L M,N L Q R,P M Q S,N I K M],[k A A B,k A A G,k A A J,k A A M,k E M B,k I R S,k D S M,k I R M,k I S A,k E I J,k F D L,k F Q T,k F T F,k J T K,k D I T,k I K E,k D E S,k F J Q,k G O D,k J A B,k J A G,k J A K,k D O T,k E A G,k G Q I,k G O L,k I K G,k B S T,k J A I,k E R J,k G F B,k B I Q,k D G I,k B I M,k I D K,k D S L]),
  ([N D J O,P G I O,N F G L,N E G I,P Q R S,P M R S,N J O Q,N M Q R],[k A A B,k A A G,k A A J,k A A L,k A A M,k K K F,k D Q S,k G T I,k A A F,k D O A,k I T S,k B R F,k G D L,k D G E,k D T T,k E D D,k B Q L,k B I M,k E O J,k G A L,k A O S,k E A O,k J A D,k G O T,k B T E,k E Q D,k K O E,k J F T,k J S I]), ([P A B D,P I Q R,N F G L,P G I O,P Q R T,N E G I,P Q R S,N F J O,P I M R,P M R S,P D J O],[k A A B,k A A G,k A A M,k K O E,k D L F,k E F R,k J S I,k E R J,k F O F,k A E O,k D G E])
]
private def rs12 : List (List Lit × List Cid) := [
  ([N F J O,N F G L,P G I O,N E G I,P Q R S,P M R S,N J O Q,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D S O,k E F O,k K S O,k B E T,k A M E,k A R L,k I T S,k A A F,k I S E,k B R F,k G D L,k B E S,k D D F,k D T T,k E D D,k B Q L,k D T F,k B I M,k E O J,k I S M,k G A L,k K S Q,k J Q Q,k A O S,k B T E,k G E D,k E A O,k F F E,k J A D,k G O F,k G O T]), ([N M Q R,N I K M,P Q R S,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R O,k E M B,k B F A,k E G K,k E L A,k A A F,k A A I,k D O A,k D S M,k E L R,k B R F,k G D J,k B Q O,k E D D,k E K A,k B Q J,k B Q T,k E O K,k B L O,k K S M,k B L M,k A R L,k K S L,k G A B,k A M E,k B F Q,k D D F,k D T R,k K S R,k A O B,k F B G,k B L G,k J T K,k E O I,k I R T,k F B L,k A O S,k D T M,k E A O,k J Q D,k J I G,k F M R,k D G E,k G O T,k E Q A,k B T E]),
  ([P B D F,N L Q R,P D E L,P J K M,N J O T,N F O S,P Q R S,N I K M,N J O S,N G I Q,N I M Q,P D E G,P G I K],[k A A B,k A A G,k A A L,k A A M,k K R O,k J I E,k D L F,k E J E,k A E O,k B J D,k F F A,k B I D,k G O E,k D T M,k D T T,k J I F,k B I B,k J Q K,k J T M,k K A F,k I B L,k J S G,k E D I]), ([P O S T,N A B D,N J O S,P Q R S,N J O T,N I K M,N I M Q,P M Q R,P E F O,P B J O,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J T R,k K A G,k E G K,k E L B,k B S S,k B S T,k B T E,k B J G,k D S M,k K B F,k K B E,k F K E,k F J O,k E E T,k E G R,k I T K,k K S T,k B T G,k F M R,k G O F,k J Q F,k F F A,k D E J,k G E G]),
  ([N A B D,P F J O,N I K M,P M Q R,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K K F,k E G K,k A A F,k B S S,k A A I,k A T T,k D E D,k D S M,k B J G,k A D R,k G G B,k A O B,k F J Q,k F J R,k F D D,k A F A,k J T R,k J B G,k B F M,k K T A,k E O I,k B L G,k B L I]), ([P M O S,P A B D,P G L M,P F J O,P J M O],[k A A A,k A A B,k A A G,k A A L,k A A M,k K K F,k B L I,k E G K,k D L F,k B L G,k E R J,k E T B,k D I T,k G J B,k F Q R,k D A K,k I S A]),
  ([N G L Q,P D J K,P O S T,P J K M,P A B D,P G I K,N K O S,N I K M,N L Q R],[k A A B,k A A G,k A A M,k K R O,k D L R,k I R M,k E K K,k A F Q,k E I J,k J Q G,k J Q L,k I J O,k G L I,k E S D]), ([P F G L,P G L Q,P J M O,N E O Q,N J M Q],[k A A B,k A A J,k A A M,k I M Q,k I T M,k D S M,k D E S,k F J O]),
  ([N B D J,P F J O,P A B D,P G I K,N J M Q,P J K M,P Q R S,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k B A L,k D I T,k E E D,k A A F,k A A I,k B J I,k A T S,k D E D,k D L F,k D S M,k G J B,k A J G,k F A J,k F Q R,k G S J,k B J G,k A D A,k E O I,k K D F,k F M Q,k F D B,k F Q G,k K T E,k K T F,k A R L,k D A K,k D B K,k D B L,k E T A,k G E M,k F M R,k G O A,k I T K,k J Q F,k F L Q,k E J E,k D L E,k I K B,k I J G,k D J G,k E S D,k G L E]), ([P F J O,N I K M,P Q R S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k K K F,k K T B,k E G K,k A A F,k A A I,k A T O,k A T S,k A T T,k D E D,k D L F,k D O A,k D S M,k I R M,k G D L,k A T M,k B J G,k A D R,k A F O,k G L B,k E Q A,k E J T,k F D D,k A F M,k F M Q,k D G O,k K T D,k J B G,k E O I,k K D F,k F D B,k F Q G,k E I J,k J T R,k K B F,k B F M,k E E T,k E G R,k K T G,k A E J,k A E T,k E Q R,k E R D,k E R K,k F G M,k E S D,k G O F,k I K B,k K F I,k D G E,k D E S,k D S I,k K T F,k F J O,k E K J,k E K K,k I T Q,k J Q G,k D G I,k K A F,k I B T,k I J F,k D S L,k J S G]),
  ([N K O S,P L Q S,N I K M,P M Q R,P Q R S],[k A A A,k A A B,k A A G,k A A M,k K B F,k K T I,k E L B,k I R M,k E G R,k K B E,k I S M,k E I J,k J Q L]), ([P O S T,P A B D,N F I L,N I M Q,P L Q S,P I L Q,N I K M,N K M Q,N E J K,P J K O,P Q R S,P M Q R],[k A A A,k A A B,k A A L,k A A M,k E B L,k K T J,k J O I,k B M T,k D O A,k G D B,k F D Q,k F R F,k B K I,k J Q T,k D D B,k K F I,k F A T,k D S I,k G T M,k D G I,k E Q E,k G F B,k J I O,k D O G]),
  ([P B D F,P M O S,P D G L,P G L M,P A B D,N A J K],[k A A B,k A A L,k A A M,k G F B,k D O A,k G Q I,k E Q D,k J G S]), ([P A B D,P J K M,P Q R T,N J O Q,P D G L,N I K M,N E J K,P L Q S,P I L Q,P Q R S,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k G D D,k K T I,k K T J,k J O I,k A A F,k B J I,k J T A,k B G L,k B M T,k E E I,k E G R,k J A G,k B K I,k E J T,k B G J,k B G R,k I K B,k K T K,k D E S,k E O I,k F D J,k F Q R,k K T L,k D I T,k G O D,k D G I,k E R J,k D S I,k D S K,k I D K,k F O S,k D S L,k J S F,k J S I,k K A L,k I I G,k E R O]),
  ([N L Q R,N G L Q,N I K M,P Q R S,P M Q R,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k D E M,k D L R,k D O T,k E A G,k E D S,k E K J,k E G K,k A A F,k A A I,k I R M,k E K K,k G D L,k A D S,k A F Q,k A O R,k E I J,k E J T,k G I S,k I S A,k F L Q,k G D D,k K T M,k E G R,k B S T,k G E G,k G O E,k F F A]), ([N A B D,P L Q R,N I K M,P M Q R,P Q R S,P O R S,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E G K,k E L B,k E L D,k A A F,k A A Q,k B S S,k B S T,k B T E,k A A I,k I R M,k F R O,k B M R,k K D F,k F J E,k F M O,k G D L,k B T S,k D R I,k D A J,k E D B,k E J T,k F F R,k G K M,k I S A,k G R S,k F I K,k F D J,k G B T,k G D D,k D D M,k B G J,k E G R,k G F M,k D T J,k D T M,k J M T,k G A K])
]
private def rs13 : List (List Lit × List Cid) := [
  ([P I L Q,P L Q R,P K O S,N I K M,P A B D,N G L Q,N J O Q,N F J O,P Q R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k D O D,k E F O,k E F Q,k J A G,k J R K,k B F A,k E G K,k A A F,k G D L,k B S F,k F B T,k G A E,k J F S,k E J T,k E L M,k D E A,k E Q D,k I R S,k I S A,k D G I,k B J F,k G B T,k F O Q,k E O G,k J M R,k K A R]), ([N J S T,P F I Q,N G I Q,N F K O,P L Q R,P O R T,P J K M],[k A A G,k A A L,k A A F,k B J I,k K A L,k K A R,k K D I,k J D J,k E J D]),
  ([P J K M,P L Q R,N G I Q,P Q R S,P A B D,N I L Q,P D G L,N I K M,P M Q R,P O R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B R E,k G D D,k E L A,k E L B,k A A F,k A A I,k G B T,k D S M,k I R M,k K T J,k D Q B,k E G R,k G B G,k K D F,k G D J,k E K A,k E O G,k F D J,k F Q R,k F T E,k G D B,k E I G,k G F E,k K T L,k D I T,k I K B,k K F I,k D I O,k D G O,k D E S,k D S E,k F Q F,k G O R,k D S Q,k D G K,k F K B,k K T S,k E R O,k F J T,k I I Q,k J G R,k K D J,k E J D]), ([N G L Q,N I K M,P Q R S,P M Q R,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k K T I,k K T O,k E G K,k E L B,k A A F,k A A I,k I R M,k E M R,k I T S,k K B E,k K D F,k G D L,k B S F,k E J T,k K T Q,k K T R,k D O K,k E Q J,k D I E,k K T T,k G R I,k I R T,k I S A,k E I Q,k D K J,k J O K,k G J B,k E R A]),
  ([P L Q R,P I L Q,P O R S,N F J O,N I O Q,N F G L,P Q R S,P G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J O A,k J R K,k F T B,k J M D,k B E T,k E G K,k E L B,k A A F,k D E D,k D O A,k G D L,k D F F,k B E S,k F M T,k G A E,k J F S,k K B E,k K B G,k E D B,k F K J,k D B K,k D G E,k D T F,k D T R,k A D A,k E Q D,k G A G,k I S E,k F A O,k B T E,k J M R,k G R B,k K A R,k G B T,k E O G]), ([P J K M,N A B D,P Q R S,P M Q R,N L Q R,N G I Q,N I O Q,N I K M,P B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k G D D,k K T B,k E G K,k B S S,k B S T,k B T E,k F F A,k D S M,k I R M,k B G L,k E G R,k F J E,k A K M,k B G J,k G O E,k A K L,k D D K,k D T M,k D T R,k D T T,k B T S,k A D K,k I S O,k J R B,k F F R,k G D B,k I E B,k E D I,k J S F,k J S I,k K A L,k J F T,k F B K]),
  ([N A B D,P M Q R,P Q R S,N I K M,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k K T B,k L A A,k B E T,k E E D,k E G K,k A A F,k B S S,k B T E,k A A I,k D S M,k I R M,k E M R,k I T S,k J A B,k B E S,k J A E,k F J E,k G D L,k B S F,k B B G,k B A R,k B F Q,k A M J,k D D D,k E D B,k D R E,k L A B,k G E D,k J A A,k D T B,k L A D,k E J R,k E E T,k G R B,k I R T,k B Q E,k K B F,k A E S,k E I Q,k F F G,k F F E,k A E R,k J M E,k E F D,k I S I,k F J D,k D S I,k G D Q,k G E I,k G M E,k I A R,k E D I,k E D J,k K D D,k J F E,k E T J]), ([P D J K,P B D J,P A B D,P Q R S,N F G L,N J O Q,P J M O,P I Q S,P I L Q,P M Q R,P K O S,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k K R O,k A E S,k E Q T,k E R A,k E G K,k A E K,k E R R,k J B O,k J F B,k J O I,k J O O,k J T G,k I A D,k E G G,k B D D,k D M T,k I M E,k K I I,k D F B,k D R R,k F J E]),
  ([P I J S,P A B D,N F G L],[k A A A,k A A B,k A A G,k A A M,k E G K,k D O A,k F M T,k J F S,k D G E,k E Q D]), ([N J K M,N K O Q,N F G L,N D J K,N G M Q,P A B D,P M Q R,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k D J A,k D Q K,k D Q O,k L A G,k E G L,k A A F,k D O A,k I R T,k A E J,k B O A,k K B F,k J R M,k E D O,k E G A,k F G Q,k D T M,k I K R,k I K T,k K I A,k D F B,k D F F,k E I B,k F J E,k F K K,k G Q T,k D R L,k J S M,k E A M,k G R D,k E O I,k D G E,k J G E,k E Q D]),
  ([P J K M,N D J K,P Q R S,N G I Q,N F I L,P A B D,N F G L,N I K M,P M Q R],[k A A B,k A A G,k A A J,k A A L,k A A M,k L A G,k G D D,k K T I,k D I T,k D O A,k J R M,k E G R,k A E J,k G O F,k F G M,k D G E,k K I A,k E Q D,k D T M,k D T T,k I S O,k J R B,k F D J,k J G S,k G F B,k D O E]), ([N D J K,P A B D,P Q R S,N F G L,P M Q R,N G I Q,N F I L,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A G,k L A J,k E G K,k A A F,k A A I,k J R M,k D Q K,k I R T,k E D O,k G D L,k B B O,k F T M,k D O M,k L A I,k D F R,k E Q J,k G D F,k A I D,k D I I,k I K T,k G S D,k D F F,k E A M,k G Q T]),
  ([N E J K,P I M O,N I M Q,P D J K,P K O S,N F G L,N B E G,N J K M,P F G M,P G L M],[k A A A,k A A B,k A A M,k I K Q,k I K T,k E E E,k D S M,k D J G,k D A E,k E S E,k G E K,k D S I,k F A M,k I S I]), ([N J K M,P M Q R,P Q R S,P J M O,N F G L,P D J K,N L Q R,N G M Q,P A B D,N J O Q,P I Q S,P I L Q,P K R S],[k A A A,k A A G,k A A J,k A A M,k B Q S,k L A G,k E E E,k E G L,k E L F,k A A I,k I R T,k E D Q,k J R M,k K B F,k G D I,k D L O,k D T M,k L A F,k E I Q,k G I S,k G J A,k G J B,k A F I,k D A K,k D K M,k D L G,k L A L,k F L R,k E F D,k I S I,k F E D,k F R R,k D L B,k D S I,k G E M,k G I T,k G I M,k D J G,k D J B,k F J E,k J T G,k D F B,k F A B,k I M B,k G D S,k I A B]),
  ([N I K M,P Q R S,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k K S S,k B F A,k E E D,k E G K,k A A F,k A A I,k D L F,k D S M,k E M R,k K T I,k L A A,k L A E,k G D L,k B S F,k I T S,k J A E,k J A B,k E L M,k B B G,k E J E,k B F Q,k A R L,k L A G,k L A B,k L A K,k J R M,k B B O,k B G I,k E M I,k B Q E,k L A M,k B J F,k E Q R,k F A J,k F Q R,k F Q S,k A E O,k E O I,k E G R,k D G E,k F R F,k I S M,k G O A,k J Q R,k F L Q,k D T T,k I K B,k G J A,k A M J,k D J G,k A M I,k G E K,k D A E]), ([N F G L,N A D J,P I K M,P A B D,N B F G],[k A A A,k A A B,k A A G,k D A K,k B E T,k E E D,k A R L,k B E S,k G E M,k K I B,k D K S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F I L,N A D J,P I K M,N B D J],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B E T,k E A T,k E E D,k E G K,k G A F,k J L O,k D E D,k B E S,k G J B,k B J G,k A D A,k D E F,k D L J,k F T R,k D B L,k G E G,k G I S,k B F B,k F O M,k L A Q,k A B T,k F L Q,k D R T,k I K E,k G I T,k D B E,k B T T,k A G E,k G E L,k F L J,k D J S]), ([P D J K,P Q R S,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k A K B,k B E T,k E G K,k A A F,k A A I,k G A F,k J L O,k A T O,k D S M,k I R M,k A K F,k F Q J,k F Q K,k G T T,k B E S,k B J G,k A T M,k A K E,k B Q L,k E O I,k K D F,k F R L,k D E F,k D L J,k F T R,k A K O,k E O K,k E I J,k G I S,k B F B,k F Q L,k F A J,k F F A,k F L Q,k A B T,k G E G,k L A R,k I K F,k J A G,k J A Q,k D B F,k F J O,k F K A,k I T Q,k D J K,k I J R,k G L E,k E S D]),
  ([P F I L,P D E F,P A B D,P Q R S,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L A S,k B E T,k E K T,k E L D,k A A F,k A A I,k J L O,k A T O,k D O A,k D S M,k I R M,k D I T,k B E S,k B G B,k G B K,k B J G,k A T M,k A S M,k A T E,k B Q L,k F J O,k G A S,k I S R,k A S Q,k E O K,k E O I,k K D F,k E Q A,k F J Q,k G S O,k F K A,k E I J,k D G O,k A F B,k I T I,k I T Q,k A J O,k E S D,k J T M,k J T R,k I J L,k D S T,k J D M,k I J J,k E I M,k K B L]), ([N M Q R,P D E F,P M Q S,N I J O,P I K M,P F G K,N J O Q,N F I M],[k A A B,k A A M,k K L G,k E E R,k D S M,k J Q D,k F J Q]),
  ([P F G L,P A B D,P I K M,N J O Q,P Q R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L A S,k B E T,k E E D,k A A F,k A A I,k B G F,k A T O,k D D B,k D I T,k B E S,k G B K,k B G E,k A T M,k A B E,k A E J,k B Q L,k E J T,k A S D,k A B I,k E O K,k I S A,k F B O,k I K E,k D E S,k G O K,k L A T,k A M Q,k K I B,k D M J,k D R T,k E O S,k F J F,k F J I,k F J J,k F J L,k D G O,k J L S,k J R E,k L B A,k E O I,k K D F,k J R M,k J S M,k D T B,k E B E,k I T A,k E K K,k J F M,k J Q A,k E R J,k G S Q,k G T O,k D S Q]), ([N E F G,P M Q R,P Q R S,P I K M,P A B D,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A S,k L B B,k B E T,k E E D,k E G K,k A A F,k A A I,k B G F,k G A F,k J L O,k I R M,k D I T,k A M J,k A R L,k L A G,k B E S,k B G E,k B J G,k A M I,k K I B,k J R E,k J R M,k J R O,k B A R,k D T F,k E R D,k D F F,k D M J,k E O I,k D R E,k F K G,k F K K,k F K L,k E O S,k B B Q,k D G E,k B B T,k F O K,k D R Q,k K J S,k E R J,k J O R,k J T R,k J K O,k I B S,k D R R]),
  ([N J O S,N D E F,N I J O,N L Q R,P O S T,P J R S,N F G L,P M Q R,P Q R S,P I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k J T R,k J O R,k L A S,k B E T,k G A F,k J L O,k D D B,k D I T,k B E S,k B J G,k A E K,k D O I,k K F R]), ([P M Q R,P A B D,P Q R S,P I K M,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k G B M,k L A S,k L B B,k L B D,k B E T,k E G K,k A A F,k B G F,k G A F,k I R M,k D D B,k D I T,k L A G,k B E S,k F G A,k F J E,k F R S,k F R T,k F S B,k A B E,k A E J,k J R E,k B A R,k D O I,k A E D,k D F B,k E M A,k A B I,k E O I,k K D F,k E Q J,k D G E,k J S M,k E D S,k L B E,k D I B,k E R J,k F B S,k G T S,k I M J,k E D M,k E G G,k G T J,k J K Q]),
  ([P A B D,P Q R S,P I K M,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k K R O,k L A S,k L B B,k L B F,k B E T,k E E D,k E G K,k A A F,k A A I,k B G F,k D I T,k A R L,k L A G,k B E S,k G B K,k B G E,k A E K,k K I B,k B Q L,k G O O,k D M J,k E O K,k A Q J,k E O S,k J R F,k D F Q,k D G E,k E B R,k F M R,k F O D,k G T G,k E I S,k E R J,k J Q D]), ([N M Q R,P D E F,P M Q S,N I J O,P I K M,N J O Q,N G I M],[k A A A,k A A B,k A A G,k A A L,k A A M,k E G O,k J L S,k E I S,k B E T,k D S M,k I R M,k F J E,k E J L,k J Q D,k B E S,k F J Q,k B A R,k I S Q,k D R E]),
  ([P J O S,P D E G,P G L Q,N K O S,N K M Q,P F G K,P D E L,N J O Q,P O S T,P A D J],[k A A L,k K R O,k F A T,k I D I,k K K F,k E D J,k I S Q,k J K Q,k E A A,k G S T]), ([P Q R S,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L A O,k B E T,k E G K,k A A F,k A A I,k D S M,k I R M,k B G F,k G A F,k J L O,k L A S,k L B G,k B E S,k G B K,k B G E,k B J G,k D D B,k B S S,k B S T,k B T A,k B T E,k B A R,k D T F,k B Q L,k F J E,k F J O,k G O L,k F L J,k G O M,k F K G,k F K J,k F K K,k F K L,k E O K,k D R E,k J L S,k J R E,k L B I,k E O I,k K D F,k J S M,k E A G,k E B E,k L B J,k J Q A,k J T R,k E D J,k I T L,k I B L,k E J R,k J T M,k J O S,k E B D]),
  ([N A B D,N D J K,N G L Q,P E Q R,N I K R,P I K M],[k A A B,k A A G,k A A J,k A A L,k B S T,k B T F,k G A F,k G O L,k I F I,k D T I,k D D M,k F E M,k G D R]), ([N F J O,P G Q S,N D F G,N J O S,P A B D,P I K M],[k A A A,k A A B,k A A L,k J F G,k B E T,k E E D,k I S R,k D G G,k B E S,k E O S,k D M J]),
  ([P D E G,N D F G,N I K R,P I K M,P G Q R,P A B D,N J O S,N G L Q,N D J R,N D J K],[k A A B,k A A G,k A A L,k A A M,k K R O,k I G B,k G O L,k G A F,k D O A,k E A S,k D J O,k D T I,k L B M,k E Q A,k D G G,k G I Q,k J B K,k F O M]), ([N D J K,P D E F,P G Q R,P K R S,N K M R,N J O R,N I K R,P I K M,N J O S,N G L Q,P F Q R,P J R S,P E Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D Q L,k L B L,k D I T,k E G K,k A A F,k A A I,k A T O,k D O A,k D S M,k J T J,k E R M,k F J E,k B M B,k A T M,k E O I,k I F S,k D R I,k A O D,k G O Q,k A Q S,k L B O,k D G B,k D F I,k A M L,k I Q M,k J D D,k J D F,k A I F,k E Q A,k F K A,k A F B,k D G O,k I O J,k E S D,k I J K])
]
private def rs15 : List (List Lit × List Cid) := [
  ([P D E F,P K R S,P I Q R,P I K M,P G Q R,N K M R,N J O R,N I K R,N J O S,N G L Q,P F Q R,P J R S,P E Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k B I A,k L B Q,k E L G,k E G K,k A A F,k B O E,k G A F,k A T O,k D E D,k D S M,k F A J,k F F A,k F Q R,k E G B,k D E G,k A T M,k A D A,k L A R,k E O I,k G E G,k A S L,k A T B,k F O M,k I S R,k A S Q,k D B M,k F K A,k J B S,k D J K,k I J Q,k G L E,k E S D]), ([N I J O,P I K M,P F Q R,P I Q R,P G Q R,N K M R,N J O R,N J O S,P E Q R,P L Q R,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B F R,k E G Q,k J M K,k J M J,k E L G,k E L B,k G A F,k I R M,k E M A,k B B B,k D L L,k E I K,k B B G,k G I S,k K B Q,k F L Q,k J O T,k L B R,k D E S,k D F D,k I K E,k I O T,k D K J,k F L J,k G I O]),
  ([P I K M,N J O S,P L Q R,P F Q R,P I Q R,P G Q R,P E Q R,P K Q R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B E T,k E E D,k E G K,k E L B,k A A F,k G A F,k J L O,k A T O,k D O A,k D S M,k I R M,k B E S,k B J G,k A T M,k D L J,k D T F,k F T R,k B F B,k J T J,k J T L,k B R L,k E O I,k B M I,k L B S,k F K G,k F M R,k F R S,k G L G,k I S L,k B S T,k D F F,k D F I,k D E S,k E Q A,k E S B,k E S D,k F J F,k D G G,k D G O,k I G S,k D R T,k J D F,k K G E,k F K A,k J E I,k I O J,k E I K,k I J K,k K B Q]), ([N D E G,P K R S,P O S T,P A B D,P F J O,P G Q R,P D E F,N K M R],[k A A B,k A A J,k A A L,k A A M,k A G B,k D F I,k A T O,k D O A,k D S M,k A T M,k E Q A,k D G G,k D G O,k J D F,k F K A,k D J K,k I O J,k G L E,k I J K,k E S D]),
  ([P B E F,P D E G,P G Q R,N B E G,P A B D,P O R S,P F J O],[k A A B,k A A M,k D S M,k E S F,k G L E,k D A F,k E S B,k I G T]), ([P F I L,P D E F,P I Q R,P G Q R,P A B D,P O R S,P F J O,P O S T,N I K M,N J O S,P M R S,P L Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k E G K,k E L B,k A A F,k A T O,k D S M,k I R M,k F J E,k A T M,k A O B,k E I F,k F K D,k I S B,k J F A,k J T L,k D T J,k E I K,k E G S,k K B Q,k L D A,k G O E,k E Q R,k G J A,k L D B,k D J I,k D J K,k J D F,k F K A]),
  ([N B E F,P D E F,N J O S,P M R S,P G Q R,P G L M],[k A A A,k A A B,k A A G,k A A L,k A A M,k E G K,k A T O,k F J E,k A T M,k D J G,k D J I,k D J K,k I S A,k F K A,k J T L,k J D F]), ([N K M R,P B E G,P D E G,P L Q R,N I K M],[k A A A,k A A B,k A A G,k A A L,k A A M,k E G S,k J M L,k E L G,k E G K,k I R M,k D T J,k G J A,k G O E,k F F A]),
  ([N F G L,N G I Q,N J O R,P L Q R,N B D F,N E F G],[k A A A,k A A B,k A A G,k D G E,k D R I,k E G K,k B B G,k F M R,k J M K]), ([P D E F,P F J O,N I K M,P G Q R,P A B D,P L Q R,N J O S,P M R S,P G L M,P I Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L D E,k E G K,k A A F,k A T T,k D O A,k D S M,k F G A,k B J G,k E Q A,k A O B,k F G E,k G L E,k K T D,k E M S,k E O I,k E S B,k F G I,k L D D,k J E T,k D G I,k L D G,k I R S,k I S A,k I I A,k J T L,k E M J,k L D A,k L D B,k L D F]),
  ([P F G L,P D E J,P E F G,P G L M],[k A A B,k A A L,k A A M,k I K E,k I S A,k F L Q]), ([P F J O,P A B D,N I K M,P M Q R,P L Q R,P I Q R,P G Q R,N J O S,P M R S,P O Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K T I,k E G K,k A A F,k A T T,k I R M,k E G J,k B J G,k J T Q,k E J T,k K T D,k L D I,k B R L,k D E S,k D E T,k D F D,k B M I,k F R S,k F S G,k J M K,k J Q E,k B B G,k D L M,k D O K,k I Q D,k G I S,k E Q J,k L D J,k D I E,k D K J,k G Q R,k G I O,k G J B,k A G R,k E Q S,k A I D,k G R A,k K F I,k J T D]),
  ([P J K M,P E F I,N I K M,P B D J,P D E J,P M Q S,N J O S],[k A A L,k J T K,k F F A,k F L Q,k K F I]), ([N F G L,P A B D,N I K M,P M Q S,N J O S,P F Q R,N I M R,P J R S,N I L Q,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L A G,k B M F,k B M G,k D K J,k D M G,k D R I,k B E T,k E G K,k A A I,k B F S,k G I O,k A M F,k B F J,k F J E,k G J B,k G O A,k B J B,k E L T,k D F D,k E R M,k L D L,k E R L,k I Q D,k I Q G,k I Q L,k I R T,k G R A,k A I A,k A L B,k E Q S,k A I F,k E F D,k A M A,k I A B,k E I Q,k F E B,k I G R,k G F T,k A L J]),
  ([P E F Q,P B F I,N F G Q,N A K M,P D E J,N D K M,P F Q R,N J M R,N I L R],[k A A B,k A A G,k A A J,k A A M,k I Q K,k I Q A,k A A F,k I R M,k G G A,k E I F,k G R T,k G D S,k G I O,k D A L]), ([N J K M,P A B D,N F G Q,N G O Q,P F Q R,N I L R,N J O R,N I L Q,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E E E,k E G L,k A A F,k A A I,k I R M,k I S A,k D L M,k E I F,k E J T,k E K A,k G I S,k I S B,k F E B,k F R Q,k J T E,k B L E,k D K T,k D M L,k D S E,k L D O,k E O S,k D F D,k D G G,k F J E,k D J I,k D R Q,k G I T,k G S E,k G F T])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P A B D,N J O S,P M R S,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L B K,k E G K,k D S M,k I R M,k E M R,k B R O,k E D L,k E G J,k E K S,k E M Q,k E M T,k E O D,k E O Q,k E O R,k G A A,k L B T,k B F Q,k L D K,k E F R,k I S L,k I T S,k J F I,k B S L,k J Q E,k B B T,k J E S,k B S M,k E M A,k B M I,k J D D,k J M K,k B B G,k D L M,k D T J,k L D M,k G I S,k J D B,k E K L,k J Q B,k L D Q,k F L Q,k J T D,k J T L,k I K E,k E G R,k A M M,k D J I,k A M L,k D F I,k G O E,k L D F,k F A J,k D A F,k G E K]), ([P J K M,N A B D,P L Q R,N I K M,N J O S,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k J T L,k E G K,k B S T,k I R M,k E G S,k J M L,k D E I,k D T J,k G E G,k G O E,k F F A]),
  ([N I L Q,N A B D,P E Q R,P G Q R,N J O S,N L M R,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E G L,k A A F,k B S S,k B S T,k B T F,k A A I,k A T R,k I R M,k F J E,k B B I,k D T J,k E I F,k B B G,k F K G,k F K I,k I S B,k D R I,k E M A,k D S E,k I S A,k B M F,k B E E,k E J T,k E K A,k E K L,k F J B,k B L E,k J Q B,k J D A,k I F J,k D D E,k G L A,k G D Q]), ([N J O S,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L B K,k L D R,k B E T,k E G K,k A A F,k D E D,k E D L,k E G J,k E K S,k E M Q,k E O D,k E O Q,k B T E,k E L L,k L B T,k J T O,k B F A,k L D S,k E F A,k L D T,k B O O,k J M D,k J M G,k B K M,k B L R,k B K L,k B L G,k B M F,k E D E,k E K B,k J M K,k G R B,k I S A,k F M R,k F A O,k D B K,k A D A]),
  ([N F G L,P J K R,N J K M,P M R S,P E Q R,P O Q T,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B J O,k E B A,k E E E,k E G L,k E L I,k A A F,k B S S,k B S T,k B T A,k B T B,k B T E,k B T F,k A A I,k D O A,k D S M,k I R T,k B L R,k A R F,k B O O,k E D O,k F J E,k B L Q,k A M G,k F L T,k A M J,k D D D,k F L G,k F K Q,k I K T,k D T A,k G E D,k F F G,k G R B,k G R F,k G R I,k D D S,k E D B,k B T J,k B T K,k A D M,k J J R,k J O F,k K D A,k K D B,k F E E,k D R K,k D T L,k B K O,k D B K,k G E J,k B K Q,k E T I,k F A E,k G K O,k J G G,k I F F]), ([P J K R,N A B D,N J K M,P M R S,P E Q R,P O Q T],[k A A A,k A A B,k A A G,k A A J,k A A M,k L E B,k E G L,k E L I,k A A F,k B S T,k I R M,k I S A,k B O O,k D E L,k E A E,k A D S,k G O L,k G E G,k F F G]),
  ([N A B D,N J K M,P O Q T,P E Q R,P G Q R,P L Q R,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L E D,k E E E,k E G L,k A A F,k B S S,k B T F,k A A I,k I R M,k J B O,k J B R,k J M D,k F J E,k I F M,k E I F,k B D B,k D E I,k D D E,k I S B,k B B G,k G E G,k D S E,k D R I,k A E S,k G D Q,k G E I,k I S A,k J B Q,k A E R,k E J T,k E K L,k F J B,k K D B,k G L A,k E T J,k I F J,k J O J]), ([P B D J,P D J K,N D K M,N G O Q,N J M O,P A B D,N F I L,P F G L,P G Q R,P L Q R,P F Q R,N A K M,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E Q T,k E R A,k G F T,k E E D,k E G K,k A A F,k J B Q,k J B R,k J M D,k E E L,k E K L,k D M L,k J O J,k E O S,k D G G,k G S E,k D K Q,k D R Q,k G I O,k F J E,k G R O,k D F D,k I Q A]),
  ([P E F G,P F G M,N F I L,P G Q R,P L Q R,N G L M,P M R S,P K S T,P K R S,P F Q R,N J M O,P F G O,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k F S M,k I L I,k A R M,k E G K,k I K E,k A A F,k A A I,k B E D,k F J E,k D L Q,k E J T,k E K L,k D F D,k A F Q,k F E B,k F R Q,k G I S,k F L T,k F M A,k F M B,k J B R,k J M D,k J O J,k D K T,k L D O]), ([N J K R,N B D J,N E F G,N F I L,P G Q R,P L Q R],[k A A A,k A A M,k E E F,k J M D,k J B R,k D S E,k D J I,k G I T]),
  ([P E F I,P F G Q,P D E I,P M R S,N A D J,P G Q R,N I M Q,N E F G,N D K M,N B D J],[k A A A,k A A B,k A A J,k E A T,k E E D,k D E S,k G I T,k G R R,k B T T,k J B M,k G E L,k F L O,k D K D]), ([N E F I,N B D K,P G Q R,N D K M,N B E G,N E I L,P D F I,P M R S,N A D J,N I M O,N F I L],[k A A B,k A A M,k D S G,k D J J,k D S M,k F Q B,k G E K,k D A F,k D A G,k I Q F,k G K I]),
  ([P D J K,N I M Q,P G Q R,P M R S,N I M O,N F I L,P A B D,P K S T,P K R S,P L Q R,N G L M,P F Q R,N J M O,P F G L,N G M O,N G O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A R M,k E E D,k E G K,k A A F,k A A I,k D L F,k B B E,k E E L,k E J T,k D T L,k F E B,k F R Q,k L E F,k A E O,k G J A,k G J B,k D G I,k D K L,k D K Q,k L E G,k D E S,k L E I,k A G E,k F A O,k I J D,k G R T,k E R T,k L E K,k G E Q,k L E J,k D D E]), ([P F G L,N J K M,P M R S,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L E A,k E E E,k E G L,k E L I,k A A F,k A A I,k A T O,k A T R,k D S M,k I R M,k I S A,k E D L,k E G J,k E K S,k E M T,k E O Q,k F T T,k B O O,k A S B,k E I F,k B E A,k E A E,k E J T,k G A A,k E L S,k I S B,k B D J,k B D T,k B L A,k F T L,k J M A,k K D A,k K D B,k L E E,k B D M,k B F M,k B L B,k I T R,k D F R,k B D L,k L E L,k A I D,k D I T,k G O L,k I K E,k I L A,k D F I,k D E S,k D F K,k I Q J,k G Q S,k G R A,k B K O,k D D J,k I O L,k I Q F,k B K Q,k E R O,k F B K,k I I L,k J G Q,k D G S,k D M O,k E O S]),
  ([P B D F,N D J K,N J K M,P D E G,N J O Q,P G L Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D Q M,k L B K,k L E A,k E E E,k E G L,k B E T,k A A F,k D O A,k I R T,k B O O,k E D L,k E K S,k E M T,k E O Q,k F T T,k B E S,k F E G,k G A A,k J J E,k E L S,k B F Q,k B J A,k L E E,k B I T,k E O S,k E Q D,k D M J,k D M S,k J G B,k J G Q,k J G K,k A T G,k J J B,k J A L,k G O E,k E D B,k I O O,k G Q B,k D F T]), ([P B D J,P D E I,N J O Q,P G L Q,P F G K,P F G O,N J K M,P D E G,P M R S],[k A A A,k A A G,k A A M,k A A O,k L B K,k L E A,k L E M,k E B A,k E L I,k A S A,k I R T,k E D L,k E O Q,k F L E,k B O O,k J J E,k J J I,k E L S,k J O M,k F F G,k L E B,k B K L,k L E O,k E R J,k L A G,k E R M,k D G E,k G O F,k G S A,k G T J,k I G F,k J J B,k J J K,k E K R,k F L K,k J R I,k E B B,k B K A,k B K D])
]
private def rs17 : List (List Lit × List Cid) := [
  ([N E F G,N J K M,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L B K,k L E A,k L E M,k B F D,k E E E,k E G L,k E L I,k A A F,k D E S,k D L F,k D S M,k I R T,k E M T,k E O Q,k A M J,k A R L,k D J G,k D R I,k B F B,k A R F,k B O O,k F J Q,k G A A,k A M I,k A M Q,k J J E,k B A T,k I T S,k I T T,k B F Q,k D F F,k D F K,k B J A,k D R F,k B B G,k B D L,k B I T,k J M D,k D R Q,k L E Q,k A E O,k D I T,k G I T,k G J B,k D G E,k D G I,k F A O,k D S K,k D A K,k F O G,k F Q B,k G E K,k G E M,k A T G,k D A E,k J A L,k G J A,k E D B,k I O O,k G K J,k D A J]), ([P J K R,P D J K,N J K M,P E F L,N F G L,P K R S,P D E J],[k A A A,k A A G,k F A O,k F L T,k E G L,k A A F,k I K R,k G E S,k D E E,k A D O]),
  ([P D J K,N J K M,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L E A,k L E M,k L E R,k E G L,k E L F,k E L I,k A A F,k A A I,k I R M,k I R T,k E G J,k E M Q,k E O Q,k E O R,k A R L,k F G A,k F J E,k F R S,k B O O,k E I F,k F S G,k A E D,k B S S,k D F B,k D F D,k E L S,k D G E,k D G I,k G O A,k A I K,k L E S,k E Q J,k J M D,k B B G,k D E A,k D I E,k D K J,k G E S,k G I O,k G J B,k A D D,k E R A,k E R J,k F B A,k J O M,k G R T,k I Q D,k I Q A,k G T B,k J O J,k E I Q,k K D K,k F E B,k J T B,k E D R,k G F T,k G S F]), ([N J K M,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L B K,k L E M,k L E R,k L E T,k E E E,k E G L,k A A F,k I R M,k I R T,k E G J,k E M T,k E O Q,k A R L,k D I T,k A R F,k F G A,k F J E,k F S A,k E D O,k E I F,k A E K,k F S I,k A E D,k B S S,k D F B,k D F D,k G R I,k J R J,k G O O,k B D L,k D G I,k A Q J,k A I K,k D F Q,k E Q J,k A I D,k D I E,k I K R,k I K T,k J J E,k E G A,k E G E,k D F F,k B E K,k J S A,k G Q T,k D I I,k E R O,k I O Q,k I I M]),
  ([P E F L,N I J S,P F L M,P M R S,P D E I,P K R S,P F Q R,N E K M,P L Q R,P G L Q,N E J K,N D J K,N F G L],[k A A B,k A A G,k A A J,k A M J,k G O K,k I K B,k D F D,k J J B,k I Q R,k F L K,k J R G,k I K M]), ([N B D F,N I J S,N J O Q,P L Q R,P G L Q,P J K M,N D J R,P F G O,N D J O,P F G K,N D J K,N F G L,N I K M,N B J K],[k A A G,k A A O,k D G E,k A I L,k G O F,k G T J,k I G F,k K E F,k J J B,k J J K,k E K R,k B J M,k I G G,k J R I,k B K A,k E E K]),
  ([P A B D,P K R S,N D J K,P G L Q,P M R S,N J O Q,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L D R,k L F A,k L A G,k B E T,k D D B,k D I T,k E E D,k E G K,k A R O,k A A F,k D O A,k E G J,k E M T,k E O Q,k B J I,k J T A,k B E S,k A B E,k A E J,k A E K,k E R J,k G A A,k B K G,k E D B,k E G A,k B A R,k E T G,k F G M,k G O O,k I D G,k K K F,k B F Q,k B K L,k A Q J,k A Q S,k I T S,k E R M,k D F Q,k D G B,k B B G,k B B T,k G T G,k A I F,k I M K,k I M L,k D F F,k D F K,k L F B,k D F B,k F J E,k D R E,k D R Q,k I S Q,k J J J,k F D M,k J R G,k L F D,k E O S,k E Q D,k G F B,k D M J,k J I A,k J G K,k G Q E,k G Q F,k J J B,k E B F,k D F T,k G O B,k I S O,k I O O,k D T Q,k J G B,k B I T]), ([N D F L,P D I K,P L Q R,P I L Q,N F J O,N F J R,N I O Q,N B J K,N D J K,P G L Q,P J K M,P K R S,N A B D,N F G L],[k A A G,k A A J,k A A L,k A A O,k J E I,k J O A,k A I O,k A A F,k B T E,k A J A,k G B S,k B T K,k B T L,k E D B,k F E R,k J J B,k G J J,k D O O,k G Q J,k J D R,k I S O,k E M O,k J M T,k G B T]),
  ([P D I K,N A B D,P K R S,P L Q R,P G L Q,N D J K,N F G L,P I L Q,N F J O,N F J R,N I O Q,N B J K,P J K M],[k A A A,k A A B,k A A G,k A A J,k J E I,k L F F,k E G K,k G O S,k B S S,k A I Q,k A J B,k F J E,k G O F,k D D D,k J J B,k F E R,k F O R,k G D Q,k D R T]), ([P K R S,P G L Q,P M R S,N D J K,N F G L,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L E A,k L F A,k L F E,k B E T,k E G K,k A R O,k A A F,k D S M,k E M T,k E O Q,k B J I,k J T A,k A A Q,k B S S,k B S T,k B T E,k B E S,k G A A,k B K G,k E D B,k F J E,k F J Q,k F L B,k B A R,k B F Q,k B K L,k I T S,k D A E,k D R E,k F J S,k B B G,k I S Q,k G Q L,k J J J,k F I M,k L F G,k A J S,k G Q O,k D T F,k J R G,k F G J]),
  ([N K R S,P D E K,P B D J,P L Q R,N I J O,P M R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k B O O,k E L B,k I R M,k E D A,k B O G,k B O Q,k K B Q,k B R L,k A R B,k E I K,k G T G,k J M K,k F F M]), ([N F G L,N D J K,P M R S,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L B K,k L E A,k L F A,k D I T,k E G K,k A A F,k E G J,k E O Q,k J T A,k A E K,k F T T,k E G A,k G O O,k A Q J,k D F Q,k L F J,k L F I,k A S I,k D E A,k D K J,k D M G,k D R I,k A S F,k F B T,k G I O,k G O F,k F B E,k F J E,k D D I,k B S S,k D F D,k E R J,k G T G,k I Q R,k J R G,k E G R,k I K M,k B J M,k G T A,k B K A,k E I B]),
  ([P K M R,N I J S,P A B D,N J O Q,N D J K,N G I K,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k J R G,k L D R,k L F A,k L F K,k D I T,k E G K,k A A F,k D O J,k D T G,k E G R,k F D M,k F T G,k J T A,k E R J,k E Q J,k B J M,k I K E,k E J T,k K K F,k B K A,k D E S,k I R S,k J A B,k J A K,k E I B,k D I E,k A T A,k G T L,k G Q I,k A S T,k G F B,k G S Q,k G I Q,k I K K,k D J O]), ([N K M R,N D J O,P G Q R,N D F G,P A B D,N F J O,N G I K],[k A A A,k A A B,k A A L,k A A M,k E G S,k B E T,k E E D,k A T O,k I S R,k B E S,k A T M,k D M J,k E O S,k D G G,k D G O,k J D F,k G T O]),
  ([P A B D,N G I K,N J O Q,N D J K,P M R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L B K,k L D R,k L F A,k L F K,k B E T,k D I T,k D Q A,k E G K,k A A F,k A T O,k E K S,k J T A,k G O Q,k B E S,k E R J,k A T M,k E J T,k D E F,k D L J,k K K F,k A S D,k J A B,k L F M,k I S Q,k L F L,k B A S,k E Q L,k E T F,k F D I,k D I M,k D B A,k F Q M,k G K D,k E G R,k I D S,k K A M,k E I T]), ([N I K M,N G I K,P B D I,N J O Q,P A B J,P O R S,P J K M,P M Q R,P D E L],[k A A G,k A A L,k E G R,k A A F,k G B T,k B J M,k J T D,k E D D,k B K A,k E T M,k G Q O,k E I B,k G L O])
]
private def rs18 : List (List Lit × List Cid) := [
  ([N G I K,N D J K,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L E A,k L F A,k L F K,k L F O,k A K M,k B E T,k D I T,k E G K,k A A F,k D O A,k D S M,k E D L,k E O Q,k E O R,k B J I,k J T A,k G O Q,k B S S,k B S T,k B T D,k B T E,k B T F,k A K L,k B E S,k F T T,k B K G,k B Q L,k B T G,k F J Q,k G O L,k B T S,k D T F,k L F J,k B Q K,k J A B,k F K J,k B K L,k E A F,k D D M,k F E J,k G D R,k G E J,k J E B,k E O O,k L F Q,k J R E,k J R G,k E O I,k I F R,k E T O,k G L R]), ([N A B D,N D J K,N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B T O,k L B K,k L E A,k L F A,k L F K,k L F R,k E A T,k E G K,k A A F,k A A Q,k B S S,k B S T,k B T A,k B T D,k B T E,k D O A,k D S M,k I R M,k E M T,k E O Q,k B J I,k J T A,k G O Q,k A R K,k G A F,k F T T,k G O E,k F J Q,k F L F,k B K G,k E D B,k B T G,k A R J,k L F J,k D A D,k D T J,k B F Q,k B K L,k L D F,k D T R,k F E J,k F I M,k J D R,k G J I,k E M O,k G Q B,k G B T,k J A I,k J M T,k D T M,k I S O]),
  ([N E G I,P K M R,P F I K,P A B D,N J O Q,N D J O,N D F G,P M R S,P D E F,N I K M,N G L Q,N I K O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D Q S,k K K F,k L B K,k L F A,k A S J,k A R I,k A A F,k D F E,k D S M,k I R M,k E K I,k F D M,k G B S,k K A A,k J A E,k G A R,k I D E,k D J L,k D T J,k E D B,k F J S,k B F Q,k A Q A,k D T R,k D F T,k J D R,k G Q L,k G Q O,k E M O,k G F D,k G F E,k G B T,k D I A,k J M T,k G T R,k D T M,k I D S,k J A I,k G K A,k G Q B,k D A J,k G F K,k G D O]), ([N B D F,P F M R,N F J R,P G I K,N A J K,N G L Q,P F I M,P G L M,P L Q R,P M R S,P A B D,P B D J,P J K O,P O R T,P G Q R,P F G Q,P D E F,N D J O,P E G L],[k A A B,k A A G,k A A L,k A A M,k F T A,k D E Q,k A R K,k I R M,k B Q T,k J E M,k A R J,k J E K,k D G O,k A I S,k G T O,k G F E,k I K K,k D I R,k G S Q,k J D I,k K A R,k E R O,k I I L,k A J D,k G J R,k D G I,k D B A,k J E I,k G F I,k D L M]),
  ([P B D F,P D G L,P G L M,P K M R,P M R S,P A B D,N A J K],[k A A B,k A A M,k G F B,k D O A,k G Q I,k E Q D,k J I A]), ([N M O R,P E G Q,P G Q R,P D E F,N D J O,N F J R,P G I K,N A J K,N G L Q,P F I M,P G L M,P L Q R,P M R S,P A B D,P B D J,P J K O,N B D F,P F G Q,P E G L],[k A A G,k J D L,k A A F,k G S R,k E O G,k I O L,k L G A]),
  ([P K M R,N D J K,P M R S,N J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L E A,k L F A,k L F K,k L F R,k L F S,k D I T,k E G K,k A A F,k D S M,k I R M,k E K S,k E M T,k E O Q,k B J I,k F D M,k F I M,k F T G,k J T A,k K A A,k G O Q,k A R K,k G A F,k E R J,k G A A,k I K B,k B Q L,k E J T,k E R M,k A R J,k K K F,k B F Q,k D E S,k B Q K,k I S M,k J A B,k F J S,k G O D,k I D D,k E I G,k L F T,k D S K,k G F M,k G J K,k G O E,k D D M,k A E F,k D F I,k I K G,k D I E,k A M L,k L G B,k L G D,k G B T,k E M O,k E O O,k I G I,k J E G,k D G I]), ([N D J K,N J O Q,P M R S],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L B K,k L E A,k L F R,k L F S,k L G E,k D I T,k I R M,k E K S,k E O Q,k G A F,k E R J,k J M L,k D L M,k D T J,k G J E,k G O E,k G T G,k D F I,k I R A]),
  ([N B E F,N E F G,N K M R,P G Q R],[k A A B,k A A J,k A A L,k A A M,k D J I,k D E S,k A T O,k J D F,k A T M,k F K A,k D J K]), ([P G I K,N B D O,N K M R,P G Q R,N A D J,P L Q R,P G L M,P F G L,N B J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B A L,k D B D,k D M A,k G A F,k D S M,k I R M,k A B F,k J M L,k D L M,k D T J,k G I S,k G J E,k G J A,k L D J,k F M I,k L G G,k G E K,k D A F,k D A I,k I R A,k G L F]),
  ([P I K M,N F J O,N B D J,N A D J],[k A A A,k A A B,k A A L,k L A R,k B E T,k I S R,k B E S,k A S M]), ([N J O Q,P M R S],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k L B K,k L E A,k L F A,k L G F,k B E T,k E G K,k A A F,k D E D,k I R M,k B R O,k E K S,k E O Q,k J T A,k F A J,k F F A,k F Q R,k F R A,k I A A,k B E S,k F Q T,k E J T,k G E S,k E O I,k A L R,k B A R,k F D B,k A L Q,k D D T,k L G J,k I S Q,k E G R,k J M L,k J J J,k D E I,k D E A,k G E G,k E S D,k G L K,k L G I]),
  ([N B D J,P G Q R,N K M R,N G K M,N I K M,P J K Q,P J K R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B D Q,k E J O,k E G S,k B J S,k D I T,k E G K,k A A F,k A A I,k B O E,k I R M,k B D S,k L G K,k A L D,k F A J,k E K A,k F R G,k A L L,k G E S,k E O Q,k J J J,k J M L,k D E A,k D E I,k G E G,k E S A,k G L K,k L G I]), ([P F G L,P A B D,N D J O,P G Q R,P Q R S,N K M Q,P G L Q,P F L Q],[k A A B,k A A L,k A A M,k A S G,k J A O,k A T O,k D O A,k J G I,k G T O,k A T M,k E Q D,k D G O]),
  ([P A B D,P G Q R,P Q R S,N I K M,P M Q R,N D J K,N D F G,N D J O,N K M Q,P G L Q,P F L Q],[k A A B,k A A G,k A A M,k D Q K,k L G M,k D O A,k A R L,k D G E,k L A J,k E Q D,k A R T,k J G I]), ([P G Q R,N K M R,P J O Q,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E E J,k E G S,k E L G,k A A I,k D E D,k D S M,k I R M,k A R I,k B J I,k B M B,k J M O,k F D A,k B J T,k B K E,k I S Q,k B D Q,k L G L,k B D O,k B D S,k A E J,k A E K,k F F A,k F F L,k B E O,k B O I,k F G M,k A K M,k G O F,k G O O,k I K B,k A K L,k A Q J,k D E S,k D F Q,k G O K,k G T G,k I R A,k D F I,k G O E,k G O L,k D D K,k D J L,k A O O,k A D K,k L D F,k D F K,k D T B,k E A G,k E O Q,k F I T,k L G O,k B T S,k L A D,k G L R,k A R T,k G A Q,k I E A,k J G I,k E B J,k F B K,k K A S])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N Q R T,P D E G,N D K M,N K M R,N G Q R],[k D R A,k E A R,k B R R,k I D T,k B R T,k B O K]), ([N A B D,N K M R,P J O Q,N G Q R,N I M R,N I O Q,P F I K,P G I K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E L G,k B S T,k B T E,k A A I,k B O D,k D E D,k D S M,k I R M,k E K S,k B J I,k B O T,k F D A,k F D T,k F I T,k F R L,k B J E,k I S M,k A E A,k A F T,k A K T,k A L I,k G F O,k G O E,k G O F,k A K L,k D D K,k D T K,k D T O,k D T R,k B T G,k B T S,k A D J,k I S O,k G J I,k G L R,k I F Q,k L G R,k E D K,k K B B,k J Q M,k J R A,k F B K,k G D B,k J F T,k J G M,k J G S,k J S I,k D B L,k D O F,k D T T,k F A F,k J A R]),
  ([N D K M,N I O S,N I M O,N I M R,N E G I,P D G I,N A J O,P A B D,P D E G,N K M R,N G Q R],[k A A A,k A A J,k A A L,k A A O,k D J F,k L G R,k E L G,k A A I,k B O D,k E K S,k G G O,k B O T,k I E F,k D T T,k J R B,k J S I,k G D B]), ([N D J S,N B D M,P B E I,N F J S,P Q R S,N E G I,N I K M,N I M O,P M Q S,P D K M],[k A A G,k A A L,k K R O,k I I T,k I I S,k E M B,k J R B,k I J B,k D T T,k G M I,k J G A,k E B K]),
  ([N F J S,P D E G,P J O Q,N I K M,N K M R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k B G Q,k E E J,k E G S,k E M F,k L G Q,k E L G,k A A F,k A A I,k B O E,k D E D,k I R M,k B G O,k A R I,k E K S,k B J I,k B M B,k G B S,k J M O,k E O G,k F D A,k F D T,k F R L,k B Q L,k L G S,k B M J,k I S Q,k A E A,k A K T,k E O K,k D O S,k E A B,k D I T,k G O E,k G O L,k G F D,k D J L,k D T O,k D T R,k A O O,k D I A,k G F F,k I S O,k J F T,k D A G,k L G T,k A L T,k A L S,k G G Q,k L I A,k E R O,k B M K,k K B B,k E M L,k B R R,k E A R,k J G S,k K A M,k A O T,k J A M]), ([P D E G,N K M R,P J O Q,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B G Q,k E E J,k E G S,k L G Q,k L I B,k E L G,k A A I,k A T O,k D E D,k D O A,k I R M,k B G O,k E K S,k B J I,k J M O,k A T M,k F D A,k A J M,k F R L,k L G S,k A J L,k A K T,k E Q D,k D I T,k G O E,k G O F,k G O L,k D G O,k E R O,k D T K,k D T O,k D G E,k G T O,k K A L,k I S O,k J D E,k J S E,k E A K]),
  ([P F J S,N K M R,N I K M,P J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k E G S,k L G Q,k L I D,k E L G,k A A F,k A A I,k B O D,k A T O,k D O A,k I R M,k E K S,k A E G,k B S T,k D F E,k B J I,k G B S,k B O T,k E O B,k A T M,k A J M,k F D T,k F R L,k F T J,k D I A,k E Q D,k B Q L,k A J L,k A E A,k A K T,k A Q L,k D G O,k G F L,k D I T,k I K B,k K I A,k G T O,k E R O,k D E S,k D S R,k J D E,k K B B,k G S Q,k D B T,k E O J,k J A R,k J A S,k E K J,k J M L,k K T T]), ([N Q R T,N G I Q,P A B D,P Q R S,P D G L,N I K M,N K M R,N E K M,P E G L],[k A A A,k A A L,k A A O,k E J D,k B G Q,k E L G,k B O D,k B G O,k B I B,k E O B,k B I M,k B O I,k I M M,k E K J,k J M L,k K T T]),
  ([N M O S,N K M Q,N I M Q,N I K M,P L Q S,P A B D,N E J K,P J K O,P Q R S,P M Q R,N F J S],[k A A B,k A A G,k A A M,k A A F,k I R M,k E O I,k K D F,k E I J,k J G L,k K T K]), ([P D F I,N O S T,P Q R T,N E F I,P I Q S,N D J S,P F I O],[k I I I,k I I G,k D S L,k J S I]),
  ([P M Q R,N G I Q,P A B D,P Q R S,P D G L,N I K M,N D J O,N E K M,N D J S,N K M R,N A J K,N F J S,N E J K,P E G L],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k B O K,k J M M,k D E R,k L I F,k A A F,k A A I,k B O E,k I R M,k E J E,k I M M,k B J I,k I A A,k J M O,k K D Q,k E K A,k E K K,k K F I,k L I G,k D S K,k G D B,k J G S,k K T L,k L I I,k D G I,k J A Q,k E I J,k K T T]), ([N G I Q,N K M R,N I K M,P J O Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k B G Q,k E E J,k E G S,k L G Q,k L I D,k L I E,k E L G,k E L D,k A A F,k A A I,k B O D,k I R M,k E J E,k B G O,k E K S,k A E G,k B S T,k D F F,k B J I,k B M M,k G B S,k B O T,k F D T,k F R L,k F T J,k D I A,k B J E,k B Q L,k A E A,k A K T,k A Q L,k A Q Q,k E O K,k G F L,k D I T,k I K B,k A Q J,k D E S,k D F Q,k G O D,k G T G,k I Q T,k D B T,k L I F,k K B B,k E R O,k L I J,k B I M,k B Q T,k E B R,k D S L,k E I J,k J G T,k I I I,k D O F,k D S R,k G F B,k K K O,k D G I]),
  ([N K M R,N I K M,P J O Q],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G Q,k L I D,k L I E,k L I K,k A A I,k B O D,k A T O,k I R M,k E K S,k A E G,k B S T,k J M O,k B O T,k A T M,k F D T,k F R L,k F T J,k J I D,k D I A,k B D A,k J A R,k I A K,k I L K,k G G L,k D E S,k D G O,k G S Q,k G T O,k D S R]), ([P G I Q,N F K M,N A J M,P J O Q,P Q R S,P K M Q,N F J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k E L A,k A R T,k J G A,k A A F,k A A I,k I R M,k A R S,k E B K,k F D T,k F I T,k F R L,k F T J,k G D J,k G D L,k J R R,k E I F,k B Q J,k J B B,k B D A,k E O K,k G T I,k I L K,k I S E,k B I R,k D E S,k A K T,k G D F,k B I S,k G S R,k D I T,k J A R,k A Q I,k A T L,k B B Q,k G S Q,k A R Q,k I R T,k I K J,k I K L,k J G F,k G D D,k D D K,k D F K,k D T D,k E A O,k E K O,k G Q E,k K B B,k G I A,k G L M,k G F Q,k B T G,k I I K,k E R O]),
  ([N E G I,N K O Q,N D J S,N B D F,P Q R S,N D J K,N F J O,N L Q R,N G I Q],[k A A A,k A A B,k A A G,k A A M,k D M D,k D T T,k B E T,k A T O,k G O L,k B E S,k A T M,k E A G,k D T F,k D G O,k G O F,k I S M,k D G E,k J Q R,k J A S,k I I J]), ([N E G L,N D J S,N I K M,N D J O,P M R S,N B J O,N A J O,N M Q R,N B J Q,P E L M,N I O Q,N G O Q,N B D F,P G L M,P F L M,N K O Q,P E G I,P Q R T,N D J K],[k A A A,k A A B,k A A G,k A A J,k L G K,k A O L,k A O Q,k B E T,k D I T,k E G K,k A A F,k D F F,k A A I,k L I L,k D F K,k B A M,k B E S,k E T T,k F K K,k G O E,k K K M,k K B B,k B D F,k E I B,k D G J,k G T A,k G T L,k I K M,k D R T,k I R S,k D B G,k D G E,k F J E,k D R E,k D R Q,k K J L,k G T J,k I I E,k E O I,k E J Q,k B E M,k I I O,k D R O,k G Q Q])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N O S T,P D F I,P Q R T,P I Q S,N D J S,N I O Q,N D J M,N L Q R,N D J O,P G L M,N K O Q,P E F K,N D J K,N I K M,N E J K,P E G L,P D E K,P K M S],[k A A G,k A A J,k I K O,k A A F,k A G S,k E O I,k B O F,k I I O,k E E K,k E I B,k I K B,k D E S,k G O D,k D S K,k L I I]), ([P F I M,N D K M,N E K M,N F I Q,N M Q R,P M Q S,N F J S,P M R S],[k A A G,k A A J,k A T K,k J G Q,k E I S,k B I M,k I L D,k D S L,k D E S,k G R R]),
  ([P J K M,N B D F,P Q R S,P M R S,N I K M,N M Q R,N F J S,P Q R T,P K M Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L B K,k D G M,k E G K,k A A F,k A A I,k B J I,k I R M,k L I L,k J F S,k B M B,k B R F,k F D T,k F I T,k F Q D,k F R L,k F T J,k G B S,k K B B,k B J E,k B J G,k G D F,k B O Q,k F I M,k F R A,k F T G,k J I A,k J R O,k B M A,k B Q O,k E D D,k E G B,k E K A,k B Q L,k A Q Q,k A E B,k A L K,k D B D,k D I T,k D K F,k B Q T,k E O K,k A Q J,k L I M,k E T Q,k E R O,k E I J,k D F Q,k B B T,k E J E,k I I T,k L I O,k F M K,k L I Q,k I K K,k K K O,k D G I,k I I I,k L I R,k L I S,k K Q F,k A M I,k K I A,k A M J,k K J J]), ([P E J K,P Q R T,P J O Q,P J K S,P D E J,P K Q S],[k A A J,k F M A,k F L S,k A A I,k B K B,k K D E]),
  ([N B D J,P K S T,N F I M,P E G I,N E G L,N G J K,P M R S,N F G L,N E F G,P Q R S],[k A A A,k A A B,k D J G,k D I T,k E E D,k K I K,k G I T,k D S I]), ([P K O Q,N F I M,P A B D,N I K M,N G I Q,P Q R S,N G J K,P M R S,N I O Q,P Q R T],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L A O,k B B T,k E G K,k E J G,k A A F,k A A I,k I R M,k F T J,k G D F,k G D J,k G D L,k J T I,k K D E,k E I F,k D F O,k B J I,k I S E,k B Q J,k E G A,k E J T,k A T E,k F M A,k D T R,k E O K,k I S A,k I K R,k I K T,k D F B,k D F F,k F J E,k D R Q,k L J B,k E R A,k G O E,k G S A,k L A K,k D G E,k K S J]),
  ([N M Q R,N G I K,P M Q S,P Q R T,N F J S,N F I M,N I O Q,P A B D,N I K M,N D J O,P M R S,N B J O,N A J O,N E G L,N B J Q,P E L M,N G O Q,P G L M,P F L M,N K O Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k D T G,k E G T,k L G K,k A T D,k E I B,k E L J,k E E D,k A A F,k D F F,k A A I,k D O A,k B G A,k A K T,k G S S,k K B B,k D I T,k E R O,k L I Q,k E O S,k E Q E,k D M J,k D M S,k G Q A,k J G J,k E A O,k B O F,k J K F,k E O I,k J I L]), ([P M Q R,N D J K,N G I Q,N I K M,P Q R S,P A B D,N F I L,P K M Q],[k A A G,k A A J,k A A L,k A A M,k L A K,k G D D,k A A F,k A A I,k I S A,k G D L,k E J T]),
  ([P F G L,N F I M,N F J S,P Q R S,P M R S,N I K M,P Q R T,P K M Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L B K,k A S R,k E E D,k E L A,k A A F,k A A I,k A T Q,k F R L,k F T J,k G D J,k G D L,k D F O,k B Q J,k E F K,k E G A,k E J T,k E O K,k A L K,k A S E,k I R S,k I S A,k L D J,k J G F,k A K Q,k G D D,k D E S,k E A O,k L I T,k G O D,k E O S,k I K G,k G Q A,k D F F]), ([N E G I,N F G L,P Q R S,P Q R T,P A B D,P M R S,N F J S,N G I M,N G I Q],[k A A G,k A A J,k L A G,k L B K,k D T O,k D T T,k A A I,k G B F,k J R O,k K O E,k D T R,k J S I,k J F T]),
  ([N F I M,P Q R T,P M R S,N I K M,N F J S,P Q R S,P K M Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K R O,k L G K,k A S R,k L J G,k E E D,k E L A,k A A F,k A A I,k L I L,k A T Q,k A R L,k L A G,k A R F,k E D O,k B M B,k F D T,k F I T,k F R L,k F T J,k G B F,k G D J,k G D L,k J T I,k B O Q,k J R O,k B M A,k D F O,k B Q J,k E D B,k E E O,k E F K,k E G A,k J G D,k E O K,k I S O,k A E B,k B O L,k L I M,k L J A,k B B T,k L J D,k L J I,k E B O,k A F T,k A K T,k D B D,k K I A,k L A K,k E T Q,k L J E,k A M I,k I K T,k G J O,k L I T,k A E D]), ([N M Q R,P E G I,P Q R S,P M R S,N I K M,N F J S,P Q R T,P K M Q,P A B D],[k A A A,k A A B,k A A G,k A A J,k K R O,k L B K,k L J J,k B F A,k E L A,k A A F,k A A I,k L I L,k J G Q,k B R F,k F D T,k F T J,k G D J,k J T I,k B O Q,k J I A,k B I M,k E L O,k D F O,k B Q J,k A E B,k E O K,k L I M,k B O L,k J G O,k D O Q,k L J A,k E I S,k G Q G,k I K S,k A D T,k L I T,k G F B]),
  ([P M Q R,P F I M,N D J O,N G I Q,N I K M,P Q R S,P A B D,P K M Q],[k A A B,k A A G,k A A J,k A A L,k A A M,k G D D,k A A F,k A A I,k I R M,k I R T,k G D L,k E I F,k E I Q,k I S B,k I S I,k L J F,k A K T]), ([P Q R T,P A B D,P M R S,N I K M,N F J S,P K M Q,P Q R S],[k A A A,k A A J,k A A L,k L G K,k L J J,k B F A,k A A I,k L I L,k J G Q,k F D T,k F R L,k G D L,k J I A,k E L M,k A E B,k L I M,k L J L,k B I M,k L J K,k D T T]),
  ([P A B D,N F J S,P Q R S,P K M Q,P M R S,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L B K,k L J M,k B F A,k E E D,k E G K,k E L A,k A A F,k A A I,k I R M,k L I L,k J F S,k F D T,k F R L,k F T J,k G D J,k G D L,k J T I,k E I F,k J I A,k D F O,k B Q J,k E G A,k E J T,k E L M,k E O J,k A E B,k A L K,k G D D,k J R M,k L I M,k I R T,k I S A,k I S B,k B B O,k L J L,k E I Q,k L A K,k D L B,k D S I,k E R A,k G I T,k G J B,k G K F,k D J G,k D A K,k D K J,k D K M,k F J E,k B B G,k I K Q,k D F B,k J R K,k F A B,k D L G,k G D S,k I M B,k G T B]), ([P M Q R,N A B D,N B J O,P K M Q,N G I Q,P K R S,P J K S,N D J O,P Q R S,N I J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k B T R,k G D D,k J R M,k E E D,k E G K,k A A F,k B S S,k B S T,k B T E,k A A I,k D S M,k I R T,k B B O,k A R F,k F J E,k G D L,k A M G,k D R L,k E D B,k E I Q,k E J T,k F K O,k G R B,k I S A,k A K T,k F F G,k F F I,k D D D,k D R I,k E F E,k I S G,k I S I,k K D D,k J J I,k B Q B,k D S I,k E D I,k E K M,k G D Q,k I A R,k F E S])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P D J K,P Q R T,P B D J,P J K S,N D J O],[k A A J,k A A M,k F F I,k A K T,k A A I,k E F D,k K D E]), ([P I K O,P D F I,N I K M,P G L M,P D I K,N B J O,N A B D,N D J O],[k A A A,k A A B,k A A G,k A A J,k G L O,k G T L,k E G K,k B S S,k D S A,k I R S,k F J E,k G D Q,k D D D]),
  ([P D F I,N A B D,N B J K,N D J K,N K O Q,N I K M,P G L M,P D I K,N B J O,N D J O],[k A A G,k L J S,k E E K,k E I B,k G J I,k G O F,k B T G]), ([N F J S,P K M Q,P M R S,P Q R S,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k L G K,k L J O,k B F A,k E G K,k E L A,k A A F,k A A I,k L I L,k B T E,k J F S,k F D T,k F I T,k F R L,k G D J,k G D L,k J T I,k B O Q,k J I A,k B T R,k B Q J,k E D B,k E J T,k E L M,k B O O,k G Q O,k A E B,k A G A,k L I M,k L J Q,k E O J,k L J R,k G R B,k A F S,k B J F,k G D F,k L J T,k G Q B,k J G Q,k K K J,k B I M,k D T T]),
  ([N A B D,N D J K,P K M Q,P J O Q,P Q R S,P F J S],[k A A B,k A A G,k A A J,k A A L,k A A M,k D Q G,k A A F,k B S S,k B T E,k A A I,k D S M,k G D J,k G D L,k F J T,k B Q J,k E D B,k K B B,k G R B,k E O J,k G D D]), ([N D J K,P K M Q,P Q R S,N I K M,P J O Q,P F J S],[k A A B,k A A G,k A A J,k A A L,k A A M,k L K B,k D I T,k D Q G,k A A F,k A A I,k D O A,k I R M,k G D J,k G D L,k J T S,k A J M,k E Q D,k E I F,k B Q J,k E J T,k E R L,k A J L,k E R O,k K B B,k E O J,k G D D,k I S A,k I S B,k D G E,k L A K,k I E J]),
  ([P A B D,P D J K,P Q R S,N I K M,P M R S,P F J S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A O,k D L S,k E E D,k E G K,k E L A,k A A F,k A A I,k B A B,k D L F,k D O A,k L I E,k B S G,k F R L,k F T J,k G D J,k G D L,k E R A,k F R A,k B S F,k A K S,k A K T,k D F O,k B Q J,k E J T,k D J E,k G J B,k I R T,k I I B,k I S E,k I S A,k E I Q,k D A K,k L A G,k I S I,k E T E,k J R L,k J R O,k B M K,k K B B,k E O G,k D T R,k E O I,k E O J,k J S B,k G J A,k J R M,k J J G,k D L B,k D S I,k D K M,k G I T,k L A L,k A B G,k F A B,k E S I,k G D S,k A F F,k F L M,k D K D]), ([P K M Q,P Q R S,N I K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L A O,k L K A,k E G K,k E L A,k A A F,k A A I,k L I L,k B A B,k L K D,k B M B,k F I T,k F R L,k G D J,k G D L,k B O Q,k L K E,k B M A,k A K S,k A K T,k B Q J,k E J T,k B O O,k A A Q,k B S T,k B T R,k A L T,k I S E,k F F G,k L J R,k G R S,k B K J,k J M F,k E O J,k D A E,k I T F,k D T R,k L J Q,k F G J]),
  ([N A B D,N Q R T,N M O R,N F J O,N K M Q,N I M Q,N B J O,P G I K,N D J K,N D K L],[k A A B,k A A G,k A A J,k A A L,k A A M,k B T S,k B S T,k B T E,k I R M,k G L R,k G O E,k I E B,k D T J,k D T M,k E D I,k I S O,k J M T]), ([P F K M,P A B D,P K M R,N D J R,P M R S],[k A A B,k A A M,k I G J,k J I A,k A T O,k D O A,k A T M,k E Q D,k D G O]),
  ([N Q R T,P Q R S,N I K M,P M R S],[k A A B,k A A G,k A A J,k A A L,k A A M,k L A O,k L K F,k A A F,k A A I,k I R M,k L I L,k B G L,k E E I,k E E T,k E G R,k E M B,k B S G,k F I T,k G B F,k K A B,k B G J,k A R I,k F D M,k F R A,k F T G,k B S F,k G A R,k A K M,k D I T,k G O F,k K F I,k G B T,k D O R,k A K L,k D S I,k L K G,k E R M,k G F D,k L K I,k D I A,k D O E,k J A M,k G F L,k G F B,k D G E,k J A O,k D B S,k E K J,k K D F,k K T T,k G B B,k J M T,k D G I,k F O S]), ([P A B D,P Q R S,N G I Q,N I K M,P E F K,N D J O,N E K M,P Q R T,N E F I,N K M Q,N E J K,N D F G,P D F K,N A J K,P B D J,P J S T,P D G K],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k B G L,k E B R,k A M S,k E B L,k G F B,k E R O,k G F D,k D E T,k A A I,k B M T,k G T O,k I R M,k E J E,k B G J,k B J I,k D G E,k F J T,k K D Q,k B G R,k J A O,k D S K,k D I E,k E K K,k L I G,k G D B,k L I I,k D G I,k J A Q,k E I J,k K T T]),
  ([P Q R S,N I K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L A O,k L K F,k L K J,k E E D,k A A I,k D S M,k L I L,k B G L,k B M T,k E E I,k E E T,k E G R,k E M B,k A R F,k F R L,k K B B,k K D Q,k B G R,k A R I,k F D M,k F R A,k F T G,k A M G,k G A R,k D I T,k G O F,k A Q K,k I K B,k K F I,k D O R,k A Q J,k D E S,k D F Q,k F J T,k F M L,k J I A,k D O E,k D S Q,k J A M,k L K K,k B S T,k L A D,k F K R,k K T Q,k J L I]), ([N K M Q,N A B D,P M R S,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L G K,k B G L,k E G R,k L K L,k E L F,k B S S,k B S T,k A A I,k B M T,k D E D,k D S M,k L I L,k B G J,k B S O,k B G R,k F D A,k F I M,k F R A,k K A A,k D B D,k A K M,k G O E,k F J S,k E T L,k A K L,k D T R,k L K G,k J D R,k G B T,k E M O]),
  ([N K O Q,P J K M,P L Q R,N F J O,N F J R,N D J K,P D F K,N B J O,P K Q R,N A B D,N I K M,N B J K,N D J O],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A A F,k A A Q,k B S T,k B T E,k A A I,k I R M,k G O L,k G B S,k D A E,k E A E,k E D B,k G Q O,k L J T,k A I T,k B T I,k G Q B,k J E F,k G L M,k B G R,k J B A,k D M S,k A S T,k E I B,k G J K,k D T J,k D T M,k D T R,k I S O,k J D R,k J M T,k E M O,k G B T]), ([N E G I,N M O R,P L Q R,N F J O,N I M Q],[k A A B,k A A G,k A A M,k D T M,k I R M,k I S O,k D T J,k J M T])
]
private def rs22 : List (List Lit × List Cid) := [
  ([P E G I,P D I M,N E G L,N A B D,N B J O,P L Q R,N I M R,N M O Q,N D J M],[k A A J,k B S T,k G R L,k E I Q,k J J E,k G L Q,k D D M,k G D R]), ([P F I M,P J K M,N F J R,P L Q R,N E G L,N A B D,N B J O,N D J M,P E Q R,N F J S,P M R S,P M Q R],[k A A G,k A A J,k A A L,k A A O,k J G Q,k L G K,k J E K,k B T F,k A A I,k I F L,k G B S,k J E L,k B I I,k L K R,k D T R,k L K Q,k J D R,k G B T,k E M O]),
  ([N E G I,P D F I,N A B D,N B J K,N D J K],[k A A A,k A A B,k A A G,k B E T,k A M E,k B E S,k D R T,k D T F,k G J I,k G O F,k B T G]), ([P L O R,P D I K,N A B D,P K R S,P D F I,P G L O,N F J R,N G I K],[k A A A,k A A B,k A A G,k A A J,k J E B,k J J A,k B E T,k E G K,k B S S,k F E R,k F O R,k B E S,k F J E,k D R T,k D D D,k G D Q]),
  ([P E F I,P D I K,P K R S,N A B D,P L Q R,N G I K,N I K M,N D J K],[k A A A,k A A B,k A A G,k A A J,k E G K,k A A F,k B S S,k B S T,k F J E,k G O D,k G O L,k E A E,k I R S,k D D D,k D R I,k G D Q,k J J B,k F E R]), ([P J K M,N D J K,N A B D,N I K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k B T O,k L F S,k L K L,k L K M,k B E T,k D D B,k E G K,k A A F,k A A Q,k B S S,k B S T,k B T D,k B T E,k A A I,k B J I,k D E D,k D S M,k L I L,k E D L,k E O D,k E O Q,k E O R,k B E S,k F T S,k F J E,k G O L,k F A S,k G B S,k B J G,k F D A,k F I M,k K A A,k L F J,k B T T,k D A E,k E D B,k E O F,k A L K,k D B D,k F J S,k G Q O,k E T L,k J E O,k G Q F,k L K O,k K A Q,k F G G,k L K S,k G Q B,k L K T,k G J K,k L L B,k D R T,k F O R,k G J I,k J J B,k B T G,k D R I,k G O Q]),
  ([N D J K,N A B D,P M R S,N I K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L K L,k L L D,k E E D,k E G K,k A A F,k B S S,k B S T,k B T E,k B T F,k A A I,k D S M,k E D L,k E K S,k E O Q,k A K R,k A R F,k F J E,k G O L,k G R B,k L E E,k I F O,k A M G,k E A E,k A R D,k D D S,k B L R,k I S A,k E D G,k A D M,k B L Q,k D R G,k F B M,k J J Q]), ([N A B D,N I K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L G K,k L K L,k L K M,k L L E,k E E D,k E G K,k A A F,k A A Q,k B S S,k A A I,k D S M,k I R M,k L I L,k E D L,k E K S,k E O Q,k F J E,k E I F,k B O Q,k F R A,k B T T,k B O O,k I S B,k L E E,k E O F,k B O A,k F R E,k I S E,k E J B,k J M F,k F F G,k G E D,k G I T,k D D F]),
  ([N B E G,N E F I,P G Q R,P D F I,N B D K,P M R S,N A D J,N I J R,N J K M,N E J K],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A F,k A A I,k D S M,k I R M,k E I F,k I L A,k I S B,k D J J,k G E K,k D A E,k I K T,k E J T,k F R Q,k J O F,k L E K]), ([N E F I,P D E F,N J K M,P M R S,P M Q R,P G Q R,P A B D,P K R S,P L Q R,P D J K,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k D R S,k E B A,k E G L,k A A F,k A A I,k D E D,k D L F,k D S M,k I R M,k I R T,k E I F,k I S B,k A M R,k D D F,k D J J,k D S E,k A M Q,k A D L,k J M D,k D F K,k A L F,k B K M,k E Q T,k F A O,k F B Q,k A L E,k B K L,k A E O,k G J B,k A D A,k G E K,k E R S,k F L G,k D G I,k L L G,k G J A,k A O M,k D T L,k D T M,k D T Q,k E A E,k J O F,k F O T,k B I T,k I S A,k E D B,k D A K,k D B K,k G E M,k F O G,k G K J,k I O O,k D A J]),
  ([N F G L,P E F I,P K R S,P D J K,P L Q R,N E F G],[k A A A,k A A B,k A A G,k A A M,k D D D,k D R I,k B E T,k E E D,k A R O,k B E S,k G E Q,k B A R,k F A O,k D R E,k J J I,k A S A]), ([P J K R,N I M O,P M Q R,P M R S,P E F I,P G Q R,N E F G,N D K M,P D J K,P K R S],[k A A A,k A A B,k A A J,k F A O,k F F G,k E A T,k E E D,k D E S,k G E Q,k G I T,k A G G,k G R R,k D D E,k B T T,k J B M,k G E L,k F L O,k D K B]),
  ([N E F G,P D J K,P A B D,P G Q R,P L Q R,P F Q R,P K R S,P M Q R,P M R S,N J K M,N I J M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k E E E,k A A F,k D E S,k A A I,k I R M,k L L I,k E I F,k F J G,k F J I,k L L J,k F J K,k J R J,k I S A,k E J T,k J J L,k F E B,k F R Q,k J O F,k L L K,k J T B,k L E I,k L E F]), ([P F G L,P B D J,P D J K,N G O Q,P A B D,N D K M,P G Q R,P L Q R,P F Q R,P K R S,N J K R,N J K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A F,k A A I,k I R M,k I S A,k E I F,k E J T,k I S B,k F E B,k J T B,k L E F]),
  ([P B D J,P D G L,P A B D,N J K R,P F Q R,P E F Q,N G L Q,P D J K,N G O Q,P G Q R,P L Q R,P K R S,N J K M,P M R S,P M Q S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A E S,k E Q S,k E R A,k L E T,k A A F,k A A I,k I R M,k I R T,k E R Q,k I S E,k J O M,k E R G,k J M F,k E I F,k L L M,k I Q D,k E J B,k D K J,k G I O,k G R T,k G T B,k I Q A,k E I Q,k J O J,k F E B,k J T B,k K D K,k G F T,k E D R,k G S F]), ([N J K R,P D J K,P M R S,P G Q R,P A B D,P K R S,P L Q R,P F Q R,N I J S,N J K M,P E F Q,P M Q S,N B D G,N G I Q,P M Q R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k L G K,k B F D,k E G L,k E L F,k J M D,k J M E,k A A F,k A A I,k I R M,k L L L,k B B G,k B B O,k B M B,k J M F,k D L M,k E I F,k D I E,k B K E,k B B T,k G I S,k I S B,k I S E,k L L O,k A I B,k E J B,k G J B,k F M J,k D K J,k D K M,k D K Q,k I L E,k E J T,k J T B,k K D B,k L E G])
]
private def rs23 : List (List Lit × List Cid) := [
  ([P F G L,P J K R,P K R S,P E F G,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k E G L,k I K E,k A A F,k I R M,k I S A,k F L T,k D L Q,k G I S,k A F Q]), ([P D J K,P G Q R,P M R S,P A B D,P L Q R,P F Q R,P M Q S,P M Q R,P I Q R,N I J M,P K M R],[k A A A,k A A B,k A A G,k A A J,k A A M,k B O Q,k F R A,k E G K,k A A F,k I R M,k B O O,k E I F,k L L L,k I S B,k F G A,k F J E,k F S A,k F S G,k A E D,k D F B,k D F D,k D G I,k A I K,k E Q J,k L L Q,k L L R,k D G E,k L E S,k G O A]),
  ([P E F G,N G J R,P A B D,P B D J,P M R S,N I J S,P F Q R,N E G M,N E I M,N E J K,N J K M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k E B M,k E G L,k A M F,k I K B,k A A F,k D F G,k A A I,k I R M,k E J K,k J R G,k F J E,k A M E,k E I F,k E R M,k D O J,k D F B,k D F D,k J R J,k I F T,k E Q J,k I K R,k I O Q,k I Q D,k E G A,k E G E,k J J O,k J S A,k D I G,k E R O,k I I M]), ([P M O Q,N J K M,P A B D,N F G L,P L Q R,N D J K,P K R S,N E F G,N G J R,N I J R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A M J,k D R I,k E E E,k B E T,k A A I,k D O A,k I R T,k A M I,k B E S,k J J R,k J O F,k D F F,k D R K,k D T L,k G R D,k G O E,k D G E,k J J B,k E O S,k E Q D,k D M J,k J G K]),
  ([N D F I,P I K R,P K R S,P A B D,N F I L],[k A A A,k A A B,k A A M,k D G I,k B E T,k D O A,k B E S,k E Q D,k D M J,k J G K]), ([N G I K,N E F G,N D J R,P G M R,N G I Q,P O Q T,P A B D,P B D J,P F G R,P G R S,N F G L,P K R S,P L Q R,N D J O,P D E G],[k A A A,k A A B,k A A G,k D R I,k L A G,k B A K,k B E T,k E E D,k A R L,k A A F,k J J B,k B D G,k B E S,k L M B,k B D F,k D T F,k E O S,k D R E,k G S S,k D G E,k J J F,k F O L,k I I F,k E R O,k J R T,k J S B,k J L K,k E O G,k D R Q,k B E L,k I G F]),
  ([N J K M,N F G L,P A B D,P L Q R,N D J K,P K R S,P M R S,P I Q R,P J R S,P F Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k L A G,k D J A,k L F A,k E E E,k A R L,k A A F,k D O A,k D S M,k I R T,k B F T,k A E K,k E R M,k E R G,k A R F,k E D O,k E E L,k G O O,k A M G,k A Q J,k D F Q,k A I D,k I K T,k I L A,k D F F,k D F K,k F K Q,k G Q T,k G R A,k L L T,k A G D,k D R I,k L M A,k F J S,k J J E,k E D B,k E O F,k J D S,k B J A,k G R B,k B I T,k D F T,k I O G,k I O R,k B E R,k B E Q,k L M D,k G O E,k G O F,k I O O,k D G E,k J G B,k E Q D]), ([P B D F,P D E G,P L Q R,P M R S,N D J K,N M O Q,P G L Q,N F K M,P D E I,P K R S,P A B D,N F I L,N A J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k L G K,k G F B,k E E D,k A A F,k A A I,k D E D,k D O A,k G Q E,k E O S,k E D B,k F D A,k E Q D,k E B F,k L M B,k G Q F,k I S O,k J J B,k D F T,k J J E,k G O B,k B J A,k I O O,k B I T,k J G B]),
  ([P G M R,P F G R,N D J R,N E F G,N G I Q,P O Q T,P A B D,P B D J,N G I K,P M R S,N F G L,P K R S,P L Q R,N D J O],[k A A J,k B E R,k A M J,k B E Q,k A M I,k L M D,k D F F]), ([P E G M,P I K R,P A B D,P K R S,N D K M,P B E G,P D E G,N I K M],[k G K G,k G Q M,k E R S,k A K K,k A K J]),
  ([N E F G,N F G L,P M R S,N I K M,N B J K,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k A M J,k D D D,k D J G,k D R I,k L G K,k L K L,k L L F,k B F A,k B E T,k E E D,k E G K,k A R L,k A A F,k A A I,k D S M,k A M I,k L I L,k B R O,k E G J,k E K S,k E M Q,k E O Q,k E O R,k B E S,k A M Q,k F B J,k D F F,k B O Q,k L L S,k D F K,k J D S,k B O O,k D D B,k D I T,k L M E,k F A S,k E R M,k F D M,k G B S,k L K I,k E D B,k E O F,k L M F,k D G E,k D G I,k G O F,k A I K,k K E F,k J J B,k E Q J,k I G Q,k F O R,k D R T,k E S E,k D A E,k L M I,k E A M,k G T K,k D R L,k D R M,k I G L,k L M G,k G J S,k I O G,k D A J]), ([N G L Q,P J K O,P B D J,P A B D,P O Q T,P M R S,N G I K,P F Q R,P E F Q,N B D I,P F L M,N D J O,P E I K,P I M O,N F G Q,N F G L],[k A A A,k A A B,k A A G,k A A J,k A S F,k D K J,k E G K,k G I O,k E S K,k G T A,k G T B,k D A R,k E I B,k I Q D,k G K B,k K A Q,k I I R,k E R O]),
  ([P E J R,N D J R,P D E J],[k A I I,k A I J]), ([N F G L,N I J S,P G L Q,P M R S,N I K M,N B J K,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G K,k L K L,k L L F,k L M J,k B F A,k E G K,k A R L,k A A F,k A A I,k L I L,k B R O,k E G J,k E K S,k E M Q,k E O Q,k E O R,k F G A,k F J E,k B O Q,k F S G,k L L S,k A E D,k D F B,k B O O,k B B G,k D I T,k D G I,k L M E,k A E K,k E R M,k K E F,k F T G,k G B S,k L M L,k E G A,k I R G,k I R J,k D F K,k L F B]),
  ([P F G L,P G L Q,P J R S,P L Q R,P G L M,P D E J],[k A A B,k A A J,k A A M,k F S L,k J E D,k D S M,k D E S,k F J S]), ([P G L Q,N B J K,N I K M,P M R S,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L G K,k L K L,k L L F,k B F A,k E G K,k A A F,k I R M,k L I L,k B R O,k E G J,k E K S,k E M Q,k E O Q,k E O R,k G A D,k E I F,k L L S,k J O D,k D I T,k B E B,k A E K,k L M O,k L A G,k L M M])
]
private def rs24 : List (List Lit × List Cid) := [
  ([N F G L,N B J K,P M R S,N I K M,P J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G K,k L K L,k L L F,k L M J,k L M Q,k B F A,k D M A,k E G K,k A A F,k A A I,k L I L,k B R O,k E G J,k E K S,k E M Q,k E O Q,k E O R,k A M F,k A S I,k D E A,k D K J,k E D T,k F J E,k E D O,k L L S,k A M E,k G E S,k G I O,k G J B,k G J L,k K B Q,k D F B,k D F D,k F A S,k A G L,k B B A,k E G R,k L M E,k E Q J,k B J I,k F D K,k G B S,k D I E,k E G A,k E I Q,k E O F,k G Q R,k I K M,k G F E,k L M K]), ([N D E G,N B D F,N G L Q,N D J O,P B G I,P G Q R,P M R S,P A B D,P B D J,P D E F,P J K M,P K M Q,P F G Q,N B D I,N G I M,N F J R,P M Q R,N A J K,N E F I,N F K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k D M E,k G D D,k A A F,k D F I,k A A I,k I R M,k E K I,k G B S,k B B F,k E I Q,k E J T,k I K G,k I K K,k A T J,k G T M,k J E J,k J E K,k G F J,k G S Q,k A T I,k D G K,k E O G,k D I R,k G S R,k K T S,k I O L,k E R O,k I I L,k I I R,k G J R,k I Q F,k D B A,k G T B,k G D T]),
  ([P J K M,P E G I,N D J R,N G L Q,P B G I,P M R S,P K M Q,N G I M,N F J R,P D G L,N I K M,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k L G K,k L K F,k L L F,k E G K,k A A F,k A A I,k L I L,k E K I,k E K S,k E O R,k G B S,k I G O,k F D M,k F R A,k F T G,k L K I,k E D B,k E I Q,k E J T,k D I T,k G O Q,k I K E,k G Q R,k I R S,k L G B,k D E S,k G F E,k D G G,k G O D,k L M S,k A G O,k G O L,k I G D,k D J O,k E S G,k G I Q,k D A J,k G T M,k G K A,k D S I,k I G M]), ([N G I K,N I J S,P M R S,N F J R,N I J R,N D J R,N G L Q,N I K M,P F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k B B A,k D L K,k D O J,k D T G,k E G R,k E G S,k L K L,k L L F,k B F A,k E E D,k E G K,k E L B,k A A F,k A A I,k D S M,k I R M,k B R O,k E G J,k E K I,k E K S,k E M Q,k E O R,k E Q J,k G I S,k E I F,k L L S,k D I E,k L M L,k J R J,k D I T,k L M T,k I R I,k G R I,k D F Q,k E A E,k E J T,k E K E,k A I D,k G O L,k J E R,k J O F,k I K E,k I L A,k D F I,k D E S,k D F K,k G Q S,k G R A,k D D J,k I O L,k I Q F,k J S A,k E R O,k F B K,k I I L,k J G Q,k D G S,k D M O,k E O S]),
  ([N G L M,N E F I,P A B D,P G Q R,N D J K,P M R S,N I J R],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A F,k D E T,k A A I,k D O A,k I R M,k E A E,k E J T,k G O K,k E I F,k G O L,k G B S,k J O F,k D F I,k I S B,k D S G,k A M Q,k G R E,k D F K,k D G I,k G R A,k E Q D,k I Q F,k J G Q]), ([N D F K,P E I M,N F K M,P D E K],[k A A B,k A A G,k A A J,k A A M,k G Q E,k A G J,k A A F,k I R M,k D F K,k E I F,k I K L]),
  ([P D E G,N I M Q,P F G L,P L Q R,N F J O,N F J R,N L O Q,P G I K,N D J K,N D J M,P G L M],[k A A L,k A A M,k A A O,k G O E,k G R M,k I S A,k L K Q,k E A F,k G B T,k J E B,k E O O]), ([N I M O,P G I K,N D J R,P G Q R,N G L Q,N F J R,N A J K,P G L M,P L Q R,P M R S,P A B D,P F G L,N L O Q,N D J K,N D J M,N F K M],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G K,k D I T,k A R K,k I S D,k A A I,k I R M,k I S A,k B K T,k A E J,k A E K,k E R G,k A R J,k L K L,k J E L,k E I G,k B J I,k G B S,k F G S,k L D J,k E G J,k B I J,k E B F,k E E O,k A Q J,k D E S,k B I I,k L O E,k D F Q,k G O D,k I F S,k D F F,k D F I,k L O D,k D S K,k A M L,k G F B,k L G D,k G B T,k E M O,k E O O,k I G I,k J E G,k D G I]),
  ([N D E G,P G I K,N D J O,P D E F,N F J R,N G L Q,P G Q R,N A J K,P G L M,P L Q R,P M R S,P A B D,P B D J,P J K O,P K M R,P I M O,N E F Q,N E F I],[k A A J,k D M E,k A E G,k D F I,k I K G,k D I E,k A M L,k J E J,k L G B,k L G D]), ([P G I K,N D J R,N I K M,N F J R,N G L Q,P F G L,N D J M,P M R S,N I J R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L G K,k L K L,k L L F,k B F A,k A R K,k A A F,k A A I,k I R M,k L I L,k B R O,k E G J,k E K I,k E K S,k E M Q,k E O R,k A R J,k I G O,k J E L,k E I F,k L K I,k L L S,k J O D,k D I T,k G O F,k A E K,k G O O,k A Q J,k D F Q,k A I D,k I K B,k D E S,k G O D,k I F S,k L O B,k I S A,k B J I,k F D M,k G B S,k B Q K,k E D B,k L O F,k L O G,k G O E,k I G B,k L O E,k D J L,k A Q A,k I G M,k J E K,k D F T,k G Q B,k G Q O,k G F K,k G F E,k G D O,k G K A,k D A J]),
  ([P J K R,N I K M,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L G K,k L K L,k L L F,k B F A,k B E T,k E E D,k E G K,k A T O,k D S M,k L I L,k B R O,k E G J,k E K S,k E M Q,k E O Q,k E O R,k B E S,k A T M,k B J Q,k B O Q,k L L S,k B L R,k B O O,k D D B,k D I T,k B L Q,k A B E,k F A R,k A E J,k E R M,k G A D,k E T I,k F G R,k L M Q,k L M R,k A S D,k I K E,k G A R,k D E S,k F J S,k L O I,k B A S,k D L J,k D O I,k D T F,k E G R,k L O A,k E Q J,k E T F,k F J I,k D I E,k D B A,k L O B,k L M T,k G K S]), ([N I K M,P M R S],[k A A A,k A A B,k A A G,k A A M,k A A O,k L G K,k L K L,k L L F,k L O J,k B F A,k E E D,k A A F,k I R M,k L I L,k B R O,k E G J,k E K S,k E M Q,k E O Q,k E O R,k B A A,k E F I,k E I F,k B J R,k J B R,k J M D,k L L S,k E F S,k I S B,k L M E,k D M L,k G O Q,k E O S,k D G G]),
  ([P B D J,P G Q R,P A B D,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L G K,k L O K,k B E T,k D Q A,k E G K,k A A F,k A E K,k A A I,k D E D,k I R M,k E R G,k B G F,k G A F,k B E S,k J L Q,k G B K,k F D A,k G T T,k B A R,k D O I,k D T F,k G T E,k B Q L,k D I M,k E Q J,k A Q J,k E O K,k E Q L,k E Q M,k D I B,k D F Q,k J R E,k J R F,k J R G,k G T S,k G T G,k E O I,k L F M,k E D M,k I R A,k J S M,k G O J,k G T J,k D F I,k J K T,k E T T,k E G J,k E O Q,k I Q R,k J J J,k D B I,k D R I,k F J E]), ([N B D J,P J K M,N F J O,P I K M],[k A A B,k A A L,k L G J,k D I T,k F A J]),
  ([N F G L,N K M Q,N E K M,N G Q R,N K O S,N I M Q,N D I M,N D J O,P F G K,N L Q R,N B D F],[k A A A,k A A B,k A A G,k A A J,k A A L,k K R O,k D I R,k E D S,k D G E,k E G K,k B O B,k A E I,k I M M,k G R J,k G T J,k I A S,k D Q F,k D F F,k D T M,k J K Q,k D R R,k G T B,k E T T,k E G G,k F J E,k I M B,k D B G]), ([P A B D,P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L G K,k L O K,k B E T,k D Q A,k E E D,k E G K,k A A F,k A A I,k A T O,k D E D,k I R M,k B G F,k G A F,k J L O,k B E S,k F T S,k B M B,k G B K,k A T M,k F D A,k B G E,k B J G,k B A R,k D L J,k D O I,k B Q L,k E D B,k I S R,k B F K,k B L D,k G I S,k E Q J,k E O K,k D M J,k D R T,k B F B,k F M B,k F M D,k D I B,k E O S,k L O M,k A Q O,k I L M,k I L Q,k D G O,k E R G,k L O L,k A Q J,k G T O,k G T S,k G T T,k E K S,k D F Q,k D I M,k F D T,k G T G,k E Q L,k E Q M,k E Q Q,k G G M,k J R E,k J R F,k E O I,k K D F,k D S Q,k E B R,k E D M,k J S M,k J R M,k L O O,k I K D,k I T A,k D E S,k E K K,k G O I,k G S K,k D T B,k J F M])
]
private def rs25 : List (List Lit × List Cid) := [
  ([P Q R S,N K O S,N G K O,P D E L,N E G L,P A D I,P I M O,N I J S,P M Q R,N M O S,P J O Q],[k A A A,k A A B,k A A J,k K R O,k J R M,k E L B,k A A I,k K B E,k F D T,k E A G,k G I D,k J K Q,k I A R,k E D J]), ([P M R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L G K,k L O K,k L O Q,k B E T,k E G K,k A A F,k A A I,k D E D,k I R M,k B G F,k G A F,k J L O,k B S S,k B S T,k B T E,k B T F,k B E S,k B M B,k G B K,k F D A,k B G E,k B J G,k F J E,k B A R,k D E F,k D T F,k B Q L,k D R B,k E J T,k B L D,k D R E,k G E G,k F K J,k F K K,k E O K,k I S Q,k F F K,k F F L,k J R E,k J R G,k J R F,k A L G,k G R M,k G T T,k E O I,k E A B,k E J L,k A K L,k D D A,k J S M,k G S T,k B T S,k L O R,k E D L,k E O Q,k I F R,k J J J,k G L R,k D D M,k E T L,k G E J]),
  ([P J K M,P F G L,P D E F],[k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k A A F,k A A I,k D S M,k E O L,k G B S,k B Q O,k E J T,k G D A,k J E A,k B S L,k F J S,k E O I,k J T T]), ([P D E F,N D J K,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k E E D,k E G K,k G O K,k A A F,k A A I,k D S M,k I R M,k B S E,k F J E,k D T A,k E I F,k B S D,k D R I,k L O T,k G R F,k I S A,k I S B,k B E A,k D E L,k E A E,k E J T,k E K D,k E K F,k A D S,k G O L,k K D L,k K B R,k J F D,k B S T,k E K G,k B K L,k F D G,k F J S,k J O E,k J E Q,k D M K,k D G Q,k E O S]),
  ([N D J K,P B D J,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q A,k E G K,k A A F,k A E K,k I R M,k E O L,k A E E,k B S S,k D E S,k D E T,k G O O,k E I F,k F R T,k A Q J,k F S R,k E M A,k D F Q,k D G I,k E R M,k A I D,k A I K,k I K E,k E Q J,k E D O,k D I E,k I G K]), ([P B D J,N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q B,k E L B,k A A F,k I R M,k E O L,k E I F,k J M B,k E Q T,k F F G,k B S T,k K B Q,k K B R,k E A I,k E K D,k F L A]),
  ([N G L Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q D,k E A T,k E E D,k E G K,k A A F,k A A I,k I R M,k B S E,k E O L,k D I T,k G J B,k E I F,k B S D,k B Q O,k D K J,k J M B,k F Q Q,k I S A,k I S B,k B E A,k D E L,k D L Q,k E J T,k E K D,k E K F,k A D S,k A F Q,k K D L,k K B R,k J O G,k G I S,k E K G,k F A O,k L L R,k B K L,k F L T,k F D G,k I L A,k J O E,k D J T,k D S D,k G E L,k G I T,k B T T]), ([N G L M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L Q E,k E G K,k A A F,k A A I,k I R M,k B E B,k D E L,k E D O,k E K A,k E K D,k E I F,k A D S,k I T G,k B R F,k K B M,k K B R,k J O D,k B K K,k F D G,k B K L]),
  ([N J R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q F,k E G K,k A A F,k D O A,k E F S,k E M A,k E O L,k B A A,k F M S,k B Q O,k K A D,k K D M,k B Q I,k B S L,k E F J,k E O I,k B K L,k J T T,k K B R,k I R T,k I S A,k E D F,k A I Q,k D G E,k A I O,k E Q B,k B T E,k B T K,k G Q J,k F E L]), ([N A B D,N J K M,P E L M,P J K O],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q F,k E G L,k E L D,k A A F,k B S S,k B T E,k D S M,k E O L,k I S A,k F J E,k G R B,k B Q M,k D D D,k B M Q,k G E D,k F F D]),
  ([P D J K,N F G L,P I K R,N K O Q,N F I L,P F K R,P A B D],[k A A A,k A A B,k A A G,k A A M,k A A O,k L O S,k E L J,k B E T,k E E D,k E G K,k E L D,k A A F,k A J G,k E O L,k E Q S,k B E S,k E Q G,k B Q M,k G J B,k D G E,k D G I,k B M Q,k D A K,k F O B,k F A L,k E I B,k G E M,k F O O,k D K S]), ([N J K M,N K O Q,P G K R,P F L M,P I K R,P F K R,P E L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q F,k L Q G,k E G L,k E L J,k B E T,k E L D,k A A F,k D S M,k I R M,k E O L,k I S A,k L Q I,k B E S,k B Q M,k A R L,k B A R,k B M Q,k L Q J,k D I T,k A E J,k E R M,k F G O,k I K R,k I K T,k D F B,k D F F,k F J E,k F J S,k I G A,k D R E,k E A D,k J D T]),
  ([N D J R,N K O Q,P G K R,P F L M,P G L O,P D E J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q F,k L Q G,k L M L,k B E T,k E G K,k E L D,k A A F,k D S M,k I R M,k E O L,k B E S,k B Q M,k I R E,k I R F,k B A R,k B M Q,k D F B,k D F F,k F J E,k F J S,k I G A,k D R E,k E A D,k J D T]), ([N K R S],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K R O,k L O S,k L Q E,k L Q F,k L Q G,k B E T,k E G K,k E L A,k E L D,k A A F,k A A I,k D S M,k I R M,k E F T,k E J S,k E M J,k K B R,k E O L,k B E S,k G A D,k K B O,k E D F,k E G D,k B Q M,k B Q O,k E I I,k B M Q,k B R D,k J O B,k J O E,k B E F,k E O M,k K B I,k E O F,k K B S,k L Q K,k F Q Q,k F T D,k D I T,k D F M,k L M O,k L Q L,k E R M,k B S S,k B T E,k F J E,k F J S,k G Q O,k D D D,k J D O,k E I B,k F E O,k J E E,k G D Q,k D R T]),
  ([P J K M,N A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q F,k L Q G,k L Q M,k E G K,k A A F,k A A Q,k B S S,k B S T,k B T E,k A A I,k D S M,k E M M,k E O L,k G A D,k F J E,k G B S,k F J S,k B Q M,k B Q O,k F L A,k D R G,k E D B,k J D Q,k F I L,k F Q Q,k J O B,k D A E,k E I Q,k G Q O,k J E J,k G Q B,k L K T,k L L A,k G J K]), ([N A B D,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q G,k L Q M,k L Q O,k E E D,k E G K,k A R L,k A A F,k B S S,k B S T,k B T E,k A A I,k D S M,k E O L,k A R F,k E E L,k F J E,k A M G,k J M B,k D D D,k D R G,k F K Q,k G E D,k J J Q,k F F G,k G R B,k A R D,k E D B,k E D G,k K D L])
]
private def rs26 : List (List Lit × List Cid) := [
  ([P M O Q,N J K M,N D J K,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q F,k L Q G,k L Q M,k D J A,k L Q Q,k E E E,k E G L,k A A I,k D S M,k I R T,k E O L,k K D L,k G R I,k A E K,k E R M,k A R F,k G A D,k G D L,k L M L,k A M G,k J O F,k E O Q,k I R F,k B B M,k D O L,k D T L,k D F F,k B B L,k E Q J,k E T T,k F K Q,k G Q T,k I F T,k D I D,k L M A,k J J M,k F J E,k E G F,k D B G,k I L G]), ([N G I K,N E F G,N F G L,P O Q T,P B D J,N G I Q,P F G R],[k A A A,k A A B,k A A G,k A A J,k A A O,k L O S,k L Q F,k L Q G,k L Q M,k A M J,k D R J,k L Q Q,k E E D,k A R L,k A A F,k A A I,k D R D,k E K Q,k E O L,k A M I,k E R M,k B Q M,k B Q O,k J I T,k D F F,k B E G,k B R D,k A M B,k L M B,k A L O,k E O S,k L M D,k D G E,k J L M,k I G F,k D R Q]),
  ([N J K M,N D J K,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k L O S,k L Q F,k L Q G,k D J A,k L Q Q,k L Q R,k E G L,k A R O,k A A F,k D O A,k D S M,k E M M,k E O L,k A E K,k E R M,k B Q L,k E D B,k E G A,k E O F,k B Q O,k J J D,k L M L,k B Q R,k B I K,k I R E,k I R F,k B I G,k D F B,k D F F,k F J E,k F J S,k I O F,k J D R,k J D S,k L Q S,k G O E,k G O F,k D T R,k I O M,k D G E,k J S J,k E Q D,k J G B]), ([N D J K,N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q F,k L Q G,k L Q Q,k L Q T,k D I T,k E G K,k A R O,k A A F,k A A I,k D O A,k D S M,k E M M,k E O L,k A E K,k E R M,k G B S,k B Q M,k B Q O,k J J D,k L M L,k E D B,k E G A,k E O F,k B R D,k B I K,k I R F,k I R E,k B I G,k D F F,k D F B,k F J E,k F J S,k I O F,k J D R,k J D S,k L Q S,k G O E,k G O F,k D T R,k I O M,k D G E,k J S J,k E Q D,k J G B]),
  ([N F G L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k L O S,k L Q F,k L Q G,k L Q M,k L Q Q,k L R A,k E G K,k A R L,k A A F,k A A I,k D L F,k D S M,k E M M,k E O L,k G A D,k E E L,k B Q O,k J M B,k B I K,k F Q Q,k E Q T,k F A O,k I R T,k A E O,k D G E,k F O E,k G O A,k A B T,k F L T,k L E S,k I K T,k D B G,k F J E,k D J G,k G E K,k D A E,k G J A,k D T L,k D T R,k J O F,k E D B,k E O F,k I O M,k J S J,k F O G]), ([],[k A A J,k A A M,k A A O,k L O S,k L Q F,k L R B,k E O L,k I S A,k F S K,k L O T,k D E S])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.node (.leaf rs1) (.leaf rs2))) (.node (.leaf rs3) (.node (.leaf rs4) (.leaf rs5)))) (.node (.node (.leaf rs6) (.node (.leaf rs7) (.leaf rs8))) (.node (.node (.leaf rs9) (.leaf rs10)) (.node (.leaf rs11) (.leaf rs12))))) (.node (.node (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15))) (.node (.node (.leaf rs16) (.leaf rs17)) (.node (.leaf rs18) (.leaf rs19)))) (.node (.node (.leaf rs20) (.node (.leaf rs21) (.leaf rs22))) (.node (.node (.leaf rs23) (.leaf rs24)) (.node (.leaf rs25) (.leaf rs26)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro fn hp p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11
  by_contra hnc
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p1⟩
  have he2 : EvalCl fn [P A B D,P B D E,P D E F] := by by_contra hne; exact p2 ⟨(by cases hv : fn 0 1 2 <;> first | rfl | exact absurd ⟨P A B D, by simp, hv⟩ hne), (by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨P B D E, by simp, hv⟩ hne), (by cases hv : fn 2 3 4 <;> first | rfl | exact absurd ⟨P D E F, by simp, hv⟩ hne)⟩
  have he3 : EvalCl fn [P O Q R,P Q R S,P R S T] := by by_contra hne; exact p3 ⟨(by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨P O Q R, by simp, hv⟩ hne), (by cases hv : fn 12 13 14 <;> first | rfl | exact absurd ⟨P Q R S, by simp, hv⟩ hne), (by cases hv : fn 13 14 15 <;> first | rfl | exact absurd ⟨P R S T, by simp, hv⟩ hne)⟩
  have he4 : EvalCl fn [P F G I,P L M O] := by by_contra hne; exact p4 ⟨(by cases hv : fn 4 5 6 <;> first | rfl | exact absurd ⟨P F G I, by simp, hv⟩ hne), (by cases hv : fn 9 10 11 <;> first | rfl | exact absurd ⟨P L M O, by simp, hv⟩ hne)⟩
  have he5 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p5⟩
  have he6 : EvalCl fn [N B D E,N O Q R] := by by_contra hne; exact p6 ⟨(by cases hv : fn 1 2 3 <;> first | rfl | exact absurd ⟨N B D E, by simp, hv⟩ hne), (by cases hv : fn 11 12 13 <;> first | rfl | exact absurd ⟨N O Q R, by simp, hv⟩ hne)⟩
  have he7 : EvalCl fn [P B D E] := ⟨P B D E, List.Mem.head _, p7⟩
  have he8 : EvalCl fn [N K M O,N F J M] := by by_contra hne; exact p8 ⟨(by cases hv : fn 8 10 11 <;> first | rfl | exact absurd ⟨N K M O, by simp, hv⟩ hne), (by cases hv : fn 4 7 10 <;> first | rfl | exact absurd ⟨N F J M, by simp, hv⟩ hne)⟩
  have he9 : EvalCl fn [N K M O] := ⟨N K M O, List.Mem.head _, by simp only [evalLit, H.toFin]; cases hv : fn 8 10 11 <;> first | rfl | exact absurd hv p9⟩
  have he10 : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, p10⟩
  have he11 : EvalCl fn [P R S T] := ⟨P R S T, List.Mem.head _, p11⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1.main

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,false),(3021,false)],[(291,true)],[(2219,false),(1146,false)],[(2219,false)],[(1144,true)],[(3567,false)]]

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
  (cond (Nat.blt j 24) (cond (Nat.blt j 12) (cond (Nat.blt j 6) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x1004dc0372e4c1004e0036ea501004d8036ea401004d0032ea501004c8032ea481004c0032ea401004a403fb61410049803b721010049c0372e1c1004940372e0c1001fc03aea0c1001f4036ea141001ec036ea0c1001e4032ea141001dc032ea0c10021000740fb00ba98404007200ba9810400f200fed750400f200dcb7304006c00ba87704006a00ba87504006800ba8730400ea00dcb6304006400ba86704006200ba865040440365d901002a00361d881002980361d801002900321d9010028802e1d8010028002a1d901001f802a1d801001f01e40261d901001e81dc0261d881002d402ea5501002cc02ea548100a00ba8570402002ea14c1001b40261d501002a00372d0c100000027c100ba84504006c00a874004006a06400987440400680620098742040066008754504007f00a654504007d00a654304007b00a654104007900965410400770086545040075007654104006f00dcb3304007000ba932040380261cd8100c009873404006b0065435040069006543304006300dcb23040100261c98100000007c10098724040000000f04021d89810000002bc1008742604068019509410180065423040580195054101100732120403c01cc840100d00532120402c010c850100900432120401c010c84010000002fc10c00000fc10000001fc1000006f040000005f04000013c1 (cond (Nat.blt j 2) 0x421f10021fc008c48b8261d9201009b02ea55201009903b724e01009a03eea4e01009983aea4e010099036ea4e010098832ea4e01008e83b718e01008847f8261d8e01008d83b714e01008e82ea54e010068026194e01008d82ea50e01007e87d0261d0e01005e826190e01007cc7c0261d8a01005d826194a01007c87b0261d0a01005c826190a01007ac7a0261d8601005b826194601007a8790261d0601005a82619060100780261cc601005982618c601005e42610c601006e8261c86010058026188601005cc26108601007c832cc8601007c02e8c8601007b8364c8601007b0324c8601007a82a0c8601007a0260c8601007982dcc86010079029cc8601007882d8c860100780298c8601006f8258c8601006f02d4c8601006e8294c8601006e0254c8601006d8194c8601006d02d0c8601006c8290c8601006c0250c8601006b8190c8601006b0150c8601005bc5b0261d8201005c05a8261d0201005a0261cc201003b82618c201004842610c20100588261c8201003f426108201004f8261c4201003e426104201005e02cc84201005d828c84201005d024c84201005c818c84201005c014c84201005b810c84201005a403fb6d41005a403b72c410059003b729810058803b729010058003b72881005840372e9c1004fc0372e941004f40372e8c1004e003b72581004d803b72481 0x40134edb75090401fa37efed74090401f8edb740904037afed73090400e7d7653090400e5b765309040166fb7430904012af764309040128a7643090403740bd765430904036cfedb20904036afed8209040368fed7209040368dcb72090402e2ba8720904013cfb742090400f8d7642090403640ad76542090402baba8320904012cd743209040338fedb109040336fed8109040336dcb8109040332fed71090402aeba8710904007d76531090400feb7431090400e27643109040328fed210904007fa97210904007376521090400fcf7421090400fad7421090400f8b7421090400f6a7421090400b276421090402fe65421090402f50edca980402f90feba980402f70fdba980402f50edba980402f30fcba980402f10ecba980402e90edca680402e70edc8680402e50edc7680402ac0fb87680402e10edc9580402e50fba9580402e30eba9580402e10dba9580402bf0cba9580402b70edc8580402b50edc6580402b90ba965804027a27709876580402af0edc9480402b30dba9480402b10cba94804022e0db974804022c2ad0ba97480402710ed874804026f0ec874804026d0db874804026b0cb87480402690da87480402670ca874804026523f0e9874804026323d0d9874804026123b0c98748040287b402819401d50dc100806b0075427040181c401d505c10040e90075407040)) (cond (Nat.blt j 4) 0x1010cbaea1ca41010c36ea1ca41012c3fb6d0a41012c372e90a41012b3fb610a41010a36ea10a410109aea190a4101092ea150a41012ab71950a41012a36d950a410129ae9950a410129361950a41012887afdd950a41012807a75d950a41011f879f1d950a41011f0796dd950a41011e878e9d950a41011cbfb6cca41011cb72e8ca41011bbfb60ca41011bb72e0ca4100fa3eea0ca4100f9b6ea0ca410119bfb5cca4100f8aea1cca4100f82ea18ca4100efaea14ca41007b371d4ca41007abedd4ca41006a7dd94ca410069f5d94ca4100696dd94ca41010d3fb50ca4100ec2ea10ca410088bf9d0ca4100883f5d0ca41007fb71d0ca41007f3edd0ca41007eb6dd0ca41007e2e9d0ca41006f3dd90ca41006eb5d90ca41006e2dd90ca41010905b5d950ca4100ff3fb6e064100de0ff372ea064100fe3fb6dc64100fdbfb61c64100dcbaea1c64100dc36ea1c64100fd84fedd95064100db2ea1cc641006fb6dd0c64100fc04e5d950c64100fa3fb6c864100d93eea0864100d8b6ea0864100f8bfb5c864100cfaea1c864100cf2ea188641004af5d948641004a6dd94864100cdaea108641006c3edd08641005b35d90864100ee0485d950864100ec3fb6e024100cb0ec372ea024100eb3fb6dc24100eabfb61c24100c9beea1c24100c93aea1c24100c8b6ea1c241007f0e8bfb5d8241 (cond (Nat.blt j 5) 0x101795968c8681016950a61c68101790cb5951c86c100cad94dc86c100dc990dc86c1016ecc9d95cc8681016e56f1518c8681014caa1edc2c100e91d0ec82c100ec9d06c82c100e81d0ec42c101099dac8428100c8e5caa02c1015b48661c281016b19521c2c1016a8bcd951c82c100bc594dc82c100ce190dc82c100cd9905c82c100d918c5c82c100db10c5c82c100cc190dc42c100cb9909c42c100c9945cc828100b8595c8428100ce18dc8428100d810dc84281015c9518c8281013a15abfb6ea241011c95a3fb6e62410159bfb6e1e4101593fb6a1e4101383faea1e41012fbf6ea1e41012f158372ea1e41012e94fb72ea1a41012e14f372ea1641012d94eb72ea1241014dbfb6d9241014db72e99241014cbfb619241012bb6ea15241014d14c372d95241014cbb2995241014c372995241014bb6e995241014b3f6195241014abee195241014a1282ea195241014989bff9d95241014909b7f5d95241014889afedd95241014809a6e9d95241011d93eb72ea0e41013dbfb6dce41013db72e9ce41013cbfb61ce41011bbaea1ce41011b36ea1ce4100af93b3fb5d0e41013c2e9950e41013b88dfdd950e41013b08d75d950e41013a88cedd950e41013a08c69d950e4101383fb6e0a41010f138372ea0a41012f3fb6dca41012ebfb69ca41012e3fb61ca41010d3eea1ca41 0x406e2a6d874a0406e0c5d874a0406beb5d874a0406bca5d874a0406ba95d874a0406b86f365d874a0406f1865c74b0406ef65cb84a0406ed65ca84a0406eb65cb74a0406e965ca74a0406aca6c874a0406aaa5c874a0406a895c874a040639a86b74b040637a85b74b0406bda65b74b0406bb865b74b0406b86b965ba94a04067ca6b874a04067aa5b874a04067895b874a0406766b165b874a0406af65ba64a0406ad65b864a0406ab3f4765a84b04066e1e5aa1d281019b256a1d281019a9a9596a1d2810023ea0199d985a899661d281010972636cec1019eb2eb60ec1019e32db60ec10119add360ec1017c2ea35cec1019cb2d75cec1010d9db694e8100fe9d7694e81019bd96ea4e81019b9952a0ec1019b19529cec1018a55261ce81019a19521cec1019999536cac1010c1d0f6cac1018fb2e35cac1016e2ea35cac1018eb2df5cac1018e32f618a81016caa1edcac1016c2a1adcac1016baa16dcac1016b2a12dcac1018c9952dcac1016a2a0edcac100fc1d8ed0ac101692a1eccac1018a9952a0ac100dee5cea0ac1018999529cac100dde5ce9cac1017859261ca81016fd5261ca81016f54e61ca81016ed0e61ca81017e99521cac1017e0d85951ccac1017cb2eb5c6c100f81d0f486c1015aaa12dc6c1015a2a0adc6c100cddd96c86c100ee1d0ec86c100cf65caa06c1))) (cond (Nat.blt j 9) (cond (Nat.blt j 7) 0x40060b72e761ec1001829edbf76b0400609fb6bddac1001825ed9f76b0400608fb63ddac101dfeea3ddac101fffb7ee9a8101ff7b7edda8101f8eebe1da8101fe32bb71a81005eea7b5da8101ef72ba1da8101eef27a1da8101ee6e7a1da81005cf2a761ac101fbf2eb5dac101fb72e75dac1005b72a75dac101d96ea35dac101eb5f9f2f61da8101eaf2b61da8101ea6eb61da8101e9f2761da8101e96e761da8101e8c4fea761da8101e86eb21da8101dfee721da8101df44e6a721da8101dedcc6a2e1da8101481dbf71681013f9dbf2d68101eb7b7ee968101eafb7edd681014fdea7b7e1d681014f6ebe1d681014ef27a1d68101e972eb5d6c101e8f2f6a5681013b9db6e1681014cddff2f61d681014c72b61d681014beeb61d681014b72761d681014aee761d68101dd72f69968101dcf2f61968101496e721d681012f1db29968101dc12e9daea568101da7b6fdd2c101d9fb6bdd2c101d97b63dd2c101b86ea3dd2c101d87b5bdd2c101cffb57dd2c101d8f197b52c101d852a9d97b52c101cff1979d2c101cf597b6128101cee9976d2c101ce61976d2c101ccf2eb5d2c101ab6ea35d2c101cbf2d75d2c101cc71975d2c101cbed975d2c101cb69975d2c101cae1975d2c101ca5976e128101c9d976dd28101ba9c872f61d28101ba2eb61d28101b9b1b61d28101b92db61d281 (cond (Nat.blt j 8) 0x10ba6528042e99460100b9654042e590e013351dae1a983faa56010f556e4a61bf00d8733049eca9dcc82d50c2010b5431804bc4dc4cbe1cb5c6c15b6009982e550e010b954180539cc9ddeb61c842415e095a872a042e54860101aa19e1ac930614673fb50255082010627374ac5a05e0ca6ed4b05dba4e990a81003d02a94ec023f6732390feca5804cdca9639043c5a3f47314b8096431804bad82418296a40096530055812802e94c20176aa5c643a056d96b825908601a64ed2b07193b4ac10ba643804f019a19e1a883fb2a6010e73ea7274ae6a300d763504035d0c4147a35bc86ed4b045c90ccd0be0feca38048b772a54a41dca9539048a6a72196816f42f6194ca415a80ba653805cd025484201bafe76a06ebfb1a814e847416ba3c652a0406390b942800d7645058f978772a4ca411ff72f0954218055fc006288187dedfba9a04006283b3eea68101fdfaebf62c1001877edafb8b0405fe061d7b67ee2c101fc6ebfb2281017e3a7f7228101fb72ebb62c100186c7ebbaedc8a0405f6c9eda8a0407e7061af2eb722c101f941869cbada8b04006197b63f9ec1001863ed8fd7b0407bfba8fd7b040060ffb6bedec100183ded9fb7b040060efb63edec1001839ed8fa7b040060dfb6fe1ec1001835edaf87b0405acca9ed7b0407afba8ed7b0407adba8db7b040060bf2eb61ec1 0x157d4bb12e5e900d873705ecdfe58ea1ca8196a872a051c0caa1c28163d37f28182206c7b621a870a0656e98e812fd00ba210043f2e56011bc0fcb218072e79dac11663330b96218058861c2c1019e10a0b9c02e994810fcb658045fd2b02f91b1df53d8bb14a994e1cac153a872a044fc02e94c011f00fcb5380402e34212bc2e07f666f060819ac3c8183e06606306506426006200feba60403fb290100fea8504281516f17106d0b606e06f0b96418041bce8c1d5c99bd06e9b705168c9ed76a07fa1cca415bb4f32f522c2e90707a03b9361fe872090402ba2383f92b4479b5c964a04800b653105df1dd8cf658ea0ac1b4c963a05e894d41a81acde41c1ef90d884281b3c962a076a58864100ac802d50d01b5c963a04ba76a58ca41d87320905058c82813740b541080406bf7212a50a846277f0074321057b549432590e01685bf721cca411d3b4254c82014656a1ce8100ec96504032a54810fec9580406b66e66f027c4397764fd241c41c93ad2941fca801a01e5ba81f09f8788a0a15ff7aa07a2d58c06e56b56ef0fecb48047f83fb2e6010fecb58043fb2ce013bc27727b0fea65805e00eca6704806a07847e43206b76f4e45be4f61bb00964340444bf0606e22760095424041e17d9e841c6cf194a8153901c3267a70b53208057cd7aed7190e817818002753b326e272124126)) (cond (Nat.blt j 10) 0x402550d0148186a4c2f4ba2dbb612810fe65380403fad90100dfc18fe00eda85065bb6128196eda4a0610f5cac1a43d72b0596a10e810cba438041861096531804e53a842a054e9086811400fa0eb13c060d727b61a8163a842a043be10b5c6c12aebb6128100db9becec6592a0ac1b64d72b0590a1c2c100a6421043884a2e935cac1c9edb6a06572e92810e501dbdca5cdde98187a6f31fc6efbaed86a06ebb5da81663ba6d74b04aedefdeb50a15eae9b5cec106088d5eb52b0619818626ad677ba6d72b0618f5cac194a863a0656a18e81060b818265bd34b49ed9eba56a192812dac1915653a862a054e988681862d71b040061b5b99b8ae975d2c128b13793a542a05ae8186301cfdcb58d4ab9ec8fed5b43a5e81be5c9ddd8cc82c652a1ce817fd060956d026150e01095431804e653d72b040361c8c1164ea1ca8106c7a8060f096b3baed85a044ba1535cac101bf802a5904176c00d8643061935cac10f353a642a043a432e94e01060d2ebb596816a2263018ed7850a4f9c254c420100182406063900ba53206d4f5cac100dba5504076476e00ecba70418bc0ee5fa4b60ef00ed875045a9fc959c4b0bf15e5cf9b8432e996012f9ba6ed4b042e432990e0101cf9aa51fdec191285291018b900d76330403618dc100bdda991f1eb4495498bf1e9d0d8bd469d0446bcbfb2fb5da81 (cond (Nat.blt j 11) 0x44ac1dc494ae819eb06806906a723372066bc19720767e7066901a6f6802a550c13ff0ec53c6fa5ec5b00cba518043ed0ec18f666f0064325055ba6e74b044901e4ddae7b69a8107c07d192901a002594d810fe9538042a032594e01062fa57b692817828c2a02942cc03fb069b4192a06390259486010a2653870b0596a10a81432870b041886fc1f01f82802b996908681096510804014c400151a320a050c61c2c1ba3d72b040290c4810cba3180400e595a643a0418b401c0618d4d81a36774063fdde03c9e0ec2a1066c8fbaedb7a04036dc8c16e8060a41937067cc025508811e70c964280432e50a01068f650edcac100954360402590d81062ac18a5189fc285ad82ec68c2f018ef0acbad865a05cf4e4b92fa21a540a06eb610a810cba2180403bf063c9dadd9c39510bf2740669432e9da0100dba73040369c8c16ba329064ed10bfa63d72b058e950a810693b7653a72b042853c5abd9842594c2010b0c9eda6a050861c2c1062e54e8842810fec9380418bf6feba2d71b064f2e8a8100ec418fe0cb96580418e373c7380b600fecb2042bc9901a4032e99010cba6280432e98e010cba648042b819b200a86420402a194813a667f6315715351f4062b018a84313e36a76f36bd061f0bd8c801c4fad90ea0ac1b9ed86a041fc32d90e0100feb94043fa5960158612a16c441865 0x12419b9066d5c53b962a064f2d8a8100ea72306e7b5da810f3c9ea75a043fae560106e95ba64a04014606090d4c3fad0e01b4ed72a0400ed72180419af065c5c86a02c17f500a73250432d4860154ba73a06d7b5ca810feb5480403763f46f507243ba72a0432d50e010edb43806d7619281b4d872a043b6d4e010cb4218054ee9ca817f1065f807f61740e016e084a8ae45c51ac006681fe42f42065b037a1018d98c11a4c9c5bc0769067d42ec183b065f9fddfcc5c42f45acc8019c194036e98c15be3251271296f062e5f473c065b418f1069fc19637b406485db19e04a0192948197b064f41939064dff9c842415fd4a14a312aba4d73b0618f9cac12bc0086327058ca1c2c10cba41806eba196811790cba5480552988681a54d83b04255042010c954180727b6968141a320a043fb2520106b94cba3a0407fb6b734851ac43f0ac82dc2550c2011250c9543806eb619281074063f7276196810be12d0f9061b10e98868116a064fd0e8842810a20a101fd018a100a6432041955ec70e60ba063e01bc3a032e94a011280bc00a5321044a9f31a420a0418007ef068e12d4021908c1642871b0465fb0a5421805eba5d84b0418f012116300a6532040064e9ecdebc4b41e449caf019ed06a06b06c07a07b07d12a07e07f4244a36fd5ef5b3461063e990e1cac10b80a10109419387b17ad)))) (cond (Nat.blt j 18) (cond (Nat.blt j 15) (cond (Nat.blt j 13) 0x147c3fe4a206f385e8c5f75fd5fb0cb54080432d0c2011ddec0190c8410e52650600793a70cb9638042e58c60136b5fa43b972a04150c42015b05ba013dc187f1f7068a019ea00721050552e5ce815b37c2dc5999070072013d07e859829cc847d81880361c881061ec7cc7f41a266314f03a222b0624760cb641804fc418d82a05b6069cd9d819a77227e05e40087203041823381a220679019e07ff281d545af6c32d5060116107754ba63a041a9ccaa02c106b954b83b042bc010c400123f631a80b06d8f60ac10cb63180404e83a906d1e52e9ce811c3b6e5201cbeda9a04e904d800777b25b6487a84d8186c1e41ee067dd889384dcc7f132f11e646713f50e94f8d5298a01abf762070241866181a152e9ca8100da72204b8003b69d414bc0eda9580404bf0619c6fc2e5c86015a0206ac4be56e9d28161a0018ed4bc067bc7884b81bcba46f8eedce81a11941b19e818641bc1e65fa4b936b1f42d0fc4dc4d5ea96b8d00ed877057f4e73d067a819e60972108041b14ee5ca8172a810a072e7a1ec17fd128a72d81b05100eda700524c1f81fc8811b62d81b04484d0018e44b21b9125060ec6cc6f419e60665f14b03621eb0edb65804afc6d10d44b432d90a013b042ecbaed7b048f95d03fad960123c5f100a8750059b1df003b5c881b6ed72a0432d88201962a80b04c728123590cda (cond (Nat.blt j 14) 0x5cc1fd018607f030a3e1736061917e10ea1ca81381a5088f1c18e966560306408ce5033c7e916c3ea060006ec18ea6129c0063ec02ea540195ba43a055a01a3436b7af2692a71b80639cf983f51e12903ced7610a81001a7a069d97bdeb4a948ece3e400ba93004e680063d41aa60619d59802e995017e60ba5438072975d2c127e0b533c2f353f06bd1b3f761ca9bc0183800a8720057ad52a1ca810cb9438051066c8cb9ab592a1ca81096420804ca50aa1c281141a6f069ad7909ea4ee9ca810cb953804eb9d865a040063a018b41a7630062d8329486010cb9218051c6e7610a81a5d842a04b95b873a0419fe1e2653842b048c83b694e014600e546a0bbb5da42a0401321ac7ab12e3acb9d864a0450edb938042be4ee1ca8132e068ec18b201eb50b8f992c8fb82ec6a83b6e56014b71a70ac0be1ac0f71fb0f8067d58c97c10cc3801878065942c81a392790a7b62d71b04052b5250cb96480442bb41e8c9d0e9122d78c3ed8721904dec7014a5e9cae0b8149019705220b964280402e591015ad5ab065c81a3694a872a0418a80b94218040302c5e8928508cf942c01812b42d01b01a33062982a02d42bad369ca81f87210904da4077f066a178db94a47e3726210cb43180485f2013f82c9af58f53f018a72251711ff3ae2ad5e3579068c88dc1b998c1afa32c7a1221065229070 0x5485902c12e80740db8658041dae1bdd2c10783b10036990a010ca642804ff81d41c830ca5438041b95d419206be067ec556f032bad9681cae865a055d95b1aef2b6e1a8100187506789d9c9cc1aae2b21e4065cdcb49b81a725a02a657c06d9c1aa22a5062dc182906a9818ed062849809885acdac7b818fd1e34ba001ae319b81ad0a895fd0c4cbc22a40628114ed069d41a713c06bf57e14a850c0cbd9941ae26b32b90f06e506df01823061bd2810e0fc14907f044600bc0740e509ffc4b45ac7fc5a89b94a92981a6867d663131066e04cc4943a81aac2ec0639c3e83b805234370af06ac41a6f0ba1250b373a872a0448d8f45885852919f4bc8196b0af2818b10b600fb50fd1f5cf1af15ec03b2e8c127d42c32b6615f732a57606af9abdffc186b0730723ee0b906ab81a700a9063d42b8412363b144841f063e4001aaf06490a887b89f04bc1afd061a9ce9c81ae8ea50ac1a315795752b432932a7aa7ac0eb6605f607e061e939cb06ab41a6f069b41a6b063d2d9360ec1211e90f10c8fa84842a8506e43a0713ec0b70a70ac0edb548058e2d761ca810fd078b5da72a04efc042e0ab47e0b20b10fc0aa0fb63513a13947c6752ea0658c18ab94cb63a06d8f5cac101ca0fb5bf96b16b88fc19a900ba94004ca42b970018704bd37f6f60689de815d9ac15bd084da0bfcb56b6b6)) (cond (Nat.blt j 16) 0x401508481066067069d41a41a8192006d843b72b041b81bc32a10e0106ffdca87905706b1e56a18a8193a821a0721b5cac10c9310805c00c953404062722e0065321041ab1674062901fdce01b75066b01b7b0c9521804365486011418244ef061f1c422069cf176a1281c86d74b05ce953c3b8036e948101a901aab07906dbc19a606dd51e4037218c148bdcc070a0bb0ff4f9da9c1cc1941a6e065c4be8374447a6694ee54d862a04600d1832a1920100da863051d9536a0a814e90ed5438040ca8d76b072a36dec12ba0639802e189415405f467866295db74a04e95db84a04e06388f411494ea0868127b2ec32b065863b72b056069ccc5908281017b99c87c01a7963c06cf41974a53b72b06952dcac100ca532043294c6010c5421804f9c1a2ec5db74a07176e128195c864a06572a1281062d402e10941ca8d72b0610adc2c1821b70b04c55082810963108058ea086812335a3081a273d695b00bdd4d90868142192dcac101df81a613fb76406ca41960065f019aa067e56dd6d4aa8a94cd0af41ae506aa41aa1fb721090418372f42b15c19650ceddee58a41d90b32b6d9681440067a9decbc8fe01829060d56d019b52b9062d418a906ca81939222064c41a2e1b600f764507a1bdd2c14ec4280db643807adbdd2c1241bbaca6d74b055f592a1c28106c0ca65380432994a016e5 (cond (Nat.blt j 17) 0x41abd069b836e94e0106d181a79b872109065761ca817251781f2a361ec147b0ca8658053d8006599ec1c86e02c1205e15b92f91e2576dca810ed9538040069fc1aa97a806edc029d4c410cba73804db1ea01bbb06f9419fa06e9c183815ea802ea1c41a5b872a0598d8fc2e43b294a010ba4e40bc061c419eb268001ae54b1060d01af70b86cdc8196e7a406edc1be1067d850eca538044a81c760eca648043ad8d41ab7cad865a0418af4e6019b01ae1069d01a7f4ad060c01af30b45cdb8196a064f9df81aa9689b81b2d06eb4d901bbf7a006ecc1bbd067c81b7f0b3341ce4067c019ee2b70679818fe0985428041ae20db8428042d42d96858b58afae3dd2c100eb866042f81c6f0b7123ba5f74b044066fd4861c2c10b863a852a058a8ae8066426b12a65d842a044b04bddec36a1960137c0ed6538042c92f98980660069a1284182406b9c2a1dc81a7d389881b2106e84ce1dd01ba706ec419e6068b8a43e072a018606b06e8075066e12e52cc2a41aa90b40985218042e01d819ad0706ab063c4250c420194a853a04bfa53294e81853b72b052d9a941a2743ac9db85a043b6552015657618a81001aac4787fb06af81fc1ae26a500b742504ce0193446ffd7210905ecd1e3e9c8424176606dd4cb01a7100a9531041ba876706de81ba4066e419f3230954a72b043b40150c801069 0x1069073a402a54cc106f84193e06c7bc06be819b84360bb5774fb0a600dba53041aa756e1e757072b5f400a653304ff43694c201067fc1c3200da5340403728cc100ca530041b3b0a200a7435054d884281066c890bf653b72b044a1ad01508420106da6e990864195da64a07176992812b993c542a07276d968106c90006bd019fa3b806fffb6dc8641feb721904f0ec543804032150c100ec8540723adda8193c862a041afcc9da65a04ab9d983ca5769d2810c542080419fc4ff01399fe7ee1c86413b0001839c9da86a07276e1a814e2060d40c5da74a043d13e019e3001ae300a753304500ba75406e9c842411a3183b03fd3d16a15369ca810be00685b8c1b7a3ad3b27f34ea5646b23384ab134063dc3b2d4e015295bd001b3006de01c2806fa1f95e13206bc1539988d07088285a8002950d4163d66f068e03694c60117d0e756a06bd98e094b06d8f835001d084417704ae121070062b14b4067c00db873058f41b35112b018b40e354d872a043d42d54b003b59501015918e81a2d068a41a2506c899b024113e50fc06b670528001aa86a74af0fb0ff3e40fe0018fee950a4106888380006ff003721cc156d068b16944068c98956a402e9500137d0ecb5480448c053c072a03d419fb5a40fc064841b72068069bd6a01fc32950a01065b0325086011670ca541805cf818a07b2))) (cond (Nat.blt j 21) (cond (Nat.blt j 19) 0x4183446f001c6adca642905cb48cb721c82410074201040067b552a1ce81070f539bf61cca41db873290652e98e8106d9d8bbb2ff62c106be80769201cff062dc61c1cba06bbdce81cf7441d37732070b81b81c019af066ac0194c8c107638836a3c956f06bd03c8192828b06317f31206ad81aac069e0d062456f44064067e819e612b071e44b42d81b340696a18f6cac10ec96380509d5dde01d941c2a0669c1b018b300b965204032e5941072d01ae9066a41c402e19481073e36d94ca4100dba65041aec064832b6dda8100ca654045d59653b10b041aa1653db1b05cb41ceafb653290403ee194100b9650041d277958038d300da656056b594ec82c10699dfddda41a651b06e2a5db74a069536cac1872db1b041a3c57554806ac81c3f061424862db1b0698b6c6c113d0ca8628064f298a81201b67561c9db76a043b259601005c94ae1936cac1a64db2b04fba57299281a8db76a043b254e01539001b3006dd04f9f9c1a7513d06db03294c201063981beb065a0196c0b248d06de47c95ed4ac40054302041a85070c01cc1bc5b465a456207a86da74a044b01b7b06f06a984f00066d419a10e6070d03a01a7b06d16b06bbd5801825769ca810fe001b2a06db81aff066f41be60658c7b55d819670ad34858406f06b1690ed8658054f61b69ca81001b2706dac1b73068b036950e01 (cond (Nat.blt j 20) 0x1073a81c284af77006fe83001c2506df01862baec86a041cecdc86429041b385a4001bee063e5ed0193f071c01cfa1c1cea0728830087327054d01bef21fc99b41cad5b6068d01b365a55a20690018f7073e05073a1ec99c97b019d5c9690187b081cac4a6068cded19b07001cf7064a89c418f6101ce7671571061d82e9506017b05ea0650ba6418041c7d564061e958c196c06966952811ec55b0de13994a5201464529ec958c1879075ac8c95896ac1bb53d9b819f9067dc1b93c37294ca416674170eca95805eb95a4c0eca54805afc474190023600fecb40407a806ebc9755e8e4deb14f19a1ea9594de11f1af01871455a01cba4fa93ba62a077298864101ea56889941bac199941c715724819f006298186c0d1edc56506b801cbdcaed76a041a2913d26576801e9d68098d006be01c6f067b0a2c18bc24e537663060b81bf17a55600c1d6a6b776552b3d5d4d077f81a3c3a513c264a5c864a0407a77a806ea00372a1417a4535061ad3fe5aa1ce810719f7298ca410ba63180402e98d0100cba6204600dca6304036e9881062c94b55d88e58e41bb54fa5360719d4bc19e4067898c4c4bb181aee141a3223a23d57e5210ecb93807b2bddac123513046e239072a41afa007f16a800ba5318040150c4810a43108044f292e94e8194ba53a048903b2e52015a3005dc87219041874 0x1db7210905a06ef43c8036e95c1098b81a32140071881bab06ec41ba97a2072989eae1b5d2c15432e196015d59c0070d13e01a24dc8542904032e15813b6b54d72b047d7b2ff5ec1ecfd76a05532dca8100ec654044f407f10c01712a106ebc0070a81bfe0b94ee14fe552e1ca81fd8542904eb32fb61681001c3106fe82d5fbc1ba006de01c75269d86f74b0440fe1d4dc0642801bbe7f7075ac1ba26b500dca65057a01e819bf3c1a21067ec18a5067cc2f7b2fddac100cb65604a062dceecca8900edb85041ba40b9067c832d94e01062dc406fcc2b82aff61c824157054b873a053c138818f701fb41bb606f936e1c82410a8063c52f95b4c881ce24eedb643290418f45b6001d6e06fac1b7d2819b1012fc506aa829c03b6dd4106fac1b7bdb87219041d6b001c6a7e6281c41d3c06dcc1bed06707b06ebdfa1a98193f5ba070b17ad6a95d04f81e969bf61c86410087215041be3073d978828a4e994a815a906ab01be6063c02b36e1c424100b872307b3f6e281fdb721904006fe178419e75e306ab41b615a4073c00072ec1b74501d23064a019225f767d7bb00dc87704900ba76404192a6a5671065a819e4065e01960071f41cb5ec8fd7b054e41a31068ec1c300c1c41c82990820157d15eec406df8006fc81975072c81a39070b819e15bb7b809ee94e56f41ca606cec1a23)) (cond (Nat.blt j 22) 0x4da06d15801dee1b5cac1074267001c64061074841ee80b70fe077a41c20067b0029d94410eca758041d77dca7209061ce9cac1663078a0181cbc03b2a5010f4070dca2c19019ab06ba41c2113618206fdc19d1d12a01d3a001cfb0f8070d81cff6721d1bd2a05b6572e128195cb74a06e135cac106a23d002b43d01dbf63d06fd8afe9b2dd28106af41a00072f54c41ae8723011a0acd2841841d345a7001ee2074fd9a818a4002a03bc1dba06fc41c2d347f4206f9c1bed2ba46a47e001c72070d029c3b8c0eca518047ec1de606fd41db806fbcb987fd0077ec1c2b6671802e1d5c1078e9d9402dd95410eca858044a09c1607852906d90ab0ad429908601001cef076cc1bea066d90f41c26078d07a5b421a041a2fca6db4b042484901abe06aa11d81d29008cc18af27595a843a041d27001c67076f01beb1f5076b81be52802e15141101ce943500b8423072976d2c1068a00071b81db806f9c1daa06f84ae01bfd06edc1bb906ef41bb52aa060890e91b8a981ca40f36ae2a4001c62071b41dc2f81da906f81bcc18189c2e41bfc070a81c7953b075c41c3a060d42d1f073854a81ea807594021cc9415245b3074a01d2006add5d1494c947ac3ae94e01595fecb879045076d0ad32b6e168106f88263406ed01bb07fd2a1071fc3b9aa49fc0068ee152dcac10f6100072e8036e1dc1 (cond (Nat.blt j 23) 0x41dee387c862ae00b76250419340731a40eca83805a80706ea4019084c14b60778cba8a390501e3dfdb7109041c69013077b43ec5881e2d071902068e01d2706c881b247731a0071a81a7e0018bc076f01bf34881ec077a01dee0fa161078b1aa82901e6f0a70718c1cfc4c032a190128b9f72a1c64106cbc1a7b065dc1b25b2dd2810719802590981678078d8258842014ae2032e19201001ca0072f83cc4e81e250622c1de7064f03b250e0106ccd6841de0070ec1a2775e076d1f6a207c0799c1fc1c77073d01eff06dfc1abb06adca90193d06aac5902508420117647d073f42a01bcafa4ea18a81101a73070fc1e30db86429076e188641074817f00077844d01c7206494cb72a041cfefecb719057e618adc6c10018ab071d81cb4074cc1efa07bf03a44c01dfb070c819fe515076ad6679073078f81d81c6e071f0032a5841481ef306ac41aad27a064cc1c2316d07f26d07b063dc02dcc9410652b4181efe075e55acaec1d6b075a4197096cb73a0729b5cec146a0a1fd7310904010c4081001cad0e2129077d01c2b06a9c1aab16707507bb41bfd267063c4180abc1dbc0eda858040372a1c107bb4ba41cf206a8d9c01a81e3506d0a906c840150c841643b72b055b55b81d81b45070b419b76f40b306ccadb64a041b3a2320eca43804af4aa10ea08681001dfa066e41bbb3f6d681 0x41e24066dc29ded003725841065e818f1076e41da7075fc38c1ba80b0072f1e9de8c1c200ed9438041ee395db64a06572d92812b70739c19b1c9db64a041e3b621b70b041cad94db62a04aa80062feca879046ac1b41ba0063a41d7700f065bc2073a450648807ce065b81d26501e617bf06ba9207da06a85d8b597fd86209042e9882017e7004701e3e7bc00d872504a14036e0881079e01969063e86bd7c01d60073c44f4a177001d7d2019680748197a700e87250402e1c84100eb822041e387b606b84906bec1a736fbecafd8b049b4e87fa1c864100feb85040075b92078d1ec81abd157a06304a41ab9079c01ca506b8c18f21a7101d38073a41cbb063d04d45bc1bf7081870001d730758419bc081b2e06dd9aa81de75e3017915d57c400759c1d6b3c1e317af06aeb2bb61a8100b742104706ad01ca006af81cf400eca850402dd8841176162feca62907fb21ca4100ba62205ec80072e07078a41a3e00a7653072b69da8100ca76404036e9dc1caedb7a046ac1ca906ad41aa10a8060c81dbc074c81b6506cbd3f41db0001cb212516c078dc1c6e068e81c01c42bc606ac802a1c8c1064bf72a1ca41071cb29f6cac10a006a941b7900a8651046981d3f065e00072b41d38074d048059c1e326b00aa079d42b41c69068d41ac1b01d22077881d6a06d07cc4196107bd81d7a601df4))))) (cond (Nat.blt j 36) (cond (Nat.blt j 30) (cond (Nat.blt j 27) (cond (Nat.blt j 25) 0x1631078fc00a807aa8a076901a41df607ef44ddba41e361bb241dae72b1e5071b5aa8182863f079e85b41ec18e6076e01bb5231070a58f41de20739c1d6d5f243b66706fb4ffd7e0776d0054216041cf0073a01de56630c18a9caed65a04bb90cd8d5b073e418a001bdb42109041c3b00dba45041cf6001d71635063101d7e077c01fb71316e3078c1a902881ea4060886d43076a18e41e741677251bf0708d0998ecf8b2bb61681001d310a006adc1ec1f47adfd86dc1ae50c0074c01801ded07ed04b81fc1ab607a07c065f81e39101aa41ea065850f86d81f34ecafd7b043b2e560106b89fd40076e1d077a81fb112b065ec1e36067941e6207c076881d25064f84070071e4257a13306edc1c77079b89c83d46e5c881c2b001ec1e7d1e207536d00da861042980076d41db107488193b07bc81d7f681de707eb84a01978078cc19e6076ac02a5504107806abc1e7a32a07e221caeb76a0563e300feb75041a7706ea72979d2c1ca6e74b04b0a05fedca8709042832a3b5ec1534078f01c3706fcc1ca3ca6d72b04306408df9480ed41ce4069b80073e41d7656a6f6120079897fca941ce300193500a964304036a1881069b018ab62a0769dbf159dbcd0803f41e3f5fc072b01cae07380fe8186707092976d0a81421b70b040064c01da6076881a81e6c0701f32fc2c1db807dfc3e41969 (cond (Nat.blt j 26) 0x17621fc06ef03fc1e6506bd82e82f003729d41070fc0371c8c107288fcc1f3607a8c4b81a2207edc1e3b060f48901827181902c0700a8646041bb17e43ae066acfac4074bc1ab92f142057ca53c72b058b4eac1be43a30084213040442e4182300dc86104032a198107742306ae01eb9060dc2a81c701fe783641abc076f5ce87d01e01e7d0072101041ce7073a41e24070dc1981c7b3ec076c81fa606bb5595d955f16c01cf75e8067675062d16ed6f41a735be5bc001d660b507adc1d81e2307fa97341aba076edce07c81bb20f5078ec1c36065075b01f2e06bb02c02c81e7b126067e81faf078cc59018351fc07fc01e6f079ac1e6913106cd019b6ca4d73b041cb923d0ca4208056c44682998ec1c6c5353ab5366b03f706ac01d265b863153953753a53c0f553f631870b056a40298c4815aa001976075841d7f071077f82c12201ab5076d9ccc7b41c3107ac81e6a06cbc8e56b81fe513f12c07efc1cef3390678c1ae70ab0ad079d848419f507ea81e2e067a43b5fe81a01b2b7ee33f1fa079981bad0f0078d81f2106bcc1d676377f0638ca8e76b0419e0060ac32a1520194ca83a041dfd074821535cec15390718df9b27b6168106836e95db62a040065bcb076941a81df707ef84e02a41eab060a41f341eb6ea078c41e376ab1bc281daf72c6601e6079ec1c2a16e07c630081d60 0x4907bb01ee612477a104804a42884872a3adec10b307af50fc1d24feb7109059fc4b43950d96841aef075940073181ee9070d96856882c81ff70982108041ee207b983c01ef206806bd41df677322d072d50981f6106ccc1e3e071c41b3106200a864304186b077fc1e25075881bfc06fe01aba060a49e01d205ed00db71304b8c1a672e993ca82a041deb001dbb0ec06e06406bc41df276f22907cf41b2f0ad078e81c6d072c41eee601c31631079e8d064a81e26077f01d2b06fe41bf5375275060b17a81c27067fc629e067f41974061a032a14e01078ec1e29074fa14f5cac1074cc1ca10609003b615017ae0a63b854db62a040076d81a53070b18b01e750e77c1aec077b5da88901cac201925077dc2a01e35071a01ee906fd09c1794af01bf00609d9f01e21074999e81f385660673f7ca5e72b041859fc182000a521205ea81d385ed074b81d26bad642a0418e6002901e310e30656c1ae8077a5d988801c6407b94f070a18a01e71072a04064841df306fc09b17859dc1ea9381cf40734230c1d2c6a07a8077e4efd52a18a81073eda859bda919b80341c264216438418d8981e6f06b981de77641fe072982063fc1df106fa88ad0b41ae207b8c1bee26a3f70a2078bc1c62076f41dff5a7073001d71062301c25625079b836550e015700bf07b842801e2d07fd1706b901de5)) (cond (Nat.blt j 28) 0x41841ea80a1bc035cc941068a8b85ce019fd073e01b3c069892f01a7c7c196d1819b5140325950195ca83a050e9ad81ee57fc6666690ec6538041f28281a99a80079c419fc6c1da8065a432a10a0107de95a8af1ccc19f806ccc1cf3067b01f786c1a3d4b700dba67041db4099941f29069f9988bcd7f99900079b819f9601da50659819ae076fc032a1101068e959cae419eb730067a41f75612d01a74079fc2866067d41c301ad67107ddc1b30073c01b3406cd8c067b4ad4036e5941304a4d0ca421805ab59fd9f47ecfdb9a07b3f6da812e70ec64380725b5d2c1c64d72b05ee406a230ac6eda4a0400798c19ee075e81a3053d2af06785c9819bf07dace4aa069a81e750a0f019eb0709868d99c1c7807bc4036e19412ac0689c1b2b301ff26b55eb07db01b250739419e20edb628043f819390edb648042cc3901f75074d51c19f41c3706c9490a0f41efa07ac97c57c99a59a03a5946015f300fec94058d32579d2c10c64218057c80325940167d0fec658071bae9281001e380678d4c81d6f2a46fb067801b2100d7425041fe76aa6ba072e819b307cfee1f5cac10688d1f41a3d064b98a59b18a99ad7959e5cf98b8262c07bb18b58c18bc07be66c679677004075c400c19bd00ca965040066ec3d41ef706cb02d81e6307706d07db81afa077edde08c81cba071d90ac29402a588c1 (cond (Nat.blt j 29) 0x16b6739162002a82b41b7c4a606de81e28953a82b0436e54e014b72ff2c1dfa30cf5ca41a61068d41b7e47106df03b69960167c074d41ce9a6db84a05aaa9935cac14a2603298c6014744a673d0029828c1b73079f8286a060fd9e5ab06a41f6c1aa731332a62b71b051ac1ce4001f3672e00872050419eb2ef7fb001eb20a2068f41fccc0707e811ec2823201df30ba24032a1801077c00372a04107dc0afc1e828606b3068e019b006acd3d81fed00a8725041b7200a872705190b13200eda64041b6e66f2c1d28072f01a721ed7b507ec4e06af1a818e8f88fe01ef9066c51dcd7f536746b465730001eac07c079068dd1d41ffd00ca760041dec0b3a84c72b041b6707da81d01f6c0eca6580403b29881383b29da010a0ddaa81a2f06aa803b69981ca7d72b053ac1fe243bdca873904f841b651f966600db743041cfe072c81a681e3067cf276e9a810779c36756b73ed43d066991aa10adc6c146c33b001ef407bc9acdaa4ff46e40079fc1bc1b41a2a069076d95e43b6d8e0107ea01fa6069acba81976067e9d0694e5761067f002e98c812e707abc1aa40a0b41a250a1d9bc01b66071801d2006d818981db80a0f46f41ebf6a1b83d72b047683fb29a0100eca64046c47bd32f896cb83a041ee56b31b4066de5b2e1281077a470e9643805273c628001e76068841dad570067c81f7e 0x400e70ea0748c1f2c0a3cc9b41a81e3906b06edc1e652667ff7230a0dc1bbd4b076806eec185af1a811ddea818800e60e94e20a1a81bc1e3a121070069078e01a81ec1bb6079901a1606da01afe0a50a2df2a35cec107ce8e07ec81f6a6ee76526463e7b90ca621804306282552a0ec1764069f01f740a0cc1a01bb94ac06edd9f1d6b87a6791cc00e20e54be481b6406be828b307cdc1fb53247a307f8c1bb2079801e6e0a3a944686bc0ec95480657298e811499a9ae1ca8176806ecc1bb54a895db83a058075b20cadc2c16e1641b61158f5fb800bf301b3e76975c861c2c195d873a041b3663a06dd832990601067f01a624c6061f000b8069d82ec1b5a201b3a07eacbe9de539cce4da41812d1b078a9c06ea01e3640cbce287765a87d72b058064c81b6d0798432950201101cf232707d8ca6baa63b82b04f06acc1878079bfee1cca41002d9389cf98e81b7306db5db1dd81b31067d81a3c34ec81876002d43299460106ccd380cc81981ba1078f48ddea4273a52c07cf93a01ced001ebf0b30b006506e801e2e4ac954a82b0428b74be3261ccc1207885300d7625041ffe06e911dc5941ba221a8c1cf06324e06b22a53298e8177007ce81ce91eb4e4738634a5db64a043881dbc5361be7657b547a473001a690ab4a706dec1e290cd881fac3f307df8bb4d76c33c4c1ea62c2241efc))) (cond (Nat.blt j 33) (cond (Nat.blt j 31) 0x5ee1ad01f2206eb41bef0087101041e300cbf50ad1b4036e0581063b81ff4060d0294ee8ee0007b901ee2078c01db40d79d1c019bb064b53c1536dca81004ac1ff1060c4ede98ae06c1004984a5ecc292c52206cf01bf60dba658041ea30774419e807abc1eb10739c1e79160a87c72b0403721d810a706dac1ff207ec1eb01dca06c94d1c1ac421a8c1ba706dfc1bc021c84c1463fb82109041e7702e1cc8241732b80b041eb6076a00069801aa607706a06380006ee0182d72006807606be818bf07adbee1c8241003f41b81b620a4888be98edcac1a64b72b06532dce8106dedf0a1859dc18fa060a3e1cc8241019f59d81d3106dc41fe45b2078ad0d81934063e12bc1ead062c81d7f47b43b43c003dcf077079981e02a41be4079c83781d41d01aad06ea836550201001f250f50f206ac13b8287607b079984b41f01d41e640760a706f901ffb0ef07cdc28fe2782651428b306ab41a257290a1881be84bb06f9803b6a5016f96e60ed965805ac8182573696db84a051fc00f106ab01f330a3e89d09841fab07fc42872077079884a41e028c1fbf4fd201f73073c850c95428042b4eff27adda813b8feb720904007bf43a83b41bbc0a1b81cc1e3e1250741018c1f6f4f906d078f01b81bba079a039ddac1aa3c95d74b041a766a206efd2c83254c60106ef1eac189af41d2a0634ea07b (cond (Nat.blt j 32) 0x17a007fa5bb01a271247ef0a4ac1d683f41018bb07398cc91cc1be232b063a9ff41eaedba6429041c23073accb01f2106bf83b83ae996012250648d694006bfc590307db9fb1ba4485df41fe607594fc41daf06b801d610609029260a4a01fa6060e4bbce7776eb4a507aac3b02060881c3d3a35bc36f063f48901e7932301eec1a41e7a06398006bf45885e00365950100dc96705de41fe26e5068803f5b91fa01fee0065430041e266f9075d81d72075d01bbc079b37194ca41c9da76a041e7a3ea062c5fcc03299581da721090418f42e615bc55bc1b7252b07a896cc38c19ab077b81c344fb16e060b1fe5fb86f9eec1db07b5004e81af52c1f343310a3e1598ee1fe81ea50a09828240a0801d73075c41d6d6bf6be56e0f706fc41bf906180507cb019b23e7101ea10a1c819aa0daa8c8cc98ca9ebc1ae2762063e327ae9681004e098428f65647f84a66ee060b5f8dafd3e1ee46ec1e3d001965428426420001ef91360a0881d6f7bd85ca64a041eb47f5060ec1bf406fb01d6c07fec1fff0a3cd584607cbcb3e1dba6219042c01e7b075cc02dc40c1075bb236dda81078c41ee74293bc076ac2a50b41eeb4ac078941827004c4032e98c107ab41b750ec078a41fec073ac29330748cacc187d0a2bc1eeb07ba41ae607b8419a644283e079ddfc0182f064f886419e2075a419f0068 0x1078c01e2c066e41ab74fc001b3b07ae41eb57a64f67ea7620a4cc1a74066e13ec1ab665db42a047bc00a588d0a69c1eaf18296c07fc01d6d0c1b3606db41cad0a3a41c77078c402550c814a27ad77506ed01ff9064d81eb47a306a95f9c017c2c1c691243fa5a85a907abd7f437b55b007ff9ca41d7d075ec5067b0c9d194a061c52f42060e81c753bb0758d7d018723a7061cc193523c4a407ac41eb9069881fae33b005ed69c27b407ff41d7a067aca071a01d7c10c991909061c12f0fe56bc48c293f656b81eb8064d06b97cc1e2e1fe061b01df00b57f5005e8fe169c1ead5fb1222429a307aac025cc9410a59c1feb071981f69077981db2073b01cea0a6b028230edb7680419e8064c4c8c0295084106e8852fa06ee92e04081f22060d5fcdff5bb41e2a1fa061a01dec0b17f1005d968c1c6f3b5073fc18e77fcb9ca65a056f8eec00679819ea3418323b30018e707c9019e56e330ec8007ea85c81c3f0a2a8293647e07ed01beb064ac18f5073dc025504816ee6ef074b81d2c06ed81b293ef57d4ad06fb36e950a4100ba650059e473ae00cba6604182c6be00cba5604cd5f8880678d8e7aebddac1060b02c5406fa43b2506017f307690cc81ff5061e02f01879dba632904016906c843c41f2407ce4dd03b2d9601228066e8edccb8187d3b67fe7f007094006c881f7f167181827)) (cond (Nat.blt j 34) 0x41d7d34e0bf134141faa3c367407994e9c1e2f0aa5e6062bc20a191dc01e71079d50e028b611ff9894c0a49c1cab006e5006f91c07c801d740679c29bc07bb01f6212a060fc1f600a4992a01caa5705e85a5060d419ef06ef8197307ff54f09a889001b85e443607fe81c31070cc1c352ad4f4061b818604261c01b707fada381d7a281efe074c8b07e9cc0b00bc13100763110429bb0bc00ca644041875066d5784507fdc1c30070c8ea4186b0ca43180692e1ce81f8731090401b12029b6502a81ef8074b02dc187106ef02d81e3c066c4df81e68079b029b407b910bd8c9b5bd075b019bf07ce81e2666b0629a92e1ca81072856fd6c55f020a0e8182c121067981bb507cdc196a07fd11fd4cc98559c7ec01ac486075c836e9da0100ba723041f7d953a72b041ef30759c19ba075a41e310a2a01de52e71e2731060d17803f81eb96244ae061895a06e15bd536e0a811b85a623c57607fbd6901bb056b001f6d07f886a869cd07bc4296e4fb0658ddf429bb4b607b841ebf07b9c1ee30094325041a7707eed6f01b2706c95e81e84296b0a0ac28255ff1d6d56d82881ebc00ba645041b2e6294e6071e4187d5b74e952200b8645056df2a35d2c1b8421090419657eb0fc62ca6db74a048b47d0007eed2bc1ebe0dba7480529c1ee907adc1a7007aec1b3a06c89e9436e98e014f8081c24 (cond (Nat.blt j 35) 0x14b4067c8000ca85004cc01f770e794c863a041f7ec9da85a05dd16b41c6f53a4fb5f94b0067b8007f9428bf0a1dc1b0182e070e82241bad075881de80a5a10001fb70a2f81ac1db70770a3c1fc82876060b41ebd0a1e0c070e41db507f901c750985418043655060176f0768e576dce816e110282d32e9cc4241fb7310905288e0679cc9c01ee07cd45076cc1de10ec07e9c1ba6063f039c4cc1b74204e059419ae007b428b707007cd04e81c6c0a1bc1ab707cf80372dc415f90e5203d6572dce8100b7323041daf2fc1280608c1eb35f60065431041fb9132075801f7e52707189d99ae6e98c42410a0981dbd0c1dbb13207e8419a813fa64db3b04912c07ac81ca01c01e306eec18fb5275ac001f6a1e207ea079428af701da007698ca01a036e9d60107cac28661310718c1fb40a1f828263670709d3a429b4063e5c9028365aa525067e91dc197e56795da83a065769ce8106fbc1ebd00b7203057901eac066e4be44e019ad075c83f8261502010fe072ae98f6cac1006f81842dd50708c29e107c941d39079a438c20a181ed43f039cd841c2118007e806f41ff10600b607c901d380e21372140a78838c187d0768104429e007bc14e81be4079a019bd3aa5e943b07eb52181e326770ad062c850a19c1df65f1a54d72b04300da85004007fb86e910a6fdd0b307c841d350e0061e819ba 0x42a3306fcc1b3d070d09818876a3edec1060fc826263ca82a0418610a0d7b3f69a8106d907dc02340748028fd4e4069c4282993cb42a041dbda85db4b0441ac06fb402a194015fa07aac8f02a2e064a48e56bea0b6c6c106da41f32072f00232073ec29790a3e24f2dca8100b7213041e7f4bc0ad4e1072e4507cbccd12e8006fa88bded07b1ecc18b70a2f5b0a7cc29ae0a6881d6407890297a068dc28330a3941e6007dd81e30452f0032994810a0801faf1828f4073d52e83d6e990c6410a0dc1dbc06ea402590901066be4f190a8107ab01cb432fc6da74a041f29068892d0684007fb08a4297c541d3e0a0b4b4a763d078981a3f078a92f029a80a5d1eb418b17ae23f062c02802a2e076e81db800da85404283200da650041ca4072f94b0252d5ea53706ac41a615f762a008981fe90a6941e7d074ec282a0789d2e418ad076dc036a148133d07aa829781d28c1e24078881a2d07db01aa900db875041cff0a2c819fc6ff078c589c1ef35e00f92305e7001fe907f981bbe2232203c01d4c8410a7d01e3b075dc1d75075c40150c9c106fd80194c9c10a3b028aa0a90a307ccc1fa907357d062997995842973068d92cc1df5ba653290419b90a0f51f56887076c01c26341c78524622721b10b05cf81efd146ed2ac1fa516f94ca73a0698f6c6c100dca73045c819f3004dd6c419e6)))) (cond (Nat.blt j 42) (cond (Nat.blt j 39) (cond (Nat.blt j 37) 0x41f370f00a9fc18a20779c4a840e23f00bf0c1ef907caea36dd681070cc5e89d0a841cb50ea67807dd019f20029e807cd418a00779429e40ee0a9f43b69da013ed0bc0a1882fc2a620780a1b01f2600cb74604187f07c704982abe0bd0e400bdb72bedec100bd1af402f61a200bc85c002f45a600bcc9900072b14a002ee3e800bb72936cac100bb95e802eadca72190402e836d00ba01a7200ba49fc02e64f100b9c9bc00728418fe001ca01f3001c7f572001c7e063bc02e26ee001c7c0628002e00668000a288196600af9bac0071e032594a0100aedbb802ba227001c742ab001c730d96518040071c43259460100ad07e402b31ed001c6d061d002b10ca65080400a1c82614c201001c68061d002a900dca830402a70b000aa44f002a817900a9c032a194100a9489402a422a00a8d48402a2075001c3c00e9654040070e88f00070e403259481001c37272001c3500a96570400a19c1a300028667400a8bc02615001009cc032a4c81001c2e060c00070b402594c8100287800d74330400a1d802dd0d41001c2700965220400a1e899000a1e4cc400a0b819c0070880259448100287d5710028f600b74050400a0b001d440410036e99201126001bf90a0b08f88ed00eda86805f841d260a48df887e828eb06900b7645041ea3071ac1e3d0739c1ce5729541a041de266707aa81f3a (cond (Nat.blt j 38) 0x10a1f4b9548c1f750a8d8292807fbc28250768ccf8ad418819a0002aa252007aebf6e1ca410a1e40346d86a8287a1c29750c196c066ec222c073ac282607ad01df006dac19e9076b9ab81d2a071a41fa2076900076bc1cc297407ba41cb8071076b419e8077bc283d0a0948d46bc28eb06bc8aa402c6a01ef2141daa062bc2cd6f828b8062b82a780cb7218046cc287713c0accc286307bbc28a107ca4032dd581061c002d4c84107bcdb9039c2b2207d9c4b029b807c85c0a39c1ce622727707a9428e327806bb8a945a05c01ec1ff90779c5b801391c6902b306e307bc06c02a29064ac28740e663207590898312b4b01fd66b00db7220428e166f07ecc0146b86881eee0a89c1929630075888901a82a44dc2b2e6e10a1c818af0fd73f1e50a3f426690c1cb106c0019ff7a266b500667721810b047f000a7cc1f60062ac1df0081a03a01f3e077d06c002429ee0a7c81f3f0f80aa9c18aa077bc18ab0a80a7b04c8706bf87a828f80b20c1df962120036a1dc1072f41cb11b2002aa507cf418a90a61e80a3d81ec28028730a8f828bd67e17707dec1f35067e41d67c8da74a041c7700c6532041abb5f093c842a04292107e81ae800a79829ec078ec1f2d1a95ad070d81ded0a3c820750a2e59e8ca01f770abe819f53257d9ec1f71072801b380028f7077c97e81cb7072947e000a79829ea 0x41e660aaa4032e0d810a6f0282d4ff076d403250d01210079d01ffe1ec07683276a0e81c9db63a04a9b276e12810798c02d8c9c17236fc2e64204eb0bda84d72b0429b40a28cef81c3ca6db42a0400c1da90748829ae0addc1fb54bc0ad07907dfc19224a70a3852e8ff028b306de80083d400acb98181fb707e8c2b7d0a8d81b2306bb47b41daf0a9b828b100dba740428f607b901b6907fd25cedcac1a73b72b042b35074e029b92601aa26d0a78c29e1077a02d03d45d818e4069d49bcaa29ae1ce812a6078dc04c2b290a7cc7a4197e067b41f74064f429e70a78440be07394293f07f0a40b51a8078a82a2b22c13900ba643041cea0a5b81ce00829fe068e419ef6a56be07a3e7078dc1ffd0a0ccaec19bc0702bd0a2acb0ada41e6526e014b94c400ac98798193a0a6f81ab440207c0b223b06d068806941a350789c2aa0078ed6842a281ef56d57f4220acb94c819ed002b251e5064e429bd0a33c29ef07dc01cbf065e829e30639838c1cf912e0aab81e3a0a4ec28ac0b9342b3b0a68c1a36076914981afa06a8c6e01af30a89cd98c078b81e3807e981fb4652871b04a07ed41b66cb8ed7b0727ae9a81101f6706cd0207506598f84d980ecfba6a053c0bec1cae002a73071a41c6393a842a076e1086410729e4f194a812f706580c8000ee2e9071940073b820a7c01e2f065982aa9)) (cond (Nat.blt j 40) 0x1001884902928075841e2e077a029ed0aed81ff44fb076d019b109ce1ce549c4942a2d2b507ea01bb90018448c2927075802af7079ec2abe0779c29ec0aed41ff34fa077ad3cf1b6e12810a3f8df9a2af6e40ea4f807ef01a2706edc1bbf076b81b630a7b50d90e90ec07c1de51210a4941d3e0a7a82bb307fc53e02af54f6064f83a4ab81a202660a1841fb10a2fc1bae42b06df829ee37d0a3ac1f3511cd857350e5c6eb84a041b6337e01d0ff0a48c1d3c0720a7a14c41de30aec41fef4f607ed41d260e00779c2af30a7d146c50a3b419fe2640a0fc1faf0a2f41bac4290a7b028e907ccfae3f5ec173396ca84a05cc438727ae12810190fb0a3fc1d3806e076fc29e40aeb41feb4f207ec54b41de30a7c105c30a6b01cfe7c2a3c0abbd5bc282d079cc1ea30a1c41e250aad8d0a3dd3adcbc22ac076adcc00603e828fe074dc2aee079c82ab50a7bcc0a3d93a95b8283a0a0b01b41dbe0a78c2bac07fa93c41fb052c07788f5ae990ca410a6a81cfc1f90a7b003650d0100d9541041cfe0fc0e10a2c5ffc2f42a3a0a790010840410a2c8fb6106dc2c1071a81c7400b4325050902b2c95cb43a0429fc069bd4f6d0a816ba6f30ed5318042901e6b53a841a05ff8030d0ef0a3cc1d2c062076cc29b80ae841fbf4e607e941cf4073d83d05fc28f50ad9829e80a8c158c2865c83d72b042ae2 (cond (Nat.blt j 41) 0x41f2f13e06a9019f7067d42aa00788c02a18881dba72090428b3534643a72b042b4dd419f900cb6520432d94a015a60cb6518041a2f0669021ad001d81e34066a82af9075d41eb207ae02ae70fd073bc197b07ca01dfc52f065dc1a62065e0287207ad81ce706ad19461c2c1065fc2aa80a9803e44f83a590a0106ab819e395cba3a0419f30e9510806e5b5d2c10e9621806569086813ad0a4b41eadc96d72b041a293af0f43ae37e001b4286b13c0acfc29330ef0fd06aa42af407abd7d41e35263075a97850b81fa700ed871051d7b2bfa2c1070801b2106bfc38c1da7061d82a620619d6901ab4078c41e6f061e0006a12c0a4c01d6907f0a7d41df00aef81ffc52307f881d330ed0f2142a7d07ec81aa80828fa5210708c19696f40f4436068ac1efe001a44ac292f075a01f81def0a7d02bbd07fed4881fe1074c83c440a9f01aa707ebc1df167c0a9e02aff0a6b15fc283d07fc41ea306f80286b7e1081e4d89df08b1bdc1a3006db01be8001a02f41dfc6f20a9c41be7074b41b6b0a7adbd9906dc2c143e001984a0292c075941ec1dec0a7c42bba07fe13fc1fbe074bc4b829300f20ee0e90a9a42afc0a6a54e8a2028f657c0a0e81ea00a1a0287e078c850a7d41d828e40a3b10e42ec1c7d0728c29e10ad801b69074ac5e83ad2e1bc029a196db42a041a7f865b72b04325886016ab 0x43881e335660a0941901eef0689c2b610aac1351106ff029390a8e029610a0ec2b630ada41a740ad9c3b6e1a0107ff81beb0710819a5066981fa26bf5a0254fdfb16a51e04b400aa0ab06fe829370ad841f3d078c55901ffd07006fa81eed068942b3f0aab91481efb06ac87842bee0a4fc2b65081b2606ddc90a4ac2abe0aae8fe41ae90a19c2e04ac19fc4773fc002a42a81bf90a4d82b6007cf01e3056307ff01bc1be91a407fd81efa1e00afb41eec0a4f8512a4760c5d84ccfa81ae80aaf4292a0a8e4fa01fa006d068db6e10ca41001bb25bb52c107df419f80a8d829270aad8fd4fe02863001bab5a312c4f100290295c076901ee7067fc293507cdc2e81e2b53e0ace42aa82cc07bd41aac1bb0acec90a4e42c01bf40a4c41de10a8c0598d396ccf063e01ae30aae15e4407fdc292506f901a82a3407dec1a3137f77b081b713e33a706812b3e506ea800acf81e2806bff27ae1a8106c902c5680ed43002882841ef2076841ee406aa46e01ae00aad458c19fc07cd01e2853b0acd82aa5209068842b3e067e870ace029360ad0abcc4a41dbe0a8b4287e07b885cc1cf3066bc1a2e37c067c5de0577206f843078981afd06ba41b230b057f3b464cb72a04006db0ef903a2c6ed74a04494efcebc007d07bb86d01a3624007c07d0a4b41eed502b390a1fc1cee441d7c0acc41ebf0b2))) (cond (Nat.blt j 45) (cond (Nat.blt j 43) 0x4a902aec42b0f1002ec2f095f207bc829a0076ec3c42abf0a3d02b7207bd82af307be82f428b00c40732fe07e809e41e3c0a3801da31f22a50add82b78081e6406be86cc5942aa17240e8069bc297a3787fc002ec1c82b77201ef10a5fc1aa207d942a78076e81ff72fd0bc07dfc9e01e3b5740f0066e82b7107bd428af00ba7030402a1c0c10b0bc2aec0aa9831710699429771a706799ebcec429a3068a01e81b343f7078f40078a81cf50a99c2936002dc2aa2101eed0a5ec1db60adb41ef10acd01f7b07bbc29ad07d8402e5ccc10afb42a71078b02a7307fc81b4be02dc9cc1e3656f00ba733041def5eb0a2dcebcef04a800b406b0a59031a30ae98297a13616406bc02b3b07bd98f01e7c2aa076c58a11d52f59b003f61d4112b077bc1f350aaa81c6806d9c18af062f97b17881e7907adc18e0002c82c560a5881f220690adb07076c419b30ada02b6607bd039c1ef20a2b81f640a5981ab9068b02ab5078e02f47a1856b64282a3839460748ee175d2c1069f41d280cb8528041aac0cf84f8820ab8db8c1aee068fc384ee01d67003902a3a06607bc41ab60a58d68ddb9dfc59c1bee5ac066f0a3c19fe06dec00ae0a4f81cff07d801e345670ad901ef00a5882e42aff1350a2a81eee12e47a7ee0759de94ee01b2f181a6a13706ca41aec078c82ae13c19fd002b4293d076b01f3f (cond (Nat.blt j 44) 0x116d95c843a0657290e81c84db2b0690f6cac10709c1aa117c0180f706fe85f01e7d0aa882c695e35b00aeac28710aeb48f45a9e843070e06de5b69d281241b710a6d1cf00583d4036a18010aa8c2ba807de859c1e7a0a9fc2c665e05ad16322100da8710488cf381c38060cc1dac0a6f4217906db81bf8079dd0cd0c4c0029b006a9325b612c106dc81bbd223c64db2b05088040f0ef079d42a7a0b1856ed6a02af20aaf02b220aeac2ba90aee42bb51b52e10a6a41f250a6ccaaccc41dee0a1a458856e50a6b65729d281076c5684182e1ae00dc871047cc28630a5bc283b1c1c2e070c82a7c0ed84380429201f91c00eb301e710a9d82c3d5b75a40ae9c2ba50aec4af41f210a6bc1ab2067a82bb52a70a194cb42aee0aae05c46dc1b660a6d41e6f242a7a429075c08af1b6dd2811f00a1801c2b00fba75041c2e1f606fb90a71bb612810c02dc80410a3ec0a84db2b041a71843db2b0400e3102b7d0aea4ad41ef90a69c1de23250b0e45ec2af60a594296196db74a0459c1be50a2e81cff068c419ef0020adc400e00770adf0d07bd81fa40a2d029a40e10dba628046076f81907101e310a9b820abc8906be480a4f52c8297d06f881cf63b716407d07b002f42f8b07e883078c02a6d07bd029a2076f43cc1ef60a6d002e5c8c10aff828e1076901d0bfc7cc1e6506bec6d05982aa2 0x10a78c29bf0a6ec7b01a6022f5f0ba6f74b0429fa070fdcc87841bb707b004ec1f02ae606d1fd0a8841e3a072b029eb101ee10b2b589d7d02b260adb82aea4c6f888c2a253860a7e41b22068e879420a2c418a70723aa479004e81ec7901e391ad7e42220aba42bee0a2d01fe00afc0a801c81c3d1bf086a499cfe81a01d9cd01c7f5ff070991e01dc4801cc7811e81c3f001c7a77f06406ed0007900db7240428ef271004d8e1fe1b90ab941ebc0ab842ca86225ef0681f80a7f01e350afa828b00ada5e901ee00ac841e782429f4286f0506e070e54b04071ac1c7794da72a072769d2817b8001d1cbd40a2cc2aa6004c81cc1eb80aaf42ca45fe5eb07af028a8061fb276dd281077d83250c2017b40aa8c293e94db72a041cae525070c8006e12e5e10c28a4001b9181c8c1bf90a2b428250aa80006d12c1ee0a7c81e2b0af8028a617f7c688186c1ececafb7b043d4e071b11ae57190e811a4460453001a44a41a9b1eb0a7bc1e28071e829b907abc2ab40b1ed7d57882bbd07ebc7bc29e30a1f45e419be07fe42ab80acf371c8424100c732504032dcd810aadc28340a281dd02c7c1be0abc42af30b0b6996dcac1fba6539069976cec10ed23d061bc1c260a9dbb6c842411a707990c00a864706a1b5d2c1864a72b04286d00a8423041bea178241c3f070cc69325b6d2c196ca74a0429ba)) (cond (Nat.blt j 46) 0x460621c2b260a0942cf7264005410204aa428bc072a43b6546017e7062dc28fb07dd41ce60a6e4acaa0f6cac10020630a3f400c2b790040acf00106801ebc0030ac900082cb70037828b9003741fba00327d0150aec4051a1790aeb1d709f81ef30a29c80a8dc1e7f0acd040a6b4d081eb5382b70301ebb7e006d0190a2d002a1cd4107cfc29bb23407e8c05da07bc002cc80c10828b107cf41fa123200f0b44980c2a32142ba75c6b89d4286424746c078078f42590c20107d8404c2c8f485c8d07bb028a00b2956c25532cec1624062c42b680a2fc28eb0adc82901f3f1ea0a69403d10b017034b502cb90acec7cc8808e01b7707ce028ac07ab02b67082a2e623062c018c28be0a6902b7107cf800af40b0b0287fc1f370a2ac2ba24d21a92700a0fd6b49d041f908df01cdd942835070ec1f2742f76906e005b8e0af3c907aa82b650a3a02af30a0e01c711f35ac1f406fa41e42b4283426a0728ea1f6cac10a68429251c1f27065e80345b02b4707aa02b630abc500a0d81c6f1f10a6a02b7f3c28ec0064323041f31761065e01f6f0c963180658f6cac196db73a04297c731b20b0401029f600507fac0142946dc0102901cb400307e900082bf5002160078fc00a00a88c1d7407dd4cc4013e06fec28fe7e5078fc1e3d078cc2a22334001f44f41f82b700aba01ee30b2bd8a57d81bc3 (cond (Nat.blt j 47) 0x480a807907ef42a33a72db1b042078d41b3606ce02b377e70a1a11a0192a2f70ac944982b790a9b14e02bf932153b003201c5811212a082901dc9c52a429337e37bf072d42b240a9acc840089c80144a020a91e70660a59c1ae67bd06eb82aa50b28c8f46c4014406e0654c28c9b09bc1cfb070902d018700030adc00082d270120a40c20720777e0073e000ca0748c00c1a505c008781e06088014d0670a010e1200630600ed952804186c2bc2b607d9a54f2cac1062f029270a5f429f90a9ec1d5ecc1d01c01fe107e8c19ea002261002072f80081e83c800980a4bc00f81b80f90790600752aa66b0a9d9eb898428fe081cbb0a2881d3706fd81862006dc3dc3e067c1e182a966a0a9d5eb499018b6063a48f018650f606f07cfc1c3206e0a5dc29f307df41fbb0679000c3dc036dd1810034c1ef60020b3c8006d081cd64d40f307c0a798296a07b33b07da82b3d0610a1f02a70072d5ea08dc1941f78066fc1fb606c06906b001b02d2126e30207e8440a79401b00f154980988acc18e2079e4cd9eba6a04034c581bc6b81ac8f81ef00789c988896ca83a042b720acb0282b0ca863805da88f82c6a2692b423d2af0a4881cef201e3d7ee953db2b041cf0073b01b3d2b87a87caed0a418eb0b3bba7f69a810ab943981ab10ace657b5d2810a8ac29f70aee13dd3eaa0b5c6c10051a70e8 0x100309119fe800d62a2003207060d80082c3300306c0aa9400c18538800d628196a0023c2a01b6c0030adb000cae400c287b0030a40a4f000da328002659ec0068341896242d831350aea02a7b0b0a159d5a8cc000d806fdc00c2c82a3f0037c2a6a003781fe70050adf40102bf4004389bc0102b2c00406f0a4f80141b4a0f40042590f20030aa206cc008a07dc0014298731607318b607aca694))))))

theorem ok : empty (outer blk 48 700 49 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 48 700 49 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1144 : CC8.value h 1144 = h 4 7 8 := CC8.value_turn h 4 7 8
    have v1146 : CC8.value h 1146 = h 4 7 10 := CC8.value_turn h 4 7 10
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v2219 : CC8.value h 2219 = h 8 10 11 := CC8.value_turn h 8 10 11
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
        exists_eq_left, v291, v3021]
      cases h 1 2 3 <;> cases h 11 12 13 <;> decide
    · revert c3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert c4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219, v1146]
      cases h 8 10 11 <;> cases h 4 7 10 <;> decide
    · revert c5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v2219]
      cases h 8 10 11 <;> decide
    · revert c6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v1144]
      cases h 4 7 8 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v3567]
      cases h 13 14 15 <;> decide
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


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_case2Proof
