import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/- Combined proof assembled from the merged child components. Credits to the original authors. -/


/-! Split the case by a decision list of fixed values: part i assumes that the first i - 1 listed
conditions fail and the i-th holds; the last part assumes that all of them fail. -/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1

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
  h 7 8 10 = true →
  h 2 4 7 = true →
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
  h 7 8 10 = true →
  ¬ (h 2 4 7 = true) →
  h 3 4 7 = true →
  cupCap6 h

/-- Part 3 of the decision list. -/
def H3 : Prop :=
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
  h 7 8 10 = true →
  ¬ (h 2 4 7 = true) →
  ¬ (h 3 4 7 = true) →
  cupCap6 h

theorem main :
    H1 → H2 → H3 → OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro p1 p2 p3 g
  dsimp only
  intro hp h67 h78 hl hr d1 d2 d3 d4 d5 d6
  by_cases c0 : g 2 4 7 = true
  · exact p1 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0
  by_cases c1 : g 3 4 7 = true
  · exact p2 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1
  exact p3 g hp h67 h78 hl hr d1 d2 d3 d4 d5 d6 c0 c1

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1


namespace OMACombCase1


-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (1908 original clauses, 346
learned clauses, 11976 unit-propagation hints, max 85 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `cupCap6`. Uses pure
zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`, zero `sorry`,
standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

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

private def initClauses : List (List Lit) := [[P I J K], [P J K L], [P A B D,P B D E,P D E F], [P O Q R,P Q R S,P R S T], [P F G I,P L M O], [N F G I], [P B D E], [P O Q R], [N D J K,N I K M], [N D J K], [P J K M], [P D F J]]

private def sp0 : List (OrigSpec) := [
  .m2T A B D E, .m3T A B D E, .m2F A B D F, .m3F A B D F, .m1F A B D G, .m3F A B D G, .m1F A B D I, .m2F A B E F,
  .m1F A B E G, .m1T A B E G, .m3F A B E G, .m3T A B E G, .m2T A B E I, .m3T A B F G, .m3T A B G I, .m1F A B G J,
  .m1F A D E F, .m2F A D E F, .m3F A D E F, .m3F A D E J, .m1T A D F G, .m3F A D F K, .m3F A D F Q, .m1F A D G J,
  .m3F A D G J, .m1F A D I J, .m1T A D J L, .m3F A F J K, .m3F A F K Q, .m3T A G I L, .m3F A K L M, .m1T B D E F
]
private def sp1 : List (OrigSpec) := [
  .m3T B D E F, .m1T B D E G, .m2T B D E G, .m3T B D E G, .m3T B D E I, .m3T B D E J, .m3T B D F G, .m2T B D F J,
  .m3T B D F J, .m2F B D F K, .m3F B D F K, .m1T B D F Q, .m1F B D G J, .m2T B D G J, .m3F B D G J, .m3T B D G J,
  .m3F B D G K, .m1F B D I J, .m1F B D I M, .m3F B D J K, .m3T B D J L, .m2T B D J M, .m3T B D J M, .m1T B E F J,
  .m3F B E F J, .m3T B E F J, .m1T B E G I, .m2F B E G I, .m3F B E G I, .m1T B E G J, .m2F B E G J, .m2T B E G J
]
private def sp2 : List (OrigSpec) := [
  .m3T B E G J, .m1F B E I J, .m1T B E J L, .m1T B E J M, .m2F B F G I, .m1F B F I J, .m3F B F J K, .m1F B G I J,
  .m3T B G I L, .m3T B G I O, .m1T B G J L, .m3T B G J L, .m1T B G J M, .m3T B G J M, .m1T D E F I, .m1T D E F J,
  .m2F D E F J, .m3F D E F J, .m2F D E F K, .m3F D E F K, .m2F D E F M, .m3F D E F M, .m1F D E F Q, .m2F D E F Q,
  .m2T D E G I, .m1F D E G J, .m2T D E G J, .m3F D E G J, .m3T D E G K, .m1F D E G L, .m1F D E I J, .m1F D E I K
]
private def sp3 : List (OrigSpec) := [
  .m2T D E I L, .m1F D E I M, .m2F D E I M, .m1F D E J K, .m2F D E J M, .m1F D F G J, .m2T D F G J, .m1F D F I J,
  .m2T D F J K, .m3T D F J K, .m1T D F J L, .m2T D F J L, .m3T D F J L, .m2T D F J M, .m3T D F J M, .m3T D F J Q,
  .m1T D F K L, .m1T D F K M, .m2T D F K O, .m1F D F K Q, .m3F D F K Q, .m3F D F K R, .m3T D F K R, .m3F D F M Q,
  .m2F D F Q R, .m3F D F Q R, .m2F D F R S, .m3F D F R S, .m1F D G I J, .m3F D G I J, .m2T D G I L, .m2T D G J K
]
private def sp4 : List (OrigSpec) := [
  .m3T D G J L, .m3T D G L R, .m2T D I J K, .m2T D I J L, .m2F D J K Q, .m3F D J K Q, .m3F D J K R, .m3F D K M O,
  .m1T E F G L, .m2T E F G L, .m2T E F G O, .m2T E F G R, .m2T E F I L, .m3F E F J K, .m1T E F J L, .m2T E F J L,
  .m1T E F J M, .m2T E F J M, .m1T E F J O, .m1T E F J R, .m2T E F K L, .m1T E F K M, .m2F E F K Q, .m3F E F K Q,
  .m3F E F K R, .m2T E F M O, .m2T E F M Q, .m3F E F M R, .m2T E F Q R, .m3F E F Q R, .m1F E G I J, .m3F E G I J
]
private def sp5 : List (OrigSpec) := [
  .m1T E G I L, .m2T E G I L, .m3T E G I L, .m1T E G I M, .m2T E G I O, .m3T E G I O, .m2F E G J K, .m3F E G J K,
  .m1F E G J L, .m1T E G J L, .m2T E G J L, .m3T E G J L, .m1T E G J M, .m3T E G J M, .m2T E G J O, .m3T E G K L,
  .m3T E G K M, .m1F E G L M, .m3T E G L O, .m1F E I J L, .m3T E I K L, .m1T E I K M, .m3T E I K M, .m1F E I L M,
  .m3F E I L M, .m3T E I L M, .m1F E I L O, .m2T E I L O, .m3F E I L O, .m3T E I L O, .m3T E I M O, .m2F E J K Q
]
private def sp6 : List (OrigSpec) := [
  .m3F E J K Q, .m2T E J M Q, .m3F E K L M, .m3F E K M O, .m3T E L M O, .m3T E O Q R, .m1F F G I J, .m3F F G I J,
  .m1F F G I K, .m3F F G I K, .m1F F G I L, .m3F F G I L, .m1F F G I M, .m2F F G I M, .m3F F G I M, .m1F F G I O,
  .m1F F G J K, .m1F F G J Q, .m1T F G K M, .m1F F G K Q, .m1F F G L M, .m1F F I J K, .m2T F I J K, .m1F F I J L,
  .m2T F I J L, .m1F F I J M, .m1F F I J O, .m1F F I J Q, .m2F F I L M, .m2T F I L M, .m1F F I M Q, .m2T F J K M
]
private def sp7 : List (OrigSpec) := [
  .m2F F J K O, .m1F F J K Q, .m2F F J K Q, .m2F F J K R, .m3F F J K R, .m2F F J K S, .m2F F J K T, .m3F F J K T,
  .m2F F J L M, .m3F F J L M, .m2F F J M O, .m3F F J M O, .m2F F J M Q, .m3F F J M Q, .m1F F J O Q, .m2F F J Q R,
  .m3F F J Q R, .m1F F K L M, .m3F F K L M, .m3F F K L O, .m2F F K L Q, .m3F F K L Q, .m2F F K L R, .m2F F K L S,
  .m1F F K M O, .m2F F K M O, .m3F F K M O, .m1F F K M Q, .m2F F K M Q, .m3F F K M Q, .m2F F K M R, .m3F F K M R
]
private def sp8 : List (OrigSpec) := [
  .m3F F K M S, .m1F F K O Q, .m2F F K O Q, .m3F F K O Q, .m1T F K Q R, .m2F F K Q R, .m3F F K Q R, .m2F F K Q S,
  .m3F F K Q S, .m3F F K R S, .m2F F M O Q, .m3F F M O Q, .m3T F M O R, .m2T F M Q R, .m3T F M Q R, .m2F F Q R S,
  .m3F F Q R S, .m2F F R S T, .m2T F R S T, .m3F F R S T, .m1F G I J K, .m2T G I J K, .m3T G I J K, .m1F G I J L,
  .m2T G I J L, .m1F G I J M, .m1F G I J O, .m3T G I K L, .m3T G I K M, .m1F G I L M, .m2T G I L M, .m3F G I L M
]
private def sp9 : List (OrigSpec) := [
  .m2T G I L O, .m3T G I L O, .m3T G I M O, .m2T G J K L, .m3T G J K L, .m1T G J K M, .m3T G J K M, .m3F G J K O,
  .m2F G J K Q, .m3F G J K Q, .m1F G J L M, .m1T G J M O, .m2F G J M Q, .m3F G J M Q, .m2F G J M R, .m3F G J M R,
  .m3F G K L M, .m3F G K M Q, .m1T G L M O, .m3T G L M O, .m3T G L M Q, .m3T G L O Q, .m3F G M Q R, .m3T G O Q R,
  .m2T I J K L, .m3T I J K L, .m2T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m1T I J K Q, .m3T I J K Q
]
private def sp10 : List (OrigSpec) := [
  .m1T I J K R, .m3T I J K R, .m1T I J L O, .m1T I J M O, .m2T I J M O, .m3T I J M O, .m2T I J M Q, .m3T I J M Q,
  .m1T I J Q R, .m2F I K L M, .m2F I K M R, .m3F I K O R, .m1F I L M O, .m1T I L M O, .m2T I L M O, .m3T I L M O,
  .m1T I L M Q, .m3T I L M Q, .m1T I L M R, .m2F I L M R, .m2T I L M R, .m3F I L M R, .m3T I L M R, .m2T I L O R,
  .m3T I L O R, .m2T I L Q R, .m3T I L Q R, .m1T I M O Q, .m2F I M O Q, .m1T I M O R, .m2F I M O R, .m2T I M O R
]
private def sp11 : List (OrigSpec) := [
  .m3T I M O R, .m1T I M Q R, .m2T I M Q R, .m3T I M Q R, .m1T I O Q R, .m3T I O Q R, .m3T J K L R, .m1T J K M O,
  .m1T J K M Q, .m3T J K M Q, .m3F J K O Q, .m2F J K Q R, .m3F J K Q R, .m2F J K Q T, .m3F J K Q T, .m3F J K R S,
  .m1T J L M Q, .m2F J L M Q, .m2F J L M R, .m3F J L M R, .m1F J L Q S, .m2F J L R S, .m2F J M O Q, .m3F J M O Q,
  .m2F J M O R, .m3F J M O R, .m1F J M Q R, .m3F J M Q R, .m1F J M Q S, .m2F J M R S, .m3T J O Q R, .m2F K L O S
]
private def sp12 : List (OrigSpec) := [
  .m2F K M O Q, .m2F K M O R, .m2F K M O S, .m2F K M Q R, .m2F K M Q S, .m2F K M R S, .m2F K M R T, .m2F K M S T,
  .m2T K O Q R, .m3T K O Q R, .m2F K O R S, .m2F K Q R S, .m2T K Q R S, .m2F K Q S T, .m1T L M O Q, .m1F L M O R,
  .m1T L M O R, .m2T L M O R, .m3T L M O R, .m3T L M O S, .m1T L M Q R, .m2F L M Q R, .m3F L M Q R, .m3T L M Q R,
  .m2T L M R S, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m1F M O R S
]
private def sp13 : List (OrigSpec) := [
  .m3F M O R S, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m2T M Q R T, .m2T M Q S T, .m3T M Q S T, .m3F M R S T,
  .m2T O Q R S, .m3T O Q R S, .m3T O Q R T, .m2T O Q S T, .m2F O R S T, .m3F O R S T, .m3T O R S T, .m2F Q R S T,
  .m3F Q R S T, .m3T Q R S T, .k5 A B D E G, .k5 A B D E I, .k5 A B D E J, .k5 A B D E K, .k5 A B D E L, .k5 A B D E O,
  .k5 A B D F J, .k5 A B D G I, .k5 A B D G L, .k5 A B D G M, .k5 A B D I L, .k5 A B D J L, .k5 A B D J M, .k5 A B D K L
]
private def sp14 : List (OrigSpec) := [
  .k5 A B E F G, .k5 A B E G I, .k5 A B E G J, .k5 A B E I L, .k5 A B E I O, .k5 A B E J L, .k5 A B E K M, .k5 A B E L O,
  .k5 A B G I L, .k5 A B G I M, .k5 A B G I O, .k5 A B G J L, .k5 A B G K L, .k5 A B G L O, .k5 A B I L O, .k5 A D E F G,
  .k5 A D E G L, .k5 A D E I L, .k5 A D E J L, .k5 A D F J K, .k5 A D F J L, .k5 A D F J M, .k5 A D F K Q, .k5 A D G I L,
  .k5 A D G K L, .k5 A D G L M, .k5 A D G L O, .k5 A D I L O, .k5 A D I M O, .k5 A D I O R, .k5 A D L M O, .k5 A E F K M
]
private def sp15 : List (OrigSpec) := [
  .k5 A E G I L, .k5 A E G I O, .k5 A E G J L, .k5 A E G J M, .k5 A E G M O, .k5 A E I K L, .k5 A E I L O, .k5 A E I M O,
  .k5 A E I O R, .k5 A E I R S, .k5 A E J M O, .k5 A G I L O, .k5 A G J K L, .k5 A G J L O, .k5 A G L M O, .k5 A I J K L,
  .k5 B D E F G, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F Q, .k5 B D E G I, .k5 B D E G J, .k5 B D E G L,
  .k5 B D E G M, .k5 B D E G O, .k5 B D E G R, .k5 B D E I L, .k5 B D E I M, .k5 B D E I O, .k5 B D E J L, .k5 B D E J M
]
private def sp16 : List (OrigSpec) := [
  .k5 B D E J O, .k5 B D E K L, .k5 B D E K M, .k5 B D E L O, .k5 B D E M O, .k5 B D E M Q, .k5 B D E Q R, .k5 B D F G L,
  .k5 B D F I L, .k5 B D F I M, .k5 B D F J K, .k5 B D F J L, .k5 B D F J M, .k5 B D F J O, .k5 B D F J Q, .k5 B D F J R,
  .k5 B D F K L, .k5 B D F K M, .k5 B D F K O, .k5 B D F K Q, .k5 B D F K R, .k5 B D F L O, .k5 B D F L Q, .k5 B D G I L,
  .k5 B D G I M, .k5 B D G I O, .k5 B D G J K, .k5 B D G J L, .k5 B D G J M, .k5 B D G K L, .k5 B D G K M, .k5 B D G L O
]
private def sp17 : List (OrigSpec) := [
  .k5 B D G M O, .k5 B D G O R, .k5 B D G R S, .k5 B D I L O, .k5 B D I M O, .k5 B D I M R, .k5 B D I O R, .k5 B D L M O,
  .k5 B D L O R, .k5 B E G I J, .k5 B E G I K, .k5 B E G I L, .k5 B E G I M, .k5 B E G I O, .k5 B E G J K, .k5 B E G J L,
  .k5 B E G J M, .k5 B E G K L, .k5 B E G K M, .k5 B E G L O, .k5 B E I L O, .k5 B E I L S, .k5 B E I M O, .k5 B E I O R,
  .k5 B E J K L, .k5 B E J L O, .k5 B E J M O, .k5 B E J M Q, .k5 B E J M R, .k5 B E J O R, .k5 B E L M O, .k5 B E M O R
]
private def sp18 : List (OrigSpec) := [
  .k5 B E M O S, .k5 B F G M O, .k5 B F I L M, .k5 B F I M O, .k5 B F I O R, .k5 B F J L O, .k5 B G I J K, .k5 B G I K L,
  .k5 B G I L M, .k5 B G I L O, .k5 B G I L R, .k5 B G I M O, .k5 B G I M R, .k5 B G I O R, .k5 B G I Q R, .k5 B G J K L,
  .k5 B G J K Q, .k5 B G J K R, .k5 B G J L O, .k5 B G J M O, .k5 B G J M Q, .k5 B G J M R, .k5 B G J O R, .k5 B G L M O,
  .k5 B G L O Q, .k5 B G L O R, .k5 B G L O S, .k5 B G L Q R, .k5 B G L R S, .k5 B G M O R, .k5 B G O R S, .k5 B I J K L
]
private def sp19 : List (OrigSpec) := [
  .k5 B I J K Q, .k5 B I L O R, .k5 B I M O R, .k5 B J L Q S, .k5 B J M O R, .k5 B L M O S, .k5 D E G I L, .k5 D F G K L,
  .k5 D F G L O, .k5 D F I L O, .k5 D F I M O, .k5 D F I M R, .k5 D F I O R, .k5 D F J K L, .k5 D F J L O, .k5 D F J M O,
  .k5 D F J M Q, .k5 D F J Q R, .k5 D F K M O, .k5 D F K Q R, .k5 D F L M O, .k5 D F M Q R, .k5 D G I L O, .k5 D G I M O,
  .k5 D G I O R, .k5 D G J K L, .k5 D G J K Q, .k5 D G J L O, .k5 D G J M O, .k5 D G J M Q, .k5 D G L M O, .k5 D G L O R
]
private def sp20 : List (OrigSpec) := [
  .k5 D I J K L, .k5 D I J K Q, .k5 D I L M O, .k5 D I L O R, .k5 D I M O S, .k5 E F L M O, .k5 E F M O R, .k5 E F M Q R,
  .k5 E F O Q R, .k5 E F R S T, .k5 E G I J K, .k5 E G I K L, .k5 E G I L O, .k5 E G I L R, .k5 E G I L S, .k5 E G I M O,
  .k5 E G I M R, .k5 E G I O R, .k5 E G I O S, .k5 E G I Q R, .k5 E G I Q S, .k5 E G I R S, .k5 E G J K L, .k5 E G J K Q,
  .k5 E G J L M, .k5 E G J L O, .k5 E G J L Q, .k5 E G J M O, .k5 E G J M Q, .k5 E G J M R, .k5 E G J O R, .k5 E G L M O
]
private def sp21 : List (OrigSpec) := [
  .k5 E G L O R, .k5 E G L R S, .k5 E G M O R, .k5 E G M Q R, .k5 E G O Q R, .k5 E I J K L, .k5 E I J K Q, .k5 E I J K R,
  .k5 E I J Q R, .k5 E I J R S, .k5 E I K O S, .k5 E I L M O, .k5 E I L M R, .k5 E I L O R, .k5 E I L O S, .k5 E I M O R,
  .k5 E I M O S, .k5 E I M Q R, .k5 E I M Q S, .k5 E I M R S, .k5 E I O Q R, .k5 E I Q R S, .k5 E J K O R, .k5 E J L M O,
  .k5 E J L O R, .k5 E J M O R, .k5 E J M Q R, .k5 E L M O R, .k5 E L M O S, .k5 E L M Q R, .k5 E L M Q S, .k5 E L M R S
]
private def sp22 : List (OrigSpec) := [
  .k5 E L O Q R, .k5 E L O R S, .k5 E L O S T, .k5 E L Q R S, .k5 E L R S T, .k5 E O Q R S, .k5 E O Q R T, .k5 E O R S T,
  .k5 F I J K L, .k5 F I J K Q, .k5 F I J K R, .k5 F I L M O, .k5 F K O Q R, .k5 F K R S T, .k5 F O Q R S, .k5 G I J K L,
  .k5 G I J K Q, .k5 G I J K R, .k5 G I J R S, .k5 G I L M O, .k5 G I L M Q, .k5 G I L M R, .k5 G I L O R, .k5 G I L O S,
  .k5 G I L O T, .k5 G I L Q R, .k5 G I L Q S, .k5 G I L R S, .k5 G I M O R, .k5 G I M Q R, .k5 G I M Q S, .k5 G I O Q R
]
private def sp23 : List (OrigSpec) := [
  .k5 G J K L M, .k5 G J K L O, .k5 G J K L Q, .k5 G J K M O, .k5 G J K M Q, .k5 G J K O S, .k5 G J K Q R, .k5 G J K Q S,
  .k5 G J K Q T, .k5 G J K R S, .k5 G J K S T, .k5 G J L M O, .k5 G J L M Q, .k5 G J L O R, .k5 G J L Q S, .k5 G J M O S,
  .k5 G J M Q R, .k5 G J M R S, .k5 G J O Q R, .k5 G L M O R, .k5 G L M O S, .k5 G L M O T, .k5 G L M Q R, .k5 G L M Q S,
  .k5 G L M R S, .k5 G L M S T, .k5 G L O Q R, .k5 G L O R S, .k5 G L O R T, .k5 G L O S T, .k5 G M O Q R, .k5 G O Q R S
]
private def sp24 : List (OrigSpec) := [
  .k5 G O Q R T, .k5 G O R S T, .k5 I J K L M, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L S, .k5 I J K M O, .k5 I J K M Q,
  .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S,
  .k5 I J K Q T, .k5 I J K R S, .k5 I J K S T, .k5 I J L M O, .k5 I J L M Q, .k5 I J L M R, .k5 I J L O R, .k5 I J L O S,
  .k5 I J L Q R, .k5 I J M O R, .k5 I J M O S, .k5 I J M O T, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M R S, .k5 I J O Q R
]
private def sp25 : List (OrigSpec) := [
  .k5 I J O R S, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T, .k5 I J R S T, .k5 I K Q R S, .k5 I K Q S T,
  .k5 I K R S T, .k5 I L M O Q, .k5 I L M O R, .k5 I L M O S, .k5 I L M O T, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M R S,
  .k5 I L M R T, .k5 I L M S T, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T,
  .k5 I L Q S T, .k5 I L R S T, .k5 I M O Q R, .k5 I M O S T, .k5 I M Q R S, .k5 I M Q S T, .k5 I M R S T, .k5 I O Q R S
]
private def sp26 : List (OrigSpec) := [
  .k5 I O Q R T, .k5 I O R S T, .k5 J K Q R S, .k5 J M O Q R, .k5 J M O R S, .k5 J O Q R S, .k5 J O Q R T, .k5 K O Q R S,
  .k5 K Q R S T, .k5 L M O Q R, .k5 L M O R S, .k5 L M O R T, .k5 L M O S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T,
  .k5 L M R S T, .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 M O Q R S, .k5 M O R S T, .k5 M Q R S T,
  .k5 O Q R S T, .k6 A B D F G I, .k6 A B D F K M, .k6 A B D F K O, .k6 A B D F K Q, .k6 A B D F K R, .k6 A B D F K S, .k6 A B D F K T
]
private def sp27 : List (OrigSpec) := [
  .k6 A B D F L Q, .k6 A B D F L R, .k6 A B D F L S, .k6 A B D F M R, .k6 A B D F O Q, .k6 A B D F Q R, .k6 A B D F Q S, .k6 A B D F Q T,
  .k6 A B D F R S, .k6 A B D F R T, .k6 A B D F S T, .k6 A B D G I J, .k6 A B D G J K, .k6 A B D G K Q, .k6 A B D J K Q, .k6 A B D J K R,
  .k6 A B D J K S, .k6 A B D J K T, .k6 A B D J L M, .k6 A B D K M O, .k6 A B D K O Q, .k6 A B D K Q R, .k6 A B D K Q T, .k6 A B D K R S,
  .k6 A B D K S T, .k6 A B D Q R S, .k6 A B D Q S T, .k6 A B D R S T, .k6 A B E F K S, .k6 A B E F K T, .k6 A B E J K Q, .k6 A B F G I J
]
private def sp28 : List (OrigSpec) := [
  .k6 A B F K M O, .k6 A B F K Q R, .k6 A B F K R T, .k6 A B F K S T, .k6 A B F M O Q, .k6 A B F M R S, .k6 A B F Q R S, .k6 A B F Q S T,
  .k6 A B F R S T, .k6 A B G J K Q, .k6 A B G J K S, .k6 A B G J M Q, .k6 A B J M O Q, .k6 A B K M O Q, .k6 A B K Q R S, .k6 A B K R S T,
  .k6 A B Q R S T, .k6 A D E F K Q, .k6 A D E F K R, .k6 A D E F K S, .k6 A D E F K T, .k6 A D E F O Q, .k6 A D E F Q R, .k6 A D E F Q S,
  .k6 A D E F Q T, .k6 A D E I J Q, .k6 A D E I J T, .k6 A D F K M O, .k6 A D F K Q R, .k6 A D F K Q S, .k6 A D F K Q T, .k6 A D F K R S
]
private def sp29 : List (OrigSpec) := [
  .k6 A D F K R T, .k6 A D F K S T, .k6 A D F M O Q, .k6 A D F M Q R, .k6 A D F M R S, .k6 A D F Q R S, .k6 A D F Q R T, .k6 A D F Q S T,
  .k6 A D F R S T, .k6 A D J K O Q, .k6 A D J K Q R, .k6 A D J K Q S, .k6 A D J K Q T, .k6 A D K M O R, .k6 A D K Q R S, .k6 A D Q R S T,
  .k6 A E F G I J, .k6 A E F G I L, .k6 A E F J K S, .k6 A E F K Q R, .k6 A E F K Q T, .k6 A E F K R S, .k6 A E F K S T, .k6 A E F M O Q,
  .k6 A E F Q R S, .k6 A E F Q S T, .k6 A E F R S T, .k6 A E G J K R, .k6 A E J K S T, .k6 A E K Q R S, .k6 A E Q R S T, .k6 A F G I M Q
]
private def sp30 : List (OrigSpec) := [
  .k6 A F J L M Q, .k6 A F J L M R, .k6 A F J M O Q, .k6 A F K L M R, .k6 A F K L O Q, .k6 A F K M O Q, .k6 A F K M R S, .k6 A F K Q R S,
  .k6 A F K Q S T, .k6 A F K R S T, .k6 A F Q R S T, .k6 A G I J Q T, .k6 A K M O R S, .k6 A K M Q R S, .k6 A K M Q S T, .k6 A K M R S T,
  .k6 A K Q R S T, .k6 B D F G I J, .k6 B D F K M O, .k6 B D F K Q R, .k6 B D F K Q S, .k6 B D F K Q T, .k6 B D F K R S, .k6 B D F K R T,
  .k6 B D F K S T, .k6 B D F M O Q, .k6 B D F M Q R, .k6 B D F Q R S, .k6 B D F Q R T, .k6 B D F Q S T, .k6 B D F R S T, .k6 B D J K O Q
]
private def sp31 : List (OrigSpec) := [
  .k6 B D J K Q R, .k6 B D J K Q S, .k6 B D J K R S, .k6 B D J K S T, .k6 B D J L M Q, .k6 B D J L M R, .k6 B D J M O Q, .k6 B D J M Q S,
  .k6 B D J Q R S, .k6 B D J R S T, .k6 B D K M O Q, .k6 B D K Q R S, .k6 B E F G I J, .k6 B E F J K Q, .k6 B E F K M O, .k6 B E F K Q R,
  .k6 B E F K S T, .k6 B E F L M Q, .k6 B E F M Q R, .k6 B E F Q R S, .k6 B E F R S T, .k6 B E G L M Q, .k6 B E J L M R, .k6 B E K Q R S,
  .k6 B F J L M R, .k6 B F K L M R, .k6 B F K M O Q, .k6 B F K M O R, .k6 B F K Q S T, .k6 B F Q R S T, .k6 B G J K O Q, .k6 B G J K Q R
]
private def sp32 : List (OrigSpec) := [
  .k6 B G J K Q S, .k6 B G J K R S, .k6 B G J K S T, .k6 B G J M O Q, .k6 B G J Q R S, .k6 B K M O R S, .k6 B K M Q R S, .k6 B K M Q S T,
  .k6 B K M R S T, .k6 B K Q R S T, .k6 D E F G I L, .k6 D E F J K Q, .k6 D E F J K T, .k6 D E F K O Q, .k6 D E F K Q R, .k6 D E F K Q S,
  .k6 D E F K Q T, .k6 D E F K S T, .k6 D E F L M R, .k6 D E F M O Q, .k6 D E F M R S, .k6 D E F Q R S, .k6 D E F Q R T, .k6 D E F Q S T,
  .k6 D E F R S T, .k6 D E G I J Q, .k6 D E G I J T, .k6 D E G J K Q, .k6 D E G J Q T, .k6 D E G L M Q, .k6 D E I K Q R, .k6 D E I L M Q
]
private def sp33 : List (OrigSpec) := [
  .k6 D E I L O R, .k6 D E I M O Q, .k6 D E J K O Q, .k6 D E J K Q R, .k6 D E J K Q S, .k6 D E J K R S, .k6 D E J K S T, .k6 D E J L M Q,
  .k6 D E J L M R, .k6 D E J M O Q, .k6 D E K M R S, .k6 D E K Q R S, .k6 D E K R S T, .k6 D E Q R S T, .k6 D F K M O Q, .k6 D F K Q R S,
  .k6 D F K Q R T, .k6 D F K Q S T, .k6 D F K R S T, .k6 D F Q R S T, .k6 D G I K Q R, .k6 D G I M O Q, .k6 D G J K O Q, .k6 D G J K Q R,
  .k6 D G J K Q S, .k6 D G J K R S, .k6 D G J M O Q, .k6 D G J Q R S, .k6 D G K Q S T, .k6 D J K Q R S, .k6 D J K Q S T, .k6 D J K R S T
]
private def sp34 : List (OrigSpec) := [
  .k6 D J Q R S T, .k6 D K M O R S, .k6 D K M O S T, .k6 D K M Q R S, .k6 D K M Q S T, .k6 D K M R S T, .k6 D K Q R S T, .k6 E F G I L M,
  .k6 E F G I O Q, .k6 E F G I O R, .k6 E F G J M Q, .k6 E F I L O Q, .k6 E F I L O R, .k6 E F I M O Q, .k6 E F J K O Q, .k6 E F J L M Q,
  .k6 E F J L M R, .k6 E F J M O Q, .k6 E F J M Q R, .k6 E F K L O Q, .k6 E F K M O Q, .k6 E F K Q R S, .k6 E F K R S T, .k6 E F Q R S T,
  .k6 E G I M O R, .k6 E G J K O Q, .k6 E G J K Q S, .k6 E G J K S T, .k6 E G J L M R, .k6 E G J M O Q, .k6 E I O R S T, .k6 E K M O R S
]
private def sp35 : List (OrigSpec) := [
  .k6 E K M O S T, .k6 E K M Q R S, .k6 E K M Q S T, .k6 E K M R S T, .k6 E K O R S T, .k6 E K Q R S T, .k6 F G I J O Q, .k6 F G I J Q R,
  .k6 F G I K O Q, .k6 F G I K O R, .k6 F G I K Q R, .k6 F G I K Q T, .k6 F G I K R S, .k6 F G I L M Q, .k6 F G I L M R, .k6 F G I L O Q,
  .k6 F G I L O R, .k6 F G I M O Q, .k6 F G I M Q R, .k6 F G I M Q S, .k6 F G I M R S, .k6 F G I O R S, .k6 F G J K O Q, .k6 F G J K Q R,
  .k6 F G J K Q S, .k6 F G J K Q T, .k6 F G J K R S, .k6 F G J K S T, .k6 F G J L M Q, .k6 F G J L M R, .k6 F G J L O Q, .k6 F G J M O Q
]
private def sp36 : List (OrigSpec) := [
  .k6 F G J M Q R, .k6 F G J M Q S, .k6 F G J M R S, .k6 F G J Q R S, .k6 F G J Q R T, .k6 F G J Q S T, .k6 F G K L M Q, .k6 F G K L O Q,
  .k6 F G K M O Q, .k6 F G K M R S, .k6 F G K O R S, .k6 F G K Q R S, .k6 F G K Q S T, .k6 F G K R S T, .k6 F G L M Q T, .k6 F G L M R S,
  .k6 F G L O R S, .k6 F G M Q R S, .k6 F G M Q S T, .k6 F G M R S T, .k6 F G Q R S T, .k6 F I L O S T, .k6 F I L R S T, .k6 F I M O R S,
  .k6 F I M Q R S, .k6 F I O R S T, .k6 F I Q R S T, .k6 F J L M Q R, .k6 F J L M R S, .k6 F J L Q R S, .k6 F J M O Q S, .k6 F J M O R S
]
private def sp37 : List (OrigSpec) := [
  .k6 F J M O S T, .k6 F J M Q R S, .k6 F J M Q S T, .k6 F J M R S T, .k6 F J Q R S T, .k6 F K L Q R S, .k6 F K M O Q S, .k6 F K M O R S,
  .k6 F K M O S T, .k6 F K M Q R S, .k6 F K M Q S T, .k6 F K M R S T, .k6 F K O R S T, .k6 F K Q R S T, .k6 F M O R S T, .k6 G J K Q S T,
  .k6 J M Q R S T, .k6 K L M Q R S, .k6 K L M Q R T, .k6 K L M Q S T, .k6 K L Q R S T, .k6 K M O R S T, .k6 K M Q R S T, .j44 A G D F B E,
  .j44 A J B D E G, .j44 A J B D E I, .j44 A J B F E G, .j44 A J B F E I, .j44 A J D E B G, .j44 A J D E B I, .j44 A J D F B E, .j44 A J D F B G
]
private def sp38 : List (OrigSpec) := [
  .j44 A J D F B I, .j44 A J D F E G, .j44 A J D F E I, .j44 A J D F G I, .j44 A J D G B E, .j35 A J D B E G, .j35 A J F B D G, .j35 A J F B D I,
  .j35 A J F B E G, .j35 A J F B E I, .j35 A J F B G I, .j35 A J F E G I, .j44 A K D F B E, .j44 A K D F E G, .j35 A K B B D F, .j35 A K B E G J,
  .j35 A K E B D F, .j35 A K F B D G, .j35 A K F B D I, .j35 A K F B D J, .j35 A K F B E G, .j35 A K F B E J, .j35 A K F B G J, .j35 A K F D E G,
  .j35 A K F D E J, .j35 A K F D G J, .j44 A L B D E G, .j44 A L B D E I, .j44 A L D E B G, .j44 A L D G B E, .j44 A L D J B E, .j44 A L F K B D
]
private def sp39 : List (OrigSpec) := [
  .j35 A L K B D G, .j35 A L K B D I, .j44 A M B D E G, .j44 A M B K D F, .j44 A M D E B G, .j44 A M D G B E, .j44 A M D J B E, .j44 A M F K D G,
  .j35 A M K B D F, .j35 A M K B D G, .j35 A M K B D I, .j35 A M K B D J, .j35 A M K B E J, .j35 A M K B F J, .j35 A M K B G J, .j35 A M K B G L,
  .j35 A M K B I L, .j35 A M K B J L, .j35 A M K D E F, .j35 A M K D F L, .j35 A M K E F J, .j35 A M K E F L, .j35 A M K F J L, .j35 A Q B D F K,
  .j35 A Q E D F K, .j35 A Q F B D G, .j35 A Q F B D K, .j35 A Q F D E K, .j35 A Q F D G K, .j35 A Q F D J K, .j35 A Q F J L M, .j35 A Q K B D F
]
private def sp40 : List (OrigSpec) := [
  .j35 A Q K D E F, .j35 A Q K D F M, .j35 A Q K F J M, .j44 B J D E E F, .j44 B J D E E I, .j44 B J D E G I, .j44 B J D F E G, .j44 B J D F E I,
  .j44 B J D F G I, .j44 B J D G E I, .j35 B J D E F I, .j35 B J D E G I, .j35 B J D F G I, .j35 B J F D G I, .j44 B K D E D F, .j44 B K D E G J,
  .j44 B K D F E G, .j44 B K D F E J, .j44 B K D F G I, .j44 B K D F G J, .j44 B K I J G J, .j35 B K F D G J, .j35 B K F E G J, .j44 B L D G E I,
  .j44 B L D J E G, .j44 B L D J E I, .j44 B L D J G I, .j44 B L G J E F, .j44 B L G J E I, .j44 B M D F I L, .j44 B M D F J L, .j44 B M D G I L
]
private def sp41 : List (OrigSpec) := [
  .j44 B M D J E I, .j44 B M D J E L, .j44 B M D J G I, .j44 B M D J G L, .j44 B M D J I L, .j44 B M D K E I, .j44 B M E K I L, .j44 B M E K J L,
  .j44 B M F K D J, .j44 B M F K D L, .j44 B M F K E I, .j44 B M G J E I, .j44 B M G J E L, .j35 B M F D G L, .j35 B M F G J L, .j35 B M K D F L,
  .j35 B M K D J L, .j35 B M K E F L, .j35 B M K F J L, .j35 B M K G J L, .j44 B O G I E G, .j44 B Q D E I J, .j44 B Q D E L M, .j44 B Q D F G K,
  .j44 B Q D F G M, .j44 B Q D F J M, .j44 B Q E K J M, .j44 B Q G J L M, .j35 B Q D E G K, .j35 B Q D E J K, .j35 B Q D G J K, .j35 B Q F D G K
]
private def sp42 : List (OrigSpec) := [
  .j35 B Q F D J K, .j35 B Q F D J M, .j35 B Q F D L M, .j35 B Q F D M O, .j35 B Q F E G K, .j35 B Q F E I M, .j35 B Q F G J K, .j35 B Q F G J M,
  .j35 B Q F J L M, .j35 B Q K D J M, .j35 B Q K D J O, .j35 B Q K E F M, .j35 B Q K G J M, .j35 B R D E J K, .j35 B R F D J K, .j35 B R F D J M,
  .j35 B R F D L M, .j35 B R F J L M, .j35 B R K D F Q, .j35 B R Q D J M, .j35 D J F E F I, .j35 D J F E G I, .j35 D J F F G I, .j35 D K F E G J,
  .j44 D L F G E I, .j44 D L F J E F, .j44 D L F J E G, .j44 D L F J E I, .j44 D L F J G I, .j44 D L F K E F, .j44 D L F K E G, .j44 D L F K E I
]
private def sp43 : List (OrigSpec) := [
  .j44 D L F K G I, .j44 D L G I E G, .j44 D L G J E I, .j44 D M F I E L, .j44 D M F J E F, .j44 D M F J E G, .j44 D M F J E I, .j44 D M F J E L,
  .j44 D M F J G I, .j44 D M F J G L, .j44 D M F J I L, .j44 D M F K E G, .j44 D M F K E I, .j44 D M F K E J, .j44 D M F K E L, .j44 D M F K G I,
  .j44 D M F K G J, .j44 D M F K G L, .j44 D M F K I L, .j44 D M F K J L, .j44 D M G I E L, .j44 D M G J E I, .j44 D M G J E L, .j44 D M G K E I,
  .j44 D M G K E L, .j44 D M G K I L, .j35 D M F E G J, .j35 D M F E G L, .j35 D M F E I L, .j35 D M F E J L, .j35 D M F G I L, .j35 D M K E F L
]
private def sp44 : List (OrigSpec) := [
  .j35 D M K E G J, .j35 D M K E I L, .j35 D M K E J L, .j35 D M K G I L, .j44 D O F I J K, .j44 D O F J E I, .j44 D O F J E L, .j44 D O F J J K,
  .j44 D O F K E I, .j44 D O F K G I, .j44 D O F K I M, .j44 D O F L E I, .j44 D O F M E F, .j44 D O F M E G, .j44 D O F M E I, .j44 D O F M G I,
  .j44 D O G K I M, .j44 D O J M E G, .j44 D O J M E L, .j44 D Q F J E O, .j44 D Q F J J K, .j44 D Q F K J K, .j44 D Q F M E F, .j44 D Q F M E L,
  .j44 D Q F M G I, .j44 D Q F M G O, .j44 D Q F M I L, .j44 D Q F M I O, .j44 D Q G K E J, .j44 D Q G K I O, .j44 D Q G K L M, .j44 D Q G M I O
]
private def sp45 : List (OrigSpec) := [
  .j44 D Q G M L O, .j44 D Q J L E O, .j44 D Q J M E I, .j44 D Q J M E O, .j44 D Q J M G O, .j44 D Q J M I L, .j44 D Q L M E O, .j35 D Q F E F L,
  .j35 D Q F E F M, .j35 D Q F E F O, .j35 D Q F E G J, .j35 D Q F E G K, .j35 D Q F E G M, .j35 D Q F E G O, .j35 D Q F E I J, .j35 D Q F E I K,
  .j35 D Q F E I L, .j35 D Q F E I M, .j35 D Q F E I O, .j35 D Q F E J K, .j35 D Q F E J M, .j35 D Q F E J O, .j35 D Q F E K M, .j35 D Q F E L M,
  .j35 D Q F E L O, .j35 D Q F E M O, .j35 D Q F G I J, .j35 D Q F G I K, .j35 D Q F G I M, .j35 D Q F G I O, .j35 D Q F G J K, .j35 D Q F G J M
]
private def sp46 : List (OrigSpec) := [
  .j35 D Q F G L M, .j35 D Q F G L O, .j35 D Q F G M O, .j35 D Q F I L M, .j35 D Q F J K O, .j35 D Q F J L M, .j35 D Q F J L O, .j35 D Q F J M O,
  .j35 D Q F K L O, .j35 D Q F K M O, .j35 D Q K E F M, .j35 D Q K E G L, .j35 D Q K E G O, .j35 D Q K E J M, .j35 D Q K E J O, .j35 D Q K G I M,
  .j35 D Q K G J M, .j44 D R F K J K, .j44 D R F M G I, .j44 D R F M I L, .j44 D R F O E I, .j44 D R F O G I, .j44 D R F Q E F, .j44 D R F Q G I,
  .j44 D R F Q I L, .j44 D R F Q J K, .j44 D R G K L M, .j44 D R G Q I M, .j44 D R G Q L M, .j44 D R J L E O, .j44 D R J M E L, .j44 D R J M E O
]
private def sp47 : List (OrigSpec) := [
  .j44 D R J O E L, .j44 D R L M E O, .j44 D R M O E L, .j44 D R M O G L, .j35 D R F E F Q, .j35 D R F E G M, .j35 D R F E G O, .j35 D R F E J K,
  .j35 D R F E J M, .j35 D R F E L M, .j35 D R F G J M, .j35 D R F G J Q, .j35 D R F G K Q, .j35 D R F G L M, .j35 D R F G M Q, .j35 D R F I K Q,
  .j35 D R F I L M, .j35 D R F I M Q, .j35 D R F J K Q, .j35 D R F J L M, .j35 D R F J M Q, .j35 D R F L M Q, .j35 D R K E J M, .j35 D R K E J Q,
  .j35 D R Q E I M, .j35 D R Q E J M, .j35 D R Q G J K, .j35 D R Q G J M, .j44 D S F J J K, .j35 D S F E F Q, .j35 D S F G J K, .j35 D S F G J R
]
private def sp48 : List (OrigSpec) := [
  .j35 D S F G M R, .j35 D S F J K Q, .j35 D S F J K R, .j35 D S F J M R, .j35 D S F J Q R, .j35 D S K E J R, .j35 D S Q G J R, .j44 E L F J G I,
  .j44 E L F K G I, .j44 E L J K G I, .j35 E L K F G I, .j44 E M F I G L, .j44 E M F I I L, .j44 E M F J G I, .j44 E M F J G L, .j44 E M F J I L,
  .j44 E M F J J L, .j44 E M F K G I, .j44 E M F K G L, .j44 E M F K I L, .j44 E M F K J L, .j44 E M G J I L, .j44 E M G K I L, .j44 E M G K J L,
  .j44 E M I K G L, .j44 E M J K G I, .j44 E M J K G L, .j44 E M J K I L, .j35 E M F G I L, .j35 E M F G J L, .j35 E M K F G I, .j35 E M K F G L
]
private def sp49 : List (OrigSpec) := [
  .j35 E M K F J L, .j35 E M K G I L, .j35 E M K G J L, .j44 E O F J I L, .j44 E O F K G L, .j44 E O F L G I, .j44 E O F M G I, .j44 E O F M G L,
  .j44 E O G I I L, .j44 E O G J I L, .j44 E O I M G L, .j44 E O J K G L, .j44 E O J M G L, .j44 E O J M I L, .j44 E Q F J G O, .j44 E Q F K G I,
  .j44 E Q F K G O, .j44 E Q F K I L, .j44 E Q F K I O, .j44 E Q F L G O, .j44 E Q F M G I, .j44 E Q F M G L, .j44 E Q F M G O, .j44 E Q F M J O,
  .j44 E Q G J I M, .j44 E Q G J I O, .j44 E Q G J L O, .j44 E Q G K I M, .j44 E Q G K I O, .j44 E Q G K L M, .j44 E Q G K M O, .j44 E Q G L I O
]
private def sp50 : List (OrigSpec) := [
  .j44 E Q G M I O, .j44 E Q I L G O, .j44 E Q I M G O, .j44 E Q J K G O, .j44 E Q J K I O, .j44 E Q J L G O, .j44 E Q J L I O, .j44 E Q J M G O,
  .j44 E Q J M I O, .j44 E Q L M G O, .j35 E Q F G I J, .j35 E Q F G I K, .j35 E Q F G I M, .j35 E Q F G I O, .j35 E Q F G J K, .j35 E Q F G L M,
  .j35 E Q F G L O, .j35 E Q F G M O, .j35 E Q F I L M, .j35 E Q F I L O, .j35 E Q F J K O, .j35 E Q F J L M, .j35 E Q F J M O, .j35 E Q F K M O,
  .j35 E Q K F J O, .j35 E Q K G I O, .j35 E Q K G J M, .j35 E Q K G L M, .j35 E Q K G L O, .j44 E R F M G O, .j44 E R F O G L, .j44 E R F Q G L
]
private def sp51 : List (OrigSpec) := [
  .j44 E R F Q J O, .j44 E R G J I M, .j44 E R G J I O, .j44 E R G M I O, .j44 E R J K G O, .j44 E R J K I M, .j44 E R J K I O, .j44 E R J L G O,
  .j44 E R J M G O, .j44 E R J M I O, .j44 E R J O G L, .j44 E R J Q I O, .j44 E R L M G O, .j35 E R F G J K, .j35 E R F G J M, .j35 E R F G L M,
  .j35 E R F J K Q, .j35 E R F J L M, .j35 E R F K L O, .j35 E R F K M O, .j35 E R K F K Q, .j35 E R K J L O, .j35 E R Q F G L, .j35 E R Q G L O,
  .j44 F L J K G I, .j44 F M J K G I, .j35 F M J G I L, .j35 F M K G I L, .j35 F M K G J L, .j44 F O L M G I, .j35 F O K G I J, .j35 F O K G I L
]
private def sp52 : List (OrigSpec) := [
  .j44 F Q L M J O, .j35 F Q G K M O, .j35 F Q J J M O, .j35 F Q J K M O, .j35 F Q K G I J, .j35 F Q K G I L, .j35 F Q K G I M, .j35 F Q K G I O,
  .j35 F Q K G J L, .j35 F Q K G J M, .j35 F Q K G J O, .j35 F Q K G L M, .j35 F Q K G L O, .j35 F Q K I L M, .j35 F Q K I L O, .j35 F Q K I M O,
  .j35 F Q K J L M, .j35 F Q K J L O, .j35 F Q K J M O, .j35 F Q K K M O, .j35 F Q M G I J, .j35 F Q M K M O, .j44 F R J K K Q, .j44 F R K Q J O,
  .j44 F R M O K M, .j44 F R M Q I L, .j44 F R M Q J O, .j44 F R O Q K M, .j35 F R K G I J, .j35 F R K G I K, .j35 F R K G I L, .j35 F R K G I O
]
private def sp53 : List (OrigSpec) := [
  .j35 F R K G I Q, .j35 F R K G J O, .j35 F R K G L M, .j35 F R K G L Q, .j35 F R K I L M, .j35 F R K I L Q, .j35 F R K I M Q, .j35 F R K J L M,
  .j35 F R K J L O, .j35 F R K J L Q, .j35 F R K J M Q, .j35 F R K L M Q, .j35 F R Q G I J, .j35 F R Q G I K, .j35 F R Q G I L, .j35 F R Q G I M,
  .j35 F R Q G I O, .j35 F R Q G J K, .j35 F R Q G J M, .j35 F R Q G L M, .j35 F R Q I K O, .j35 F R Q I L M, .j35 F R Q I L O, .j35 F R Q I M O,
  .j35 F R Q I M Q, .j35 F R Q J K Q, .j35 F R Q J L M, .j35 F R Q J L O, .j35 F R Q J M O, .j35 F R Q K L O, .j35 F R Q K M O, .j44 F S K R J Q
]
private def sp54 : List (OrigSpec) := [
  .j44 F S Q R I L, .j44 F S Q R J O, .j44 F S Q R J Q, .j35 F S K G J K, .j35 F S K G J R, .j35 F S K G L M, .j35 F S K G O R, .j35 F S K I L M,
  .j35 F S K I Q R, .j35 F S K J K R, .j35 F S K J L M, .j35 F S K J L R, .j35 F S K J M Q, .j35 F S K J M R, .j35 F S K J O Q, .j35 F S K J O R,
  .j35 F S K K Q R, .j35 F S K L O R, .j35 F S K M O R, .j35 F S K M Q R, .j35 F S Q G I K, .j35 F S Q G J K, .j35 F S Q G J R, .j35 F S Q I M R,
  .j35 F S Q J K O, .j35 F S Q J K Q, .j35 F S Q J K R, .j35 F S Q J L R, .j35 F S Q J M O, .j35 F S Q J M R, .j35 F S Q K M O, .j35 F S Q K M R
]
private def sp55 : List (OrigSpec) := [
  .j35 F S Q K O R, .j35 F S Q K Q R, .j35 F S R G J Q, .j35 F S R G L O, .j35 F S R G M O, .j35 F S R J K Q, .j35 F S R J L M, .j35 F S R J L Q,
  .j35 F S R J M Q, .j35 F S R K L O, .j35 F S R K M O, .j35 F S R K M Q, .j44 F T R S K M, .j44 F T R S K Q, .j35 F T K G R S, .j35 F T K J K S,
  .j35 F T K J L M, .j35 F T K J M Q, .j35 F T K J R S, .j35 F T K L Q S, .j35 F T K M O S, .j35 F T K M Q S, .j35 F T K M R S, .j35 F T K Q R S,
  .j35 F T Q J K O, .j35 F T Q J K R, .j35 F T Q J K S, .j35 F T Q J R S, .j35 F T Q O R S, .j35 F T R J K Q, .j35 F T R J Q S, .j35 F T R K O S
]
private def sp56 : List (OrigSpec) := [
  .j35 F T R K Q S, .j35 F T R K R S, .j35 F T S G O R, .j35 F T S J K Q, .j35 F T S J K R, .j35 F T S J Q R, .j35 F T S K M O, .j35 F T S K O R,
  .j35 F T S K Q R, .j44 G M J K I L, .j44 G O I L K M, .j44 G O J K I L, .j44 G Q J K I L, .j44 G Q J K I M, .j44 G Q J K I O, .j44 G Q J K L M,
  .j44 G Q J K L O, .j44 G Q J K M O, .j44 G Q J L I O, .j44 G Q J M I O, .j44 G R J K I M, .j44 G R J K I O, .j44 G R J K L M, .j44 G R J K L O,
  .j44 G R J Q I M, .j44 G R J Q L M, .j44 G R J Q L O, .j44 G R K Q I M, .j44 G R K Q I O, .j44 G R L M I O, .j44 G S J K O R, .j44 G S L M O R
]
private def sp57 : List (OrigSpec) := [
  .j44 I Q J K L M, .j44 I Q J K L O, .j44 I Q J K M O, .j44 I R J K L M, .j44 I R J K L O, .j44 I R J K M O, .j44 I R J K M Q, .j44 I R J Q L M,
  .j44 I R J Q L O, .j44 I R J Q M O, .j44 I R K Q L O, .j44 I R K Q M O, .j44 I R M Q L O, .j44 I S J K L R, .j44 I S J K M R, .j44 I S J K O R,
  .j44 I S J K Q R, .j44 I S J Q L O, .j44 I S J Q M O, .j44 I S J Q M R, .j44 I S J Q O R, .j44 I S J R L O, .j44 I S J R M O, .j44 I S K O M R,
  .j44 I S K Q M O, .j44 I S K Q M R, .j44 I S K Q O R, .j44 I S K R M O, .j44 I S L M O R, .j44 I S L M Q R, .j44 I S M O L R, .j44 I S M Q L R
]
private def sp58 : List (OrigSpec) := [
  .j44 I S M R L O, .j44 I S O Q L R, .j44 I T J K Q S, .j44 I T K O R S, .j44 I T K Q O R, .j44 I T K Q O S, .j44 I T K R O S, .j44 I T K S O R,
  .j44 I T L M Q S, .j44 I T L M R S, .j44 I T M Q O S, .j44 I T M Q R S, .j35 I T J O R S, .j44 J S Q R L O, .j35 J S K L O R, .j35 J S K M O R,
  .j35 J S K M Q R, .j44 J T Q R M O, .j44 J T R S M O, .j35 J T K L Q S, .j35 J T K M O S, .j35 J T K M Q S, .j35 J T K M R S, .j35 J T Q M O S,
  .j44 K R O Q M O, .j44 K R O Q M Q, .j44 K S Q R L O, .j44 K S Q R M O, .j35 K S Q L O R, .j35 K S Q M O R, .j35 K S R M Q R, .j44 K T Q R L O
]
private def sp59 : List (OrigSpec) := [
  .j44 K T Q R M O, .j44 K T Q R M R, .j44 K T Q R O S, .j44 K T Q S M O, .j44 K T Q S M R, .j44 K T Q S O R, .j44 K T R S M O, .j35 K T Q M O R,
  .j35 K T Q M O S, .j35 K T Q M R S, .j35 K T Q O R S, .j35 K T R M Q S, .j35 K T R M R S, .j35 K T S M O R, .j35 K T S M Q R, .j44 L S M Q O R,
  .j44 L T M Q O S, .j44 L T M Q R S, .j44 M T Q R R S, .j44 O T Q R R S
]

private def origSpecs : SpecTree := .node (.node (.node (.node (.node (.leaf sp0) (.node (.leaf sp1) (.leaf sp2))) (.node (.node (.leaf sp3) (.leaf sp4)) (.node (.leaf sp5) (.leaf sp6)))) (.node (.node (.node (.leaf sp7) (.leaf sp8)) (.node (.leaf sp9) (.leaf sp10))) (.node (.node (.leaf sp11) (.leaf sp12)) (.node (.leaf sp13) (.leaf sp14))))) (.node (.node (.node (.leaf sp15) (.node (.leaf sp16) (.leaf sp17))) (.node (.node (.leaf sp18) (.leaf sp19)) (.node (.leaf sp20) (.leaf sp21)))) (.node (.node (.node (.leaf sp22) (.leaf sp23)) (.node (.leaf sp24) (.leaf sp25))) (.node (.node (.leaf sp26) (.leaf sp27)) (.node (.leaf sp28) (.leaf sp29)))))) (.node (.node (.node (.node (.leaf sp30) (.node (.leaf sp31) (.leaf sp32))) (.node (.node (.leaf sp33) (.leaf sp34)) (.node (.leaf sp35) (.leaf sp36)))) (.node (.node (.node (.leaf sp37) (.leaf sp38)) (.node (.leaf sp39) (.leaf sp40))) (.node (.node (.leaf sp41) (.leaf sp42)) (.node (.leaf sp43) (.leaf sp44))))) (.node (.node (.node (.leaf sp45) (.node (.leaf sp46) (.leaf sp47))) (.node (.node (.leaf sp48) (.leaf sp49)) (.node (.leaf sp50) (.leaf sp51)))) (.node (.node (.node (.leaf sp52) (.leaf sp53)) (.node (.leaf sp54) (.leaf sp55))) (.node (.node (.leaf sp56) (.leaf sp57)) (.node (.leaf sp58) (.leaf sp59))))))

private def rs0 : List (List Lit × List Cid) := [
  ([P I O R,P O R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k F I M,k F M G,k J G K,k B F G,k D K Q,k D O B,k D R F,k D R O,k A A F,k B F J,k E B D,k D A L,k B F F,k A J E,k A S I,k E G G,k F Q B,k A I M,k E M I,k G L A,k B I O,k D T T,k E D G,k A G Q,k E B K,k B I Q,k A T J,k J J I,k J D S,k I B M,k F F M,k B R Q,k J F I,k F D I,k F J J,k D L J]), ([N K O R,P B D F,P R S T,P O R S,N E G I,P F O Q,P A E I],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k D L I,k E B K,k B F G,k D O B,k A A F,k E B D,k E B E,k D J L,k A R E,k B F F,k E G G,k F Q B,k D L J,k B K Q,k E E I,k E O G,k E S O,k F J F,k F K D,k G R A,k F Q G,k B T K,k J B G,k E J A,k E J E,k A D E,k J A F,k J A K,k B S E,k J F T,k G S B,k D M B]),
  ([N E I O,P F O Q,P R S T,N E G I,P O R S,P F M O,P Q R S,N I O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k F O M,k B T F,k D F E,k D L R,k D L I,k D O B,k A A F,k D Q A,k A R E,k F Q S,k G B E,k E E I,k I L E,k J K B,k F O L,k F O K,k J J I,k E B M,k B A F,k E M M,k E O K,k F K G,k I K J,k G L G,k B T K,k B S E,k A D E]), ([N F K Q,P D E I,N M O R,P F J Q],[k A A A,k A A G,k A A J,k A A M,k A A O,k A S S,k A A F,k B F J,k E G G,k E D G,k J D S,k I L S,k D O O,k G J D]),
  ([P K O R,P F O Q,P E I O,N E G L,N E G I,P O R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k F O K,k J J I,k D L I,k D O B,k A A F,k E B D,k G I D,k B A I,k F Q B,k E E I,k I K J,k A M R,k D E J,k D A J,k G L B,k G L F,k A T M,k J K E,k E M M,k E S B,k F Q E,k G B E,k B Q T]), ([N E G L,N E G I,P R S T,P O R S,P Q R S,N I O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k D L I,k B F G,k A A F,k B F J,k E B D,k E B E,k D J L,k A R E,k B F F,k D M O,k E G G,k F Q B,k F Q D,k D L J,k B K Q,k E D G,k E E I,k F J F,k F K O,k B E I,k A O I,k D A M,k A G Q,k F E G,k A L Q,k D L D,k D L E,k B B I,k J K D,k J K F,k E B K,k E O G,k E S O,k F D S,k F K D,k G R A,k A B T,k I D J,k D M D,k J B G,k B R R,k B S Q,k D E J,k F Q F,k G B D,k E J A,k E J E,k J K B,k J A F,k J A K,k J F T,k G S A,k B T G]),
  ([N E G I,P O R S,P R S T,P Q R S,N I O R],[k A A A,k A A G,k A A I,k A A J,k A A M,k J K G,k D L I,k A A F,k D A B,k B F J,k E B D,k A M S,k A R E,k E G G,k F Q B,k D Q J,k E D G,k E E I,k A O R,k F K O,k I K J,k J B G,k A O L,k F E M,k G I E]), ([P G I L,N M O R,P E G I],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A F,k E B F,k E E I,k E G G,k F G E,k I D K,k I K J,k B T Q,k I M F,k F B T]),
  ([P F K M,P O R S,P R S T,P E G L,N G I L,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A M S,k B F G,k D R O,k A A F,k E B D,k E B E,k E B F,k B D F,k G I B,k E G G,k B A I,k F O E,k F O F,k F O J,k I M J,k A D T,k B K Q,k F I A,k F O K,k D T T,k B L T,k D D J,k B T T,k E B K,k I D I,k B M F,k F F D,k F D S,k I I A,k D G O,k G B B,k A G F,k B R F,k D I K,k F Q K,k E M B,k E M F,k I I M,k J A K]), ([P J K O,P E F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A A F,k E B E,k D J L,k G L E,k E G G,k A S Q,k B K Q,k F B L,k F G M,k B T S]),
  ([P D E F,N M O R,P D G I,P E G L,P E F K,P K Q T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k F B Q,k D R F,k A A F,k B F J,k G I A,k D T T,k E G G,k E D G,k I B J,k I L S,k I L O,k G J F,k D S K]), ([P O R S,P O S T,P R S T,P Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k J K A,k D R O,k A A F,k E B D,k J K I,k G I D,k F Q B,k G I B,k D T T,k J K J,k A D T,k D A E,k D D E,k J K K,k I B S,k J K L,k E B K,k F J A,k J J I,k A Q T,k J K M,k A D Q,k B T Q,k D B E,k I D O]),
  ([N D E F,P O S T,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B F G,k D R F,k A A F,k A D Q,k B T Q,k B T S,k E B D,k A R D,k E B T,k E G G,k D B J,k D B K,k F G I,k I D Q,k F G R,k F I Q,k D T O]), ([N J M O,P E F K,P O S T,P A B G,P E G L,P G L O,P Q R S,P R S T,P J O R,P F J O],[k A A A,k A A B,k A A G,k A A M,k I E K,k D R F,k B F J,k E B D,k E B E,k A R D,k E D I,k F Q D,k J J F,k E D K,k I M I,k J K Q,k F B Q,k I L G,k I M E,k D G T,k F G D,k G R I,k G R L,k I E E,k F Q K,k J A A,k E M A]),
  ([N B D F,N F K M,P R S T,P M O R,P O S T,P E G L,P J O R,P Q R S,N G I L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D R F,k D R O,k A A F,k B M M,k B F J,k E B E,k D B J,k D B K,k D B L,k G B F,k F Q D,k A S E,k A G F,k B R F,k D G G,k E D K,k D I E,k F M B,k J K Q,k I B S,k D I I,k J K R,k I L S,k I Q K,k A M E,k F D B]), ([P D F K,P J M O,P O S T,N M Q R,P E G L,P I L M,P A B D,P B D F],[k A A G,k A A I,k A A J,k A A O,k E I K,k E I O,k A A F,k A D Q,k A J G,k E G G,k I L S,k G J A,k A L R,k D A O,k A G Q,k I B M,k E A A,k J I A,k A T D,k A T E])
]
private def rs1 : List (List Lit × List Cid) := [
  ([P J M O,N F K M,P R S T,P A B D,P O S T,N G I L,N O R S,P E G L,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D I O,k D R O,k E A S,k A A F,k E B E,k A T S,k D R T,k E G G,k E G I,k F Q D,k B K E,k B K G,k J K Q,k B K F,k J K S,k J K T,k G I L,k G J S,k A M A,k D A R,k A G S,k I B S,k B E T,k B T M,k E A A,k E A D,k E A J,k A D L,k J I A,k J I E,k J D Q,k E J R,k E R J,k A L B,k A E R,k F F Q,k D D T,k J E F]), ([N G L M,N J Q R,N F K M,P I L M,P A B D,P B D F,P K Q T,N O R S,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A O,k E A D,k B T O,k D R O,k I K J,k A A F,k D J R,k J D Q,k B E T,k B T M,k A S S,k B J M,k E O K,k E A J,k A D L,k E I K,k B J L,k A D G,k G J S,k E R J,k B S J,k J E F]),
  ([N F K M,P E G L,N G I L,P O S T,P A B D,N O R S,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J L A,k B F G,k A A F,k B F J,k E B D,k E B E,k D J O,k E G A,k D R T,k E B T,k B G B,k E D I,k F Q D,k A T F,k E D Q,k F F S,k F I Q,k J J F,k E D K,k J K S,k D A S,k A T L,k J K Q,k A A T,k A D O,k A T K,k F O A,k G K O,k A B E,k J L B,k A L G,k I B S,k A G S,k E Q A,k A E I,k E I O,k A S S,k I L J,k E K D,k I T R,k J A A,k G R I,k J J Q,k I E E,k D S E,k E A I,k J D R]), ([N D E G,N G I L,P R S T,P O S T,P Q R S,N O R S],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A F,k B O S,k D A E,k B F J,k E B D,k E B E,k E G G,k E G I,k J L D,k B A L,k F O F,k I Q M,k F O L,k E A A,k E D I,k F E T,k F I E,k E B M,k I D I,k I I D,k G O T,k D A O]),
  ([P F K M,P J M O,P D E I,P M O R,P A E G,N G I L,P Q R S,P R S T,P O S T],[k A A A,k A A B,k A A J,k A A L,k A A M,k D O B,k E B A,k B M M,k A S O,k F Q A,k F M Q,k I K S,k I L S,k I Q K,k D S G,k F O A,k F O L,k E R I,k F A L,k F E T,k E B M,k G O M,k G O Q,k G R E,k G A L,k G F Q,k J E G,k D L A,k D O Q,k A I R,k G D Q,k G Q G,k B Q T,k D F Q,k F T D]), ([P B D F,P A B D,N E G I,P O S T,P Q R S,P R S T,P D E I,P M O R,N J Q R,N M O S,N F K M,P F K Q],[k A A A,k A A B,k A A G,k A A O,k B M O,k E I K,k B F G,k D O B,k D J L,k G J K,k B F F,k D O Q,k D O T,k D L J,k J E B,k J E G,k B I M,k G O M,k E J B,k E J E,k I O L,k I O Q,k J A G,k D L S,k J G D]),
  ([N B D F,P F K Q,P R S T,P Q R S,P M O R,P J M O,N F K M],[k A A O,k D B R,k D B K,k A K A,k I Q K,k F E T]), ([P F Q R,P J K Q,N G I L,P O S T,N E G I,P Q R S,P R S T,P M O R,P J M O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k A M S,k B S Q,k E R I,k F A L,k F E T,k D L I,k D O B,k B M M,k A L B,k E B D,k G M A,k A M R,k G F Q,k A R E,k G R E,k A L A,k F F Q,k A S S,k D A J,k B Q M,k A J T,k G O M,k J L F,k G A I,k J E G,k D B R,k D L O,k J L G,k G J O,k J J F,k D D E,k F K G,k A E Q,k A K O]),
  ([P M O S,N K Q S,N F K M,N E G I,N G I L,P B D F,P J K Q,P O S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k D L I,k B F G,k E B D,k G M A,k A R E,k B F F,k J J F,k A S S,k D L J,k E O K,k F K G,k E S B,k F J J,k B T K,k J F F,k A D E,k D L O,k B S E,k G J O]), ([P J K Q,P J M O,P Q R S,P R S T,N G I L,P O S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J K O,k D R O,k A A F,k A L B,k F F M,k E B D,k G M A,k J L E,k E G I,k F F Q,k A S S,k G I B,k A M S,k J L J,k A M R,k I Q K,k I Q M,k D A J,k D B K,k J L K,k D Q K,k J L G,k G J E,k B Q D]),
  ([P J M O,N G I L,P R S T,P Q R S,P O S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J K O,k J L L,k D R O,k A A F,k E B E,k J L E,k E B M,k E G G,k F Q D,k G I B,k F O L,k J D S,k A M S,k I L S,k D L O,k A M R,k I L D,k D A J,k D O R,k G J D]), ([P A B D,N D F M,N E G I,N I M Q,P O S T,N G I L,P M O S,P J M Q,P F J M,P D G J,N A F J,P B D F,P D F K],[k F R D,k E I O,k D D E,k I T R,k J A A,k J G I,k G L O,k D L S]),
  ([N F K Q,N J M O,P E L O,N E G I,P O S T,N G I L,P Q R S,P R S T],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k A M S,k B S Q,k D E J,k D L I,k E F T,k B F J,k E B D,k E B E,k D J O,k A M R,k A R E,k B G B,k E D I,k I L T,k F Q D,k D A J,k B G A,k E D K,k D L O,k A T L,k I L G,k I L D,k A S S,k A T K,k D K K,k D M J,k D O R,k E B M,k F Q R,k G B D,k G J K,k E R Q,k F B G,k G A R,k G A S,k J L O,k B Q D,k F Q F,k G L S,k G G G]), ([N G I L,P O S T,P Q S T,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k J K O,k J L M,k B F G,k D R F,k D R O,k B F J,k E B D,k E B E,k J L E,k D J O,k B F F,k A R D,k E D I,k F Q D,k G I B,k F O F,k J J F,k E D K,k D E J,k D L J,k D L K,k A T L,k F J J,k F O A,k B F M,k J E F,k D Q R,k J L Q,k F O L,k E B M,k F F M,k F K G,k J L K,k D M D,k G B D]),
  ([P M O S,N B D F,P Q R S,P R S T,P G I L,N O R S,P O S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k B F G,k D R F,k E A S,k A A F,k E B D,k E B E,k D B J,k A R D,k E B T,k F I Q,k F O F,k J J F,k F Q D,k I D Q,k A T S,k D B R,k I K J,k I K K,k B T S,k B G O,k E E L,k E E T,k I L Q,k A K A,k E M M,k F B Q,k F E T,k I B F,k I D A,k I Q J,k D F G,k D M G,k F Q M,k G B D,k B Q R]), ([N B D F,P G I L,P R S T,P Q R S,N O R S,P O S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J L S,k D R F,k D R O,k A A F,k B F J,k D B K,k A R D,k G I D,k E E J,k E G G,k E G I,k E D I,k A E D,k J B G,k F K O,k I L S,k I Q K,k D D K,k F O L,k F E T,k E B M,k G Q M])
]
private def rs2 : List (List Lit × List Cid) := [
  ([N M O S,P M O R,P R S T,P Q R S,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k B M O,k B M Q,k D R F,k A A F,k B M M,k B F J,k B M R,k A R D,k E A A,k E E J,k E G K,k E D I,k E D L,k B D L,k I K I,k J B G,k J L T,k F K O,k J K Q,k F J R,k I L S,k I Q K,k D O Q,k F O L,k E S J,k F D B,k E B M,k G Q M,k I G M,k G K B,k I D B,k D A J]), ([P F K Q,P L O R,P B D F,P K Q T,N F K M,P G I L,P Q R S,P R S T,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A L,k E S B,k F O L,k F B Q,k D R F,k E A S,k I K F,k A A F,k E B M,k A R D,k A T S,k A S R,k B J M,k E O K,k F K G,k I B F,k F O A,k B J L,k B T K,k D M D,k D A B,k A D E,k F D K,k G I M,k J D I,k D M O,k B S I,k G J R]),
  ([P O S T,P Q R S,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k J K O,k J L R,k B F G,k A A F,k E B D,k E B E,k A R J,k J L T,k E B T,k E G I,k F Q D,k A D Q,k J M A,k F O F,k J J F,k I K J,k B G O,k E E L,k E E T,k J M B,k I L J,k I L Q,k D M O,k G I G,k G I I,k A L O,k D A B,k D A M,k I B E,k A G Q]), ([N F K Q,P G I L,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k B F G,k A R J,k A A F,k E B E,k E B T,k B A L,k I K J,k E E L,k I L J,k I L Q,k D M O,k D B J,k G I I,k A D Q,k D A B,k I B E,k A G Q,k A G R]),
  ([P E F K,N D F K,P D E F],[k A G S,k A G T]), ([P E G I,P B D F,P Q R S,P R S T,P M O R,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B F G,k D R O,k E A T,k E B A,k I B G,k A A F,k A D O,k A D Q,k B M M,k E B D,k E B E,k G I B,k E B T,k F Q D,k B O S,k J M E,k A A T,k B A A,k E I K,k F O L,k A B E,k E I Q,k J M F,k E B M,k D K A,k I B F,k A T R,k A T T,k I Q M,k B A G,k E J B,k E Q F,k E Q E,k G O T,k I D K,k D A M,k E E L,k I I B]),
  ([N I L M,N D F Q,N E G I,N B D J,N J Q R,P J K Q,N A F Q,N G Q R,N M R S,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k E E O,k E E L,k D L I,k B F G,k A A F,k D A B,k G A L,k A R E,k E B T,k F K K,k G A M,k G R B,k A D I,k B Q L,k B S M,k G S K,k G A G,k D D J,k A D F,k G Q M,k D M D,k G O I,k J D G,k B S G,k D M O,k A I L,k G D F,k G Q E,k B Q R,k D F M,k F S M]), ([N B D G,N D G J,P B E J,N E I L,P G K Q,N A F Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k D D I,k D O B,k A A F,k E B D,k B D B,k G B G,k E G G,k A R G,k B Q T,k F L F,k F R A,k D D M,k G A K]),
  ([P F K M,N E G I,P G I L,P Q R S,P R S T,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k D L I,k B F G,k B T O,k I K F,k A A F,k D A B,k B M M,k E B D,k E B E,k E B F,k A R E,k E B T,k I K R,k I K T,k I L T,k I Q M,k F O G,k F O J,k A R Q,k F M A,k F O A,k F O L,k E R I,k F A L,k F E T,k F L F,k E B M,k G A L,k G F Q,k A D G,k J M I,k B D O,k F J L,k J B G,k F J R,k D Q L,k B E G,k G Q M,k B S K,k B E F,k G O J,k I D D,k I D E,k D A J,k D A M,k G O T,k D F F,k J M J,k G F O,k G K E,k G K F,k D O T,k B Q D,k G S J,k G A G]), ([P D E I,P L M R,P R S T,P Q R S,P F K Q,P E I L,N F K L],[k A A A,k A A B,k A A G,k A A O,k G I O,k B F G,k A A F,k G I J,k A K A,k E B T,k F E T,k I Q I]),
  ([P B D F,P G I L,P R S T,P Q R S,N O R S,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J M G,k D R F,k E A S,k A R J,k I K F,k A A F,k A D Q,k E B E,k E B F,k D A B,k J M K,k A R D,k F Q D,k A T S,k I K J,k A R Q,k J M E,k B G O,k D O J,k A R T,k A S R,k F O L,k E E T,k F M A,k F O A,k E B M,k J M B,k J J G,k E E O,k J M L,k B O T,k E I K,k E J M,k G I M,k D M O,k I O T,k E J B,k E R I,k J M I]), ([P F Q R,P G I L,P R S T,P Q R S,P M O R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A M,k B B Q,k F E T,k F I E,k B F G,k A A F,k E B E,k B B O,k D A A,k E B T,k F Q D,k F D F,k B B L,k J M E,k A M J,k A K A,k F O L,k D B R,k E B M,k J M K,k I B G,k I D K,k G O T,k E E L,k D A M,k I I B]),
  ([P G I L,N O R S,P R S T,P M O R,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k J M M,k B F G,k D R F,k E A S,k A A F,k E B D,k E B E,k E B F,k D B J,k D B K,k J M O,k A R D,k E B T,k F Q D,k A S G,k I Q M,k I Q I,k J M E,k I Q E,k A T S,k D B R,k I K J,k I K K,k B G L,k E E L,k E E O,k E E T,k F G O,k J J G,k I Q J,k B T S,k E M M,k D M G,k F B Q,k G B D,k I B F,k I D A,k B Q R,k D F G,k F Q M]), ([P K Q T,P D F K,P J K Q,P F K Q,P A E G],[k A A A,k A A B,k A A G,k A A O,k E M M,k D R F,k F Q R,k A R D,k D M D,k F K G]),
  ([N B D F,N G J M,P R S T,P Q R S,P M O R,N F K M,P F K Q,P B E G],[k A A O,k J L I,k G B D,k D M J]), ([P D F K,P F K Q,P R S T,N O S T,P Q R S,N F Q R,N E G I,N L M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B O K,k F E O,k D L I,k D K Q,k A A F,k B F J,k E B D,k E B F,k B O L,k E B M,k A R E,k A J E,k E G G,k E G J,k F E M,k J M Q,k B S Q,k D E J,k D L K,k J M R,k J J G,k D Q O,k E D M,k I O S,k J M S,k E I K,k B Q D,k G I T,k G J E,k I Q E,k I Q K,k D L O,k D M J,k I O O,k F Q F,k F Q R,k J F Q,k G A E,k D Q S,k E L Q,k G L S,k G G T])
]
private def rs3 : List (List Lit × List Cid) := [
  ([P I M O,N I K R,P R S T,P M O S,P M O R],[k A A A,k A A L,k J F J,k J E B,k F F O]), ([P F K Q,N E G I,N O S T,P Q R S,N F Q R,P R S T,N L M R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k B O K,k F O L,k J M T,k D L I,k B F G,k A A F,k E B D,k E B F,k B O L,k E B M,k A R E,k B F F,k E G J,k E G K,k D L J,k I Q M,k J M Q,k I O L,k A M S,k J O A,k A M R,k D L O,k D A J,k G J O,k I O O,k G J K,k B S E,k D O T,k J J G,k E O K,k F K G,k A D E,k B T K]),
  ([P A B D,N E G I,N I M Q,P R S T,N F Q R,P J M Q,P F J M,N G I L,N A K Q,P B D F,P D F K,P D G J],[k G A S,k G A O,k E I O,k F R D,k I T R,k D D E,k J G J,k G S E,k D M B]), ([N E G I,N L M R,N F Q R,P Q R S,N O S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B O K,k J O B,k D L I,k B F G,k A A F,k B F J,k E B E,k B O L,k B B A,k A R E,k B F F,k E G G,k E G J,k E G K,k B A L,k F Q D,k D L J,k J M Q,k E D K,k I M L,k A M S,k B S Q,k D E J,k D L K,k I L G,k J O A,k A M R,k D L O,k D A J,k I L D,k D O R,k J E K,k G J D,k G J K,k G K B,k D Q R,k A T L,k I L S,k A S S,k D M J,k E B M,k G B D,k E R Q,k F B G,k J O D,k B Q D,k F Q F,k G L S,k G G G]),
  ([N J K Q,N F K T,N G I L,P A B D,P R S T,P E G L,N F Q R,P M O R,P J O R,N B D G,P E G R,P B D F,P Q R S],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k D K R,k E B M,k A A F,k A D Q,k B M M,k B F J,k E B E,k E R Q,k F O L,k D R T,k F Q D,k G A O,k J D Q,k E D K,k G S D,k E A D,k A L J,k A M K,k I T M,k D B D,k D D S,k A I E,k I I O,k I I Q,k A K R,k D A Q,k G J G,k G Q A,k G A S,k I L S,k I T R,k F R E,k I E K,k J J R,k E A I,k D S J,k J D R,k G S F,k D D T]), ([P J K Q,N F K Q],[k A A L,k A A O,k A S S,k G M A]),
  ([P B D F,N J K Q,P A B D,P R S T,P E G L,N F Q R,P M O R,P J O R,N B D G,P E G R,N G I L,P Q R S,P D F K],[k J O F,k E I O]), ([N F K Q,P D F K,P E G L,N O R S,P R S T,P M O R,P A B D,P J O R,N B D G,P E G R,P Q R S,N F Q R],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k J O G,k J M Q,k D K Q,k D R O,k E B A,k B K M,k B M M,k B F J,k E B E,k E B M,k D D E,k J O I,k A J E,k F Q A,k F Q D,k E R Q,k F G D,k F J B,k A K K,k D B K,k D B L,k G B F,k D B F,k E D K,k I L S,k I I F,k A G F,k B R F,k D G G,k D G I,k G R Q,k B T S,k D I J,k I L M,k F M D,k D G T,k B F B,k D I K,k I E K,k I I O,k G R L,k G A Q,k F Q K]),
  ([P G J M,P J K Q,P R S T,N F Q R],[k A A A,k A A B,k A A G,k A A M,k D R F,k B E D,k B F J,k E B F,k A R D,k F K G,k I O S,k J J G,k E D M]), ([P D F K,P E G I,P R S T,N F Q R,N O R S,P Q R S,P M O R,P J O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J M Q,k D K Q,k D R O,k B M M,k E B D,k E B F,k A J E,k G I B,k G I D,k F E M,k A D T,k B O S,k D A E,k D A I,k J O J,k A K A,k E I K,k F E O,k D B E,k D B F,k D B G,k G B F,k J L I,k E B M,k I Q E,k A G F,k B R F,k D G G,k D G I,k J O K,k D G J,k I Q D,k F M D,k D G T,k I B R,k D I G,k D I K,k F Q O,k I E K,k A D D,k E M M,k G A F,k E O O,k J J G,k E Q M,k D T R,k I K D,k I A G,k B T Q,k F Q K,k E L R]),
  ([N L M R,N F Q R,P R S T,P Q R S,N O S T],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k B O K,k J O E,k D R F,k D R O,k E A S,k A A F,k E B D,k E B E,k E B F,k D J L,k B O L,k G I B,k E G J,k F Q D,k A S B,k B O S,k D A E,k B K R,k I Q M,k J M Q,k I Q A,k A T S,k D R T,k B F K,k E D Q,k J O L,k D B Q,k A D Q,k J M F,k I B S,k E A D,k E A F,k J D Q,k J J G,k A L B,k J L B,k F F Q]), ([N J R S,P L O R,N E Q R,P I J Q,N O S T,N G I M,N E I M,N I J R,P I L O],[k A A G,k A A I,k D O G,k D R S,k J F B,k A A F,k D A K,k E A L,k E G K,k E M G,k I K E,k J F D,k B R Q,k D L O,k F D G]),
  ([N F Q R,N O S T,P R S T,P Q R S],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A O,k B O K,k J O M,k B F G,k D K Q,k D R O,k E B A,k A A F,k D J L,k B O L,k A J E,k I O K,k F Q A,k B L Q,k B L S,k E B T,k B M A,k J M Q,k I Q I,k D R T,k A J K,k B S A,k D B J,k B I B,k I Q B,k J D Q,k J D T,k A J J,k D K A,k A D O,k A D Q,k B G T,k D J G,k A L B,k A L D,k A T A,k G S G,k E T R,k I O O,k F F Q,k A D D,k A I D,k A L K,k J E E,k E O O,k F E L,k D A J,k I A F,k J O O,k E T G,k J A J,k B Q L,k E J E]), ([N A B D,P J K Q,N D F Q,N B D J,N G I L],[k A A A,k A A B,k A A I,k A A O,k B Q L,k B F G,k D R O,k B O S,k A K T,k B D F,k G I B,k A K M,k B S Q,k A K Q,k F Q F,k G Q M,k D M D]),
  ([P E I M,P B E G,P J K Q,N A D J,N D F Q,N G J L,N E I L,N A F K,P A B D,N B D K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k D R F,k A A F,k D A J,k E B D,k D J L,k A R D,k E G G,k A R Q,k G R G,k F L F,k G E B,k G K E,k B Q T,k A E Q,k F R B,k D D J,k D M D,k G Q M]), ([N E G I,P J K Q,P R S T,N G Q R,N A F Q,P A B D,N G I L,N D F Q,N M Q R,N B D I,P M O R,N J Q R],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k J O G,k A M S,k D E J,k D L I,k B T O,k D O B,k A L B,k G A L,k E B F,k A D K,k A M R,k A R E,k B D E,k A L A,k A D G,k D A J,k G A I,k G O M,k J O S,k J E G,k D O R,k B S K,k D L O,k G Q K,k B S E,k D D E,k A D E,k G A G,k B T K,k G S J,k F K G,k D O T,k J J G])
]
private def rs4 : List (List Lit × List Cid) := [
  ([N E I M,N B D I,N D F Q,N M Q R,P I L M,P E G L,N J Q R,N I J Q,P J K Q,N O R S,N I M O],[k A A I,k A A M,k D O F,k D F D,k I E I,k G B A,k E A J,k G O T,k J E F,k I D I,k D D T,k E A D,k G Q T]), ([N E I L,P E G I,N M Q R,N D F Q,P J K Q,P E I M],[k A A A,k A A B,k A A I,k A A M,k D K Q,k D A J,k A I M,k G O R,k G O T,k D S L,k I D G]),
  ([P J K Q,N A F Q,N D F Q,N O R S,P M O R,N E F Q,P R S T,P Q R S,N B F Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J M Q,k D I O,k D O B,k D R F,k D R O,k A A F,k B M M,k A L B,k G F Q,k B J F,k E B D,k G M A,k A R D,k D R T,k F F Q,k A E R,k J O R,k F O Q,k I I E,k A R R,k D A S,k F M A,k J O T,k A M M,k G I B,k I G I,k I G M,k D A E,k J E G,k D G O,k J Q A,k J Q B,k I D J,k A Q Q,k G O T,k A Q O,k G B B,k G A J,k B R F,k F Q K]), ([P E I L,N D F Q,P J M Q,N G I L,N F K Q,P F K T,P D E F,P D E K,P I L Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k G O Q,k I E R,k D R F,k D R O,k A A F,k B O T,k A G S,k E M A,k A R D,k E G G,k E I O,k I L G,k D B K,k G B F,k I L S,k B R F,k D G G,k D G T,k I E L,k F Q K,k G Q A]),
  ([N B D F,P B E F,N F K Q,P F K T,N G I L,N I Q R,N E I L,P E G J],[k A A A,k A A B,k A A O,k D O B,k D R O,k G B D,k G B E,k G B F,k D E J,k B Q T,k D G M,k E K L,k I E O]), ([P E I M,N B K Q,N O R S,N I J Q,N G I L,P F K T,N F K Q,N I Q R,N E I L,N E J M,P Q R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J O G,k B O Q,k D R F,k D R O,k A A F,k D A J,k D A O,k E B E,k B O O,k A R D,k E G G,k G J D,k A G Q,k B A L,k F Q D,k J L R,k I L S,k G J K,k D Q I,k J O Q,k D F I,k I L G,k F A L,k A F G,k D M J,k J Q F,k E I O,k B O S,k B Q D,k G I B,k B S Q,k D L K,k F Q F,k J D R,k G F R,k D Q Q,k G L S]),
  ([P Q R S,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J M D,k D K Q,k D O B,k D R O,k E B A,k A A F,k B F J,k E B D,k E B E,k B O K,k J O Q,k A J E,k F Q A,k E G G,k F Q D,k B O L,k E G J,k E R I,k F A L,k F E T,k F I E,k J A E,k B B L,k E D K,k J M Q,k D A A,k I I E,k J Q D,k B B M,k D R T,k D S G,k D A S,k B F O,k E B M,k J D S,k J D Q,k F B G,k F O L,k D J I,k E A D,k B A J,k J Q E,k A S M,k A O T,k F M I,k D A M,k G Q A,k J Q G,k D F D,k D O R,k G B E,k I L D,k D L O,k G I B,k B O S,k D A E,k E I O,k I B S,k A G S]), ([N F K Q,P B D F,P A B D,P I M Q,N Q R S,P D E K,P I L M,P E G O],[k A A A,k A A B,k A A J,k A A O,k J O G,k D K Q,k E A O,k E I B,k J D Q,k A J E,k I E Q,k J D S,k E G L,k A G S,k D J I,k E I L,k I O D]),
  ([N J K Q,P B D F,P A B D,P I M Q,N Q R S,P F K Q,P Q S T,P I L M],[k A A A,k A A J,k A A L,k E B O,k J D Q,k E I B,k A K S,k E R F,k J A Q,k E G L,k J D S,k F R S,k E J G,k D E A,k G T R]), ([P B D F,N I J Q,P Q S T,P A B D,P I L M,N D F Q,N Q R S,P E G L,P D E J,P I M Q,P D E K,P E G O],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J Q J,k D I O,k A A F,k E A O,k E G E,k E B D,k E B G,k A G Q,k D J L,k J Q K,k G R A,k I E M,k E J M,k F F M,k G O T,k A E R,k B L A,k I D I,k I E J,k E A A,k E A E,k J I J,k G Q T,k G T S,k D D T,k E J G,k J A L,k J A M,k J J F,k J E R,k E A L]),
  ([N D F Q,N E I M,P D E J,N G I L,P E G L,P Q S T,P A B D,P I L M,N Q R S,P D E K,P E G O,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k A Q F,k D O B,k D R O,k A A F,k E A O,k E G R,k G O M,k I F S,k J Q L,k G B E,k G B F,k D F A,k A G F,k J D R,k D I E,k G O T,k I D I]), ([N B D F,P J K Q,P E G I,N Q R S,P D E J,P D E F,P M O R,N G I L,N E I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B F G,k D O B,k D R F,k D R O,k A A F,k E G E,k E B D,k D B K,k B F F,k G B E,k G B F,k G I B,k A S G,k D F D,k A G F,k D G E,k D A E,k I Q E,k D I E,k I D I,k F D S,k F D T,k E B L,k E E D,k J I J,k I G J,k E G K,k F D D,k J I S]),
  ([P J K Q,P D F Q,P D E F,N Q R S,P E G I,P D E J,N G I L,N E I M,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J O G,k D R O,k A A F,k B O G,k A I T,k E B D,k D J L,k G I B,k B O F,k B O S,k D A E,k E G I,k J Q O,k E I K,k E J B,k A G S,k I Q G,k I Q M,k J I J,k I B S,k E A A]), ([N E I M,P E G I,N Q R S,P D E J,N G I L,P Q S T,P I L M,P D E K,P D E I],[k A A A,k A A B,k A A I,k A A J,k A A O,k A Q F,k D K Q,k D O B,k D R O,k E A O,k E G R,k E I B,k A G O,k A J E,k G I B,k B O S,k D A E,k D A G,k I F S,k J Q M,k J Q Q,k J D Q,k J D R,k J D S,k E G L,k D F A,k D J I,k G B E,k I Q F,k E J B]),
  ([P F K Q,P M Q R,P E I M,P B E I,P Q S T,P A B D,P B D F,P D E I,P K Q S,P K Q R],[k A A A,k A A L,k A A M,k E I K,k E R F,k J A Q,k B F J,k E B E,k G J K,k F R T,k E J G,k F O I,k G D Q,k E D L,k I A A]), ([N J K Q,P A B D,P Q S T,N Q R S,P I L Q,P E I M,N B D G,P E G L,N E I L,N G I L],[k A A A,k A A I,k A A J,k A A M,k A A O,k E F S,k A Q G,k D K R,k D O D,k E B O,k D A J,k E G R,k B F J,k E B E,k J D Q,k A J E,k G J D,k J D R,k E G L,k A Q L,k D F A,k D J G,k A Q J,k G B E,k D A T,k J Q S,k B A L,k G J K,k E I L,k E I O,k I O B,k I O I,k D Q T,k E D L,k E R M,k J A B,k F T F,k G M E])
]
private def rs5 : List (List Lit × List Cid) := [
  ([P B D F,P E G I,P Q S T,P I L M,N Q R S,P D E J,P D E K,P J K Q,P D E I,P E I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J O G,k D R O,k A A F,k B O G,k F F M,k E B D,k E B G,k G I B,k B O F,k B L A,k B O S,k E G I,k E I K,k G J K,k I Q M,k E J B,k G O R,k G O T,k D S M,k I D G]), ([P E G I,N G I L,N E I L,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B F G,k D K Q,k D O B,k D R O,k A A F,k D A J,k E A O,k E G E,k E I B,k A K S,k E B D,k B F F,k A J E,k G I B,k D O J,k A I M,k A I O,k A G M,k A D T,k B O S,k D A E,k D A G,k J Q R,k I F R,k F D R,k J Q T,k J R A,k D B F,k G B E,k G B F,k D F B,k D G E,k D G J,k I Q Q,k I D G,k F D S,k F D T,k E B L,k E E D,k J I J,k I G J,k E F J,k F D D,k J I S]),
  ([N B D F,P J K Q,N Q R S,P B E G,N E I L,P I L S,N G J L],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D O B,k D R F,k D R O,k A A F,k E G E,k E B D,k D B J,k G B D,k G B E,k A R D,k G I D,k A S E,k D M D,k B Q T,k A E D,k I Q Q,k F K D,k F K E,k F Q E,k D D J,k E B L,k J I J,k G Q M,k E G K,k E O D,k J I S]), ([P E I M,P A B D,P J K Q,N G J L,N E I L,P B E G,N Q R S,P B D F,P M O R],[k A A A,k A A I,k A A J,k A A L,k A A M,k J O G,k D A J,k B M M,k A L B,k B F J,k E B D,k E I K,k A L A,k B F I,k G J K,k A Q D,k E R B,k I Q M,k E J B,k G O O,k E E D,k E K B,k E O I,k J O S]),
  ([P K Q R,P I M Q,P I O Q,N E G I,N G I L,P Q S T,P J K Q,P B D F,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A O,k B J K,k D L I,k B F G,k A A F,k A L B,k G T S,k D J L,k G M A,k B J J,k A R E,k B F F,k A L A,k E J G,k I Q G,k F J E,k F K E,k D L J,k E K B,k J A L,k J A M,k E J B,k A K O,k F J I,k A E Q,k D D E,k G Q K,k G Q L,k D L O,k D L S,k J E S,k J G B,k E G K]), ([N D F Q,N B D J,P D E K,N K Q R,N G I L,N Q R S,P G I K,P D E I],[k A A A,k A A B,k A A G,k A A J,k A A M,k E E D,k B D D,k D O B,k A A F,k E G E,k E B D,k E B F,k G O O,k G Q J,k A R E,k G O M,k F J F,k J I J,k B K T,k D D E,k E D S,k D O I,k D J B,k E G K,k E G L,k A E K,k J I S,k G F J,k F L A]),
  ([P A B D,N G I L,N Q R S,P Q S T,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R B,k B F G,k A A F,k D A J,k B O G,k E F O,k E G R,k A K S,k E B D,k E B G,k D J L,k D E J,k D L K,k D L M,k B D F,k B F F,k B O F,k A I O,k J D R,k D L J,k E G I,k E J M,k F F M,k J R D,k B L A,k B L K,k J R E,k B M S,k E B R,k D O S,k D O T,k J R F,k B I M,k J I J,k J R G,k E G K,k E J B,k E J E,k I O L,k I O Q,k J A G,k D L S,k J G D]), ([P J K O,P A E G,N A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k D R F,k A A F,k E B E,k A R D,k E G G,k B K Q,k E S O,k F K D,k F Q F,k D M D]),
  ([N K Q R,P B D F,P M O R,P D E L,P K O S,N Q R S],[k A A A,k A A G,k A A M,k A A O,k A A F,k B F J,k E B D,k E B F,k J I J,k B K T,k D Q K,k E D I,k E G K,k E G L,k G J E,k J I S,k G Q E,k I Q K,k E S K]), ([N G I L,N E I L,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k J R B,k J R I,k D R F,k A A F,k B O G,k E G R,k B S Q,k D L K,k B Q D,k B Q F,k A R D,k B O F,k J R J,k J D R,k E G I,k E B L,k J R K,k E S Q,k F K E,k F Q F,k D M D]),
  ([N E I L,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J R L,k D O B,k D R F,k E A T,k A A F,k D A J,k E G R,k E I B,k B F J,k E B D,k E B E,k A R D,k D O J,k F J O,k B D O,k F J L,k I K J,k J B G,k B T D,k D F A,k D O M,k E G L,k B A L,k F A I,k F O I,k I M B,k F Q S,k G B E,k J I I,k F J S,k E D L,k E M T,k F K E,k D O S,k F K Q,k G K M,k E B O,k G K B,k J Q S,k G D B,k B Q G]), ([P E I M,N D F Q,P B D F,N A B D,P Q S T,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J R M,k B F G,k D R F,k D R O,k A A F,k A A R,k B O S,k B O T,k B Q E,k D R B,k E F O,k E G R,k E I B,k E B D,k E B E,k E B G,k A R D,k E B T,k G I B,k G I J,k G O Q,k G O R,k G O S,k G R G,k E F D,k E F K,k B R A,k G K R,k F M J,k E E M,k B L A,k F B E,k F O I,k J J J,k G E I,k G J K,k I K K,k F A K,k E S E,k I L E,k I L R,k I O G,k B S R,k D M G,k G M R,k F Q F,k G E Q]),
  ([P M Q S,P L Q R,P F J L,P D E O,P E O Q,P A E I,P B D L,P B D J,P Q S T],[k A A A,k A A B,k A A G,k A A M,k B F G,k D O B,k E A S,k A A F,k E B E,k F O T,k E B T,k F B E,k F O I,k J J J,k G O D,k G E Q,k G E S,k G E G,k G M R,k F Q J,k I O G,k E K S]), ([N D F Q,P G J K,N A B D,P K Q S,P Q S T,P B D F,N Q R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k F O O,k J R M,k J R O,k B F G,k D O B,k D R F,k D R O,k A A F,k B O S,k B O T,k B Q E,k D R B,k E I B,k A Q E,k A R D,k E B T,k G I B,k G I J,k G O Q,k J D S,k E F D,k B T E,k D L O,k F Q G,k F S J,k J R Q,k D O S,k D Q M,k G Q K,k I L D,k F K K,k B Q G,k F A K,k G I S,k G D B]),
  ([P G J K,P K Q S,P R S T,P B D F,P F Q R,P Q S T,N A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J Q I,k B F G,k D R F,k D R O,k A A F,k B O S,k B O T,k E B G,k E F O,k E G R,k J R M,k J R R,k A R D,k E B T,k G I B,k G I J,k E S L,k G G S,k B B E,k B A Q,k B B F,k I K K,k I L E,k I L R,k B S R,k D M G,k E Q J,k F R O,k E B R,k E L O]), ([N J K Q,N A B D,P Q S T,P R S T,P B D F,P F Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J Q I,k D R Q,k E B O,k B F G,k A A F,k B O S,k B O T,k B Q E,k E B E,k D R B,k E F O,k E G R,k E I B,k J R M,k J R S,k E B T,k G I B,k J D R,k J D S,k G I J,k D M D,k J B M,k D L K,k D L O,k A T G,k B S R,k J B G,k J B K,k J B L,k F Q F,k E F D,k E F K,k F M J,k E E M,k F B E,k F M S,k F O I,k J J J,k G E Q,k G E S,k G M T,k G M R,k F Q I,k G E F,k I O G,k E K S])
]
private def rs6 : List (List Lit × List Cid) := [
  ([N A B D,P B D F,P R S T,P K Q R,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J Q I,k B F G,k A A F,k B O T,k B Q A,k B Q E,k E B D,k D R B,k J R M,k B F F,k E B T,k G L T,k A Q A,k F D M,k B F M,k E D S,k A T Q,k A T O,k J R T,k A S S,k E S Q,k F D T,k G T S,k E R T,k B Q L,k I D J,k E S M,k G J T,k E E J,k I T I]), ([N F K M,N B D G,P Q S T,P F J Q,P B D F,P A B D,N D F K,P K Q R,P I O Q,N G J K,N D F Q,N E F K,P E I L],[k A A B,k A A G,k A A I,k A A L,k D J S,k I B T,k B T K,k D S Q,k A A F,k A J F,k A T S,k B G O,k D R J,k D R T,k E E J,k A R I,k G I Q,k I B F,k D D G,k D A B,k J B M,k G I M,k E O I,k G T S,k D M O,k A D E,k E J F,k E J G,k G J R,k J A L,k B S I,k J J F,k I S T,k E F B]),
  ([N I L M,N E G I,N G J K,P K Q R,N B D J,P B D F,P R S T,N Q R S,N D F Q,P F K M,N M Q S],[k A A B,k A A G,k A A L,k A A M,k E E M,k B E A,k A A F,k D S T,k B G O,k D T J,k E E J,k B G M,k G R B,k I T I,k D L O,k A F A,k E S M,k D E E,k G T S,k I A B,k J B L,k E F K]), ([N E G I,N B D J,P E I L,P K Q R,N G J K,P B D F,P R S T,N Q R S,N D F Q,P F K M,N M Q S],[k A A M,k J S D,k J B G,k A M R,k A M S]),
  ([N J K Q,N G I L,P B D F,P A B D,N M Q S,N Q R S,N B D J,P F K Q,P Q S T,P I L M],[k A A A,k A A J,k A A M,k J Q K,k E B O,k E G R,k B F J,k D S M,k E F K,k J A Q,k J D R,k E D L,k E J G,k D G G,k I A A,k G D S]), ([P D F R,P F K M,P K O S,P B D F,P A B D,P R S T],[k A A A,k A A G,k A A M,k E J F,k E J G,k A A F,k E B D,k B A I,k I T I,k J A O,k E G K]),
  ([P I L M,N M Q S,P A B D,P B D F,N Q R S,N B D J,P F K Q,P Q S T,N J K Q,N G J K],[k A A M,k J S F,k J B G]), ([N B D J,N G J K,P F K Q,P Q S T,P B D F,P K Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k B B D,k E R T,k F O L,k J S A,k B E A,k D G O,k A A F,k A D O,k A D Q,k D T A,k D J L,k B B B,k E F O,k E G E,k E I B,k J R M,k A E K,k D T J,k E T O,k A S R,k E J B,k G R A,k J S B,k D T B,k F O I,k J S G,k J S E,k G T A,k G T S,k I G L,k J D S,k J S I,k D D G,k D R T,k E E M,k G I K,k G R B,k F M J,k G D I,k E F K,k D G J,k G Q K]),
  ([P B D J,P F K Q,P Q S T,P A B D],[k A A A,k A A L,k E J M,k F R T,k E B O,k E R F]), ([P L M Q,P G I L,P G J K,P J Q R,N D F R,N D F Q,N E F Q,N A F K,P A B D,N Q R S,N G K Q,N I M O,N D F K,N B D J,P E I L],[k A A A,k A A B,k A A G,k A A I,k B F G,k D R F,k A A F,k A R D,k E B T,k F K K,k G R B,k A F A,k G D G,k G D I,k D E E,k D F D,k D G J,k G M M,k I A B,k F R R,k E F K,k D D J,k I G K,k G T J,k D A B,k I F F,k G I E]),
  ([N I L M,N D F K,N E F K,P F G M,P Q S T,P G J K,P J Q R,N D F R,N D F Q,N E F Q,N A F K,P A B D,N Q R S,N G K Q,N I M O,N B D J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k J R M,k E A T,k A A F,k E F O,k E G R,k E B E,k D R T,k G R F,k J S L,k A J Q,k E E M,k D K A,k F L S,k F O I,k A T R,k G I O,k I B F,k D A L,k D A B,k I F Q,k G J J]), ([P F K Q,P B D F,P Q S T,P K Q R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B B D,k E R T,k F O L,k J S A,k D I O,k D R F,k E B A,k A A F,k A D O,k A D Q,k B F J,k E B E,k D J L,k B B B,k E G R,k E I B,k J R M,k A A T,k J S K,k A R D,k B A A,k E T O,k B A K,k E J B,k A B E,k A E R,k J S J,k A R Q,k E I Q,k G O E,k G O F,k F K E,k D K A,k A L K,k B F O,k E B O,k J D R,k J D S,k A R I,k E D S,k B B F,k E R F,k F L K,k J A Q,k D D T,k A S A,k B B E,k E J G,k E Q G,k J S M,k G J S,k G Q T,k F O I,k E G L,k E D L,k J S F,k F K Q,k I D K,k I D B,k D A B,k G I E]),
  ([N E G I,N I L M,P B D F,P A B D,P Q S T,N G I O,N B D J,P M Q R,P E I L,N G J L,N F K L],[k A A A,k A A G,k A A I,k A A M,k A A O,k A O B,k A A F,k E B E,k A O A,k D T J,k D A L,k G I J,k G I O,k G I S,k F M J,k E I O,k A E M,k E E M,k I T Q,k D D G,k E R M,k J A B,k J G F,k F T F,k D M A,k G M F]), ([P G I L,N B D J,P A B D,P B D F,P Q S T,N Q R S,N F K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J R M,k J M E,k B F G,k D R F,k D R O,k E B A,k I L B,k A A F,k A D O,k A D Q,k E A O,k E F O,k E I B,k E B D,k A R D,k B A B,k E F D,k E B T,k I L E,k I L T,k I K J,k I K K,k J S Q,k G B J,k G I B,k I B F,k A D R,k D A G,k J M F,k D D G,k E I L,k E I O,k F R M,k G I K,k E L L,k A T G,k I O G,k A T F,k D T M,k G E R,k I T T,k I E T]),
  ([N B D J,P A B D,P B D F,P Q S T,N Q R S,N F K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J R M,k J O G,k J S R,k D I O,k D R F,k D R O,k A A F,k A D O,k A D Q,k D R M,k E A O,k E G R,k E I B,k B F J,k E B D,k E B E,k A M R,k A E R,k D R T,k G B I,k B A R,k E J A,k J D R,k I L T,k A M S,k J D Q,k I B K,k A J S,k D D T,k G I B,k E G L,k A S K,k A L E,k G J I,k G J S,k D A G,k G K O,k E I L,k E I O,k I E T,k I O I,k I T T,k E D L,k D S I,k E R M,k J A B,k F T F,k G M I]), ([P I L M,P A B D,P B D J,P Q S T,N F K R,N Q R S,N F K Q,N D K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R M,k J O G,k B F G,k A A F,k A E B,k E F O,k E G R,k E I B,k E J R,k F R T,k B F J,k E B D,k E B E,k G K R,k J D Q,k E B T,k A G Q,k J D R,k E R B,k A E A,k D A L,k E G L,k G K S,k I B O,k I K J,k D D T,k I G D,k I O I,k J G T,k E D L,k D S I,k E R M,k G O B,k F T J])
]
private def rs7 : List (List Lit × List Cid) := [
  ([P B D F,P K Q R,P R S T,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J Q I,k J S A,k J S O,k B F G,k D R O,k A A F,k E B D,k E B E,k E A O,k E F O,k J S S,k I L A,k E B T,k A E B,k A E T,k E J O,k E J R,k F R T,k E D S,k E J S,k E J T,k E B R,k J F S,k A J I,k E K E,k E R G,k D K A,k I A E,k J S T,k D R T,k J M E,k I O J,k E E M,k E R M,k J I B,k F T J,k A Q R,k D B B,k A J A,k I G E,k I G F,k D A G,k D A L,k G I B,k G M S,k D M A,k D Q B,k I M Q]), ([N L M Q,N I L M,N B D F,N Q R S,P Q S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B G R,k D S A,k E E M,k B F G,k D R F,k D R O,k E A S,k E A O,k E F O,k E G B,k E G R,k E B E,k E B G,k D B J,k D B L,k E F D,k E D A,k A R D,k G B F,k E R M,k F G A,k F I S,k F O I,k J J J,k B L A,k I K Q,k I D Q,k A T S,k D B R,k I K K,k B T S,k F E R,k I L E,k I L R,k B R I,k B T L,k D G S,k D M G,k A B O,k F Q O,k G B D,k F T R,k E M Q,k F T T,k D E L,k I O G,k D D D,k G I B,k I B F,k D I T,k D A G,k I T T,k I G B,k E M A,k G K S,k F Q K]),
  ([N F K M,P F K Q,P K Q R,N B D F,P Q S T,N E F K,P G I M],[k A A A,k A A B,k A A G,k A A O,k D B R,k B S O,k I B R,k B F G,k D R F,k A A F,k E M K,k F E R,k A R D,k E B T,k A B Q,k E B O,k I D A,k F K E,k B R S,k D M D,k F D T,k G B D,k D F F,k B Q R,k F Q M]), ([P E G J,N A D F,P K Q R,P D E J,P I M Q,P G I M,N E G I,N D F K,N B D F],[k A A B,k A A I,k A A O,k D A B,k G B D,k G I E,k B Q R,k J B L,k F Q M,k F D T,k D F F]),
  ([N A D F,P E I M,P Q S T,P I M Q,N D F K,P K Q R,N G J L,P D E J,P G I M,N E G I,N B D F],[k A A A,k A A B,k A A G,k J T E,k D L I,k B D T,k E Q O,k B S S,k D M D,k A R E,k A D A,k F R L,k F K E,k B S F,k I F J,k E B O,k F F K]), ([N I L M,P K Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J Q I,k J T A,k B F G,k D O B,k D R F,k D R O,k E A S,k A A F,k E B D,k D J L,k E I B,k J R M,k A E F,k B Q F,k D B J,k J T B,k B F F,k G B E,k A R D,k G B F,k G I D,k B G O,k D R T,k E B T,k E E J,k A R Q,k D G E,k A E D,k B G M,k F G O,k F K K,k F M J,k I L Q,k F L D,k F J I,k D F D,k D G J,k B T S,k E F K,k D D L,k B F M,k F B M,k E D S,k J T D,k E R B,k F E M,k I S M,k I T I,k F D E,k I G K,k I I B,k D A M,k J T F,k E O E,k E O F,k G T K,k G T S,k J S L,k J B L]),
  ([N E G I,N B E G,P J M Q,N D F K,N Q R S,P I L M],[k A A G,k A A I,k A A M,k D E G,k D E J,k D A B,k A R E,k F J L,k J B G,k E G L,k G I E,k F K Q,k D E Q]), ([N D F K,P K Q R,P I L M,N Q R S,P Q S T,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J R M,k D B Q,k D B R,k D B S,k D D A,k B F G,k D O B,k D R F,k D R O,k E A T,k A A F,k E G R,k E I B,k A J F,k B F J,k E B D,k E B E,k I D J,k B B B,k A R D,k G B F,k G I D,k E B T,k F G T,k B A G,k F O I,k A R Q,k A E D,k B T T,k E D L,k F L F,k F B T,k I D D,k G B Q,k J T I,k A M M,k I D K,k I D L,k B R F,k D G G,k D D J,k I G T,k J D R,k E M D,k F D T,k F F E,k F Q K,k D G O]),
  ([P K Q R,P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J Q I,k J T A,k J T G,k D R F,k D R O,k E B D,k E G R,k E I B,k J R M,k D B J,k J T J,k G B F,k A S E,k F E M,k I B T,k I K J,k D G G,k F G J,k I L M,k B T R,k F B M]), ([P Q S T,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J Q I,k J T K,k B F G,k D R F,k D R O,k E A T,k A A F,k B F J,k E B D,k E B F,k D J L,k B O G,k E G E,k E G R,k J R M,k E B M,k A R D,k J I I,k J I J,k B K T,k B O F,k B J F,k E D E,k D J B,k E A A,k E D I,k E E J,k E G K,k E G L,k E G I,k F K M,k I D J,k J K Q,k F D O,k F J L,k G F D,k I G S,k F B J,k B O T,k A M R,k A I E,k I B O,k F A B,k I Q K,k A D R,k E J B,k E M D,k F D D,k D D J,k G B F,k J I S,k B R F,k E B L,k F D S,k F F D,k F Q K,k D G O]),
  ([P D F K,P K Q S,P L O Q,P F I L,N B G I,P I L M],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k D G D,k A A F,k E B D,k A R E,k E G G,k F E M,k I K J,k B R F,k D G G,k I L M,k J D R,k E M L,k F K F,k F Q O,k D G O]), ([P I L O,P F R S,P R S T,N B E I,N E F R,N E F Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k J T L,k A A F,k E B D,k B O O,k B O I,k B O Q,k E G S,k B O J,k I G T,k J D R,k E G K,k B Q T,k J I J,k G T S,k I J Q,k E O F,k D F F,k F Q M]),
  ([N A D F,N E K M,P I L M,N I L O,P A B E,N D F K],[k A A A,k A A B,k A A O,k F R K,k D I O,k G E D,k F Q Q,k B R M]), ([N B D F,P I L M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k B F G,k D I O,k D O B,k D R F,k D R O,k E A T,k A A F,k B F J,k E B D,k E B F,k D B I,k D B J,k D B L,k B O O,k B F F,k G B E,k A R D,k G B F,k E G G,k A S E,k B O I,k B O Q,k E G D,k E G S,k J J T,k A R Q,k D G E,k B O J,k F J D,k E G I,k F L F,k E G K,k E D R,k J I J,k I Q R,k F J I,k E E E,k J T M,k D B Q,k D B R,k D B S,k E R A,k F G T,k F O J,k I T I,k B A G,k B T T,k E D M,k F B T,k F D F,k A M L,k I J T,k J T O,k D F A,k D G G,k I D D,k I D J,k I D K,k G B Q,k G B R,k D A B,k B Q R,k J T I,k F S E,k J T Q,k D F J,k E M S,k E O F,k G D L,k G T F,k B R M,k F Q L]),
  ([P E I L,P M Q S,P I L M,N I L O,P I O Q,N D F R,P D E G,P J M R,P B D F,P F S T,N A F K,P M Q R,P D E K,N E G J,N D F M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k B G K,k I D B,k G K K,k D I O,k D M D,k D R F,k E B D,k E F I,k B E O,k A E A,k B O T,k D A L,k B D B,k A R D,k B E M,k D D T,k A R G,k F K Q,k G T B,k F L F,k I G F,k I F Q,k G K G,k I D D,k G T F,k G T M,k F R R,k F S E,k G D O,k F Q L,k B R M]), ([N J M Q,P J M R,N B F R,P E O Q,P A E I,N A F K,P D G K,P B E I,N D F R,N E G J],[k A A A,k A A B,k A A I,k D M K,k D O B,k G T I,k G B G,k F R R,k B Q E,k F Q G,k G M T,k G G O])
]
private def rs8 : List (List Lit × List Cid) := [
  ([P G I L,N I L O,P R S T,P I L M,N D F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T L,k B G K,k J T R,k D O B,k D R F,k E A T,k F J L,k F J M,k I K F,k I K J,k B F J,k E B D,k E B E,k E B F,k J B G,k B O O,k E F I,k A D O,k A R D,k E G O,k F O J,k D R D,k E F Q,k E G M,k J J T,k E R B,k F A I,k I M B,k A R Q,k I T J,k D Q O,k E D M,k E E T,k A D J,k A G D,k E S I,k E T S,k F L F,k B B T,k E S M,k F A A,k G K M,k I D K,k B B R,k I J S,k D A B,k D A R,k G I E,k J T S,k A Q L,k B T D,k D F A,k A Q J,k F Q J,k F R G,k D A T,k E L F,k B R E,k G K F,k J T T,k F K Q,k I A A,k G K D,k G D R,k G D B,k F R T,k B Q G]), ([N D F R,P J M Q,P I L M,N D F K,N I L O,P R S T],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A O,k J T L,k J T R,k K A A,k D R O,k E A T,k A J F,k A K S,k B O O,k A D Q,k B D R,k D G G,k D L K,k D S F,k B O Q,k E A Q,k J M F,k B D Q,k G B B,k G I B,k J I O,k B O S,k D A G,k G T O,k G T S,k I E Q,k B F M,k I F T,k J D Q,k B B D,k E D S,k G T E,k E G L,k B K I,k E B R,k J D T,k I A A,k E R G,k A D J,k F R S,k F R T,k F R I,k D D T,k B R L,k G J I,k G D T,k F M T,k E A F]),
  ([P D F R,N I L O,P I L M,N D F K,P R S T],[k A A A,k A A B,k A A I,k A A L,k A A O,k A K D,k J T R,k K A A,k D I O,k D R O,k E B B,k D L K,k D S E,k G I B,k B K O,k B O S,k E J G,k J S G,k J A R,k G J S,k E B R,k D D T,k E J O,k A E R]), ([N I L O,N D F K,P R S T,P I L M],[k A A A,k A A B,k A A I,k A A J,k A A M,k A A O,k J T L,k K A A,k K A D,k D R O,k B F J,k E B F,k B O O,k D G G,k D L K,k K A B,k E A Q,k G B B,k G I B,k D A G,k I G E,k G J L,k G T F,k F O J,k E D M]),
  ([N D F K,P I L M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J T L,k J T R,k K A E,k B F G,k D R F,k D R O,k A A F,k A J F,k E B D,k B O O,k A D Q,k B F F,k A R D,k B O I,k B O Q,k E G S,k J M F,k B O J,k F J O,k J D R,k E G K,k J I J,k E O I,k F K E,k G T S,k B T K,k E S M,k A D E,k I T B,k I T I,k B S E,k E E E,k J I T,k F F A,k E A B,k D L J,k I B S,k G I B,k D A E]), ([N J M Q,N I L O,P I L R,P A B D,P B D F,N F K T,P R S T,P E I M,N D K R,P D E J,P E G O,N E J Q],[k A A A,k A A I,k A A J,k A A M,k J T L,k A Q R,k B F J,k E B F,k B O O,k D B B,k E A Q,k A I S,k I G E,k I A D,k E D M,k E R O,k J A D,k F T F,k F T I,k G R T,k D D T]),
  ([P I L M,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k J T R,k K A F,k B F G,k D K Q,k D R O,k A A F,k E B D,k B O O,k A E I,k G B M,k A J E,k E B T,k E G G,k E R S,k B O I,k B O Q,k E A Q,k E F Q,k E G S,k E T I,k I K J,k B O J,k E G K,k J I J,k E R T,k I L A,k I L E,k J O G,k E D S,k E E A,k J D Q,k J D R,k E G L,k B D Q,k D G G,k D J G,k D L K,k G B B,k G I B,k A G Q,k G K S,k A D T,k B O S,k D A G,k D D O,k E I L,k E I O,k I E M,k I G B,k J Q J,k I O A,k A T Q,k I Q O,k B K A,k I F S,k I T S,k E K E,k B K B,k I A E,k D S J,k K A G,k B K K,k I O I,k B K L,k G J G,k E A F]), ([P E G O,P D E J,P R S T,P L M R,P A B D,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J T L,k K A I,k A A T,k B F G,k D R O,k E A S,k E A T,k A A F,k A D O,k A D Q,k A I T,k E B D,k E B G,k A G Q,k B O O,k B F F,k B G O,k D R T,k E B T,k E E J,k E E K,k A B E,k B O I,k B O Q,k E A Q,k E F Q,k B D J,k F E F,k B K S,k J I Q,k B O J,k I E M,k A L M,k F J I,k E F B,k D L B,k B F M,k E E A,k I Q S,k E J B,k G O L,k D A B,k D A E,k I B E,k I B G,k E Q R,k I O E,k F R J,k E I L,k A G S,k I B F,k A T R,k E Q T,k I T G,k J S G,k F R T,k F S F,k E L F,k E Q I,k G T A,k G T T,k G G R,k I J O,k I G L,k G D I,k D I E,k B R I,k A B G,k F S K,k F S B,k G T G,k A F S,k D F M]),
  ([P E G L,N B D J,N J K Q,P D E G,N D F K,N D J L,P I O Q,N G J L],[k A A A,k A A O,k G D F,k A O J,k D R Q,k G I E,k G I B,k J B M,k D E L]), ([N B E G,N D F K,P D E G,P I O Q,N J K Q,N G J L],[k A A A,k A A O,k D E O,k D R Q,k G I E,k G I B,k J B M,k D E L]),
  ([P D G J,N B E I,N D F R,N D G L,P L M R,N E G J,P L O Q,P I O Q,P G J K,N A F K,P J Q R],[k A A G,k A A I,k F S G,k G T J,k A A F,k I F G,k I F I,k B R A,k D A T,k F S L,k G T G,k D F M]), ([N A F K,N E G J,N D F R,P D E J,P L M R,P A B D,N D G L,P R S T,P G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T L,k K A I,k B D B,k B F G,k D R F,k A A F,k F R T,k E B D,k B O O,k A R G,k A R D,k B G O,k D O J,k E B T,k E E K,k B O I,k B O Q,k E F Q,k E G S,k F K L,k G T T,k J I Q,k B O J,k D M G,k A F A,k G D G,k F K E,k E F B,k D E E,k J G L,k K A M,k D D J,k G I S,k F R R,k D A L,k G S I,k I G A,k F L L,k G T E,k E B R]),
  ([P A F K,P F K R,P D E J,N D F K,N D F R,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k E R G,k J T L,k K A F,k E A T,k A A F,k E B D,k E B R,k B O O,k D O J,k E E K,k G T E,k E F Q,k E G S,k J I Q,k E R A,k G T S,k G I O,k I G A,k D A L]), ([P E I O,N D G L,P D E J,P L M R,P A B D,N D F R,P R S T,N A F K,P B E G,P A B F,N E G O,N E F K],[k A A A,k A A G,k A A J,k A A L,k A A M,k J T L,k K A I,k A O A,k A A F,k E B D,k B O O,k E E K,k E F Q,k J I Q,k I E S,k G T S,k E K R,k J B M,k G D D,k K A O]),
  ([P G L M,N E F K,P D E J,P L M R,P A B D,P R S T,P A B F,N E G O,N D F R,N D F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T L,k K A I,k G T L,k B F G,k D R F,k E A S,k A A F,k D A G,k A J F,k E B D,k B O O,k B D M,k A R D,k B G G,k D O J,k D R J,k E B T,k E E K,k B O Q,k E F Q,k E G S,k B D K,k A R I,k F K L,k G T T,k J I Q,k I M S,k F J I,k G T S,k K A Q,k B F M,k K A L,k A D J,k F R T,k E D S,k K A R,k G D G,k D A L,k B R A,k G I S,k F R F,k D M D,k K A M]), ([N D F K,N D F R,P D E J,P L M R,P R S T,P A B F,N E G O,P A B D,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k J T L,k K A F,k J M F,k B F G,k D R F,k E A S,k A A F,k D A G,k E B D,k B O O,k K A S,k A R D,k E B T,k E E K,k E F Q,k D M O,k F K L,k G T T,k J I Q,k G I M,k G T S,k E Q T,k K A K,k F R T])
]
private def rs9 : List (List Lit × List Cid) := [
  ([N F K R,P D E G,P L M R,P F G L],[k A A A,k A A B,k A A G,k A A O,k I M S,k B F G,k A A F,k D M O,k E B T,k G I I,k I O E]), ([P D E J,P A B D,P R S T,P L M R,P B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k K A I,k A A T,k K A J,k B F G,k D K Q,k D R F,k E A T,k A A F,k A D Q,k E B D,k E B G,k D J L,k B O O,k D A G,k B F F,k A J E,k A R D,k B G O,k D O J,k D R J,k D R T,k E E J,k E E K,k B O I,k E F Q,k B G M,k A R I,k B D J,k B K S,k J I Q,k J I T,k B O J,k D J I,k K B A,k F J I,k E F B,k A R K,k E I L,k B F M,k K A T,k E E A,k E J F,k E J G,k J S G,k I S S,k I T A,k I T B,k I T G,k J A R,k G J J,k G I O,k E B R,k B T A,k D A L,k A O A,k I F G,k J B M,k E Q J]),
  ([P A B D,P B D F,P L M R,P R S T,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A T,k J T L,k K A I,k K B B,k B F G,k D R O,k A A F,k A D O,k E B D,k B O O,k D A M,k G B B,k B G O,k E B T,k E E J,k E E K,k A B E,k G A T,k B G M,k I J R,k J I Q,k I B Q,k D G J,k E Q I,k I T F,k I T I,k E F L,k I D A,k I L D,k E O T]), ([N F R S,P F J L,N I L M,N Q S T,P J M Q],[k A A A,k A A B,k A A G,k B F G,k A A F,k E B T,k A T G,k I T D,k I T F,k E E R,k B O D,k B O B]),
  ([P I M Q,N D K Q,N B F K,N A B D,N J K Q,P G I M,P D G J],[k G R O,k J B L,k B Q G,k G D B]), ([P G J K,N D F R,P L M R,P E I L,P B E I,P D G J,N B F K,P D E G,N D F K],[k A A A,k A A B,k A A G,k G D B,k G I E,k B F G,k D I O,k A A F,k G D E,k A F R,k E B T,k G T L,k F A D,k D M O,k A O G]),
  ([P B D F,P L M R,P R S T,P J M Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k J T L,k K A I,k K B D,k B F G,k D R F,k D R O,k E A S,k A A F,k E B D,k B O O,k A A R,k B O S,k B O T,k B Q E,k A R D,k E R R,k B G O,k D O J,k E B T,k E E K,k B O Q,k D R D,k E F Q,k G I B,k B G M,k G I F,k G I J,k F K L,k J I Q,k D L O,k K B A,k F A F,k I Q I,k K B E,k G I S,k E S M,k A K B,k A K G,k G T S,k G T T,k G I O,k G O S,k B Q L,k F A G,k B R A,k K B G,k D M D,k J B L,k J B M,k E F K,k B S R,k F M J,k F Q I,k G O D,k E L F,k G G M,k G G Q,k J D D,k F S I,k D M O]), ([N J K Q,N B E G,P F R S,P R S T,P F J L,N B G I,P L M R,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k J T L,k K A I,k D G Q,k D G D,k B E A,k D S Q,k A A F,k B O O,k D G F,k B G O,k D T J,k B O Q,k E A Q,k E F Q,k E G S,k B G M,k F G Q,k I O E,k J B M,k J B Q,k D G J,k B T S,k B R I,k D E L,k D E T,k J B L,k F D F,k F Q O,k G I B,k I B G,k E F K,k A M F,k I J O,k I J R,k E O F,k D A G,k F M J,k I B F,k D I E,k D A M,k I G G,k E Q T,k G T G,k F S F,k F S K]),
  ([N G J K,P F R S,P R S T,P L M R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k J T L,k K A I,k B E A,k D M D,k D R O,k A A F,k D S T,k D B J,k B O O,k G B D,k G B F,k D R T,k D T J,k E E K,k K B J,k F G Q,k J I Q,k B T S,k G T S,k F D F,k E O F,k I J Q,k D F F,k I B G,k F Q M,k B Q R]), ([P E G J,P L M R,N E F R,N B D F,P G J K,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A O,k A O E,k I J L,k B F G,k A A F,k D B J,k A O D,k E B R,k E B T,k F I K,k I J R,k I O E,k D A M,k E R G,k F E S,k F S F,k G B T,k G I E,k A G J,k B R Q,k D I E,k I J O]),
  ([P D F R,P F K R,P R S T,N B D F,N J K Q,N E J L,P F R S,P B E G],[k A A A,k A A G,k A A J,k A A O,k J T L,k A K J,k E O F,k D O D,k D R Q,k B Q F,k B O O,k A K I,k G B E,k G I D,k E F Q,k E K J,k F Q E,k B R A,k B R B,k I G A,k G B R,k G G L,k F E S,k E B R]), ([P L M R,P J M Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k K A I,k K B I,k B F G,k D O B,k D R F,k D R O,k A A F,k E B D,k B O O,k D B J,k B F F,k G B E,k A R D,k G B F,k G I D,k E B T,k E E K,k B O Q,k E F Q,k E G S,k K B E,k D G E,k A E D,k F G Q,k F K L,k I O E,k J I Q,k K B K,k B T S,k D D J,k F J I,k F K E,k F D F,k B F M,k I J R,k K B L,k E D S,k D A M,k A O G,k D E O,k D M O,k K B M,k A K B,k G T L,k K A Q,k K A M]),
  ([P J M Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k K A I,k K B O,k B F G,k D K Q,k E A S,k E B F,k D J L,k B O O,k B I D,k D O K,k D S B,k E E O,k E D B,k A J E,k E F Q,k B I A,k F I T,k J J S,k D J J,k A Q S,k B K J,k A R K,k I B I,k F M T,k J I D,k F L T,k B T Q,k A T G,k B F D,k F B K,k G I J,k I B E,k D A L,k D A B,k I F Q,k G J B]), ([N F J L,N F K M,P L Q R,P I O Q,P F G L,N J M Q,P G I L,N E F J,P E I L,N E F L],[k A A I,k A A O,k I B E,k A L O,k D B J,k G I J,k D A B,k D A M,k B O T,k D A L,k G I I,k I G F,k I F O,k G J L,k I M T,k E I L]),
  ([N A B D,N J L Q,N B K M,P E O Q,P A E G,P E G J],[k A A A,k A A B,k A A G,k A A I,k F Q F,k B F G,k A A F,k B Q E,k E B T,k G M R,k G E Q]), ([P D F K,P B D F,P M R S,P R S T,N E J L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B O E,k J T L,k K A I,k K B Q,k D R F,k D R O,k A A F,k D A M,k B F J,k E B D,k E B F,k B O O,k A R D,k D O J,k D Q E,k D R J,k D R T,k A G Q,k B G E,k E R S,k E R O,k F B F,k J J A,k J J K,k B O Q,k D R D,k E A Q,k E F Q,k E G S,k A R I,k A L M,k B G D,k I K K,k E S A,k E S E,k B G Q,k I L E,k E F D,k K B R,k G A D,k I L R,k I O G,k D K J,k D M G,k I G B,k D A G,k G I B,k B S R,k K B S,k E I O,k F R D,k F T F,k I T Q,k J A D,k D D G,k J G G,k G R S,k D M B])
]
private def rs10 : List (List Lit × List Cid) := [
  ([N D F K,P D E J,N J M Q,N F K M,P I O Q,P E I L],[k A A A,k A A B,k A A I,k G J L,k E A S,k I G F,k A T S,k D A L,k G I O]), ([P D E J,P M R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B O E,k J T L,k K A I,k K B Q,k B F G,k D R F,k D R O,k A A F,k B F J,k E B F,k E B G,k B O O,k A R D,k D O J,k E B T,k B G E,k F G B,k F O J,k B L B,k B O Q,k E A Q,k E F Q,k E G S,k J I R,k B G D,k G K S,k I K K,k K D A,k B G Q,k F E S,k K B T,k E F D,k B B D,k D B J,k I L E,k I L R,k I O G,k D M G,k I G B,k G B D,k D A G,k D E L,k G I B]),
  ([P M R S,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k B O E,k J T L,k K A I,k K D B,k B F G,k D R F,k D R O,k E A S,k A A F,k E B F,k E B G,k B O O,k D A M,k D A Q,k A R D,k G B B,k B G O,k D R T,k E B T,k E R O,k F I T,k F O J,k B L B,k E F Q,k J I R,k J J T,k B F S,k A Q S,k D A S,k I D A,k I K K,k E E T,k E D Q,k I B I,k F E K,k F I D,k B T Q,k I K A,k I K B,k I M R,k I L E,k D G S,k A O M,k A G G,k B R I,k D I M,k F Q K,k E M A,k F T S,k J A D,k I I L]), ([N G I O,P E F K,P R S T,N D E J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k K A I,k K B Q,k K D D,k B F G,k D R F,k D R O,k A A F,k D A Q,k B O O,k B J F,k E E O,k A R D,k B D I,k G B B,k D R T,k E B T,k E G S,k E B M,k A O M,k B R I,k F K L,k G F A,k A D R,k D D G,k G I K,k F G Q,k I O E,k B T S,k E L S,k F B M,k F Q K,k I L R,k D G S]),
  ([P E F K,N D E J,P R S T],[k A A A,k A A G,k A A I,k A A J,k A A M,k J T L,k K B Q,k K D E,k B O O,k B J F,k E F Q,k E B M,k F G F,k I L E,k B T Q,k F B M]), ([N D E J,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A M,k K A I,k K D D,k K D F,k B F G,k A A F,k D A M,k E B D,k E E O,k B T T,k E B T,k E E J,k I D A,k I J R,k I T I,k F D F]),
  ([N B D F,P F R S,P R S T,P F K R,P G J M],[k A A A,k A A B,k A A G,k A A M,k A A O,k J T R,k K B Q,k K D D,k K D G,k B F G,k D R F,k D R O,k A A F,k B F J,k B J F,k E E O,k A G O,k A R D,k G I D,k E B T,k E D M,k F D F,k A E D,k F E F,k F K L,k I J M,k D D J,k D E O,k G T I,k K B M]), ([P F R S,P G J M,P R S T,P F K R],[k A A A,k A A B,k A A G,k A A I,k A A M,k K A I,k K D D,k K D G,k K D I,k B F G,k D R F,k A A F,k B F J,k E E O,k E S M,k A R D,k D O J,k E B T,k E D M,k K B B,k F K L,k G T I,k B O T,k G I S]),
  ([P G I O,P R S T],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k J T L,k K A I,k K B Q,k K D D,k K D G,k B F G,k D R F,k A A F,k B F J,k E B D,k B O O,k B J F,k E E O,k A G O,k A G Q,k A R D,k D O J,k D R J,k D R T,k E B T,k E E J,k I K L,k B G E,k E D K,k E F Q,k E B M,k A R I,k F K L,k F B S,k B G D,k B M B,k I L E,k J B T,k J B S,k B G Q,k B B D,k E F F,k K D J,k I T E,k I T I,k K B R]), ([N J L Q,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k J T L,k K A I,k K D D,k K D G,k K D K,k B F G,k D R F,k D R O,k A A F,k B O O,k E E O,k A R D,k E B T,k D R D,k E A Q,k F E F,k F K L,k I G B,k D M I,k D A G,k G I B,k B S R,k D E L,k G B D,k K B B,k B Q E,k F Q F,k G M R,k E T B]),
  ([N A B D,P R S T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k J T L,k K A I,k K B Q,k K D D,k K D K,k K D L,k D R O,k A A F,k B O S,k B O T,k B Q E,k B F J,k B Q F,k B O O,k E E O,k B J Q,k B J R,k G I D,k D O J,k E E G,k G I B,k E D M,k D R D,k B G R,k G I F,k G I J,k B K E,k B S R,k G M T,k E F F,k K B A,k F A F,k I T E,k E S M,k K D J,k G T T,k D M J,k B Q L,k F Q I,k G G O,k E L F]), ([P R S T],[k A A G,k A A O,k J T L,k K A I,k K B Q,k K D D,k K D G,k K D L,k K D M,k A A F,k E E O,k A G O,k B J Q,k B J R,k E E G,k K B B,k B G R,k B K E,k D B J,k E F F,k I O E,k I T E,k F D F,k K B K,k K D I,k K B L,k D M J]),
  ([P K Q R,P E I M,P I M Q,N B D F,P B E G,P F K Q,P Q R T],[k A A A,k A A B,k A A G,k A A O,k K D O,k F E Q,k D R F,k D B I,k B O R,k G B Q,k A R D,k I F J,k A R Q,k F L J]), ([N I L M,P B E G,P A B D,N E J L,P F Q R,P D G J,P I M Q,N B D F,P F K Q,P J M O,P I M R,N E G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k A I I,k D M D,k D O B,k A A F,k E B D,k A J B,k E I F,k G B E,k B G O,k E E K,k B G M,k J G S,k J J D,k D F D,k F F G,k I F F,k I I R,k I J B,k F F J,k I B D,k J G R,k K D Q,k E B M,k F E A,k G O T,k J I T,k E O B,k E K I,k F Q E,k G F L,k B R B]),
  ([N E G J,N G J M,P L M Q,N E F Q,P A B D,P I M Q,N B D F,P I M R,P F Q R,N G J L],[k A A A,k A A B,k A A G,k A A J,k A A O,k K D O,k D E Q,k D M J,k A O J,k D M F,k D M D,k D O B,k D R O,k D B J,k E I F,k A O I,k G B E,k G I D,k I L Q,k A E D,k D D J,k K D R,k I D B,k J D Q,k B Q T,k G Q M,k F Q E,k E O B]), ([P I L M,N B E G,N E F Q,P L O R,N B G I,P L M Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k K D O,k A F I,k I G S,k J D Q,k B F G,k F J L,k E I F,k D F A,k B F F,k D E J,k F F L,k D G E,k J E I,k I G J])
]
private def rs11 : List (List Lit × List Cid) := [
  ([P J K Q,P A B E,P F Q R,P E G K,P D E G,P D E J,P K R S,P I M R,P G I M,N E F Q,P E G J],[k A A B,k A A J,k A A L,k A A O,k K D O,k F D J,k E I F,k J D A,k F F L,k F E B,k J D J,k D F F,k G O J,k F Q M,k E O B]), ([P E G J,P I O Q,N G J L,P F Q R,P I M R,N E F Q,P I M Q,P L O R,P L M Q,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k B D T,k D R O,k A A F,k E B D,k D B J,k G B D,k E I F,k G B F,k D T J,k D E R,k K D T,k I I B,k I L Q,k B G O,k E E K,k D A M,k B G M,k J J D,k D G J,k I G K,k B Q R,k D A B,k K E A,k E B M,k K A L,k F E O]),
  ([P L M R,N B D F,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k B F G,k D O B,k D R F,k D R O,k A A F,k B F J,k E B D,k D B J,k E I F,k G B E,k A R D,k G I D,k B L Q,k B L S,k E B T,k E G G,k A E D,k B J T,k F G Q,k F K L,k F M K,k I Q I,k B J S,k B T S,k D D J,k B M R,k E F M,k F D B,k B M T,k E D L,k B I M,k B I T,k B M E,k B J B,k I I B,k I L Q,k K E B,k D E O,k D M D,k K D S,k B D G,k F F I,k G Q O,k I A J,k F J R,k E D J,k E O B,k E K G,k D F D,k J J D,k F Q E,k F F G,k B R B,k I J B,k G B R,k G F L,k F E O,k E B M]), ([N A B E,P F K M,N I Q R,N G K Q,N E G K,N B E I],[k A A A,k A A G,k A A M,k K D O,k B Q T,k B R A,k A A F,k E B D,k E B E,k I F K,k B E R,k B J A,k I D D,k E F R,k E E I,k F O E]),
  ([P L M Q,P A B E,N A F K,P G J K,N B D G,N D F Q,P G L M,N G K Q,N E G K],[k A A A,k A A B,k A A G,k G Q Q,k I F L,k B F G,k D R F,k A A F,k A R D,k D F M,k E B T,k F S L,k F K K,k F S G,k D D J]), ([P F K Q,N J K R,N B D F,P B E G,N I M R,P K Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k B B D,k I M D,k D O E,k D R I,k D R R,k E A S,k A A F,k B F J,k E B D,k E B E,k G B D,k E I F,k B B B,k A S D,k G B E,k A R D,k G I D,k E G G,k D M D,k E R E,k F E O,k A R F,k A E D,k D B R,k G B Q,k F L F,k F L J,k F O G,k A O Q,k B E Q,k I F M,k B I S,k E D K,k D M T,k A O O,k K E E,k D M O,k F Q E,k E O B,k G F F,k G F G,k K E F,k E E L,k I D D,k D F A,k J E A,k E I A,k F O E,k D F O,k D I L,k D J A,k G Q S,k F K O,k F T B,k D D K,k F S G]),
  ([P B E G,N I M R,N B D F,P K Q R,P K R S],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k B F G,k D O B,k D R F,k D R O,k A A F,k B L F,k B F J,k E B E,k E B F,k D B J,k D B K,k D B L,k G B D,k G B E,k A R D,k G I D,k E B T,k E G G,k B G I,k D M D,k B G J,k F K I,k B F K,k K E G,k E D O,k B A L,k D B T,k I L S,k I L I,k I K K,k D M J,k D M M,k D M G,k I L G,k I L R,k E D K,k B M J,k E E S,k E G S,k E I A,k I E G,k J J M,k I R O,k B Q T,k E M R,k F Q E]), ([N L O R,N A D F,P F J O,N J M O,P G I M,N F K Q,N B E G,N B G I,P F J L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k B S D,k J O G,k D G D,k B F G,k B M I,k E F T,k B F J,k B J E,k E B D,k E B E,k E I A,k E I F,k E B M,k A R E,k E D D,k E D F,k B G B,k E D G,k E B J,k F E M,k I L R,k I L F,k E D O,k F I O,k B A T,k E E S,k E G S,k D E O,k I L I,k D A S,k I D M,k I K O,k F E J,k B T Q,k B R F,k D E J,k F Q O,k I B R,k D G T,k D I D,k I I I,k I R O,k E D K,k F B R,k J J M]),
  ([N A D F,N F K Q,P F L M,P D G J,N B G I,P G I M,P F J L,P F I L,P K Q S,P D F K,P F J O,N J M O,N B E G,P A B E],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K E J,k B F G,k A A F,k E F T,k E B D,k E B E,k A J D,k F Q M,k E I F,k B M J,k E B T,k F E M,k I L R,k J T M,k I L Q,k I K K,k D F G,k E E L,k D G S,k I D A,k F F T,k F I R,k F Q O,k G K S,k I D M,k B R I,k A I G,k B T Q,k I L E,k D A B,k G K O,k B J B,k E F Q,k I E B,k E F R,k J J M,k I R R,k F B R]), ([N K S T,P B G J,N F K Q,P G J K,N B G I,P M Q R],[k A A A,k A A G,k A A J,k A A M,k E B S,k E B E,k E L I,k J J M,k B R I,k E F Q,k I L E]),
  ([P L O R,P A D F,N B E G,P G J K,N F K Q,N B D F,P G I M,N L M R,P K Q S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k J O G,k D B T,k B L O,k B L R,k B F G,k D R F,k D R O,k B M J,k E B D,k E B E,k E B G,k D B J,k D B K,k D B M,k E G Q,k E I F,k A D B,k E B T,k A R D,k G B F,k J D R,k E M J,k A S E,k I L R,k A S J,k B L B,k F K A,k E O L,k A T F,k D G G,k I K K,k J T M,k E M O,k J M E,k D G S,k B G S,k E R L,k F I R,k K E L,k E F G,k F T T,k I D M,k E M R,k D D B,k B T Q,k I R F,k I R J,k I R T,k I R R,k D G M,k E A R,k E F R,k I M O,k B R I,k D E L,k G I B,k I F A,k D A G,k F T S,k I J E,k F Q K,k G K S]), ([P M Q R,P A B G,N D K Q,P J O Q,P D E F,N A K M,P E G L,N G J O,P G L Q,P O R S,P F J O,P I L R,P D F K,P A D F,P G J K,P Q R T],[k A A A,k A A B,k A A I,k A A M,k K D O,k G R J,k E A S,k E B E,k B O R,k D A D,k F O S,k J J M,k B F A,k E M R,k F I J,k F T O,k I R O,k I R T,k J E L,k D I D,k I F B,k D I K,k F T S,k I J I,k F Q K,k G R M]),
  ([N F K Q,P G J K,P G I M,N B D F,N L M R,P K Q S,P K Q R,P A B E],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k D B T,k B D B,k B F G,k D R F,k D R O,k A A F,k B L F,k B F J,k E B D,k E B E,k E B G,k D B J,k D B K,k D B L,k E G Q,k E I F,k E D B,k A R D,k G B F,k G I D,k E G G,k B L G,k F J G,k B A L,k A S E,k B L B,k F K A,k A T F,k A E D,k I L S,k B A T,k B F K,k I K K,k K E I,k E D G,k E D O,k D D J,k I L I,k K E K,k A D B,k K E M,k E O M,k B M I,k D T L,k E I A,k I L R,k E R K,k F I O,k E A I,k E E S,k E G S,k I D M,k I K O,k B T Q,k A G F,k B R F,k D E J,k D G I,k D I J,k G I B,k I B R,k D A E,k I E K,k K E O,k E D K,k I M G,k G R L,k G R Q,k G R I,k D G T,k I E E,k F Q K,k I R S,k E L T]), ([N M O R,N B G M,N D F K,N B E G,N E F Q,P G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k D I L,k D R F,k A A F,k B F J,k A R D,k E G G,k E D G,k I G R,k F K O,k D A F,k D E Q,k G I E]),
  ([N D E G,P G L M,N M Q R,N E K Q,P G I L,N E F M],[k A A I,k D A B,k D A E,k I D K,k I I J,k E E L]), ([P A D F,N A F K,N J K Q,N D F K,N E F M,N E F Q,P G J K,N B D F,P F Q R,P M R S,P F M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k D B Q,k D B R,k D B T,k G B T,k E O A,k B D B,k D I Q,k D R G,k E B M,k B F G,k E A S,k E B A,k A A F,k B F J,k E B D,k E B E,k E B F,k E B G,k E I F,k A R G,k G B S,k A R D,k E B T,k E G G,k B L B,k E O B,k F O B,k F O G,k F L G,k G D M,k I I E,k J D S,k F K I,k E D K,k B E Q,k A G I,k D A S,k D G J,k G F G,k D I E,k F E J,k F K A,k A G K,k B I S,k K E G,k A F L,k D E R,k K E R,k F O E,k E F R,k E I A,k B J A,k B M G,k J E A,k D G G,k K E S,k F S E,k K A L,k F K K,k F K M,k E E L,k D F G,k G D L,k G K L,k B R M,k F Q L])
]
private def rs12 : List (List Lit × List Cid) := [
  ([P G J K,P A B E,N J K Q,N B D F,N L M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k D R G,k D R Q,k E B M,k E B O,k B F G,k A A F,k B F J,k E B D,k E B E,k E B F,k E B G,k E G Q,k E I F,k A R D,k G B F,k E D B,k E G G,k B L B,k J D S,k F K I,k D G J,k F K A,k K E Q,k K E I,k B B D,k E R E,k F E O,k F I B,k B A M,k B B B,k D B R,k G B T,k B T T,k F O G,k F D A,k F D B,k B I S,k E D K,k I I E,k K E T,k D A S,k F Q T,k F R K,k F E J,k G E E,k G F I,k A G I,k A G K,k D I E,k K E R,k F O E,k E F R,k E I A,k B J A,k J E A,k B T J,k J T Q,k K E S,k E E L,k K A L,k F K K]), ([P D E G,P A B E,N B E G,N B D F,N G J K,N J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k D E M,k D K I,k D T D,k D T E,k D R G,k D R Q,k B E A,k A A F,k D S T,k D T A,k D B J,k D B K,k D B L,k E I F,k A I J,k B L F,k G B F,k G I B,k D T J,k A S E,k B L G,k D E J,k D E K,k D E L,k A T F,k B J I,k J B G,k J B M,k J B J,k E E I,k B J B,k E F Q,k E E S,k E F R,k E R K,k F F R,k F M O,k F O E,k G K S,k D B R,k F E O,k I L R,k J M E,k K E K,k D Q F,k J J M,k F T T,k E M R,k D D B,k I R R]),
  ([P F K S,N J L O,N J K Q,N G J K,N B G I,N B F J,P M Q R,P E F K,P A B E,P A E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k D G Q,k D T D,k E K K,k E Q D,k D G D,k B E A,k A A F,k D T A,k E I F,k E O T,k A F E,k E O Q,k D T J,k J J M,k F F T,k D F G,k B T Q,k E F Q,k G K S,k E L T,k I L E,k F Q K,k B R I]), ([N I L M,N J K R,N G J K,N B G I,P E G O,P E G I,P F L O,P F J L,P F I Q,P M Q R,N J K Q,N B F J,P A B E,P A E F,N F K Q,N L M R],[k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k D G R,k D T G,k D G F,k B I D,k B M D,k B E A,k D S S,k A A F,k D T A,k E I F,k E O R,k E F G,k D T K,k B A B,k B G O,k E R L,k F F T,k B T Q,k I B F,k E E S,k E Q B,k I L R,k D T L,k K F D,k I R F,k I R J,k I R R,k I R T,k D G M,k E A R,k E F R,k I F A,k I J E,k I M O,k F T S,k G K S,k B R I,k F Q K]),
  ([P M Q R,P A B E,N J K Q,N L M R,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k B M D,k K F A,k D R G,k D R Q,k E B M,k E B O,k B F G,k A A F,k B M L,k E B E,k E B G,k A E F,k D B J,k D B K,k D B L,k D B M,k D B O,k E G Q,k E I F,k B E D,k D G O,k D K G,k D M D,k G B F,k E D A,k E G G,k A E E,k A S E,k A S J,k B L B,k E R L,k F I R,k F M R,k F O G,k G B D,k A T F,k J B R,k J D S,k I D Q,k B K E,k D B R,k K F B,k B E J,k D G J,k B T S,k F E O,k D A B,k D A E,k D A G,k D T S,k K E K,k A B R,k A D B,k E M O,k F T T,k E O M,k A S T,k D D B,k K F E,k I D R,k J T M,k B R F,k B M J,k E A I,k E G S,k E I A,k I E K,k J J M,k F T K,k E M R,k I R O,k I R S,k D F L,k I E E,k G R M,k F T S,k F Q K]), ([N D E F,P O R S,P F J M,P G I M],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A F,k B T Q,k B T S,k B F J,k E B D,k E G G,k I D M,k F G R,k F I O,k E D G]),
  ([N M O R,P A B G,P E J K,P A D F,N B D F,P A E F,N L O Q,P K Q R,P A B J,N G M O],[k A A A,k A A I,k A A J,k A A M,k A A O,k D I L,k E A M,k E G R,k B F J,k D B K,k E D G,k E L K,k F M M,k I L S,k E G T,k E M K,k E R E,k I S R,k G B R,k E O E,k E Q G,k A F T,k I I D,k D F O,k D A O,k G Q G,k F S F,k F T A]), ([N G I L,P E G L,N G J O,P B G J,P E G I,N B D F,N G M O,P A G J,N I M Q,N M Q R,N J K Q],[k A A A,k A A M,k A A O,k K D O,k D S L,k E F K,k D R Q,k E B M,k B F J,k E B D,k D B K,k D B M,k I D G,k G B F,k E D K,k A G F,k B R F,k D G G,k A T K,k A B O,k F Q O,k J D R,k J E K,k D I F,k E I A,k K F G,k A B R,k K F I,k F M O,k F O E,k I E K,k D B R,k I B R,k A D B,k E O M,k G R I,k G R L,k I E E,k F Q K,k I R S,k E L T]),
  ([P A B E,N J K Q,N B D F,N L M R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K F A,k K F F,k D R Q,k E B M,k B F G,k A A F,k E B D,k E I F,k B E D,k B T K,k D G O,k D M D,k G B F,k E D B,k E G G,k G B D,k J B R,k J D S,k K F B,k B E J,k D G J,k D A B,k D A E,k D A G,k J B L,k I D G,k K F J,k J B G,k J K J,k J M E,k E E L,k B B D,k E R E,k F E O,k F I B,k J B O,k B B B,k D B R,k B T T,k D I E,k F O E,k F D B,k E A R,k E F R,k I I B,k I J K,k J D L,k D A M,k B R I,k F S F,k F Q O,k F S K,k E O B,k G Q E]), ([P I O R,P D E F,P E G I,P G I O],[k A A G,k A A J,k K D O,k I O Q,k B J B,k E I F,k I G L,k F D B]),
  ([P D E F,P G I L,P E G I,P G I O,P K Q R,P G I M,N B D F,P E G J,N A B E],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k J K J,k K F L,k B F G,k F B I,k A A F,k E B D,k E B E,k D B J,k E I F,k F I F,k E F R,k B Q Q,k E B T,k I K L,k F B B,k F I O,k F O E,k G E R,k B R D,k I D R,k I D S,k D B R,k I B R,k I E B,k F A E,k B G L,k F E O,k I I G,k E E S,k J M E,k E F Q,k I L R,k J J M,k D T L,k E T Q,k I R R]), ([N J K Q,N B D F,N L M R],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K F K,k D R Q,k E B M,k A A F,k E B G,k D B K,k E G Q,k A A Q,k G B F,k E G G,k B L B,k J D S,k D G J,k F K A,k K E I,k A B J,k B Q R,k B Q S,k B R F,k B R I,k K F M,k B R O,k K F G,k F G G,k E F R]),
  ([N D E F,N B G I,P J K Q,P F J M,P F J L,P F I M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k B F G,k A A F,k B T Q,k B T R,k B T S,k B J F,k A S F,k E B T,k E G G,k F G S,k F G O,k F G L,k E E L,k D G J,k F G E,k K F G,k D G G,k E I A,k F G K]), ([N G I L,P G I M,P K R S,P F I L,P L O R,N M Q R,N B D G,N B G I],[k A A A,k A A B,k A A O,k K D O,k D D E,k B R F,k D G G,k D G D,k E I E,k I Q D,k J E A,k J E K,k A K L,k G Q K,k F F G,k E O B,k D G O,k F Q O]),
  ([N E G I,P A D F,P I O R,N K Q R,N B E G],[k A A A,k A A G,k A A I,k A A J,k A A M,k K D O,k D E I,k D E L,k A A F,k D A B,k E B D,k E G F,k A R G,k I O Q,k J D K,k E G G,k E O B,k F L F,k G O J,k D E S]), ([P F Q R,P E J K,P J K Q,P L M Q,P A D F,P D E F],[k A A A,k A A B,k A A G,k A A I,k A A J,k K D O,k A B R,k B F G,k A A F,k E I F,k E B T,k E O B,k E Q F,k G O T,k I I B,k D A M])
]
private def rs13 : List (List Lit × List Cid) := [
  ([N G J K,P A B G,P G I M,P L O R,P M O R,P J K Q,P I O R,N B D F,P G I L],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D O,k J O G,k B E A,k D G O,k D M D,k D R O,k D S R,k A R M,k A A F,k B J F,k J B G,k D B J,k D B K,k E I F,k F Q O,k G B D,k G B F,k A R L,k D T J,k F F L,k F M R,k A B J,k K F Q,k K F S,k E E L,k I B G,k E K M,k K F T,k I Q J,k I Q L,k D F G,k I B F,k F E E,k E L R,k F Q K]), ([N F Q R,N B G J,P F J L,P L O R,P M O R],[k A A A,k A A B,k A A G,k A A M,k I Q J,k B F G,k D R F,k A A F,k E B D,k D G S,k A R D,k E B T,k I Q M,k I K K]),
  ([P A D F,P G J K,N B D G,P E I L,P J K Q,N M Q R,N B D Q,P F Q R,P I O R,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k B E G,k B D B,k D L I,k B F G,k A A F,k D A B,k E B D,k E I E,k B E F,k A R G,k A R E,k E B T,k E G G,k E O B,k F L F,k G O J,k G Q M,k I D D,k D D J,k E E L,k F K K]), ([P B E G,N B F Q,P J K Q,P I O R,N J K R,N B E I,P G K Q,N B D Q,N A D F],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k G G A,k D R I,k D R R,k B F G,k A A F,k E B D,k B R T,k A R D,k G I D,k E B T,k E G G,k A R Q,k F Q E,k F L F,k B R A,k I D E,k I J D,k B R B,k G F L]),
  ([P A B G,P G I M,P I O R,N B D F,P L O R,P M O R,P K R S,P J K Q],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k B F G,k D O B,k D R F,k D R O,k A R M,k A A F,k B M J,k B M M,k B J F,k E B D,k A E F,k D B J,k D B K,k E I F,k G B E,k A R D,k G B F,k G I D,k A R L,k E B T,k G B K,k A S E,k F M R,k A E D,k K F Q,k A B L,k K F R,k F J O,k K G A,k D F A,k B E G,k E L G,k F K I,k B E F,k K G B,k E L D,k F D B,k A E J,k I G M,k I I E,k A M M,k K G D,k K G E,k A B J,k D E O,k F K K,k I K K,k E E L,k F E M,k J T Q]), ([P I L M,P A B E,N A D F,N E K M,N I L O,P G I L],[k A A A,k A A G,k A A J,k A A M,k B G K,k J T Q,k I K J,k E B D,k E F I,k F E M]),
  ([N B E G,N E F Q,P K R S,P J K Q,P L O R,P G L M,N M Q R,N A D F,P G I L,N E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k B Q R,k D E G,k B F G,k F J Q,k A A F,k D A A,k D A B,k E B D,k F Q M,k A R E,k E B T,k E G G,k A B S,k D F F,k I I E,k K G G,k E E L,k F D L,k F K K,k I I B,k D E T,k D E O,k B R S,k F D J,k F E B,k J D E]), ([P G I M,P I O R,N B D F,P L O R,P A B D,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D O,k K E D,k B F G,k D O B,k D R F,k D R O,k E A T,k A R M,k B M J,k B M M,k E B D,k E B G,k I K G,k D B J,k D B K,k E I F,k E G Q,k K F O,k E D B,k G B E,k A R D,k G B F,k A R L,k B L B,k B J F,k F F L,k A R Q,k K F Q,k K G F,k F M R,k F L E,k F L F,k A B M,k B R F,k B R I,k B R K,k A B K,k F J O,k I O Q,k J D K,k J D L,k K F L,k B T D,k F D B,k G F E,k A K G,k E O B,k A K F,k K G I,k E K G,k G B D,k G F K,k D M D,k I D D,k G F M,k E E L,k B R J,k F K K]),
  ([N O R S,N B D F,P A B D],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D O,k K E D,k B F G,k D R F,k D R O,k E B G,k D B K,k E F R,k E I A,k E I D,k E I F,k E G Q,k K F O,k B F F,k G B F,k G I D,k A S G,k K G J,k B L B,k F F L,k D G E,k A E D,k B D G,k B R G,k D G J,k D D F,k D D K,k I Q E,k J E B,k J E J,k F F G,k G Q J,k D G O,k E O B,k F Q O]), ([N G J K,N E G I,P O R S,N A D F,P J K Q,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k D L I,k D G O,k D K G,k D M D,k A A F,k D A B,k D S T,k G B F,k F Q O,k G B D,k A I G,k B R F,k B Q R,k J B G,k F Q M,k E E I,k D F F,k J I L,k F E A]),
  ([N E G I,N A D F,P O R S,P J K Q,N B D F],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K G L,k D L I,k D O B,k A A F,k D A B,k B F J,k E B D,k A R E,k G I D,k G B E,k E G G,k F D J,k F K F,k J I L,k E D G,k E E I,k F K O,k D E Q,k I D B,k F Q E,k B Q T]), ([P G J K,N A D F,P M R S,P F J M,P D E F,N B G I,P E G I,P O R S,P J K Q],[k A A A,k A A G,k A A J,k A A M,k D G D,k A A F,k B F J,k B J G,k E B D,k A M O,k E G G,k F I I,k I G M,k B K Q,k J I L,k F I G,k E D G,k E G J,k J K J,k E B K,k F I L,k B R F,k J J B,k E L G,k F D E,k D I B,k I S L]),
  ([N A D F,P O R S,P M R S,P J K Q,N B D F],[k A A A,k A A B,k A A M,k A A O,k J O G,k K G M,k D R F,k D R O,k E B D,k B S A,k B S B,k G B F,k A S G,k K F Q,k K G O,k D G O,k F Q O,k B R F,k B R G,k J K J,k F O E,k J I L,k I B R,k F B O]), ([P M O R,N B D F,P F K Q,P A D F,P O R S],[k A A A,k A A M,k E B D,k F O E,k J I L,k D B R,k E M L]),
  ([P K Q S,P B G J,P J M O,P A B G,P D E F,P J K Q,P E J K],[k A A B,k A A G,k A A I,k A A J,k A A O,k F E A,k A A F,k D J L,k D A O,k F Q K,k E G G,k I S G,k I I D,k E M E]), ([P F Q S,P E F Q,P A B G,P B G J,P O R T,N K Q S,P D E F,P E J K],[k A A A,k A A G,k A A J,k A A M,k E M E,k F D E,k A A F,k E B E,k F Q K,k J J B,k E G G,k E B K,k B K Q,k F D S])
]
private def rs14 : List (List Lit × List Cid) := [
  ([N F Q S,P B G J,P A B G,P J M O,P F K Q,P D E F,N B E J,P E G L,P G L M,P F J M,P M R S],[k A A A,k A A G,k A A J,k A A M,k I S L,k A A F,k E B F,k D F K,k E G G,k I S O,k F E G,k I B S,k F Q K,k E L R]), ([P B G J,P E G L,P J K Q,P G L M,P A D F,P J M O,P A B G,P O R T,P D E F,N B E J,P F J M,P M R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k J O G,k D F F,k A A F,k E B G,k K I A,k K G S,k E G G,k B L A,k K G T,k I G O,k I I D,k E G O,k D A O,k E O E,k G O T]),
  ([P E G I,P D E F,P F J M,P M R S,P J K Q,P A D F,N B G I,N M O R,N B F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k A F J,k J K J,k D G D,k A A F,k B F J,k B J G,k A F K,k B R F,k A M O,k B D E,k G I B,k D T T,k E G G,k E G J,k E D G,k A D R,k A B J,k D A E,k B K Q,k F I L,k D D J,k I D I,k E K M,k K I B,k D G O,k D I B,k F F D,k F F F,k G Q M,k I S L,k E B K,k E O E,k J J B]), ([N B G J,P O R T,P A D F,P F J M,P M R S,P J K Q,P D G J,N G J M],[k A A A,k A A B,k A A G,k A A J,k A A M,k D I B,k D G O,k A A F,k B J G,k I S L,k F F F,k G Q M,k E G G,k E O E,k B K Q,k J J B,k F F D,k E B K]),
  ([N G J K,N E G I,N B D F,P I L M],[k A A B,k A A M,k A A O,k D M D,k J B G,k G B D,k D E J]), ([N B D F,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K E D,k K G K,k D O B,k D R F,k D R O,k A A F,k B F J,k A E F,k D B J,k D B K,k D B M,k E G Q,k K F O,k G B E,k A R D,k G B F,k G I D,k E G G,k A E E,k A S G,k A S S,k K G Q,k A E D,k K F Q,k K G R,k D T T,k E D G,k E E I,k E G J,k K I D,k F K O,k D A B,k K I F,k B E I,k D D K,k F D J,k K I E,k B S S,k I D B,k E L G,k B Q T,k A B F]),
  ([P M R S,P F J M,N D F K,P G J K,P J K Q,P D G J,N F Q S,N E F K],[k A A A,k A A B,k A A G,k A A I,k A A M,k K D O,k F F F,k I S L,k B F G,k A A F,k E B D,k E B F,k E B T,k I S O,k G J Q,k I D A,k D M L,k D A M,k F D J,k G J L,k D A E,k D A G,k I B S,k I J F,k D T T,k E A R,k J I L]), ([N M R S,N E F K,N J K R,N F Q R],[k A A A,k A A B,k A A G,k A A O,k K D O,k B F G,k A A F,k E F M,k E G Q,k E B T,k I O O,k B L S,k J D T,k I Q I,k J E B,k D R T,k D K E,k G I K]),
  ([N O R S,N D F K,N F K M,N B D I,N B D G,N J K R,N F Q R],[k A A A,k A A B,k A A G,k K D O,k E A S,k A A F,k E F R,k E I A,k A T S,k I O Q,k J E A,k D D G,k D D T,k G I Q,k G J S,k D R T]), ([P J K Q,P G J K,P A B D,P B G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k J O G,k K I G,k E L G,k F A Q,k G F M,k G G D,k G D A,k D R F,k A A F,k G B O,k E J M,k B J G,k E B D,k E B F,k D J L,k E I F,k A A T,k A D O,k E I K,k A B B,k A R D,k E G G,k A E L,k A E R,k E K G,k E L D,k E T L,k A G S,k B K Q,k G Q M,k I A I,k F A M,k E J D,k K I J,k E B K,k I S B,k I S O,k K I I,k J E M,k K I K,k D E B,k I S Q,k J I L,k G L I,k E E I,k D O O,k I B O,k G J D,k D A J]),
  ([P I L M,N F J M,P G J K,P A B D,P O R S,P B G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K I G,k K I L,k G D A,k D R O,k I K I,k A A F,k A J M,k D J O,k G J I,k A D Q,k E G G,k A J L,k G J A,k J D S,k A L R,k D A O,k A G Q,k I B O,k D A J,k G J D,k D O O,k J G O,k E J Q,k E L I,k A E R,k B R F,k D D T,k G D S,k J D R,k D L O,k E A I,k G I B,k I E I,k D A E]), ([N F J M,P O R S,P B G J,P A B D,P G J K],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k A A O,k K I G,k K I M,k B F G,k A A F,k E B D,k A J M,k D J L,k D J O,k A A T,k A D O,k B G O,k D R J,k D R T,k E B T,k E E I,k A J L,k A B E,k A R I,k A T G,k J G O,k E J Q,k E L I,k E O S,k F A S,k I B E,k J J L,k D A B,k E F A,k G I I,k F L Q,k D M O,k B R L,k G D T]),
  ([N D F K,P D G J,N F K M,N J M O,P G J K,P D E G],[k G J Q,k G I E,k D M J]), ([N B D J,P D E G,P O R S,P M O R,P G J K,P G I L,P A B D,P B G J],[k A A A,k A A G,k A A J,k A A M,k A A O,k K D O,k K I G,k A E K,k A E L,k K I O,k G D A,k E B D,k A E E,k E I F,k A J D,k F M O,k E R K,k F O E,k A G B,k F T F,k K I Q,k E I K,k E I M,k J M E,k I Q T,k I R S,k I R T,k J E O,k G L L,k D G A,k D O A,k A R O,k G M G,k I R D,k D D R]),
  ([P B D G,N J M Q,P B G J,N A K M,P A B D,P G J K],[k A B B,k E J K,k F T M,k D K L]), ([P D E G,P G I L,P O R S,P G J K,P B G J,P A B D,P M O R],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K I L,k K I O,k K I R,k D K Q,k E B D,k E I F,k E B M,k F M O,k E J Q,k F R T,k A J E,k E R K,k F O E,k J E O,k E R E,k F T J,k D J K,k J M E,k G L R,k A R O,k F M R,k D O A,k K I S,k G O A,k A E O,k D D R,k K I Q,k I R D,k E I M])
]
private def rs15 : List (List Lit × List Cid) := [
  ([N I L M,P O R S,P G J K,P A B D,P B G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k K I G,k K I L,k K I O,k B F G,k D R F,k E A S,k A A F,k G B O,k E B D,k E I F,k A A T,k A D O,k E B M,k A R D,k B G O,k D K S,k D R T,k E B T,k E E I,k A B E,k E E S,k A T F,k E R K,k F B B,k F O E,k K I T,k A D M,k F T F,k G A A,k G A B,k G E T,k A T R,k D A B,k F S R,k I B E,k I B F,k A G S,k E O T,k E I M,k I L R,k J M E,k I Q T,k D T L,k I R T,k J E O,k I R R,k D E D,k I E B,k G M J,k D S O]), ([P M Q R,N A K M,P O R S,N F M O,P A B D,N G I L,P B G J,P G J K,N F K S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k K D O,k K I G,k K I L,k K I O,k K J A,k B F G,k D K Q,k D R F,k D R O,k A A F,k E I F,k A A T,k A D Q,k F T F,k A R D,k E B T,k F M R,k I R T,k F T L,k G L K,k I Q T,k K I S,k A M G,k J E O,k D D E,k D B A,k G L O,k A I A,k D L R,k D S O,k G I B,k G M J,k D A E,k B S L,k D E D,k I E E,k A B D,k F R E,k E A I,k F T Q,k G A D,k J D R,k D G B,k D I R,k J G M]),
  ([P D F K,P O R S,P G J K,P A B D,P B G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k K I L,k K I O,k K J A,k D R F,k D R O,k A A F,k B F J,k E B D,k E I F,k A D O,k E I I,k E I K,k E I M,k F R M,k E B M,k J D Q,k A R D,k E G G,k I K J,k E L M,k I Q T,k I L S,k J E O,k E D G,k E R K,k I R S,k F T F,k K J B,k D K B,k E D K,k G G J,k G G K,k I R K,k D K K,k J J O,k E J K,k D S D,k D D E,k J D R,k G L O,k E A I,k D L R,k I E E,k G I B,k D A E]), ([P F K M,N G I L,P A B D,P B G J,P G J K,P O R S,P M R S],[k A A A,k A A G,k A A J,k A A L,k A A M,k K I G,k K I L,k A A F,k B F J,k E B D,k E B F,k E G G,k F O E,k E R D,k I S O,k J D S,k E D G,k F R T,k F S D,k E J D,k D S K,k B R F,k G R E,k G D S]),
  ([N F K M,N M Q R,P K Q R,P O R S,P F J M,N I M O,P B G J,P G J K,N D F K,N E F K,P G L M,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k F A O,k I B S,k I B T,k D R O,k I K J,k B F J,k J D Q,k D A E,k D A J,k E D K,k D Q L,k G I B,k G I E,k G J K,k G J M,k D L O,k D O O,k B Q D,k G J O,k F M O,k B S E,k D M J,k A B A,k E L J]), ([N M Q R,P O R S,P B G J,P A B D,P G J K,P M R S],[k A A A,k A A G,k A A I,k A A J,k A A L,k A A M,k K D O,k K I G,k K I L,k K I O,k K J A,k K J D,k A A F,k G B O,k B F J,k E B D,k E B F,k E I E,k E B M,k J D Q,k E G G,k A G S,k F E I,k F E J,k E A D,k J D S,k A M B,k K J F,k E R B,k F O E,k I S O,k K J E,k F R T,k F S D,k D O O,k E D G,k E J D,k K E S,k F A T,k G R E,k G I E,k G D Q,k B S T,k I D B,k A B F,k B Q T]),
  ([P O R S,P M R S,P G J K,P B G J,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k K I G,k K I L,k K I O,k K J A,k K J D,k K J G,k B F G,k D K Q,k D R F,k A A F,k G B O,k E B E,k E I F,k A A T,k B M L,k A S G,k E B T,k A G S,k E R L,k F B D,k F M R,k F O G,k F M O,k F M E,k F M F,k F T L,k G E T,k K I S,k G J S,k I B T,k I D A,k D D J,k D A J,k D A M,k K I Q,k G J K,k G J L,k A I K,k D A E,k D A G,k B T I,k A O D,k I E I,k I F S,k E A I,k E A Q,k J D R,k J J M,k D D T,k D K T,k E Q K,k F R E,k J G M,k G A D,k D G B]), ([N D F K,P E I M,N F K M,P D G I,P D E F],[k A A A,k A A B,k A A G,k A A I,k G J K,k J M F,k E A S,k A A F,k D A J,k A T S,k I B T,k G I Q,k D R T]),
  ([P M Q R,N F K M,P E G O,P A B D,P G O Q,P D G I,N J K R],[k A A A,k A A I,k A A J,k A A M,k K D O,k K I G,k J E D,k E B E,k E I F,k A D Q,k I F S,k E R L,k K J J,k F T F,k E I M,k I R T,k I F D,k A I A,k A I B]), ([P D F K,N M Q R,P G O R,P E G O,P E G L,P M R S,N J K Q,N I L O,P A B D],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k D K R,k D R Q,k E B M,k A A F,k B F E,k E E S,k B F J,k E I E,k A E I,k E I K,k E I M,k F R Q,k A J E,k E D K,k E K B,k J M E,k E Q L,k D J G,k G R K,k D G G,k D R T,k I I K,k A D T,k G B B,k I L L,k D D O,k G R L,k E A D,k I J F,k G J G,k I R L]),
  ([N F K M,P D G L,N J K Q,P D G I,P G O R,P E G O,P E G L,P M R S,N I L O,P A B D,N J K R],[k A A A,k A A B,k A A G,k A A J,k E A S,k A A F,k B F E,k A T S,k K J K,k K J L,k G I Q,k G J R,k D R T,k E A D,k J D Q]), ([N L M Q,P J M R,P M R S,P A B D,P B G L,N B D J,P K Q R,P F K Q,N M Q R],[k K I G,k E A D,k E G M,k G D T,k J B F,k I A T,k E J I]),
  ([N D E G,P M R S,P A B D,P B G J,P G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K D O,k K I G,k K I L,k K J I,k B F G,k D R O,k A A F,k A D T,k D A B,k D A E,k D A G,k G B O,k A K S,k B F J,k E B D,k E B E,k E B G,k E I F,k A D Q,k E B M,k E A R,k E F R,k E I A,k E I D,k E B T,k E G G,k B L B,k F E J,k K F L,k B M J,k F A R,k D D G,k I I K,k J D R,k D D O,k K J M,k B A L,k E R B,k F O G,k I Q M,k F R S,k F R T,k F S D,k E D K,k E J B,k D D T,k B R I,k B R L,k G B B,k G Q A,k I J F,k K J O,k G Q T,k G R B,k D R T,k G D I]), ([N M Q R,P M R S,P A B D,P B G J,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K I L,k K J G,k K J Q,k B F G,k D K Q,k D R O,k A A F,k B F J,k E B F,k E B G,k E I E,k A A T,k E B M,k E F R,k E I A,k A J E,k G I B,k E B T,k E G G,k E D K,k B L B,k B M J,k F A R,k J D R,k B F R,k D J G,k D L K,k E E B,k A R I,k J M E,k B B D,k E I K,k E R E,k I S R,k B A M,k B B B,k G I E,k F R T,k F S D,k E J D,k E L B,k E L D,k A F O,k A E K,k A E L,k G E M,k G G E,k A F Q,k A O J,k D M G,k D M J,k A B I,k D M O,k G R D,k G R E,k F L O,k G D I,k G D T,k A B M,k B R L,k B R M,k G Q R,k G E A,k D O J,k E E L,k E E Q,k G D E,k F L M,k B R A,k B O A,k I I S,k J B F,k I A O,k E J I]),
  ([N D F K,P I O Q,N G M Q,P E I L,P D E G,N F K M],[k A A A,k A A B,k A A I,k G J J,k E A S,k I F Q,k A T S,k D A L,k G I O]), ([P M R S,P G J K,P A B D,P B G J],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k K I G,k K I L,k K J I,k K J Q,k K J R,k D K Q,k D R F,k D R O,k A A F,k E B E,k E I F,k E F R,k E I A,k A J E,k A R D,k G I B,k E G G,k E R L,k F O G,k B J B,k B M J,k J D S,k F T F,k J D R,k D J I,k D L K,k A R K,k I K J,k F L R,k D O J,k K J S,k E I K,k E I M,k I L E,k I Q T,k I R T,k J E Q,k J G Q,k D L T,k K I S,k G M F,k D D G])
]
private def rs16 : List (List Lit × List Cid) := [
  ([P G J K,P B G J,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k K D O,k K I G,k K I L,k K J T,k B F G,k A A F,k G B O,k E I F,k B F O,k E B M,k E B O,k E F M,k E G Q,k E B T,k E G G,k B M R,k F E J,k B L J,k J D S,k B M T,k F A R,k B I T,k B M E,k B F R,k J D T,k E E B,k D O J,k D R T,k J M E,k A M D,k E I K,k E R E,k I S R,k F R T,k F S D,k E J D,k A E L,k G R B,k G D G,k G D I,k D F D,k B R G,k I G K,k D A B,k G I E,k I F F,k I I R,k F B A,k I A O,k E D T,k E J I,k J B F]), ([P I M R,P G I M,P F J Q,P M O T,P D E G,P A B D,N G J K,N M Q R],[k A A B,k A A G,k A A L,k A A M,k K D O,k K I G,k J D A,k B I T,k D M D,k I O O,k D S T,k E I E,k J B L,k E J B,k J J D,k F F L,k G O I,k I A S,k J I Q,k J D F,k E J I,k J B B]),
  ([P J K R,P M R S,P F G L,N D F K,P D E G,N I L M,P A B D],[k A A A,k A A B,k A A G,k A A L,k A A M,k K I G,k B J D,k A A F,k A J F,k G R R,k E B D,k E B G,k E B I,k E E K,k B A D,k B L B,k E I R,k I A S,k D K A,k E J I,k J B A,k J B D,k B L D,k A T R,k E E Q,k G I M,k F L O,k D M O]), ([N F S T,N B D G,N D F K,N G J K,N J K R,P D E G,N I L O,P M O R,P M O T,P J K Q],[k A A B,k A A G,k A A L,k A A M,k D S Q,k A A F,k A J F,k D S T,k J A T,k J B D,k J J E,k A T S,k E F A,k G I M,k J D E,k D M O,k D D O,k G J R]),
  ([N K Q R,P L M Q,P A B D,P M R S,P G I L,N D F K,P D E G,P B G J],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D O,k K I G,k K J T,k E B M,k B F G,k D R O,k E A T,k A R J,k F J L,k A A F,k E B D,k A A T,k D M D,k E J M,k G I B,k K K D,k B G O,k D O J,k E B T,k E E I,k E E K,k A A S,k A E K,k K K E,k B B S,k E J I,k E J G,k I A R,k J I L,k E A R,k E E T,k E F R,k G T D,k J D B,k K F S,k A O A,k D D G,k G I K,k G I Q,k E Q Q,k I Q L,k F R F,k A K G,k B R A,k G R B,k G D G]), ([P G I L,P D E G,N D F K,P A B D,P F K Q,P B G J,N M Q R],[k A A A,k A A B,k A A G,k A A L,k A A M,k A A O,k K D O,k K I G,k K K A,k B F G,k D R O,k E B A,k A R J,k I K F,k A A F,k E B D,k E I E,k B E A,k J B G,k G I B,k B A A,k A S R,k E B T,k B G O,k E E I,k E E K,k E E L,k E I Q,k B G M,k D K A,k D L O,k K K B,k B I S,k E F M,k K K D,k K K F,k B J K,k E R E,k I S R,k J B O,k F R T,k E J D,k D M O,k G R B,k G I M,k K A K,k A T R,k B J A,k F O E,k E F R]),
  ([P K Q R,N G I L,N D F K,N G J K,N M Q R,N E G I,P A B D,P F K Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K D O,k A M S,k D E J,k D J D,k D L K,k K I G,k B B D,k D K G,k D M D,k A A F,k A J F,k A K O,k B E D,k D S T,k E I E,k A M R,k B B B,k A I G,k E G G,k D T Q,k E R E,k F F L,k E J B,k A D J,k F R R,k F R T,k J D R,k J D S,k G Q A,k F R F,k D D E,k B M J,k D L O,k B Q T,k E I A,k G J O,k G Q K,k F O E,k D O R,k D Q G,k G D Q,k G R E]), ([N M O R,P B E I,P J K Q,P A B D,N E G I,P D G I,P F K M],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A M,k K D O,k K I G,k A I F,k B F G,k D K Q,k A A F,k E J M,k B F J,k B J G,k E B D,k E B F,k B F F,k A I M,k B L S,k E G G,k E G J,k E D G,k B A I,k D L J,k E G Q,k B K Q,k I S O,k E J D,k G O T,k G Q J,k G R A,k G R E,k D Q D,k G D Q,k J B E,k D O O,k E J I,k F F B,k I A R,k D L Q,k J F G]),
  ([P F K M,P D G I,P I L O,N K Q R,P A B D,N E G I,N E I L,P E G J,P B E G],[k A A A,k A A B,k A A G,k A A J,k A A M,k A A O,k K D O,k K I G,k E B M,k B F G,k A A F,k E B D,k E B I,k D J L,k B F F,k E G G,k I T K,k D L J,k E R B,k E J F,k A D J,k F R F,k B Q T,k K K J,k F O E,k I Q M,k E I A,k A K G,k J E I,k G Q J]), ([P M O R,P G I K,P A B D,P D G I,P I M O,N K Q R],[k A A A,k A A B,k A A G,k A A O,k K D O,k K I G,k J E J,k J E B,k D J L,k G Q J,k E J B,k E J D,k I O L,k I S I,k E E F]),
  ([P D F Q,P D G I,N D F K,P O R T,N E G I,P K O S,P J K S,P A B D],[k A A A,k A A B,k A A G,k A A L,k K D O,k K I G,k B F G,k A J F,k B O M,k E J D,k E J E,k B F F,k I S F,k J A I,k D L J,k E B K,k I S A,k I S Q,k J G E,k G L G,k D L R]), ([P D E G,N M Q R,N D F K,P B G J,P A B D,P F K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K K A,k K K G,k B F G,k D R O,k A A F,k A J F,k E B E,k D M D,k B F F,k G I B,k E G G,k A M S,k D E J,k D L J,k D L K,k K K I,k B K Q,k A M R,k D T D,k F J F,k D A J,k E J M,k A E K,k D D E,k K K K,k G J K,k G J O,k D O R,k D L O,k D L Q,k B I K,k K K L,k B L S,k E G J,k E G Q,k J E M,k J F E,k K K M,k G Q J,k G Q L,k J F G,k D L R,k I A R,k J G A,k E J I,k J A T]),
  ([N M O R,N D F Q,P E G L,P E G M,P A B D,N E F K,P E G I],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k J K J,k D R O,k A A F,k B T T,k B F J,k E B D,k E B E,k E B F,k D J L,k B L S,k D T T,k E G G,k E G J,k E D G,k A L L,k E G Q,k I B S,k I D I,k B K Q,k G R E,k I B M,k B A I,k E R B,k I S O,k G R A,k E Q S,k F R T,k E B K,k F R J,k A F D,k J B E,k A F B,k E J I,k I A L,k I G R,k I I D,k D I L,k D A O,k F S F,k G O T,k J D S,k D S K,k G D S,k B R F,k A B G,k F T A,k F S B,k G Q G,k A F T,k D F O]), ([N J K Q,N G I L,N B D J,P F K Q,N M Q R,P E G O,P G O R,N G L O,N D F Q,N A F J,P A B D,P L O Q],[k A A A,k A A G,k A A I,k A A M,k K D O,k K I G,k D I Q,k D R Q,k E B M,k E B Q,k J D R,k A A F,k B F J,k A E R,k I T L,k D G G,k D R T,k E D K,k D D T,k E J F,k F R I,k G B B,k J D Q,k G T Q,k B R L,k G Q A,k E G Q,k I J F,k K J O]),
  ([N I L O,P J K Q,N M Q R,N D F Q,P E G L,N B D I,N G I L],[k A A A,k A A B,k A A G,k A A I,k A A M,k D D T,k D G G,k D R O,k A A F,k G B B,k D R T,k G O T,k G Q T,k I D I,k E A D]), ([N G I L,P F K M,P E G L,N D F Q,P A B D,N E F Q,P L O R,N I J Q,N M Q R,P F K Q,P E G O,P G O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k A A F,k B M J,k A K S,k B F J,k E B D,k D J L,k E I E,k E G G,k I G Q,k B F I,k E R B,k A D J,k F R S,k F R T,k K K R,k A L B,k F F L,k K K S,k I G T,k J E F,k J E I,k D A J,k I B A,k G O O,k E J I,k I D F,k J B D,k E A B])
]
private def rs17 : List (List Lit × List Cid) := [
  ([P F K M,N D F Q,N B E G,N M Q R,P E G I,N G J K,P E G L,P A B D,P F K Q,P E G O,N B D G,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k A K A,k B M K,k B E A,k D R O,k A A F,k D S T,k D J L,k E I E,k A A T,k A D O,k A D Q,k D T J,k E R B,k F O E,k G R G,k I Q M,k A D J,k F R T,k E A R,k E F R,k E I A,k A J R,k E L D,k E T T,k F R J,k K F L,k B M J,k I G I,k D D G,k I G Q,k K K T,k D D O,k G K M,k I B G,k E E L,k G G F,k G Q Q,k G R B,k I I B,k D I E,k G D I,k D A M,k B R I,k F S F,k A B G,k F S K,k F S B,k G Q E,k A F S,k D F M]), ([P G O R,N G L O,P I L O,N I J Q,P F G O,P F J Q,P Q R T,P A B D,P K R S,P E G O,N E J K],[k A A L,k K I G,k I J A,k I A S,k E J I,k J A S,k J B B,k E A K,k J E F]),
  ([N D F Q,P E G O,P A B D,N M Q R,P E G L,N B D G,P E G I,N E F K,N B E G,N G J K,P F K Q,P E G M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k A K A,k K K Q,k B E A,k D I O,k D R O,k D S Q,k A A F,k B T T,k D S T,k D J L,k E I E,k K L A,k D T J,k J I F,k A S R,k A T S,k I B R,k I B S,k I D A,k B A S,k I B F,k D D F,k B E T,k E A B,k E A D,k D A M,k G O G,k D R T,k G Q I,k J J D,k A L I,k G J S,k J D Q,k E J M,k F F L,k G O T,k A E R,k J I Q,k D D T,k K L B,k E A R,k J I L,k I A R,k E J I,k J A T,k J B B,k J J E,k J E F,k E A K]), ([N M O R,N F Q S,P E G L,N E F K],[k A A A,k A A G,k A A M,k K D O,k A A F,k E B F,k B L S,k D T T,k E G Q,k I B S,k I S O]),
  ([N M Q R,P F K Q,P A B D,N D F K,P B G J],[k A A A,k A A B,k A A G,k A A I,k A A L,k A A M,k K D O,k K I G,k K K A,k K K O,k D I O,k A A F,k A J F,k E B D,k E I E,k A D Q,k A D T,k D A B,k D A E,k D A F,k D A G,k J M F,k A D S,k K L D,k E J B,k E J D,k I S R,k K L E,k D T D,k I Q M,k E J M,k I S G,k I B S,k A E R,k J I L,k E A B,k K I K,k J J D,k I S I]), ([P E G L,N F K M,N D F K,N B D I,N J K Q,N E F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k I B S,k E A S,k A A F,k A T S,k B E T,k G I M,k E A I,k D A B,k J D R,k I B F,k D D T,k D R T,k G J S]),
  ([P F K Q,N D F K,P A B D,P B G J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K K A,k K L F,k D R O,k A A F,k A K S,k E B E,k E B F,k E I F,k A D Q,k A K O,k E G G,k J I G,k B K T,k F O G,k J M F,k E R E,k F F L,k F R R,k F R S,k B J I,k J B R,k J D S,k K L G,k D D Q,k D A E,k D M O,k F T E,k G I B,k G J R,k D L O,k B S I,k G J O,k J B Q,k B S E,k E E S,k J B J]), ([P I L O,N D G I,N G J K,N J K Q,P A B D,N D F K,N F K O,N E G M,N J K O],[k A A A,k A A G,k A A I,k A A J,k A A L,k K D O,k D G Q,k J B J,k J D R,k D A F,k K L I,k D D E,k B M J,k G I R,k A E K,k E I A,k A M R,k E J Q,k D A J,k J E O,k G L F,k D K F,k D Q A,k I L E]),
  ([N E G L,N D F K,P A B D,N F K Q,N G J K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k D J T,k J O G,k B E A,k D G O,k D K G,k D R O,k A A F,k D A E,k D T A,k E I F,k A A T,k B L F,k D M O,k D T J,k E G G,k G I B,k B A L,k E K O,k B L G,k J B R,k J D S,k G J J,k G J R,k B A T,k B J I,k D F R,k D L O,k G J O,k K L J,k D K D,k E E S,k I K J,k J M E,k J B Q,k D O J,k E R L,k F L R,k D D O,k D K O,k K J S,k A E K,k F R D,k B J B,k E J Q,k G A D,k E F R,k D J M,k J G M]), ([N D F K,P B G J,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K K A,k K L I,k B F G,k D I O,k D K Q,k E B A,k A A F,k E B D,k E B E,k A D Q,k G M B,k K L K,k B A B,k E B T,k E G G,k B A L,k J M F,k G I M,k J B R,k I B S,k K L G,k D A G,k B E S,k D T T,k A E A,k A E R,k F R E,k I E Q,k E A I,k G I O,k E J Q,k B F E,k J D R,k E A R,k D O L,k E R K,k J G M,k G A D,k D J M]),
  ([N G L M,N A K M,P A B D,P O R S,P L O R,N F K T,P I O Q,N F K S,N L M S,N L M Q],[k A A A,k A A B,k A A J,k A A M,k A A O,k K D O,k K I G,k E A G,k E A D,k B F G,k D K Q,k E B I,k D J L,k E I F,k F T F,k E D A,k B L E,k I R T,k I T O,k G M J,k J E O,k J G M,k D E D,k D J M,k F R E,k G A D]), ([N G I L,N I L O,N F K T,N F K M,N F K S,P E G L,N J K Q,P A B D,N G L O,N F K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k B D R,k D G G,k D K D,k D L K,k D S D,k K I G,k D I Q,k D K R,k D R Q,k B F G,k A A F,k E B D,k E B E,k D J L,k D R L,k E I F,k D S O,k A A T,k A G E,k A J E,k E J J,k G B B,k G I B,k D R T,k E B T,k J B I,k I R G,k K K A,k D J G,k D D O,k D A G,k J D Q,k J D T,k B E B,k I R E,k B L R,k E G Q,k K J M,k E A R,k E R K,k J J O,k F T F,k K L M,k G J G,k I D I,k F T L,k I R K,k D T Q,k I R T,k K J K,k G M J,k E A Q,k J J M,k F E D,k J E O,k J G M,k D E D,k D G B,k F R E,k G A D]),
  ([P G L M,N I L M,N B D I,N D F M,N F M Q,N E F M,P E G L,N F K S,P F G L],[k A A G,k A A I,k A A J,k K D O,k G K J,k I R B,k A A F,k D A B,k D A G,k E E G,k I F D,k B B J,k B F E,k I E D,k E A R,k D S O,k J F K,k G M J,k D E D]), ([P E G I,P O R S,N G L M,N F K T,P A B D,N F K S,N G J L,N F K Q,P L O Q,P G I L,N E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k K I G,k J K J,k J M E,k I B E,k E A S,k A A F,k E B D,k E I F,k A A T,k A D O,k I L R,k D T J,k E R K,k F O R,k A B E,k D T L,k A T G,k I R I,k I R R,k A T F,k K L M,k G A B,k D S O,k I E B]),
  ([P O R S,N G L M,N F K S,P E G L,N F K T,P A B D,N G J L,N F K Q,P L O Q,P G I L,N E F J],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k J M E,k K L R,k E A S,k A A F,k E B E,k E I F,k B M L,k D A B,k D K M,k D T J,k E R L,k I R T,k I R S,k G I I,k A D M,k F T F,k I R I,k F S Q,k G L L,k J D O,k D O A,k D D R,k G M G]), ([N I L O,P E G L,N F K S,N F K T,P A B D,N F K Q,P J O Q,N G J K,N F K M,N F K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k J O G,k B E A,k D R O,k D S Q,k A A F,k E E S,k D T A,k E I F,k A D Q,k E I G,k D T J,k J B Q,k D J F,k K L O,k I K J,k J M E,k D K S,k E R L,k I R T,k A D M,k F T F,k F S R,k G M D,k A M I,k D B B,k A I A,k I F E,k K L Q,k D A Q,k D K M,k A G Q,k F S Q,k K L S,k E A R,k E F R,k B F E,k I M O,k I F D,k D D G,k D A G,k G I K,k G M F,k G I B,k I R I,k D L T,k J F L])
]
private def rs18 : List (List Lit × List Cid) := [
  ([P E G L,N F K S,P A B D,N F K O,N D K O,N G J K,N F K T,N F K Q,N F K M,N F K R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k J O G,k D R O,k D S T,k D J L,k D R L,k A D Q,k D T F,k I K M,k I R G,k E D O,k K L T,k I K O,k J D R,k J E A,k A M S,k E A I,k E I A,k G I B,k I E A,k A D T,k D D E,k J K M,k E R K,k I R S,k F T F,k I E E,k A I A,k A I B]), ([P J K S,N F K S],[k A A L,k A A O,k A T B,k I A K]),
  ([P D E I,P E I O,P A B D,N F K S,P O R S,N F K Q,P F O Q],[k A A A,k A A M,k A A O,k K I G,k E B D,k G L B,k A T M,k J K E,k E R K,k I R S,k F T F,k G L M]), ([P O R S,N E G L,P A B D,N G J K,N F K S,N F K O,N F K Q,P F O Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k K M B,k B E A,k D K G,k D R O,k A A F,k D A E,k D T A,k E I F,k A A T,k A D O,k J D M,k J E O,k D T J,k G I B,k E T K,k D L R,k A L F,k I L E,k D Q A,k K M D,k D A J,k A L K,k A M R,k A R I,k I K O,k J M E,k E E S,k E R L,k I R T,k J G Q,k I L K,k F T F,k D J Q,k A O S,k D M Q,k F T L,k D O A,k J G M,k G M G,k D G B,k D D R,k G A D,k F R D]),
  ([P B G J,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k K K A,k K L L,k B F G,k D R O,k A A F,k E B E,k D J L,k E I F,k D K G,k D M D,k A E I,k E I I,k E I J,k E I K,k E I L,k E I M,k E I O,k E B T,k D R K,k I K M,k J O G,k D R L,k I M K,k K M B,k E K A,k E D O,k D T D,k I R G,k E E B,k D T I,k J E Q,k K M A,k E K B,k E K F,k A O F,k D A E,k D A M,k G I B,k A G Q,k G R M,k I B B,k D L T,k A L S,k A L T,k D L F,k D L G,k K M E,k E J F,k E A R,k E F R,k E I A,k G T D,k I M O,k J E A,k A O A,k D L K,k D A L,k I K J,k J M E,k D O J,k E R L,k I R T,k G I J,k F T F,k G A D,k G M F,k F R D,k D D G]), ([N O R S,N E G I,N F K M,P J L O,N F K R,N J K R,N G J R,N E G J],[k A A A,k A A G,k A A I,k A A O,k K D O,k A A F,k E F R,k E I A,k I I S,k I O F,k J E A,k D A L,k D L K,k G I J,k I K J,k D O J]),
  ([N F K S,P M Q R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K M B,k K I G,k K M F,k B F G,k D I O,k D R F,k D R O,k A A F,k B M L,k E B D,k E B E,k E B F,k E B G,k E I F,k A A T,k A D O,k A D Q,k D G O,k A G E,k A R D,k E B T,k J I F,k B K T,k B A Q,k E R L,k I R T,k J E Q,k J G Q,k J I M,k A B E,k F K D,k I R Q,k I K K,k F T F,k I M A,k D G M,k D I A,k D J Q,k B B G,k B J O,k B F L,k A G J,k D G S,k G D J,k G M D,k B G F,k G A A,k E D O,k A M I,k E E B,k I L I,k D B B,k I R A,k D I D,k A I A,k I F A,k D A B,k G K I,k K M G,k I R O,k J E O,k J G M,k D G L,k D I G,k I L E,k D Q A,k G L B,k D A J,k A L K,k I D T,k A R I,k E E S,k I L K]), ([P E I L,P O R S,P A B D,P M Q R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k K I G,k K M F,k K M I,k B F G,k D I O,k D R F,k E A S,k E B B,k A A F,k B M L,k E B D,k E B E,k E B F,k E I F,k A D Q,k D G O,k E I M,k A G E,k A R D,k B A E,k E B T,k E R K,k F O E,k B K T,k J M F,k A G A,k E I S,k A T S,k I K K,k I B T,k D K A,k A G J,k D G S,k B G O,k D F S,k D G F,k A S L,k E E S,k A R I,k I B F,k A R K,k D A B,k F L R,k K J S,k E F Q,k J J M,k F K J,k J G M,k J G O,k D I G,k K I Q,k I L K,k D D J,k E R E,k F T G,k F S O,k G M Q,k D E F]),
  ([P O R S,P M Q R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K D O,k K I G,k K M F,k K M I,k K M J,k D I O,k D R F,k A A F,k B M L,k A K S,k E B D,k E B E,k E B F,k E I F,k D G O,k E I M,k D A J,k A G E,k A R D,k D O J,k E G G,k E R K,k F O E,k J I L,k B K T,k A G A,k G J K,k I K J,k F K F,k D G G,k J D S,k J D R,k A Q M,k D F T,k D G J,k E G S,k D Q A,k A R K,k G J O,k J J M,k F L R,k D D E,k F K J,k F T G,k J E O,k G M O,k D G L,k D E D,k I L E,k F R S,k E R E]), ([P M Q R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k K D O,k K I G,k K M F,k K M I,k K M K,k D I O,k E A S,k A A F,k E B E,k E B F,k E I F,k A D Q,k E I M,k E F R,k E I A,k A G E,k E G G,k B K T,k F O G,k J M F,k B J B,k B M J,k A G A,k F F L,k A T S,k J D R,k J D S,k D G G,k D F T,k I B F,k I K J,k A R K,k D A B,k D O J,k F L R,k K J S]),
  ([N F K M,P G I M,P I O R,P A B D,P G I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k K I G,k K M F,k K M L,k B F G,k D R F,k D R O,k E A S,k A R M,k I K J,k A A F,k B J B,k E B D,k E I F,k A D Q,k D G O,k J M E,k A R D,k A T S,k A R S,k E E L,k D O J,k E B T,k E E K,k B D A,k E I K,k F K K,k J J D,k G I O,k J M F,k F J K,k F K I,k D A L,k I B F,k I D A,k B F Q,k I J D,k D A B,k D A M,k E E B,k G I E,k I F G,k I I S,k F K T,k I S D,k I J J,k E J D,k G O T,k B F O,k E B M,k E D T,k E R E,k F L J,k J B F,k G M K,k E J I,k F R R,k I A O,k D D J]), ([P E I O,P D E J,P A B D,N A F K,N G J L,P I O R,N D F Q,N D F S,N J K R,N E G J],[k A A A,k A A B,k A A G,k A A J,k K D O,k K I G,k I J D,k I I S,k B F R,k D R I,k B D T,k B J B,k E I F,k E I G,k G O T,k E E B,k A R D,k I F G,k D J E,k E B M,k I A O,k F K T,k F L J,k D D J,k I J J,k F R R,k G M K]),
  ([N I L M,N E G J,P D I L,P E I L,P A B D,P I O R,N D F Q,N E F Q,P F K M],[k A A A,k A A B,k A A G,k A A I,k A A M,k K D O,k K I G,k K M F,k K M L,k B F G,k D M D,k D R F,k A A F,k E B D,k E E L,k A R D,k E B T,k E E G,k E E K,k F K K,k I I B,k E R B,k J B D,k J J D,k A G J,k G D K,k D A M,k E J I,k F K I,k D I E,k K M O,k G Q Q,k A Q I,k B R A,k D A L,k D A T,k G I S,k G Q E,k F S G,k D F M,k F S L]), ([P D E G,P E I L,P I O R,P A B D,P F Q R,N I L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K M F,k K M L,k D I O,k D R F,k A A F,k A K S,k B F J,k E B D,k D J L,k E I F,k A D O,k E J B,k D G O,k B B L,k A G E,k A R D,k B G M,k E G G,k E D K,k E T T,k E I T,k D G G,k A R Q,k D G J,k J M E,k F L F,k K M M,k A K A,k E R B,k G I E,k F R S,k D D T,k K M Q,k F J M,k G K G,k G K K,k I D B,k I D D,k E G Q,k F R R,k D A L,k B E L,k F K O,k F S E,k F K S,k B E K,k E D J,k I J G,k G O K,k J B D,k G Q A,k I I T,k E J I,k F Q L,k I A Q,k B R M,k G D O]),
  ([N D E G,N E F Q,N B G J,N M Q R,N E F M,P G I L],[k A A A,k A A B,k A A G,k A A I,k B F G,k A A F,k D A B,k D A D,k D A E,k E B T,k I D K,k I D L,k E E L,k A G J,k I G O,k D I E]), ([N I L O,P I O R,P A B D,P M O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K M F,k K M L,k D I O,k D O B,k D R F,k A A F,k B M M,k E E S,k A K S,k B F J,k E B D,k D J L,k E I F,k A A T,k A D O,k A G E,k A R D,k B G M,k E D K,k A B E,k D G G,k A R Q,k D G J,k F L F,k K M M,k B A I,k E R B,k I Q M,k B A G,k A D J,k F R S,k E J B,k E Q F,k E Q E,k D D T,k K M S,k K M R,k A I Q,k D F A,k D O J,k G Q F,k F R G,k F J L,k G K G,k B R E,k D Q L,k F R R,k G E K,k G B G,k G Q O])
]
private def rs19 : List (List Lit × List Cid) := [
  ([N O R S,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k K D O,k K G K,k K M F,k D O B,k D R F,k E F R,k E I A,k E I D,k E I F,k A A T,k A D O,k D G O,k A R D,k B M J,k K M T,k A B E,k J D R,k J E A,k B E G,k I O R,k F K T,k E J B,k E Q F,k J E F,k I G T,k G O M,k D A J]), ([P F K M,P J Q S,P A B D,P I O R],[k A A A,k A A B,k A A G,k A A J,k A A M,k K M F,k K O A,k D R F,k D R O,k A A F,k E B D,k D G O,k F K B,k A R D,k E G G,k F O E,k B D I,k B I O,k E G J,k B E E,k B I Q,k E B K,k J D S,k B E G,k F K F,k F L B,k J J B]),
  ([P J K Q,P J Q S,P O R S,P G J K],[k A A A,k A A B,k A A G,k A A J,k A A M,k B E G,k D R F,k A A F,k B J G,k E B D,k A R D,k E G G,k F K F,k F L B,k B K Q,k J I L,k F K D,k E G J,k E B K,k J J B]), ([N E I L,P I O R,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k K I G,k K M F,k K M L,k K O A,k D I O,k D O B,k D R F,k A A F,k D A J,k D G O,k J E O,k A G E,k A R D,k D O J,k E G G,k K M B,k F K J,k I S B,k E I M,k E J D,k G O M,k J F A,k K O B,k K O D,k G J K,k E B Q,k J D Q,k J D S,k D O R,k B L L,k D G J,k E G O,k F J T]),
  ([N J K Q,P I O R,P A B D],[k A A A,k A A G,k A A I,k A A J,k A A L,k K I G,k K M F,k K O A,k K O E,k B F O,k D I Q,k A A F,k A D Q,k J E O,k J F A,k A G E,k E G G,k E J Q,k K M B,k K O B,k J D S,k A E R,k E I M,k D G J,k J M F,k K M M,k K L G,k A M R]), ([P I O R,P A B D],[k A A A,k A A B,k A A G,k A A I,k K I G,k K M F,k K O A,k K O E,k K O F,k D I O,k D R F,k D R O,k E A T,k D G O,k F K B,k J E O,k A R D,k K O D,k F K F,k I S B,k J F A,k J I K,k E J D,k G F B,k B I E,k A I E,k B I F,k I G I,k I E F]),
  ([P E I L,P Q S T,P D E F,P G J K,P J K Q,P M R S,N G J M,P I L M,N E F K],[k A A A,k A A M,k I D B,k I B T,k E B F,k I G M,k I S O,k F D E]), ([P F K M,P J K Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K I G,k K M F,k K O A,k D I O,k D O B,k D R F,k A A F,k E J M,k A S O,k B F J,k B J G,k E B D,k E B F,k D J L,k A A T,k A D O,k A D Q,k D G O,k A R D,k E G G,k A E R,k F O E,k A A S,k E T M,k B E G,k K O D,k A R Q,k F K F,k B K Q,k B L S,k D T T,k E D G,k E E I,k E G J,k B E F,k F K D,k E G Q,k F K O,k E B K,k I S O,k B E I,k K I E,k F L I,k J J B,k E J D,k D D J,k K O I,k E J L,k D A J,k G K B,k G O M,k D O O,k J E T,k G L Q,k D E B]),
  ([P J K Q,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K D O,k J O G,k K I G,k K M F,k K O A,k K O J,k D I O,k D O B,k D R F,k E A T,k A A F,k E B D,k A D Q,k E I K,k D G O,k A G E,k A R D,k E G G,k J M F,k K O D,k F K F,k J I K,k J I L,k B L Q,k E E I,k E G Q,k I B T,k D A J,k G J K,k D O O,k F J R,k D G K,k J E M,k J E T,k I S B,k G O M,k E J D]), ([P D F Q,P D E I,P A B D,P Q R T],[k A A A,k A A B,k A A G,k A A M,k A A O,k K D O,k K I G,k K M F,k K M L,k K O A,k K O K,k D R F,k B F J,k A J O,k B O R,k E J D,k D G O,k E B M,k A R D,k E D K,k I S R,k I S B,k I L G,k J K E,k D G T,k J G O]),
  ([P I O Q,N G I L,P A B D,N D F Q],[k A A A,k A A B,k A A G,k A A J,k A A L,k A A O,k K D O,k K M F,k K O G,k K O K,k D I O,k D R F,k A K S,k D J L,k E I F,k E B M,k A G E,k A R D,k D G L,k A R Q,k G Q L,k I L E,k F L J,k D D E,k E R E,k F R R,k F R S,k G M L,k D E D]), ([N E I L,N F K M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K I G,k K M L,k K O A,k K O K,k D K Q,k A A F,k D A J,k B F J,k D O J,k E G G,k A I M,k E D K,k I K J,k J D Q,k J D S,k A G Q,k B K D,k E G M,k K O L,k G Q B,k K O M,k A L S,k B I J,k D Q A,k D L F,k D O R,k G J K,k A K A,k E I M,k K M D]),
  ([N F K Q,P E I L,P G I M,N B G J,P B E F,N M Q R],[k A A A,k A A B,k A A G,k A A J,k A A M,k J M E,k B F G,k D R F,k A A F,k B F J,k A M R,k B D F,k A R D,k E G G,k E D K,k A M S,k A O J,k I L G,k A F M,k D G T,k A F F,k I L S,k I B L]), ([N F K M,P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k K D O,k K I G,k K M F,k K M L,k K O A,k K O G,k K O K,k K O O,k B F G,k D I O,k D R F,k E A S,k A A F,k D J L,k E I F,k A A T,k A D O,k D G O,k E B M,k A G E,k A R D,k A T S,k E B T,k E G G,k A B E,k D G L,k A R Q,k I K K,k J D S,k F L J,k A G J,k G D J,k B D S,k B I L,k D I E,k A L K,k K O Q,k E F M,k A R I,k E I K,k E O T,k E R E,k F L O,k I B R,k I B T,k F S O,k D A B,k E E I,k E E L,k E E Q,k D E E,k F L M,k G M M,k B O A,k F R R,k J B F,k D D J,k E J I,k K I Q,k I A M,k J G O]),
  ([P A B D],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K I G,k K M F,k K O A,k K O K,k K O R,k D R F,k A A F,k B F J,k E B D,k E B E,k E B F,k D J L,k E I F,k A A T,k A D O,k D G O,k E B M,k E I I,k A R D,k E G G,k F O E,k B A L,k B A O,k E K Q,k A B E,k A R Q,k E R B,k J D S,k E D G,k E E I,k I S R,k B B B,k F L J,k D O O,k F K O,k E J D,k E Q F,k A G L,k G E J,k D I L,k K E R,k G Q S,k G D D,k I D B,k B Q T,k D A J,k F S A,k G K B,k I F M,k F S G,k D F O,k F T B]), ([P G J K,N D F Q,N M O R,N B F K,N D F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k K O S,k D R F,k A A F,k B F J,k B O S,k B Q A,k B Q D,k A R D,k D Q J,k E G G,k E D G,k G I E,k F E G,k F K O,k A O K,k G K D,k D M S,k G D B,k G Q S,k B Q J])
]
private def rs20 : List (List Lit × List Cid) := [
  ([N B D G,P I L R,N M O R,N D F Q,P A E G,P A B F,P F Q S,P J M Q,P F J M,N O Q S,P G L O],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k K O S,k A T L,k D R O,k A A F,k A A R,k B O S,k B O T,k B Q I,k B Q J,k A T K,k B E T,k E E I,k E G G,k G I B,k G Q R,k A K E,k G Q S,k E G T,k G K J,k G K K,k D M S,k E L E,k F M S,k B Q T,k A M T,k F S S,k G G B,k G F T,k J F O,k G S T,k D M R]), ([P K Q R,P B D M,N M O R,N O Q S,P I L R,P A B F,N G J K,P G I O,P F K R],[k A A G,k A A I,k A A J,k A A L,k K D O,k K O S,k B B B,k A A F,k E I F,k B Q D,k E G G,k E L D,k F F L,k G F T,k J B M,k G S S,k J F R,k D R A]),
  ([N D F Q,P F Q S,N M O R,N O Q S,P F K R,P G L O,P J M Q,P F J M,P O R S,P I L M,N B F K,N D F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k K O T,k D R O,k A A F,k A J F,k B F J,k E B E,k E B F,k B O S,k B O T,k B Q B,k B Q D,k B T K,k D M D,k J B G,k B E T,k B L S,k D Q J,k E G G,k A G D,k E D G,k B A M,k G I B,k G Q D,k E G Q,k G R E,k B B K,k B S Q,k D L L,k B Q M,k F Q I,k E L A,k K Q A,k G B L,k G E L,k B S E,k G K A,k A K M,k A D E,k F J R,k F K A,k B Q K,k D I S,k D O O,k B I O,k A E S,k A Q B,k D K F,k G O O,k K Q B,k D T D,k E O J,k G F Q,k E E E,k E L E]), ([P F K M,P O R S,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k D R F,k D R O,k A A F,k A S O,k B F J,k E B D,k E B E,k E B F,k E I F,k B O S,k B Q D,k B Q F,k A R D,k D O J,k E G G,k F O E,k B A O,k F O G,k G I B,k E R S,k F A I,k F O D,k B L S,k D Q J,k E D G,k E G J,k E D K,k A M Q,k B L R,k E G Q,k F K O,k D M Q,k D O L,k I S O,k G K D,k K Q D,k E S J,k E S L,k B B B,k E G T,k E B M,k F J O,k B S Q,k J R J,k E B K,k J J B,k E S R,k F F F,k F Q F,k D M D]),
  ([P J K Q,P M R S,P I L R,P B D J,N F K M,P K O R,P O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k D K Q,k D R O,k A A F,k A L B,k E S R,k B F J,k E B D,k A E F,k B O S,k B Q D,k A J E,k E G G,k A L A,k J I L,k G I B,k D Q J,k E D G,k E G J,k G I T,k G J E,k G J M,k E T D,k J J B,k A J T,k E S L,k I S E,k I S K,k I S L,k D L Q,k G S M,k F J R,k D R A,k J F M]), ([P Q S T,P K Q S,P B D J,P A D F,P E L O,P O R S,P I L R,P D F K,P K Q T],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k E M L,k B L L,k D R O,k A A F,k E S R,k B F J,k E B D,k E I F,k B O S,k B O T,k B Q D,k E M R,k E S T,k A R A,k E G G,k E B M,k G I B,k G L D,k J E L,k J E O,k G J E,k J D S,k I R O,k D R A,k D L R,k I L S,k B F T,k G S Q,k I L E,k E D G,k E D O,k D Q A,k F B B,k I R S,k G G I,k G L M,k E L M,k F S T]),
  ([P E G J,P O R S,N F K M,P I L M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k D R O,k I K J,k A A F,k E B D,k E B E,k B O S,k B Q D,k E G G,k G I B,k B S Q,k D L K,k D L L,k F Q F,k F Q R,k J R J,k A E T,k B F L,k E B K,k E B L,k E T I,k E D O,k B L I,k G K Q,k E S S,k J D T,k E G Q,k K Q F,k E B M,k E B O,k E B Q,k J D Q,k J D R,k D Q Q,k E G S,k A R A,k G L D,k G J E,k G J M,k E M K,k K Q G,k I L S,k E G O,k E G T,k G L S,k I R M,k E T E,k E M R,k D T Q,k J J M]), ([N J K Q,N Q S T,N F K M,N E G J,P I L O],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k K O S,k D M E,k D R G,k E B M,k J D R,k A A F,k B F J,k E B E,k B Q D,k B Q F,k B D B,k A R D,k B L F,k D Q Q,k E G S,k E G T,k B L M,k E G G,k F J G,k A R A,k G L D,k E G O,k B F K,k G J E,k G J M,k E D O,k F M M,k I R M,k D M J,k E S F,k F K R,k J J M,k E D K]),
  ([N Q S T,P K O R,P O R S,N F K M,N E G J,P I L O],[k A A A,k A A B,k A A G,k A A M,k K Q J,k D M D,k D R F,k A A F,k E B D,k A R D,k F K F,k J I L,k J J B,k E G J]), ([P J K Q,N E G J,P M R S,P O R S,N G I L,N F K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K O S,k B F G,k D M D,k D O B,k D R F,k A A F,k B F J,k E B D,k B Q D,k B Q F,k B D F,k A M M,k A R D,k E G G,k B S S,k D L K,k D L L,k F K F,k J R J,k J I L,k E B K,k D Q J,k E D G,k K Q F,k K Q K,k G J E,k F K O,k J O R,k D M L,k E S L,k I S L]),
  ([P O R S,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K O S,k K Q E,k B F G,k D R F,k D R O,k A A F,k E B E,k B O S,k B Q D,k B Q F,k B F F,k A R D,k D O J,k E G G,k G I B,k I K J,k K Q I,k B K Q,k D L J,k B S Q,k D L K,k D M D,k F J F,k J R J,k B F K,k E B K,k E B L,k E D O,k K Q K,k B L I,k F K I,k J D T,k E G Q,k K Q L,k E B M,k E B Q,k J D R,k B L L,k D Q Q,k A R A,k G L D,k G J M,k E R T,k E S F,k I L I,k I R O,k D M M]), ([N J K Q,N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k K Q M,k D O D,k D R G,k D R Q,k A A F,k B F J,k E B D,k E B E,k D J L,k E I F,k B O S,k B Q D,k B Q E,k D R E,k E I A,k E I D,k A R D,k D O J,k E G G,k G I B,k B M J,k J D Q,k J D R,k B T D,k D L K,k F Q G,k F J M,k I K J,k J B G,k A E T,k E G Q,k F A I,k F O G,k I Q M,k E T I,k A G D,k D Q L,k E D K,k G K T,k F Q J,k B Q G,k E L D,k G D B,k G F R,k G K D,k G S O,k F K S]),
  ([P A E I,P F Q R,P J K Q,N B F J],[k A A A,k A A B,k A A J,k A A L,k K D O,k K O S,k D O B,k E I F,k F Q G,k F Q J,k G F Q,k E L D]), ([P F K M,N E I L],[k A A A,k A A B,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k K Q E,k K Q O,k B F G,k D A J,k E B D,k D J L,k E I F,k B Q F,k E I A,k E I D,k B F F,k F F L,k F A J,k I Q M,k A G D,k E S J,k K Q Q,k B T B,k B T D,k G O O,k J E I]),
  ([P B D J,P L O R,P I L O,P D J Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K D O,k K O S,k J E A,k B F G,k D O B,k D R O,k A E F,k E I F,k B O S,k B O T,k E S S,k B F F,k E T F,k G I B,k E E F,k J E F,k D L J,k G O M,k I O L,k E S J]), ([N E I L],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A O,k K D O,k K O S,k K Q M,k K Q O,k K Q R,k D R F,k D R O,k A A F,k E I F,k B O S,k B Q F,k E I A,k A L B,k A R D,k D O J,k G I B,k I K J,k B S Q,k D L K,k J E A,k K Q S,k F Q F,k J O R,k D M D,k E S J,k I O R])
]
private def rs21 : List (List Lit × List Cid) := [
  ([P I L O],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K O S,k K Q T,k A A F,k B F J,k E B D,k B O T,k B Q F,k A Q K,k B G O,k E G G,k F D Q,k G L B,k G K K,k G K R,k E I A,k E S G,k F F R,k A T I,k E D G]), ([P F K M,P O R S],[k A A A,k A A G,k A A I,k A A J,k A A M,k A A O,k K O S,k K Q T,k A A F,k E B D,k B O T,k B Q F,k E G G,k B A I,k F O E,k B A G,k E E I,k E S G,k G K K]),
  ([N L O R,P F K Q],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K D O,k K O S,k K Q T,k K R A,k E A S,k A A F,k E B D,k E I A,k B O T,k B Q F,k D S D,k K R B,k A T S,k I K J,k G I O,k E E I,k E S A,k J I L]), ([N F K M,P F K Q,N M Q R],[k A A A,k A A B,k A A G,k A A I,k A A M,k A A O,k K D O,k K O S,k K Q T,k K R A,k K R D,k B F G,k D R F,k D R O,k E A S,k E A T,k A A F,k E B D,k E I E,k B O S,k B O T,k B Q E,k B Q F,k A R D,k A T S,k E B T,k G I B,k G I J,k G I O,k I K K,k D L K,k A K A,k E S A,k I K J,k E S J,k J I K,k E E K,k E E L,k I O M,k I Q J,k D R E,k E F R,k J I T,k E F G,k D M G,k I O Q,k E S L,k B S R,k I S J,k F Q F,k G S L,k E T A]),
  ([P J K Q],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A L,k A A M,k A A O,k K D O,k K O S,k K Q T,k J O G,k B F G,k D R F,k D R O,k E A T,k A A F,k E B D,k E B F,k D J L,k E I F,k B O S,k B O T,k B Q F,k K R D,k A R D,k E B T,k E G G,k F F L,k G I B,k B K T,k K R E,k B A I,k E R S,k F A I,k K R B,k B A G,k G I O,k A G D,k E F R,k E S G,k I Q L,k G K K,k E S J,k E E K,k E E L,k J J D,k F K K,k G R B,k G I S,k B Q L,k G Q M,k E S S,k G F Q,k D M D,k J D B,k E L D,k B S R,k F Q I]), ([P E G J,P L M Q,P D L M,P F Q R,P I O R,N B F K],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A O,k K D O,k K O S,k K R F,k D R O,k A A F,k B J B,k D J L,k E I F,k A A R,k B O S,k A G D,k G I B,k B Q R,k G D D,k J B M,k J B O,k B S R,k D M O,k F Q I,k F S I,k E L D,k G F S]),
  ([P F K M],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K O S,k K Q T,k K R A,k K R F,k K R B,k B F G,k D R F,k D R O,k E A T,k E B A,k A A F,k E B D,k E B E,k E I F,k B O S,k B O T,k B Q A,k B Q E,k B Q F,k E E S,k E B M,k D R E,k E F R,k E I D,k A R D,k B G M,k E B T,k E G G,k B A I,k F O G,k G I B,k G I J,k E R S,k F A J,k I Q M,k B A G,k D L O,k G I O,k E S J,k E S G,k F O B,k G O Q,k G R F,k G K K,k G K L,k B I I,k B Q O,k E E L,k B I G,k E T J,k F K K,k G I S,k K B F,k B I R,k E F M,k F M K,k G S R,k K R G,k A O G,k D M D,k D M O,k G D B,k G Q Q,k B Q I]), ([N O R S],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K O S,k K Q T,k K R A,k K R F,k K R I,k B F G,k D R F,k D R O,k E A S,k A A F,k E B E,k D R E,k E F R,k E I F,k B O S,k B O T,k B Q E,k B Q F,k E E S,k E B M,k E B O,k A R D,k A T S,k E B T,k A R B,k B J B,k G I B,k G I J,k B L J,k G I O,k I K K,k D L K,k A E I,k E R T,k E S D,k A E G,k I L B,k I L E,k I L R,k J M E,k I M M,k B S R,k D M G,k F B D,k E F G,k F Q F,k G E S,k K B S,k G E Q,k F Q I,k F M L,k G S L,k E F E,k I R J,k J J M,k E K T]),
  ([P I O R],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K O S,k K Q T,k K R A,k K R F,k K R I,k K R J,k B F G,k D R F,k D R O,k E A S,k A A F,k E B E,k E I F,k B O S,k B O T,k B Q F,k E E S,k E B M,k F K B,k J E O,k A R D,k A T S,k E B T,k G I B,k G I J,k K M B,k G I O,k I K K,k B S R,k D L K,k E R T,k E S F,k I L B,k I L R,k J M E,k D M G,k F B D,k J J M,k D R D,k E F E,k K B S,k F M L]), ([],[k A A A,k A A B,k A A G,k A A I,k A A J,k A A M,k A A O,k K D O,k K O S,k K Q T,k K R A,k K R F,k K R I,k K R J,k K R K,k B F G,k D R F,k D R O,k E A S,k A A F,k E B E,k E I F,k B O S,k B O T,k B Q F,k E E S,k E B M,k A R D,k A T S,k E B T,k G I B,k G I J,k G I O,k I K K,k D L K,k D L R,k E R T,k I K L,k I L E,k I L R,k J M E,k D Q A,k E F Q,k D T L,k F B D,k J J M,k G E O,k E S F,k G L J,k I R R])
]

private def rupSteps : StepTree := .node (.node (.node (.node (.leaf rs0) (.leaf rs1)) (.node (.leaf rs2) (.node (.leaf rs3) (.leaf rs4)))) (.node (.node (.leaf rs5) (.node (.leaf rs6) (.leaf rs7))) (.node (.leaf rs8) (.node (.leaf rs9) (.leaf rs10))))) (.node (.node (.node (.leaf rs11) (.leaf rs12)) (.node (.leaf rs13) (.node (.leaf rs14) (.leaf rs15)))) (.node (.node (.leaf rs16) (.node (.leaf rs17) (.leaf rs18))) (.node (.leaf rs19) (.node (.leaf rs20) (.leaf rs21)))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok : checkProof initClauses origSpecs rupSteps = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have he10 : EvalCl fn [P J K M] := ⟨P J K M, List.Mem.head _, p9⟩
  have he11 : EvalCl fn [P D F J] := ⟨P D F J, List.Mem.head _, p10⟩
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

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1

theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_case1Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1.main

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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,true)],[(583,false)],[(839,true)]]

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
  (cond (Nat.blt j 8) (cond (Nat.blt j 4) (cond (Nat.blt j 2) (cond (Nat.blt j 1) 0x1103bc0102f80102fc00c3a800c2c00082c401230a909874380401360ba95280400ad0a509876180400a009865180401300ba93180400f90b743180400f70a743180400f509743180401260b632180401240963218040122095321804012006532180401200ba93080400e90a743080400e709743080400f80b321080400f609321080400f4053210804006800fdcb404006600edcb404006400dcb920400ee00dba9004060032a1c0101e00dcb620400e800ba9660400e600ba9640400e400ba9620403402e9d90101000d97640403802e5d90101500d87620404c0321d88101100b87620403c00002bc100a8762040304009876404028000007c10098762040000007f040372d4810040087646040000000f04021d91010029c0299504100294025950c10028c025950410028402195041001fc01d950410019c02dd0c0100194029d0c810018c029d0c0100184025d0c8101f00974300407401d90cc1001c401950cc1001a40321c8c10019c02a1c84101e00c742504070029d094101a00a742304060029d084101674021d084101400754270407c019508c10021003c600743240403401d0c84100000033c100743120403c021c854100d00872130401001d085c10000002fc100742130402401cc84010070053214040000009f04021c80c10000001bc10032102040000005f04000013c1 0x1009944eb61d082410098c4e321d08241004db21d04241003a5d94c424100993e1c842410098ba1c842410098361c84241008fb21c84241008d44aa1d084241006cc3fb72e01006c43f72e601006bc3b72e601008e43faea601008dc3f6ea601008d43b6ea60100307700cba850402311a50dcba980401a30fdcb680401a10edcb6804017f0dcb9680402290fba9680402270eba9680402250dba9680401770dcb76804016c0fda76804016a0eda7680401680eca7680401660dca7680401640fba7680401620eba7680401600dba7680401630dc97680401611f10ba97680401680fe87680401660fd87680401640ed87680401620ec87680401600dc876804013e0eb876804013c0db876804013a12d0da876804013812b0ca87680401361290ba876804013412c0e9876804013212a0c987680401301280b9876804012e1260a987680401270fdcb580401250edcb580401230dcb9580401ad0fba9580401ab0eba9580401a90dba9580400fb0dcb6580401a50ba96580400fc0f409876580400f50edcb3804017f0fba9380400f10dcb63804017b0ba96380400f20ea09876380401770ba95380400e609875380400e70dcb4380401710ba943804013a0dc74380401380db74380401360da74380401340ca74380401320ba74380401300d9743804012e0c9743804012c0b97438040104800) (cond (Nat.blt j 3) 0x4033cfec842904033aedc84290401479402a610c100323b00a85450403341b9165cba8429040367fed7429040365fec7429040363fdc7429040361edc742904033f7fb2dd0a4100cf7fa9d0a4100cefb69d0a4100ce7b29d0a4100cdf729d0a4100cd44c72e9d0a4100ccf6e5d0a4100cc45b76a5d0a4100cbc5af2a5d0a4100cb488bfa1d0a4100cac883f61d0a4100ca47fbb61d0a4100c9c7f3f21d0a4100c947ebb21d0a4100c8c7e3721d0a4100412b00416800316900227300bf47c83df2e1d0a41003df2e990a41003d72e950a41007a369d50a410079b61d50a410079321d50a4100bfb2d950a4100bf321950a4100be85df5d950a4100be05d71d950a4100397b2e8ca4100ae3b2dcca4100ad83872e9cca4100ad03ff6a5cca4100ac83f72a5cca41002ef2e98ca410059f1d94ca410049ffb6a06410049fb72a06410049fb6ea0641004942c7b2ea06410048c2bf2ea086410049f6e608641004972e608641002a72e9c86410039f2a5c8641009d37210864100a9fb1d0864100a9769d0864100a8c5e3e1d0864100a845dba1d08641009fc5d361d08641009f45cb21d086410039ffb6a02410039fb72a02410039fb6ea0241003941c7b2ea024100a803f71d950241003841b72ea08241003972e608241001a72e9c8241009af69d08241009a44fbe1d082410099c4f3a1d08241 0x1011bb213b4ac1012871d3b4ac100baf6a3b0ac1011f75d3b0ac1011ecdc21d3b0ac1011e75d3a0ac1011df1d3a0ac1011d69d370ac1011ccda21d370ac1011c71d360ac1011be9d360ac1009a6e9f20ac100a9ea5f20ac100996e9320ac10119c59edd320ac1011969d320ac10118e5d320ac1011b995320ac100abc8eeea31cac1010f4cca1d318ac100aac8deea310ac1010e4cba1d310ac1010dccb21d30cac1010d49c65d2a0ac101181952a0ac1010889b65cea0ac1010f19529cac1010e995260ac1010e19525cac100bfa1d3486c10088ee8b206c101095d0b206c100ab5d97086c1007f6e93086c100bd21d3086c100ac5d8f086c10108a1cb086c100fe5d0aa06c1002be4ea10681002b58ea106810029d8e610681009ed94dc86c100f989e595d0c68100fdd4d8c868100fadd0b202c100afa1d3082c1009edd8f082c100f95d0aa02c100fa9c86102c100ad9d06082c100f99c86082c100ef4ac9d0a042c100ac1d2084281009b58c5c82c10098594dc42c100eb08fd95d0c28100ea945d0c281008ed95d04281008e595cc4281008dd95c84281007e7fb72a241007f7fb7262410068fb2e9524100ec86872e99524100ec36e59524100ebb6a59524100eb32a595241007a7fb6a0a41007a7b72a0a41007a7b6ea0a410079c5cfb2ea0a41005c72e994a4100cfbfb610a41)) (cond (Nat.blt j 6) (cond (Nat.blt j 5) 0x137433a1640fdc768052f8bacbe415084201096531807b7084241315420a046d4258c420100ff772bfa2c100fefb2bf62c100fefaebf62c100aafb6ff22c100fcfb6bf22c100fd7aebf22c100fcf6ebf22c100fc6ebfb628100fd6e7fb6281009ff6ffb228100faeebfb228100fbee7fb2281009e3aff7228100f96ebf7228100f8f6ebb22c100f9f6e7b22c100efeebb7228100da72eba1ec100e9f6a7a1ec100e972a7a1ec100e8f2a761ec1013ab73a1da81013a36fa1da810139b2fa1da81013936ba1da810138b2ba1da810138367a1da81012fb27a1da81012f32b61da81012eaeb61da81012e32761da81012dae761da81012d2a761da81012c8ca6eb21da81012c2e721da81012baa721da8100ff21fb2128100fda9d7712c1014c2997712c1014ba197712c1014b0ea5d97712c1014aad97612c100bdee97212c100faa9d7212c101492d97212c10148a997212c1013fd48196ea5281006a4f88cb65d6a12c10069d3f2596a12c1013ea5969d2c10138ae75d0e8101382db5d0e81012fad75d0e8100dbdd9710ec1012eaa71d0e81012e2db1d0e81012dad71d0e81012d2571d0e81012c9971d0e81012c25add0e81012ba56dd0e81012b196dd0e81005ae5aa10e81005a656a10e810059d96a10e81012925a9d0e810128a569d0e8101281969d0e81011f9965d0e8100bd6ea3b4ac1 0x429c69594ea0ac14be0f83f232c0aa1c5eca6329041c42e98c6010149c75d6f0abc3161eca6429041f81bc00cc9c29452bd18372996012200032bb0f10f54b71002e994011fe00decebc8dc38d3d4032e3685bf4e82b83ba07b0054212042e94860100a532104d8c64690eb0bf4bb4f100ba630049981e81ed8ed086811b2d3a0ac1fe821090403e02fa3ec0760780774380dca63804bb58ea0868163a721a053a7720842411b6011b4fbcfc419932f946150bfc20f7013c91b11e0ff922f84604cbf95cc1b0b80580ac84a94e4fd83b02e990e013c03f729012a4edca6490402a608c11e84e620032a58014ad4a30fdc968045d07bbb725ca41dc9e87b05a3b23780680650b6310804ef58e5c86810139c63f31354fa46f1371272e58ea0ac130d13a0fdc658042bceb4dccd382d4c4201010f538d0b42e590e0157b3ee00eda8504b9d0bc03f721012a00f82ec5273e40ba3fa2b4312c92274dcae87b04e9cdb4aeda9649043f8582592a0ac10fda958042e594e010b9631804c590828113d536421a04254c420101080fc0aa802a5d0c157a47f46b0fda968044f3b6a50a41eda9549042d94c601539421a051d001460e90b51d1944dc04f53b23aa00edca5043fb6a6010fdca68043f72a6012a80d80642b026a0a40aa0e44600ba6538044c404644363ea3ba0f42a22360ae0a827612c12a) (cond (Nat.blt j 7) 0x1239da7ec2b045d02c036994e010dba63804cf005a44fb47d18dbd0cd1b42bce9c8f43843d873e50fc0ff20480acc04fa3b05a30ae47c211a90c0e988f038003b6e14100edc850403b721c112b0f20704f106c52b4bf4af32900c874304dd8da87f8882a771da815b23bf3ed0f60f7fdc2109043e0ab03e405790a747506b5ec0b84a96320683a35fa4ed0fec76804ce2e57212c106475252d0b96508042f02e5946012ef2b53c2e54c60108ca03d09b8dd95b04012cc372a56013681f60149d2f42a0372596011660fec95804032a54811e095c843a047c4fd4897fa10c2413624ac320dcae84b042be57290e810642108050ea08681070019e4a959c0f8c2ade0b03f51390643bd0a927d539015993b180a55ff54dc11892e8c996e53311d92d81d0699498372a5a013fb3bb2f90e507823f36726753f1ed0a7cb9e87b054d83fb2da016362ad27917b0be0db65380402d94d010b1721a80b04036e59010bd077639821a041dfb6084241b97d82b0403a933b161a95c84b044818853c13f9088fa149078bb2a50a415720aa009532304194c4201eca932904c6508281560003fb29a01245b4ccc4e42ad3a46ec04ae00eca850439c39470fb965805188b80012d0fedb980423380ea0e0432014b56905b5b4294a112f1311332ed752e43fb2e6010feca9804becb8c68468d5815885075 0x59cc8e83fb6ce010a257300fec8505088889cc9ca51f3b720864147d2fd2f93e54f20ac1320653982b05b917d45d565e7134a6dc95a043fb69a011bf202aaa5320ac116b539420a053ccdad8e94e484281edc810906cf6a4a81a92c81b0404aa46a1365e66e732a0b516f01c948cc7e470ad3310eca95805bee54ea0ac146d017c01c5288fe8d088c03101c0cb84e47c1be45951b1c1341ac12f0e31ee00fe549441ab008b802594c8132f32b1286f6469015a08a82fce6fe24025d4c81c87532904fd8847c4e65a04fc0a61783ea3f0272b6d875a042d94c2010858d82ec46c014e5d06812f65e04be163539721a04a01580888fc00372a1413eb3ed4754af0644bf009753605698c6792226395a24f84f407e16e17e1703e2ca95429043f6e5a010fedb6804f956e44e84f58f92dc25cc42010fed76804313a66e5f70ac126e0f50f422200bae1cf086c1639741a06db61ce810f0016dcf851a5856d00965360561b612b085c82a46d03d43f0bd03fdafc3e90c805b85b568dfd19d3ecebcedaec76a0466691c4cc54c36e99601288e44b82594c2013ee2b2578434537210a0405b00da643804ce4f8cd0f8013d0ea17ad1e8010c404112b47b3e353a741a0436e94e01012895e98e9d06810b52b9185013b8e895e10e91d1ae9190fb0fe8015080011221250965208051f8494ae3fb084241))) (cond (Nat.blt j 12) (cond (Nat.blt j 10) (cond (Nat.blt j 9) 0x468c91f6387dca1225a8017f55fd1e4dc59c76e7a1ec17a30954218047c06a0032e08c133c662314b1c6687693be33e1f25b4fdca429046db7e82b045e81a98ee0868153a821a0461ef96ba53a04657f0002e5c8c163b721a042a07ac36e54e012e1b95ca4b055e805af0bf32b53a721a0406674774558c1e16ed09c9a45ddbf09ec3a16e41a11a48c5dc138c1a7b6e086412c37194e013330725a532f726639342ec36e90e0132a53a421a054f422a557901989a954f96d90889905c9bdc9d82e038d6d018d1902c436594e012350fed938054e9082813b106953a210a064f6e8a81365018f08a036d90e0176d132653b82b042a17b92cb6eba1ec1b64c82b058b0684db806370b80685a9610e54cd6ac2e90f4fdc8e5da5707912a6a86a223526f17600b965605bbcd5fa0b953080402e54c810fb00b653604973c4af954a82b05f0ee00dca92049c45d46985dc5e88843ac4a14d90828152a0eca65804e859c14d88428162cf698a81a62c81b0405b13691711a326b5eb0e74e13bf16d13e3253275fd6253751a91630ee164344018a89a16c1499b57e0ad4300fd2281693ea06c67b26267513806060936806606307a10398ef84f4c914e6086816232ee5f20ac1011d509cbadbb818bf720824100dc825057bcdcc2b14e504281a94c21b0406224fe4d5d82950a03d488058505b83e2064 0x1179a73c21b04db6d769ce814bc0198d8cc03fb61014ec386e4b904a03fb6d6017641290681665e14a5123639088886bccb480cddcc945c119d1945844b003226e45b02236c30fb0fc23408a22b22c43a2287f85a2019e45fcdad38c07e26e95ae004320304194c82010b5320806d761ce81c8731090401d8c441223099c85e0d912f002fb337167c84310904fe806b9704e96d4347947762d2772755a572666b5ff5ef6c8b92ccaa4ceccf44adbb888d3b54a48843698c60101ae8a8da1e5358acae5946d56f07f3b16ab6f66e86b17ac421062edba42904a33e0db965804ae598460b07e943a820a0596e90e8195ba43a059987f10a1016db210e8101ac01d8de0ca8c98ca1991b947e81e6d8f20ac11f70db63180402eb6b06333ab7740db943804e99af46fc0321d1415ff3825d4c6015a66e3226174753a82b05d825ae9d6815b8132785c45edc820906e5320ac1b93c82b045c46010c6082c1319820a06e7210e810db93180405e55b50ed4792bf3251fb019f83fd5e82bd7c97c0a810f81fc6b9281cccac81a09a8036e98010a35ceec453b43143332d5bd5e35b30f32b34e74772bd0f200a753205cfc3acfa83b1953a410a043dcea4067a6207730ab27c5765ee43a0fb5ec07b47c06426650ee04e4ac98e002e98c811f17a61a972e2ad1a71ac3733756731440c1d01ec021080c1070) (cond (Nat.blt j 11) 0x54bc010c40c1074ed84109045b4cf401818335a60ad1ab087f41c94b17f8912b76f2742e613a6bc01ca5afc5060c96942b06a9895dd0367d67b32f32d12b12a26800b9654054a89b06d418251356681b73f23ac01c9c2a8a8daf43060c168d88dfd16e57ffb71c864176b1be57826a1c99405347280a81a64149cee451266276771aa4ef0cd94a844249889bcb841847e0252b2b36b36673a94ff00c8819c6bd2992906805ac03611a41246752312a30a607a6396350612bf2b173c27316552913a13b014c5c9468ced8183917e5241236741a74ec5fe4f000feb850588c2909f4777e14af47d0bfee771da814fc52642c36a7310fed86805ca3b710c64132c01abd98c1fd3deebb1da813a056e733019ed3f403fa61410fe9658045e83e8c859ac89c9e41f01947a803ae58012b62a800edb620534fd5006f66f90792245f2662453f1e1381e97677612f42357af401b0cb86819a899868c93362fc286890d826361a537a3743e00740f101bd598504fb747a0bcccd46850d48d05d97c403b728c15aa4a823600feca5050c6a02c13ec2366e44e46ea7e743cdc9ea7b07b7290a412381a123796ca43a0406a430dd9288fa006f06ed639213cddb04c55241c08a8cd4dfce8c781ce0bac8b1e98717717a06377a16e5e932d2f32ed17826246f46d1f5169112848bdcea08681b5ca73a04062a 0x5de509dee0776306853b6ef6695a33230feb9680422ee23e2fc2b61e62b74a434f001c0eed99d69dbc4ed4642920e0f4c84d21b04be92e06fcad21cf486c1b6c873a0403b706c7b26ed1af14ec6db21d68100dc8430761d4ca415326e6001a1784183c73f57376f6a52e50eb6538046b46c06bc03ae590116cb97ed2b049fc316a118c85bd38006f76f3064115edb94ec5fa1a85a9418284732a4218c4fed48c9fed210905767e5bc56e256b818373f87342e01a973a1aba94d21b052f45b006b86f006124187b5786e23ae7e567e06094ba429c8420146f00a97270402a6084100c9823057a93f3fb720a414bd419dd59f6a550a415a63f072c1a1539740a040655c1ae8e99ef59d9eedff4186f5e25e6464460468060b4fb9cc0af9429e9cb857d97b1ad8e8148bfb60864120c38f72919bfd9cc3b729a0137c32c17db3ca92a045ac5b2a4b606c14b4fed81090404d7b3fb720641411a5cac0457a96c8a47472e010061996e50ec182472737d7f463763362f4ad4a96adfed840907fb6082410c3b6a5a015ee187edca8182d02a57612c1a94d82b05becaa00257abb6be1ec147f72500710519c80073618183e1c1863060dd4f5a9ca8c7f4186a21897b210424136a660fedc80907b73e1ec1741c80b05bec07310b128183e060e41837060c8021d04c15a942710db4ed58fcb27d1f72bb)) (cond (Nat.blt j 14) (cond (Nat.blt j 13) 0x4c8a99360ac10038c31ec7645f837837672c6f64aaba7dc2b05f8c04b84b07e201fb5da4381257172d6877613ef0a50ae2fd00ca823052d9f812ba4e9c868100c7213040371c9010ba6bb3642a14e5a64c82b04b9407e47ea0ba4d5acc52a4f086c1275753f8150c420113b5ed4bb4b74f5841c20b0610f086c136b5bfb718a4193a741a054fd0fdbf4fad6ec3719420132a0ba75380594f086c1537410a048b001c2bd58002a58d417f60dca938040258c0813bf06299787fb71ca413600eda93804edc8f51cd3fce00276c01cc42a0186c3f56e938a95c9c76675e15bd4ab6235b537533d20187c43d07c25dfdde4327f3261f015397fb70864101cbc298fccc2a315884187a77d7255bb33b07a6e75bf3735b367f11ef89fcc65d0281a94dc2b0484f701cb028cfc092a00eca968056bd0ddfa018667215b73370766e35bb36f4a5fedc42906a57712c17b225efaa4f70ac1a9dc43a07fb708241431c20b0407a407b3e87ff6b8060fd6c9bf018c01d484c119cedad4f8d4b54adf0770ba5676ef2634737e023126e46b1ae7b80b9521805da80254c8411e1a93c82b049b9ebc1e49c19a93a01d41c4371d060101bf01d5255d5ac6f63e2101a4b894d14f91f0c42a3ba2f226208ae8c819a01b4072747b77b2b47f86b17612ba26417aec821090400723d2696a4efdacdcfdfd818365eb57d 0x17a33ff66b0638119518c61cba93f58dd7856fddf6db29ce81283bc82596a086817795ef0188018630a70a812f00a865004196839cedf946809667062f11850fc3b71da010edca9804dfcb915dd2fc02994d415ba37563016e4a87764f6103a4036084c1a73d21b04d85dc97a0000ed82505389e90af58e0ed807af2713f30edc8680403b721010ee0feba680516707a03e8a63c21b04ea93acad80060ac183112107907a06a5b276e18192500ca723040329c9417dd00ca421041d038c2881e01f9dfc1894ec6858cc1a4eccec529dd9dcc4ea90d4953d2b10eda958052a0dd15a0e889e50d872a256462406706c06e001d018290fc4c2e4c4201063ec18f74aa3a739df018f56ba6304fe0713b03ae07b72e18ce0353c7200753a32e0524a64dc2b056001c43e50d8eb818f94a800b963404e90cc43b698e01110c000f63fdbadc76a052f94d01bc00f43a77273ad0eba63804de0ea94f8daa56e98e810fdb958043fae5601461b9ed76a0579000ee0667fb7f7067063b91f4de818ea57f6270b30eb0bc3fd42132b2aa211fcd944075327539096521804c90dca99720ac1003adba840e9063a5f9007f70ea715edcdcb4b37672018e6364ea086810b211da8fe02b83982dcc9836e8721c80b0439818e67e100dbcab13c0d2f100399fcda957edbacdecde4db8aadbe53bcfb43b699601) (cond (Nat.blt j 15) 0x53b57e4288df007f64a600fdc8505dfc006280f0eb3bf3e73e85f6964a72b05d840171061f83a4d520061b9fb83524118c10985a9a99d91fc9280224ef4f94f88f98017062110de800e82c5bcfe0f88fe877687627f016d16c061a178000e647b0724ff062a82a8737811fbd1f424a106300394187a245b4ea93f018af062dcbb84c85aa98f20ac10b23723e173f5bd16a1660f700187b061e0716b7e86341ee7646a01bf3fea6d843a05df51c4e9cdc0efd7b429c19ab13d01dd81991e9a88010fa51b5dd432994e01b9ca65a05d8cc800061c82f82f4195ff1dc88065edbb87063cd1d993b13b83b60ddb371c842413ba06588eb938400bc061c02ec58c6065e5bb018ddc054743af3b4065b45a4ed91d98065dc182a062d418b13eb36772013307f7e04704687ac067b3ca62a05be53cc8ed79c988021c40c1a62d81b044b40061bc27cbc5bf99e1d910b0f9ddb9ac1091363800186e0b67818b4771065e02063911b5195994bc19dd49d3b50acfa9db508d8dd26af57d3e62f2002d44f5d76a7f4283ae996010ba650804f810a17a97a16999d0e94ec818e946e46cb5ca93a052dce3c0371d0c152462e1403729c4163d00eda75053993a0181b273750a93d21b043d001354b27a0178383ccc345dddf97d000ac0ad13451d85dbc63e03792ac2744e34af0053102058e825944201 (cond (Nat.blt j 16) 0x106a3706f70eebb5da810e97ec6b64a20018ec1bc6f9341863304d018e96ed42d4280685bf6f5066d9bbd0a57943e0dadfbc18dac56951842841912a403018e8060e035e408183c4ea20fe001ba6ef07046f0f6004c48061886e4a0751325620c2b43ede919e05f819fa060e9c881bc18ac0f5531720b0559518400639018601b7073060d003721d8100dc87105390fc820f77a017a067d81b58e10a4012c1418e11b4110956f50801b19945e4ef83e8011c8800dc8c00819bb0018bd12806c58e35ef5384ff02539424633067c5ded085095e8de846a1fe40062f018bf1271281af06b34c7bc4e03685fc4227ac1b53693fb064f428d5066c7e10c4241239d8431090403e1d14177700d8745056c8ff01828062b85fbb67e1ec15775750ed965805fc94a1da8687fb690a410edc9580478cff25b690e814af0c963180401a40818252819a46351697f10e40018b34ee1a37c3f096aa7f40668c197d063fc899df1af1ae16a16983850b91c10e089d0b049ffb70ca417eba75dc3b040369d0c10ba7518059d0352c1f3843c20b057ad89c1b407f00648c2e42e994601117a400f317b5c18226b80f4062ac18b7061f14a8b00d874305dc5ab5aad58d9bd094f9cca508deb54b42d8818197432c6b357d0919c18377a952b43f062f99cdbe41b80179543f403b71d410f80fd00c7203069b710e81 0x10030876428c01136a80046cb97dc84a04011207e004407ec78000c51fa17e00306a73e0060609401c18600075019a59370ac1005065f00191063cb96429040207c5ac00205a4365946010061673a70051660bc0075e10076f2008685890ec0258d8021adc2610c6010060648001419210040648800c18f009643180400c20018ed063c01f08d09ad42637ab5818614ef060f4d3fd004dd01bf06199bf01ec4e018ef395a050666f26f05a87266b442c36e062c9fc827aa5e05bc06881988843346806b56c3716f80fb0674ac0b37ee6b84a4006f9bec4d8e063ac18ee30d6f136d7f10656b36ef42f42a)))))

theorem ok : empty (outer blk 17 700 18 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_case2Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 17 700 18 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v839 : CC8.value h 839 = h 3 4 7 := CC8.value_turn h 3 4 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v839]
      cases h 3 4 7 <;> decide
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


namespace OMACombCase3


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
  [[(1656,true)],[(1929,true)],[(18,true),(291,true),(564,true)],[(3021,true),(3294,true),(3567,true)],[(1110,true),(2475,true)],[(1110,false)],[(291,true)],[(3021,true)],[(632,false),(1674,false)],[(632,false)],[(1930,true)],[(583,false)],[(839,false)]]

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
  (cond (Nat.blt j 15) (cond (Nat.blt j 7) (cond (Nat.blt j 3) (cond (Nat.blt j 1) 0x40138064321804013605432180401360ba950804007109874080401320ba930804012e0b3210804012c093210804012a06321080401280532108040126043210804006c00edcb004006a00dcba604006800dcb9204012000dba940400fe00dba900400fc00cba900400fa00ba9640400f800ba9620404802e5d8010028c03e1d881002840361d801001fc0321d881001f402e1d881001ec400a876404007900000af0402a1d881001d840098764040074000001f040261d88100800dcb520400e000ba9540400be00ba952040000007f040372d081001a0021d9181002e002d950c1002d802d95041002d002995141002c802595141002c0025950c1002b802595041002b001d9504100800c743304018021d0d41004008743304000000cf0401d50dc10028401950d41001fc01950cc1001d00361c8c1001c80321c941001c00321c8c1001b80321c84100214006b000000f04021d8901001a0021d884100198021d48410019c190021d08410019401d509c1001a4019509410019c019508c101c00873210407401d0c84100184019505c101f006541504074019504c1012008721504040021c84c1011007421304048030c8401010005321404038010c848100c004321004010021c814100000027c1008720304000000bf0401d080c10000001bc10032102040000005f04000013c1 (cond (Nat.blt j 2) 0x1006943b69da010068c3729da010068436e9da01006909a02ea5da01007d43fa1da01007cc3f61da01007c43b61da01007bc3b21da01007b43721da01007ac3ee1da01007a43ae1da010079c36e1da01007945b83aa1da010078c5b036a1da01007845a832a1da01006fc5a02ea1da01006f45ac3661da01006ec5a43261da01006e459c2e61da01006dc5942a61da01005b03f72d601005a83b72d601005a0372e5601008803eea5601007f83aea5601007f036ea560100580372d9601007e02ea59601006944cc261d9601004e83f72d201004e03b72d201004d8372e5201007b83aea5201007b02ea5920100317d00316700217f00213d005d448c261d9201004a8372d5201007882ea55201004983f72ce01004903b72ce0100488372e4e01006e83eea4e01006e03aea4e01006d836ea4e010058c3c4261d8e01003e0372d4e01006c02ea54e010038c2a194e010039826194e01003c0372d0e01006a02ea50e010038026190e01006902ea54a01006882ea50a01004bc2f4261d8601005f82ea54601002e4261d4601002d026194601005e02ea50601002cc261d0601002b826190601005c82ea4c601002942a18c601002a02618c601005a82e4c8601005a02a0c86010059829cc8601005902d8c860100588258c8601005802d4c8601004f8254c8601004f02d0c8601004e8250c8601 0x400ffcba641904037fca6541904037dc86541904037b1a5e7654190403791a3d7654190403771a1c76541904037517fb7654190402f1c87431904037117b765431904013f0edcba8219040163fb98219040161cb98219040161da9821904013fca9821904033cfe8721904033aed87219040338fc87219040336ec87219040334dc872190403320b7cb872190400b7cba6219040171c764219040121feda809040121edca809040121fdba8090400ffedba8090400fd0abcba8309040121cb9830904032913376543090400f70a5cba82090400fbcb982090402fafe872090402f8fd872090402f6ed872090402f4fc872090402f2ec872090402f0dc872090402ee073cb87209040073cba620904012dc76420904026f87432090400bf06dcba810904006bcba4109040125c7641090402e90f37654109040265c74310904026387431090402baf8721090402b8e8721090402b6d8721090402b4c8721090400e5765210904026dc8421090402b1c7421090402af87421090400ed76421090401f60fedcb80401f40fdcb980401f20edcb980402aa0feba980402a80fdba980402a60edba980400c1d4032ea14100a887a0372ea601007983f72da01007903b72da0100788372e5a01009e83eea5a01009e03aea5a01009d836ea5a01006e8372dda01006a43fa9da010069c3f69da01)) (cond (Nat.blt j 5) (cond (Nat.blt j 4) 0x1012cf29950e41012c6a5950e41012bf21950e41012b4adf9d950e41012acad75d950e41012a4acf1d950e41009cffb6a0a41009cfb72a0a41009cfb6ea0a41009c47ffb2ea0a41008dfb6a5ca41011d3fb61ca41011cbfb21ca41011c3f721ca41011bbb721ca4100326d00a98530402a92631f1cba85290402a9fe87529040423fed8429040421fdc84290403ffedc84290400c98402a610c100fec8dc7972ea10a41010fffb1d0a41010f7b71d0a41010ec7e76a5d0a41010e47df2a5d0a41010dffa1d0a41010d7b61d0a41010cff21d0a41010c7b21d0a41010bf721d0a41010b46bf2e1d0a41006bf2e990a41006af2e190a41010b7b1950a41010af71950a41010a72d950a410109f61950a410109721950a410108c8b7dd950a41010848af1d950a41005efb2e0ca41007b45ef2ea0ca41007c72e60ca41007c72a60ca41005d72e9cca41006b7aa5cca41006af6a5cca41006a72a5cca41005af2e1cca41005af2e98ca410088b61d4ca41007cf9d94ca41007c71d94ca410058f2e90ca4100d87b5d0ca4100cffb1d0ca4100cf771d0ca4100cefa9d0ca4100ce769d0ca4100cdf29d0ca4100cd45bea5d0ca4100ccfe1d0ca4100cc7a1d0ca4100cbf61d0ca4100cb721d0ca410079f9d90ca41007975d90ca410078f1d90ca4100e9c6c5d950ca41005cfb72a0641005cfb6ea0641 0x100dfea5f20ac100d8ee9320ac1016f69d320ac100fe9d5320ac100cf6e8f20ac1014edd0f20ac100ce6e930cac1016ce1d30cac1016dd952dcac1016bcdb65d2a0ac1016cd952a0ac100da65cea0ac1014b5d0ea0ac1016b595260ac1016aced5951ccac1016821cb706c100c96e8b206c100c8ee8b1c6c1015ea1cb1c6c100bfee9f086c100cdea5f086c1015ea1f0c868100dc660ad06c1015e5952a06c100cbe5caa06c1015c9968c8681015c1964c8681015c5952086c1013b5d0e086c1015a9d60c8681015a1960c868101599d20c868101591920c868101594dbd951c86c100db594dc86c100ded90dc86c1014f0da595cc8681014e8dd951cc8681014e14d509cc8681014d94e5518c868100d85d97082c1014b21cb082c1012c5d0f042c100ba65caa02c1014a5d0a0c2c1012add0e082c101489c86082c10129dd0e042c10149ccc5951c82c100cbd94dc82c100cf590dc82c100cad945c82c100ce5905c82c100da58c5c82c1011e50c5c82c100ccd90dc42c100c85945c42c100bfd95c84281011c50dc8428100afffb72a24100afffb6ea24100a97b72a5e41013afb6195241013a7b21952410139cbc7f1d9524100ac7fb6a0e4100ac7b72a0e4100ac7b6ea0e4100abc8f7b2ea0e41009d7b2a5ce41010e7721d0e41008df2e990e4100bc3a1d50e4100bbb21d50e41) (cond (Nat.blt j 6) 0x76fa1da8101aa72fa1da8101a9f6ba1da8101a972ba1da8101a8f67a1da8101a8727a1da81019fea7a1da81019f763a1da81019ef2b61da81019e6eb61da81019df2761da81019d6e761da81019cea761da81019c5186eb21da81019bee721da81019b6a721da81010eeeb21d68101aee597712c101ae6197712c101ade597612c101ad52fdd97612c101aced975d2c101ac69975d2c101abd9771d28101ab59769d281010a6e97212c10138a9d7212c101a9ed97212c101a96997212c101a8e597212c101a852add97212c100ff6e9b1d2c1019f6d971d2c1019ee5971d2c1019e61971d2c1019dd9729d281019d19d596ea5281019cd96e9d281019c596e5d281019bd96e1d2810089d2990965d6a12c1008959ae596a12c1019a65969d2c1015fa5aa1d281015f256a1d281015e998d96a1d281015d656a19281015ed8fd9661d281010b6ea3b4ec10109f6a3b0ec1010a6ea370ec100fbea5f70ec100ecee9f20ec1016c69d320ec1018c595320ec1016b61d31cec1018b59531cec1018ad952e0ec1018a5952a0ec10189d9529cec1014f25aa1ce81014ea56a1ce81014e252a1ce81014d992a1ce81014d152a1ce81017ed95260ec1017e59525cec1014cd5261ce81017d59521cec1017ab21fb4ac100f8f663b0ac10179b61fb0ac100e96a5f60ac1017ad9535cac100d9ee9f20ac1 0x12a31a313f3ed0fdc968047a3727a1ec16a742d014b803b729410fdca98043fb6a6015bb5610f70fd36500fdc8205000fec860453b532b1616a1730edc432904482a57712c10fed868041952e1ebc053b0f763b0fe8658049d8472d4261a6c87320904150c82016cca9301d954dc3cdce56c45b440086422058f027cec114d426c2b27807a84bd4d000cf002a194010fba658056b14c83b8cd83f721a014a9ae1d2811660fdc848057bc03219041157095421807a19082414ee93a642a059dc073062a2665f80086524054a4395cad68c019508413a2edc6429043f71da010fdc65807b71c8641edc720904617123ba95c73b042550c6011ca8401d291180da2e3f71e817722351351333371c812127b1ef5ed6253abedc7329048da1931cec1175096431804254c420127b014e11f90e8d89db48c04c04b8255042010954208042590820127336d5fd0fb865804d88053ddcafe8b04053becafd8b04053bebafd8b040535edafc8b040537ebafc8b040535bafed8a040533bafec8a04052beafdc8a04052fbafdc8a04052ddbaec8b040531db9ec8b040529baedc8a0404b5cbaf87b0404b3cbae87b0404ebda9e87b0404e9ca9e87b0404e7ca9d87b0406bbedf876a0406b9ecf876a0406b7dbf876a0406b5caf876a0406b3e9f876a0406b1c9f876a0406afa9f876a0406addce876a0406ab))) (cond (Nat.blt j 11) (cond (Nat.blt j 9) (cond (Nat.blt j 8) 0x1085901b03907b08c8ad1ca8042553f4fd22324bf59a541fb3634c062c6385b25e063a6a05b05ee07c0720603ea3f60631a01ba00fdca40418ceecdf4dcc191bd7b720ca41741a8032a548167b0fea958043f7256011bb729ce416f20dc892a07f2d721d281661060411487cdbdd34712f9515e5ca55597018c9991ee92c8eb09888f847306fa4fa1cc824163f5771462f320928b018c1988b7b84b03aa23cb54c83b05cb5bdd063d6d5d6d329ce81b4c963a07aa590e412f42eeea7320907aa58ca410b96418042d504201416320a04062666c6f427e47ab5ca74a047b402d50d010b54308042d50c6016303db987891802e590e01dc9e76b04b99599bd90d884281b3c962a07aa58864100490c0a41ac1f24666ea017bc0372a14106700fdc84041d438419019d6ed7fc1ad2f4f94fedfa46ec1e405f65ae57057e5f83a83b413e17800b965605406233b00a98330521b20b96518042e594e012bceda732904a0fda9580440fadcae87b041e59729ce810040b95418042e550e012af46d5336eb006ba552a0ec143f6b9016f003b6a141da9e76b044a909bb61cca416abb5c873a0405f30c6b47c42e5acd0e403741283a02fe12c1d7c83f6a5a0116536b0b7202e994e01659721a0594e5cac15266bc015f54d495790fdca6804900ca9710460a536d37912112513f0ba6518057a83faa5a01 0x58ecf45a941a01a4c22b06767f12912d0a76ad47f2292cab4a8c9a57ed70fec968046e83fb29a01dbfecaa049903f6e5a010ba6508044943fc8659320a05966086810745dee9e89db5dc93a0724fa0ac1018c451d9ede7c3fb2e60122071ba039839cd222db9e87b043fb2a601447a1420043d3ff1e31a97736e34bf2b326b7a532f018b1980443860ca03fb2d6011e1cb9e87b05b809a8000feca4047886a01d59c99b03729960100dca9404372a5a0127326b060b82ec2f036e5960100b965204194dd4787f29cca41dbfec9a04aad969cc6810fdb658046cc3fb6d601116a1581cc6082c133f054310804033765a821a0594ea0ac177f767fe8210906d7728e81ca3e82b04067d62163f00fec840403b21cc16653ff3e15710ad0a873906600cb8330484fc2a827877a76400b96540429da9cd8c69cbc43fb2d201b4c973a041b0384029cc94141c86a02c11ab339382aa55320ec1019cdad0fdc02a608c10a44f65fe17c7622ec00a75450488c1bee729d68100cb65604037195010dc653805f801b01b828c5ec37150e0173295ca74a043fb2ce01653982b043fb2560167817e0dc9658042c482f954c972a054f25ca81b3c972a042d5086010fec53805ceb17a1d2815b50018323280b6421804186592a0ac1018bd6d58fd6dc600feca60403faa14112300fdca204fb0ef8e80689be05) (cond (Nat.blt j 10) 0x11af01ac9688bc8bc05cc032e99412711d2f40063c9ef9ee0183627400cb965052ecc7f95a32ef2ed170143fb21201347b94b0ae06f5dd86a95c19e321908641b8fec7a0418201aa1a5015fcbac5b1ecc03b21dc146463256c00dc86406eb721a810648cab8371946016a11b80db6518053f36ffb1a81016d91e0ccb2a550e41063dc3fb21a0117eec8732904de404ae40b90ae13995c018286a81b47ea1e006e32832a4ec46652a6e468ee12d89f858406b90bd6716bb07e07f6e34b50655819c1889ec9844941981f5abdad44fc58d031fa44bc18bf565457ed6cd1fc1d082e32b927f061e8fd4ecc1b580f9076a95c84b054c2d77252810737a1ec9432905965cc681519430a042d9442010018f07e2062e04a1ab9ad01dc1e1e6c8e9c884804842b08f0fd88a1d0dca958042e54c2010a922210ad25721ce810610683a906b06c01aa9ac01cc1d1a5c8d836fe0fc2383b864883b29cca417cbbc04a06ae07107223200986500518cbe5f4fb1e33a92c4c89bc07f267c7caa006e9062bcd84d8ccf41e198555daac1b81bd223106d582b5acd294626b1c36e5d20100b973405e8c36f70f50f62311ff4b6ffaa6811f8060607c819018406a563d4536a706a06b388b41a5a844ac4bc2a5abd2843fb2da0126622a2a426a6031bc105268784ac4947c0907c7df89ea8194a2c06a36e333d072 0x46924ee98a81eca62190407230a56f51610a47ad06e467061061b57ccd8c3bc032e99c133e065816a0192c52e306cc2550c20122900954340452607e81f709b999a0894187476a1f90621fe6fa0635a266c1fc001f8196b4610964218047e9fe96815f15c9fd036e1960143d7c8adbdd29418088c05ec33c00edc80041c9a8d8fd6f4197647b4a332122c22d7f7229ed8642904543a00dc866046d049c36d94e0107156e6f207401ba548c1e44d41e1e841890ed50618579ccdc38cccc18bb77d7790a177723767f07763b065c8dd48a4b190e5fcc5cfb2190a41b9dc86a041b880ba6438042bfb2990a41014b02610c6011fe0b943180485e6b9dc84a0480fdb958042a40767060ddafc1bc4ac1b98431064ad5cc5d1ddc02590c010098430072e50ca415e042cec84329072a79dac10bf1630a346eb5dc84a043f6e52010b96318042eb6e79dac10019215695f55bf4bd33d064dc183d060a5a95084709e8dd94dbc88c18c0064815a05cc025504817eb3633d5d40321ccc122072a1eb1b7dbfec8a06eb71da816b8016e4183767f3fb063ed58ccdc2a418234a906385c849f4a8448828819c372a5201a64c83b045a45b0cf42e990601b9c875a047a4495dac4be52e98e81eca6329040726760009651205ef44f5ee4607a00eca8504306499ff8d88227427617507732e478013fd32f13ab)) (cond (Nat.blt j 13) (cond (Nat.blt j 12) 0x418a80777767b6eba1ec1dbae84b04ec82e90c601060a4036d948134a0fed6580690f20ac1ecaf87b075bb2928101fd4182566f7bf2ff667066ec0372d80136ab6d974a07b65cca41246851b2db29d28122316512a4f20ac143206298c65c828103b7208241edc821905466082811300f901fe8196b63c6ec56e1664e613e0f60f80054102043d8f2c025d0481061e007e7065a019eb064c5fb5fcc19ad06073f5003190c41009643105723606085fd4ccd90e60ac10fed968045c9b9cfed5a559c4fffb0842410fedb68044d51af6d90ca415f8ca9432905925cc681061b82d904201009741005d06082c101f889f803b61cc17e57ff3a395d874a0497e80fed958044c8de4bad4f49a83658c6010ca01ef49e5cb58acdfdf94ddc9a00190c8c11834e0061b81dbb618ca412007ba2767be2dae1af003fb2141b5d874a049f04ac0ca963290658ea0ac10bd5310018f67b27b815c90bd14f94e89e03fb6e60112676d7619281c86432904077e72c72016c0b00af7b8079472065b16d071b152c26253a5746ae66c560fe8732904032e1cc12ec2f236c4a83aa3601e70ba540805ecd1acec6db21d2810818ee7aa2ec0661654b0121006e8ea48c48dd2c407e36fa0aa1660a907346c065996b9ec819818725f8008754504d9c3cc52e72eba6c874a043ac2c131b41b706e188b9fb11a1ba0187a 0x4394988183da9ec76a041a24fec72190404ec5019bc43006d06280187a336061f83adfa82e8eb0ed8c0bc3a62ea590c6410064325072d90c6415370e46ad76592811e96f476833a37a1b85205fc00db644050ee5ca813b6063a85f09f89a818e253b972a0419697e11f70db421806d329ca8100187032c0b03ac00da952042c4dec97bf0d96438050a08a5bf0180ec08a036d90e0100b6424045d1ee0dc1ba0193c0b62108043fb6ce01b3d962a0658aa06c1017fdb8418673237b70f51bc260005431405b069882a873b23687aa7183a8ed7210905016d643d72b05cc89b8037191811e70dc4318050f29ca810018602fc0a43720a006688183e06190800643120558c2b01a3573973b074061cc36e5920100b964404de43b250ea0ac1b5da94a046b9cb45f54ac2e5c8601017c5ea41f4cec18392f50e738e94f677065ec1837062eda8c2a83718c6010776a46aa7fa7f83780f206a0d64318042d90c60121d98183e28e801a2c06c730fec82090529cf68e8dbb6c974a05ced97209049d48f49b6db72528117e138943c82b04a0094312059062f80065c4f94dc402e59401136060d16a88e12816017959fdfbd9e4182d2e90bbed8432904de03fb5da01669060bc18ad77b060ccdd41842063156a40060c819e8007320304ddcd4b7519320a044b805bf7ff4791ae0b57e1fe8432904182a) (cond (Nat.blt j 14) 0x10e83f047a1730019bb060ec48c2890e4c0b65308040150c081539210a05780a180063bd4ec18373e94a9067b41a3200b954604af4af89f002d508810790668d6f4183100b942604fa09d3b7204241066cc2e4842010792fb26e43246c0feda6804bacebc8b6cf6a4a81a92c81b0404418e64a073806aa15e832b727400b5412055bd4c558c066806a98c3c18e4062f0de11f81a370b14260f21ea5f2067a82c9be9cb8187e72a061d9c9819fe062e818e0064b0182c2d5b9fe1db9dc83a54b94c015084201234082dcefd1a41bc18e11b40e32f52e54f5227003c88b50a2d765d281d97e82b054e5c86812f10053102046f00b64d82b06d9320ac10eb062e42bd184056e72c227073019a58f44062e51cc6fc18e5009864005ca819f2062b8395eb1d9990e082c1069dd4fd584a9c8901c00728062b8da9ff81a0a0ee3be3eadcea95a05f23a0ef3b921656d069d5cfd40db543804a936faa568106209fbcfb46cdde4ad44016a01a7e5b2008710105eec19792a506106201fd88b08f95329ca8100206298d88398f8980e83b206065746073853801f063d50ec02594c81065b8025940810628ccfc19e50628418a70f47f36f143d1c18fd0096434049f0f898b18a0d983c07d4ef04b1d812d1e901a6c5ae5600b95a81230b5310804258c4201125b5d863a0618f086c10018676f553d73923b 0x11818246b03f65a217a6b86f647247446227f23a0a827433c0db52180552e5ce81065b036d50601b5ca72a057a8ac80066b4e064d56067cc19af1f75ef06ba5cc6592a0ec1064b0fa1bc91a02f85b819ee067d05f4187c17a0fedb48049f91941a6f069a4bf401d904411018ec063a91b0bb45c88c8bd9bb9fe0cd10d8bded3658e81732a80b045c97c0bf0bec000874150419ee067fb21d04241874c21b0418685a8edc2109056fc0370c9412f5b54dc3b0404b46ac063e019203bc6e62419e806688026144810097512041a60063f01922061b88b12d1490c8dfd1c918f98f13997c16d96d16c84d89aadb61d6816bf22312e519420a05460c82810668ea530cac1edc32090406a4063e0ed01a3a063d818fc065a0197a061a1dc9d881ac19202264ba62e766060a1da81a26062e83b9cd81a1b06b81ea9eb84955a9237b60842410618c412f26a465068d6d725d2812ec3383201f82620e6065b8a539421a0451fb0600ee060c43f839819a30018fc4b6069bdd8818ae0ef76073e165061903c0fe36d7a12c14a10a700db6500418f81eb782fc3e83c9965086810d6421807b27e1ec12f9d6ec94a048e82faa5320ac10659406783c1ab477e53e068b818ea7a2063b0ea1f063d07e988819fa0e272a4ae73e062b8183c73a3ee067c9d9818f0064f019e227c32527843c47630bd8ee88e02)))) (cond (Nat.blt j 23) (cond (Nat.blt j 19) (cond (Nat.blt j 17) (cond (Nat.blt j 16) 0x4c1c1b3577b777fec642905e067bb6fb19681fec720907fb1c4241653c71b047b003ef1c18bd0699c072006cc1de01abd06600db65404d9891e44b56f96818e32323fc6d3190df6fb216814765819bc00dba5404c3a077100ba54304faa4e950a81062dc1a610018be4b022d3f76f81bc0df801a36068d1b9b2a590e411ccfc06f8066946e818e6067e0261506014818bb1e3067d54a549d494de0cf6e7721681b9dc75a06e761d6811f2b9dc76a040321514100c754504de5d94031d04c14203beedc41090419a93b8062ac8d6e9b712c1068d0ef8006784032a59414a21d7061db299042416ea771da81dbec76a041aaa4f93a31ab36adaec76a06e7699681006ac18aa066f01978064e8fd818c1a320688819fc6b2564213f019622244f45fc36e17b17c186a102ad4741a332c109891f0187e1f93a85f6fec732904cb367b1da8132c406880153e4193f4f1064dcfcc1975060067fd58419b92215f936b0c6951c4ca4aa8680d069ec5e05e419f91a800fedc60418a63e8060906a1188d80e3231a03d7f8ca8ca40065b9e068b419b10d3dc4061ec19b71ff5f7064f46b41973067f54fc1a77064cc19391a60629418276b33f95a517d6bb1a7475477dbe875a04a848f0427633e1419701875f02b801c067ec1a2b069d41931064dc19af066d469018a350193b1fd0096522057d01878 0x157c57a3ed0d95418051b4cfd409295d07227e063d51a01e4006dc82941aa6060c15e88f41a7e46457c069a00210c8417e106dec8b9d8c1b6506afc8ad08d2841a274c429f7791630a506653f06e9c9f1afc8cc3699060143667adaec86a05edc1a2d001a3a00c761505ee54e5fcc031d04414320da653807fb104241063f818a0da6ec4b041aa7431015c8895ce88891e0a06ad8fe81f41e4b081b7e67423531e900061e418f742a06a94010840010da642804a00642030418bc0092204f173506cdc1c15941d818ff06dcc1839060c4a66b00b95420418f243113432e06a981aa0071068060a0fd07f036550e0122b07247100d96540436e99601074060ac3fb64e010da6438064f698a813a4061c004e906cbc1a01b87e018f706bc03101831060a72a550641662063a90a44b01a7e06906080fb03eced01ad406c06a1f4019ad7eccec006bb41d923771f54e672a06cb14e81ac1b607a8441afd5603b1262324068b16901a687fe087c891c4068c1a98190d0019ba066f1ff41a96841a6306bf14fc021d4d41063c9cb1b22c09a71e7a27bc06be4ff019f63eb06db13a818603ed007c9c9c1b29068063c403b71cc173e42342400ec8760549c7d419f363d01ca81941af753a23c068995f81a627f8371069a801d0404106b981bcb4c7b9c8c1b25461312876fb21a8106798c5c032190c1) (cond (Nat.blt j 18) 0x54b96b81a302a00a92740fe95180437298e0195ba74a048ad558186b0658c029d448151a320a054690c281007510305bfc8dd9bd9b599e57b1d2810dba318065b6e8e810b200a43100419631a863a421a04197206be14688428193dba2a05a800067c49d03b9edc3a802a550c1578065c803b721415bd7e70054317050c0032a0cc1063cc18235e500dc83505bc01bba6e03509036594601168537529fec3109049a88f81be873c066ca576e92810dba518059e8029d440151a420a04663e1200019eb0679525ad0be2680659de84037261413f700dca9004ae10ec55b10619d8f41abd761425069e5fe56ec1bb1fec320905ad945cc82810965108040066f508c1b643fe4d1fcdc419827f176946b501bbb52b062bc0066f1088196077a261194a89e82a9ed818f20717ae069e9bc803fb1d41577069eff9d04241b9d865a0761b9d2c1001a6b06cf88f1dc48e4e4af06db418e3061ec186506684010c400106ef01aae4645ea6602a9438c873109042c5fcc01d8c4410ad5e20da631805d7fb72f3bb30057c0ad237064d81aea52800ca95304299dac032e55c1796141b66061d0183e73c2e0732b54c73b041bb506a9cfc054712a143d363601a6b6395e346c0ab43107d0a60ac2314290fed9480529829e53698e815dfd5ca4ed46001b74488c5489d995d829c193006aa01b7e1018327e4 0x4d95a421a04a16569c8681da7e82b04ff5cda56a086813f8065f4fdc0071ab69c842412ae3fa2ca8b693a0ac147a95da43a0540b9531805f01ea478c5954a72b040070bd8c528819eb07b061856dd3845881c6500842130419e6eda721904192b06dbc1b6d06dae58e9cac1643a72b04fbd20f00b96308040190c0813bf37e76d536210a046c8b018a41f41a352e4068ccaec4e98bc18370678c1cc18395af4b907106cec1841a27062fc9d418bb0ae3be4250668d5eca8ddcddf56071a41c67065b49fc7ae552a0ac12be066906c145acdbeca9a051e0cac02e58d012273e306c90957c0e72b20e995da64a065769d2814fb69c424146722f964c82b0419a81b7653a71b04c3b5066de98b206c1516210a0405fe0bdb5d963a041b25953a82b043654c6011419b106cd401484081b3d952a0654aa06c100fdd4d9086811eb3fb01da5cfc1c331b7065c419af068841c3526b6a31265fb065bd458c8281064e0aa8abc4a5fc9d5b4067f8a98182257c5f42ac3ab57e068f256e992813d90ea0ac12380630b2195a036594e011ee27e653a81b06a590424100643100468c197401d843f97cc19a70ae27995dc74a05cedc7109059c596908681066801b264116b00019e7061eca903f819f57e75ab0fa5ef0658c187f496a419f327b7f70668d37f95712fd0624395c3a59460147126257256c53e)) (cond (Nat.blt j 21) (cond (Nat.blt j 20) 0x1070a89fc36d0820143e643a80b076fa99281001c7c068e03c81aaa67e33906aa0cc06bda9018ac0e8062b98914b83981bb012c4ab063b01c632e3071841a7c064c02d81d93d95e84b057cc036594010d9510804b9656a0c68135f11dd81890e52f419befe83109050ddd6afda7e83b041a78101860435006a19dc3659420120298cc41a7467c064b0b8819280fb42b472068c01aa20e0070ecad418a65fc52606a80ca019722ed43906f6fc061476181c174330a0b5da74a06d77292810612bfb5da43a041b7b6a54e9cac100cb01a7b3231a2677061fd7e4ca50a17ec1ab907f0ad0a02b726e0dba438041bcaec7acaf407e51ff072841a0196b001c6c66e07e329069b01ba006490ae97d81a7a0f317f068a1f06890196a06eb81baa06ea10c01cd0883654c2011ef0647af067a47d49c01b89bccc49b81afb0675f7424001a6a06df818fe3271a1069e0186a17d0b562c069d8bf99c8187a5f466c068984b4be0b32400db9520429cac44ac36e94e010ba760063c19690c6817652e06f56ef0dba30806576e8e8107e00a4302041b70067f1ea194e90ac106e847b42594c2010ab53a210a05c9c0067f01a6e0ac173668061c97a13c81b74071a81a60063d0bb9f4b495dca4a04bf01a6b2f3061bd6cdd1226610e63f643d07098a801c245e5b95d84b042e5942014b00b9510806569cc681 0x41d3a54ba63a045631a80b04db88ec36d8c601194d40073f148c1ca7181ce2066e95329ce81281c2323832536d8e81532641820b06d8f20ac136801784ee81a775e701ec01cf6064f9be1cc9ea0ee01a34060b8006adc1aa956363d06bec1cf54fc5e7072b04e59dd28c6bc036994813b533400db656048a452610ceb2d9320ec17e85e100ba436d906017f4060d96e81d2a14d804001aa3073bd3d9c84037208c127ea73c82b04b9552e9ce817f05b6001ce35bd07288e801aef37766d06bc41a7f073e402108541429541a0419e9008410304025909816372691a2201abfa72c81b043069d81a786e80ba6428051cce88006fe8258842013a193ba72a04029884c132177f122001cb8073d02ac19b6776628070814b8c81ac81b2a32c0db642804019084c1069c2d8b206c106fce4f6d8a81001a7b129372070c41aab37006afcd9c1a6f06b843fdad4799aed20639418e363b6215650fd06f9c196b5f56003b728c1065e8187a067b14a003b299c176f2e200cba71052a9a983b9aa8371942014a606be41b2100dc950058eae729d28132133b3a800b9432042e50c2016234b006db5fbc8d490698e50aa06c1b42c81b041beb06f954ee50a8100b6426042b81b612a90ec9538053a0aac03b259c11e32a9dbe965a04a9c01b607e00a95450564a40b942180529d1c538e50aa02c14a727c) (cond (Nat.blt j 22) 0x41a3b061c45066b41a3373f2703fa06be445b506ba41a65529071fc03fae1413f052006bf81b68074c0cb98aeebb1da812611fd3f566b001d3264186e2c1862075b81a383f200863210419a9068b4dedcec1af52403b61d816e05ea6ac1cfc89e9af81ce85245b2067f9df01c7c071981ae806b88ab81aeab4da63a055c41b656a10720b952180698f20ac10fc9548053a81a6e5aa52495ca72a040441a2637400ed87105ae578da9418650065327041838069881b64075901a2e068a01b28061801ab41b77323ed06bb3b6e0864167f241c73071c41c6d067d53cd94ee0ac13f81ee06306e807bcde9a987c47cc1ec40648019ec63ed6e874a047be4f590a81065a01a601f0574001833074f41d3b06ce4332b3ecb64c81b04186e2b400187d5710087103041d0ac8006adc010840c132ecb72109041aaf06addabd7ade9deed86d38c79c9841a61dbaf87b053d13ccc06eb0b9498c19ea372070d048252e9ce814bc06dfdabc07242353bf17806cb9ab0ed81c01ce157b1b05fc4ee1e36ae071b01bb2071c0ef16d01817a0fbc010840817e35002e995015a50ba54180426770c6a8007498196e06aa81a683bc060a1db8f8006a74002e9948106db86f81a3a5a17be5f606ca81ab866a66c67044d9003719581443715060123854ba72a053a4d0608c63ba2f94818250619d7ac010c4081 0x1063db2bb61a814bc0728c8ec8632906d721928101a6b606bd81ab2401cb6072a89065c819760edca5807aff72a810feb9580471418abd864329054fe97219281063b77218ca41071e004c03721cc1065aae7b61a8106bb41dbe675070fd9c372190a41063aae7b21a81a5c863a04d8dfc218f486c1fed21090405b9479061fc18e3534001bac064901a305bf0729836a60edca98041bbf4b90080669019aa06e93b6ff22c106cd41a2d0728c19336730608c40758ffb71ca41109f5e883b6a56015e900406f801b6077a063f81a2a0668018206a0072819c3fb70ca417bf0eda96805e80006e8c1b2527c141be906ef41d2877708193f0689d6d81c7d5214b100196006eb0406ef13881b3a670063a81ce23aa072f01cbe06d809ec02a5958107481dd41be7074981b3742427e06c8c1b7506dcc19673fb4b4b95c84b0419764fe064b818f05bc5397aa0b7071e819f0060905ddd80bb01bb85a83ba073c0d99495ad80074f41be727806c841901d73061e4186d341d79066d4021485c106988576c954a81b056fd6f81d2a06b841a2b071dc0150c58106da0ea4021440c10629419ff075ecb943e05a039c3dc07c1a321e77623fd06bf04074b01c200c96538050a41a2f5a61b75f109ba5791da418330628c1abd001d2a071c81930067f07c1da07d00074d5c061941a6f06dbc1d71))) (cond (Nat.blt j 27) (cond (Nat.blt j 25) (cond (Nat.blt j 24) 0x1065ac1c37071f57fca06a4b3623241d2363363406ac418fb1828d9b41b27066fddcc506ea56fc1b795f1edf875a0520ed5438055369ca8100193f064d41e2b3af06da41d276336343f0002881934772076e81b7806cdbfb5c8241074958c5ba76a5886415e563120007f35dd54ec1963071857dc3b72560106106ab019a8060f01d2a073d0807a76efd87329040361ccc1d873209041b716e3fed73290418ea5bf621c9ed76a058857ef6a58ca41001bf707763d066941af7066bdd8d7e51dc1ce5063cd7f97ffe1cc8241323edaf87b06db69ce81001cc1daf0707bd06a7e37e1072a53c418e9281b83065fc18312eafc87329041b9af800710759c1c2706e7bb073bce8c1c753a2070a419370edb958042076b01ac1cec069f11a4b9caf91b81b1af01b2806b901980070f41bc1dab06a071f57f5cf4af419a700c764504193c063b01a3c00fc87507fb708241073d9ae81b6a59285c864dc2b04006a06fb0185ee81c22064c01cf80677b4072813a018e0071b8dec1ce837c070801d3e07581ee01bfa6e6dc87329041b25601ae17f90609c1df6063e419a1064a418bb0ba543805ab02e94c20174e1c1c756a660192137c37bb5c863a0445b2a761ac13c800fecb40538c197e0018ff6190a4159ab1730182450006f8c1cbd7f1072c41a6b062d5fdf2a75dac15695edb5ca64a043b2a5601 0x1ca7d81b05aa08dc8b83b699601a62d81b040078071801ded072c9f819060e8183e1b1077e576ae075981aeedc8432904b7bd0ec6a3677461181cbf071e4385ec4326246216572992811a606fa01ac199ed000e70758c1e39077d01b7506cb419f5079c4196f064b41c2d065ed9cd7c01ae11f45ef6711f5dca7329040501835073060e526a9075841ae9072b5eec20bd7ad071d477b967322823e62f0a7001c660e407219ee10f19c93060d0183845aa01d6006b906ac1cac7ba070e819a81c824a062f08f50f498c37299201526771064dfb7f2a6812c3b650e01230075ac1be1306a65371ca81001c610bf38182f06d060ccc6a3074ec1abf767075fdec41c35071c41be72370668ffb720a41fedc80907b73e1ec107090032a08c1062cc18ad23423a2614220ed64380418a6ed9f76b043b654e010ed95180489879c1d6106eddc87202c14eb64dc72a040070d82d01c2a26a069b3fb720e41064841bbb6397a7001ce60b2060071e9ea01db5070981d76076a01ce8071a95b98a81c64439530065e0197655e983b6d96010649c1ca7071843b71da0163663e0b96428041dff33a24406af51074ec562f77bc83ed2b061d3486c10a2002b01c74074a01ab006ab1df1de1d802a2d7259281edfa95a041b2a598d98dc600dca71047063f4ed81ba95e10c54218045001c740709c29d577d563) (cond (Nat.blt j 26) 0x53f17c41d733f13f0a94d32b07fb4c8241001cb61340e2072a83076c1be36a550e412e906bac1a230a107a8c4c81c3b066a4187d0609dbb40072d04c818a2079843801ca806d801b3606a0729179c1a78682078069801d44c41ce2070e84a8187c060984d41b1bb001316018a106cd41ca3069dd90bf0729c1e600695e606cc41a07e002a590412732a9064d92a59e91073801c66070e04a1ae8183e060904cc03729cc1dcaf87b042e84b4187867d6e90eb965804a899ec9909f01d7fb5c943a047b6eda4a0727b692810feb658043b259601ebfdc9a05fcc012623d275075e018706e006ca81c7806fa8306fd91f15d14989f48cc8e25690c681383004901b28071d81b3262d423065a88c4d233a43d82b0729360ac1b5ca43a040120064981afe5c2b81c760679018c19588018f82c186a66f0ed9658059b504b916e5b212c196ba74a07b7f2e68177a003ed6f97f419e106b001e62071f03e8186a06bf81c6c06982a57612c10a7071bc1e28456b81af906c9d0079fc1e7723406fe41be906cfffb6086410768818fe17b267063c1ce05066f1c757e0032a00c127696dc74a0418607c7d09c15653a80b05e8d7cc00f4075e01c660a2076e01cea06ff01943b1fa03ddef16c6cf298a813bf065fc1bb9fed810904193063b00dc97107b67e1ec1648dc1f29cb606c10eeb3ca72a041838 0x1462a93d82b041c7d077fc1e27078840250c0816e0701a284670ab4696c007b8c5ec184dcc2c81801b7f073b7fb60ca41a94d83b0449c1e3d0ea06dbcc061a41d35061ad9e53062a5d99db19650c681066f81be60a16bca94d82b041e2143b071dc0073885d9c124078e839c1b6c0631720ad6c1b7a061981d32062c03b725a01201d2f581cbb00da971041b740a507b981b36073981ea106dc81ba2074a818660768064f5b6ca94a07727e1ec17f8304ec18a206a765b6ed94a058a650f60ac10791c19b6678679005bc1d7b0fd541e330e006d940321d181061816b4295306dc8183e074a81ce06c1e640748018620fb6438042d90c2014eb00fb9640419f7067cc19b106ecc1ebfb608241065c81932439721a071cb606c111fb83b729a01a64c72b05ad01c66077c018766aa733001d77073d41d3bb5ca94a05ab81c640094213041de7a92d81b06cf2a4a8100607ac81b22077141e6d06cf81b6e341e36073c94a402590cc1cb64329041bee06ea36a50ca410668c1d7966652266552f52c52d0018b2062a81cf80018a3072f44ec8075c4fc81c83a41cb10cbc41af3068ac2a419a3137071c6db21d6810c0073941db3076d5bc8f8818f3073d40069e01ce4138076c81db4141d6e3ee078b81cea073b81bc1aacda96439041cf35f9062b418f16f006f841af1062bc19bd0668c19a1)) (cond (Nat.blt j 29) (cond (Nat.blt j 28) 0x1074cc18a91f400edc94043a6d3298e810ed95480698f60ac10f2070f45a5bd65769ca810040768c0101dac00307af80081ebf006dc1d63165079ec3b82901d6f069f41f41be507c06edc183f3458c1ae519bc819bd063e418bf1274c7141dad0759c4a04bdd8418f57620edc658041e28c6da74a05be41d71724723b3c642a041cb4078e00074fc6cc3a81e01e4906b85bb95f019b906ecc4fc2801d6b069e4036e9cc1063d048adb69d281530067dc4fc1d2706ed41d23066068f438320b606c1060e018b80ed650804b0f6069cc3cc1cf766b06294197d075addf9965c8281078e29cb202c1072b59369ca816fa006ac4e41d210710e207007ae838c1bab0781a70c18eb062e41ce10ee0f00668ea771d281001cf51a9074c41d86941bc3801b81bad061e41d65073bd606ea42e81831075841a6f137073fc1d630f906a0f01c03b725410eb0ec0ed36800c9823041975065fc18adb6dc74a043b594e010ed651805ba1dc81e2e0ef072903c1bc8007bac68c1c05fc1a42e81a01ba7061cc1d3f37b073d4a0719c1db9075e4e2c9060a42314a18f41de563c530068ac768006b881eea1a206837a0b906706e981cf424a06f0788002614081076941db70679c1c7106fb42a8b118ec0214404147f0af460072801e24519210a05f78017e0640b506306e88186e074e81cf006b0768819e0 0x59dd9f59ec1ab87aa06a8a98f70ac11b600222006b900076841a4c7b4061ec7dc1de5074a4407e8c1e7b079dc182d06cac19b3a94c73b041a2816f06f93f71cca41075dc8001989061e01d26077e01d72681f3a070a81c22065b83ae996010c1c75073cc1d75060981ea118182bfdc7219045ac1bae071e018280018c1898b018331818750748c3b721a01581f3607dd81a6c060998b41e2606eb01ba806df85a41e200eb8658041a69ebfdc8a041836fdc7209041aaf001f3c75a6c7d1e073f01d2a14cbc1f701c1822629069907b019fe26f06e81ed41836666063a81e3006cc06b01cb01e306dd019a6066a01aaa06cb01e74079b01e3442c07088794b060b8c06ab81ba2060d0e7e10eb653804c077bc1cfda9c653a07aff71a8106dec01f068e273073e3720842410f8079ec1e79075841bfd06ee5885ec59a41ab10719c007cd97587b9560ca41f6a7fc623068f819f82697af060c1981c8ae7299681078a418e100dca650418b4dca64290468c1ca706dac1b7506c8c197d065fc1aa1079ac1e63078ad99108c1bf91bcdc87109041824b9c865a041aa306ddc1829baed86a0594e1c6c10778ee7194e8193a641a042e4c4201001d652c93478c1ceb076941efd129062e418b71bb6f70b9652805e8de902e550a01068f41a3106fbc8f17841f3d079b41e37763072dc1cbb072cc18ad) (cond (Nat.blt j 30) 0x1071901d36066d8a76267101726307794194e4c1902b01ba1064dc1e3b2851a6068ec19351a7065a48106b81ff307ba418a36710dd85c3ae009642404bc005498419b33bc071842f418e9001de22c188c4018542601468c1a38065981b7e064d01e381c032a04c1064c65b71ca81081fee07b90bb0187e66c3a973c066c0ee41c3e0ba06398023d0a629e07ee41ca3074bc5063959c82e41d3d76966a73b01e23c405fc1a34065881b7a064b8680ba021a710023b19c74d06de4192d67a179064bc1e33fedc819041ee07ea6683a5008e428cc074ac1d3b06384186700ed654055371ca811b300407e76a00407d43e00407aa00181f5fd40141f10e80101ed99000c1e8186a002079661002070f00076381d3f0733c8b41dc1fb107ae41ea5060ed9881f792a80749dcad8f8506aa41a7d074941ab7073fc1da3063fc19235ed062ec5c85c50dc1a2152f26116cedbfcab045dc3b6d92016a606e062dd9e25771ca8147623d001c8a0730712292c1fad060dca91c9c1a3363e07a85fa8ffc186b67b73d4320799419bd141d7f063ec18fd16c16d077b699320ac16a36a123c079e1ec06cdccb202c116c96dc73a04006d06f2251c1fa9060cc1a2f079f59dc1e61066e41beb07685f99ce418672a007a841b31079fc1f611b4873c32b0418261ff061c07f88891c84e41d320edb9480699370ec1 0x100308a9c18f30034c6ec00c5074f400c529e00507406cf40101cc1d700041cd6ae0040a22a027b00406f062fc00c1c43a0be000cd244e000d006bb800cd6ba0021c1867001ec81c3341a41a89e4196b07ed49d1bb81da7edbf76b05acc1aea062e01b32074d81d30077d09c800880708c0081da86a70020767730050be2ef0040709400c1c260040ba6a60030ba061f800c1801ae300207fb0026d06f7c1e3b0739c1de9281de307ea41ce1069fc18a4267075ec60c900c7103041aee06ca07fdaadb8407c9ad6744073941de7201de1072fc9941d79071c419bd062dc6801d6307bc41a77064d419396aa0edb93805fe99e298b706c101c689a01a85076f81c6e066e81cbc062d05f41fa4061fe9b71d281a6d874a041ae8069cbfb70424100990199806506e8821a9)))))

theorem ok : empty (outer blk 31 700 32 0 start).last = true := by decide +kernel

end CC8
theorem Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_case3Proof : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3]
  intro h hp h678 h789 hl hr c0 c1 c2 c3 c4 c5 c6 c7
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blk 31 700 32 CC8.ok
  apply CC8.premise_sat (g := h) hp
  · intro r hr
    have v18 : CC8.value h 18 = h 0 1 2 := CC8.value_turn h 0 1 2
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v564 : CC8.value h 564 = h 2 3 4 := CC8.value_turn h 2 3 4
    have v583 : CC8.value h 583 = h 2 4 7 := CC8.value_turn h 2 4 7
    have v632 : CC8.value h 632 = h 2 7 8 := CC8.value_turn h 2 7 8
    have v839 : CC8.value h 839 = h 3 4 7 := CC8.value_turn h 3 4 7
    have v1110 : CC8.value h 1110 = h 4 5 6 := CC8.value_turn h 4 5 6
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1674 : CC8.value h 1674 = h 6 8 10 := CC8.value_turn h 6 8 10
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1930 : CC8.value h 1930 = h 7 8 10 := CC8.value_turn h 7 8 10
    have v2475 : CC8.value h 2475 = h 9 10 11 := CC8.value_turn h 9 10 11
    have v3021 : CC8.value h 3021 = h 11 12 13 := CC8.value_turn h 11 12 13
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v3567 : CC8.value h 3567 = h 13 14 15 := CC8.value_turn h 13 14 15
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
        exists_eq_left, v583]
      cases h 2 4 7 <;> decide
    · revert c7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
        exists_eq_left, v839]
      cases h 3 4 7 <;> decide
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

end OMACombCase3


theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.main OMACombCase1.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_case1Proof OMACombCase2.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_case2Proof OMACombCase3.Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_case3Proof
