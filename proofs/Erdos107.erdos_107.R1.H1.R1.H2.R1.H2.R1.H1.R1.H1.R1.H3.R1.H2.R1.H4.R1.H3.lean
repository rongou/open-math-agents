import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1
import Mathlib

/-!
# A finite ordered triple colouring for Erdős 107
Credit: @DTitovAI

Assume that none of the four configurations occurs. Each packet has at
most one change of colour. The clauses below exclude alternating triples
within a packet and the four kinds of witnesses. Each subsequent lemma
propagates forced colours under a temporary assumption. The last lemma
needs no temporary assumption. All inferences are direct proof terms.
-/

namespace OrderedTriples

private abbrev Colouring := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (h : Colouring) : Prop := ∀ a b c d, a < b → b < c → c < d →
    (h a b c = h a b d ∧ h a b d = h a c d) ∨
    (h a b c = h a b d ∧ h a c d = h b c d) ∨
    (h a b d = h a c d ∧ h a c d = h b c d)

private def Goal (h : Colouring) : Prop :=
    (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
      h a b c = true ∧ h b c d = true ∧ h c d e = true) ∨
    (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
      h a b c = false ∧ h b c d = false ∧ h c d e = false ∧ h d e f = false) ∨
    (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
      h a x y = true ∧ h x y b = true ∧ h a u v = false ∧ h u v b = false) ∨
    (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
      h a x b = true ∧ h a u v = false ∧ h u v w = false ∧ h v w b = false)

private structure Board where
  h : Colouring
  rule : Packet h
  avoid : ¬ Goal h
  a0 : h 6 7 8 = false
  a1 : h 7 8 9 = false
  a2 : h 5 6 7 = true
  a3 : h 8 9 10 = true
  a4 : ¬ (h 12 13 14 = true ∧ h 10 11 12 = true)
  a5 : ¬ (h 12 13 14 = true)
  a6 : h 6 9 11 = true
  a7 : ¬ (h 1 2 3 = true ∧ h 11 13 14 = true)
  a8 : h 1 2 3 = true
  a9 : ¬ (h 8 11 12 = true ∧ h 11 12 13 = true)
  a10 : ¬ (h 8 11 12 = true)
  a11 : ¬ (h 8 11 13 = true)
  a12 : ¬ (h 10 11 13 = true ∧ h 3 4 5 = true)
  a13 : ¬ (h 10 11 13 = true)
  a14 : h 1 2 4 = true

private abbrev Board.T (g : Board) (i j k : Fin 16) := g.h i j k = true
private abbrev Board.F (g : Board) (i j k : Fin 16) := g.h i j k = false

private theorem u {u v : Bool} (h : u = v → False) : u = (!v) := by
  cases u <;> cases v <;> simp_all

private theorem alt (x y z w : Bool) (h : (x = y ∧ y = z) ∨ (x = y ∧ z = w) ∨ (y = z ∧ z = w)) :
    ((x = true → y = false → z = true → False) ∧ (x = false → y = true → z = false → False)) ∧
    ((x = true → y = false → w = true → False) ∧ (x = false → y = true → w = false → False)) ∧
    ((x = true → z = false → w = true → False) ∧ (x = false → z = true → w = false → False)) ∧
    ((y = true → z = false → w = true → False) ∧ (y = false → z = true → w = false → False)) := by
  revert h
  cases x <;> cases y <;> cases z <;> cases w <;> simp

private theorem p00 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b c = true → g.h a b d = false → g.h a c d = true → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).1.1 e0 e1 e2

private theorem p01 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b c = false → g.h a b d = true → g.h a c d = false → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).1.2 e0 e1 e2

private theorem p10 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b c = true → g.h a b d = false → g.h b c d = true → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).2.1.1 e0 e1 e2

private theorem p11 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b c = false → g.h a b d = true → g.h b c d = false → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).2.1.2 e0 e1 e2

private theorem p20 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b c = true → g.h a c d = false → g.h b c d = true → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).2.2.1.1 e0 e1 e2

private theorem p21 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b c = false → g.h a c d = true → g.h b c d = false → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).2.2.1.2 e0 e1 e2

private theorem p30 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b d = true → g.h a c d = false → g.h b c d = true → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).2.2.2.1 e0 e1 e2

private theorem p31 (g : Board) {a b c d : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) :
    g.h a b d = false → g.h a c d = true → g.h b c d = false → False := by
  intro e0 e1 e2
  exact (alt _ _ _ _ (g.rule a b c d l0 l1 l2)).2.2.2.2 e0 e1 e2

private theorem cup (g : Board) {a b c d e : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) (l3 : d < e) :
    g.h a b c = true → g.h b c d = true → g.h c d e = true → False := by
  intro e0 e1 e2
  exact g.avoid <| Or.inl ⟨a, b, c, d, e, l0, l1, l2, l3, e0, e1, e2⟩

private theorem cap (g : Board) {a b c d e f : Fin 16} (l0 : a < b) (l1 : b < c) (l2 : c < d) (l3 : d < e) (l4 : e < f) :
    g.h a b c = false → g.h b c d = false → g.h c d e = false → g.h d e f = false → False := by
  intro e0 e1 e2 e3
  exact g.avoid <| Or.inr <| Or.inl ⟨a, b, c, d, e, f, l0, l1, l2, l3, l4, e0, e1, e2, e3⟩

private theorem fork (g : Board) {a b x y u v : Fin 16} (l0 : a < x) (l1 : x < y) (l2 : y < b) (l3 : a < u) (l4 : u < v) (l5 : v < b) :
    g.h a x y = true → g.h x y b = true → g.h a u v = false → g.h u v b = false → False := by
  intro e0 e1 e2 e3
  exact g.avoid <| Or.inr <| Or.inr <| Or.inl ⟨a, b, x, y, u, v, l0, l1, l2, l3, l4, l5, e0, e1, e2, e3⟩

private theorem fan (g : Board) {a b x u v w : Fin 16} (l0 : a < x) (l1 : x < b) (l2 : a < u) (l3 : u < v) (l4 : v < w) (l5 : w < b) :
    g.h a x b = true → g.h a u v = false → g.h u v w = false → g.h v w b = false → False := by
  intro e0 e1 e2 e3
  exact g.avoid <| Or.inr <| Or.inr <| Or.inr ⟨a, b, x, u, v, w, l0, l1, l2, l3, l4, l5, e0, e1, e2, e3⟩

private theorem l01 : (0 : Fin 16) < 1 := by decide
private theorem l02 : (0 : Fin 16) < 2 := by decide
private theorem l03 : (0 : Fin 16) < 3 := by decide
private theorem l04 : (0 : Fin 16) < 4 := by decide
private theorem l05 : (0 : Fin 16) < 5 := by decide
private theorem l06 : (0 : Fin 16) < 6 := by decide
private theorem l07 : (0 : Fin 16) < 7 := by decide
private theorem l08 : (0 : Fin 16) < 8 := by decide
private theorem l09 : (0 : Fin 16) < 9 := by decide
private theorem l0a : (0 : Fin 16) < 10 := by decide
private theorem l0b : (0 : Fin 16) < 11 := by decide
private theorem l0c : (0 : Fin 16) < 12 := by decide
private theorem l0d : (0 : Fin 16) < 13 := by decide
private theorem l0e : (0 : Fin 16) < 14 := by decide
private theorem l0f : (0 : Fin 16) < 15 := by decide
private theorem l12 : (1 : Fin 16) < 2 := by decide
private theorem l13 : (1 : Fin 16) < 3 := by decide
private theorem l14 : (1 : Fin 16) < 4 := by decide
private theorem l15 : (1 : Fin 16) < 5 := by decide
private theorem l16 : (1 : Fin 16) < 6 := by decide
private theorem l17 : (1 : Fin 16) < 7 := by decide
private theorem l18 : (1 : Fin 16) < 8 := by decide
private theorem l19 : (1 : Fin 16) < 9 := by decide
private theorem l1a : (1 : Fin 16) < 10 := by decide
private theorem l1b : (1 : Fin 16) < 11 := by decide
private theorem l1c : (1 : Fin 16) < 12 := by decide
private theorem l1d : (1 : Fin 16) < 13 := by decide
private theorem l1e : (1 : Fin 16) < 14 := by decide
private theorem l1f : (1 : Fin 16) < 15 := by decide
private theorem l23 : (2 : Fin 16) < 3 := by decide
private theorem l24 : (2 : Fin 16) < 4 := by decide
private theorem l25 : (2 : Fin 16) < 5 := by decide
private theorem l26 : (2 : Fin 16) < 6 := by decide
private theorem l27 : (2 : Fin 16) < 7 := by decide
private theorem l28 : (2 : Fin 16) < 8 := by decide
private theorem l29 : (2 : Fin 16) < 9 := by decide
private theorem l2a : (2 : Fin 16) < 10 := by decide
private theorem l2b : (2 : Fin 16) < 11 := by decide
private theorem l2c : (2 : Fin 16) < 12 := by decide
private theorem l2d : (2 : Fin 16) < 13 := by decide
private theorem l2e : (2 : Fin 16) < 14 := by decide
private theorem l2f : (2 : Fin 16) < 15 := by decide
private theorem l34 : (3 : Fin 16) < 4 := by decide
private theorem l35 : (3 : Fin 16) < 5 := by decide
private theorem l36 : (3 : Fin 16) < 6 := by decide
private theorem l37 : (3 : Fin 16) < 7 := by decide
private theorem l38 : (3 : Fin 16) < 8 := by decide
private theorem l39 : (3 : Fin 16) < 9 := by decide
private theorem l3a : (3 : Fin 16) < 10 := by decide
private theorem l3b : (3 : Fin 16) < 11 := by decide
private theorem l3c : (3 : Fin 16) < 12 := by decide
private theorem l3d : (3 : Fin 16) < 13 := by decide
private theorem l3e : (3 : Fin 16) < 14 := by decide
private theorem l3f : (3 : Fin 16) < 15 := by decide
private theorem l45 : (4 : Fin 16) < 5 := by decide
private theorem l46 : (4 : Fin 16) < 6 := by decide
private theorem l47 : (4 : Fin 16) < 7 := by decide
private theorem l48 : (4 : Fin 16) < 8 := by decide
private theorem l49 : (4 : Fin 16) < 9 := by decide
private theorem l4a : (4 : Fin 16) < 10 := by decide
private theorem l4b : (4 : Fin 16) < 11 := by decide
private theorem l4c : (4 : Fin 16) < 12 := by decide
private theorem l4d : (4 : Fin 16) < 13 := by decide
private theorem l4e : (4 : Fin 16) < 14 := by decide
private theorem l4f : (4 : Fin 16) < 15 := by decide
private theorem l56 : (5 : Fin 16) < 6 := by decide
private theorem l57 : (5 : Fin 16) < 7 := by decide
private theorem l58 : (5 : Fin 16) < 8 := by decide
private theorem l59 : (5 : Fin 16) < 9 := by decide
private theorem l5a : (5 : Fin 16) < 10 := by decide
private theorem l5b : (5 : Fin 16) < 11 := by decide
private theorem l5c : (5 : Fin 16) < 12 := by decide
private theorem l5d : (5 : Fin 16) < 13 := by decide
private theorem l5e : (5 : Fin 16) < 14 := by decide
private theorem l5f : (5 : Fin 16) < 15 := by decide
private theorem l67 : (6 : Fin 16) < 7 := by decide
private theorem l68 : (6 : Fin 16) < 8 := by decide
private theorem l69 : (6 : Fin 16) < 9 := by decide
private theorem l6a : (6 : Fin 16) < 10 := by decide
private theorem l6b : (6 : Fin 16) < 11 := by decide
private theorem l6c : (6 : Fin 16) < 12 := by decide
private theorem l6d : (6 : Fin 16) < 13 := by decide
private theorem l6e : (6 : Fin 16) < 14 := by decide
private theorem l6f : (6 : Fin 16) < 15 := by decide
private theorem l78 : (7 : Fin 16) < 8 := by decide
private theorem l79 : (7 : Fin 16) < 9 := by decide
private theorem l7a : (7 : Fin 16) < 10 := by decide
private theorem l7b : (7 : Fin 16) < 11 := by decide
private theorem l7c : (7 : Fin 16) < 12 := by decide
private theorem l7d : (7 : Fin 16) < 13 := by decide
private theorem l7e : (7 : Fin 16) < 14 := by decide
private theorem l7f : (7 : Fin 16) < 15 := by decide
private theorem l89 : (8 : Fin 16) < 9 := by decide
private theorem l8a : (8 : Fin 16) < 10 := by decide
private theorem l8b : (8 : Fin 16) < 11 := by decide
private theorem l8c : (8 : Fin 16) < 12 := by decide
private theorem l8d : (8 : Fin 16) < 13 := by decide
private theorem l8e : (8 : Fin 16) < 14 := by decide
private theorem l8f : (8 : Fin 16) < 15 := by decide
private theorem l9a : (9 : Fin 16) < 10 := by decide
private theorem l9b : (9 : Fin 16) < 11 := by decide
private theorem l9c : (9 : Fin 16) < 12 := by decide
private theorem l9d : (9 : Fin 16) < 13 := by decide
private theorem l9e : (9 : Fin 16) < 14 := by decide
private theorem l9f : (9 : Fin 16) < 15 := by decide
private theorem lab : (10 : Fin 16) < 11 := by decide
private theorem lac : (10 : Fin 16) < 12 := by decide
private theorem lad : (10 : Fin 16) < 13 := by decide
private theorem lae : (10 : Fin 16) < 14 := by decide
private theorem laf : (10 : Fin 16) < 15 := by decide
private theorem lbc : (11 : Fin 16) < 12 := by decide
private theorem lbd : (11 : Fin 16) < 13 := by decide
private theorem lbe : (11 : Fin 16) < 14 := by decide
private theorem lbf : (11 : Fin 16) < 15 := by decide
private theorem lcd : (12 : Fin 16) < 13 := by decide
private theorem lce : (12 : Fin 16) < 14 := by decide
private theorem lcf : (12 : Fin 16) < 15 := by decide
private theorem lde : (13 : Fin 16) < 14 := by decide
private theorem ldf : (13 : Fin 16) < 15 := by decide
private theorem lef : (14 : Fin 16) < 15 := by decide

variable (g : Board)
include g

private theorem qb: g.T 4 5 6 → g.T 5 6 10 → g.T 6 10 11 → False:=cup g l45 l56 l6a lab

private theorem qc: g.F 6 9 10 → g.F 9 10 12 → g.F 10 12 14 → g.F 12 14 15 → False:=cap g l69 l9a lac lce lef

private theorem qe: g.T 2 9 10 → g.F 2 3 5 → g.F 3 5 8 → g.F 5 8 10 → False:=fan g l29 l9a l23 l35 l58 l8a

private theorem qh: g.F 2 6 8 → g.T 2 8 10 → g.F 6 8 10 → False:=p21 g l26 l68 l8a

private theorem qi: g.T 0 3 4 → g.T 3 4 7 → g.T 4 7 11 → False:=cup g l03 l34 l47 l7b

private theorem qk: g.T 3 5 6 → g.T 5 6 8 → g.F 3 4 7 → g.F 4 7 8 → False:=fork g l35 l56 l68 l34 l47 l78

private theorem ql: g.T 3 4 9 → g.T 4 9 12 → g.F 3 5 11 → g.F 5 11 12 → False:=fork g l34 l49 l9c l35 l5b lbc

private theorem qm: g.T 3 6 8 → g.T 6 8 12 → g.F 3 4 11 → g.F 4 11 12 → False:=fork g l36 l68 l8c l34 l4b lbc

private theorem qn: g.T 5 6 9 → g.T 6 9 12 → g.F 5 8 10 → g.F 8 10 12 → False:=fork g l56 l69 l9c l58 l8a lac

private theorem qo: g.F 2 3 6 → g.F 3 6 8 → g.F 6 8 12 → g.F 8 12 14 → False:=cap g l23 l36 l68 l8c lce

private theorem qr: g.T 1 2 5 → g.T 2 5 10 → g.T 5 10 11 → False:=cup g l12 l25 l5a lab

private theorem qs: g.T 5 6 8 → g.F 5 6 11 → g.T 6 8 11 → False:=p10 g l56 l68 l8b

private theorem qt: g.T 1 2 3 → g.T 2 3 4 → g.T 3 4 6 → False:=cup g l12 l23 l34 l46

private theorem qu: g.F 0 2 3 → g.F 2 3 9 → g.F 3 9 10 → g.F 9 10 14 → False:=cap g l02 l23 l39 l9a lae

private theorem qv: g.T 2 9 10 → g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 10 → False:=fan g l29 l9a l23 l34 l46 l6a

private theorem qw: g.T 0 6 7 → g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 7 → False:=fan g l06 l67 l01 l12 l25 l57

private theorem qx: g.F 2 5 6 → g.F 5 6 8 → g.F 6 8 12 → g.F 8 12 14 → False:=cap g l25 l56 l68 l8c lce

private theorem qy: g.T 4 7 8 → g.F 4 8 11 → g.T 7 8 11 → False:=p20 g l47 l78 l8b

private theorem qz: g.F 5 6 9 → g.T 5 6 14 → g.F 6 9 14 → False:=p11 g l56 l69 l9e

private theorem qA: g.T 5 7 11 → g.T 7 11 12 → g.T 11 12 15 → False:=cup g l57 l7b lbc lcf

private theorem qB: g.F 2 5 6 → g.F 5 6 12 → g.F 6 12 14 → g.F 12 14 15 → False:=cap g l25 l56 l6c lce lef

private theorem qD: g.T 0 1 2 → g.T 1 2 4 → g.T 2 4 6 → False:=cup g l01 l12 l24 l46

private theorem qG: g.F 1 2 6 → g.T 1 2 9 → g.F 2 6 9 → False:=p11 g l12 l26 l69

private theorem qH: g.T 2 9 10 → g.F 2 3 7 → g.F 3 7 8 → g.F 7 8 10 → False:=fan g l29 l9a l23 l37 l78 l8a

private theorem qK: g.F 2 4 8 → g.F 4 8 10 → g.F 8 10 12 → g.F 10 12 14 → False:=cap g l24 l48 l8a lac lce

private theorem qL: g.T 4 7 9 → g.T 7 9 12 → g.F 4 5 11 → g.F 5 11 12 → False:=fork g l47 l79 l9c l45 l5b lbc

private theorem qM: g.F 2 4 7 → g.F 4 7 8 → g.F 7 8 10 → g.F 8 10 14 → False:=cap g l24 l47 l78 l8a lae

private theorem qN: g.T 8 12 13 → g.T 12 13 15 → g.F 8 10 11 → g.F 10 11 15 → False:=fork g l8c lcd ldf l8a lab lbf

private theorem qP: g.T 7 10 12 → g.T 10 12 14 → g.T 12 14 15 → False:=cup g l7a lac lce lef

private theorem qQ: g.F 4 6 7 → g.F 6 7 8 → g.F 7 8 10 → g.F 8 10 14 → False:=cap g l46 l67 l78 l8a lae

private theorem qR: g.F 4 6 7 → g.F 6 7 11 → g.F 7 11 13 → g.F 11 13 14 → False:=cap g l46 l67 l7b lbd lde

private theorem qS: g.F 6 7 9 → g.F 7 9 10 → g.F 9 10 13 → g.F 10 13 14 → False:=cap g l67 l79 l9a lad lde

private theorem qT: g.T 3 5 7 → g.F 3 6 7 → g.T 5 6 7 → False:=p30 g l35 l56 l67

private theorem qU: g.T 4 6 9 → g.T 6 9 10 → g.T 9 10 11 → False:=cup g l46 l69 l9a lab

private theorem qV: g.F 5 9 10 → g.T 5 9 12 → g.F 9 10 12 → False:=p11 g l59 l9a lac

private theorem qW: g.T 1 2 3 → g.T 2 3 9 → g.F 1 5 7 → g.F 5 7 9 → False:=fork g l12 l23 l39 l15 l57 l79

private theorem qX: g.T 3 6 8 → g.T 6 8 11 → g.F 3 4 5 → g.F 4 5 11 → False:=fork g l36 l68 l8b l34 l45 l5b

private theorem qY: g.T 7 8 10 → g.T 8 10 13 → g.T 10 13 15 → False:=cup g l78 l8a lad ldf

private theorem qZ: g.T 3 4 9 → g.T 4 9 10 → g.T 9 10 11 → False:=cup g l34 l49 l9a lab

private theorem qad: g.T 2 6 9 → g.T 6 9 12 → g.F 2 4 10 → g.F 4 10 12 → False:=fork g l26 l69 l9c l24 l4a lac

private theorem qaf: g.T 5 6 9 → g.F 5 9 11 → g.T 6 9 11 → False:=p20 g l56 l69 l9b

private theorem qag: g.T 4 6 10 → g.T 6 10 12 → g.F 4 7 11 → g.F 7 11 12 → False:=fork g l46 l6a lac l47 l7b lbc

private theorem qah: g.T 5 7 8 → g.F 5 8 11 → g.T 7 8 11 → False:=p20 g l57 l78 l8b

private theorem qai: g.T 4 5 7 → g.T 5 7 8 → g.T 7 8 11 → False:=cup g l45 l57 l78 l8b

private theorem qaj: g.T 5 8 10 → g.T 8 10 12 → g.T 10 12 13 → False:=cup g l58 l8a lac lcd

private theorem qak: g.T 1 5 7 → g.T 5 7 11 → g.T 7 11 13 → False:=cup g l15 l57 l7b lbd

private theorem qal: g.T 6 10 14 → g.T 10 14 15 → g.F 6 12 13 → g.F 12 13 15 → False:=fork g l6a lae lef l6c lcd ldf

private theorem qam: g.T 1 2 6 → g.T 2 6 8 → g.F 1 5 7 → g.F 5 7 8 → False:=fork g l12 l26 l68 l15 l57 l78

private theorem qan: g.F 0 2 3 → g.F 2 3 6 → g.F 3 6 9 → g.F 6 9 14 → False:=cap g l02 l23 l36 l69 l9e

private theorem qao: g.T 3 6 11 → g.T 6 11 12 → g.T 11 12 13 → False:=cup g l36 l6b lbc lcd

private theorem qaq: g.T 4 5 9 → g.T 5 9 10 → g.T 9 10 11 → False:=cup g l45 l59 l9a lab

private theorem qar: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 12 → g.F 5 12 14 → False:=cap g l01 l12 l25 l5c lce

private theorem qat: g.T 6 12 14 → g.F 6 7 9 → g.F 7 9 10 → g.F 9 10 14 → False:=fan g l6c lce l67 l79 l9a lae

private theorem qau: g.T 8 12 14 → g.T 12 14 15 → g.F 8 11 13 → g.F 11 13 15 → False:=fork g l8c lce lef l8b lbd ldf

private theorem qav: g.T 9 12 14 → g.T 12 14 15 → g.F 9 10 13 → g.F 10 13 15 → False:=fork g l9c lce lef l9a lad ldf

private theorem qaw: g.T 0 1 2 → g.T 1 2 3 → g.T 2 3 4 → False:=cup g l01 l12 l23 l34

private theorem qay: g.T 3 5 8 → g.T 5 8 12 → g.F 3 4 11 → g.F 4 11 12 → False:=fork g l35 l58 l8c l34 l4b lbc

private theorem qaz: g.F 0 1 2 → g.F 1 2 6 → g.F 2 6 12 → g.F 6 12 15 → False:=cap g l01 l12 l26 l6c lcf

private theorem qaC: g.F 5 6 9 → g.F 6 9 10 → g.F 9 10 13 → g.F 10 13 14 → False:=cap g l56 l69 l9a lad lde

private theorem qaD: g.T 3 4 5 → g.T 4 5 12 → g.F 3 7 11 → g.F 7 11 12 → False:=fork g l34 l45 l5c l37 l7b lbc

private theorem qaF: g.T 3 5 6 → g.T 5 6 8 → g.T 6 8 11 → False:=cup g l35 l56 l68 l8b

private theorem qaG: g.F 2 4 6 → g.F 4 6 8 → g.F 6 8 12 → g.F 8 12 14 → False:=cap g l24 l46 l68 l8c lce

private theorem qaH: g.T 5 8 12 → g.T 8 12 13 → g.T 12 13 15 → False:=cup g l58 l8c lcd ldf

private theorem qaI: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 12 → g.F 6 12 14 → False:=cap g l24 l45 l56 l6c lce

private theorem qaJ: g.F 3 4 5 → g.F 4 5 7 → g.F 5 7 9 → g.F 7 9 12 → False:=cap g l34 l45 l57 l79 l9c

private theorem qaM: g.T 4 8 10 → g.T 8 10 12 → g.F 4 6 11 → g.F 6 11 12 → False:=fork g l48 l8a lac l46 l6b lbc

private theorem qaP: g.F 3 4 5 → g.F 4 5 6 → g.F 5 6 8 → g.F 6 8 9 → False:=cap g l34 l45 l56 l68 l89

private theorem qaS: g.T 0 1 2 → g.T 1 2 4 → g.T 2 4 5 → False:=cup g l01 l12 l24 l45

private theorem qaT: g.T 3 9 10 → g.F 3 5 7 → g.F 5 7 8 → g.F 7 8 10 → False:=fan g l39 l9a l35 l57 l78 l8a

private theorem qaU: g.F 5 9 10 → g.T 5 10 14 → g.F 9 10 14 → False:=p21 g l59 l9a lae

private theorem qaW: g.T 1 3 7 → g.T 3 7 8 → g.T 7 8 11 → False:=cup g l13 l37 l78 l8b

private theorem qaY: g.F 2 3 10 → g.F 3 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=cap g l23 l3a lac lcd lde

private theorem qaZ: g.T 3 9 10 → g.T 9 10 11 → g.F 3 4 7 → g.F 4 7 11 → False:=fork g l39 l9a lab l34 l47 l7b

private theorem qba: g.T 2 7 8 → g.T 7 8 12 → g.F 2 3 11 → g.F 3 11 12 → False:=fork g l27 l78 l8c l23 l3b lbc

private theorem qbb: g.T 6 9 10 → g.T 9 10 12 → g.F 6 7 11 → g.F 7 11 12 → False:=fork g l69 l9a lac l67 l7b lbc

private theorem qbe: g.F 7 8 9 → g.T 7 9 14 → g.F 8 9 14 → False:=p21 g l78 l89 l9e

private theorem qbg: g.T 4 6 10 → g.T 6 10 14 → g.F 4 11 13 → g.F 11 13 14 → False:=fork g l46 l6a lae l4b lbd lde

private theorem qbh: g.T 4 5 6 → g.T 5 6 7 → g.T 6 7 11 → False:=cup g l45 l56 l67 l7b

private theorem qbj: g.T 1 2 6 → g.T 2 6 8 → g.F 1 4 7 → g.F 4 7 8 → False:=fork g l12 l26 l68 l14 l47 l78

private theorem qbk: g.T 0 1 4 → g.T 1 4 6 → g.T 4 6 7 → False:=cup g l01 l14 l46 l67

private theorem qbm: g.F 2 3 5 → g.F 3 5 7 → g.F 5 7 8 → g.F 7 8 9 → False:=cap g l23 l35 l57 l78 l89

private theorem qbn: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 9 → g.F 6 9 14 → False:=cap g l24 l45 l56 l69 l9e

private theorem qbo: g.T 2 5 10 → g.T 5 10 12 → g.F 2 7 8 → g.F 7 8 12 → False:=fork g l25 l5a lac l27 l78 l8c

private theorem qbp: g.T 2 6 9 → g.F 2 3 5 → g.F 3 5 8 → g.F 5 8 9 → False:=fan g l26 l69 l23 l35 l58 l89

private theorem qbr: g.F 5 6 9 → g.F 6 9 12 → g.F 9 12 13 → g.F 12 13 14 → False:=cap g l56 l69 l9c lcd lde

private theorem qbt: g.T 2 5 6 → g.F 2 5 7 → g.T 5 6 7 → False:=p10 g l25 l56 l67

private theorem qbu: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 8 → g.F 5 8 9 → False:=cap g l23 l34 l45 l58 l89

private theorem qby: g.T 2 6 8 → g.T 6 8 11 → g.F 2 3 4 → g.F 3 4 11 → False:=fork g l26 l68 l8b l23 l34 l4b

private theorem qbz: g.T 1 9 10 → g.F 1 2 5 → g.F 2 5 8 → g.F 5 8 10 → False:=fan g l19 l9a l12 l25 l58 l8a

private theorem qbB: g.T 1 4 6 → g.T 4 6 8 → g.T 6 8 11 → False:=cup g l14 l46 l68 l8b

private theorem qbC: g.T 3 4 8 → g.T 4 8 12 → g.F 3 5 11 → g.F 5 11 12 → False:=fork g l34 l48 l8c l35 l5b lbc

private theorem qbD: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 6 → g.F 5 6 14 → False:=cap g l23 l34 l45 l56 l6e

private theorem qbE: g.T 0 2 3 → g.T 2 3 8 → g.F 0 1 5 → g.F 1 5 8 → False:=fork g l02 l23 l38 l01 l15 l58

private theorem qbH: g.F 1 2 6 → g.F 2 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=cap g l12 l26 l69 l9a lae

private theorem qbK: g.T 1 2 6 → g.T 2 6 7 → g.F 1 3 5 → g.F 3 5 7 → False:=fork g l12 l26 l67 l13 l35 l57

private theorem qbM: g.F 2 5 8 → g.F 5 8 10 → g.F 8 10 12 → g.F 10 12 14 → False:=cap g l25 l58 l8a lac lce

private theorem qbN: g.F 2 4 6 → g.F 4 6 8 → g.F 6 8 10 → g.F 8 10 12 → False:=cap g l24 l46 l68 l8a lac

private theorem qbO: g.F 6 7 8 → g.F 7 8 9 → g.F 8 9 14 → g.F 9 14 15 → False:=cap g l67 l78 l89 l9e lef

private theorem qbP: g.F 0 1 3 → g.F 1 3 4 → g.F 3 4 6 → g.F 4 6 14 → False:=cap g l01 l13 l34 l46 l6e

private theorem qbQ: g.F 1 2 5 → g.T 1 2 9 → g.F 2 5 9 → False:=p11 g l12 l25 l59

private theorem qbR: g.T 6 12 14 → g.F 6 7 11 → g.F 7 11 13 → g.F 11 13 14 → False:=fan g l6c lce l67 l7b lbd lde

private theorem qbS: g.T 8 11 13 → False:=fun v0 => g.a11 v0
private theorem u21: g.F 8 11 13:=u (qbS g)

private theorem qbT: g.T 6 10 12 → g.T 10 12 13 → g.F 6 7 11 → g.F 7 11 13 → False:=fork g l6a lac lcd l67 l7b lbd

private theorem qbV: g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 12 → g.F 6 12 14 → False:=cap g l23 l34 l46 l6c lce

private theorem qbW: g.T 4 6 8 → g.T 6 8 12 → g.T 8 12 13 → False:=cup g l46 l68 l8c lcd

private theorem qbY: g.F 6 8 10 → g.T 6 10 14 → g.F 8 10 14 → False:=p21 g l68 l8a lae

private theorem qca: g.T 1 4 6 → g.T 4 6 9 → g.T 6 9 11 → False:=cup g l14 l46 l69 l9b

private theorem qcb: g.T 0 2 5 → g.T 2 5 6 → g.T 5 6 7 → False:=cup g l02 l25 l56 l67

private theorem qcc: g.T 1 2 8 → g.T 2 8 11 → g.F 1 3 5 → g.F 3 5 11 → False:=fork g l12 l28 l8b l13 l35 l5b

private theorem qce: g.F 2 5 7 → g.F 5 7 8 → g.F 7 8 9 → g.F 8 9 14 → False:=cap g l25 l57 l78 l89 l9e

private theorem qci: g.F 2 3 5 → g.T 2 3 6 → g.F 2 5 6 → False:=p01 g l23 l35 l56

private theorem qcj: g.F 6 8 11 → g.F 8 11 12 → g.F 11 12 13 → g.F 12 13 14 → False:=cap g l68 l8b lbc lcd lde

private theorem qck: g.F 3 4 5 → g.F 4 5 6 → g.F 5 6 9 → g.F 6 9 14 → False:=cap g l34 l45 l56 l69 l9e

private theorem qcl: g.T 5 6 9 → g.T 6 9 10 → g.T 9 10 11 → False:=cup g l56 l69 l9a lab

private theorem qcm: g.T 1 3 8 → g.T 3 8 10 → g.T 8 10 11 → False:=cup g l13 l38 l8a lab

private theorem qcn: g.T 1 2 4 → g.T 2 4 5 → g.T 4 5 7 → False:=cup g l12 l24 l45 l57

private theorem qcq: g.T 4 11 12 → g.T 11 12 13 → g.T 12 13 15 → False:=cup g l4b lbc lcd ldf

private theorem qcr: g.T 5 6 11 → g.F 5 10 11 → g.T 6 10 11 → False:=p30 g l56 l6a lab

private theorem qcs: g.F 0 2 3 → g.F 2 3 4 → g.F 3 4 9 → g.F 4 9 14 → False:=cap g l02 l23 l34 l49 l9e

private theorem qct: g.T 2 5 14 → g.F 2 3 6 → g.F 3 6 9 → g.F 6 9 14 → False:=fan g l25 l5e l23 l36 l69 l9e

private theorem qcv: g.T 2 9 10 → g.T 9 10 11 → g.F 2 4 7 → g.F 4 7 11 → False:=fork g l29 l9a lab l24 l47 l7b

private theorem qcx: g.T 7 8 10 → g.F 7 8 12 → g.T 8 10 12 → False:=p10 g l78 l8a lac

private theorem qcy: g.T 2 6 9 → g.F 2 4 5 → g.F 4 5 8 → g.F 5 8 9 → False:=fan g l26 l69 l24 l45 l58 l89

private theorem qcz: g.T 1 4 5 → g.T 4 5 8 → g.T 5 8 11 → False:=cup g l14 l45 l58 l8b

private theorem qcB: g.T 3 6 8 → g.T 6 8 11 → g.F 3 4 7 → g.F 4 7 11 → False:=fork g l36 l68 l8b l34 l47 l7b

private theorem qcC: g.T 2 9 12 → g.F 2 3 8 → g.F 3 8 10 → g.F 8 10 12 → False:=fan g l29 l9c l23 l38 l8a lac

private theorem qcD: g.T 1 3 4 → g.T 3 4 7 → g.T 4 7 11 → False:=cup g l13 l34 l47 l7b

private theorem qcE: g.F 0 1 2 → g.F 1 2 6 → g.F 2 6 14 → g.F 6 14 15 → False:=cap g l01 l12 l26 l6e lef

private theorem qcF: g.F 0 2 5 → g.F 2 5 9 → g.F 5 9 14 → g.F 9 14 15 → False:=cap g l02 l25 l59 l9e lef

private theorem qcG: g.T 7 8 10 → g.T 8 10 14 → g.F 7 11 13 → g.F 11 13 14 → False:=fork g l78 l8a lae l7b lbd lde

private theorem qcH: g.F 0 2 6 → g.F 2 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=cap g l02 l26 l69 l9a lae

private theorem qcI: g.T 0 2 6 → g.T 2 6 7 → g.F 0 1 3 → g.F 1 3 7 → False:=fork g l02 l26 l67 l01 l13 l37

private theorem qcM: g.T 4 7 11 → g.T 7 11 12 → g.T 11 12 13 → False:=cup g l47 l7b lbc lcd

private theorem qcN: g.T 2 5 9 → g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 9 → False:=fan g l25 l59 l23 l34 l46 l69

private theorem qcO: g.F 2 4 9 → g.F 4 9 12 → g.F 9 12 13 → g.F 12 13 14 → False:=cap g l24 l49 l9c lcd lde

private theorem qcP: g.T 3 4 6 → g.T 4 6 12 → g.T 6 12 13 → False:=cup g l34 l46 l6c lcd

private theorem qcQ: g.F 2 4 5 → g.F 4 5 8 → g.F 5 8 10 → g.F 8 10 12 → False:=cap g l24 l45 l58 l8a lac

private theorem qcR: g.T 3 6 9 → g.F 3 4 5 → g.F 4 5 7 → g.F 5 7 9 → False:=fan g l36 l69 l34 l45 l57 l79

private theorem qcT: g.T 1 2 4 → g.T 2 4 6 → g.T 4 6 11 → False:=cup g l12 l24 l46 l6b

private theorem qcV: g.T 3 4 8 → g.T 4 8 11 → g.F 3 5 7 → g.F 5 7 11 → False:=fork g l34 l48 l8b l35 l57 l7b

private theorem qcW: g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 9 → g.F 6 9 14 → False:=cap g l23 l34 l46 l69 l9e

private theorem qcX: g.T 4 5 7 → g.T 5 7 10 → g.T 7 10 11 → False:=cup g l45 l57 l7a lab

private theorem qda: g.T 3 4 5 → g.T 4 5 11 → g.T 5 11 13 → False:=cup g l34 l45 l5b lbd

private theorem qdb: g.F 1 2 6 → g.F 2 6 7 → g.F 6 7 8 → g.F 7 8 9 → False:=cap g l12 l26 l67 l78 l89

private theorem qdc: g.T 1 7 11 → g.T 7 11 13 → g.T 11 13 15 → False:=cup g l17 l7b lbd ldf

private theorem qdd: g.T 0 1 3 → g.T 1 3 6 → g.T 3 6 7 → False:=cup g l01 l13 l36 l67

private theorem qdf: g.T 1 3 6 → g.T 3 6 9 → g.T 6 9 11 → False:=cup g l13 l36 l69 l9b

private theorem qdh: g.T 5 7 9 → g.T 7 9 10 → g.T 9 10 11 → False:=cup g l57 l79 l9a lab

private theorem qdj: g.T 5 12 13 → g.T 12 13 15 → g.F 5 10 11 → g.F 10 11 15 → False:=fork g l5c lcd ldf l5a lab lbf

private theorem qdk: g.T 3 4 5 → g.T 4 5 7 → g.T 5 7 11 → False:=cup g l34 l45 l57 l7b

private theorem qdm: g.T 4 9 10 → g.T 9 10 11 → g.F 4 5 7 → g.F 5 7 11 → False:=fork g l49 l9a lab l45 l57 l7b

private theorem qdn: g.T 1 2 3 → g.T 2 3 7 → g.F 1 4 5 → g.F 4 5 7 → False:=fork g l12 l23 l37 l14 l45 l57

private theorem qdp: g.T 2 5 9 → g.T 5 9 10 → g.T 9 10 11 → False:=cup g l25 l59 l9a lab

private theorem qdq: g.T 2 9 12 → g.F 2 3 4 → g.F 3 4 8 → g.F 4 8 12 → False:=fan g l29 l9c l23 l34 l48 l8c

private theorem qdr: g.T 5 6 12 → g.F 5 7 8 → g.F 7 8 9 → g.F 8 9 12 → False:=fan g l56 l6c l57 l78 l89 l9c

private theorem qds: g.T 0 9 10 → g.F 0 2 3 → g.F 2 3 8 → g.F 3 8 10 → False:=fan g l09 l9a l02 l23 l38 l8a

private theorem qdt: g.T 2 5 9 → g.F 2 3 4 → g.F 3 4 8 → g.F 4 8 9 → False:=fan g l25 l59 l23 l34 l48 l89

private theorem qdu: g.T 1 2 5 → g.T 2 5 7 → g.T 5 7 11 → False:=cup g l12 l25 l57 l7b

private theorem qdv: g.T 2 5 6 → g.T 5 6 9 → g.T 6 9 11 → False:=cup g l25 l56 l69 l9b

private theorem qdw: g.F 2 4 6 → g.T 2 6 9 → g.F 4 6 9 → False:=p21 g l24 l46 l69

private theorem qdA: g.F 6 7 9 → g.F 7 9 10 → g.F 9 10 14 → g.F 10 14 15 → False:=cap g l67 l79 l9a lae lef

private theorem qdB: g.T 3 4 6 → g.T 4 6 11 → g.T 6 11 13 → False:=cup g l34 l46 l6b lbd

private theorem qdF: g.T 6 10 13 → g.T 10 13 15 → g.F 6 8 11 → g.F 8 11 15 → False:=fork g l6a lad ldf l68 l8b lbf

private theorem qdH: g.T 1 2 6 → g.F 1 3 4 → g.F 3 4 5 → g.F 4 5 6 → False:=fan g l12 l26 l13 l34 l45 l56

private theorem qdK: g.T 0 1 3 → g.T 1 3 5 → g.T 3 5 11 → False:=cup g l01 l13 l35 l5b

private theorem qdM: g.F 2 4 5 → g.F 4 5 8 → g.F 5 8 9 → g.F 8 9 14 → False:=cap g l24 l45 l58 l89 l9e

private theorem qdN: g.T 0 2 3 → g.T 2 3 5 → g.F 0 1 4 → g.F 1 4 5 → False:=fork g l02 l23 l35 l01 l14 l45

private theorem qdO: g.T 4 6 14 → g.F 4 7 8 → g.F 7 8 9 → g.F 8 9 14 → False:=fan g l46 l6e l47 l78 l89 l9e

private theorem qdQ: g.F 0 2 4 → g.F 2 4 9 → g.F 4 9 12 → g.F 9 12 14 → False:=cap g l02 l24 l49 l9c lce

private theorem qdR: g.T 1 2 6 → g.T 2 6 8 → g.T 6 8 11 → False:=cup g l12 l26 l68 l8b

private theorem qdS: g.T 5 6 9 → g.T 6 9 12 → g.F 5 7 10 → g.F 7 10 12 → False:=fork g l56 l69 l9c l57 l7a lac

private theorem qdU: g.T 3 6 8 → g.T 6 8 12 → g.F 3 5 11 → g.F 5 11 12 → False:=fork g l36 l68 l8c l35 l5b lbc

private theorem qdV: g.T 2 8 10 → g.T 8 10 11 → g.F 2 5 6 → g.F 5 6 11 → False:=fork g l28 l8a lab l25 l56 l6b

private theorem qdW: g.T 1 2 4 → g.T 2 4 8 → g.T 4 8 11 → False:=cup g l12 l24 l48 l8b

private theorem qdY: g.T 1 2 4 → g.T 2 4 5 → g.T 4 5 11 → False:=cup g l12 l24 l45 l5b

private theorem qdZ: g.T 0 3 4 → g.T 3 4 6 → g.T 4 6 7 → False:=cup g l03 l34 l46 l67

private theorem qea: g.F 6 7 8 → g.F 7 8 10 → g.F 8 10 13 → g.F 10 13 14 → False:=cap g l67 l78 l8a lad lde

private theorem qeb: g.F 2 3 4 → g.F 3 4 7 → g.F 4 7 9 → g.F 7 9 14 → False:=cap g l23 l34 l47 l79 l9e

private theorem qec: g.T 8 10 13 → g.T 10 13 15 → g.F 8 11 12 → g.F 11 12 15 → False:=fork g l8a lad ldf l8b lbc lcf

private theorem qed: g.T 0 1 2 → g.T 1 2 3 → g.T 2 3 5 → False:=cup g l01 l12 l23 l35

private theorem qee: g.T 4 6 9 → g.F 4 9 11 → g.T 6 9 11 → False:=p20 g l46 l69 l9b

private theorem qeg: g.F 0 2 3 → g.F 2 3 9 → g.F 3 9 14 → g.F 9 14 15 → False:=cap g l02 l23 l39 l9e lef

private theorem qeh: g.T 2 5 9 → g.T 5 9 10 → g.F 2 4 8 → g.F 4 8 10 → False:=fork g l25 l59 l9a l24 l48 l8a

private theorem qei: g.T 2 6 7 → g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 7 → False:=fan g l26 l67 l23 l34 l45 l57

private theorem qej: g.F 3 6 7 → g.F 6 7 11 → g.F 7 11 13 → g.F 11 13 14 → False:=cap g l36 l67 l7b lbd lde

private theorem qek: g.T 1 3 6 → g.T 3 6 8 → g.T 6 8 11 → False:=cup g l13 l36 l68 l8b

private theorem qel: g.T 8 9 14 → g.F 8 11 12 → g.F 11 12 13 → g.F 12 13 14 → False:=fan g l89 l9e l8b lbc lcd lde

private theorem qem: g.F 2 6 9 → g.T 2 9 10 → g.F 6 9 10 → False:=p21 g l26 l69 l9a

private theorem qen: g.T 1 2 3 → g.T 11 13 14 → False:=fun v0 v1 => g.a7 ⟨v0, v1⟩

private theorem qep: g.T 1 3 5 → g.T 3 5 8 → g.T 5 8 11 → False:=cup g l13 l35 l58 l8b

private theorem qeq: g.T 0 1 3 → g.T 1 3 4 → g.T 3 4 7 → False:=cup g l01 l13 l34 l47

private theorem qer: g.F 4 5 7 → g.F 5 7 8 → g.F 7 8 9 → g.F 8 9 14 → False:=cap g l45 l57 l78 l89 l9e

private theorem qet: g.T 4 7 11 → g.T 7 11 12 → g.T 11 12 15 → False:=cup g l47 l7b lbc lcf

private theorem qeu: g.F 4 7 8 → g.T 4 8 10 → g.F 7 8 10 → False:=p21 g l47 l78 l8a

private theorem qex: g.T 2 5 12 → g.F 2 3 6 → g.F 3 6 9 → g.F 6 9 12 → False:=fan g l25 l5c l23 l36 l69 l9c

private theorem qey: g.F 2 3 5 → g.F 3 5 6 → g.F 5 6 9 → g.F 6 9 14 → False:=cap g l23 l35 l56 l69 l9e

private theorem qez: g.T 2 5 12 → g.F 2 7 8 → g.F 7 8 10 → g.F 8 10 12 → False:=fan g l25 l5c l27 l78 l8a lac

private theorem qeA: g.T 1 2 4 → g.T 2 4 6 → g.T 4 6 7 → False:=cup g l12 l24 l46 l67

private theorem qeB: g.T 5 6 14 → g.F 5 7 8 → g.F 7 8 12 → g.F 8 12 14 → False:=fan g l56 l6e l57 l78 l8c lce

private theorem qeC: g.F 2 3 4 → g.F 3 4 9 → g.F 4 9 12 → g.F 9 12 14 → False:=cap g l23 l34 l49 l9c lce

private theorem qeF: g.F 2 4 9 → g.T 2 9 10 → g.F 4 9 10 → False:=p21 g l24 l49 l9a

private theorem qeG: g.F 0 6 7 → g.F 6 7 9 → g.F 7 9 10 → g.F 9 10 14 → False:=cap g l06 l67 l79 l9a lae

private theorem qeH: g.F 2 6 7 → g.F 6 7 8 → g.F 7 8 9 → g.F 8 9 14 → False:=cap g l26 l67 l78 l89 l9e

private theorem qeI: g.T 3 4 5 → g.T 4 5 6 → g.T 5 6 7 → False:=cup g l34 l45 l56 l67

private theorem qeK: g.T 1 4 5 → g.T 4 5 10 → g.T 5 10 11 → False:=cup g l14 l45 l5a lab

private theorem qeL: g.T 4 6 12 → g.F 4 7 8 → g.F 7 8 10 → g.F 8 10 12 → False:=fan g l46 l6c l47 l78 l8a lac

private theorem qeN: g.F 2 4 6 → g.F 4 6 7 → g.F 6 7 8 → g.F 7 8 9 → False:=cap g l24 l46 l67 l78 l89

private theorem qeO: g.T 2 5 9 → g.T 5 9 10 → g.F 2 7 8 → g.F 7 8 10 → False:=fork g l25 l59 l9a l27 l78 l8a

private theorem qeP: g.F 0 2 4 → g.F 2 4 6 → g.F 4 6 9 → g.F 6 9 14 → False:=cap g l02 l24 l46 l69 l9e

private theorem qeQ: g.T 2 9 14 → g.F 2 5 8 → g.F 5 8 10 → g.F 8 10 14 → False:=fan g l29 l9e l25 l58 l8a lae

private theorem qeR: g.T 4 9 12 → g.F 4 5 7 → g.F 5 7 10 → g.F 7 10 12 → False:=fan g l49 l9c l45 l57 l7a lac

private theorem qeS: g.T 3 9 12 → g.F 3 6 8 → g.F 6 8 10 → g.F 8 10 12 → False:=fan g l39 l9c l36 l68 l8a lac

private theorem qeT: g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 14 → g.F 6 14 15 → False:=cap g l23 l34 l46 l6e lef

private theorem qeU: g.T 2 6 9 → g.T 6 9 10 → g.F 2 4 8 → g.F 4 8 10 → False:=fork g l26 l69 l9a l24 l48 l8a

private theorem qeV: g.F 4 7 8 → g.T 4 8 9 → g.F 7 8 9 → False:=p21 g l47 l78 l89

private theorem qeX: g.T 2 5 8 → g.T 5 8 11 → g.F 2 4 7 → g.F 4 7 11 → False:=fork g l25 l58 l8b l24 l47 l7b

private theorem qeY: g.T 4 5 6 → g.T 5 6 8 → g.T 6 8 10 → False:=cup g l45 l56 l68 l8a

private theorem qeZ: g.T 4 8 10 → g.T 8 10 12 → g.T 10 12 13 → False:=cup g l48 l8a lac lcd

private theorem qfa: g.T 1 2 4 → g.T 2 4 5 → g.T 4 5 8 → False:=cup g l12 l24 l45 l58

private theorem qfb: g.T 1 2 6 → g.T 2 6 8 → g.F 1 4 5 → g.F 4 5 8 → False:=fork g l12 l26 l68 l14 l45 l58

private theorem qfc: g.F 5 6 10 → g.F 6 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=cap g l56 l6a lac lcd lde

private theorem qfd: g.F 2 4 9 → g.T 2 9 12 → g.F 4 9 12 → False:=p21 g l24 l49 l9c

private theorem qfe: g.T 2 5 6 → g.F 2 6 7 → g.T 5 6 7 → False:=p20 g l25 l56 l67

private theorem qff: g.F 3 4 5 → g.T 3 4 6 → g.F 4 5 6 → False:=p11 g l34 l45 l56

private theorem qfg: g.T 4 5 14 → g.F 4 7 8 → g.F 7 8 9 → g.F 8 9 14 → False:=fan g l45 l5e l47 l78 l89 l9e

private theorem qfh: g.T 4 5 8 → g.T 5 8 12 → g.T 8 12 13 → False:=cup g l45 l58 l8c lcd

private theorem qfi: g.T 4 5 6 → g.F 4 5 7 → g.T 5 6 7 → False:=p10 g l45 l56 l67

private theorem qfk: g.T 1 5 7 → g.T 5 7 8 → g.T 7 8 11 → False:=cup g l15 l57 l78 l8b

private theorem qfl: g.F 1 2 5 → g.F 2 5 9 → g.F 5 9 12 → g.F 9 12 14 → False:=cap g l12 l25 l59 l9c lce

private theorem qfm: g.T 5 7 11 → g.F 5 8 11 → g.T 7 8 11 → False:=p30 g l57 l78 l8b

private theorem qfn: g.T 5 6 11 → g.T 6 11 12 → g.T 11 12 13 → False:=cup g l56 l6b lbc lcd

private theorem qfo: g.T 4 5 9 → g.T 5 9 12 → g.F 4 7 11 → g.F 7 11 12 → False:=fork g l45 l59 l9c l47 l7b lbc

private theorem qfp: g.T 2 9 10 → g.F 2 3 4 → g.F 3 4 7 → g.F 4 7 10 → False:=fan g l29 l9a l23 l34 l47 l7a

private theorem qfq: g.F 6 7 9 → g.F 7 9 12 → g.F 9 12 13 → g.F 12 13 14 → False:=cap g l67 l79 l9c lcd lde

private theorem qfs: g.F 2 5 6 → g.T 2 5 8 → g.F 5 6 8 → False:=p11 g l25 l56 l68

private theorem qfu: g.T 3 4 8 → g.T 4 8 12 → g.T 8 12 13 → False:=cup g l34 l48 l8c lcd

private theorem qfv: g.T 2 5 10 → g.T 5 10 12 → g.F 2 7 11 → g.F 7 11 12 → False:=fork g l25 l5a lac l27 l7b lbc

private theorem qfw: g.F 6 9 14 → g.T 6 14 15 → g.F 9 14 15 → False:=p21 g l69 l9e lef

private theorem qfx: g.T 4 9 10 → g.F 4 5 7 → g.F 5 7 8 → g.F 7 8 10 → False:=fan g l49 l9a l45 l57 l78 l8a

private theorem qfy: g.F 2 4 5 → g.T 2 5 6 → g.F 4 5 6 → False:=p21 g l24 l45 l56

private theorem qfz: g.T 2 5 8 → g.T 5 8 10 → g.T 8 10 11 → False:=cup g l25 l58 l8a lab

private theorem qfA: g.T 5 6 14 → g.F 5 7 8 → g.F 7 8 10 → g.F 8 10 14 → False:=fan g l56 l6e l57 l78 l8a lae

private theorem qfB: g.T 5 6 14 → g.F 5 9 12 → g.F 9 12 13 → g.F 12 13 14 → False:=fan g l56 l6e l59 l9c lcd lde

private theorem qfC: g.T 7 10 12 → g.T 10 12 13 → g.T 12 13 15 → False:=cup g l7a lac lcd ldf

private theorem qfD: g.T 4 5 11 → g.T 5 11 12 → g.T 11 12 13 → False:=cup g l45 l5b lbc lcd

private theorem qfE: g.T 4 6 7 → g.F 4 7 11 → g.T 6 7 11 → False:=p20 g l46 l67 l7b

private theorem qfF: g.T 1 4 7 → g.T 4 7 11 → g.T 7 11 13 → False:=cup g l14 l47 l7b lbd

private theorem qfH: g.T 3 9 10 → g.T 9 10 11 → g.F 3 4 5 → g.F 4 5 11 → False:=fork g l39 l9a lab l34 l45 l5b

private theorem qfI: g.T 3 4 7 → g.T 4 7 11 → g.T 7 11 13 → False:=cup g l34 l47 l7b lbd

private theorem qfJ: g.T 1 2 5 → g.T 2 5 11 → g.T 5 11 13 → False:=cup g l12 l25 l5b lbd

private theorem qfK: g.T 0 1 5 → g.T 1 5 7 → g.T 5 7 11 → False:=cup g l01 l15 l57 l7b

private theorem qfL: g.T 4 7 10 → g.T 7 10 12 → g.F 4 5 8 → g.F 5 8 12 → False:=fork g l47 l7a lac l45 l58 l8c

private theorem qfM: g.T 9 12 14 → g.F 9 10 11 → g.F 10 11 13 → g.F 11 13 14 → False:=fan g l9c lce l9a lab lbd lde

private theorem qfN: g.T 3 8 10 → g.T 8 10 11 → g.F 3 4 7 → g.F 4 7 11 → False:=fork g l38 l8a lab l34 l47 l7b

private theorem qfP: g.F 0 2 6 → g.F 2 6 9 → g.F 6 9 14 → g.F 9 14 15 → False:=cap g l02 l26 l69 l9e lef

private theorem qfR: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 9 → g.F 5 9 14 → False:=cap g l23 l34 l45 l59 l9e

private theorem qfS: g.T 2 6 8 → g.T 6 8 11 → g.F 2 4 7 → g.F 4 7 11 → False:=fork g l26 l68 l8b l24 l47 l7b

private theorem qfT: g.F 6 7 11 → g.T 6 11 12 → g.F 7 11 12 → False:=p21 g l67 l7b lbc

private theorem qfU: g.T 3 4 5 → g.T 4 5 8 → g.T 5 8 11 → False:=cup g l34 l45 l58 l8b

private theorem qfX: g.T 0 1 2 → g.T 1 2 4 → g.T 2 4 7 → False:=cup g l01 l12 l24 l47

private theorem qfY: g.T 6 9 12 → g.F 6 7 8 → g.F 7 8 10 → g.F 8 10 12 → False:=fan g l69 l9c l67 l78 l8a lac

private theorem qfZ: g.T 2 9 12 → g.F 2 4 7 → g.F 4 7 10 → g.F 7 10 12 → False:=fan g l29 l9c l24 l47 l7a lac

private theorem qga: g.T 5 7 8 → g.F 5 7 11 → g.T 7 8 11 → False:=p10 g l57 l78 l8b

private theorem qgc: g.F 0 2 6 → g.F 2 6 9 → g.F 6 9 12 → g.F 9 12 14 → False:=cap g l02 l26 l69 l9c lce

private theorem qgd: g.T 7 9 14 → g.T 9 14 15 → g.F 7 12 13 → g.F 12 13 15 → False:=fork g l79 l9e lef l7c lcd ldf

private theorem qge: g.F 2 3 6 → g.F 3 6 9 → g.F 6 9 12 → g.F 9 12 14 → False:=cap g l23 l36 l69 l9c lce

private theorem qgf: g.T 2 9 10 → g.T 9 10 12 → g.F 2 4 6 → g.F 4 6 12 → False:=fork g l29 l9a lac l24 l46 l6c

private theorem qgg: g.T 2 5 14 → g.F 2 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=fan g l25 l5e l26 l69 l9a lae

private theorem qgh: g.F 4 6 7 → g.F 6 7 8 → g.F 7 8 10 → g.F 8 10 12 → False:=cap g l46 l67 l78 l8a lac

private theorem qgj: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 14 → g.F 6 14 15 → False:=cap g l24 l45 l56 l6e lef

private theorem qgk: g.T 5 7 10 → g.T 7 10 11 → g.T 10 11 12 → False:=cup g l57 l7a lab lbc

private theorem qgl: g.T 0 1 3 → g.T 1 3 7 → g.T 3 7 11 → False:=cup g l01 l13 l37 l7b

private theorem qgn: g.T 4 7 10 → g.T 7 10 11 → g.T 10 11 15 → False:=cup g l47 l7a lab lbf

private theorem qgq: g.T 3 5 9 → g.T 5 9 12 → g.F 3 4 11 → g.F 4 11 12 → False:=fork g l35 l59 l9c l34 l4b lbc

private theorem qgr: g.T 0 1 4 → g.T 1 4 7 → g.T 4 7 11 → False:=cup g l01 l14 l47 l7b

private theorem qgs: g.F 6 9 10 → g.T 6 9 14 → g.F 9 10 14 → False:=p11 g l69 l9a lae

private theorem qgt: g.T 4 5 10 → g.T 5 10 12 → g.T 10 12 13 → False:=cup g l45 l5a lac lcd

private theorem qgx: g.T 2 6 9 → g.T 6 9 10 → g.F 2 7 8 → g.F 7 8 10 → False:=fork g l26 l69 l9a l27 l78 l8a

private theorem qgy: g.F 0 2 5 → g.F 2 5 6 → g.F 5 6 9 → g.F 6 9 14 → False:=cap g l02 l25 l56 l69 l9e

private theorem qgz: g.F 6 7 11 → g.F 7 11 12 → g.F 11 12 13 → g.F 12 13 14 → False:=cap g l67 l7b lbc lcd lde

private theorem qgA: g.T 2 6 9 → g.F 2 5 7 → g.F 5 7 8 → g.F 7 8 9 → False:=fan g l26 l69 l25 l57 l78 l89

private theorem qgB: g.T 5 11 12 → g.T 11 12 14 → g.T 12 14 15 → False:=cup g l5b lbc lce lef

private theorem qgD: g.T 4 6 8 → g.T 6 8 10 → g.T 8 10 11 → False:=cup g l46 l68 l8a lab

private theorem qgE: g.T 2 6 14 → g.F 2 4 8 → g.F 4 8 12 → g.F 8 12 14 → False:=fan g l26 l6e l24 l48 l8c lce

private theorem qgG: g.T 0 1 2 → g.T 1 2 7 → g.F 0 3 4 → g.F 3 4 7 → False:=fork g l01 l12 l27 l03 l34 l47

private theorem qgH: g.T 5 11 12 → g.T 11 12 13 → g.T 12 13 15 → False:=cup g l5b lbc lcd ldf

private theorem qgI: g.T 7 8 12 → g.T 8 12 14 → g.T 12 14 15 → False:=cup g l78 l8c lce lef

private theorem qgJ: g.T 2 5 7 → g.T 5 7 8 → g.T 7 8 11 → False:=cup g l25 l57 l78 l8b

private theorem qgK: g.T 4 6 9 → g.T 6 9 10 → g.F 4 5 8 → g.F 5 8 10 → False:=fork g l46 l69 l9a l45 l58 l8a

private theorem qgN: g.T 2 9 12 → g.F 2 4 6 → g.F 4 6 10 → g.F 6 10 12 → False:=fan g l29 l9c l24 l46 l6a lac

private theorem qgO: g.T 3 9 10 → g.F 3 4 5 → g.F 4 5 8 → g.F 5 8 10 → False:=fan g l39 l9a l34 l45 l58 l8a

private theorem qgR: g.T 5 6 9 → g.T 6 9 13 → g.F 5 8 12 → g.F 8 12 13 → False:=fork g l56 l69 l9d l58 l8c lcd

private theorem qgT: g.T 5 14 15 → g.F 5 10 12 → g.F 10 12 13 → g.F 12 13 15 → False:=fan g l5e lef l5a lac lcd ldf

private theorem qgU: g.F 3 6 9 → g.T 3 9 10 → g.F 6 9 10 → False:=p21 g l36 l69 l9a

private theorem qgV: g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 10 → g.F 6 10 14 → False:=cap g l23 l34 l46 l6a lae

private theorem qgW: g.T 2 6 12 → g.F 2 5 8 → g.F 5 8 10 → g.F 8 10 12 → False:=fan g l26 l6c l25 l58 l8a lac

private theorem qgX: g.F 5 6 9 → g.T 5 9 14 → g.F 6 9 14 → False:=p21 g l56 l69 l9e

private theorem qgZ: g.T 1 2 3 → g.T 2 3 6 → g.F 1 4 5 → g.F 4 5 6 → False:=fork g l12 l23 l36 l14 l45 l56

private theorem qha: g.F 1 2 4 → False:=fun e => by change g.h 1 2 4 = false at e; rw [g.a14] at e; contradiction
private theorem u8: g.T 1 2 4:=u (qha g)

private theorem qhb: g.T 2 9 12 → g.F 2 5 6 → g.F 5 6 11 → g.F 6 11 12 → False:=fan g l29 l9c l25 l56 l6b lbc

private theorem qhc: g.F 0 1 2 → g.F 1 2 9 → g.F 2 9 10 → g.F 9 10 14 → False:=cap g l01 l12 l29 l9a lae

private theorem qhd: g.T 1 3 4 → g.T 3 4 6 → g.T 4 6 7 → False:=cup g l13 l34 l46 l67

private theorem qhe: g.F 2 4 5 → g.F 4 5 9 → g.F 5 9 12 → g.F 9 12 14 → False:=cap g l24 l45 l59 l9c lce

private theorem qhh: g.T 6 9 15 → g.F 6 8 12 → g.F 8 12 14 → g.F 12 14 15 → False:=fan g l69 l9f l68 l8c lce lef

private theorem qhj: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 10 → g.F 5 10 14 → False:=cap g l01 l12 l25 l5a lae

private theorem qhk: g.T 6 14 15 → g.F 6 10 12 → g.F 10 12 13 → g.F 12 13 15 → False:=fan g l6e lef l6a lac lcd ldf

private theorem qhl: g.T 2 5 8 → g.T 5 8 12 → g.F 2 4 11 → g.F 4 11 12 → False:=fork g l25 l58 l8c l24 l4b lbc

private theorem qhm: g.T 3 4 5 → g.F 3 4 7 → g.T 4 5 7 → False:=p10 g l34 l45 l57

private theorem qhn: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 6 → g.F 5 6 14 → False:=cap g l01 l12 l25 l56 l6e

private theorem qhq: g.T 2 4 9 → g.F 2 6 7 → g.F 6 7 8 → g.F 7 8 9 → False:=fan g l24 l49 l26 l67 l78 l89

private theorem qhr: g.T 1 7 8 → g.F 1 7 11 → g.T 7 8 11 → False:=p10 g l17 l78 l8b

private theorem qhs: g.T 3 7 8 → g.T 7 8 10 → g.T 8 10 11 → False:=cup g l37 l78 l8a lab

private theorem qht: g.T 5 6 7 → g.F 5 7 11 → g.T 6 7 11 → False:=p20 g l56 l67 l7b

private theorem qhu: g.F 4 5 7 → g.F 5 7 8 → g.F 7 8 9 → g.F 8 9 12 → False:=cap g l45 l57 l78 l89 l9c

private theorem qhw: g.T 2 9 10 → g.T 9 10 11 → g.F 2 4 5 → g.F 4 5 11 → False:=fork g l29 l9a lab l24 l45 l5b

private theorem qhx: g.F 6 9 10 → g.T 6 9 11 → g.F 9 10 11 → False:=p11 g l69 l9a lab

private theorem qhy: g.T 0 9 10 → g.F 0 5 6 → g.F 5 6 8 → g.F 6 8 10 → False:=fan g l09 l9a l05 l56 l68 l8a

private theorem qhz: g.T 0 9 10 → g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 10 → False:=fan g l09 l9a l01 l12 l25 l5a

private theorem qhC: g.T 8 9 10 → g.T 9 10 12 → g.T 10 12 13 → False:=cup g l89 l9a lac lcd

private theorem qhE: g.T 4 9 14 → g.F 4 6 8 → g.F 6 8 10 → g.F 8 10 14 → False:=fan g l49 l9e l46 l68 l8a lae

private theorem qhF: g.T 1 2 6 → g.T 2 6 8 → g.F 1 3 4 → g.F 3 4 8 → False:=fork g l12 l26 l68 l13 l34 l48

private theorem qhG: g.T 0 9 10 → g.F 0 2 4 → g.F 2 4 8 → g.F 4 8 10 → False:=fan g l09 l9a l02 l24 l48 l8a

private theorem qhH: g.F 5 6 8 → g.T 5 6 9 → g.F 6 8 9 → False:=p11 g l56 l68 l89

private theorem qhK: g.T 5 6 7 → g.T 6 7 10 → g.T 7 10 11 → False:=cup g l56 l67 l7a lab

private theorem qhM: g.F 0 6 9 → g.F 6 9 10 → g.F 9 10 14 → g.F 10 14 15 → False:=cap g l06 l69 l9a lae lef

private theorem qhP: g.F 6 9 12 → g.T 6 9 14 → g.F 9 12 14 → False:=p11 g l69 l9c lce

private theorem qhR: g.T 4 8 9 → g.T 8 9 12 → g.T 9 12 13 → False:=cup g l48 l89 l9c lcd

private theorem qhS: g.T 3 4 9 → g.F 3 6 7 → g.F 6 7 8 → g.F 7 8 9 → False:=fan g l34 l49 l36 l67 l78 l89

private theorem qhU: g.T 4 5 10 → g.T 5 10 11 → g.T 10 11 15 → False:=cup g l45 l5a lab lbf

private theorem qhV: g.T 6 8 11 → g.F 6 10 11 → g.T 8 10 11 → False:=p30 g l68 l8a lab

private theorem qhX: g.T 1 2 3 → g.T 2 3 9 → g.F 1 7 8 → g.F 7 8 9 → False:=fork g l12 l23 l39 l17 l78 l89

private theorem qhY: g.T 3 4 7 → g.T 4 7 10 → g.T 7 10 11 → False:=cup g l34 l47 l7a lab

private theorem qib: g.T 1 2 3 → g.T 2 3 4 → g.T 3 4 8 → False:=cup g l12 l23 l34 l48

private theorem qid: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 9 → g.F 5 9 15 → False:=cap g l01 l12 l25 l59 l9f

private theorem qie: g.T 7 10 14 → g.T 10 14 15 → g.F 7 12 13 → g.F 12 13 15 → False:=fork g l7a lae lef l7c lcd ldf

private theorem qif: g.T 3 9 12 → g.F 3 5 8 → g.F 5 8 10 → g.F 8 10 12 → False:=fan g l39 l9c l35 l58 l8a lac

private theorem qih: g.T 6 9 15 → g.F 6 8 10 → g.F 8 10 14 → g.F 10 14 15 → False:=fan g l69 l9f l68 l8a lae lef

private theorem qii: g.T 6 9 14 → g.F 6 7 11 → g.F 7 11 13 → g.F 11 13 14 → False:=fan g l69 l9e l67 l7b lbd lde

private theorem qij: g.T 4 9 12 → g.F 4 6 8 → g.F 6 8 10 → g.F 8 10 12 → False:=fan g l49 l9c l46 l68 l8a lac

private theorem qik: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 12 → g.F 5 12 14 → False:=cap g l23 l34 l45 l5c lce

private theorem qil: g.T 1 2 9 → g.F 1 3 4 → g.F 3 4 5 → g.F 4 5 9 → False:=fan g l12 l29 l13 l34 l45 l59

private theorem qim: g.T 0 3 4 → g.T 3 4 5 → g.T 4 5 7 → False:=cup g l03 l34 l45 l57

private theorem qio: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 8 → g.F 6 8 9 → False:=cap g l24 l45 l56 l68 l89

private theorem qip: g.T 3 4 6 → g.T 4 6 12 → g.F 3 7 11 → g.F 7 11 12 → False:=fork g l34 l46 l6c l37 l7b lbc

private theorem qir: g.T 1 4 5 → g.T 4 5 11 → g.T 5 11 13 → False:=cup g l14 l45 l5b lbd

private theorem qis: g.T 3 4 7 → g.T 4 7 8 → g.T 7 8 11 → False:=cup g l34 l47 l78 l8b

private theorem qit: g.T 2 9 12 → g.F 2 5 8 → g.F 5 8 10 → g.F 8 10 12 → False:=fan g l29 l9c l25 l58 l8a lac

private theorem qiu: g.T 4 6 9 → g.F 4 5 7 → g.F 5 7 8 → g.F 7 8 9 → False:=fan g l46 l69 l45 l57 l78 l89

private theorem qiv: g.T 0 1 4 → g.T 1 4 5 → g.T 4 5 7 → False:=cup g l01 l14 l45 l57

private theorem qiw: g.T 8 9 10 → g.T 9 10 13 → g.F 8 11 12 → g.F 11 12 13 → False:=fork g l89 l9a lad l8b lbc lcd

private theorem qix: g.T 2 6 8 → g.T 6 8 11 → g.F 2 5 7 → g.F 5 7 11 → False:=fork g l26 l68 l8b l25 l57 l7b

private theorem qiz: g.T 3 4 6 → g.T 4 6 8 → g.T 6 8 10 → False:=cup g l34 l46 l68 l8a

private theorem qiB: g.T 3 5 9 → g.T 5 9 10 → g.T 9 10 11 → False:=cup g l35 l59 l9a lab

private theorem qiD: g.T 5 6 8 → g.T 6 8 12 → g.T 8 12 13 → False:=cup g l56 l68 l8c lcd

private theorem qiF: g.T 0 2 9 → g.F 0 1 3 → g.F 1 3 5 → g.F 3 5 9 → False:=fan g l02 l29 l01 l13 l35 l59

private theorem qiG: g.T 3 5 8 → g.T 5 8 12 → g.T 8 12 13 → False:=cup g l35 l58 l8c lcd

private theorem qiH: g.T 10 12 13 → g.F 10 13 15 → g.T 12 13 15 → False:=p20 g lac lcd ldf

private theorem qiI: g.T 5 7 10 → g.T 7 10 12 → g.T 10 12 13 → False:=cup g l57 l7a lac lcd

private theorem qiJ: g.T 5 8 9 → g.T 8 9 12 → g.T 9 12 13 → False:=cup g l58 l89 l9c lcd

private theorem qiK: g.T 5 9 14 → g.F 5 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=fan g l59 l9e l5a lac lcd lde

private theorem qiL: g.T 6 14 15 → g.F 6 7 9 → g.F 7 9 10 → g.F 9 10 15 → False:=fan g l6e lef l67 l79 l9a laf

private theorem qiN: g.T 6 12 14 → g.T 12 14 15 → g.F 6 11 13 → g.F 11 13 15 → False:=fork g l6c lce lef l6b lbd ldf

private theorem qiP: g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 9 → g.F 6 9 12 → False:=cap g l23 l34 l46 l69 l9c

private theorem qiQ: g.T 8 9 12 → g.T 9 12 13 → g.T 12 13 15 → False:=cup g l89 l9c lcd ldf

private theorem qiR: g.F 2 3 4 → g.F 3 4 7 → g.F 4 7 8 → g.F 7 8 9 → False:=cap g l23 l34 l47 l78 l89

private theorem qiS: g.T 0 1 4 → g.T 1 4 5 → g.T 4 5 11 → False:=cup g l01 l14 l45 l5b

private theorem qiT: g.F 2 3 6 → g.F 3 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=cap g l23 l36 l69 l9a lae

private theorem qiU: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 10 → g.F 6 10 14 → False:=cap g l24 l45 l56 l6a lae

private theorem qiW: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 9 → g.F 6 9 15 → False:=cap g l24 l45 l56 l69 l9f

private theorem qiX: g.T 1 2 7 → g.T 2 7 8 → g.T 7 8 11 → False:=cup g l12 l27 l78 l8b

private theorem qjb: g.T 4 6 9 → g.T 6 9 12 → g.F 4 10 11 → g.F 10 11 12 → False:=fork g l46 l69 l9c l4a lab lbc

private theorem qjc: g.T 2 5 8 → g.T 5 8 11 → g.F 2 3 4 → g.F 3 4 11 → False:=fork g l25 l58 l8b l23 l34 l4b

private theorem qjd: g.T 3 6 9 → g.T 6 9 12 → g.F 3 4 11 → g.F 4 11 12 → False:=fork g l36 l69 l9c l34 l4b lbc

private theorem qje: g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 9 → g.F 6 9 12 → False:=cap g l24 l45 l56 l69 l9c

private theorem qjf: g.T 6 9 15 → g.F 6 10 12 → g.F 10 12 14 → g.F 12 14 15 → False:=fan g l69 l9f l6a lac lce lef

private theorem qjh: g.T 5 6 7 → g.F 5 6 11 → g.T 5 7 11 → False:=p00 g l56 l67 l7b

private theorem qjj: g.T 2 9 12 → g.F 2 6 8 → g.F 6 8 10 → g.F 8 10 12 → False:=fan g l29 l9c l26 l68 l8a lac

private theorem qjk: g.T 3 4 5 → g.T 4 5 10 → g.T 5 10 11 → False:=cup g l34 l45 l5a lab

private theorem qjl: g.T 1 2 6 → g.T 2 6 10 → g.T 6 10 11 → False:=cup g l12 l26 l6a lab

private theorem qjm: g.T 5 12 14 → g.F 5 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=fan g l5c lce l56 l69 l9a lae

private theorem qjn: g.T 1 3 4 → g.T 3 4 8 → g.T 4 8 11 → False:=cup g l13 l34 l48 l8b

private theorem qjo: g.T 3 5 8 → g.T 5 8 11 → g.F 3 4 7 → g.F 4 7 11 → False:=fork g l35 l58 l8b l34 l47 l7b

private theorem qjr: g.T 7 8 10 → g.T 8 10 12 → g.T 10 12 13 → False:=cup g l78 l8a lac lcd

private theorem qjs: g.T 1 3 4 → g.T 3 4 5 → g.T 4 5 7 → False:=cup g l13 l34 l45 l57

private theorem qju: g.T 3 4 10 → g.T 4 10 11 → g.T 10 11 12 → False:=cup g l34 l4a lab lbc

private theorem qjv: g.F 2 3 6 → g.T 2 6 9 → g.F 3 6 9 → False:=p21 g l23 l36 l69

private theorem qjx: g.T 4 7 9 → g.T 7 9 10 → g.T 9 10 11 → False:=cup g l47 l79 l9a lab

private theorem qjy: g.F 1 2 5 → g.T 1 2 6 → g.F 2 5 6 → False:=p11 g l12 l25 l56

private theorem qjB: g.T 4 7 8 → g.T 7 8 12 → g.T 8 12 13 → False:=cup g l47 l78 l8c lcd

private theorem qjC: g.T 3 8 10 → g.T 8 10 11 → g.F 3 5 7 → g.F 5 7 11 → False:=fork g l38 l8a lab l35 l57 l7b

private theorem qjE: g.T 2 6 10 → g.T 6 10 12 → g.F 2 4 8 → g.F 4 8 12 → False:=fork g l26 l6a lac l24 l48 l8c

private theorem qjG: g.F 2 5 9 → g.F 5 9 12 → g.F 9 12 13 → g.F 12 13 14 → False:=cap g l25 l59 l9c lcd lde

private theorem qjH: g.T 3 10 12 → g.F 3 6 7 → g.F 6 7 8 → g.F 7 8 12 → False:=fan g l3a lac l36 l67 l78 l8c

private theorem qjK: g.T 1 2 5 → g.T 2 5 8 → g.F 1 3 4 → g.F 3 4 8 → False:=fork g l12 l25 l58 l13 l34 l48

private theorem qjL: g.T 5 9 12 → g.F 5 6 8 → g.F 6 8 10 → g.F 8 10 12 → False:=fan g l59 l9c l56 l68 l8a lac

private theorem qjM: g.T 5 6 7 → g.T 6 7 11 → g.T 7 11 13 → False:=cup g l56 l67 l7b lbd

private theorem qjN: g.F 6 7 10 → g.F 7 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=cap g l67 l7a lac lcd lde

private theorem qjP: g.F 1 2 6 → g.F 2 6 9 → g.F 6 9 12 → g.F 9 12 14 → False:=cap g l12 l26 l69 l9c lce

private theorem qjQ: g.T 5 6 9 → g.T 6 9 12 → g.F 5 7 11 → g.F 7 11 12 → False:=fork g l56 l69 l9c l57 l7b lbc

private theorem qjR: g.T 2 9 10 → g.T 9 10 12 → g.F 2 4 11 → g.F 4 11 12 → False:=fork g l29 l9a lac l24 l4b lbc

private theorem qjS: g.T 1 9 10 → g.F 1 2 6 → g.F 2 6 8 → g.F 6 8 10 → False:=fan g l19 l9a l12 l26 l68 l8a

private theorem qjT: g.T 2 6 10 → g.T 6 10 12 → g.F 2 4 11 → g.F 4 11 12 → False:=fork g l26 l6a lac l24 l4b lbc

private theorem qjU: g.T 3 4 6 → g.F 3 4 8 → g.T 4 6 8 → False:=p10 g l34 l46 l68

private theorem qjW: g.T 3 6 9 → g.F 3 4 7 → g.F 4 7 8 → g.F 7 8 9 → False:=fan g l36 l69 l34 l47 l78 l89

private theorem qjX: g.F 9 10 14 → g.T 9 14 15 → g.F 10 14 15 → False:=p21 g l9a lae lef

private theorem qjZ: g.T 4 6 9 → g.T 6 9 12 → g.F 4 8 11 → g.F 8 11 12 → False:=fork g l46 l69 l9c l48 l8b lbc

private theorem qkb: g.T 3 6 9 → g.T 6 9 11 → g.F 3 4 7 → g.F 4 7 11 → False:=fork g l36 l69 l9b l34 l47 l7b

private theorem qkc: g.T 1 2 6 → g.T 2 6 7 → g.T 6 7 10 → False:=cup g l12 l26 l67 l7a

private theorem qke: g.T 1 3 6 → g.T 3 6 7 → g.T 6 7 11 → False:=cup g l13 l36 l67 l7b

private theorem qkf: g.T 1 2 6 → g.T 2 6 9 → g.T 6 9 11 → False:=cup g l12 l26 l69 l9b

private theorem qkg: g.F 9 12 14 → g.T 9 14 15 → g.F 12 14 15 → False:=p21 g l9c lce lef

private theorem qkh: g.F 3 4 6 → g.F 4 6 7 → g.F 6 7 8 → g.F 7 8 9 → False:=cap g l34 l46 l67 l78 l89

private theorem qki: g.T 1 2 3 → g.T 2 3 6 → g.T 3 6 7 → False:=cup g l12 l23 l36 l67

private theorem qkj: g.F 5 6 14 → g.T 5 12 14 → g.F 6 12 14 → False:=p31 g l56 l6c lce

private theorem qkk: g.T 6 9 11 → g.F 6 10 11 → g.T 9 10 11 → False:=p30 g l69 l9a lab

private theorem qkl: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 14 → g.F 5 14 15 → False:=cap g l01 l12 l25 l5e lef

private theorem qkm: g.F 2 6 9 → g.F 6 9 12 → g.F 9 12 13 → g.F 12 13 14 → False:=cap g l26 l69 l9c lcd lde

private theorem qko: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 6 → g.F 5 6 12 → False:=cap g l23 l34 l45 l56 l6c

private theorem qkp: g.T 3 4 6 → g.F 3 4 7 → g.T 4 6 7 → False:=p10 g l34 l46 l67

private theorem qkq: g.T 5 7 11 → g.T 7 11 12 → g.T 11 12 13 → False:=cup g l57 l7b lbc lcd

private theorem qkr: g.T 1 2 3 → g.F 1 2 6 → g.T 2 3 6 → False:=p10 g l12 l23 l36

private theorem qks: g.T 4 5 7 → g.T 5 7 11 → g.T 7 11 13 → False:=cup g l45 l57 l7b lbd

private theorem qkt: g.T 3 4 7 → g.F 3 7 11 → g.T 4 7 11 → False:=p20 g l34 l47 l7b

private theorem qku: g.F 9 10 14 → g.T 9 12 14 → g.F 10 12 14 → False:=p31 g l9a lac lce

private theorem qkv: g.T 1 2 3 → g.T 2 3 4 → g.T 3 4 5 → False:=cup g l12 l23 l34 l45

private theorem qkw: g.F 3 4 5 → g.F 4 5 7 → g.F 5 7 8 → g.F 7 8 9 → False:=cap g l34 l45 l57 l78 l89

private theorem qkx: g.F 2 3 9 → g.T 2 9 10 → g.F 3 9 10 → False:=p21 g l23 l39 l9a

private theorem qkA: g.T 5 7 11 → g.F 5 10 11 → g.T 7 10 11 → False:=p30 g l57 l7a lab

private theorem qkC: g.T 1 2 3 → g.T 2 3 6 → g.T 3 6 8 → False:=cup g l12 l23 l36 l68

private theorem qkD: g.F 5 7 8 → g.T 5 7 9 → g.F 7 8 9 → False:=p11 g l57 l78 l89

private theorem qkE: g.T 5 7 8 → g.F 5 7 10 → g.T 5 8 10 → False:=p00 g l57 l78 l8a

private theorem qkG: g.F 2 3 4 → g.T 2 3 7 → g.F 2 4 7 → False:=p01 g l23 l34 l47

private theorem qkH: g.F 2 3 5 → g.F 3 5 9 → g.F 5 9 10 → g.F 9 10 14 → False:=cap g l23 l35 l59 l9a lae

private theorem qkI: g.T 2 6 8 → g.T 6 8 10 → g.T 8 10 11 → False:=cup g l26 l68 l8a lab

private theorem qkJ: g.T 3 5 6 → g.T 5 6 12 → g.F 3 4 11 → g.F 4 11 12 → False:=fork g l35 l56 l6c l34 l4b lbc

private theorem qkK: g.F 2 4 6 → g.F 4 6 8 → g.F 6 8 10 → g.F 8 10 14 → False:=cap g l24 l46 l68 l8a lae

private theorem qkP: g.F 0 1 2 → g.F 1 2 6 → g.F 2 6 10 → g.F 6 10 14 → False:=cap g l01 l12 l26 l6a lae

private theorem qkQ: g.T 5 9 14 → g.F 5 8 10 → g.F 8 10 12 → g.F 10 12 14 → False:=fan g l59 l9e l58 l8a lac lce

private theorem qkS: g.T 6 12 13 → g.T 12 13 15 → g.F 6 8 11 → g.F 8 11 15 → False:=fork g l6c lcd ldf l68 l8b lbf

private theorem qkT: g.T 2 9 10 → g.F 2 3 6 → g.F 3 6 8 → g.F 6 8 10 → False:=fan g l29 l9a l23 l36 l68 l8a

private theorem qkU: g.T 1 3 5 → g.T 3 5 7 → g.T 5 7 11 → False:=cup g l13 l35 l57 l7b

private theorem qkV: g.T 2 6 9 → g.F 2 4 5 → g.F 4 5 7 → g.F 5 7 9 → False:=fan g l26 l69 l24 l45 l57 l79

private theorem qkW: g.T 0 9 10 → g.F 0 1 2 → g.F 1 2 6 → g.F 2 6 10 → False:=fan g l09 l9a l01 l12 l26 l6a

private theorem qkX: g.T 0 1 2 → g.T 1 2 8 → g.F 0 3 4 → g.F 3 4 8 → False:=fork g l01 l12 l28 l03 l34 l48

private theorem qkY: g.T 2 8 10 → g.T 8 10 11 → g.F 2 4 7 → g.F 4 7 11 → False:=fork g l28 l8a lab l24 l47 l7b

private theorem qkZ: g.F 2 4 6 → g.F 4 6 9 → g.F 6 9 12 → g.F 9 12 14 → False:=cap g l24 l46 l69 l9c lce

private theorem qla: g.T 4 9 10 → g.T 9 10 12 → g.F 4 7 11 → g.F 7 11 12 → False:=fork g l49 l9a lac l47 l7b lbc

private theorem qlb: g.T 4 5 6 → g.T 5 6 9 → g.T 6 9 11 → False:=cup g l45 l56 l69 l9b

private theorem qlc: g.T 8 9 10 → g.T 9 10 15 → g.F 8 12 13 → g.F 12 13 15 → False:=fork g l89 l9a laf l8c lcd ldf

private theorem qld: g.T 0 1 2 → g.T 1 2 5 → g.F 0 3 4 → g.F 3 4 5 → False:=fork g l01 l12 l25 l03 l34 l45

private theorem qlf: g.T 1 2 3 → g.T 2 3 7 → g.T 3 7 11 → False:=cup g l12 l23 l37 l7b

private theorem qlg: g.T 4 6 9 → g.T 6 9 10 → g.F 4 7 8 → g.F 7 8 10 → False:=fork g l46 l69 l9a l47 l78 l8a

private theorem qlh: g.F 2 3 4 → g.F 3 4 9 → g.F 4 9 14 → g.F 9 14 15 → False:=cap g l23 l34 l49 l9e lef

private theorem qli: g.T 2 5 10 → g.T 5 10 12 → g.F 2 4 6 → g.F 4 6 12 → False:=fork g l25 l5a lac l24 l46 l6c

private theorem qlj: g.F 2 3 6 → g.F 3 6 9 → g.F 6 9 14 → g.F 9 14 15 → False:=cap g l23 l36 l69 l9e lef

private theorem qll: g.T 2 5 9 → g.F 2 4 7 → g.F 4 7 8 → g.F 7 8 9 → False:=fan g l25 l59 l24 l47 l78 l89

private theorem qlm: g.T 1 4 5 → g.T 4 5 7 → g.T 5 7 11 → False:=cup g l14 l45 l57 l7b

private theorem qln: g.F 2 4 6 → g.T 2 4 9 → g.F 2 6 9 → False:=p01 g l24 l46 l69

private theorem qlr: g.T 0 2 9 → g.F 0 1 3 → g.F 1 3 6 → g.F 3 6 9 → False:=fan g l02 l29 l01 l13 l36 l69

private theorem qlu: g.T 2 6 14 → g.F 2 5 9 → g.F 5 9 10 → g.F 9 10 14 → False:=fan g l26 l6e l25 l59 l9a lae

private theorem qlv: g.T 9 14 15 → g.F 9 10 12 → g.F 10 12 13 → g.F 12 13 15 → False:=fan g l9e lef l9a lac lcd ldf

private theorem qlw: g.F 6 9 11 → False:=fun e => by change g.h 6 9 11 = false at e; rw [g.a6] at e; contradiction
private theorem u2: g.T 6 9 11:=u (qlw g)

private theorem qlx: g.T 4 5 9 → g.T 5 9 10 → g.F 4 7 8 → g.F 7 8 10 → False:=fork g l45 l59 l9a l47 l78 l8a

private theorem qly: g.T 3 4 9 → g.F 3 5 7 → g.F 5 7 8 → g.F 7 8 9 → False:=fan g l34 l49 l35 l57 l78 l89

private theorem qlz: g.T 0 1 2 → g.T 1 2 6 → g.F 0 3 4 → g.F 3 4 6 → False:=fork g l01 l12 l26 l03 l34 l46

private theorem qlB: g.T 8 10 14 → g.T 10 14 15 → g.F 8 12 13 → g.F 12 13 15 → False:=fork g l8a lae lef l8c lcd ldf

private theorem qlC: g.F 2 5 9 → g.F 5 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l25 l59 l9a lac lce

private theorem qlD: g.T 5 6 10 → g.T 6 10 12 → g.F 5 7 11 → g.F 7 11 12 → False:=fork g l56 l6a lac l57 l7b lbc

private theorem qlF: g.T 2 6 8 → g.T 6 8 10 → g.F 2 4 5 → g.F 4 5 10 → False:=fork g l26 l68 l8a l24 l45 l5a

private theorem qlG: g.T 5 6 8 → g.T 6 8 10 → g.T 8 10 11 → False:=cup g l56 l68 l8a lab

private theorem qlJ: g.T 1 2 9 → g.F 1 3 4 → g.F 3 4 6 → g.F 4 6 9 → False:=fan g l12 l29 l13 l34 l46 l69

private theorem qlK: g.F 0 1 2 → g.F 1 2 6 → g.F 2 6 9 → g.F 6 9 14 → False:=cap g l01 l12 l26 l69 l9e

private theorem qlL: g.T 4 6 14 → g.F 4 7 11 → g.F 7 11 13 → g.F 11 13 14 → False:=fan g l46 l6e l47 l7b lbd lde

private theorem qlP: g.T 2 9 14 → g.F 2 3 8 → g.F 3 8 10 → g.F 8 10 14 → False:=fan g l29 l9e l23 l38 l8a lae

private theorem qlQ: g.T 2 9 10 → g.F 2 5 6 → g.F 5 6 8 → g.F 6 8 10 → False:=fan g l29 l9a l25 l56 l68 l8a

private theorem qlR: g.F 1 2 5 → g.F 2 5 6 → g.F 5 6 9 → g.F 6 9 14 → False:=cap g l12 l25 l56 l69 l9e

private theorem qlS: g.T 3 9 10 → g.F 3 4 7 → g.F 4 7 8 → g.F 7 8 10 → False:=fan g l39 l9a l34 l47 l78 l8a

private theorem qlT: g.F 6 7 9 → g.F 7 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l67 l79 l9a lac lce

private theorem qlU: g.F 2 3 8 → g.F 3 8 10 → g.F 8 10 12 → g.F 10 12 14 → False:=cap g l23 l38 l8a lac lce

private theorem qlV: g.F 0 1 2 → g.F 1 2 9 → g.F 2 9 14 → g.F 9 14 15 → False:=cap g l01 l12 l29 l9e lef

private theorem qlW: g.T 6 14 15 → g.F 6 9 10 → g.F 9 10 12 → g.F 10 12 15 → False:=fan g l6e lef l69 l9a lac lcf

private theorem qlX: g.T 2 9 12 → g.F 2 4 6 → g.F 4 6 11 → g.F 6 11 12 → False:=fan g l29 l9c l24 l46 l6b lbc

private theorem qlY: g.T 2 9 10 → g.F 2 4 7 → g.F 4 7 8 → g.F 7 8 10 → False:=fan g l29 l9a l24 l47 l78 l8a

private theorem qlZ: g.F 10 12 14 → g.T 10 14 15 → g.F 12 14 15 → False:=p21 g lac lce lef

private theorem qme: g.F 2 3 5 → g.F 3 5 8 → g.F 5 8 10 → g.F 8 10 14 → False:=cap g l23 l35 l58 l8a lae

private theorem qmg: g.T 4 8 9 → g.T 8 9 10 → g.T 9 10 11 → False:=cup g l48 l89 l9a lab

private theorem qmh: g.T 2 6 14 → g.F 2 4 8 → g.F 4 8 10 → g.F 8 10 14 → False:=fan g l26 l6e l24 l48 l8a lae

private theorem qmj: g.T 4 6 9 → g.T 6 9 12 → g.F 4 8 10 → g.F 8 10 12 → False:=fork g l46 l69 l9c l48 l8a lac

private theorem qml: g.T 1 2 6 → g.F 1 2 7 → g.T 2 6 7 → False:=p10 g l12 l26 l67

private theorem qmo: g.T 4 5 8 → g.T 5 8 10 → g.T 8 10 11 → False:=cup g l45 l58 l8a lab

private theorem qmp: g.T 1 7 8 → g.T 7 8 10 → g.T 8 10 11 → False:=cup g l17 l78 l8a lab

private theorem qmq: g.T 3 6 8 → g.T 6 8 12 → g.T 8 12 13 → False:=cup g l36 l68 l8c lcd

private theorem qmt: g.T 3 4 5 → g.T 4 5 9 → g.T 5 9 11 → False:=cup g l34 l45 l59 l9b

private theorem qmu: g.T 6 14 15 → g.F 6 9 12 → g.F 9 12 13 → g.F 12 13 15 → False:=fan g l6e lef l69 l9c lcd ldf

private theorem qmz: g.T 2 6 9 → g.T 6 9 10 → g.F 2 4 5 → g.F 4 5 10 → False:=fork g l26 l69 l9a l24 l45 l5a

private theorem qmA: g.T 5 9 10 → g.T 9 10 12 → g.F 5 7 11 → g.F 7 11 12 → False:=fork g l59 l9a lac l57 l7b lbc

private theorem qmB: g.F 2 6 9 → g.F 6 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l26 l69 l9a lac lce

private theorem qmD: g.T 5 6 8 → g.F 5 8 11 → g.T 6 8 11 → False:=p20 g l56 l68 l8b

private theorem qmE: g.T 5 6 14 → g.F 5 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=fan g l56 l6e l5a lac lcd lde

private theorem qmF: g.T 0 2 4 → g.T 2 4 5 → g.F 0 1 3 → g.F 1 3 5 → False:=fork g l02 l24 l45 l01 l13 l35

private theorem qmH: g.T 1 2 6 → g.T 2 6 7 → g.F 1 4 5 → g.F 4 5 7 → False:=fork g l12 l26 l67 l14 l45 l57

private theorem qmK: g.T 2 5 6 → g.T 5 6 8 → g.F 2 3 7 → g.F 3 7 8 → False:=fork g l25 l56 l68 l23 l37 l78

private theorem qmL: g.T 4 6 8 → g.T 6 8 12 → g.F 4 7 11 → g.F 7 11 12 → False:=fork g l46 l68 l8c l47 l7b lbc

private theorem qmM: g.T 3 4 7 → g.F 3 5 7 → g.T 4 5 7 → False:=p30 g l34 l45 l57

private theorem qmQ: g.T 8 11 12 → False:=fun v0 => g.a10 v0
private theorem u15: g.F 8 11 12:=u (qmQ g)

private theorem qmR: g.T 5 14 15 → g.F 5 9 10 → g.F 9 10 13 → g.F 10 13 15 → False:=fan g l5e lef l59 l9a lad ldf

private theorem qmS: g.T 5 14 15 → g.F 5 6 9 → g.F 6 9 10 → g.F 9 10 15 → False:=fan g l5e lef l56 l69 l9a laf

private theorem qmV: g.T 5 6 14 → g.F 5 7 8 → g.F 7 8 9 → g.F 8 9 14 → False:=fan g l56 l6e l57 l78 l89 l9e

private theorem qmW: g.F 2 3 9 → g.T 2 9 12 → g.F 3 9 12 → False:=p21 g l23 l39 l9c

private theorem qmX: g.F 9 10 12 → g.T 9 12 13 → g.F 10 12 13 → False:=p21 g l9a lac lcd

private theorem qmZ: g.F 6 9 14 → g.T 6 12 14 → g.F 9 12 14 → False:=p31 g l69 l9c lce

private theorem qna: g.F 5 6 9 → g.T 5 6 12 → g.F 6 9 12 → False:=p11 g l56 l69 l9c

private theorem qnc: g.F 1 2 9 → g.F 2 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l12 l29 l9a lac lce

private theorem qnd: g.T 4 9 12 → g.F 4 6 7 → g.F 6 7 11 → g.F 7 11 12 → False:=fan g l49 l9c l46 l67 l7b lbc

private theorem qne: g.T 8 9 10 → g.F 8 10 11 → g.T 9 10 11 → False:=p20 g l89 l9a lab

private theorem qnf: g.T 7 8 11 → g.F 7 10 11 → g.T 8 10 11 → False:=p30 g l78 l8a lab

private theorem qng: g.T 4 5 7 → g.F 4 6 7 → g.T 5 6 7 → False:=p30 g l45 l56 l67

private theorem qnh: g.T 2 9 14 → g.F 2 4 8 → g.F 4 8 10 → g.F 8 10 14 → False:=fan g l29 l9e l24 l48 l8a lae

private theorem qnj: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 6 → g.F 5 6 9 → False:=cap g l23 l34 l45 l56 l69

private theorem qnl: g.T 5 6 12 → g.F 5 7 8 → g.F 7 8 10 → g.F 8 10 12 → False:=fan g l56 l6c l57 l78 l8a lac

private theorem qnm: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 9 → g.F 5 9 12 → False:=cap g l01 l12 l25 l59 l9c

private theorem qnp: g.T 4 6 10 → g.T 6 10 12 → g.F 4 5 11 → g.F 5 11 12 → False:=fork g l46 l6a lac l45 l5b lbc

private theorem qnq: g.T 4 5 12 → g.F 4 7 8 → g.F 7 8 9 → g.F 8 9 12 → False:=fan g l45 l5c l47 l78 l89 l9c

private theorem qnr: g.F 1 2 7 → g.F 2 7 8 → g.F 7 8 10 → g.F 8 10 14 → False:=cap g l12 l27 l78 l8a lae

private theorem qns: g.T 3 4 11 → g.T 4 11 12 → g.T 11 12 13 → False:=cup g l34 l4b lbc lcd

private theorem qnt: g.T 4 5 9 → g.T 5 9 12 → g.F 4 8 10 → g.F 8 10 12 → False:=fork g l45 l59 l9c l48 l8a lac

private theorem qnz: g.T 1 2 9 → g.F 1 5 7 → g.F 5 7 8 → g.F 7 8 9 → False:=fan g l12 l29 l15 l57 l78 l89

private theorem qnA: g.T 5 8 12 → g.T 8 12 14 → g.T 12 14 15 → False:=cup g l58 l8c lce lef

private theorem qnB: g.T 5 7 8 → g.T 7 8 10 → g.T 8 10 11 → False:=cup g l57 l78 l8a lab

private theorem qnC: g.F 4 5 6 → g.F 5 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=cap g l45 l56 l69 l9a lae

private theorem qnD: g.T 0 2 4 → g.T 2 4 6 → g.F 0 1 3 → g.F 1 3 6 → False:=fork g l02 l24 l46 l01 l13 l36

private theorem qnF: g.T 3 5 7 → g.T 5 7 8 → g.T 7 8 11 → False:=cup g l35 l57 l78 l8b

private theorem qnH: g.F 5 6 7 → False:=fun e => by change g.h 5 6 7 = false at e; rw [g.a2] at e; contradiction
private theorem u13: g.T 5 6 7:=u (qnH g)

private theorem qnJ: g.T 1 2 9 → g.F 1 3 5 → g.F 3 5 6 → g.F 5 6 9 → False:=fan g l12 l29 l13 l35 l56 l69

private theorem qnK: g.T 1 2 7 → g.T 2 7 11 → g.T 7 11 13 → False:=cup g l12 l27 l7b lbd

private theorem qnL: g.T 3 4 10 → g.T 4 10 12 → g.T 10 12 13 → False:=cup g l34 l4a lac lcd

private theorem qnM: g.T 2 6 9 → g.F 2 3 4 → g.F 3 4 8 → g.F 4 8 9 → False:=fan g l26 l69 l23 l34 l48 l89

private theorem qnO: g.F 2 4 6 → g.F 4 6 9 → g.F 6 9 14 → g.F 9 14 15 → False:=cap g l24 l46 l69 l9e lef

private theorem qnQ: g.T 1 2 6 → g.T 2 6 7 → g.F 1 3 4 → g.F 3 4 7 → False:=fork g l12 l26 l67 l13 l34 l47

private theorem qnS: g.T 4 7 8 → g.T 7 8 10 → g.T 8 10 11 → False:=cup g l47 l78 l8a lab

private theorem qnT: g.T 6 12 15 → g.F 6 9 10 → g.F 9 10 14 → g.F 10 14 15 → False:=fan g l6c lcf l69 l9a lae lef

private theorem qnU: g.T 5 8 9 → g.T 8 9 10 → g.T 9 10 11 → False:=cup g l58 l89 l9a lab

private theorem qnV: g.T 3 6 9 → g.T 6 9 10 → g.T 9 10 11 → False:=cup g l36 l69 l9a lab

private theorem qnZ: g.F 0 2 9 → g.F 2 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l02 l29 l9a lac lce

private theorem qoa: g.F 6 7 8 → g.F 7 8 9 → g.F 8 9 12 → g.F 9 12 14 → False:=cap g l67 l78 l89 l9c lce

private theorem qob: g.F 6 7 8 → g.F 7 8 12 → g.F 8 12 13 → g.F 12 13 14 → False:=cap g l67 l78 l8c lcd lde

private theorem qoc: g.T 2 9 14 → g.F 2 6 8 → g.F 6 8 10 → g.F 8 10 14 → False:=fan g l29 l9e l26 l68 l8a lae

private theorem qod: g.T 6 9 14 → g.F 6 7 10 → g.F 7 10 12 → g.F 10 12 14 → False:=fan g l69 l9e l67 l7a lac lce

private theorem qoe: g.T 6 8 10 → g.T 8 10 12 → g.F 6 7 11 → g.F 7 11 12 → False:=fork g l68 l8a lac l67 l7b lbc

private theorem qof: g.F 2 3 4 → g.F 3 4 6 → g.F 4 6 9 → g.F 6 9 15 → False:=cap g l23 l34 l46 l69 l9f

private theorem qoi: g.T 3 4 6 → g.T 4 6 7 → g.T 6 7 11 → False:=cup g l34 l46 l67 l7b

private theorem qoj: g.T 1 2 9 → g.F 1 4 5 → g.F 4 5 8 → g.F 5 8 9 → False:=fan g l12 l29 l14 l45 l58 l89

private theorem qok: g.T 1 2 3 → g.T 2 3 4 → g.T 3 4 7 → False:=cup g l12 l23 l34 l47

private theorem qol: g.T 2 9 14 → g.F 2 4 6 → g.F 4 6 10 → g.F 6 10 14 → False:=fan g l29 l9e l24 l46 l6a lae

private theorem qom: g.F 2 4 5 → g.F 4 5 9 → g.F 5 9 10 → g.F 9 10 14 → False:=cap g l24 l45 l59 l9a lae

private theorem qon: g.F 2 3 6 → g.F 3 6 8 → g.F 6 8 10 → g.F 8 10 14 → False:=cap g l23 l36 l68 l8a lae

private theorem qop: g.T 1 5 6 → g.T 5 6 8 → g.T 6 8 11 → False:=cup g l15 l56 l68 l8b

private theorem qor: g.T 6 9 14 → g.F 6 8 10 → g.F 8 10 12 → g.F 10 12 14 → False:=fan g l69 l9e l68 l8a lac lce

private theorem qos: g.F 2 5 6 → g.F 5 6 8 → g.F 6 8 10 → g.F 8 10 14 → False:=cap g l25 l56 l68 l8a lae

private theorem qot: g.T 7 8 10 → g.T 8 10 14 → g.T 10 14 15 → False:=cup g l78 l8a lae lef

private theorem qov: g.T 6 9 15 → g.F 6 7 10 → g.F 7 10 14 → g.F 10 14 15 → False:=fan g l69 l9f l67 l7a lae lef

private theorem qow: g.T 5 6 14 → g.F 5 7 11 → g.F 7 11 13 → g.F 11 13 14 → False:=fan g l56 l6e l57 l7b lbd lde

private theorem qox: g.T 7 8 9 → False:=fun e => by change g.h 7 8 9 = true at e; rw [g.a1] at e; contradiction
private theorem u3: g.F 7 8 9:=u (qox g)

private theorem qoz: g.T 2 6 9 → g.T 6 9 10 → g.F 2 3 4 → g.F 3 4 10 → False:=fork g l26 l69 l9a l23 l34 l4a

private theorem qoA: g.F 8 9 10 → False:=fun e => by change g.h 8 9 10 = false at e; rw [g.a3] at e; contradiction
private theorem u5: g.T 8 9 10:=u (qoA g)

private theorem qoB: g.T 0 1 3 → g.T 1 3 5 → g.T 3 5 7 → False:=cup g l01 l13 l35 l57

private theorem qoC: g.F 2 3 9 → g.T 2 3 10 → g.F 3 9 10 → False:=p11 g l23 l39 l9a

private theorem qoD: g.T 1 5 7 → g.T 5 7 10 → g.T 7 10 11 → False:=cup g l15 l57 l7a lab

private theorem qoG: g.F 2 5 6 → g.F 5 6 10 → g.F 6 10 12 → g.F 10 12 14 → False:=cap g l25 l56 l6a lac lce

private theorem qoH: g.T 5 6 9 → g.T 6 9 14 → g.F 5 8 10 → g.F 8 10 14 → False:=fork g l56 l69 l9e l58 l8a lae

private theorem qoI: g.T 3 9 12 → g.F 3 4 5 → g.F 4 5 8 → g.F 5 8 12 → False:=fan g l39 l9c l34 l45 l58 l8c

private theorem qoM: g.T 5 6 9 → g.T 6 9 10 → g.F 5 7 8 → g.F 7 8 10 → False:=fork g l56 l69 l9a l57 l78 l8a

private theorem qoN: g.T 6 7 8 → False:=fun e => by change g.h 6 7 8 = true at e; rw [g.a0] at e; contradiction
private theorem u11: g.F 6 7 8:=u (qoN g)

private theorem qoO: g.T 3 6 9 → g.T 6 9 10 → g.F 3 4 5 → g.F 4 5 10 → False:=fork g l36 l69 l9a l34 l45 l5a

private theorem qoP: g.T 4 6 9 → g.T 6 9 12 → g.F 4 7 11 → g.F 7 11 12 → False:=fork g l46 l69 l9c l47 l7b lbc

private theorem qoQ: g.T 0 3 4 → g.T 3 4 5 → g.T 4 5 11 → False:=cup g l03 l34 l45 l5b

private theorem qoR: g.F 2 5 6 → g.F 5 6 9 → g.F 6 9 12 → g.F 9 12 14 → False:=cap g l25 l56 l69 l9c lce

private theorem qoS: g.T 5 6 10 → g.T 6 10 12 → g.F 5 7 8 → g.F 7 8 12 → False:=fork g l56 l6a lac l57 l78 l8c

private theorem qoW: g.T 2 6 12 → g.F 2 4 8 → g.F 4 8 10 → g.F 8 10 12 → False:=fan g l26 l6c l24 l48 l8a lac

private theorem qoY: g.T 4 9 12 → g.F 4 6 7 → g.F 6 7 10 → g.F 7 10 12 → False:=fan g l49 l9c l46 l67 l7a lac

private theorem qoZ: g.T 4 5 6 → g.T 5 6 8 → g.T 6 8 11 → False:=cup g l45 l56 l68 l8b

private theorem qpa: g.F 0 1 3 → g.F 1 3 6 → g.F 3 6 10 → g.F 6 10 14 → False:=cap g l01 l13 l36 l6a lae

private theorem qpb: g.T 3 4 8 → g.T 4 8 10 → g.T 8 10 11 → False:=cup g l34 l48 l8a lab

private theorem qpc: g.F 2 5 6 → g.F 5 6 9 → g.F 6 9 10 → g.F 9 10 14 → False:=cap g l25 l56 l69 l9a lae

private theorem qpd: g.F 6 8 10 → g.T 6 10 13 → g.F 8 10 13 → False:=p21 g l68 l8a lad

private theorem qpe: g.T 4 7 8 → g.F 4 7 10 → g.T 7 8 10 → False:=p10 g l47 l78 l8a

private theorem qpf: g.F 2 3 6 → g.T 2 3 9 → g.F 2 6 9 → False:=p01 g l23 l36 l69

private theorem qph: g.T 2 9 10 → g.F 2 3 4 → g.F 3 4 8 → g.F 4 8 10 → False:=fan g l29 l9a l23 l34 l48 l8a

private theorem qpi: g.F 0 1 2 → g.F 1 2 6 → g.F 2 6 12 → g.F 6 12 14 → False:=cap g l01 l12 l26 l6c lce

private theorem qpk: g.T 3 4 6 → g.T 4 6 10 → g.T 6 10 11 → False:=cup g l34 l46 l6a lab

private theorem qpl: g.T 4 7 11 → g.F 4 7 13 → g.T 7 11 13 → False:=p10 g l47 l7b lbd

private theorem qpn: g.T 4 6 9 → g.T 6 9 12 → g.F 4 5 11 → g.F 5 11 12 → False:=fork g l46 l69 l9c l45 l5b lbc

private theorem qpo: g.T 2 9 10 → g.F 2 4 5 → g.F 4 5 7 → g.F 5 7 10 → False:=fan g l29 l9a l24 l45 l57 l7a

private theorem qpr: g.T 0 6 9 → g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 9 → False:=fan g l06 l69 l01 l12 l25 l59

private theorem qps: g.T 4 5 9 → g.T 5 9 12 → g.F 4 7 10 → g.F 7 10 12 → False:=fork g l45 l59 l9c l47 l7a lac

private theorem qpt: g.T 2 7 10 → g.T 7 10 12 → g.F 2 5 11 → g.F 5 11 12 → False:=fork g l27 l7a lac l25 l5b lbc

private theorem qpu: g.T 7 8 12 → g.T 8 12 13 → g.T 12 13 15 → False:=cup g l78 l8c lcd ldf

private theorem qpv: g.T 8 10 12 → g.T 10 12 13 → g.T 12 13 15 → False:=cup g l8a lac lcd ldf

private theorem qpw: g.F 2 3 4 → g.F 3 4 9 → g.F 4 9 10 → g.F 9 10 14 → False:=cap g l23 l34 l49 l9a lae

private theorem qpx: g.T 0 2 5 → g.F 0 1 3 → g.F 1 3 4 → g.F 3 4 5 → False:=fan g l02 l25 l01 l13 l34 l45

private theorem qpA: g.T 1 2 6 → g.T 2 6 7 → g.T 6 7 11 → False:=cup g l12 l26 l67 l7b

private theorem qpB: g.T 3 4 5 → g.T 4 5 8 → g.T 5 8 10 → False:=cup g l34 l45 l58 l8a

private theorem qpC: g.T 4 7 10 → g.T 7 10 12 → g.T 10 12 13 → False:=cup g l47 l7a lac lcd

private theorem qpE: g.F 2 9 10 → g.F 9 10 12 → g.F 10 12 14 → g.F 12 14 15 → False:=cap g l29 l9a lac lce lef

private theorem qpF: g.T 4 8 10 → g.T 8 10 11 → g.F 4 5 7 → g.F 5 7 11 → False:=fork g l48 l8a lab l45 l57 l7b

private theorem qpG: g.T 2 9 10 → g.F 2 5 7 → g.F 5 7 8 → g.F 7 8 10 → False:=fan g l29 l9a l25 l57 l78 l8a

private theorem qpI: g.T 2 9 10 → g.F 2 4 5 → g.F 4 5 8 → g.F 5 8 10 → False:=fan g l29 l9a l24 l45 l58 l8a

private theorem qpL: g.T 5 6 14 → g.F 5 7 9 → g.F 7 9 10 → g.F 9 10 14 → False:=fan g l56 l6e l57 l79 l9a lae

private theorem qpM: g.T 1 2 9 → g.F 1 4 5 → g.F 4 5 6 → g.F 5 6 9 → False:=fan g l12 l29 l14 l45 l56 l69

private theorem qpN: g.T 10 11 13 → False:=fun v0 => g.a13 v0
private theorem u25: g.F 10 11 13:=u (qpN g)

private theorem qpO: g.T 6 10 13 → g.F 6 12 13 → g.T 10 12 13 → False:=p30 g l6a lac lcd

private theorem qpQ: g.F 1 2 6 → g.F 2 6 9 → g.F 6 9 14 → g.F 9 14 15 → False:=cap g l12 l26 l69 l9e lef

private theorem qpS: g.T 6 14 15 → g.F 6 9 10 → g.F 9 10 13 → g.F 10 13 15 → False:=fan g l6e lef l69 l9a lad ldf

private theorem qpT: g.T 1 2 5 → g.T 2 5 9 → g.T 5 9 11 → False:=cup g l12 l25 l59 l9b

private theorem qpU: g.T 1 2 6 → g.T 2 6 8 → g.T 6 8 10 → False:=cup g l12 l26 l68 l8a

private theorem qpV: g.T 1 5 8 → g.T 5 8 10 → g.T 8 10 11 → False:=cup g l15 l58 l8a lab

private theorem qpW: g.F 2 4 5 → g.F 4 5 12 → g.F 5 12 13 → g.F 12 13 14 → False:=cap g l24 l45 l5c lcd lde

private theorem qpX: g.T 1 2 9 → g.F 1 3 5 → g.F 3 5 7 → g.F 5 7 9 → False:=fan g l12 l29 l13 l35 l57 l79

private theorem qqa: g.F 6 9 10 → g.F 9 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=cap g l69 l9a lac lcd lde

private theorem qqb: g.T 2 9 10 → g.T 9 10 12 → g.F 2 6 8 → g.F 6 8 12 → False:=fork g l29 l9a lac l26 l68 l8c

private theorem qqc: g.F 2 5 6 → g.T 2 6 9 → g.F 5 6 9 → False:=p21 g l25 l56 l69

private theorem qqe: g.F 2 3 9 → g.F 3 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l23 l39 l9a lac lce

private theorem qqg: g.T 1 2 9 → g.F 1 3 5 → g.F 3 5 8 → g.F 5 8 9 → False:=fan g l12 l29 l13 l35 l58 l89

private theorem qqh: g.T 8 9 15 → g.F 8 10 12 → g.F 10 12 14 → g.F 12 14 15 → False:=fan g l89 l9f l8a lac lce lef

private theorem qqi: g.T 4 6 8 → g.T 6 8 11 → g.F 4 5 7 → g.F 5 7 11 → False:=fork g l46 l68 l8b l45 l57 l7b

private theorem qqk: g.T 0 2 6 → g.F 0 1 3 → g.F 1 3 5 → g.F 3 5 6 → False:=fan g l02 l26 l01 l13 l35 l56

private theorem qqm: g.T 1 2 3 → g.T 2 3 5 → g.T 3 5 7 → False:=cup g l12 l23 l35 l57

private theorem qqn: g.F 5 7 8 → g.T 5 8 10 → g.F 7 8 10 → False:=p21 g l57 l78 l8a

private theorem qqo: g.T 3 6 8 → g.T 6 8 10 → g.T 8 10 11 → False:=cup g l36 l68 l8a lab

private theorem qqq: g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 14 → g.F 5 14 15 → False:=cap g l23 l34 l45 l5e lef

private theorem qqt: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 6 → g.F 5 6 9 → False:=cap g l01 l12 l25 l56 l69

private theorem qqu: g.T 1 2 5 → g.T 2 5 7 → g.T 5 7 10 → False:=cup g l12 l25 l57 l7a

private theorem qqv: g.T 0 1 2 → g.T 1 2 6 → g.T 2 6 7 → False:=cup g l01 l12 l26 l67

private theorem qqw: g.F 1 2 3 → False:=fun e => by change g.h 1 2 3 = false at e; rw [g.a8] at e; contradiction
private theorem u10: g.T 1 2 3:=u (qqw g)

private theorem qqx: g.T 4 6 8 → g.F 4 8 11 → g.T 6 8 11 → False:=p20 g l46 l68 l8b

private theorem qqy: g.T 5 9 15 → g.F 5 10 12 → g.F 10 12 14 → g.F 12 14 15 → False:=fan g l59 l9f l5a lac lce lef

private theorem qqz: g.T 2 9 10 → g.F 2 4 5 → g.F 4 5 6 → g.F 5 6 10 → False:=fan g l29 l9a l24 l45 l56 l6a

private theorem qqA: g.T 1 2 8 → g.T 2 8 11 → g.F 1 3 6 → g.F 3 6 11 → False:=fork g l12 l28 l8b l13 l36 l6b

private theorem qqC: g.F 2 6 9 → g.T 2 9 14 → g.F 6 9 14 → False:=p21 g l26 l69 l9e

private theorem qqD: g.T 2 6 10 → g.T 6 10 12 → g.F 2 5 8 → g.F 5 8 12 → False:=fork g l26 l6a lac l25 l58 l8c

private theorem qqG: g.T 3 9 12 → g.F 3 4 7 → g.F 4 7 11 → g.F 7 11 12 → False:=fan g l39 l9c l34 l47 l7b lbc

private theorem qqH: g.F 1 2 8 → g.F 2 8 10 → g.F 8 10 12 → g.F 10 12 14 → False:=cap g l12 l28 l8a lac lce

private theorem qqI: g.T 1 2 5 → g.T 2 5 8 → g.T 5 8 11 → False:=cup g l12 l25 l58 l8b

private theorem qqJ: g.T 4 7 10 → g.T 7 10 11 → g.T 10 11 12 → False:=cup g l47 l7a lab lbc

private theorem qqN: g.T 2 6 9 → g.F 2 3 4 → g.F 3 4 7 → g.F 4 7 9 → False:=fan g l26 l69 l23 l34 l47 l79

private theorem qqQ: g.T 3 6 9 → g.F 3 4 5 → g.F 4 5 8 → g.F 5 8 9 → False:=fan g l36 l69 l34 l45 l58 l89

private theorem qqS: g.T 2 6 9 → g.F 2 3 4 → g.F 3 4 5 → g.F 4 5 9 → False:=fan g l26 l69 l23 l34 l45 l59

private theorem qqV: g.T 11 12 13 → g.F 11 13 15 → g.T 12 13 15 → False:=p20 g lbc lcd ldf

private theorem qqX: g.T 7 8 10 → g.T 8 10 11 → g.T 10 11 15 → False:=cup g l78 l8a lab lbf

private theorem qqY: g.F 0 2 3 → g.F 2 3 9 → g.F 3 9 12 → g.F 9 12 14 → False:=cap g l02 l23 l39 l9c lce

private theorem qrc: g.F 2 4 6 → g.F 4 6 10 → g.F 6 10 12 → g.F 10 12 14 → False:=cap g l24 l46 l6a lac lce

private theorem qre: g.T 2 9 12 → g.F 2 5 6 → g.F 5 6 10 → g.F 6 10 12 → False:=fan g l29 l9c l25 l56 l6a lac

private theorem qri: g.F 2 3 9 → g.T 2 5 9 → g.F 3 5 9 → False:=p31 g l23 l35 l59

private theorem qrk: g.T 2 6 9 → g.T 6 9 10 → g.F 2 5 8 → g.F 5 8 10 → False:=fork g l26 l69 l9a l25 l58 l8a

private theorem qrm: g.F 2 5 6 → g.T 2 5 9 → g.F 2 6 9 → False:=p01 g l25 l56 l69

private theorem qro: g.T 0 1 3 → g.T 1 3 4 → g.T 3 4 5 → False:=cup g l01 l13 l34 l45

private theorem qrp: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 9 → g.F 5 9 14 → False:=cap g l01 l12 l25 l59 l9e

private theorem qrq: g.F 10 11 12 → g.T 10 12 14 → g.F 11 12 14 → False:=p21 g lab lbc lce

private theorem qru: g.T 5 6 14 → g.F 5 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=fan g l56 l6e l59 l9a lac lce

private theorem qrw: g.T 0 9 10 → g.F 0 1 2 → g.F 1 2 8 → g.F 2 8 10 → False:=fan g l09 l9a l01 l12 l28 l8a

private theorem qrx: g.T 4 9 12 → g.F 4 5 7 → g.F 5 7 11 → g.F 7 11 12 → False:=fan g l49 l9c l45 l57 l7b lbc

private theorem qry: g.T 8 9 14 → g.T 9 14 15 → g.F 8 12 13 → g.F 12 13 15 → False:=fork g l89 l9e lef l8c lcd ldf

private theorem qrz: g.T 0 9 10 → g.F 0 2 6 → g.F 2 6 8 → g.F 6 8 10 → False:=fan g l09 l9a l02 l26 l68 l8a

private theorem qrA: g.T 6 9 12 → g.T 9 12 13 → g.F 6 7 11 → g.F 7 11 13 → False:=fork g l69 l9c lcd l67 l7b lbd

private theorem qrB: g.F 2 5 6 → g.F 5 6 8 → g.F 6 8 10 → g.F 8 10 12 → False:=cap g l25 l56 l68 l8a lac

private theorem qrC: g.F 2 5 9 → g.T 2 9 10 → g.F 5 9 10 → False:=p21 g l25 l59 l9a

private theorem qrD: g.F 2 5 6 → g.T 2 5 8 → g.F 2 6 8 → False:=p01 g l25 l56 l68

private theorem qrF: g.T 0 6 9 → g.F 0 1 2 → g.F 1 2 7 → g.F 2 7 9 → False:=fan g l06 l69 l01 l12 l27 l79

private theorem qrG: g.F 2 4 9 → g.F 4 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l24 l49 l9a lac lce

private theorem qrH: g.T 2 9 10 → g.F 2 4 6 → g.F 4 6 8 → g.F 6 8 10 → False:=fan g l29 l9a l24 l46 l68 l8a

private theorem qrI: g.T 5 9 15 → g.F 5 6 10 → g.F 6 10 14 → g.F 10 14 15 → False:=fan g l59 l9f l56 l6a lae lef

private theorem qrK: g.T 2 5 12 → g.F 2 4 8 → g.F 4 8 10 → g.F 8 10 12 → False:=fan g l25 l5c l24 l48 l8a lac

private theorem qrL: g.F 2 3 4 → g.T 2 3 5 → g.F 2 4 5 → False:=p01 g l23 l34 l45

private theorem qrM: g.F 2 6 10 → g.F 6 10 12 → g.F 10 12 13 → g.F 12 13 14 → False:=cap g l26 l6a lac lcd lde

private theorem qrN: g.T 4 5 8 → g.F 4 8 11 → g.T 5 8 11 → False:=p20 g l45 l58 l8b

private theorem qrO: g.T 4 6 10 → g.T 6 10 12 → g.F 4 5 8 → g.F 5 8 12 → False:=fork g l46 l6a lac l45 l58 l8c

private theorem qrQ: g.T 2 7 9 → g.T 7 9 12 → g.F 2 5 10 → g.F 5 10 12 → False:=fork g l27 l79 l9c l25 l5a lac

private theorem qrR: g.T 5 7 8 → g.T 7 8 12 → g.T 8 12 13 → False:=cup g l57 l78 l8c lcd

private theorem qrT: g.T 3 4 6 → g.T 4 6 12 → g.F 3 5 11 → g.F 5 11 12 → False:=fork g l34 l46 l6c l35 l5b lbc

private theorem qrX: g.T 4 7 13 → g.T 7 13 14 → g.T 13 14 15 → False:=cup g l47 l7d lde lef

private theorem qrY: g.T 3 5 8 → g.T 5 8 10 → g.T 8 10 11 → False:=cup g l35 l58 l8a lab

private theorem qrZ: g.T 2 6 10 → g.T 6 10 12 → g.F 2 4 7 → g.F 4 7 12 → False:=fork g l26 l6a lac l24 l47 l7c

private theorem qsa: g.T 12 13 14 → False:=fun v0 => g.a5 v0
private theorem u7: g.F 12 13 14:=u (qsa g)

private theorem qsb: g.T 6 9 14 → g.T 9 14 15 → g.F 6 12 13 → g.F 12 13 15 → False:=fork g l69 l9e lef l6c lcd ldf

private theorem qsc: g.T 4 9 10 → g.T 9 10 12 → g.F 4 6 11 → g.F 6 11 12 → False:=fork g l49 l9a lac l46 l6b lbc

private theorem qsd: g.F 2 5 6 → g.F 5 6 9 → g.F 6 9 14 → g.F 9 14 15 → False:=cap g l25 l56 l69 l9e lef

private theorem qsf: g.T 0 1 3 → g.T 1 3 4 → g.T 3 4 11 → False:=cup g l01 l13 l34 l4b

private theorem qsi: g.T 0 9 10 → g.F 0 1 2 → g.F 1 2 7 → g.F 2 7 10 → False:=fan g l09 l9a l01 l12 l27 l7a

private theorem qsj: g.F 4 5 6 → g.T 4 6 9 → g.F 5 6 9 → False:=p21 g l45 l56 l69

private theorem qsk: g.F 0 1 2 → g.F 1 2 5 → g.F 2 5 8 → g.F 5 8 9 → False:=cap g l01 l12 l25 l58 l89

private theorem qsr: g.F 10 12 13 → g.T 10 12 14 → g.F 10 13 14 → False:=p01 g lac lcd lde

private theorem qsv: g.T 4 7 11 → g.T 7 11 13 → g.T 11 13 15 → False:=cup g l47 l7b lbd ldf

private theorem qsx: g.T 0 2 6 → g.F 0 1 3 → g.F 1 3 4 → g.F 3 4 6 → False:=fan g l02 l26 l01 l13 l34 l46

private theorem qsB: g.T 0 2 3 → g.T 2 3 6 → g.F 0 1 5 → g.F 1 5 6 → False:=fork g l02 l23 l36 l01 l15 l56

private theorem qsC: g.T 3 4 6 → g.T 4 6 8 → g.T 6 8 11 → False:=cup g l34 l46 l68 l8b

private theorem qsD: g.T 2 3 9 → g.F 2 4 5 → g.F 4 5 8 → g.F 5 8 9 → False:=fan g l23 l39 l24 l45 l58 l89

private theorem qsE: g.T 4 9 12 → g.F 4 5 8 → g.F 5 8 10 → g.F 8 10 12 → False:=fan g l49 l9c l45 l58 l8a lac

private theorem qsF: g.F 6 8 12 → g.T 6 12 13 → g.F 8 12 13 → False:=p21 g l68 l8c lcd

private theorem qsH: g.T 3 5 11 → g.T 5 11 12 → g.T 11 12 13 → False:=cup g l35 l5b lbc lcd

private theorem qsI: g.T 8 10 13 → g.F 8 12 13 → g.T 10 12 13 → False:=p30 g l8a lac lcd

private theorem qsJ: g.T 5 10 11 → g.T 10 11 12 → g.T 11 12 15 → False:=cup g l5a lab lbc lcf

private theorem qsK: g.T 3 4 6 → g.T 4 6 8 → g.F 3 5 7 → g.F 5 7 8 → False:=fork g l34 l46 l68 l35 l57 l78

private theorem qsL: g.T 4 5 6 → g.T 5 6 11 → g.T 6 11 13 → False:=cup g l45 l56 l6b lbd

private theorem qsM: g.T 0 2 3 → g.T 2 3 6 → g.F 0 1 4 → g.F 1 4 6 → False:=fork g l02 l23 l36 l01 l14 l46

private theorem qsN: g.T 2 5 10 → g.T 5 10 12 → g.F 2 4 8 → g.F 4 8 12 → False:=fork g l25 l5a lac l24 l48 l8c

private theorem qsO: g.T 4 5 10 → g.T 5 10 11 → g.T 10 11 12 → False:=cup g l45 l5a lab lbc

private theorem qsQ: g.F 2 3 5 → g.T 2 3 8 → g.F 2 5 8 → False:=p01 g l23 l35 l58

private theorem qsR: g.T 5 6 11 → g.T 6 11 13 → g.T 11 13 15 → False:=cup g l56 l6b lbd ldf

private theorem qsY: g.T 3 7 8 → g.T 7 8 12 → g.F 3 4 11 → g.F 4 11 12 → False:=fork g l37 l78 l8c l34 l4b lbc

private theorem qsZ: g.F 5 6 9 → g.F 6 9 10 → g.F 9 10 12 → g.F 10 12 14 → False:=cap g l56 l69 l9a lac lce

private theorem qta: g.T 2 6 8 → g.T 6 8 11 → g.F 2 4 5 → g.F 4 5 11 → False:=fork g l26 l68 l8b l24 l45 l5b

private theorem qtc: g.T 3 11 12 → g.T 11 12 13 → g.T 12 13 15 → False:=cup g l3b lbc lcd ldf

private theorem qtd: g.T 2 5 8 → g.T 5 8 11 → g.F 2 4 6 → g.F 4 6 11 → False:=fork g l25 l58 l8b l24 l46 l6b

private theorem qte: g.F 0 1 2 → g.F 1 2 9 → g.F 2 9 12 → g.F 9 12 14 → False:=cap g l01 l12 l29 l9c lce

private theorem qtf: g.T 0 1 2 → g.T 1 2 6 → g.T 2 6 8 → False:=cup g l01 l12 l26 l68

private theorem qtg: g.T 2 9 12 → g.F 2 4 8 → g.F 4 8 10 → g.F 8 10 12 → False:=fan g l29 l9c l24 l48 l8a lac

private theorem qtk: g.T 7 11 12 → g.T 11 12 13 → g.T 12 13 15 → False:=cup g l7b lbc lcd ldf

private theorem qtn: g.T 4 7 8 → g.T 7 8 12 → g.F 4 5 11 → g.F 5 11 12 → False:=fork g l47 l78 l8c l45 l5b lbc

private theorem qtr: g.F 0 2 4 → g.F 2 4 9 → g.F 4 9 14 → g.F 9 14 15 → False:=cap g l02 l24 l49 l9e lef

private theorem qtt: g.T 5 14 15 → g.F 5 9 12 → g.F 9 12 13 → g.F 12 13 15 → False:=fan g l5e lef l59 l9c lcd ldf

private theorem qtu: g.T 1 2 6 → g.T 2 6 8 → g.F 1 3 7 → g.F 3 7 8 → False:=fork g l12 l26 l68 l13 l37 l78

private theorem qty: g.T 5 7 11 → g.T 7 11 13 → g.T 11 13 15 → False:=cup g l57 l7b lbd ldf

private theorem qtC: g.T 1 3 4 → g.T 3 4 5 → g.T 4 5 11 → False:=cup g l13 l34 l45 l5b

private theorem qtD: g.T 0 2 9 → g.F 0 1 3 → g.F 1 3 4 → g.F 3 4 9 → False:=fan g l02 l29 l01 l13 l34 l49

private theorem qtF: g.F 6 9 10 → g.T 6 9 12 → g.F 9 10 12 → False:=p11 g l69 l9a lac

private theorem qtG: g.T 7 8 10 → g.F 7 8 12 → g.T 7 10 12 → False:=p00 g l78 l8a lac

private theorem qtH: g.T 0 1 2 → g.T 1 2 5 → g.T 2 5 7 → False:=cup g l01 l12 l25 l57

private theorem qtJ: g.T 3 4 7 → g.T 4 7 12 → g.T 7 12 13 → False:=cup g l34 l47 l7c lcd

private theorem qtK: g.F 2 4 6 → g.T 2 4 8 → g.F 2 6 8 → False:=p01 g l24 l46 l68

private theorem qtL: g.T 8 10 12 → g.T 10 12 15 → g.F 11 13 15 → False:= fun a0 a1 a2=>
  fork g l8a lac lcf l8b lbd ldf a0 a1 (u21 g) a2

private theorem qtM: g.T 8 10 12 → g.T 10 12 14 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fork g l8a lac lce l8b lbd lde a0 a1 (u21 g) a2

private theorem qtN: g.T 8 9 15 → g.F 11 13 14 → g.F 13 14 15 → False:= fun a0 a1 a2=>
  fan g l89 l9f l8b lbd lde lef a0 (u21 g) a1 a2

private theorem qtO: g.T 6 10 12 → g.T 10 12 13 → g.F 6 8 11 → False:= fun a0 a1 a2=>
  fork g l6a lac lcd l68 l8b lbd a0 a1 a2 (u21 g)

private theorem qtP: g.T 4 5 14 → g.F 4 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l45 l5e l48 l8b lbd lde a0 a1 (u21 g) a2

private theorem qtQ: g.F 4 6 8 → g.F 6 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  cap g l46 l68 l8b lbd lde a0 a1 (u21 g) a2

private theorem qtR: g.F 3 6 8 → g.F 6 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  cap g l36 l68 l8b lbd lde a0 a1 (u21 g) a2

private theorem qtS: g.F 3 4 8 → g.F 4 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  cap g l34 l48 l8b lbd lde a0 a1 (u21 g) a2

private theorem qtT: g.F 1 2 5 → g.T 2 4 5 → False:= fun a0 a1=>
  p10 g l12 l24 l45 (u8 g) a0 a1

private theorem qtU: g.F 2 6 8 → g.F 6 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  cap g l26 l68 l8b lbd lde a0 a1 (u21 g) a2

private theorem qtV: g.T 2 4 6 → g.T 4 6 8 → False:= fun a0 a1=>
  cup g l12 l24 l46 l68 (u8 g) a0 a1

private theorem qtW: g.T 2 4 8 → g.F 1 5 7 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  fork g l12 l24 l48 l15 l57 l78 (u8 g) a0 a1 a2

private theorem qtX: g.T 2 4 11 → g.T 4 11 13 → False:= fun a0 a1=>
  cup g l12 l24 l4b lbd (u8 g) a0 a1

private theorem qtY: g.T 6 9 14 → g.F 6 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l69 l9e l68 l8b lbd lde a0 a1 (u21 g) a2

private theorem qtZ: g.T 2 9 14 → g.F 2 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l29 l9e l28 l8b lbd lde a0 a1 (u21 g) a2

private theorem qua: g.T 2 4 7 → g.T 4 7 8 → False:= fun a0 a1=>
  cup g l12 l24 l47 l78 (u8 g) a0 a1

private theorem qub: g.T 4 9 14 → g.F 4 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l49 l9e l48 l8b lbd lde a0 a1 (u21 g) a2

private theorem quc: g.T 6 9 10 → g.T 9 10 13 → g.F 6 8 11 → False:= fun a0 a1 a2=>
  fork g l69 l9a lad l68 l8b lbd a0 a1 a2 (u21 g)

private theorem qud: g.T 2 4 8 → g.T 4 8 10 → False:= fun a0 a1=>
  cup g l12 l24 l48 l8a (u8 g) a0 a1

private theorem que: g.T 2 4 7 → g.T 4 7 10 → False:= fun a0 a1=>
  cup g l12 l24 l47 l7a (u8 g) a0 a1

private theorem quf: g.T 2 4 9 → g.T 4 9 11 → False:= fun a0 a1=>
  cup g l12 l24 l49 l9b (u8 g) a0 a1

private theorem qug: g.T 2 4 7 → g.T 4 7 11 → False:= fun a0 a1=>
  cup g l12 l24 l47 l7b (u8 g) a0 a1

private theorem quh: g.T 2 4 5 → g.T 4 5 10 → False:= fun a0 a1=>
  cup g l12 l24 l45 l5a (u8 g) a0 a1

private theorem qui: g.T 4 6 12 → g.T 6 12 13 → g.F 4 8 11 → False:= fun a0 a1 a2=>
  fork g l46 l6c lcd l48 l8b lbd a0 a1 a2 (u21 g)

private theorem quj: g.T 8 9 12 → g.T 9 12 14 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fork g l89 l9c lce l8b lbd lde a0 a1 (u21 g) a2

private theorem quk: g.T 2 4 9 → g.F 1 5 6 → g.F 5 6 9 → False:= fun a0 a1 a2=>
  fork g l12 l24 l49 l15 l56 l69 (u8 g) a0 a1 a2

private theorem qul: g.T 0 1 2 → g.T 2 4 11 → False:= fun a0 a1=>
  cup g l01 l12 l24 l4b a0 (u8 g) a1

private theorem qum: g.T 3 5 6 → g.T 5 6 9 → False:= fun a0 a1=>
  cup g l35 l56 l69 l9b a0 a1 (u2 g)

private theorem qun: g.T 5 9 14 → g.F 5 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l59 l9e l58 l8b lbd lde a0 a1 (u21 g) a2

private theorem quo: g.T 2 4 7 → g.F 1 3 5 → g.F 3 5 7 → False:= fun a0 a1 a2=>
  fork g l12 l24 l47 l13 l35 l57 (u8 g) a0 a1 a2

private theorem qup: g.T 5 6 14 → g.F 5 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l56 l6e l58 l8b lbd lde a0 a1 (u21 g) a2

private theorem quq: g.T 2 6 9 → g.F 2 3 4 → g.F 3 4 11 → False:= fun a0 a1 a2=>
  fork g l26 l69 l9b l23 l34 l4b a0 (u2 g) a1 a2

private theorem qur: g.T 1 2 5 → g.T 2 5 6 → False:= fun a0 a1=>
  cup g l12 l25 l56 l67 a0 a1 (u13 g)

private theorem qus: g.T 5 9 12 → g.T 9 12 13 → g.F 5 8 11 → False:= fun a0 a1 a2=>
  fork g l59 l9c lcd l58 l8b lbd a0 a1 a2 (u21 g)

private theorem qut: g.T 3 6 9 → g.F 3 4 5 → g.F 4 5 11 → False:= fun a0 a1 a2=>
  fork g l36 l69 l9b l34 l45 l5b a0 (u2 g) a1 a2

private theorem quu: g.F 2 4 7 → g.F 4 7 8 → g.F 8 9 12 → False:= fun a0 a1 a2=>
  cap g l24 l47 l78 l89 l9c a0 a1 (u3 g) a2

private theorem quv: g.T 3 9 14 → g.F 3 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l39 l9e l38 l8b lbd lde a0 a1 (u21 g) a2

private theorem quw: g.T 6 8 9 → False:= fun a0=>
  p21 g l67 l78 l89 (u11 g) a0 (u3 g)
private theorem u20: g.F 6 8 9:=u (quw g)

private theorem qux: g.T 2 4 9 → g.F 2 5 6 → g.F 5 6 8 → False:= fun a0 a1 a2=>
  fan g l24 l49 l25 l56 l68 l89 a0 a1 a2 (u20 g)

private theorem quy: g.T 2 4 10 → g.T 4 10 11 → False:= fun a0 a1=>
  cup g l12 l24 l4a lab (u8 g) a0 a1

private theorem quz: g.F 3 6 7 → g.F 7 8 10 → g.F 8 10 12 → False:= fun a0 a1 a2=>
  cap g l36 l67 l78 l8a lac a0 (u11 g) a1 a2

private theorem quA: g.T 5 9 10 → g.T 9 10 12 → g.F 5 8 11 → False:= fun a0 a1 a2=>
  fork g l59 l9a lac l58 l8b lbc a0 a1 a2 (u15 g)

private theorem quB: g.T 5 6 9 → g.T 6 9 12 → g.F 5 8 11 → False:= fun a0 a1 a2=>
  fork g l56 l69 l9c l58 l8b lbc a0 a1 a2 (u15 g)

private theorem quC: g.F 5 7 8 → g.T 5 8 9 → False:= fun a0 a1=>
  p21 g l57 l78 l89 a0 a1 (u3 g)

private theorem quD: g.T 6 12 14 → g.F 6 8 11 → g.F 11 13 14 → False:= fun a0 a1 a2=>
  fan g l6c lce l68 l8b lbd lde a0 a1 (u21 g) a2

private theorem quE: g.T 3 6 9 → g.F 3 5 7 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  fan g l36 l69 l35 l57 l78 l89 a0 a1 a2 (u3 g)

private theorem quF: g.T 6 7 9 → False:= fun a0=>
  p11 g l67 l78 l89 (u11 g) a0 (u3 g)
private theorem u23: g.F 6 7 9:=u (quF g)

private theorem quG: g.F 7 9 11 → False:= fun a0=>
  p21 g l67 l79 l9b (u23 g) (u2 g) a0

private theorem quH: g.T 2 5 6 → g.F 2 3 4 → g.F 3 4 7 → False:= fun a0 a1 a2=>
  fork g l25 l56 l67 l23 l34 l47 a0 (u13 g) a1 a2

private theorem quI: g.F 3 6 7 → g.F 8 9 14 → False:= fun a0 a1=>
  cap g l36 l67 l78 l89 l9e a0 (u11 g) (u3 g) a1

private theorem quJ: g.T 2 6 9 → g.F 2 3 7 → g.F 3 7 8 → False:= fun a0 a1 a2=>
  fan g l26 l69 l23 l37 l78 l89 a0 a1 a2 (u3 g)

private theorem quK: g.F 8 9 11 → False:= fun a0=>
  p21 g l68 l89 l9b (u20 g) (u2 g) a0

private theorem quL: g.T 9 11 13 → False:= fun a0=>
  p20 g l89 l9b lbd (u (quK g)) (u21 g) a0

private theorem quM: g.T 9 11 12 → False:= fun a0=>
  p20 g l89 l9b lbc (u (quK g)) (u15 g) a0

private theorem quN: g.T 2 3 9 → g.F 2 6 7 → False:= fun a0 a1=>
  fan g l23 l39 l26 l67 l78 l89 a0 a1 (u11 g) (u3 g)

private theorem quO: g.T 1 2 9 → g.F 1 3 6 → g.F 3 6 8 → False:= fun a0 a1 a2=>
  fan g l12 l29 l13 l36 l68 l89 a0 a1 a2 (u20 g)

private theorem quP: g.F 2 5 6 → g.F 5 6 8 → g.F 8 9 14 → False:= fun a0 a1 a2=>
  cap g l25 l56 l68 l89 l9e a0 a1 (u20 g) a2

private theorem quQ: g.T 6 9 12 → g.T 9 12 13 → g.F 6 8 11 → False:= fun a0 a1 a2=>
  fork g l69 l9c lcd l68 l8b lbd a0 a1 a2 (u21 g)

private theorem quR: g.T 11 13 14 → False:= fun a0=>
  qen g (u10 g) a0
private theorem u6: g.F 11 13 14:=u (quR g)

private theorem quS: g.T 9 10 14 → False:= fun a0=>
  fork g l89 l9a lae l8b lbd lde (u5 g) a0 (u21 g) (u6 g)
private theorem u1: g.F 9 10 14:=u (quS g)

private theorem quT: g.F 7 8 11 → False:= fun a0=>
  cap g l67 l78 l8b lbd lde (u11 g) a0 (u21 g) (u6 g)
private theorem u9: g.T 7 8 11:=u (quT g)

private theorem quU: g.T 9 13 14 → False:= fun a0=>
  p21 g l9b lbd lde (u (quL g)) a0 (u6 g)

private theorem quV: g.F 8 9 13 → False:= fun a0=>
  cap g l67 l78 l89 l9d lde (u11 g) (u3 g) a0 (u (quU g))

private theorem quW: g.F 5 7 10 → g.F 7 10 11 → False:= fun a0 a1=>
  cap g l57 l7a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem quX: g.T 1 2 9 → g.F 1 5 6 → g.F 5 6 8 → False:= fun a0 a1 a2=>
  fan g l12 l29 l15 l56 l68 l89 a0 a1 a2 (u20 g)

private theorem quY: g.F 2 5 9 → g.F 5 9 10 → g.F 10 14 15 → False:= fun a0 a1 a2=>
  cap g l25 l59 l9a lae lef a0 a1 (u1 g) a2

private theorem quZ: g.T 2 3 4 → g.T 3 4 11 → False:= fun a0 a1=>
  cup g l12 l23 l34 l4b (u10 g) a0 a1

private theorem qva: g.F 2 4 5 → g.F 4 5 7 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  cap g l24 l45 l57 l78 l89 a0 a1 a2 (u3 g)

private theorem qvb: g.T 5 10 12 → g.T 10 12 13 → g.F 5 8 11 → False:= fun a0 a1 a2=>
  fork g l5a lac lcd l58 l8b lbd a0 a1 a2 (u21 g)

private theorem qvc: g.F 2 4 6 → g.F 4 6 8 → g.F 8 9 12 → False:= fun a0 a1 a2=>
  cap g l24 l46 l68 l89 l9c a0 a1 (u20 g) a2

private theorem qvd: g.T 6 9 10 → g.T 9 10 12 → g.F 7 8 12 → False:= fun a0 a1 a2=>
  fork g l69 l9a lac l67 l78 l8c a0 a1 (u11 g) a2

private theorem qve: g.F 4 6 7 → g.F 8 9 14 → False:= fun a0 a1=>
  cap g l46 l67 l78 l89 l9e a0 (u11 g) (u3 g) a1

private theorem qvf: g.F 4 6 8 → g.T 4 6 9 → False:= fun a0 a1=>
  p11 g l46 l68 l89 a0 a1 (u20 g)

private theorem qvg: g.T 1 3 5 → g.T 3 5 6 → False:= fun a0 a1=>
  cup g l13 l35 l56 l67 a0 a1 (u13 g)

private theorem qvh: g.F 6 9 10 → g.T 6 10 14 → False:= fun a0 a1=>
  p21 g l69 l9a lae a0 a1 (u1 g)

private theorem qvi: g.F 0 2 4 → g.F 2 4 9 → g.F 4 9 10 → False:= fun a0 a1 a2=>
  cap g l02 l24 l49 l9a lae a0 a1 a2 (u1 g)

private theorem qvj: g.T 6 8 10 → g.F 7 8 10 → False:= fun a0 a1=>
  p21 g l67 l78 l8a (u11 g) a0 a1

private theorem qvk: g.T 2 4 6 → g.F 1 3 5 → g.F 3 5 6 → False:= fun a0 a1 a2=>
  fork g l12 l24 l46 l13 l35 l56 (u8 g) a0 a1 a2

private theorem qvl: g.F 2 5 6 → g.F 5 6 8 → g.F 8 9 15 → False:= fun a0 a1 a2=>
  cap g l25 l56 l68 l89 l9f a0 a1 (u20 g) a2

private theorem qvm: g.F 2 6 7 → g.F 7 8 10 → g.F 8 10 12 → False:= fun a0 a1 a2=>
  cap g l26 l67 l78 l8a lac a0 (u11 g) a1 a2

private theorem qvn: g.F 3 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  cap g l39 l9a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qvo: g.T 8 10 14 → g.T 10 14 15 → g.F 11 13 15 → False:= fun a0 a1 a2=>
  fork g l8a lae lef l8b lbd ldf a0 a1 (u21 g) a2

private theorem qvp: g.F 2 4 6 → g.F 4 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  cap g l24 l46 l69 l9a lae a0 a1 a2 (u1 g)

private theorem qvq: g.F 8 12 13 → g.T 9 12 13 → False:= fun a0 a1=>
  p30 g l89 l9c lcd (u (quV g)) a0 a1

private theorem qvr: g.T 5 7 8 → g.T 8 11 15 → False:= fun a0 a1=>
  cup g l57 l78 l8b lbf a0 (u9 g) a1

private theorem qvs: g.T 2 3 8 → g.T 3 8 11 → False:= fun a0 a1=>
  cup g l12 l23 l38 l8b (u10 g) a0 a1

private theorem qvt: g.F 5 6 9 → g.F 6 9 10 → g.F 10 14 15 → False:= fun a0 a1 a2=>
  cap g l56 l69 l9a lae lef a0 a1 (u1 g) a2

private theorem qvu: g.T 1 2 9 → g.F 1 4 7 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  fan g l12 l29 l14 l47 l78 l89 a0 a1 a2 (u3 g)

private theorem qvv: g.T 2 6 9 → g.F 2 4 7 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  fan g l26 l69 l24 l47 l78 l89 a0 a1 a2 (u3 g)

private theorem qvw: g.F 0 2 6 → g.F 2 6 8 → g.F 8 9 14 → False:= fun a0 a1 a2=>
  cap g l02 l26 l68 l89 l9e a0 a1 (u20 g) a2

private theorem qvx: g.F 7 9 10 → g.T 7 10 14 → False:= fun a0 a1=>
  p21 g l79 l9a lae a0 a1 (u1 g)

private theorem qvy: g.T 8 9 14 → g.F 8 10 11 → False:= fun a0 a1=>
  fan g l89 l9e l8a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qvz: g.T 6 9 14 → g.F 7 9 14 → False:= fun a0 a1=>
  p21 g l67 l79 l9e (u23 g) a0 a1

private theorem qvA: g.T 6 8 10 → g.T 8 10 14 → g.F 6 11 13 → False:= fun a0 a1 a2=>
  fork g l68 l8a lae l6b lbd lde a0 a1 a2 (u6 g)

private theorem qvB: g.T 2 4 9 → g.F 1 7 8 → False:= fun a0 a1=>
  fork g l12 l24 l49 l17 l78 l89 (u8 g) a0 a1 (u3 g)

private theorem qvC: g.T 0 5 6 → g.F 0 1 2 → g.F 1 2 7 → False:= fun a0 a1 a2=>
  fork g l05 l56 l67 l01 l12 l27 a0 (u13 g) a1 a2

private theorem qvD: g.F 0 5 6 → g.F 5 6 8 → g.F 8 9 14 → False:= fun a0 a1 a2=>
  cap g l05 l56 l68 l89 l9e a0 a1 (u20 g) a2

private theorem qvE: g.F 2 4 8 → g.F 4 8 11 → False:= fun a0 a1=>
  cap g l24 l48 l8b lbd lde a0 a1 (u21 g) (u6 g)

private theorem qvF: g.T 8 9 14 → g.T 9 14 15 → g.F 11 13 15 → False:= fun a0 a1 a2=>
  fork g l89 l9e lef l8b lbd ldf a0 a1 (u21 g) a2

private theorem qvG: g.F 2 6 9 → g.F 6 9 10 → g.F 10 14 15 → False:= fun a0 a1 a2=>
  cap g l26 l69 l9a lae lef a0 a1 (u1 g) a2

private theorem qvH: g.F 2 6 8 → g.F 6 8 12 → g.F 8 12 13 → False:= fun a0 a1 a2=>
  cap g l26 l68 l8c lcd lde a0 a1 a2 (u7 g)

private theorem qvI: g.T 2 3 8 → g.F 1 4 5 → g.F 4 5 8 → False:= fun a0 a1 a2=>
  fork g l12 l23 l38 l14 l45 l58 (u10 g) a0 a1 a2

private theorem qvJ: g.T 3 4 6 → g.T 4 6 9 → False:= fun a0 a1=>
  cup g l34 l46 l69 l9b a0 a1 (u2 g)

private theorem qvK: g.F 2 4 8 → g.F 4 8 12 → g.F 8 12 13 → False:= fun a0 a1 a2=>
  cap g l24 l48 l8c lcd lde a0 a1 a2 (u7 g)

private theorem qvL: g.F 5 6 8 → g.F 6 8 12 → g.F 8 12 13 → False:= fun a0 a1 a2=>
  cap g l56 l68 l8c lcd lde a0 a1 a2 (u7 g)

private theorem qvM: g.F 2 6 7 → g.F 7 9 10 → False:= fun a0 a1=>
  cap g l26 l67 l79 l9a lae a0 (u23 g) a1 (u1 g)

private theorem qvN: g.F 1 2 6 → g.T 2 4 6 → False:= fun a0 a1=>
  p10 g l12 l24 l46 (u8 g) a0 a1

private theorem qvO: g.F 2 3 7 → g.F 3 7 9 → g.F 7 9 10 → False:= fun a0 a1 a2=>
  cap g l23 l37 l79 l9a lae a0 a1 a2 (u1 g)

private theorem qvP: g.F 3 6 7 → g.F 7 8 10 → g.F 8 10 14 → False:= fun a0 a1 a2=>
  cap g l36 l67 l78 l8a lae a0 (u11 g) a1 a2

private theorem qvQ: g.T 4 10 12 → g.F 4 6 7 → g.F 7 8 12 → False:= fun a0 a1 a2=>
  fan g l4a lac l46 l67 l78 l8c a0 a1 (u11 g) a2

private theorem qvR: g.F 0 6 9 → g.F 6 9 12 → g.F 9 12 13 → False:= fun a0 a1 a2=>
  cap g l06 l69 l9c lcd lde a0 a1 a2 (u7 g)

private theorem qvS: g.F 2 6 7 → g.F 7 8 10 → g.F 8 10 14 → False:= fun a0 a1 a2=>
  cap g l26 l67 l78 l8a lae a0 (u11 g) a1 a2

private theorem qvT: g.T 4 6 14 → g.F 4 8 11 → False:= fun a0 a1=>
  fan g l46 l6e l48 l8b lbd lde a0 a1 (u21 g) (u6 g)

private theorem qvU: g.T 1 4 5 → g.T 4 5 6 → False:= fun a0 a1=>
  cup g l14 l45 l56 l67 a0 a1 (u13 g)

private theorem qvV: g.T 10 13 14 → False:= fun a0=>
  p21 g lab lbd lde (u25 g) a0 (u6 g)
private theorem u19: g.F 10 13 14:=u (qvV g)

private theorem qvW: g.F 5 6 8 → g.T 5 7 8 → False:= fun a0 a1=>
  p00 g l56 l67 l78 (u13 g) a0 a1

private theorem qvX: g.T 6 12 14 → g.F 7 8 10 → g.F 8 10 14 → False:= fun a0 a1 a2=>
  fan g l6c lce l67 l78 l8a lae a0 (u11 g) a1 a2

private theorem qvY: g.T 2 3 5 → g.T 3 5 11 → False:= fun a0 a1=>
  cup g l12 l23 l35 l5b (u10 g) a0 a1

private theorem qvZ: g.T 3 5 9 → g.F 3 4 7 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  fan g l35 l59 l34 l47 l78 l89 a0 a1 a2 (u3 g)

private theorem qwa: g.F 7 8 10 → g.F 8 10 11 → False:= fun a0 a1=>
  p11 g l78 l8a lab a0 (u9 g) a1

private theorem qwb: g.F 2 4 9 → g.F 4 9 10 → g.F 10 14 15 → False:= fun a0 a1 a2=>
  cap g l24 l49 l9a lae lef a0 a1 (u1 g) a2

private theorem qwc: g.F 1 2 5 → g.T 2 3 5 → False:= fun a0 a1=>
  p10 g l12 l23 l35 (u10 g) a0 a1

private theorem qwd: g.F 6 9 14 → g.F 2 5 9 → g.F 5 6 9 → g.F 9 14 15 → False:= fun a0 a1 a2 a3=>
  qcb g (u (fun z=>qcF g z a1 (u (fun z=>qgX g a2 z a0)) a3)) (u (fun z=>qsd g z a2 a0 a3)) (u13 g)

private theorem qwe: g.F 1 2 5 → g.F 0 1 2 → g.T 0 6 9 → g.F 2 5 6 → g.T 9 10 11 → g.F 10 14 15 → False:= fun a0 a1 a2 a3 a4 a5=>
  qdp g (u (qpr g a2 a1 a0)) (u (fun z=>fan g l56 l6f l59 l9a lae lef (u (cap g l01 l12 l25 l56 l6f a1 a0 a3)) z (u1 g) a5)) a4

private theorem qwf: g.T 3 4 5 → g.T 5 8 11 → g.T 3 5 7 → g.T 4 5 7 → g.F 6 9 14 → g.F 0 1 2 → g.F 5 8 9 → g.T 2 9 10 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v8:=u (fun z=>qcn g (u8 g) z a3)
  let v11:=u (fun z=>qfU g a0 z a1)
  let v13:=u (fun z=>qcy g z v8 v11 a6)
  qqg g (u (fun z=>qlV g a5 z (u (fun z=>qqC g v13 z a4)) a8)) (u (fun z=>qoB g (u (fun z=>qsx g (u (fun z=>qfP g z v13 a4 a8)) z (u (fun z=>qjs g z a0 a3)) (u (fun z=>qvJ g z (u (fun z=>qnO g (u (fun z=>qeA g (u8 g) z (u (fun z=>qng g a3 z (u13 g))))) z a4 a8)))))) z a2)) (u (fun z=>qrY g z (u (qpI g a7 v8 v11)) (u (qvy g (u (fun z=>qbO g (u11 g) (u3 g) z a8)))))) a6

private theorem qwg: g.T 4 5 7 → g.F 6 9 14 → g.T 3 4 7 → g.F 3 5 6 → g.F 4 5 6 → g.T 1 2 5 → g.F 0 1 2 → g.F 5 8 9 → g.F 2 3 4 → g.T 6 9 10 → g.T 2 9 10 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v7:=u (fun z=>qcn g (u8 g) z a0)
  let v11:=u (fun z=>qup g (u (fun z=>qgj g v7 a4 z (u (fun z=>qfw g a1 z a11)))) z (u6 g))
  let v13:=u (fun z=>qwf g z v11 (u (fun z=>qmM g a2 z a0)) a0 a1 a6 a7 a10 a11)
  let v15:=u (fun z=>qmo g (u (fun z=>qbu g a8 v13 z a7)) z (u (qvy g (u (fun z=>qbO g (u11 g) (u3 g) z a11)))))
  let v17:=u (fun z=>qrk g z a9 (u (fun z=>qqI g a5 z v11)) v15)
  qeq g (u (fun z=>qqk g (u (fun z=>qfP g z v17 a1 a11)) z (u (fun z=>qep g z (u (fun z=>qe g a10 (u (fun z=>qrL g a8 z v7)) z v15)) v11)) a3)) (u (fun z=>qdH g (u (fun z=>qpQ g z v17 a1 a11)) z v13 a4)) a2

private theorem qwh: g.F 0 2 4 → g.F 4 8 10 → g.F 2 4 9 → g.T 0 9 10 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4=>
  qub g (u (fun z=>qtr g a0 a2 z a4)) (u (qdW g (u8 g) (u (fun z=>qhG g a3 a0 z a1)))) (u6 g)

private theorem qwi: g.T 2 3 6 → g.T 3 4 8 → g.F 5 7 11 → g.F 2 5 6 → g.F 2 3 4 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5=>
  qub g (u (fun z=>qlh g a4 (u (fun z=>qhS g z (u (qki g (u10 g) a0)) (u11 g) (u3 g))) z a5)) (u (fun z=>qcV g a1 z (u (qqm g (u10 g) (u (fun z=>qci g z a0 a3)))) a2)) (u6 g)

private theorem qwj: g.F 6 9 14 → g.T 3 4 7 → g.F 2 4 9 → g.F 3 5 6 → g.F 4 5 6 → g.T 1 2 5 → g.F 0 1 2 → g.F 5 7 11 → g.F 2 5 6 → g.F 2 3 4 → g.T 6 9 10 → g.T 2 9 10 → g.T 0 9 10 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v4:=u (fun z=>qga g z a7 (u9 g))
  let v8:=u (fun z=>qwg g z a0 a1 a3 a4 a5 a6 (u (quC g v4)) a9 a10 a11 a13)
  let v10:=u (fun z=>qpF g z (u (qvy g (u (fun z=>qbO g (u11 g) (u3 g) z a13)))) v8 a7)
  let v11:=u (fun z=>qnO g z (u (fun z=>qiu g z v8 v4 (u3 g))) a0 a13)
  let v16:=u (fun z=>qlj g (u (fun z=>qwi g z (u (fun z=>qph g a11 a9 z v10)) a7 a8 a9 a13)) z a0 a13)
  qoB g (u (fun z=>qnD g (u (fun z=>qwh g z v10 a2 a12 a13)) v11 z (u (fun z=>qdf g z v16 (u2 g))))) (u (fun z=>qvk g v11 z a3)) (u (fun z=>quE g v16 z v4))

private theorem qwk: g.T 2 4 6 → g.T 3 5 7 → g.F 1 3 6 → g.T 0 2 4 → g.F 3 5 6 → False:= fun a0 a1 a2 a3 a4=>
  qoB g (u (fun z=>qnD g a3 a0 z a2)) (u (fun z=>qvk g a0 z a4)) a1

private theorem qwl: g.F 7 8 10 → g.T 2 6 9 → g.F 0 1 2 → g.F 9 12 13 → g.F 2 3 4 → g.T 6 9 10 → g.T 8 9 14 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v12:=u (fun z=>qns g (u (quq g a1 a4)) z (u (fun z=>qel g a6 (u15 g) z (u7 g))))
  let v24:=u (fun z=>qtX g z (u (fun z=>fork g l48 l89 l9e l4b lbd lde (u (qnM g a1 a4 (u (fun z=>qpb g z (u (qeU g a1 a5 (u (fun z=>qdW g (u8 g) z (u (fun z=>qy g (u (fun z=>qlg g (u (qdw g (u (qvN g (u (fun z=>qkf g z a1 (u2 g))))) a1)) a5 z a0)) z (u9 g))))))) (u (qvy g a6)))))) a6 z (u6 g))))
  qrF g (u (fun z=>qvR g z (u (fun z=>fork g l26 l69 l9c l24 l4b lbc a1 z v24 v12)) a3)) a2 (u (fun z=>qiX g z (u (fun z=>qgx g a1 a5 z a0)) (u9 g))) (u (fun z=>fork g l27 l79 l9c l24 l4b lbc z (u (fun z=>qfq g (u23 g) z a3 (u7 g))) v24 v12))

private theorem qwm: g.T 6 8 11 → g.T 3 4 6 → g.T 4 9 12 → g.T 7 8 10 → g.T 5 7 11 → g.T 5 6 8 → g.F 2 3 4 → g.T 2 9 10 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v7:=u (fun z=>qbO g (u11 g) (u3 g) z a8)
  let v8:=u (qvy g v7)
  let v12:=u (fun z=>qlG g a5 z v8)
  let v14:=u (fun z=>qsC g a1 z a0)
  let v15:=u (fun z=>qrH g a7 z v14 v12)
  qhE g (u (fun z=>qlh g a6 (u (fun z=>qly g z (u (fun z=>qkU g (u (fun z=>qvk g v15 z (u (fun z=>qaF g z a5 a0)))) z a4)) (u (fun z=>qnB g z a3 v8)) (u3 g))) z a8)) v14 v12 (u (fun z=>qcG g a3 z (u (qjM g (u13 g) (u (fun z=>qnd g a2 (u (qeA g (u8 g) v15)) z (u (fun z=>qkq g a4 z (u (fun z=>qel g v7 (u15 g) z (u7 g))))))))) (u6 g)))

private theorem qwn: g.F 2 5 9 → g.T 2 5 10 → g.F 0 1 2 → g.F 5 6 10 → g.T 4 6 10 → g.T 2 5 8 → g.F 1 2 5 → g.F 0 2 5 → g.F 10 12 13 → g.F 2 3 4 → g.F 10 14 15 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v7:=u (fun z=>qcF g a7 a0 z a11)
  fork g l25 l5a lac l24 l4b lbc a1 (u (fun z=>qiK g v7 z a8 (u7 g))) (u (fun z=>qtX g z (u (fun z=>qbg g a4 (u (fun z=>qrI g (u (qid g a2 a6 a0)) a3 z a10)) z (u6 g))))) (u (fun z=>qns g (u (qjc g a5 (u (fun z=>qun g v7 z (u6 g))) a9)) z (u (fun z=>qel g (u (fun z=>qbO g (u11 g) (u3 g) z a11)) (u15 g) z (u7 g)))))

private theorem qwo: g.T 2 5 9 → g.F 2 4 8 → g.F 4 8 9 → g.F 2 3 4 → g.T 5 9 10 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  qpb g (u (fun z=>qdt g a0 a3 z a2)) (u (qeh g a0 a4 a1)) a5

private theorem qwp: g.T 1 2 7 → g.F 6 7 11 → g.F 5 6 9 → g.T 2 5 10 → g.F 1 2 5 → g.F 7 11 12 → g.F 7 8 10 → g.F 0 1 2 → g.T 5 9 10 → g.F 10 12 14 → g.F 9 14 15 → g.F 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v3:=u (fun z=>qeO g z a8 (u (fun z=>qiX g a0 z (u9 g))) a6)
  qnK g a0 (u (fun z=>qfv g a3 (u (fun z=>qqy g (u (qid g a7 a4 v3)) z a9 a11)) z a5)) (u (fun z=>qii g (u (fun z=>qwd g z v3 a2 a10)) a1 z (u6 g)))

private theorem qwq: g.T 2 6 9 → g.F 2 3 4 → g.F 0 1 2 → g.T 8 9 12 → g.F 2 4 8 → g.F 7 8 10 → g.T 6 9 10 → g.T 8 9 14 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  qnM g a0 a1 (u (fun z=>qpb g z (u (qeU g a0 a6 a4)) (u (qvy g a7)))) (u (fun z=>qhR g z a3 (u (fun z=>qwl g a5 a0 a2 z a1 a6 a7))))

private theorem qwr: g.F 2 4 6 → g.F 0 1 2 → g.F 4 5 7 → g.F 4 6 8 → g.T 9 10 11 → g.F 2 4 9 → g.F 5 7 8 → g.T 7 8 10 → g.F 6 8 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v4:=u (qkK g a0 a3 a8)
  qdm g (u (fun z=>qwb g a5 z (u (qot g a7 v4)))) a4 a2 (u (fun z=>qak g (u (fun z=>qnz g (u (fun z=>qhc g a1 z (u (fun z=>qrH g z a0 a3 a8)) (u1 g))) z a6 (u3 g))) z (u (fun z=>qcG g a7 v4 z (u6 g)))))

private theorem qws: g.F 6 9 14 → g.F 3 4 6 → g.T 3 4 7 → g.T 5 9 10 → g.F 1 2 5 → g.T 6 9 10 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v7:=u (fun z=>qeV g (u (fun z=>qis g a2 z (u9 g))) z (u3 g))
  let v8:=u (fun z=>qok g (u10 g) z a2)
  let v10:=u (qvy g (u (fun z=>qbO g (u11 g) (u3 g) z a6)))
  let v14:=u (fun z=>qdW g (u8 g) z (u (qvT g (u (fun z=>qeT g v8 a1 z (u (fun z=>qfw g a0 z a6)))))))
  let v19:=u (fun z=>qpQ g (u (fun z=>qjy g a4 z (u (fun z=>qdv g z (u (fun z=>qwd g a0 (u (fun z=>qwo g z v14 v7 v8 a3 v10)) z a6)) (u2 g))))) z a0 a6)
  qpb g (u (fun z=>qnM g v19 v8 z v7)) (u (qeU g v19 a5 v14)) v10

private theorem qwt: g.T 2 4 6 → g.F 1 2 5 → False:= fun a0 a1=>
  qfy g (u (qtT g a1)) (u (qjy g a1 (u (fun z=>qvN g z a0)))) (u (fun z=>qfi g z (u (fun z=>qng g z (u (qeA g (u8 g) a0)) (u13 g))) (u13 g)))

private theorem qwu: g.F 2 5 6 → g.F 2 4 7 → g.F 2 3 4 → g.F 1 2 5 → g.T 9 10 11 → g.F 6 9 14 → g.F 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v7:=u (qtT g a3)
  let v10:=u (fun z=>qjy g a3 z a0)
  let v13:=u (fun z=>qpQ g v10 z a5 a6)
  let v17:=u (fun z=>qgj g v7 (u (fun z=>qlb g z (u (fun z=>qsd g a0 z a5 a6)) (u2 g))) z (u (fun z=>qfw g a5 z a6)))
  qkD g (u (fun z=>qai g (u (qei g (u (fun z=>qdb g v10 z (u11 g) (u3 g))) a2 (u (fun z=>qfU g z (u (fun z=>qcy g v13 v7 z (u (fun z=>qnU g z (u5 g) a4)))) (u (fun z=>qup g v17 z (u6 g))))))) z (u9 g))) (u (fun z=>qpL g v17 z (u (fun z=>qjx g (u (qqN g v13 a2 (u (fun z=>qis g z (u (qvv g v13 a1)) (u9 g))))) z a4)) (u1 g))) (u3 g)

private theorem qwv: g.F 2 4 7 → g.F 2 3 4 → g.F 9 14 15 → g.F 1 2 5 → g.T 9 10 11 → g.F 6 9 14 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (fun z=>qwu g z a0 a1 a3 a4 a5 a2)
  qll g (u (fun z=>qwd g a5 z (u (fun z=>qdv g v3 z (u2 g))) a2)) a0 (u (fun z=>qis g (u (quH g v3 a1)) z (u9 g))) (u3 g)

private theorem qww: g.T 5 7 8 → g.T 2 6 9 → g.F 0 1 2 → g.F 1 2 5 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4=>
  qeG g (u (fun z=>qw g z a2 a3 (u (fun z=>qgJ g z a0 (u9 g))))) (u23 g) (u (fun z=>qdh g (u (qkV g a1 (u (qtT g a3)) (u (fun z=>qai g z a0 (u9 g))))) z a4)) (u1 g)

private theorem qwx: g.T 4 6 9 → g.F 1 3 4 → g.F 4 5 8 → g.T 3 4 7 → g.F 5 7 8 → g.T 3 4 5 → g.F 8 10 12 → g.F 2 9 10 → g.T 0 2 6 → g.T 1 2 6 → g.F 5 8 9 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v3:=u (fun z=>qvJ g z a0)
  let v4:=u (fun z=>qiu g a0 z a4 (u3 g))
  qqg g (u (fun z=>qhc g (u (fun z=>qlz g z a9 (u (fun z=>qim g z a5 v4)) v3)) z a7 (u1 g))) (u (fun z=>qoB g (u (fun z=>qsx g a8 z a1 v3)) z (u (fun z=>qmM g a3 z v4)))) (u (fun z=>qrY g z (u (fun z=>qcQ g (u (fun z=>qcn g (u8 g) z v4)) a2 z a6)) a11)) a10

private theorem qwy: g.F 5 7 8 → g.T 4 6 9 → g.T 2 6 9 → g.F 1 2 6 → g.F 2 3 4 → g.F 2 5 9 → g.F 4 5 6 → g.T 1 2 5 → g.F 6 14 15 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v9:=u (fun z=>qcn g (u8 g) z (u (fun z=>qiu g a1 z a0 (u3 g))))
  qqS g a2 a4 (u (fun z=>qfU g z (u (fun z=>qcy g a2 v9 z (u (fun z=>qnU g z (u5 g) a9)))) (u (fun z=>qup g (u (fun z=>qgj g v9 a6 z a8)) z (u6 g))))) (u (fun z=>qaq g z (u (fun z=>qlu g (u (fun z=>qcE g (u (fun z=>qtH g z a7 (u (fun z=>qgA g a2 z a0 (u3 g))))) a3 z a8)) a5 z (u1 g))) a9))

private theorem qwz: g.T 3 4 5 → g.T 4 5 8 → g.F 2 4 5 → g.F 5 6 12 → False:= fun a0 a1 a2 a3=>
  let v3:=u (fun z=>qeI g a0 z (u13 g))
  quD g (u (qaI g a2 v3 a3)) (u (qmD g (u (fun z=>qio g a2 v3 z (u20 g))) (u (qfU g a0 a1)))) (u6 g)

private theorem qwA: g.T 5 6 12 → g.F 5 6 9 → g.T 8 10 11 → g.F 8 10 12 → g.F 8 9 12 → False:= fun a0 a1 a2 a3 a4=>
  qnB g (u (fun z=>qdr g a0 z (u3 g) a4)) (u (fun z=>qfY g (u (qna g a1 a0)) (u11 g) z a3)) a2

private theorem qwB: g.T 3 4 6 → g.F 2 5 12 → g.T 4 6 7 → g.F 5 6 9 → g.F 8 9 12 → g.F 5 6 12 → g.F 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v6:=u (qsC g a0 (u (fun z=>qvc g (u (fun z=>qeA g (u8 g) z a2)) z a4)))
  let v9:=u (fun z=>quD g z v6 (u6 g))
  qar g (u (fun z=>qfX g z (u8 g) (u (fun z=>quu g z (u (fun z=>qis g (u (fun z=>qkp g a0 z a2)) z (u9 g))) a4)))) (u (fun z=>qur g z (u (fun z=>qB g z a5 v9 a6)))) a1 (u (fun z=>qkj g (u (fun z=>qz g a3 z (u (fun z=>qtY g z v6 (u6 g))))) z v9))

private theorem qwC: g.F 8 10 12 → g.F 4 6 9 → g.F 9 12 14 → g.F 7 8 10 → False:= fun a0 a1 a2 a3=>
  qkZ g (u (fun z=>qeA g (u8 g) z (u (fun z=>qgh g z (u11 g) a3 a0)))) a1 (u (fun z=>qfY g z (u11 g) a3 a0)) a2

private theorem qwD: g.F 8 10 11 → g.F 12 14 15 → False:= fun a0 a1=>
  qkg g (u (fun z=>qfM g z (u (qne g (u5 g) a0)) (u25 g) (u6 g))) (u (qbO g (u11 g) (u3 g) (u (fun z=>qvy g z a0)))) a1

private theorem qwE: g.T 2 6 9 → g.T 3 4 5 → g.F 4 5 6 → g.F 6 14 15 → g.F 6 9 10 → g.F 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v9:=u (fun z=>qcn g (u8 g) z (u (fun z=>qiu g (u (fun z=>qvp g (u (qvN g (u (fun z=>qkf g z a0 (u2 g))))) z a4)) z a5 (u3 g))))
  qup g (u (fun z=>qgj g v9 a2 z a3)) (u (qfU g a1 (u (fun z=>qcy g a0 v9 z (u (quC g a5)))))) (u6 g)

private theorem qwF: g.T 4 7 8 → g.F 4 8 10 → g.T 2 6 9 → g.F 2 3 4 → g.F 0 1 2 → g.F 8 10 12 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qat g (u (qpi g a4 (u (fun z=>qkf g z a2 (u2 g))) (u (fun z=>qoW g z (u (fun z=>qdW g (u8 g) z (u (fun z=>qy g a0 z (u9 g))))) a1 a5)))) (u23 g) (u (fun z=>qjx g (u (qqN g a2 a3 (u (fun z=>qis g z a0 (u9 g))))) z a6)) (u1 g)

private theorem qwG: g.T 2 6 9 → g.T 4 7 8 → g.F 2 3 4 → g.F 0 1 2 → g.F 8 10 12 → g.T 9 10 11 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qpb g (u (fun z=>qnM g a0 a2 z (u (fun z=>qmg g z (u5 g) a5)))) (u (fun z=>qwF g a1 z a0 a2 a3 a4 a5)) a6

private theorem qwH: g.F 3 4 5 → g.F 0 1 2 → g.T 3 6 9 → g.F 2 5 7 → g.F 4 5 7 → g.T 5 8 11 → g.T 2 6 7 → g.F 8 10 12 → g.T 9 10 11 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v5:=u (fun z=>qqQ g a2 a0 z (u (fun z=>qnU g z (u5 g) a8)))
  let v6:=u (fun z=>qdh g (u (qcR g a2 a0 a4)) z a8)
  qqI g (u (fun z=>qw g (u (fun z=>qeG g z (u23 g) v6 (u1 g))) a1 z a3)) (u (fun z=>qgW g (u (fun z=>qpi g a1 (u (fun z=>qmH g z a6 (u (fun z=>qcz g z v5 a5)) a4)) z (u (fun z=>qat g z (u23 g) v6 (u1 g))))) z (u (fun z=>qmo g v5 z a9)) a7)) a5

private theorem qwI: g.T 2 6 9 → g.F 2 4 7 → g.F 2 3 4 → g.F 0 1 2 → g.F 8 10 12 → g.T 9 10 11 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qvv g a0 a1 (u (fun z=>qwG g a0 z a2 a3 a4 a5 a6))

private theorem qwJ: g.T 7 11 13 → g.F 7 11 12 → g.T 5 7 11 → g.T 8 10 13 → g.F 2 4 8 → g.T 2 6 14 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.T 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v6:=u (qhx g a8 (u2 g))
  let v9:=u (fun z=>qbH g a7 z a8 (u1 g))
  let v10:=u (fun z=>qnM g v9 a6 z (u (fun z=>qmg g z (u5 g) v6)))
  let v17:=u (qty g a2 a0)
  let v19:=u (fun z=>qvo g (u (qmh g a5 a4 (u (fun z=>qpb g v10 z (u (fun z=>qne g (u5 g) z v6)))))) z v17)
  qla g (u (fun z=>qwb g (u (fun z=>quf g z (u (fun z=>qee g (u (fun z=>qvp g (u (qvN g a7)) z a8)) z (u2 g))))) z v19)) (u (fun z=>qqa g a8 z (u (qsI g a3 (u (qfu g v10 (u (fun z=>qgE g a5 a4 z (u (fun z=>qau g z a9 (u21 g) v17)))))))) (u7 g))) (u (fun z=>qfI g (u (fun z=>qqN g v9 a6 z (u (fun z=>qjx g z (u (fun z=>qdA g (u23 g) z (u1 g) v19)) v6)))) z a0)) a1

set_option maxHeartbeats 1000000 in
private theorem qwK: g.T 5 7 8 → g.T 8 10 13 → g.T 4 6 14 → g.T 2 6 14 → g.T 11 12 13 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 10 12 14 → g.T 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v11:=u (qhx g a7 (u2 g))
  let v12:=u (fun z=>qne g (u5 g) z v11)
  let v14:=u (fun z=>qbH g a6 z a7 (u1 g))
  let v15:=u (fun z=>qnM g v14 a5 z (u (fun z=>qmg g z (u5 g) v11)))
  let v18:=u (fun z=>qdW g (u8 g) z (u (qvT g a2)))
  let v26:=u (fun z=>qga g a0 z (u9 g))
  let v29:=u (fun z=>qfU g (u (fun z=>qei g (u (fun z=>qdb g a6 z (u11 g) (u3 g))) a5 z (u (fun z=>qai g z a0 (u9 g))))) z (u (fun z=>qah g a0 z (u9 g))))
  let v35:=u (qvv g v14 (u (fun z=>qug g z (u (fun z=>qlL g a2 z (u (fun z=>qwJ g z (u (fun z=>qkq g v26 z a4)) v26 a1 v18 a3 a5 a6 a7 a9)) (u6 g))))))
  let v36:=u (fun z=>qis g z v35 (u9 g))
  let v38:=u (fun z=>qjx g (u (qqN g v14 a5 v36)) z v11)
  let v48:=u (qfu g v15 (u (fun z=>qgE g a3 v18 z (u (fun z=>qnA g (u (qfL g (u (fun z=>cap g l23 l34 l47 l7a lae a5 v36 z (u (qvx g v38)))) (u (fun z=>qjN g (u (fun z=>qhK g (u13 g) z (u (fun z=>qnf g (u9 g) z v12)))) z (u (qhC g (u5 g) (u (fun z=>qlT g (u23 g) v38 z a8)))) (u7 g))) v29)) z a9)))))
  qgH g (u (qtn g v35 (u (fun z=>qob g (u11 g) z v48 (u7 g))) (u (qdY g (u8 g) (u (fun z=>qcy g v14 z v29 (u (fun z=>qnU g z (u5 g) v11)))))))) a4 (u (qlB g (u (qmh g a3 v18 (u (fun z=>qpb g v15 z v12)))) (u (qdA g (u23 g) v38 (u1 g))) v48))

private theorem qwL: g.F 7 11 13 → g.T 4 5 7 → g.T 2 5 7 → g.T 4 6 14 → g.F 9 14 15 → g.F 2 3 4 → g.T 2 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v7:=u (fun z=>qug g z (u (fun z=>qlL g a3 z a0 (u6 g))))
  let v8:=u (fun z=>qwv g v7 a5 a4 z (u (qhx g a7 (u2 g))) (u (fun z=>qgs g a7 z (u1 g))))
  qbD g a5 (u (fun z=>qhm g z (u (fun z=>qis g z (u (qvv g a6 v7)) (u9 g))) a1)) (u (fun z=>qlb g z (u (fun z=>qpc g (u (qur g v8)) z a7 (u1 g))) (u2 g))) (u (fun z=>qow g z (u (qdu g v8 a2)) a0 (u6 g)))

private theorem qwM: g.T 4 7 11 → g.T 7 11 13 → g.T 8 10 14 → g.F 2 3 4 → g.T 2 6 9 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  qjx g (u (qqN g a4 a3 (u (fun z=>qfI g z a0 a1)))) (u (fun z=>qdA g (u23 g) z (u1 g) (u (fun z=>qvo g a2 z (u (qsv g a0 a1)))))) a5

private theorem qwN: g.F 10 14 15 → g.F 5 7 8 → g.F 6 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v5:=u (qhx g a5 (u2 g))
  let v7:=u (fun z=>qvt g z a5 a0)
  let v11:=u (fun z=>qwe g z a6 (u (fun z=>qhM g z a5 (u1 g) a0)) (u (fun z=>qdv g z v7 (u2 g))) v5 a0)
  qpT g v11 (u (fun z=>qwy g a1 (u (fun z=>qvp g (u (qvN g a4)) z a5)) (u (fun z=>qbH g a4 z a5 (u1 g))) a4 a3 z (u (fun z=>qlb g z v7 (u2 g))) v11 a2 v5)) (u (fun z=>qaf g v7 z (u2 g)))

private theorem qwO: g.T 1 2 5 → g.F 5 7 8 → g.F 6 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v7:=u (fun z=>qpc g (u (qur g a0)) z a5 (u1 g))
  qwy g a1 (u (fun z=>qvp g (u (qvN g a4)) z a5)) (u (fun z=>qbH g a4 z a5 (u1 g))) a4 a3 (u (fun z=>qpT g a0 z (u (fun z=>qaf g v7 z (u2 g))))) (u (fun z=>qlb g z v7 (u2 g))) a0 a2 (u (qhx g a5 (u2 g)))

private theorem qwP: g.T 5 6 9 → g.F 1 2 5 → g.T 10 14 15 → g.F 4 7 11 → g.F 5 7 8 → g.T 8 10 14 → g.F 2 4 8 → g.T 11 12 13 → g.F 6 14 15 → g.F 2 3 4 → g.T 2 6 9 → g.F 6 9 10 → g.F 0 1 2 → g.F 10 12 14 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v4:=u (qhx g a11 (u2 g))
  let v9:=u (qhn g a12 a1 (u (fun z=>qdv g z a0 (u2 g))))
  let v11:=u (qqS g a10 a9 (u (fun z=>qwE g a10 z (u (fun z=>qlb g z a0 (u2 g))) a8 a11 a4)))
  let v12:=u (fun z=>qaq g v11 z v4)
  let v19:=u (qfu g (u (fun z=>qnM g a10 a9 z (u (fun z=>qmg g z (u5 g) v4)))) (u (qsN g (u (fun z=>qhj g a12 a1 z (u (fun z=>qaU g v12 z (u1 g))))) (u (fun z=>qmE g v9 z (u (qhC g (u5 g) (u (fun z=>qru g v9 v12 z a13)))) (u7 g))) a6)))
  qfo g v11 (u (fun z=>qfB g v9 z (u (qvq g v19)) (u7 g))) a3 (u (fun z=>qtk g z a7 (u (qlB g a5 a2 v19))))

set_option maxHeartbeats 1000000 in
private theorem qwQ: g.F 5 7 8 → g.F 9 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.F 10 12 14 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v8:=u (qhx g a4 (u2 g))
  let v11:=u (fun z=>qbH g a3 z a4 (u1 g))
  let v12:=u (fun z=>qnM g v11 a2 z (u (fun z=>qmg g z (u5 g) v8)))
  let v15:=u (fun z=>qfw g (u (fun z=>qgs g a4 z (u1 g))) z a1)
  let v18:=u (fun z=>qvp g (u (qvN g a3)) z a4)
  let v19:=u (fun z=>qvJ g z v18)
  let v20:=u (fun z=>qeT g a2 v19 z v15)
  let v22:=u (fun z=>qdW g (u8 g) z (u (qvT g v20)))
  let v23:=u (qmh g (u (fun z=>qcE g a5 a3 z v15)) v22 (u (fun z=>qpb g v12 z (u (fun z=>qne g (u5 g) z v8)))))
  let v25:=u (fun z=>qel g (u (fun z=>qbO g (u11 g) (u3 g) z a1)) (u15 g) z (u7 g))
  let v26:=u (qvh g a4)
  let v33:=u (fun z=>qwM g z (u (fun z=>qwL g z (u (fun z=>qiu g v18 z a0 (u3 g))) (u (fun z=>qgA g v11 z a0 (u3 g))) v20 a1 a2 v11 a4)) v23 a2 v11 v8)
  let v34:=u (fun z=>qwN g z a0 v15 a2 a3 a4 a5)
  let v36:=u (fun z=>qwP g z (u (fun z=>qwO g z a0 v15 a2 a3 a4)) v34 v33 a0 v23 v22 v25 v15 a2 v11 a4 a5 a6)
  let v41:=u (fun z=>qfc g (u (fun z=>qb g (u (fun z=>qnC g z v36 a4 (u1 g))) z (u (fun z=>qkk g (u2 g) z v8)))) z (u (qhC g (u5 g) (u (fun z=>qsZ g v36 a4 z a6)))) (u7 g))
  qlB g v23 v34 (u (qfu g v12 (u (qjE g (u (fun z=>qkP g a5 a3 z v26)) v41 v22)))) (u (qtk g (u (qag g (u (fun z=>qgV g a2 v19 z v26)) v41 v33)) v25))

private theorem qwR: g.F 9 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.F 10 12 14 → g.T 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v15:=u (fun z=>qfw g (u (fun z=>qgs g a3 z (u1 g))) z a0)
  let v19:=u (fun z=>qwQ g z a0 a1 a2 a3 a4 a5)
  qea g (u11 g) (u (fun z=>qnB g v19 z (u (fun z=>qne g (u5 g) z (u (qhx g a3 (u2 g))))))) (u (fun z=>qwK g v19 z (u (fun z=>qeT g a1 (u (fun z=>qvJ g z (u (fun z=>qvp g (u (qvN g a2)) z a3)))) z v15)) (u (fun z=>qcE g a4 a2 z v15)) (u (fun z=>qel g (u (fun z=>qbO g (u11 g) (u3 g) z a0)) (u15 g) z (u7 g))) a1 a2 a3 a5 a6)) (u19 g)

private theorem qwS: g.F 11 12 13 → g.T 4 6 14 → g.F 2 3 4 → g.T 2 6 9 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4=>
  qqN g a3 a2 (u (fun z=>qis g z (u (fun z=>qdO g a1 z (u3 g) (u (fun z=>qel g z (u15 g) a0 (u7 g))))) (u9 g))) (u (fun z=>qjx g z (u (fun z=>qS g (u23 g) z (u (fun z=>qiw g (u5 g) z (u15 g) a0)) (u19 g))) a4))

private theorem qwT: g.F 8 9 14 → g.T 4 5 7 → g.F 5 7 8 → g.T 4 6 14 → g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v6:=u (fun z=>qis g z (u (fun z=>qdO g a3 z (u3 g) a0)) (u9 g))
  qlb g (u (fun z=>qbD g a4 (u (fun z=>qhm g z v6 a1)) z (u (fun z=>qmV g z a2 (u3 g) a0)))) (u (fun z=>qpc g (u (fun z=>quH g z a4 v6)) z a5 (u1 g))) (u2 g)

private theorem qwU: g.F 3 4 7 → g.T 4 5 7 → g.F 5 7 9 → g.F 2 3 4 → g.T 2 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  qbD g a3 (u (fun z=>qhm g z a0 a1)) (u (fun z=>qlb g z (u (fun z=>qpc g (u (fun z=>quH g z a3 a0)) z a5 (u1 g))) (u2 g))) (u (fun z=>qpL g z a2 (u (fun z=>qjx g (u (qqN g a4 a3 a0)) z (u (qhx g a5 (u2 g))))) (u1 g)))

private theorem qwV: g.F 3 4 5 → g.T 5 6 9 → g.F 4 7 11 → g.T 8 9 14 → g.T 2 6 14 → g.T 4 6 14 → g.T 9 14 15 → g.F 2 3 4 → g.T 2 6 9 → g.T 9 10 11 → g.F 0 1 2 → g.F 10 12 14 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v12:=u (qqS g a8 a7 a0)
  let v13:=u (qbD g a7 a0 (u (fun z=>qlb g z a1 (u2 g))))
  let v14:=u (fun z=>qaq g v12 z a9)
  let v23:=u (qfu g (u (fun z=>qnM g a8 a7 z (u (fun z=>qmg g z (u5 g) a9)))) (u (qsN g (u (fun z=>qhj g a10 (u (fun z=>qpT g z (u (fun z=>qlu g a4 z v14 (u1 g))) (u (fun z=>qaf g a1 z (u2 g))))) z (u (fun z=>qaU g v14 z (u1 g))))) (u (fun z=>qmE g v13 z (u (qhC g (u5 g) (u (fun z=>qru g v13 v14 z a11)))) (u7 g))) (u (fun z=>qdW g (u8 g) z (u (qvT g a5)))))))
  qfo g v12 (u (fun z=>qfB g v13 z (u (qvq g v23)) (u7 g))) a2 (u (fun z=>qtk g z (u (fun z=>qwS g z a5 a7 a8 a9)) (u (qry g a3 a6 v23))))

private theorem qwW: g.T 5 6 9 → g.F 4 7 11 → g.T 8 9 14 → g.F 2 4 5 → g.F 5 7 8 → g.T 2 6 14 → g.T 4 6 14 → g.T 9 14 15 → g.F 2 3 4 → g.T 2 6 9 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v5:=u (qhx g a10 (u2 g))
  let v8:=u (fun z=>qtM g a12 z (u6 g))
  let v12:=u (fun z=>qwV g z a0 a1 a2 a5 a6 a7 a8 a9 v5 a11 v8)
  let v13:=u (qfU g v12 (u (fun z=>qcy g a9 a3 z (u (fun z=>qnU g z (u5 g) v5)))))
  let v15:=u (fun z=>qmt g v12 z (u (fun z=>qaf g a0 z (u2 g))))
  qpv g a12 (u (fun z=>qqa g a10 (u (fun z=>quA g (u (fun z=>qom g a3 v15 z (u1 g))) z v13)) z (u7 g))) (u (qmu g (u (fun z=>qwE g a9 v12 (u (fun z=>qlb g z a0 (u2 g))) z a10 a4)) (u (fun z=>quB g a0 z v13)) (u (fun z=>qus g (u (fun z=>qhe g a3 v15 z (u (fun z=>qku g (u1 g) z v8)))) z v13))))

set_option maxHeartbeats 1000000 in
private theorem qwX: g.T 2 6 14 → g.T 4 6 14 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 10 12 → g.T 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v10:=u (qhx g a4 (u2 g))
  let v11:=u (fun z=>qbH g a3 z a4 (u1 g))
  let v12:=u (fun z=>qwS g z a1 a2 v11 v10)
  let v14:=u (fun z=>qdW g (u8 g) z (u (qvT g a1)))
  let v15:=u (fun z=>qtM g a6 z (u6 g))
  let v16:=u (fun z=>qwR g z a2 a3 a4 a5 v15 a7)
  let v17:=u (qjX g (u1 g) v16)
  let v20:=u (fun z=>qnM g v11 a2 z (u (fun z=>qmg g z (u5 g) v10)))
  let v22:=u (qvh g a4)
  let v24:=u (fun z=>qvp g (u (qvN g a3)) z a4)
  let v29:=u (qmh g a0 v14 (u (fun z=>qpb g v20 z (u (fun z=>qne g (u5 g) z v10)))))
  let v32:=u (fun z=>qwK g z (u (fun z=>qea g (u11 g) (u (fun z=>qot g z v29 v17)) z (u19 g))) a1 a0 v12 a2 a3 a4 v15 a7)
  let v34:=u (fun z=>qiu g v24 z v32 (u3 g))
  let v40:=u (qug g (u (fun z=>qvv g v11 z (u (fun z=>qis g (u (fun z=>qwU g z v34 (u (fun z=>qkD g v32 z (u3 g))) a2 v11 a4)) z (u9 g))))))
  let v41:=u (fun z=>qwW g z v40 (u (fun z=>qwT g z v34 v32 a1 a2 a4)) (u (fun z=>qcn g (u8 g) z v34)) v32 a0 a1 v16 a2 v11 a4 a5 a6)
  let v46:=u (fun z=>qfc g (u (fun z=>qb g (u (fun z=>qnC g z v41 a4 (u1 g))) z (u (fun z=>qkk g (u2 g) z v10)))) z (u (qhC g (u5 g) (u (fun z=>qsZ g v41 a4 z v15)))) (u7 g))
  qlB g v29 v17 (u (qfu g v20 (u (qjE g (u (fun z=>qkP g a5 a3 z v22)) v46 v14)))) (u (qtk g (u (qag g (u (fun z=>qgV g a2 (u (fun z=>qvJ g z v24)) z v22)) v46 v40)) v12))

private theorem qwY: g.T 6 10 12 → g.F 4 7 11 → g.T 8 9 14 → g.T 11 12 13 → g.F 2 4 8 → g.T 9 14 15 → g.T 3 4 8 → g.T 4 6 10 → g.T 2 6 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qry g a2 a5 (u (qfu g a6 (u (qjE g a8 a0 a4)))) (u (qtk g (u (qag g a7 a0 a1)) a3))

private theorem qwZ: g.F 10 12 13 → g.F 6 10 12 → g.F 5 7 11 → g.F 4 7 11 → g.F 2 4 5 → g.T 6 14 15 → g.T 11 12 13 → g.F 2 3 4 → g.F 6 9 10 → g.T 8 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v7:=u (qhk g a5 a1 a0)
  let v8:=u (fun z=>qb g z (u (fun z=>qfc g z a1 a0 (u7 g))) (u (fun z=>qkk g (u2 g) z (u (qhx g a8 (u2 g))))))
  let v10:=u (fun z=>qtk g z a6 v7)
  let v14:=u (fun z=>qom g a4 z (u (fun z=>qmA g z (u (fun z=>qqa g a8 z a0 (u7 g))) a2 v10)) (u1 g))
  qfB g (u (qbD g a7 (u (fun z=>qmt g z v14 (u (fun z=>qaf g (u (fun z=>qnC g v8 z a8 (u1 g))) z (u2 g))))) v8)) (u (fun z=>qfo g v14 z a3 v10)) (u (fun z=>qiQ g a9 z v7)) (u7 g)

private theorem qxa: g.F 3 4 5 → g.F 4 5 6 → g.F 9 10 12 → g.F 2 3 4 → g.T 2 6 9 → g.T 9 10 11 → g.F 10 12 14 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qru g (u (qbD g a3 a0 a1)) (u (fun z=>qaq g (u (qqS g a4 a3 a0)) z a5)) a2 a6

set_option maxHeartbeats 1000000 in
private theorem qxb: g.F 5 7 8 → g.T 6 14 15 → g.T 4 6 14 → g.T 9 14 15 → g.F 2 3 4 → g.T 4 6 9 → g.T 2 6 10 → g.T 2 6 9 → g.F 6 9 10 → g.T 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v8:=u (qhx g a8 (u2 g))
  let v9:=u (fun z=>qwS g z a2 a4 a7 v8)
  let v18:=u (fun z=>qtM g a9 z (u6 g))
  let v19:=u (fun z=>qku g (u1 g) z v18)
  let v22:=u (fun z=>qiu g a5 z a0 (u3 g))
  let v23:=u (fun z=>qcn g (u8 g) z v22)
  let v29:=u (qug g (u (fun z=>qvv g a7 z (u (fun z=>qis g (u (fun z=>qwU g z v22 (u (fun z=>qkD g a0 z (u3 g))) a4 a7 a8)) z (u9 g))))))
  let v33:=u (fun z=>qwZ g z (u (fun z=>qwY g z v29 (u (fun z=>qwT g z v22 a0 a2 a4 a8)) v9 (u (fun z=>qdW g (u8 g) z (u (qvT g a2)))) a3 (u (fun z=>qnM g a7 a4 z (u (fun z=>qmg g z (u5 g) v8)))) (u (fun z=>qgV g a4 (u (fun z=>qvJ g z a5)) z (u (qvh g a8)))) a6)) (u (fun z=>qks g v22 z (u (fun z=>qlL g a2 v29 z (u6 g))))) v29 v23 a1 v9 a4 a8 (u (fun z=>qoa g (u11 g) (u3 g) z v19)))
  let v34:=u (fun z=>qhC g (u5 g) z v33)
  let v36:=u (fun z=>qsZ g z a8 v34 v18)
  let v41:=u (fun z=>qxa g z (u (fun z=>qlb g z v36 (u2 g))) v34 a4 a7 v8 v18)
  qhe g v23 (u (fun z=>qmt g v41 z (u (fun z=>qaf g v36 z (u2 g))))) (u (fun z=>qus g z (u (fun z=>qmu g a1 (u (fun z=>qtF g a8 z v34)) z (u (qpv g a9 v33)))) (u (qfU g v41 (u (fun z=>qcy g a7 v23 z (u (fun z=>qnU g z (u5 g) v8)))))))) v19

private theorem qxc: g.T 10 12 13 → g.T 5 7 11 → g.T 6 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.T 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v10:=u (fun z=>qbH g a4 z a5 (u1 g))
  let v11:=u (qhx g a5 (u2 g))
  let v12:=u (fun z=>qtM g a6 z (u6 g))
  let v14:=u (fun z=>qhC g (u5 g) z a0)
  qug g (u (fun z=>qvv g v10 z (u (fun z=>qis g (u (fun z=>qqN g v10 a3 z (u (fun z=>qjx g z (u (fun z=>qlT g (u23 g) z v14 v12)) v11)))) z (u9 g))))) (u (fun z=>fork g l49 l9c lcd l47 l7b lbd (u (fun z=>qeC g a3 (u (fun z=>qZ g z (u (fun z=>qrG g (u (fun z=>quf g z (u (fun z=>qee g (u (fun z=>qvp g (u (qvN g a4)) z a5)) z (u2 g))))) z v14 v12)) v11)) z (u (fun z=>qku g (u1 g) z v12)))) (u (fun z=>qmu g a2 (u (fun z=>qtF g a5 z v14)) z (u (qpv g a6 a0)))) z (u (fun z=>qty g a1 z (u (qtL g a6 (u (qlW g a2 a5 v14))))))))

private theorem qxd: g.F 12 13 15 → g.T 9 10 15 → g.F 10 12 13 → g.T 6 14 15 → g.F 2 4 8 → g.T 3 4 8 → g.T 2 6 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qfu g a5 (u (qjE g a6 (u (fun z=>qhk g a3 z a2 a0)) a4)) (u (fun z=>qlc g (u5 g) a1 z a0))

private theorem qxe: g.T 4 7 9 → g.F 10 12 13 → g.F 4 5 11 → g.T 6 14 15 → g.T 11 12 13 → g.F 2 4 8 → g.T 3 4 8 → g.T 2 6 10 → g.T 9 10 11 → g.T 8 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v4:=u (fun z=>qxd g z (u (qiL g a3 (u23 g) (u (fun z=>qjx g a0 z a8)))) a1 a3 a5 a6 a7)
  qL g a0 (u (fun z=>qfq g (u23 g) z (u (fun z=>qiQ g a9 z v4)) (u7 g))) a2 (u (fun z=>qgH g z a4 v4))

set_option maxHeartbeats 1000000 in
private theorem qxf: g.T 4 6 14 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 10 12 → g.T 12 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v8:=u (fun z=>qtM g a5 z (u6 g))
  let v9:=u (fun z=>qwR g z a1 a2 a3 a4 v8 a6)
  let v10:=u (qhx g a3 (u2 g))
  let v12:=u (fun z=>qbH g a2 z a3 (u1 g))
  let v17:=u (fun z=>qkP g a4 a2 z (u (qvh g a3)))
  let v26:=u (qcE g a4 a2 (u (fun z=>qwX g z a0 a1 a2 a3 a4 a5 a6)))
  let v27:=u (fun z=>qxb g z v26 a0 v9 a1 (u (fun z=>qvp g (u (qvN g a2)) z a3)) v17 v12 a3 a5)
  let v30:=u (fun z=>qga g v27 z (u9 g))
  let v36:=u (fun z=>qxe g z (u (fun z=>qxc g z v30 v26 a1 a2 a3 a5)) (u (qdY g (u8 g) (u (fun z=>qcy g v12 z (u (fun z=>qfU g (u (fun z=>qei g (u (fun z=>qdb g a2 z (u11 g) (u3 g))) a1 z (u (fun z=>qai g z v27 (u9 g))))) z (u (fun z=>qah g v27 z (u9 g))))) (u (fun z=>qnU g z (u5 g) v10)))))) v26 (u (fun z=>qwS g z a0 a1 v12 v10)) (u (fun z=>qdW g (u8 g) z (u (qvT g a0)))) (u (fun z=>qnM g v12 a1 z (u (fun z=>qmg g z (u5 g) v10)))) v17 v10 (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z v8)))))
  let v38:=u (fun z=>qis g (u (fun z=>qqN g v12 a1 z v36)) z (u9 g))
  qty g v30 (u (fun z=>qlL g a0 (u (qug g (u (fun z=>qvv g v12 z v38)))) z (u6 g))) (u (qvF g (u (qdO g a0 v38 (u3 g))) v9))

set_option maxHeartbeats 1000000 in
private theorem qxg: g.T 11 12 13 → g.T 2 4 7 → g.T 0 1 3 → g.T 5 7 11 → g.F 10 12 13 → g.T 6 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v5:=u (qug g a1)
  let v9:=u (fun z=>qvp g (u (qvN g a7)) z a8)
  let v14:=u (fun z=>qbH g a7 z a8 (u1 g))
  let v17:=u (fun z=>qkq g a3 z a0)
  let v18:=u (fun z=>qag g (u (fun z=>qgV g a6 (u (fun z=>qvJ g z v9)) z (u (qvh g a8)))) z v5 v17)
  let v21:=u (qhk g a5 v18 a4)
  let v24:=u (fun z=>qiQ g a10 z v21)
  let v32:=u (fun z=>qnF g (u (quo g a1 (u (fun z=>qdK g a2 z (u (fun z=>ql g (u (fun z=>qpw g a6 z (u (fun z=>qla g z (u (fun z=>qqa g a8 z a4 (u7 g))) v5 v17)) (u1 g))) (u (fun z=>qcO g (u (fun z=>quf g z (u (fun z=>qee g v9 z (u2 g))))) z v24 (u7 g))) z (u (fun z=>qgH g z a0 v21)))))))) z (u9 g))
  qfo g (u (qqS g v14 a6 (u (fun z=>qdk g z (u (fun z=>qiu g v9 z v32 (u3 g))) a3)))) (u (fun z=>qfB g (u (qhn g a9 (u (fun z=>qdu g z (u (fun z=>qgA g v14 z v32 (u3 g))) a3)) (u (fun z=>qdv g z (u (fun z=>qnC g (u (fun z=>qb g z (u (fun z=>qfc g z v18 a4 (u7 g))) (u (fun z=>qkk g (u2 g) z (u (qhx g a8 (u2 g))))))) z a8 (u1 g))) (u2 g))))) z v24 (u7 g))) v5 v17

private theorem qxh: g.T 2 4 7 → g.T 0 1 3 → g.T 5 7 11 → g.F 10 12 13 → g.T 6 14 15 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v15:=u (fun z=>qxg g z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9)
  let v17:=u (fun z=>qiw g (u5 g) z (u15 g) v15)
  let v25:=u (fun z=>qnB g z (u (fun z=>qea g (u11 g) z (u (fun z=>qec g z (u (qpS g a4 a7 v17)) (u15 g) (u (qA g a2 (u (fun z=>qgz g (u (qfE g (u (fun z=>qeN g (u (qvN g a6)) z (u11 g) (u3 g))) (u (qug g a0)))) z v15 (u7 g))))))) (u19 g))) (u (fun z=>qne g (u5 g) z (u (qhx g a7 (u2 g))))))
  qhn g a8 (u (fun z=>qdu g z (u (fun z=>qgA g (u (fun z=>qbH g a6 z a7 (u1 g))) z v25 (u3 g))) a2)) (u (fun z=>qdv g z (u (fun z=>qaC g z a7 v17 (u19 g))) (u2 g))) (u (fun z=>qmV g z v25 (u3 g) (u (fun z=>qel g z (u15 g) v15 (u7 g)))))

set_option maxHeartbeats 1000000 in
private theorem qxi: g.F 2 4 8 → g.T 5 7 11 → g.F 10 12 13 → g.F 4 6 14 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v13:=u (fun z=>qvJ g z (u (fun z=>qvp g (u (qvN g a5)) z a6)))
  let v14:=u (qeT g a4 v13 a3)
  let v15:=u (qhx g a6 (u2 g))
  let v17:=u (fun z=>qbH g a5 z a6 (u1 g))
  let v18:=u (fun z=>qnM g v17 a4 z (u (fun z=>qmg g z (u5 g) v15)))
  let v28:=u (fun z=>qis g z (u (qvv g v17 (u (fun z=>qxh g z (u (fun z=>qbP g z (u (fun z=>qjn g z v18 (u (qvE g a0)))) v13 a3)) a1 a2 v14 a4 a5 a6 a7 a8)))) (u9 g))
  let v29:=u (qqN g v17 a4 v28)
  let v37:=u (qei g (u (fun z=>qdb g a5 z (u11 g) (u3 g))) a4 (u (fun z=>qfU g z (u (fun z=>qcy g v17 (u (fun z=>qdY g (u8 g) z (u (fun z=>qxe g v29 a2 z v14 (u (qiw g (u5 g) (u (fun z=>qS g (u23 g) (u (fun z=>qjx g v29 z v15)) z (u19 g))) (u15 g))) a0 v18 (u (fun z=>qkP g a7 a5 z (u (qvh g a6)))) v15 a8)))) z (u (fun z=>qnU g z (u5 g) v15)))) (u (fun z=>qfm g a1 z (u9 g))))))
  qkD g (u (fun z=>qai g v37 z (u9 g))) (u (fun z=>qwU g v28 v37 z a4 v17 a6)) (u3 g)

set_option maxHeartbeats 1000000 in
private theorem qxj: g.T 5 7 11 → g.F 10 12 13 → g.F 4 6 14 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → g.F 0 1 2 → g.T 8 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v11:=u (fun z=>qvp g (u (qvN g a4)) z a5)
  let v12:=u (fun z=>qvJ g z v11)
  let v21:=u (fun z=>qbH g a4 z a5 (u1 g))
  let v23:=u (fun z=>qnU g z (u5 g) (u (qhx g a5 (u2 g))))
  let v24:=u (fun z=>qfm g a0 z (u9 g))
  let v26:=u (qdW g (u8 g) (u (fun z=>qxi g z a0 a1 a2 a3 a4 a5 a6 a7)))
  let v30:=u (fun z=>qvv g v21 z (u (fun z=>qy g z v26 (u9 g))))
  let v32:=u (fun z=>qcj g (u (qqx g (u (fun z=>qvf g z v11)) v26)) (u15 g) z (u7 g))
  let v33:=u (qug g v30)
  let v35:=u (fun z=>qkq g a0 z v32)
  let v40:=u (qhk g (u (qeT g a3 v12 a2)) (u (fun z=>qag g (u (fun z=>qgV g a3 v12 z (u (qvh g a5)))) z v33 v35)) a1)
  qvY g (u (fun z=>qbp g v21 z (u (fun z=>qep g (u (fun z=>quo g v30 z (u (fun z=>qnF g z (u (fun z=>qiu g v11 (u (fun z=>qdk g (u (fun z=>qqQ g (u (fun z=>qiT g (u (qkr g (u10 g) a4)) z a5 (u1 g))) z (u (fun z=>qrN g z v26 v24)) v23)) z a0)) z (u3 g))) (u9 g))))) z v24)) v23)) (u (fun z=>ql g (u (fun z=>qpw g a3 z (u (fun z=>qla g z (u (fun z=>qqa g a5 z a1 (u7 g))) v33 v35)) (u1 g))) (u (fun z=>qcO g (u (fun z=>quf g z (u (fun z=>qee g v11 z (u2 g))))) z (u (fun z=>qiQ g a7 z v40)) (u7 g))) z (u (fun z=>qgH g z v32 v40))))

private theorem qxk: g.T 3 4 5 → g.T 4 5 8 → g.F 2 4 5 → g.T 9 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  qmt g a0 (u (fun z=>qom g a2 z (u (fun z=>quA g z a3 (u (qfU g a0 a1)))) (u1 g))) (u (fun z=>qaf g (u (fun z=>qnC g (u (fun z=>qeI g a0 z (u13 g))) z a4 (u1 g))) z (u2 g)))

private theorem qxl: g.F 4 8 11 → g.F 5 6 9 → g.F 12 13 15 → g.F 3 4 5 → g.T 4 6 12 → g.F 2 3 4 → g.T 4 6 9 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  fan g l5e lef l56 l6c lcd ldf (u (qqq g a5 a3 (u (fun z=>qtP g z a0 (u6 g))))) (u (fun z=>qna g a1 z (u (fun z=>qjZ g a6 z a0 (u15 g))))) (u (fun z=>qui g a4 z a0)) a2

private theorem qxm: g.F 5 6 9 → g.T 6 10 12 → g.T 11 12 13 → g.F 3 4 5 → g.F 4 7 11 → g.F 4 7 8 → g.T 6 14 15 → g.T 2 6 10 → g.F 10 12 13 → g.T 3 4 8 → g.F 2 3 4 → g.T 4 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v5:=u (fun z=>qvJ g z a11)
  let v6:=u (fun z=>qgV g a10 v5 z (u (qvh g a12)))
  let v8:=u (qtk g (u (qag g v6 a1 a4)) a2)
  let v9:=u (fun z=>qgs g a12 z (u1 g))
  let v16:=u (fun z=>qdW g (u8 g) z (u (fun z=>qxl g z a0 v8 a3 (u (fun z=>qbV g a10 v5 z (u (fun z=>qmZ g v9 z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a8 z (u19 g))))))))) a10 a11)))
  qqq g a10 a3 (u (fun z=>qfg g z a5 (u3 g) (u (fun z=>qwY g a1 a4 z a2 v16 (u (qfw g v9 a6)) a9 v6 a7)))) (u (fun z=>qmS g z a0 a12 (u (fun z=>qxd g v8 z a8 a6 v16 a9 a7))))

private theorem qxn: g.T 11 12 13 → g.F 4 7 11 → g.F 4 7 8 → g.T 4 5 8 → g.F 5 7 11 → g.T 6 14 15 → g.T 2 6 10 → g.F 10 12 13 → g.T 3 4 8 → g.F 2 3 4 → g.T 4 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v10:=u (fun z=>qga g z a4 (u9 g))
  let v12:=u (fun z=>qcn g (u8 g) z (u (fun z=>qiu g a10 z v10 (u3 g))))
  let v13:=u (fun z=>qxk g z a3 v12 (u (fun z=>qqa g a11 z a7 (u7 g))) a11)
  let v22:=u (fun z=>qwZ g a7 z a4 a1 v12 a5 a0 a9 a11 (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a7 z (u19 g))))))))
  let v25:=u (qbD g a9 v13 (u (fun z=>qlb g z (u (fun z=>qxm g z v22 a0 v13 a1 a2 a5 a6 a7 a8 a9 a10 a11)) (u2 g))))
  qdW g (u8 g) (u (fun z=>qwY g v22 a1 (u (qmV g v25 v10 (u3 g))) a0 z (u (qfw g (u (fun z=>qgs g a11 z (u1 g))) a5)) a8 (u (fun z=>qgV g a9 (u (fun z=>qvJ g z a10)) z (u (qvh g a11)))) a6)) (u (fun z=>qrN g a3 z (u (fun z=>qup g v25 z (u6 g)))))

private theorem qxo: g.F 5 7 11 → g.T 6 14 15 → g.T 2 6 10 → g.F 10 12 13 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v10:=u (qhx g a6 (u2 g))
  let v12:=u (fun z=>qbH g a5 z a6 (u1 g))
  let v15:=u (fun z=>qvp g (u (qvN g a5)) z a6)
  let v17:=u (fun z=>qga g z a0 (u9 g))
  let v19:=u (fun z=>qiu g v15 z v17 (u3 g))
  let v20:=u (fun z=>qcn g (u8 g) z v19)
  let v22:=u (fun z=>qcy g v12 v20 z (u (fun z=>qnU g z (u5 g) v10)))
  let v23:=u (fun z=>qis g (u (fun z=>qwU g z v19 (u (fun z=>qkD g v17 z (u3 g))) a4 v12 a6)) z (u9 g))
  let v27:=u (fun z=>qxn g z (u (qug g (u (fun z=>qvv g v12 z v23)))) v23 v22 a0 a1 a2 a3 (u (fun z=>qnM g v12 a4 z (u (fun z=>qmg g z (u5 g) v10)))) a4 v15 a6)
  qlb g (u (fun z=>qbD g a4 (u (fun z=>qxk g z v22 v20 (u (fun z=>qqa g a6 z a3 (u7 g))) a6)) z (u (fun z=>qmV g z v17 (u3 g) (u (fun z=>qel g z (u15 g) v27 (u7 g))))))) (u (fun z=>qaC g z a6 (u (fun z=>qiw g (u5 g) z (u15 g) v27)) (u19 g))) (u2 g)

private theorem qxp: g.T 6 14 15 → g.F 0 1 2 → g.F 10 12 13 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v9:=u (fun z=>qsr g a2 z (u19 g))
  let v10:=u (fun z=>qku g (u1 g) z v9)
  let v12:=u (qhx g a5 (u2 g))
  let v22:=u (fun z=>qxj g (u (fun z=>qxo g z a0 (u (fun z=>qkP g a1 a4 z (u (qvh g a5)))) a2 a3 a4 a5)) a2 z a3 a4 a5 a1 (u (fun z=>qoa g (u11 g) (u3 g) z v10)))
  qK g (u (fun z=>qdW g (u8 g) z (u (qvT g v22)))) (u (fun z=>qpb g (u (fun z=>qnM g (u (fun z=>qbH g a4 z a5 (u1 g))) a3 z (u (fun z=>qmg g z (u5 g) v12)))) z (u (fun z=>qne g (u5 g) z v12)))) (u (fun z=>qxf g v22 a3 a4 a5 a1 z (u (qkg g v10 (u (qfw g (u (fun z=>qgs g a5 z (u1 g))) a0)))))) v9

set_option maxHeartbeats 1000000 in
private theorem qxq: g.F 0 1 2 → g.F 10 12 13 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v9:=u (fun z=>qsr g a1 z (u19 g))
  let v10:=u (qhx g a4 (u2 g))
  let v13:=u (fun z=>qbH g a3 z a4 (u1 g))
  let v17:=u (fun z=>qvp g (u (qvN g a3)) z a4)
  let v21:=u (fun z=>qxp g z a0 a1 a2 a3 a4)
  let v22:=u (fun z=>qeT g a2 (u (fun z=>qvJ g z v17)) z v21)
  let v28:=u (fun z=>qlZ g v9 z (u (qxf g v22 a2 a3 a4 a0 (u (fun z=>qK g (u (fun z=>qdW g (u8 g) z (u (qvT g v22)))) (u (fun z=>qpb g (u (fun z=>qnM g v13 a2 z (u (fun z=>qmg g z (u5 g) v10)))) z (u (fun z=>qne g (u5 g) z v10)))) z v9)))))
  qug g (u (fun z=>qvv g v13 z (u (fun z=>qis g (u (fun z=>qqN g v13 a2 z (u (fun z=>qjx g z (u (fun z=>qdA g (u23 g) z (u1 g) v28)) v10)))) z (u9 g))))) (u (fun z=>qla g (u (fun z=>qwb g (u (fun z=>quf g z (u (fun z=>qee g v17 z (u2 g))))) z v28)) (u (fun z=>qqa g a4 z a1 (u7 g))) z (u (fun z=>qkq g (u (fun z=>qga g (u (fun z=>qwN g v28 z v21 a2 a3 a4 a0)) z (u9 g))) z (u (fun z=>qwS g z v22 a2 v13 v10))))))

private theorem qxr: g.F 10 12 13 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v8:=u (fun z=>qbH g a2 z a3 (u1 g))
  let v13:=u (fun z=>qxq g z a0 a1 a2 a3)
  let v14:=u (qaS g v13 (u8 g))
  let v20:=u (qei g (u (fun z=>qdb g a2 z (u11 g) (u3 g))) a1 (u (fun z=>qxk g z (u (fun z=>qcy g v8 v14 z (u (fun z=>qnU g z (u5 g) (u (qhx g a3 (u2 g))))))) v14 (u (fun z=>qqa g a3 z a0 (u7 g))) a3)))
  qkD g (u (fun z=>qai g v20 z (u9 g))) (u (fun z=>qwU g (u (fun z=>qis g z (u (qvv g v8 (u (qfX g v13 (u8 g))))) (u9 g))) v20 z a1 v8 a3)) (u3 g)

set_option maxHeartbeats 1000000 in
private theorem qxs: g.T 0 1 2 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v11:=u (fun z=>qbH g a2 z a3 (u1 g))
  let v13:=u (qhx g a3 (u2 g))
  let v16:=u (qaS g a0 (u8 g))
  let v19:=u (qvv g v11 (u (qfX g a0 (u8 g))))
  let v20:=u (fun z=>qis g z v19 (u9 g))
  let v25:=u (fun z=>qjx g (u (qqN g v11 a1 v20)) z v13)
  let v31:=u (fun z=>qnl g (u (fun z=>qaI g v16 (u (fun z=>qlb g z (u (fun z=>qpc g (u (fun z=>quH g z a1 v20)) z a3 (u1 g))) (u2 g))) z (u (fun z=>qat g z (u23 g) v25 (u1 g))))) z (u (fun z=>qnS g v19 z (u (fun z=>qne g (u5 g) z v13)))) (u (fun z=>qtM g z (u (qlT g (u23 g) v25 (u (fun z=>qhC g (u5 g) z (u (fun z=>qxr g z a1 a2 a3)))))) (u6 g))))
  qei g (u (fun z=>qdb g a2 z (u11 g) (u3 g))) a1 (u (fun z=>qfU g z (u (fun z=>qcy g v11 v16 z (u (fun z=>qnU g z (u5 g) v13)))) (u (fun z=>qah g v31 z (u9 g))))) (u (fun z=>qai g z v31 (u9 g)))

private theorem qxt: g.F 2 4 7 → g.F 0 1 2 → g.F 9 10 12 → g.F 2 3 4 → g.T 2 6 9 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  qjx g (u (qqN g a4 a3 (u (fun z=>qis g z (u (qvv g a4 a0)) (u9 g))))) (u (fun z=>qlT g (u23 g) z a2 (u (fun z=>qtM g (u (fun z=>qwI g a4 a0 a3 a1 z a5 (u (fun z=>qne g (u5 g) z a5)))) z (u6 g))))) a5

set_option maxHeartbeats 1000000 in
private theorem qxu: g.T 8 10 12 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v6:=u (fun z=>qxr g z a1 a2 a3)
  let v7:=u (fun z=>qhC g (u5 g) z v6)
  let v10:=u (fun z=>qvp g (u (qvN g a2)) z a3)
  let v14:=u (fun z=>qbH g a2 z a3 (u1 g))
  let v15:=u (qhx g a3 (u2 g))
  let v17:=u (fun z=>qtM g a0 z (u6 g))
  let v21:=u (fun z=>qsZ g z a3 v7 v17)
  let v26:=u (qeT g a1 (u (fun z=>qvJ g z v10)) (u (fun z=>qxf g z a1 a2 a3 (u (fun z=>qxs g z a1 a2 a3)) a0 (u (qc g a3 v7 v17)))))
  let v27:=u (fun z=>qxa g z (u (fun z=>qlb g z v21 (u2 g))) v7 a1 v14 v15 v17)
  let v32:=u (fun z=>qcn g (u8 g) z (u (fun z=>qdm g (u (fun z=>qrG g (u (fun z=>quf g z (u (fun z=>qee g v10 z (u2 g))))) z v7 v17)) v15 z (u (fun z=>qxc g v6 z v26 a1 a2 a3 a0)))))
  qus g (u (fun z=>qhe g v32 (u (fun z=>qmt g v27 z (u (fun z=>qaf g v21 z (u2 g))))) z (u (fun z=>qku g (u1 g) z v17)))) (u (fun z=>qmu g v26 (u (fun z=>qtF g a3 z v7)) z (u (qpv g a0 v6)))) (u (qfU g v27 (u (fun z=>qcy g v14 v32 z (u (fun z=>qnU g z (u5 g) v15))))))

set_option maxHeartbeats 1000000 in
private theorem qxv: g.T 4 5 8 → g.T 3 4 5 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v12:=u (fun z=>qeI g a1 z (u13 g))
  let v13:=u (fun z=>qnC g v12 z a4 (u1 g))
  let v19:=u (fun z=>qxr g z a2 a3 a4)
  let v22:=u (fun z=>qbH g a3 z a4 (u1 g))
  let v24:=u (fun z=>qne g (u5 g) z (u (qhx g a4 (u2 g))))
  let v25:=u (fun z=>qfa g (u8 g) z a0)
  let v26:=u (qfU g a1 a0)
  let v27:=u (qwz g a1 a0 v25)
  let v28:=u (fun z=>qah g z v26 (u9 g))
  let v30:=u (qmD g (u (fun z=>qhH g z v13 (u20 g))) v26)
  let v32:=u (fun z=>qnl g v27 v28 z (u (fun z=>qxu g z a2 a3 a4)))
  let v46:=u (qmu g (u (fun z=>qwE g v22 a1 v12 z a4 v28)) (u (fun z=>qtF g a4 z (u (fun z=>qhC g (u5 g) z v19)))) (u (fun z=>qus g (u (fun z=>qhe g v25 (u (fun z=>qmt g a1 z (u (fun z=>qaf g v13 z (u2 g))))) z (u (fun z=>quj g (u (qdr g v27 v28 (u3 g))) z (u6 g))))) z v26)))
  qaD g a1 (u (fun z=>qpW g v25 z (u (fun z=>qdj g z v46 (u (qjk g a1 (u (fun z=>fan g l26 l6c l24 l45 l5a lac (u (fun z=>qpi g (u (fun z=>qxs g z a2 a3 a4)) a3 z (u (fun z=>quD g z v30 (u6 g))))) v25 z (u (fun z=>qvb g z v19 v26)))))) (u (qqX g v32 v24)))) (u7 g))) (u (qlf g (u10 g) (u (fun z=>quJ g v22 z (u (fun z=>qhs g z v32 v24)))))) (u (fun z=>qtk g z (u (fun z=>qcj g v30 (u15 g) z (u7 g))) v46))

set_option maxHeartbeats 1000000 in
private theorem qxw: g.T 5 7 8 → g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v8:=u (fun z=>qxu g z a1 a2 a3)
  let v9:=u (qvN g a2)
  let v11:=u (qhx g a3 (u2 g))
  let v12:=u (fun z=>qbH g a2 z a3 (u1 g))
  let v15:=u (fun z=>qxs g z a1 a2 a3)
  let v16:=u (fun z=>qxt g z v15 (u (fun z=>qhC g (u5 g) z (u (fun z=>qxr g z a1 a2 a3)))) a1 v12 v11)
  let v20:=u (fun z=>qne g (u5 g) z v11)
  let v24:=u (fun z=>qvp g v9 z a3)
  let v28:=u (fun z=>qnB g a0 z v20)
  let v30:=u (qbV g a1 (u (fun z=>qvJ g z v24)) (u (fun z=>qeL g z (u (qua g v16)) v28 v8)))
  qaz g v15 a2 (u (fun z=>qoW g z (u (fun z=>qdW g (u8 g) z (u (fun z=>qqx g (u (fun z=>qvf g z v24)) z (u (fun z=>quD g v30 z (u6 g))))))) (u (fun z=>qpb g (u (fun z=>qnM g v12 a1 z (u (fun z=>qmg g z (u5 g) v11)))) z v20)) v8)) (u (fun z=>qnT g z a3 (u1 g) (u (fun z=>qvo g (u (qvX g v30 v28)) z (u (qty g (u (fun z=>qga g a0 z (u9 g))) (u (fun z=>qbR g v30 (u (qfE g (u (fun z=>qeN g v9 z (u11 g) (u3 g))) (u (qug g v16)))) z (u6 g)))))))))

private theorem qxx: g.F 8 9 12 → g.F 3 4 5 → g.F 5 7 8 → g.F 4 7 8 → g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  qjm g (u (qik g a4 a1 (u (fun z=>qnq g z a3 (u3 g) a0)))) (u (fun z=>qlb g (u (fun z=>qko g a4 a1 z (u (fun z=>qdr g z a2 (u3 g) a0)))) z (u2 g))) a5 (u1 g)

set_option maxHeartbeats 1000000 in
private theorem qxy: g.F 2 3 4 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v8:=u (fun z=>qvp g (u (qvN g a1)) z a2)
  let v10:=u (fun z=>qbH g a1 z a2 (u1 g))
  let v11:=u (qhx g a2 (u2 g))
  let v19:=u (fun z=>qhC g (u5 g) z (u (fun z=>qxr g z a0 a1 a2)))
  let v21:=u (fun z=>qxs g z a0 a1 a2)
  let v25:=u (fun z=>qxw g z a0 a1 a2)
  let v28:=u (fun z=>qcy g v10 (u (fun z=>qcn g (u8 g) z (u (fun z=>qiu g v8 z v25 (u3 g))))) z (u (fun z=>qnU g z (u5 g) v11)))
  let v29:=u (fun z=>qxv g v28 z a0 a1 a2)
  let v30:=u (fun z=>qxx g z v29 v25 (u (qua g (u (fun z=>qxt g z v21 v19 a0 v10 v11)))) a0 a2)
  let v32:=u (fun z=>qmZ g (u (fun z=>qgs g a2 z (u1 g))) z (u (fun z=>quj g v30 z (u6 g))))
  let v36:=u (qdW g (u8 g) (u (fun z=>qoW g (u (fun z=>qpi g v21 a1 z v32)) z (u (fun z=>qpb g (u (fun z=>qnM g v10 a0 z (u (fun z=>qmg g z (u5 g) v11)))) z (u (fun z=>qne g (u5 g) z v11)))) (u (fun z=>qxu g z a0 a1 a2)))))
  let v40:=u (fun z=>qlb g (u (fun z=>qbD g a0 v29 z (u (fun z=>qup g z (u (qrN g v28 v36)) (u6 g))))) z (u2 g))
  qiQ g v30 (u (fun z=>qbr g v40 (u (fun z=>qtF g a2 z v19)) z (u7 g))) (u (fun z=>qxl g v36 v40 z v29 (u (fun z=>qbV g a0 (u (fun z=>qvJ g z v8)) z v32)) a0 v8))

set_option maxHeartbeats 1000000 in
private theorem qxz: g.T 4 5 6 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v10:=u (qhx g a2 (u2 g))
  let v13:=u (fun z=>qiT g (u (qkr g (u10 g) a1)) z a2 (u1 g))
  let v14:=u (fun z=>qxy g z a1 a2)
  let v16:=u (fun z=>qjW g v13 (u (qok g (u10 g) v14)) z (u3 g))
  let v17:=u (fun z=>qnS g v16 z (u (fun z=>qne g (u5 g) z v10)))
  let v19:=u (fun z=>qaw g z (u10 g) v14)
  let v23:=u (fun z=>qlb g a0 z (u2 g))
  let v30:=u (fun z=>qur g z (u (fun z=>qpc g z v23 a2 (u1 g))))
  let v34:=u (fun z=>qiX g (u (qvC g (u (fun z=>cap g l05 l56 l69 l9a lae z v23 a2 (u1 g))) v19)) z (u9 g))
  let v41:=u (qjB g v16 (u (fork g l26 l6a lac l27 l78 l8c (u (fun z=>qkP g v19 a1 z (u (qvh g a2)))) (u (fun z=>qfc g (u (fun z=>qb g a0 z (u (fun z=>qkk g (u2 g) z v10)))) z (u (qhC g (u5 g) (u (fun z=>qsZ g v23 a2 z (u (fun z=>qtM g (u (qez g (u (fun z=>qar g v19 v30 z (u (fun z=>qjm g z v23 a2 (u1 g))))) v34 v17)) z (u6 g))))))) (u7 g))) v34)))
  let v45:=u (qcq g (u (qjd g v13 (u (fun z=>qbr g v23 z (u (qvq g v41)) (u7 g))) (u (quZ g v14)))) (u (qiw g (u5 g) (u (fun z=>qaC g v23 a2 z (u19 g))) (u15 g))))
  qkl g v19 v30 (u (fun z=>fan g l25 l5e l27 l78 l8a lae z v34 v17 (u (fun z=>qlB g z (u (qvt g v23 a2)) v41 v45)))) (u (fun z=>qmS g z v23 a2 (u (fun z=>qlc g (u5 g) z v41 v45))))

set_option maxHeartbeats 1000000 in
private theorem qxA: g.F 5 6 14 → g.F 12 13 15 → g.F 10 12 13 → g.T 2 5 7 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v10:=u (fun z=>qiT g (u (qkr g (u10 g) a4)) z a5 (u1 g))
  let v11:=u (fun z=>qxy g z a4 a5)
  let v14:=u (fun z=>qdY g (u8 g) z (u (qut g v10 (u (qkv g (u10 g) v11)))))
  let v16:=u (fun z=>qxz g z a4 a5)
  let v21:=u (qok g (u10 g) v11)
  let v25:=u (qkb g v10 (u2 g) v21)
  let v27:=u (qgj g v14 v16 a0)
  let v31:=u (qlD g (u (fun z=>qiU g v14 v16 z (u (qvh g a5)))) (u (fun z=>qhk g v27 z a2 a1)) (u (qdu g (u (fun z=>qhn g (u (fun z=>qaw g z (u10 g) v11)) z (u (fun z=>qfy g v14 z v16)) a0)) a3)))
  qpS g v27 a5 (u (fun z=>qiw g (u5 g) z (u15 g) (u (qcM g v25 v31)))) (u (fun z=>qec g (u (fun z=>qea g (u11 g) (u (fun z=>qnS g (u (fun z=>qjW g v10 v21 z (u3 g))) z (u (fun z=>qne g (u5 g) z (u (qhx g a5 (u2 g))))))) z (u19 g))) z (u15 g) (u (qet g v25 v31))))

private theorem qxB: g.T 10 14 15 → g.F 1 2 5 → g.T 8 10 14 → g.T 5 10 12 → g.T 5 6 14 → g.F 12 13 15 → g.T 9 10 12 → g.F 10 12 14 → g.F 5 7 8 → g.F 2 4 8 → g.T 4 7 8 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v3:=u (fun z=>qjB g a10 z (u (fun z=>qlB g a2 a0 z a5)))
  qsN g (u (fun z=>qhj g a11 a1 z (u (fun z=>qaU g (u (fun z=>fork g l59 l9a lac l57 l78 l8c z a6 a8 v3)) z (u1 g))))) a3 a9 (u (fun z=>cup g l48 l8c lce lef z (u (qeB g a4 a8 v3)) (u (qlZ g a7 a0))))

private theorem qxC: g.F 1 2 5 → g.T 5 10 12 → g.T 5 6 14 → g.F 12 13 15 → g.T 9 10 12 → g.F 10 12 14 → g.F 5 7 8 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v7:=u (qhx g a8 (u2 g))
  let v10:=u (fun z=>qiT g (u (qkr g (u10 g) a7)) z a8 (u1 g))
  let v11:=u (fun z=>qxy g z a7 a8)
  let v13:=u (fun z=>qjW g v10 (u (qok g (u10 g) v11)) z (u3 g))
  let v24:=u (fun z=>qaw g z (u10 g) v11)
  let v25:=u (fun z=>qxB g z a0 (u (qfA g a2 a6 (u (fun z=>qnS g v13 z (u (fun z=>qne g (u5 g) z v7)))))) a1 a2 a3 a4 a5 a6 (u (fun z=>qdW g (u8 g) z (u (fun z=>qtS g (u (qib g (u10 g) v11)) z (u6 g))))) v13 v24)
  qwe g a0 v24 (u (fun z=>qhM g z a8 (u1 g) v25)) (u (fun z=>qfy g (u (fun z=>qdY g (u8 g) z (u (qut g v10 (u (qkv g (u10 g) v11)))))) z (u (fun z=>qxz g z a7 a8)))) v7 v25

set_option maxHeartbeats 1000000 in
private theorem qxD: g.F 12 13 15 → g.F 10 12 13 → g.F 10 12 14 → g.F 5 7 8 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v8:=u (fun z=>qqa g a5 z a1 (u7 g))
  let v10:=u (fun z=>qgA g (u (fun z=>qbH g a4 z a5 (u1 g))) z a3 (u3 g))
  let v17:=u (fun z=>qiT g (u (qkr g (u10 g) a4)) z a5 (u1 g))
  let v19:=u (qok g (u10 g) (u (fun z=>qxy g z a4 a5)))
  let v22:=u (qkb g v17 (u2 g) v19)
  let v23:=u (fun z=>qxA g z a0 a1 v10 a4 a5)
  let v29:=u (fun z=>qxC g z (u (fun z=>qmE g v23 z a1 (u7 g))) v23 a0 v8 a2 a3 a4 a5)
  let v31:=u (qdu g v29 v10)
  qvo g (u (qfA g v23 a3 (u (fun z=>qnS g (u (fun z=>qjW g v17 v19 z (u3 g))) z (u (fun z=>qne g (u5 g) z (u (qhx g a5 (u2 g))))))))) (u (quY g (u (fun z=>qpT g v29 z (u (fun z=>qaf g (u (fun z=>qnC g (u (fun z=>qxz g z a4 a5)) z a5 (u1 g))) z (u2 g))))) (u (fun z=>qmA g z v8 v31 (u (fun z=>qcM g v22 z (u (fun z=>qel g (u (qmV g v23 a3 (u3 g))) (u15 g) z (u7 g))))))))) (u (qsv g v22 (u (fun z=>qow g v23 v31 z (u6 g)))))

private theorem qxE: g.T 5 6 14 → g.F 5 7 11 → g.T 12 13 15 → g.F 5 7 8 → g.T 4 7 11 → False:= fun a0 a1 a2 a3 a4=>
  qqV g (u (fun z=>qel g (u (qmV g a0 a3 (u3 g))) (u15 g) z (u7 g))) (u (qsv g a4 (u (fun z=>qow g a0 a1 z (u6 g))))) a2

private theorem qxF: g.T 11 12 13 → g.T 5 9 12 → g.F 5 7 11 → g.T 12 13 15 → g.T 9 10 12 → g.F 2 3 5 → g.T 4 7 11 → g.F 3 4 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  qkH g a5 (u (fun z=>qgq g z a1 a7 (u (fun z=>qcq g z a0 a3)))) (u (fun z=>qmA g z a4 a2 (u (fun z=>qcM g a6 z a0)))) (u1 g)

set_option maxHeartbeats 1000000 in
private theorem qxG: g.T 1 2 5 → g.F 9 12 13 → g.T 12 13 15 → g.T 9 10 12 → g.F 5 7 8 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v12:=u (fun z=>qiT g (u (qkr g (u10 g) a5)) z a6 (u1 g))
  let v17:=u (fun z=>qxz g z a5 a6)
  let v22:=u (fun z=>qxy g z a5 a6)
  let v23:=u (qok g (u10 g) v22)
  let v30:=u (qkb g v12 (u2 g) v23)
  let v33:=u (qdu g a0 (u (fun z=>qgA g (u (fun z=>qbH g a5 z a6 (u1 g))) z a4 (u3 g))))
  let v38:=u (fun z=>qxF g z (u (fun z=>qjG g (u (fun z=>qpT g a0 z (u (fun z=>qaf g (u (fun z=>qnC g v17 z a6 (u1 g))) z (u2 g))))) z a1 (u7 g))) v33 a2 a3 (u (fun z=>qqm g (u10 g) z (u (fun z=>quE g v12 z a4)))) v30 (u (quZ g v22)))
  qec g (u (fun z=>qea g (u11 g) (u (fun z=>qnS g (u (fun z=>qjW g v12 v23 z (u3 g))) z (u (fun z=>qne g (u5 g) z (u (qhx g a6 (u2 g))))))) z (u19 g))) (u (qpS g (u (qgj g (u (fun z=>qdY g (u8 g) z (u (qut g v12 (u (qkv g (u10 g) v22)))))) v17 (u (fun z=>qxE g z v33 a2 a4 v30)))) a6 (u (fun z=>qiw g (u5 g) z (u15 g) v38)))) (u15 g) (u (qet g v30 (u (fun z=>qgz g (u (qht g (u13 g) v33)) z v38 (u7 g)))))

set_option maxHeartbeats 1000000 in
private theorem qxH: g.F 10 12 13 → g.F 10 12 14 → g.F 5 7 8 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v11:=u (fun z=>qiT g (u (qkr g (u10 g) a3)) z a4 (u1 g))
  let v14:=u (fun z=>qxy g z a3 a4)
  let v20:=u (quZ g v14)
  let v21:=u (fun z=>qaw g z (u10 g) v14)
  let v24:=u (fun z=>qxD g z a0 a1 a2 a3 a4)
  let v25:=u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z a1)))) z v24)
  let v26:=u (fun z=>qxG g z v25 v24 (u (fun z=>qqa g a4 z a0 (u7 g))) a2 a3 a4)
  let v27:=u (qhn g v21 v26 (u (fun z=>qfy g (u (fun z=>qdY g (u8 g) z (u (qut g v11 (u (qkv g (u10 g) v14)))))) z (u (fun z=>qxz g z a3 a4)))))
  let v31:=u (fun z=>qcq g z (u (fun z=>qel g (u (qmV g v27 a2 (u3 g))) (u15 g) z (u7 g))) v24)
  qdp g (u (qpr g (u (fun z=>qvR g z (u (fun z=>qjd g v11 z v20 v31)) v25)) v21 v26)) (u (fun z=>qkH g (u (fun z=>qqm g (u10 g) z (u (fun z=>quE g v11 z a2)))) (u (fun z=>qgq g z (u (fun z=>qfB g v27 z v25 (u7 g))) v20 v31)) z (u1 g))) (u (qhx g a4 (u2 g)))

private theorem qxI: g.F 1 2 5 → g.T 0 6 9 → g.F 9 10 12 → g.F 10 12 14 → g.F 2 5 6 → g.F 0 1 2 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qdp g (u (qpr g a1 a5 a0)) (u (fun z=>qru g (u (qhn g a5 a0 a4)) z a2 a3)) a6

private theorem qxJ: g.T 5 6 14 → g.F 5 7 11 → g.F 7 8 12 → g.T 12 14 15 → g.F 5 7 8 → g.T 4 7 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  qsv g a5 (u (fun z=>qow g a0 a1 z (u6 g))) (u (qau g (u (qeB g a0 a4 a2)) a3 (u21 g)))

set_option maxHeartbeats 1000000 in
private theorem qxK: g.T 8 10 12 → g.F 5 7 8 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v11:=u (fun z=>qxz g z a2 a3)
  let v15:=u (fun z=>qiT g (u (qkr g (u10 g) a2)) z a3 (u1 g))
  let v16:=u (fun z=>qxy g z a2 a3)
  let v19:=u (fun z=>qdY g (u8 g) z (u (qut g v15 (u (qkv g (u10 g) v16)))))
  let v21:=u (qhx g a3 (u2 g))
  let v23:=u (qok g (u10 g) v16)
  let v24:=u (fun z=>qjW g v15 v23 z (u3 g))
  let v27:=u (qkb g v15 (u2 g) v23)
  let v29:=u (fun z=>qtM g a0 z (u6 g))
  let v31:=u (fun z=>qxH g z v29 a1 a2 a3)
  let v32:=u (fun z=>qhC g (u5 g) z v31)
  let v39:=u (fun z=>qxI g z (u (fun z=>cap g l06 l69 l9a lac lce z a3 v32 v29)) v32 v29 (u (fun z=>qfy g v19 z v11)) (u (fun z=>qaw g z (u10 g) v16)) v21)
  let v41:=u (qdu g v39 (u (fun z=>qgA g (u (fun z=>qbH g a2 z a3 (u1 g))) z a1 (u3 g))))
  let v46:=u (qgj g v19 v11 (u (fun z=>qxJ g z v41 (u (fun z=>qjB g v24 z (u (fun z=>qsI g (u (fun z=>qea g (u11 g) (u (fun z=>qnS g v24 z (u (fun z=>qne g (u5 g) z v21)))) z (u19 g))) z v31)))) (u (qc g a3 v32 v29)) a1 v27)))
  qsv g v27 (u (fork g l59 l9c lcd l57 l7b lbd (u (fun z=>qhe g v19 (u (fun z=>qaq g z (u (fun z=>qlC g (u (fun z=>qpT g v39 z (u (fun z=>qaf g (u (fun z=>qnC g v11 z a3 (u1 g))) z (u2 g))))) z v32 v29)) v21)) z (u (fun z=>qku g (u1 g) z v29)))) (u (fun z=>qmu g v46 (u (fun z=>qtF g a3 z v32)) z (u (qpv g a0 v31)))) v41)) (u (qtL g a0 (u (qlW g v46 a3 v32))))

set_option maxHeartbeats 1000000 in
private theorem qxL: g.F 5 7 8 → g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v10:=u (fun z=>qiT g (u (qkr g (u10 g) a1)) z a2 (u1 g))
  let v11:=u (fun z=>qxy g z a1 a2)
  let v12:=u (qkv g (u10 g) v11)
  let v14:=u (fun z=>qdY g (u8 g) z (u (qut g v10 v12)))
  let v15:=u (fun z=>qxz g z a1 a2)
  let v18:=u (qhx g a2 (u2 g))
  let v19:=u (fun z=>qne g (u5 g) z v18)
  let v20:=u (qok g (u10 g) v11)
  let v22:=u (fun z=>qnS g (u (fun z=>qjW g v10 v20 z (u3 g))) z v19)
  let v27:=u (fun z=>qaw g z (u10 g) v11)
  let v30:=u (fun z=>qxK g z a0 a1 a2)
  let v31:=u (fun z=>qnl g z a0 v22 v30)
  let v32:=u (qaI g v14 v15 v31)
  let v33:=u (fun z=>cap g l01 l12 l25 l56 l6c v27 z (u (fun z=>qfy g v14 z v15)) v31)
  qnT g (u (qaz g v27 a1 (u (fun z=>qgW g z (u (fun z=>qqI g v33 z (u (fun z=>qmD g (u (fun z=>qaP g v12 v15 z (u20 g))) z (u (fun z=>quD g v32 z (u6 g))))))) (u (fun z=>qmo g (u (fun z=>qqQ g v10 v12 z (u (fun z=>qnU g z (u5 g) v18)))) z v19)) v30)))) a2 (u1 g) (u (fun z=>qvo g (u (qvX g v32 v22)) z (u (qsv g (u (qkb g v10 (u2 g) v20)) (u (fun z=>qbR g v32 (u (qht g (u13 g) (u (qdu g v33 (u (fun z=>qgA g (u (fun z=>qbH g a1 z a2 (u1 g))) z a0 (u3 g))))))) z (u6 g)))))))

private theorem qxM: g.T 12 13 15 → g.T 8 9 12 → g.T 11 12 13 → g.T 3 7 9 → g.F 3 4 11 → False:= fun a0 a1 a2 a3 a4=>
  fork g l37 l79 l9c l34 l4b lbc a3 (u (fun z=>qfq g (u23 g) z (u (fun z=>qiQ g a1 z a0)) (u7 g))) a4 (u (fun z=>qcq g z a2 a0))

private theorem qxN: g.T 6 14 15 → g.F 12 13 15 → g.F 10 12 13 → g.F 7 9 10 → g.F 2 5 8 → g.T 2 6 10 → g.T 4 5 8 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qfh g a6 (u (qqD g a5 (u (fun z=>qhk g a0 z a2 a1)) a4)) (u (fun z=>qlc g (u5 g) (u (qiL g a0 (u23 g) a3)) z a1))

set_option maxHeartbeats 1000000 in
private theorem qxO: g.F 1 2 6 → g.F 6 9 10 → False:= fun a0 a1=>
  let v15:=u (qhx g a1 (u2 g))
  let v16:=u (fun z=>qne g (u5 g) z v15)
  let v23:=u (fun z=>qbH g a0 z a1 (u1 g))
  let v24:=u (fun z=>qiT g (u (qkr g (u10 g) a0)) z a1 (u1 g))
  let v25:=u (fun z=>qxy g z a0 a1)
  let v26:=u (qkv g (u10 g) v25)
  let v27:=u (fun z=>qaw g z (u10 g) v25)
  let v30:=u (fun z=>qqQ g v24 v26 z (u (fun z=>qnU g z (u5 g) v15)))
  let v31:=u (fun z=>qkP g v27 a0 z (u (qvh g a1)))
  let v34:=u (fun z=>qxL g z a0 a1)
  let v35:=u (fun z=>qah g v34 z (u9 g))
  let v36:=u (fun z=>qai g z v34 (u9 g))
  let v40:=u (fun z=>qqI g (u (fun z=>qww g v34 v23 v27 z v15)) z v35)
  let v44:=u (fun z=>qdh g (u (qkV g v23 (u (fun z=>qdY g (u8 g) z (u (qut g v24 v26)))) v36)) z v15)
  let v45:=u (fun z=>qtM g (u (fun z=>qwH g v26 v27 v24 (u (fun z=>qgJ g z v34 (u9 g))) v36 v35 (u (fun z=>qdb g a0 z (u11 g) (u3 g))) z v15 v16)) z (u6 g))
  let v52:=u (qhC g (u5 g) (u (fun z=>qlT g (u23 g) v44 z v45)))
  let v55:=u (fun z=>qxM g z (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z v45)))) (u (qiw g (u5 g) (u (fun z=>qS g (u23 g) v44 z (u19 g))) (u15 g))) (u (fun z=>qvO g (u (fun z=>qdn g (u10 g) z (u (fun z=>qcz g z v30 v35)) v36)) z v44)) (u (quZ g v25)))
  let v57:=u (fun z=>qcE g v27 a0 z (u (fun z=>qxN g z v55 v52 v44 v40 v31 v30)))
  let v62:=u (fun z=>qfh g v30 z (u (fun z=>qlB g (u (fan g l26 l6e l25 l58 l8a lae v57 v40 (u (fun z=>qmo g v30 z v16)))) (u (qdA g (u23 g) v44 (u1 g))) z v55)))
  fan g l06 l6a l01 l12 l27 l7a (u (fun z=>cap g l06 l6a lac lcd lde z (u (fun z=>qqD g v31 z v40 v62)) v52 (u7 g))) v27 (u (fun z=>cup g l12 l27 l79 l9b z (u (fun z=>fan g l26 l6e l27 l79 l9a lae v57 z v44 (u1 g))) (u (quG g)))) (u (fun z=>fork g l27 l7a lac l25 l58 l8c z (u (fun z=>qjN g (u (fun z=>qhK g (u13 g) z (u (fun z=>qnf g (u9 g) z v16)))) z v52 (u7 g))) v40 v62))

private theorem qxP: g.F 3 4 5 → g.T 3 6 9 → g.T 5 8 11 → g.F 4 5 6 → g.F 7 9 10 → g.F 6 14 15 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qkD g (u (fun z=>qai g (u (qmH g (u (fun z=>qxO g z a6)) (u (fun z=>qvM g z a4)) (u (fun z=>qcz g z (u (fun z=>qqQ g a1 a0 z (u (fun z=>qnU g z (u5 g) (u (qhx g a6 (u2 g))))))) a2)))) z (u9 g))) (u (fun z=>qpL g (u (fun z=>qgj g (u (fun z=>qdY g (u8 g) z (u (qut g a1 a0)))) a3 z a5)) z a4 (u1 g))) (u3 g)

private theorem qxQ: g.F 4 6 7 → g.F 7 8 10 → g.T 5 7 11 → g.F 6 7 11 → g.T 10 14 15 → False:= fun a0 a1 a2 a3 a4=>
  qty g a2 (u (fun z=>qR g a0 a3 z (u6 g))) (u (qvo g (u (qQ g a0 (u11 g) a1)) a4))

private theorem qxR: g.T 5 7 8 → g.T 3 4 5 → g.F 1 3 6 → g.T 8 12 13 → g.T 2 6 7 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v7:=u (fun z=>qxO g z a6)
  let v9:=u (fun z=>qkf g v7 z (u2 g))
  let v14:=u (qvh g a6)
  let v17:=u (fun z=>qrR g a0 z a3)
  let v26:=u (fun z=>qro g z (u (fun z=>qnQ g v7 a4 z (u (fun z=>qis g z (u (fun z=>fork g l46 l6a lac l47 l78 l8c (u (fun z=>qgV g (u (fun z=>qkv g (u10 g) z a1)) (u (fun z=>qvJ g z (u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qxQ g z (u (fun z=>qnB g a0 z (u (fun z=>qne g (u5 g) z (u (qhx g a6 (u2 g))))))) (u (fun z=>qga g a0 z (u9 g))) (u (qpA g v7 a4)) (u (qvG g v9 a6)))))) z a6)))) z v14)) a5 z v17)) (u9 g))))) a1)
  qaW g (u (qcI g (u (fun z=>qcH g z v9 a6 (u1 g))) a4 v26)) (u (fun z=>fork g l36 l6a lac l37 l78 l8c (u (fun z=>qpa g v26 a2 z v14)) a5 z v17)) (u9 g)

set_option maxHeartbeats 1000000 in
private theorem qxS: g.T 3 6 9 → g.T 8 12 13 → g.T 5 8 11 → g.T 5 6 9 → g.F 7 9 10 → g.F 6 14 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v8:=u (fun z=>qum g z a3)
  let v9:=u (fun z=>qlb g z a3 (u2 g))
  let v10:=u (fun z=>qxO g z a7)
  let v11:=u (fun z=>qvM g z a4)
  let v15:=u (qhx g a7 (u2 g))
  let v17:=u (fun z=>qdf g z a0 (u2 g))
  let v19:=u (fun z=>qxR g z (u (fun z=>qxP g z a0 a2 v9 a4 a5 a7)) v17 a1 v11 a6 a7)
  let v21:=u (fun z=>quE g a0 z v19)
  let v24:=u (qcn g (u8 g) (u (fun z=>qgj g z v9 (u (fun z=>qpL g z (u (fun z=>qkD g v19 z (u3 g))) a4 (u1 g))) a5)))
  let v26:=u (fun z=>qvp g z (u (fun z=>qiu g z v24 v19 (u3 g))) a7)
  let v27:=u (qeA g (u8 g) v26)
  let v34:=u (qvB g (u (fun z=>qvi g (u (fun z=>qwk g v26 v21 v17 z v8)) z (u (fun z=>qdm g z v15 v24 (u (qkU g (u (fun z=>qvk g v26 z v8)) v21)))))))
  qvo g (u (qQ g v27 (u11 g) (u (fun z=>qmp g v34 z (u (fun z=>qne g (u5 g) z v15)))))) (u (qvG g (u (fun z=>qkf g v10 z (u2 g))) a7)) (u (qdc g (u (fun z=>qhr g v34 z (u9 g))) (u (fun z=>qR g v27 (u (qpA g v10 v11)) z (u6 g)))))

private theorem qxT: g.F 5 7 8 → g.F 3 4 9 → g.T 7 11 13 → g.F 4 5 6 → g.T 1 2 9 → g.F 7 9 10 → g.F 6 14 15 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v9:=u (qcn g (u8 g) (u (fun z=>qgj g z a3 (u (fun z=>qpL g z (u (fun z=>qkD g a0 z (u3 g))) a5 (u1 g))) a6)))
  qpw g (u (fun z=>qkv g (u10 g) z (u (fun z=>qkw g z v9 a0 (u3 g))))) a1 (u (fun z=>qdm g z a7 v9 (u (fun z=>qak g (u (fun z=>qnz g a4 z a0 (u3 g))) z a2)))) (u1 g)

private theorem qxU: g.F 3 6 7 → g.F 4 5 6 → g.F 7 9 10 → g.F 6 14 15 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v7:=u (fun z=>qxO g z a4)
  let v8:=u (fun z=>qkf g v7 z (u2 g))
  let v10:=u (fun z=>qvM g z a2)
  let v15:=u (qhx g a4 (u2 g))
  let v17:=u (fun z=>qej g a0 (u (qpA g v7 v10)) z (u6 g))
  let v19:=u (fun z=>qxT g z (u (fun z=>qhS g z a0 (u11 g) (u3 g))) v17 a1 (u (fun z=>qhc g (u (fun z=>qqv g z v7 v10)) z (u (fun z=>qem g v8 z a4)) (u1 g))) a2 a3 v15)
  qvo g (u (qvP g a0 (u (fun z=>qnB g v19 z (u (fun z=>qne g (u5 g) z v15)))))) (u (qvG g v8 a4)) (u (qty g (u (fun z=>qga g v19 z (u9 g))) v17))

private theorem qxV: g.T 5 7 8 → g.T 6 9 12 → g.F 8 10 14 → g.T 3 4 5 → g.T 2 6 7 → g.T 11 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v7:=u (fun z=>qxO g z a6)
  let v9:=u (fun z=>qkf g v7 z (u2 g))
  let v14:=u (fun z=>qga g a0 z (u9 g))
  let v15:=u (fun z=>qnB g a0 z (u (fun z=>qne g (u5 g) z (u (qhx g a6 (u2 g))))))
  let v21:=u (fun z=>qug g z (u (fun z=>qoP g (u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qxQ g z v15 v14 (u (qpA g v7 a4)) (u (qvG g v9 a6)))))) z a6)) a1 z (u (fun z=>qkq g v14 z a5)))))
  qro g (u (fun z=>qcI g (u (fun z=>qcH g z v9 a6 (u1 g))) a4 z (u (fun z=>qaW g z (u (fun z=>cap g l23 l37 l78 l8a lae (u (fun z=>qkG g (u (fun z=>qkv g (u10 g) z a3)) z v21)) z v15 a2)) (u9 g))))) (u (fun z=>qnQ g v7 a4 z (u (fun z=>qis g z (u (fun z=>qM g v21 z v15 a2)) (u9 g))))) a3

set_option maxHeartbeats 1000000 in
private theorem qxW: g.T 5 8 11 → g.T 5 6 9 → g.F 7 9 10 → g.T 11 12 13 → g.F 6 14 15 → g.F 12 13 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v9:=u (fun z=>qlb g z a1 (u2 g))
  let v12:=u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>qxU g z v9 a2 a4 a7)))) z a7 (u1 g))
  let v15:=u (fun z=>qne g (u5 g) z (u (qhx g a7 (u2 g))))
  let v21:=u (fun z=>qkf g (u (fun z=>qxO g z a7)) z (u2 g))
  let v24:=u (fun z=>qxS g v12 z a0 a1 a2 a4 a6 a7)
  let v26:=u (fun z=>qlB g z (u (qvG g v21 a7)) v24 a5)
  let v28:=u (fun z=>qxV g z (u (fun z=>qkm g v21 z (u (qvq g v24)) (u7 g))) v26 (u (fun z=>qxP g z v12 a0 v9 a2 a4 a7)) (u (fun z=>qvM g z a2)) a3 a7)
  let v33:=u (qcn g (u8 g) (u (fun z=>qgj g z v9 (u (fun z=>qpL g z (u (fun z=>qkD g v28 z (u3 g))) a2 (u1 g))) a4)))
  let v36:=u (fun z=>qvp g z (u (fun z=>qiu g z v33 v28 (u3 g))) a7)
  qvB g (u (fun z=>qtr g (u (fun z=>qwk g v36 (u (fun z=>quE g v12 z v28)) (u (fun z=>qdf g z v12 (u2 g))) z (u (fun z=>qum g z a1)))) z (u (fun z=>qhE g z (u (qtV g v36)) (u (fun z=>qlG g (u (fun z=>qhH g z a1 (u20 g))) z v15)) v26)) (u (fun z=>qry g (u (qer g v33 v28 (u3 g))) z v24 a5)))) (u (fun z=>qmp g z (u (fun z=>qQ g (u (qeA g (u8 g) v36)) (u11 g) z v26)) v15))

private theorem qxX: g.T 5 6 9 → g.F 7 9 10 → g.T 11 12 13 → g.F 6 14 15 → g.F 12 13 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v8:=u (fun z=>qxW g z a0 a1 a2 a3 a4 a5 a6)
  qvp g (u (fun z=>qtV g z (u (fun z=>qtQ g z (u (qmD g (u (fun z=>qhH g z a0 (u20 g))) v8)) (u6 g))))) (u (fun z=>qiu g z (u (qcn g (u8 g) (u (fun z=>qgj g z (u (fun z=>qlb g z a0 (u2 g))) (u (fun z=>qup g z v8 (u6 g))) a3)))) (u (fun z=>qah g z v8 (u9 g))) (u3 g))) a6

set_option maxHeartbeats 1000000 in
private theorem qxY: g.F 7 9 10 → g.T 11 12 13 → g.F 6 14 15 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v9:=u (qhx g a5 (u2 g))
  let v11:=u (fun z=>qxO g z a5)
  let v18:=u (fun z=>qvM g z a0)
  let v19:=u (fun z=>qqv g z v11 v18)
  let v22:=u (fun z=>qxX g z a0 a1 a2 a3 (u (fun z=>qrM g (u (fun z=>qjl g v11 z (u (fun z=>qkk g (u2 g) z v9)))) z a4 (u7 g))) a5)
  let v23:=u (fun z=>qpc g z v22 a5 (u1 g))
  let v27:=u (fun z=>qur g z v23)
  let v29:=u (fun z=>qrp g v19 v27 z (u (fun z=>qgX g v22 z (u (fun z=>qgs g a5 z (u1 g))))))
  let v32:=u (fun z=>qwt g z v27)
  let v33:=u (qkl g v19 v27 (u (fun z=>qgg g z (u (fun z=>qkf g v11 z (u2 g))) a5 (u1 g))))
  let v37:=u (fun z=>qgT g v33 z a4 a3)
  let v41:=u (fun z=>qlc g (u5 g) (u (qmS g v33 v22 a5)) z a3)
  let v42:=u (fun z=>qhj g v19 v27 z (u (fun z=>qaU g (u (fun z=>qdp g v29 z v9)) z (u1 g))))
  let v49:=u (fun z=>qok g (u10 g) z (u (fun z=>qjW g (u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>qT g (u (fun z=>qbm g (u (qwc g v27)) z (u (fun z=>qgJ g (u (fun z=>qbt g v23 z (u13 g))) z (u9 g))) (u3 g))) z (u13 g))))) z a5 (u1 g))) z (u (fun z=>qjB g z (u (qbo g v42 v37 (u (fun z=>qiX g (u (fun z=>qml g v11 z v18)) z (u9 g))))) v41)) (u3 g))))
  qsN g v42 v37 (u (fun z=>qdW g (u8 g) z (u (fun z=>qxl g z v22 a3 (u (fun z=>qeI g z (u (fun z=>qnC g z v22 a5 (u1 g))) (u13 g))) (u (qli g v42 v37 v32)) v49 (u (fun z=>qvp g v32 z a5)))))) (u (fun z=>qfu g (u (fun z=>qdt g v29 v49 z (u (fun z=>qmg g z (u5 g) v9)))) z v41))

set_option maxHeartbeats 1000000 in
private theorem qxZ: g.T 4 5 6 → g.F 5 7 8 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v8:=u (fun z=>qxO g z a4)
  let v11:=u (qhx g a4 (u2 g))
  let v16:=u (fun z=>qlb g a0 z (u2 g))
  let v18:=u (fun z=>qpc g z v16 a4 (u1 g))
  let v20:=u (fun z=>qeA g (u8 g) z (u (fun z=>qng g (u (fun z=>qfi g a0 z (u13 g))) z (u13 g))))
  let v21:=u (fun z=>qfe g v18 z (u13 g))
  let v22:=u (fun z=>qur g z v18)
  let v24:=u (fun z=>qqv g z v8 v21)
  let v27:=u (qkl g v24 v22 (u (fun z=>qgg g z (u (fun z=>qkf g v8 z (u2 g))) a4 (u1 g))))
  let v28:=u (fun z=>qrp g v24 v22 z (u (fun z=>qgX g v16 z (u (fun z=>qgs g a4 z (u1 g))))))
  let v31:=u (fun z=>qgT g v27 z a3 a2)
  let v35:=u (fun z=>qlc g (u5 g) (u (qmS g v27 v16 a4)) z a2)
  let v38:=u (fun z=>qhj g v24 v22 z (u (fun z=>qaU g (u (fun z=>qdp g v28 z v11)) z (u1 g))))
  let v44:=u (fun z=>qok g (u10 g) z (u (fun z=>qjW g (u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>qT g (u (fun z=>qbm g (u (qwc g v22)) z a1 (u3 g))) z (u13 g))))) z a4 (u1 g))) z (u (fun z=>qjB g z (u (qbo g v38 v31 (u (fun z=>qiX g (u (fun z=>qml g v8 z v21)) z (u9 g))))) v35)) (u3 g))))
  qsN g v38 v31 (u (fun z=>qdW g (u8 g) z (u (fun z=>qxl g z v16 a2 (u (fun z=>qeI g z a0 (u13 g))) (u (qli g v38 v31 v20)) v44 (u (fun z=>qvp g v20 z a4)))))) (u (fun z=>qfu g (u (fun z=>qdt g v28 v44 z (u (fun z=>qmg g z (u5 g) v11)))) z v35))

private theorem qya: g.T 8 12 13 → g.T 4 5 8 → g.T 3 6 9 → g.T 1 3 4 → g.T 5 8 11 → g.T 7 8 12 → g.F 3 5 6 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v11:=u (fun z=>qeq g z a3 (u (fun z=>qjW g a2 z (u (fun z=>qjB g z a5 a0)) (u3 g))))
  qep g (u (fun z=>qqk g (u (fun z=>qcH g z (u (fun z=>qkf g (u (fun z=>qxO g z a8)) z (u2 g))) a8 (u1 g))) v11 z a6)) (u (fun z=>fork g l36 l6a lac l35 l58 l8c (u (fun z=>qpa g v11 (u (fun z=>qdf g z a2 (u2 g))) z (u (qvh g a8)))) a7 z (u (fun z=>qfh g a1 z a0)))) a4

private theorem qyb: g.T 3 6 9 → g.T 1 3 4 → g.F 3 4 5 → g.T 7 8 12 → g.T 5 6 14 → g.F 3 5 6 → g.F 5 7 8 → g.F 12 13 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v6:=u (fun z=>qup g a4 z (u6 g))
  let v8:=u (fun z=>qkf g (u (fun z=>qxO g z a9)) z (u2 g))
  let v11:=u (qhx g a9 (u2 g))
  let v13:=u (fun z=>qne g (u5 g) z v11)
  let v14:=u (fun z=>qqQ g a0 a2 z (u (fun z=>qnU g z (u5 g) v11)))
  let v19:=u (fun z=>qlB g z (u (qvG g v8 a9)) (u (fun z=>qya g z v14 a0 a1 v6 a3 a5 a8 a9)) a7)
  qeq g (u (fun z=>qqk g (u (fun z=>qcH g z v8 a9 (u1 g))) z (u (fun z=>qep g z (u (fun z=>qme g (u (fun z=>qqm g (u10 g) z (u (fun z=>quE g a0 z a6)))) z (u (fun z=>qmo g v14 z v13)) v19)) v6)) a5)) a1 (u (fun z=>qjW g a0 z (u (fun z=>qnS g z (u (fun z=>qfA g a4 a6 z v19)) v13)) (u3 g)))

private theorem qyc: g.F 3 6 9 → g.T 5 8 11 → g.T 4 5 7 → g.F 1 4 6 → g.F 4 5 6 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v9:=u (fun z=>qiT g z a0 a5 (u1 g))
  let v10:=u (fun z=>qgZ g (u10 g) v9 z a4)
  qu g (u (fun z=>qsM g z v9 (u (fun z=>qiv g z v10 a2)) a3)) (u (fun z=>qsD g z (u (fun z=>qcn g (u8 g) z a2)) (u (fun z=>qcz g v10 z a1)) (u (fun z=>qnU g z (u5 g) (u (qhx g a5 (u2 g))))))) (u (fun z=>qgU g a0 z a5)) (u1 g)

private theorem qyd: g.F 3 4 5 → g.T 3 6 9 → g.T 7 8 12 → g.T 5 6 14 → g.F 4 5 6 → g.F 5 7 8 → g.F 12 13 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qyb g a1 (u (fun z=>qdH g (u (fun z=>qxO g z a8)) z a0 a4)) a0 a2 a3 (u (fun z=>qum g z (u (fun z=>qnC g a4 z a8 (u1 g))))) a5 a6 a7 a8

set_option maxHeartbeats 1000000 in
private theorem qye: g.T 4 6 9 → g.F 4 5 6 → g.F 5 7 8 → g.F 6 14 15 → g.F 12 13 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v7:=u (fun z=>qxO g z a6)
  let v8:=u (fun z=>qkf g v7 z (u2 g))
  let v12:=u (qhx g a6 (u2 g))
  let v15:=u (qvh g a6)
  let v17:=u (fun z=>qvJ g z a0)
  let v18:=u (fun z=>qiu g a0 z a2 (u3 g))
  let v19:=u (fun z=>qcn g (u8 g) z v18)
  let v21:=u (fun z=>qgj g v19 a1 z a3)
  let v23:=u (fun z=>qup g v21 z (u6 g))
  let v24:=u (fun z=>qyc g z v23 v18 (u (fun z=>qca g z a0 (u2 g))) a1 a6)
  let v26:=u (fun z=>qyd g z v24 (u (qoS g (u (fun z=>qiU g v19 a1 z v15)) a5 a2)) v21 a1 a2 a4 a5 a6)
  let v28:=u (fun z=>qfU g v26 z v23)
  let v37:=u (fun z=>qqg g (u (fun z=>qhc g (u (fun z=>qlz g z v7 (u (fun z=>qim g z v26 v18)) v17)) z (u (fun z=>qem g v8 z a6)) (u1 g))) (u (fun z=>qoB g (u (fun z=>qsx g (u (fun z=>qcH g z v8 a6 (u1 g))) z (u (fun z=>qjs g z v26 v18)) v17)) z (u (fun z=>quE g v24 z a2)))) z (u (fun z=>qnU g z (u5 g) v12)))
  qlB g (u (cap g l24 l45 l58 l8a lae v19 v28 (u (fun z=>qrY g v37 z (u (fun z=>qne g (u5 g) z v12)))))) (u (qvG g v8 a6)) (u (qiG g v37 (u (qrO g (u (fun z=>qgV g (u (fun z=>qkv g (u10 g) z v26)) v17 z v15)) a5 v28)))) a4

set_option maxHeartbeats 1000000 in
private theorem qyf: g.F 5 7 8 → g.T 11 12 13 → g.F 6 14 15 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v12:=u (qhx g a5 (u2 g))
  let v14:=u (fun z=>qxO g z a5)
  let v21:=u (fun z=>qxZ g z a0 a3 a4 a5)
  let v22:=u (fun z=>qnC g v21 z a5 (u1 g))
  let v24:=u (fun z=>qum g z v22)
  let v26:=u (fun z=>qvp g z (u (fun z=>qye g z v21 a0 a2 a3 (u (fun z=>qrM g (u (fun z=>qjl g v14 z (u (fun z=>qkk g (u2 g) z v12)))) z a4 (u7 g))) a5)) a5)
  let v28:=u (qeA g (u8 g) v26)
  let v36:=u (fun z=>qsc g z (u (fun z=>qqa g a5 z a4 (u7 g))) (u (qcT g (u8 g) v26)) (u (fun z=>qfn g (u (fun z=>qs g (u (fun z=>qhH g z v22 (u20 g))) z (u (fun z=>qtQ g (u (qtV g v26)) z (u6 g))))) z a1)))
  let v37:=u (fun z=>qpw g (u (fun z=>qt g (u10 g) z (u (fun z=>qkh g z v28 (u11 g) (u3 g))))) z v36 (u1 g))
  let v39:=u (fun z=>qly g v37 z a0 (u3 g))
  let v48:=u (qvB g (u (fun z=>qvi g (u (fun z=>qwk g v26 v39 (u (fun z=>qdf g z (u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>qhS g v37 z (u11 g) (u3 g))))) z a5 (u1 g))) (u2 g))) z v24)) z v36)))
  qvo g (u (qQ g v28 (u11 g) (u (fun z=>qmp g v48 z (u (fun z=>qne g (u5 g) z v12)))))) (u (qvG g (u (fun z=>qkf g v14 z (u2 g))) a5)) (u (qdc g (u (fun z=>qhr g v48 z (u9 g))) (u (fun z=>qR g v28 (u (qht g (u13 g) (u (qkU g (u (fun z=>qvk g v26 z v24)) v39)))) z (u6 g)))))

private theorem qyg: g.F 4 6 7 → g.T 5 7 8 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v8:=u (qhx g a4 (u2 g))
  let v10:=u (fun z=>qnB g a1 z (u (fun z=>qne g (u5 g) z v8)))
  let v12:=u (fun z=>qxO g z a4)
  let v14:=u (qvG g (u (fun z=>qkf g v12 z (u2 g))) a4)
  quy g (u (fun z=>cap g l24 l4a lac lcd lde z (u (fun z=>qvQ g z a0 (u (fun z=>qrR g a1 z (u (fun z=>qlB g (u (qQ g a0 (u11 g) v10)) v14 z a2)))))) a3 (u7 g))) (u (fun z=>p30 g l49 l9a lab (u (fun z=>cap g l24 l49 l9b lbd lde (u (fun z=>qhq g z (u (fun z=>qpA g v12 z (u (fun z=>qxQ g a0 v10 (u (fun z=>qga g a1 z (u9 g))) z v14)))) (u11 g) (u3 g))) z (u (quL g)) (u6 g))) z v8))

private theorem qyh: g.T 8 12 13 → g.F 8 12 14 → g.T 3 4 5 → g.F 1 3 6 → g.T 5 7 8 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  cap g l26 l67 l78 l8c lce (u (fun z=>qxR g a4 a2 a3 a0 z a5 a6)) (u11 g) (u (fun z=>qrR g a4 z a0)) a1

set_option maxHeartbeats 1000000 in
private theorem qyi: g.T 3 6 9 → g.T 5 7 8 → g.F 5 7 9 → g.T 11 12 13 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v11:=u (qhx g a6 (u2 g))
  let v16:=u (fun z=>qxO g z a6)
  let v17:=u (fun z=>qkf g v16 z (u2 g))
  let v18:=u (qvG g v17 a6)
  let v23:=u (fun z=>qrM g (u (fun z=>qjl g v16 z (u (fun z=>qkk g (u2 g) z v11)))) z a5 (u7 g))
  let v26:=u (fun z=>qcR g a0 z (u (fun z=>qai g z a1 (u9 g))) a2)
  let v32:=u (fun z=>qyh g z (u (fun z=>qnA g (u (qrO g (u (fun z=>qgV g (u (fun z=>qkv g (u10 g) z v26)) (u (fun z=>qvJ g z (u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qyg g z a1 a4 a5 a6)))) z a6)))) z (u (qvh g a6)))) v23 (u (fun z=>qfU g v26 z (u (fun z=>qah g a1 z (u9 g))))))) z (u (qlZ g (u (fun z=>qsr g a5 z (u19 g))) v18)))) v26 (u (fun z=>qdf g z a0 (u2 g))) a1 v23 a6)
  let v34:=u (fun z=>qlB g z v18 v32 a4)
  qxV g a1 (u (fun z=>qkm g v17 z (u (qvq g v32)) (u7 g))) v34 v26 (u (fun z=>qvS g z (u (fun z=>qnB g a1 z (u (fun z=>qne g (u5 g) z v11)))) v34)) a3 a6

private theorem qyj: g.T 11 12 13 → g.F 6 14 15 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v10:=u (qhx g a4 (u2 g))
  let v13:=u (fun z=>qdh g z (u (fun z=>qxY g z a0 a1 a2 a3 a4)) v10)
  let v14:=u (fun z=>qyf g z a0 a1 a2 a3 a4)
  let v18:=u (fun z=>qyi g z v14 v13 a0 a2 a3 a4)
  let v22:=u (qki g (u10 g) (u (fun z=>qiT g z v18 a4 (u1 g))))
  qrR g v14 (u (qjH g (u (fun z=>qaY g (u (fun z=>qoC g (u (fun z=>qW g (u10 g) z (u (fun z=>qfk g z v14 (u9 g))) v13)) z (u (fun z=>qgU g v18 z a4)))) z a3 (u7 g))) v22 (u11 g))) (u (fun z=>qlB g (u (qvP g v22 (u (fun z=>qnB g v14 z (u (fun z=>qne g (u5 g) z v10)))))) (u (qvG g (u (fun z=>qkf g (u (fun z=>qxO g z a4)) z (u2 g))) a4)) z a2))

set_option maxHeartbeats 1000000 in
private theorem qyk: g.F 6 14 15 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v11:=u (qhx g a3 (u2 g))
  let v16:=u (fun z=>qyj g z a0 a1 a2 a3)
  let v17:=u (fun z=>qel g z (u15 g) v16 (u7 g))
  let v18:=u (fun z=>qiw g (u5 g) z (u15 g) v16)
  let v22:=u (fun z=>qS g (u23 g) z v18 (u19 g))
  let v30:=u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qve g z v17)))) z a3)
  let v35:=u (fun z=>qkv g (u10 g) z (u (fun z=>qcR g (u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>quI g z v17)))) z a3 (u1 g))) z (u (fun z=>qai g z (u (fun z=>qye g v30 (u (fun z=>qlb g z (u (fun z=>qaC g z a3 v18 (u19 g))) (u2 g))) z a0 a1 (u (fun z=>qrM g (u (fun z=>qjl g (u (fun z=>qxO g z a3)) z (u (fun z=>qkk g (u2 g) z v11)))) z a2 (u7 g))) a3)) (u9 g))) (u (fun z=>qdh g z v22 v11)))))
  qis g (u (fun z=>qeb g v35 z (u (fun z=>qjx g z v22 v11)) (u (fun z=>qbe g (u3 g) z v17)))) (u (fun z=>qdO g (u (fun z=>qeT g v35 (u (fun z=>qvJ g z v30)) z a0)) z (u3 g) v17)) (u9 g)

private theorem qyl: g.F 11 12 13 → g.T 5 7 8 → g.T 6 14 15 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  qA g (u (fun z=>qga g a1 z (u9 g))) (u (fun z=>qgz g (u (qpA g (u (fun z=>qxO g z a3)) (u (fun z=>qeH g z (u11 g) (u3 g) (u (fun z=>qel g z (u15 g) a0 (u7 g))))))) z a0 (u7 g))) (u (qec g (u (fun z=>qea g (u11 g) (u (fun z=>qnB g a1 z (u (fun z=>qne g (u5 g) z (u (qhx g a3 (u2 g))))))) z (u19 g))) (u (qpS g a2 a3 (u (fun z=>qiw g (u5 g) z (u15 g) a0)))) (u15 g)))

private theorem qym: g.F 8 9 14 → g.T 5 7 8 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v9:=u (fun z=>qyk g z a2 a3 a4)
  let v13:=u (qhx g a4 (u2 g))
  let v15:=u (fun z=>qxO g z a4)
  let v19:=u (fun z=>qeH g z (u11 g) (u3 g) a0)
  let v24:=u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>quI g z a0)))) z a4 (u1 g))
  qiL g v9 (u23 g) (u (fun z=>qdh g (u (fun z=>qyi g v24 a1 z (u (fun z=>qyl g z a1 v9 a4)) a2 a3 a4)) z v13)) (u (fun z=>qlc g (u5 g) z (u (fun z=>qxR g a1 (u (fun z=>qqQ g v24 z (u (fun z=>qcz g (u (fun z=>qmH g v15 v19 z (u (fun z=>qai g z a1 (u9 g))))) z (u (fun z=>qah g a1 z (u9 g))))) (u (fun z=>qnU g z (u5 g) v13)))) (u (fun z=>qdf g z v24 (u2 g))) z v19 (u (fun z=>qrM g (u (fun z=>qjl g v15 z (u (fun z=>qkk g (u2 g) z v13)))) z a3 (u7 g))) a4)) a2))

private theorem qyn: g.T 2 6 7 → g.F 7 11 13 → g.T 8 12 13 → g.T 5 7 8 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v8:=u (fun z=>qxO g z a5)
  let v16:=u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>qej g z (u (qpA g v8 a0)) a1 (u6 g))))) z a5 (u1 g))
  qxR g a3 (u (fun z=>qqQ g v16 z (u (fun z=>qcz g (u (fun z=>qmH g v8 a0 z (u (fun z=>qai g z a3 (u9 g))))) z (u (fun z=>qah g a3 z (u9 g))))) (u (fun z=>qnU g z (u5 g) (u (qhx g a5 (u2 g))))))) (u (fun z=>qdf g z v16 (u2 g))) a2 a0 a4 a5

private theorem qyo: g.T 5 7 8 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v7:=u (fun z=>qyk g z a1 a2 a3)
  let v8:=u (qfw g (u (fun z=>qgs g a3 z (u1 g))) v7)
  let v9:=u (qhx g a3 (u2 g))
  let v16:=u (fun z=>qym g z a0 a1 a2 a3)
  let v18:=u (fun z=>qry g v16 v8 z a1)
  let v21:=u (fun z=>qyn g z (u (fun z=>qty g (u (fun z=>qga g a0 z (u9 g))) z (u (qvF g v16 v8)))) v18 a0 (u (fun z=>qrM g (u (fun z=>qjl g (u (fun z=>qxO g z a3)) z (u (fun z=>qkk g (u2 g) z v9)))) z a2 (u7 g))) a3)
  let v25:=u (fun z=>qyi g z a0 (u (fun z=>qdh g z (u (qvM g v21)) v9)) (u (fun z=>qyl g z a0 v7 a3)) a1 a2 a3)
  qjH g (u (fun z=>qaY g (u (fun z=>qoC g (u (fun z=>quN g z v21)) z (u (fun z=>qgU g v25 z a3)))) z a2 (u7 g))) (u (qki g (u10 g) (u (fun z=>qiT g z v25 a3 (u1 g))))) (u11 g) (u (fun z=>qrR g a0 z v18))

private theorem qyp: g.F 2 3 4 → g.F 5 7 11 → g.F 3 4 9 → g.T 2 3 5 → g.T 9 10 11 → False:= fun a0 a1 a2 a3 a4=>
  qdm g (u (fun z=>qpw g a0 a2 z (u1 g))) a4 (u (qcn g (u8 g) (u (qrL g a0 a3)))) a1

set_option maxHeartbeats 1000000 in
private theorem qyq: g.F 3 6 9 → g.F 2 3 9 → g.F 6 8 12 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v10:=u (fun z=>qyo g z a3 a4 a5)
  let v11:=u (fun z=>qxZ g z v10 a3 a4 a5)
  let v12:=u (fun z=>qnC g v11 z a5 (u1 g))
  let v13:=u (fun z=>qhH g z v12 (u20 g))
  let v16:=u (fun z=>qkf g (u (fun z=>qxO g z a5)) z (u2 g))
  let v22:=u (fun z=>qgU g a0 z a5)
  let v23:=u (fun z=>qiT g z a0 a5 (u1 g))
  let v26:=u (fun z=>qci g z v23 (u (fun z=>qdv g z v12 (u2 g))))
  let v27:=u (qki g (u10 g) v23)
  let v32:=u (fun z=>qtR g (u (qkC g (u10 g) v23)) z (u6 g))
  let v41:=u (fun z=>qyp g z (u (qfK g (u (fun z=>qsB g (u (fun z=>qu g z a1 v22 (u1 g))) v23 z (u (fun z=>qop g z v13 v32)))) (u (fun z=>qnz g (u (fun z=>qhc g (u (fun z=>qed g z (u10 g) v26)) z (u (fun z=>qem g v16 z a5)) (u1 g))) z v10 (u3 g))))) (u (fun z=>qhS g z v27 (u11 g) (u3 g))) v26 (u (qhx g a5 (u2 g))))
  qbB g (u (fun z=>qyc g a0 (u (fun z=>qmD g v13 z v32)) (u (fun z=>qkw g (u (qkv g (u10 g) v41)) z v10 (u3 g))) z v11 a5)) (u (fun z=>qaG g (u (fun z=>qeA g (u8 g) z (u (fun z=>qkh g (u (qt g (u10 g) v41)) z (u11 g) (u3 g))))) z a2 (u (fun z=>qgI g (u (qjH g (u (fun z=>qaY g (u (fun z=>qoC g a1 z v22)) z a4 (u7 g))) v27 (u11 g))) z (u (qlZ g (u (fun z=>qsr g a4 z (u19 g))) (u (qvG g v16 a5)))))))) v32

private theorem qyr: g.F 3 4 5 → g.T 3 6 9 → g.T 8 12 13 → g.F 4 5 6 → g.F 5 7 8 → g.F 12 13 15 → g.T 6 10 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v7:=u (qoS g (u (fun z=>qiU g (u (fun z=>qcn g (u8 g) z (u (fun z=>qkw g a0 z a4 (u3 g))))) a3 z (u (qvh g a7)))) a6 a4)
  qok g (u10 g) (u (fun z=>qbD g z a0 a3 (u (fun z=>qyd g a0 a1 v7 z a3 a4 a5 a6 a7)))) (u (fun z=>qjW g a1 z (u (fun z=>qjB g z v7 a2)) (u3 g)))

private theorem qys: g.T 4 5 7 → g.T 3 4 5 → g.T 3 5 7 → g.T 8 12 13 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v8:=u (qhx g a5 (u2 g))
  let v10:=u (fun z=>qxO g z a5)
  let v14:=u (fun z=>qkf g v10 z (u2 g))
  let v26:=u (fun z=>qvJ g z (u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qng g a0 z (u13 g))))) z a5)))
  qqg g (u (fun z=>qhc g (u (fun z=>qlz g z v10 (u (fun z=>qim g z a1 a0)) v26)) z (u (fun z=>qem g v14 z a5)) (u1 g))) (u (fun z=>qoB g (u (fun z=>qsx g (u (fun z=>qcH g z v14 a5 (u1 g))) z (u (fun z=>qjs g z a1 a0)) v26)) z a2)) (u (fun z=>qiG g z (u (qrO g (u (fun z=>qgV g (u (fun z=>qkv g (u10 g) z a1)) v26 z (u (qvh g a5)))) (u (fun z=>qrM g (u (fun z=>qjl g v10 z (u (fun z=>qkk g (u2 g) z v8)))) z a4 (u7 g))) (u (fun z=>qxk g a1 z (u (fun z=>qcn g (u8 g) z a0)) (u (fun z=>qqa g a5 z a4 (u7 g))) a5)))) a3)) (u (fun z=>qnU g z (u5 g) v8))

private theorem qyt: g.F 2 6 7 → g.T 8 12 13 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v6:=u (fun z=>qyo g z a2 a3 a4)
  let v7:=u (fun z=>qxZ g z v6 a2 a3 a4)
  let v8:=u (fun z=>qnC g v7 z a4 (u1 g))
  let v11:=u (fun z=>qum g z v8)
  let v12:=u (qhx g a4 (u2 g))
  let v19:=u (fun z=>qyq g z (u (fun z=>quN g z a0)) (u (fun z=>qiD g (u (fun z=>qhH g z v8 (u20 g))) z a1)) a2 a3 a4)
  let v21:=u (fun z=>quE g v19 z v6)
  let v23:=u (fun z=>qys g z (u (fun z=>qyr g z v19 a1 v7 v6 a2 (u (fun z=>qrM g (u (fun z=>qjl g (u (fun z=>qxO g z a4)) z (u (fun z=>qkk g (u2 g) z v12)))) z a3 (u7 g))) a4)) v21 a1 a3 a4)
  let v25:=u (fun z=>qvp g z (u (fun z=>qiu g z v23 v6 (u3 g))) a4)
  qdm g (u (qvi g (u (fun z=>qwk g v25 v21 (u (fun z=>qdf g z v19 (u2 g))) z v11)) (u (fun z=>qhq g z a0 (u11 g) (u3 g))))) v12 v23 (u (qkU g (u (fun z=>qvk g v25 z v11)) v21))

set_option maxHeartbeats 1000000 in
private theorem qyu: g.F 4 5 7 → g.F 2 3 4 → g.T 8 9 14 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v11:=u (qfw g (u (fun z=>qgs g a5 z (u1 g))) (u (fun z=>qyk g z a3 a4 a5)))
  let v12:=u (fun z=>qry g a2 v11 z a3)
  let v15:=u (fun z=>qyo g z a3 a4 a5)
  let v17:=u (fun z=>qnC g (u (fun z=>qxZ g z v15 a3 a4 a5)) z a5 (u1 g))
  let v20:=u (qvF g a2 v11)
  let v24:=u (fun z=>qvp g z (u (fun z=>qiu g z a0 v15 (u3 g))) a5)
  let v27:=u (fun z=>qR g (u (qeA g (u8 g) v24)) (u (qpA g (u (fun z=>qxO g z a5)) (u (fun z=>qyt g z v12 a3 a4 a5)))) z (u6 g))
  let v30:=u (fun z=>qdm g z (u (qhx g a5 (u2 g))) a0 (u (fun z=>qty g z v27 v20)))
  let v31:=u (fun z=>qhr g z (u (fun z=>qdc g z v27 v20)) (u9 g))
  qnD g (u (fun z=>qvi g z (u (fun z=>qvB g z v31)) v30)) v24 (u (fun z=>qoB g z (u (fun z=>qvk g v24 z (u (fun z=>qum g z v17)))) (u (fun z=>qly g (u (fun z=>qpw g a1 z v30 (u1 g))) z v15 (u3 g))))) (u (fun z=>qdf g z (u (fun z=>qyq g z (u (fun z=>qhX g (u10 g) z v31 (u3 g))) (u (fun z=>qiD g (u (fun z=>qhH g z v17 (u20 g))) z v12)) a3 a4 a5)) (u2 g)))

private theorem qyv: g.T 3 4 5 → g.T 8 9 14 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v7:=u (fun z=>qyu g z (u (fun z=>qkv g (u10 g) z a0)) a1 a2 a3 a4)
  qmM g (u (fun z=>qhm g a0 z v7)) (u (fun z=>qys g v7 a0 z (u (fun z=>qry g a1 (u (qfw g (u (fun z=>qgs g a4 z (u1 g))) (u (fun z=>qyk g z a2 a3 a4)))) z a2)) a3 a4)) v7

set_option maxHeartbeats 1000000 in
private theorem qyw: g.T 8 9 14 → g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v9:=u (fun z=>qyo g z a1 a2 a3)
  let v10:=u (fun z=>qxZ g z v9 a1 a2 a3)
  let v12:=u (fun z=>qhH g z (u (fun z=>qnC g v10 z a3 (u1 g))) (u20 g))
  let v16:=u (qhx g a3 (u2 g))
  let v22:=u (fun z=>qry g a0 (u (qfw g (u (fun z=>qgs g a3 z (u1 g))) (u (fun z=>qyk g z a1 a2 a3)))) z a1)
  let v24:=u (fun z=>qyv g z a0 a1 a2 a3)
  let v26:=u (fun z=>qyr g v24 z v22 v10 v9 a1 (u (fun z=>qrM g (u (fun z=>qjl g (u (fun z=>qxO g z a3)) z (u (fun z=>qkk g (u2 g) z v16)))) z a2 (u7 g))) a3)
  let v28:=u (fun z=>qiT g z v26 a3 (u1 g))
  qmD g v12 (u (qcz g (u (fun z=>qgZ g (u10 g) v28 z v10)) (u (fun z=>qsD g (u (fun z=>qyq g v26 z (u (fun z=>qiD g v12 z v22)) a1 a2 a3)) (u (fun z=>qcn g (u8 g) z (u (fun z=>qkw g v24 z v9 (u3 g))))) z (u (fun z=>qnU g z (u5 g) v16)))))) (u (fun z=>qtR g (u (qkC g (u10 g) v28)) z (u6 g)))

set_option maxHeartbeats 1000000 in
private theorem qyx: g.F 12 13 15 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v10:=u (qhx g a2 (u2 g))
  let v12:=u (fun z=>qxO g z a2)
  let v20:=u (fun z=>qyo g z a0 a1 a2)
  let v21:=u (fun z=>qxZ g z v20 a0 a1 a2)
  let v25:=u (fun z=>qyw g z a0 a1 a2)
  let v32:=u (fun z=>qcn g (u8 g) z (u (fun z=>qer g z v20 (u3 g) v25)))
  let v33:=u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>quI g z v25)))) z a2 (u1 g))
  let v36:=u (qlD g (u (fun z=>qiU g v32 v21 z (u (qvh g a2)))) (u (fun z=>qrM g (u (fun z=>qjl g v12 z (u (fun z=>qkk g (u2 g) z v10)))) z a1 (u7 g))) (u (qdu g (u (fun z=>qjy g z v12 (u (fun z=>qdv g z (u (fun z=>qnC g v21 z a2 (u1 g))) (u2 g))))) (u (fun z=>qce g z v20 (u3 g) v25)))))
  let v39:=u (qok g (u10 g) (u (fun z=>qbD g z (u (fun z=>qxk g z (u (fun z=>qdM g v32 z (u (fun z=>qnU g z (u5 g) v10)) v25)) v32 (u (fun z=>qqa g a2 z a1 (u7 g))) a2)) v21 (u (fun z=>qmV g z v20 (u3 g) v25)))))
  let v41:=u (qkb g v33 (u2 g) v39)
  qpS g (u (fun z=>qyk g z a0 a1 a2)) a2 (u (fun z=>qiw g (u5 g) z (u15 g) (u (qcM g v41 v36)))) (u (fun z=>qec g (u (fun z=>qea g (u11 g) (u (fun z=>qnS g (u (fun z=>qjW g v33 v39 z (u3 g))) z (u (fun z=>qne g (u5 g) z v10)))) z (u19 g))) z (u15 g) (u (qet g v41 v36))))

set_option maxHeartbeats 1000000 in
private theorem qyy: g.F 4 5 6 → g.F 2 3 5 → g.T 3 6 9 → g.T 2 5 7 → g.F 5 6 14 → g.F 2 4 5 → g.F 3 4 5 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v9:=u (fun z=>qxO g z a8)
  let v10:=u (fun z=>qkf g v9 z (u2 g))
  let v14:=u (fun z=>qyx g z a7 a8)
  let v15:=u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a7 z (u19 g))))))) z v14)
  let v21:=u (fun z=>qfy g a5 z a0)
  let v23:=u (fun z=>qbD g z a6 a0 a4)
  let v26:=u (qok g (u10 g) v23)
  let v28:=u (qdu g (u (fun z=>qjy g z v9 v21)) a3)
  let v31:=u (qkb g a2 (u2 g) v26)
  qpS g (u (qgj g a5 a0 a4)) a8 (u (fun z=>qiw g (u5 g) z (u15 g) (u (fun z=>qxF g z (u (fun z=>qjG g (u (fun z=>qrm g v21 z v10)) z v15 (u7 g))) v28 v14 (u (fun z=>qqa g a8 z a7 (u7 g))) a1 v31 (u (quZ g v23)))))) (u (fun z=>qec g (u (fun z=>qea g (u11 g) (u (fun z=>qnS g (u (fun z=>qjW g a2 v26 z (u3 g))) z (u (fun z=>qne g (u5 g) z (u (qhx g a8 (u2 g))))))) z (u19 g))) z (u15 g) (u (qet g v31 (u (qjQ g (u (fun z=>qnC g a0 z a8 (u1 g))) (u (fun z=>qkm g v10 z v15 (u7 g))) v28))))))

set_option maxHeartbeats 1000000 in
private theorem qyz: g.F 8 9 14 → g.T 4 5 7 → g.F 3 4 5 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v16:=u (fun z=>qai g a1 z (u9 g))
  let v17:=u (fun z=>qxO g z a4)
  let v22:=u (fun z=>qyx g z a3 a4)
  let v24:=u (fun z=>qkm g (u (fun z=>qkf g v17 z (u2 g))) z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a3 z (u19 g))))))) z v22)) (u7 g))
  let v32:=u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>quI g z a0)))) z a4 (u1 g))
  let v36:=u (fun z=>qlb g (u (fun z=>qyy g z (u (fun z=>qqm g (u10 g) z (u (fun z=>quE g v32 z v16)))) v32 (u (fun z=>qce g z v16 (u3 g) a0)) (u (fun z=>qmV g z v16 (u3 g) a0)) (u (fun z=>qcn g (u8 g) z a1)) a2 a3 a4)) z (u2 g))
  let v37:=u (fun z=>qpc g z v36 a4 (u1 g))
  let v41:=u (qiw g (u5 g) (u (fun z=>qaC g v36 a4 z (u19 g))) (u15 g))
  qis g (u (quH g v37 (u (fun z=>quZ g z (u (fun z=>qjd g v32 v24 z (u (fun z=>qcq g z v41 v22)))))))) (u (fun z=>qll g (u (fun z=>qrp g (u (fun z=>qqv g z v17 (u (fun z=>qeH g z (u11 g) (u3 g) a0)))) (u (fun z=>qur g z v37)) z (u (fun z=>qgX g v36 z (u (fun z=>qgs g a4 z (u1 g))))))) (u (fun z=>qug g z (u (fun z=>qoP g (u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qng g a1 z (u13 g))))) z a4)) v24 z (u (fun z=>qtk g z v41 v22)))))) z (u3 g))) (u9 g)

private theorem qyA: g.F 5 6 9 → g.F 2 3 4 → g.F 2 4 7 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v6:=u (fun z=>qpc g z a0 a3 (u1 g))
  qll g (u (fun z=>qrp g (u (fun z=>qqv g z (u (fun z=>qxO g z a3)) (u (fun z=>qfe g v6 z (u13 g))))) (u (fun z=>qur g z v6)) z (u (fun z=>qgX g a0 z (u (fun z=>qgs g a3 z (u1 g))))))) a2 (u (fun z=>qis g (u (quH g v6 a1)) z (u9 g))) (u3 g)

private theorem qyB: g.T 3 6 9 → g.F 2 4 7 → g.F 4 11 12 → g.F 7 11 12 → g.F 5 7 8 → g.F 3 4 5 → g.T 6 9 12 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v2:=u (fun z=>qxO g z a7)
  let v6:=u (fun z=>qjd g a0 a6 z a2)
  let v8:=u (fun z=>qyA g z (u (fun z=>quZ g z v6)) a1 a7)
  qqk g (u (fun z=>qcH g z (u (fun z=>qkf g v2 z (u2 g))) a7 (u1 g))) (u (fun z=>qsf g z (u (fun z=>qdH g v2 z a5 (u (fun z=>qlb g z v8 (u2 g))))) v6)) (u (fun z=>qkU g z (u (fun z=>quE g a0 z a4)) (u (fun z=>qjQ g v8 a6 z a3)))) (u (fun z=>qum g z v8))

set_option maxHeartbeats 1000000 in
private theorem qyC: g.T 4 5 7 → g.F 3 4 5 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v17:=u (fun z=>qyx g z a2 a3)
  let v19:=u (fun z=>qkm g (u (fun z=>qkf g (u (fun z=>qxO g z a3)) z (u2 g))) z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a2 z (u19 g))))))) z v17)) (u7 g))
  let v23:=u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qng g a0 z (u13 g))))) z a3)
  let v26:=u (fun z=>qel g (u (fun z=>qyz g z a0 a1 a2 a3)) (u15 g) z (u7 g))
  let v27:=u (fun z=>qtk g z v26 v17)
  let v30:=u (fun z=>qoP g v23 v19 z v27)
  let v33:=u (fun z=>qyB g z (u (fun z=>qug g z v30)) (u (fun z=>qcq g z v26 v17)) v27 (u (fun z=>qai g a0 z (u9 g))) a1 v19 a3)
  let v36:=u (fun z=>qej g (u (qki g (u10 g) (u (fun z=>qiT g z v33 a3 (u1 g))))) z (u (fun z=>qsv g v30 z (u (fun z=>qqV g v26 z v17)))) (u6 g))
  qfm g (u (fun z=>qht g (u13 g) z v36)) (u (fun z=>qyc g v33 z a0 (u (fun z=>qca g z v23 (u2 g))) (u (fun z=>qbh g z (u13 g) v36)) a3)) (u9 g)

set_option maxHeartbeats 1000000 in
private theorem qyD: g.F 3 6 9 → g.F 3 4 5 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v12:=u (fun z=>qyC g z a1 a2 a3)
  let v13:=u (fun z=>qfi g z v12 (u13 g))
  let v17:=u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qkh g (u (fun z=>qff g a1 z v13)) z (u11 g) (u3 g))))) z a3)
  let v26:=u (fun z=>qyx g z a2 a3)
  let v32:=u (fun z=>qiT g z a0 a3 (u1 g))
  let v34:=u (fun z=>qgZ g (u10 g) v32 z v13)
  let v39:=u (fun z=>qpn g v17 (u (fun z=>qkm g (u (fun z=>qkf g (u (fun z=>qxO g z a3)) z (u2 g))) z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a2 z (u19 g))))))) z v26)) (u7 g))) z (u (fun z=>qgH g z (u (fun z=>qel g (u (quI g (u (qki g (u10 g) v32)))) (u15 g) z (u7 g))) v26)))
  qu g (u (fun z=>qsM g z v32 (u (fun z=>qiS g z v34 v39)) (u (fun z=>qca g z v17 (u2 g))))) (u (fun z=>qsD g z (u (fun z=>qdY g (u8 g) z v39)) (u (fun z=>qcz g v34 z (u (fun z=>qah g (u (fun z=>qkw g a1 v12 z (u3 g))) z (u9 g))))) (u (fun z=>qnU g z (u5 g) (u (qhx g a3 (u2 g))))))) (u (fun z=>qgU g a0 z a3)) (u1 g)

private theorem qyE: g.F 3 4 5 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v5:=u (qhx g a2 (u2 g))
  let v7:=u (fun z=>qyC g z a0 a1 a2)
  let v10:=u (fun z=>qyD g z a0 a1 a2)
  qvM g (u (fun z=>qmH g (u (fun z=>qxO g z a2)) z (u (fun z=>qcz g z (u (fun z=>qqQ g v10 a0 z (u (fun z=>qnU g z (u5 g) v5)))) (u (fun z=>qah g (u (fun z=>qkw g a0 v7 z (u3 g))) z (u9 g))))) v7)) (u (fun z=>qdh g (u (qcR g v10 a0 v7)) z v5))

set_option maxHeartbeats 1000000 in
private theorem qyF: g.T 0 1 2 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v11:=u (fun z=>qyE g z a1 a2)
  let v12:=u (fun z=>qxO g z a2)
  let v17:=u (fun z=>qyx g z a1 a2)
  let v25:=u (qhx g a2 (u2 g))
  let v35:=u (fun z=>qvJ g z (u (fun z=>qvp g (u (qD g a0 (u8 g))) z a2)))
  let v40:=u (fun z=>qnp g (u (fun z=>qgV g (u (fun z=>qkv g (u10 g) z v11)) v35 z (u (qvh g a2)))) (u (fun z=>qrM g (u (fun z=>qjl g v12 z (u (fun z=>qkk g (u2 g) z v25)))) z a1 (u7 g))) z (u (fun z=>qgH g z (u (fun z=>qel g (u (qdM g (u (qaS g a0 (u8 g))) (u (fun z=>qfU g v11 z (u (quB g (u (fun z=>qnC g (u (fun z=>qeI g v11 z (u13 g))) z a2 (u1 g))) (u (fun z=>qkm g (u (fun z=>qkf g v12 z (u2 g))) z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a1 z (u19 g))))))) z v17)) (u7 g))))))) (u (fun z=>qnU g z (u5 g) v25)))) (u15 g) z (u7 g))) v17)))
  qoQ g (u (fun z=>qlz g a0 v12 z v35)) v11 v40

private theorem qyG: g.T 4 6 9 → g.F 4 5 7 → g.T 3 5 11 → g.F 5 11 12 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v7:=u (fun z=>qxO g z a5)
  let v8:=u (fun z=>qkf g v7 z (u2 g))
  let v25:=u (fun z=>qnF g z (u (fun z=>qiu g a0 a1 z (u3 g))) (u9 g))
  let v27:=u (fun z=>qdK g (u (fun z=>qsx g (u (fun z=>qcH g z v8 a5 (u1 g))) z (u (fun z=>qtC g z (u (fun z=>qyE g z a4 a5)) (u (fun z=>qpn g a0 (u (fun z=>qkm g v8 z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a4 z (u19 g))))))) z (u (fun z=>qyx g z a4 a5)))) (u7 g))) z a3)))) (u (fun z=>qvJ g z a0)))) z a2)
  qdh g (u (qpX g (u (fun z=>qhc g (u (fun z=>qyF g z a4 a5)) z (u (fun z=>qem g v8 z a5)) (u1 g))) v27 v25)) (u (qvM g (u (fun z=>qbK g v7 z v27 v25)))) (u (qhx g a5 (u2 g)))

set_option maxHeartbeats 1000000 in
private theorem qyH: g.T 11 12 13 → g.T 3 6 9 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v13:=u (fun z=>qyE g z a2 a3)
  let v14:=u (fun z=>qxO g z a3)
  let v15:=u (fun z=>qkf g v14 z (u2 g))
  let v19:=u (fun z=>qyx g z a2 a3)
  let v21:=u (fun z=>qkm g v15 z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a2 z (u19 g))))))) z v19)) (u7 g))
  let v23:=u (fun z=>qnC g (u (fun z=>qeI g v13 z (u13 g))) z a3 (u1 g))
  let v32:=u (fun z=>qgH g z a0 v19)
  let v35:=u (fun z=>fork g l36 l69 l9c l35 l5b lbc a1 v21 z v32)
  let v36:=u (fun z=>qjQ g v23 v21 z (u (fun z=>qtk g z a0 v19)))
  let v42:=u (fun z=>qvp g z (u (fun z=>qyG g z (u (fun z=>qlm g (u (fun z=>qoj g (u (fun z=>qhc g (u (fun z=>qyF g z a2 a3)) z (u (fun z=>qem g v15 z a3)) (u1 g))) z (u (fun z=>qfU g v13 z (u (quB g v23 v21)))) (u (fun z=>qnU g z (u5 g) (u (qhx g a3 (u2 g))))))) z v36)) v35 v32 a2 a3)) a3)
  qvi g (u (fun z=>qnD g z v42 (u (fun z=>qdK g z (u (fun z=>qvk g v42 z (u (fun z=>qum g z v23)))) v35)) (u (fun z=>qdf g z a1 (u2 g))))) (u (fun z=>qhq g z (u (fun z=>qpA g v14 z (u (fun z=>qR g (u (qeA g (u8 g) v42)) z (u (fun z=>qty g v36 z (u (fun z=>qqV g a0 z v19)))) (u6 g))))) (u11 g) (u3 g))) (u (fun z=>qsc g z (u (fun z=>qqa g a3 z a2 (u7 g))) (u (qcT g (u8 g) v42)) (u (fun z=>qfn g (u (fun z=>qjh g (u13 g) z v36)) z a0))))

set_option maxHeartbeats 1000000 in
private theorem qyI: g.F 11 12 13 → g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v13:=u (fun z=>qyE g z a1 a2)
  let v26:=u (fun z=>qkv g (u10 g) z v13)
  let v27:=u (qhx g a2 (u2 g))
  let v29:=u (fun z=>qel g z (u15 g) a0 (u7 g))
  let v42:=u (fun z=>qyl g a0 (u (fun z=>qer g (u (qcn g (u8 g) (u (fun z=>qdM g z (u (fun z=>qfU g v13 z (u (quB g (u (fun z=>qnC g (u (fun z=>qeI g v13 z (u13 g))) z a2 (u1 g))) (u (fun z=>qkm g (u (fun z=>qkf g (u (fun z=>qxO g z a2)) z (u2 g))) z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a1 z (u19 g))))))) z (u (fun z=>qyx g z a1 a2)))) (u7 g))))))) (u (fun z=>qnU g z (u5 g) v27)) v29)))) z (u3 g) v29)) z a2)
  qdO g (u (fun z=>qeT g v26 (u (fun z=>qvJ g z (u (fun z=>qvp g (u (fun z=>qeA g (u8 g) z (u (fun z=>qve g z v29)))) z a2)))) z v42)) (u (fun z=>qis g (u (fun z=>qeb g v26 z (u (fun z=>qjx g z (u (fun z=>qS g (u23 g) z (u (fun z=>qiw g (u5 g) z (u15 g) a0)) (u19 g))) v27)) (u (fun z=>qbe g (u3 g) z v29)))) z (u9 g))) (u3 g) v29

set_option maxHeartbeats 1000000 in
private theorem qyJ: g.F 10 12 13 → g.F 6 9 10 → False:= fun a0 a1=>
  let v15:=u (fun z=>qyx g z a0 a1)
  let v17:=u (fun z=>qkm g (u (fun z=>qkf g (u (fun z=>qxO g z a1)) z (u2 g))) z (u (fun z=>qiQ g (u (fun z=>qoa g (u11 g) (u3 g) z (u (fun z=>qku g (u1 g) z (u (fun z=>qsr g a0 z (u19 g))))))) z v15)) (u7 g))
  let v18:=u (fun z=>qyE g z a0 a1)
  let v20:=u (fun z=>qkv g (u10 g) z v18)
  let v21:=u (fun z=>qnC g (u (fun z=>qeI g v18 z (u13 g))) z a1 (u1 g))
  let v23:=u (fun z=>qyI g z a0 a1)
  let v28:=u (fun z=>qiT g z (u (fun z=>qyH g v23 z a0 a1)) a1 (u1 g))
  qvp g (u (fun z=>qcT g (u8 g) z (u (fun z=>qsc g (u (fun z=>qpw g v20 (u (fun z=>qhS g z (u (qki g (u10 g) v28)) (u11 g) (u3 g))) z (u1 g))) (u (fun z=>qqa g a1 z a0 (u7 g))) z (u (fun z=>qfn g (u (fun z=>qjh g (u13 g) z (u (fun z=>qjQ g v21 v17 z (u (fun z=>qtk g z v23 v15)))))) z v23)))))) (u (fun z=>qpn g z v17 (u (qdY g (u8 g) (u (qrL g v20 (u (fun z=>qci g z v28 (u (fun z=>qdv g z v21 (u2 g))))))))) (u (fun z=>qgH g z v23 v15)))) a1

set_option maxHeartbeats 1000000 in
private theorem qyK: g.T 2 4 6 → g.F 6 9 10 → False:= fun a0 a1=>
  let v15:=u (fun z=>qtM g z (u (qmB g (u (fun z=>qkf g (u (fun z=>qxO g z a1)) z (u2 g))) a1 (u (fun z=>qhC g (u5 g) z (u (fun z=>qyJ g z a1)))))) (u6 g))
  let v17:=u (fun z=>qne g (u5 g) z (u (qhx g a1 (u2 g))))
  let v18:=u (qeA g (u8 g) a0)
  let v23:=u (fun z=>qgh g v18 (u11 g) z v15)
  let v27:=u (fun z=>qnB g z v23 v17)
  let v28:=u (fun z=>qpc g (u (qur g (u (qwt g a0)))) z a1 (u1 g))
  let v33:=u (fun z=>quj g (u (qhu g (u (fun z=>qng g z v18 (u13 g))) v27 (u3 g))) z (u6 g))
  let v35:=u (fun z=>qij g z (u (qtV g a0)) (u (fun z=>qlG g (u (fun z=>qhH g z v28 (u20 g))) z v17)) v15)
  let v36:=u (fun z=>qeC g (u (fun z=>qt g (u10 g) z (u (fun z=>qkh g z v18 (u11 g) (u3 g))))) z v35 v33)
  qdf g (u (fun z=>qwk g a0 (u (fun z=>qly g v36 z v27 (u3 g))) z (u (fun z=>qdQ g z (u (fun z=>qvB g z (u (fun z=>qmp g z v23 v17)))) v35 v33)) (u (fun z=>qum g z v28)))) (u (fun z=>qiT g (u (fun z=>qki g (u10 g) z (u (fun z=>qhS g v36 z (u11 g) (u3 g))))) z a1 (u1 g))) (u2 g)

private theorem qyL: g.F 4 5 7 → g.T 4 6 12 → g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v8:=u (fun z=>qxO g z a3)
  let v9:=u (fun z=>qkf g v8 z (u2 g))
  let v13:=u (fun z=>qtM g z (u (qmB g v9 a3 (u (fun z=>qhC g (u5 g) z (u (fun z=>qyJ g z a3)))))) (u6 g))
  let v18:=u (fun z=>qnB g (u (fun z=>qiu g (u (fun z=>qvp g (u (fun z=>qyK g z a3)) z a3)) a0 z (u3 g))) z (u (fun z=>qne g (u5 g) z (u (qhx g a3 (u2 g))))))
  let v19:=u (fun z=>qeL g a1 z v18 v13)
  let v20:=u (fun z=>qvm g z v18 v13)
  qaW g (u (qcI g (u (fun z=>qcH g z v9 a3 (u1 g))) v20 (u (fun z=>qro g z (u (fun z=>qnQ g v8 v20 z (u (fun z=>qis g z v19 (u9 g))))) (u (fun z=>qei g v20 a2 z a0)))))) (u (fun z=>cap g l23 l37 l78 l8a lac (u (fun z=>qkG g a2 z (u (fun z=>qua g z v19)))) z v18 v13)) (u9 g)

private theorem qyM: g.T 3 4 5 → g.T 3 4 7 → g.T 4 5 7 → g.F 9 12 14 → g.T 5 9 11 → g.F 6 9 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v11:=u (fun z=>qxO g z a5)
  let v12:=u (fun z=>qkf g v11 z (u2 g))
  let v14:=u (fun z=>qhC g (u5 g) z (u (fun z=>qyJ g z a5)))
  let v21:=u (qhx g a5 (u2 g))
  qfU g a0 (u (fun z=>qwx g (u (fun z=>qvp g (u (fun z=>qyK g z a5)) z a5)) (u (fun z=>qjs g z a0 a2)) z a1 (u (fun z=>qai g a2 z (u9 g))) a0 (u (fun z=>qtM g z (u (qmB g v12 a5 v14)) (u6 g))) (u (fun z=>qem g v12 z a5)) (u (fun z=>qcH g z v12 a5 (u1 g))) v11 (u (fun z=>qnU g z (u5 g) v21)) (u (fun z=>qne g (u5 g) z v21)))) (u (qus g (u (fun z=>qhe g (u (fun z=>qcn g (u8 g) z a2)) (u (fun z=>qmt g a0 z a4)) z a3)) (u (fun z=>qkm g v12 (u (fun z=>qtF g a5 z v14)) z (u7 g)))))

set_option maxHeartbeats 1000000 in
private theorem qyN: g.F 9 12 14 → g.T 5 6 9 → g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1 a2 a3=>
  let v8:=u (fun z=>qlb g z a1 (u2 g))
  let v13:=u (fun z=>qxO g z a3)
  let v14:=u (fun z=>qkf g v13 z (u2 g))
  let v21:=u (qhx g a3 (u2 g))
  let v23:=u (fun z=>qne g (u5 g) z v21)
  let v25:=u (fun z=>qmZ g (u (fun z=>qgs g a3 z (u1 g))) z a0)
  let v27:=u (fun z=>qyL g z (u (fun z=>qbV g a2 (u (fun z=>qvJ g z (u (fun z=>qvp g (u (fun z=>qyK g z a3)) z a3)))) z v25)) a2 a3)
  let v29:=u (fun z=>qcn g (u8 g) z v27)
  let v32:=u (fun z=>qnl g (u (fun z=>qaI g v29 v8 z v25)) (u (fun z=>qai g v27 z (u9 g))) z (u (fun z=>qtM g z (u (qmB g v14 a3 (u (fun z=>qhC g (u5 g) z (u (fun z=>qyJ g z a3)))))) (u6 g))))
  let v35:=u (fun z=>qiR g a2 z (u (fun z=>qnS g z v32 v23)) (u3 g))
  let v36:=u (fun z=>qyM g z v35 v27 a0 (u (fun z=>qaf g a1 z (u2 g))) a3)
  qep g (u (fun z=>qqk g (u (fun z=>qcH g z v14 a3 (u1 g))) (u (fun z=>qeq g z (u (fun z=>qdH g v13 z v36 v8)) v35)) z (u (fun z=>qum g z a1)))) (u (fun z=>qme g (u (fun z=>qrL g a2 z v29)) z (u (fun z=>qmo g (u (fun z=>qbu g a2 v36 z (u (fun z=>qnU g z (u5 g) v21)))) z v23)) (u (fun z=>qot g v32 z (u (qvG g v14 a3)))))) (u (fun z=>qup g (u (qbD g a2 v36 v8)) z (u6 g)))

private theorem qyO: g.T 4 5 7 → g.F 8 9 12 → g.F 4 5 6 → g.F 2 3 4 → g.F 5 8 9 → False:= fun a0 a1 a2 a3 a4=>
  let v4:=u (fun z=>qcn g (u8 g) z a0)
  let v5:=u (fun z=>qdr g z (u (fun z=>qai g a0 z (u9 g))) (u3 g) a1)
  qwz g (u (fun z=>qko g a3 z a2 v5)) (u (fun z=>cap g l24 l45 l58 l89 l9c v4 z a4 a1)) v4 v5

private theorem qyP: g.F 4 5 7 → g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v6:=u (fun z=>qvp g (u (fun z=>qyK g z a2)) z a2)
  let v8:=u (fun z=>qxO g z a2)
  let v9:=u (fun z=>qkf g v8 z (u2 g))
  let v17:=u (fun z=>qiu g v6 a0 z (u3 g))
  let v20:=u (fun z=>qnB g v17 z (u (fun z=>qne g (u5 g) z (u (qhx g a2 (u2 g))))))
  let v21:=u (qbV g a1 (u (fun z=>qvJ g z v6)) (u (fun z=>qyL g a0 z a1 a2)))
  qty g (u (fun z=>qga g v17 z (u9 g))) (u (fun z=>qbR g v21 (u (qpA g v8 (u (fun z=>qvm g z v20 (u (fun z=>qtM g z (u (qmB g v9 a2 (u (fun z=>qhC g (u5 g) z (u (fun z=>qyJ g z a2)))))) (u6 g))))))) z (u6 g))) (u (qvo g (u (qvX g v21 v20)) (u (qvG g v9 a2))))

private theorem qyQ: g.T 2 3 9 → g.F 5 6 8 → g.F 2 5 6 → False:= fun a0 a1 a2=>
  fan g l23 l39 l25 l56 l68 l89 a0 a2 a1 (u20 g)

private theorem qyR: g.T 4 7 8 → g.T 8 11 15 → False:= fun a0 a1=>
  cup g l47 l78 l8b lbf a0 (u9 g) a1

private theorem qyS: g.T 7 9 13 → g.F 5 10 11 → g.T 5 7 9 → False:= fun a0 a1 a2=>
  fork g l57 l79 l9d l5a lab lbd a2 a0 a1 (u25 g)

private theorem qyT: g.T 2 3 4 → g.T 3 4 6 → False:= fun a0 a1=>
  qt g (u10 g) a0 a1

private theorem qyU: g.F 0 2 3 → g.F 3 9 10 → g.F 2 3 9 → False:= fun a0 a1 a2=>
  qu g a0 a2 a1 (u1 g)

private theorem qyV: g.T 4 7 8 → g.F 4 8 11 → False:= fun a0 a1=>
  qy g a0 a1 (u9 g)

private theorem qyW: g.F 1 5 6 → g.F 5 6 8 → g.T 2 4 8 → False:= fun a0 a1 a2=>
  fork g l12 l24 l48 l15 l56 l68 (u8 g) a2 a0 a1

private theorem qyX: g.T 0 1 2 → g.T 2 4 6 → False:= fun a0 a1=>
  qD g a0 (u8 g) a1

private theorem qyY: g.T 4 7 8 → g.F 4 7 11 → False:= fun a0 a1=>
  p10 g l47 l78 l8b a0 a1 (u9 g)

private theorem qyZ: g.F 5 11 13 → g.T 5 6 9 → g.T 6 9 14 → False:= fun a0 a1 a2=>
  fork g l56 l69 l9e l5b lbd lde a1 a2 a0 (u6 g)

private theorem qza: g.F 8 10 14 → g.F 7 8 10 → g.F 4 6 7 → False:= fun a0 a1 a2=>
  qQ g a2 (u11 g) a1 a0

private theorem qzb: g.F 6 7 11 → g.F 7 11 13 → g.F 4 6 7 → False:= fun a0 a1 a2=>
  qR g a2 a0 a1 (u6 g)

private theorem qzc: g.T 3 5 7 → g.F 3 6 7 → False:= fun a0 a1=>
  qT g a0 a1 (u13 g)

private theorem qzd: g.T 2 3 9 → g.F 1 5 7 → g.F 5 7 9 → False:= fun a0 a1 a2=>
  qW g (u10 g) a0 a1 a2

private theorem qze: g.T 7 10 14 → g.T 5 7 10 → g.F 5 11 13 → False:= fun a0 a1 a2=>
  fork g l57 l7a lae l5b lbd lde a1 a0 a2 (u6 g)

private theorem qzf: g.F 3 6 8 → g.F 8 9 14 → g.F 2 3 6 → False:= fun a0 a1 a2=>
  cap g l23 l36 l68 l89 l9e a2 a0 (u20 g) a1

private theorem qzg: g.T 0 1 2 → g.F 0 1 3 → False:= fun a0 a1=>
  p10 g l01 l12 l23 a0 a1 (u10 g)

private theorem qzh: g.T 5 6 9 → g.F 5 9 11 → False:= fun a0 a1=>
  qaf g a0 a1 (u2 g)

private theorem qzi: g.T 5 7 8 → g.F 5 8 11 → False:= fun a0 a1=>
  qah g a0 a1 (u9 g)

private theorem qzj: g.T 4 5 7 → g.T 5 7 8 → False:= fun a0 a1=>
  qai g a0 a1 (u9 g)

private theorem qzk: g.F 4 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  cap g l49 l9a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qzl: g.T 2 4 7 → g.T 4 7 13 → False:= fun a0 a1=>
  cup g l12 l24 l47 l7d (u8 g) a0 a1

private theorem qzm: g.T 8 12 14 → g.F 11 13 15 → g.T 12 14 15 → False:= fun a0 a1 a2=>
  qau g a0 a2 (u21 g) a1

private theorem qzn: g.T 0 1 2 → g.T 2 3 4 → False:= fun a0 a1=>
  qaw g a0 (u10 g) a1

private theorem qzo: g.F 7 9 13 → g.F 9 13 15 → g.T 6 14 15 → False:= fun a0 a1 a2=>
  fan g l6e lef l67 l79 l9d ldf a2 (u23 g) a0 a1

private theorem qzp: g.T 0 1 5 → g.T 1 5 6 → False:= fun a0 a1=>
  cup g l01 l15 l56 l67 a0 a1 (u13 g)

private theorem qzq: g.F 2 5 8 → g.F 5 8 11 → False:= fun a0 a1=>
  cap g l25 l58 l8b lbd lde a0 a1 (u21 g) (u6 g)

private theorem qzr: g.F 5 6 8 → g.F 4 5 6 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  qaP g a2 a1 a0 (u20 g)

private theorem qzs: g.F 5 6 8 → g.F 1 2 5 → g.F 2 5 6 → False:= fun a0 a1 a2=>
  cap g l12 l25 l56 l68 l89 a1 a2 a0 (u20 g)

private theorem qzt: g.T 0 1 2 → g.T 2 4 5 → False:= fun a0 a1=>
  qaS g a0 (u8 g) a1

private theorem qzu: g.T 5 8 9 → g.F 5 11 13 → g.T 8 9 14 → False:= fun a0 a1 a2=>
  fork g l58 l89 l9e l5b lbd lde a0 a2 a1 (u6 g)

private theorem qzv: g.T 1 3 7 → g.T 3 7 8 → False:= fun a0 a1=>
  qaW g a0 a1 (u9 g)

private theorem qzw: g.F 4 6 8 → g.F 8 9 14 → g.F 2 4 6 → False:= fun a0 a1 a2=>
  cap g l24 l46 l68 l89 l9e a2 a0 (u20 g) a1

private theorem qzx: g.T 6 9 14 → g.F 8 9 14 → False:= fun a0 a1=>
  p21 g l68 l89 l9e (u20 g) a0 a1

private theorem qzy: g.T 7 9 14 → g.F 8 9 14 → False:= fun a0 a1=>
  qbe g (u3 g) a0 a1

private theorem qzz: g.F 4 11 13 → g.T 6 10 14 → g.T 4 6 10 → False:= fun a0 a1 a2=>
  qbg g a2 a1 a0 (u6 g)

private theorem qzA: g.T 4 5 6 → g.T 6 7 11 → False:= fun a0 a1=>
  qbh g a0 (u13 g) a1

private theorem qzB: g.F 3 5 7 → g.F 2 3 5 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  qbm g a1 a0 a2 (u3 g)

private theorem qzC: g.F 0 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  cap g l09 l9a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qzD: g.F 9 12 13 → g.F 5 6 9 → g.F 6 9 12 → False:= fun a0 a1 a2=>
  qbr g a1 a2 a0 (u7 g)

private theorem qzE: g.F 5 6 8 → g.F 6 8 11 → False:= fun a0 a1=>
  cap g l56 l68 l8b lbd lde a0 a1 (u21 g) (u6 g)

private theorem qzF: g.T 2 5 6 → g.F 2 5 7 → False:= fun a0 a1=>
  qbt g a0 a1 (u13 g)

private theorem qzG: g.T 8 9 14 → g.F 8 10 12 → g.F 10 12 13 → False:= fun a0 a1 a2=>
  fan g l89 l9e l8a lac lcd lde a0 a1 a2 (u7 g)

private theorem qzH: g.F 0 6 7 → g.F 8 9 14 → False:= fun a0 a1=>
  cap g l06 l67 l78 l89 l9e a0 (u11 g) (u3 g) a1

private theorem qzI: g.T 7 9 13 → g.F 4 10 11 → g.T 4 7 9 → False:= fun a0 a1 a2=>
  fork g l47 l79 l9d l4a lab lbd a2 a0 a1 (u25 g)

private theorem qzJ: g.T 6 9 10 → g.F 7 9 10 → False:= fun a0 a1=>
  p21 g l67 l79 l9a (u23 g) a0 a1

private theorem qzK: g.F 8 9 14 → g.F 9 14 15 → False:= fun a0 a1=>
  qbO g (u11 g) (u3 g) a0 a1

private theorem qzL: g.F 7 11 13 → g.F 6 7 11 → g.T 6 12 14 → False:= fun a0 a1 a2=>
  qbR g a2 a1 a0 (u6 g)

private theorem qzM: g.F 1 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  cap g l19 l9a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qzN: g.T 1 4 6 → g.T 4 6 9 → False:= fun a0 a1=>
  qca g a0 a1 (u2 g)

private theorem qzO: g.T 0 2 5 → g.T 2 5 6 → False:= fun a0 a1=>
  qcb g a0 a1 (u13 g)

private theorem qzP: g.F 8 9 14 → g.F 2 5 7 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  qce g a1 a2 (u3 g) a0

private theorem qzQ: g.F 5 6 10 → g.F 6 10 13 → g.F 2 5 6 → False:= fun a0 a1 a2=>
  cap g l25 l56 l6a lad lde a2 a0 a1 (u19 g)

private theorem qzR: g.F 8 12 14 → g.F 7 8 12 → g.T 6 9 14 → False:= fun a0 a1 a2=>
  fan g l69 l9e l67 l78 l8c lce a2 (u11 g) a1 a0

private theorem qzS: g.F 6 8 11 → g.F 11 12 13 → False:= fun a0 a1=>
  qcj g a0 (u15 g) a1 (u7 g)

private theorem qzT: g.T 2 4 5 → g.T 4 5 7 → False:= fun a0 a1=>
  qcn g (u8 g) a0 a1

private theorem qzU: g.F 0 2 9 → g.F 2 9 12 → g.F 9 12 13 → False:= fun a0 a1 a2=>
  cap g l02 l29 l9c lcd lde a0 a1 a2 (u7 g)

private theorem qzV: g.F 3 6 7 → g.T 3 9 10 → g.F 7 8 10 → False:= fun a0 a1 a2=>
  fan g l39 l9a l36 l67 l78 l8a a1 a0 (u11 g) a2

private theorem qzW: g.T 8 10 14 → g.T 7 8 10 → g.F 7 11 13 → False:= fun a0 a1 a2=>
  qcG g a1 a0 a2 (u6 g)

private theorem qzX: g.F 2 3 6 → g.F 3 6 7 → False:= fun a0 a1=>
  cap g l23 l36 l67 l78 l89 a0 a1 (u11 g) (u3 g)

private theorem qzY: g.F 4 9 12 → g.F 2 4 9 → g.F 9 12 13 → False:= fun a0 a1 a2=>
  qcO g a1 a0 a2 (u7 g)

private theorem qzZ: g.F 2 9 10 → g.F 1 2 9 → g.F 10 14 15 → False:= fun a0 a1 a2=>
  cap g l12 l29 l9a lae lef a1 a0 (u1 g) a2

private theorem qAa: g.T 2 4 6 → g.T 4 6 11 → False:= fun a0 a1=>
  qcT g (u8 g) a0 a1

private theorem qAb: g.F 8 10 13 → g.F 6 8 10 → g.T 6 9 14 → False:= fun a0 a1 a2=>
  fan g l69 l9e l68 l8a lad lde a2 a1 a0 (u19 g)

private theorem qAc: g.F 1 2 6 → g.F 2 6 7 → False:= fun a0 a1=>
  qdb g a0 a1 (u11 g) (u3 g)

private theorem qAd: g.T 2 3 5 → g.T 3 5 8 → False:= fun a0 a1=>
  cup g l12 l23 l35 l58 (u10 g) a0 a1

private theorem qAe: g.F 9 10 12 → g.F 10 12 13 → g.F 5 9 10 → False:= fun a0 a1 a2=>
  cap g l59 l9a lac lcd lde a2 a0 a1 (u7 g)

private theorem qAf: g.T 2 3 7 → g.F 1 4 5 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  qdn g (u10 g) a0 a1 a2

private theorem qAg: g.T 8 10 12 → g.T 10 12 14 → False:= fun a0 a1=>
  qtM g a0 a1 (u6 g)

private theorem qAh: g.T 2 5 6 → g.T 5 6 9 → False:= fun a0 a1=>
  qdv g a0 a1 (u2 g)

private theorem qAi: g.F 8 9 14 → g.F 2 3 7 → g.F 3 7 8 → False:= fun a0 a1 a2=>
  cap g l23 l37 l78 l89 l9e a1 a2 (u3 g) a0

private theorem qAj: g.T 8 9 15 → g.F 13 14 15 → False:= fun a0 a1=>
  qtN g a0 (u6 g) a1

private theorem qAk: g.T 4 5 14 → g.F 4 8 11 → False:= fun a0 a1=>
  qtP g a0 a1 (u6 g)

private theorem qAl: g.F 2 4 7 → g.F 8 9 14 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  cap g l24 l47 l78 l89 l9e a0 a2 (u3 g) a1

private theorem qAm: g.F 0 9 10 → g.F 9 10 12 → g.F 10 12 13 → False:= fun a0 a1 a2=>
  cap g l09 l9a lac lcd lde a0 a1 a2 (u7 g)

private theorem qAn: g.F 3 4 7 → g.F 8 9 14 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  cap g l34 l47 l78 l89 l9e a0 a2 (u3 g) a1

private theorem qAo: g.F 6 10 12 → g.F 10 12 13 → g.T 6 9 14 → False:= fun a0 a1 a2=>
  fan g l69 l9e l6a lac lcd lde a2 a0 a1 (u7 g)

private theorem qAp: g.T 4 6 14 → g.F 8 9 14 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  qdO g a0 a2 (u3 g) a1

private theorem qAq: g.F 4 10 11 → g.T 6 9 13 → g.T 4 6 9 → False:= fun a0 a1 a2=>
  fork g l46 l69 l9d l4a lab lbd a2 a1 a0 (u25 g)

private theorem qAr: g.T 0 1 2 → g.T 2 3 11 → False:= fun a0 a1=>
  cup g l01 l12 l23 l3b a0 (u10 g) a1

private theorem qAs: g.T 2 4 8 → g.T 4 8 11 → False:= fun a0 a1=>
  qdW g (u8 g) a0 a1

private theorem qAt: g.T 2 4 5 → g.T 4 5 11 → False:= fun a0 a1=>
  qdY g (u8 g) a0 a1

private theorem qAu: g.F 7 8 10 → g.F 8 10 13 → False:= fun a0 a1=>
  qea g (u11 g) a0 a1 (u19 g)

private theorem qAv: g.T 10 13 15 → g.F 11 12 15 → g.T 8 10 13 → False:= fun a0 a1 a2=>
  qec g a2 a0 (u15 g) a1

private theorem qAw: g.T 0 1 2 → g.T 2 3 5 → False:= fun a0 a1=>
  qed g a0 (u10 g) a1

private theorem qAx: g.F 5 6 8 → g.F 0 2 5 → g.F 2 5 6 → False:= fun a0 a1 a2=>
  cap g l02 l25 l56 l68 l89 a1 a2 a0 (u20 g)

private theorem qAy: g.F 6 7 11 → g.F 3 6 7 → g.F 7 11 13 → False:= fun a0 a1 a2=>
  qej g a1 a0 a2 (u6 g)

private theorem qAz: g.T 8 9 14 → g.F 11 12 13 → False:= fun a0 a1=>
  qel g a0 (u15 g) a1 (u7 g)

private theorem qAA: g.F 5 7 8 → g.F 8 9 14 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  qer g a2 a0 (u3 g) a1

private theorem qAB: g.T 2 3 4 → g.T 3 4 10 → False:= fun a0 a1=>
  cup g l12 l23 l34 l4a (u10 g) a0 a1

private theorem qAC: g.T 2 4 6 → g.T 4 6 7 → False:= fun a0 a1=>
  qeA g (u8 g) a0 a1

private theorem qAD: g.F 2 6 7 → g.F 8 9 14 → False:= fun a0 a1=>
  qeH g a0 (u11 g) (u3 g) a1

private theorem qAE: g.T 3 4 5 → g.T 4 5 6 → False:= fun a0 a1=>
  qeI g a0 a1 (u13 g)

private theorem qAF: g.F 4 6 8 → g.F 6 8 11 → False:= fun a0 a1=>
  qtQ g a0 a1 (u6 g)

private theorem qAG: g.F 5 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  cap g l59 l9a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qAH: g.F 2 4 6 → g.F 4 6 7 → False:= fun a0 a1=>
  qeN g a0 a1 (u11 g) (u3 g)

private theorem qAI: g.F 4 7 8 → g.T 4 8 9 → False:= fun a0 a1=>
  qeV g a0 a1 (u3 g)

private theorem qAJ: g.T 2 4 5 → g.T 4 5 8 → False:= fun a0 a1=>
  qfa g (u8 g) a0 a1

private theorem qAK: g.T 2 5 6 → g.F 2 6 7 → False:= fun a0 a1=>
  qfe g a0 a1 (u13 g)

private theorem qAL: g.T 4 5 14 → g.F 8 9 14 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  qfg g a0 a2 (u3 g) a1

private theorem qAM: g.T 4 5 6 → g.F 4 5 7 → False:= fun a0 a1=>
  qfi g a0 a1 (u13 g)

private theorem qAN: g.T 1 5 7 → g.T 5 7 8 → False:= fun a0 a1=>
  qfk g a0 a1 (u9 g)

private theorem qAO: g.T 5 7 11 → g.F 5 8 11 → False:= fun a0 a1=>
  qfm g a0 a1 (u9 g)

private theorem qAP: g.F 7 9 12 → g.F 9 12 13 → False:= fun a0 a1=>
  qfq g (u23 g) a0 a1 (u7 g)

private theorem qAQ: g.T 9 12 14 → g.F 9 10 11 → False:= fun a0 a1=>
  qfM g a0 a1 (u25 g) (u6 g)

private theorem qAR: g.T 2 5 9 → g.F 4 6 8 → g.F 2 4 6 → False:= fun a0 a1 a2=>
  fan g l25 l59 l24 l46 l68 l89 a0 a2 a1 (u20 g)

private theorem qAS: g.F 6 8 12 → g.F 8 12 13 → g.T 6 9 14 → False:= fun a0 a1 a2=>
  fan g l69 l9e l68 l8c lcd lde a2 a0 a1 (u7 g)

private theorem qAT: g.T 0 1 2 → g.T 2 4 7 → False:= fun a0 a1=>
  qfX g a0 (u8 g) a1

private theorem qAU: g.F 8 10 12 → g.F 7 8 10 → g.T 6 9 12 → False:= fun a0 a1 a2=>
  qfY g a2 (u11 g) a1 a0

private theorem qAV: g.T 5 7 8 → g.F 5 7 11 → False:= fun a0 a1=>
  qga g a0 a1 (u9 g)

private theorem qAW: g.F 7 8 10 → g.F 4 6 7 → g.F 8 10 12 → False:= fun a0 a1 a2=>
  qgh g a1 (u11 g) a0 a2

private theorem qAX: g.F 1 3 5 → g.T 2 4 8 → g.F 3 5 8 → False:= fun a0 a1 a2=>
  fork g l12 l24 l48 l13 l35 l58 (u8 g) a1 a0 a2

private theorem qAY: g.T 3 5 6 → g.T 6 7 11 → False:= fun a0 a1=>
  cup g l35 l56 l67 l7b a0 (u13 g) a1

private theorem qAZ: g.F 3 4 10 → g.F 4 10 11 → False:= fun a0 a1=>
  cap g l34 l4a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qBa: g.F 6 9 10 → g.T 6 9 14 → False:= fun a0 a1=>
  qgs g a0 a1 (u1 g)

private theorem qBb: g.T 8 10 11 → g.T 10 11 12 → False:= fun a0 a1=>
  p20 g l8a lab lbc a0 (u15 g) a1

private theorem qBc: g.F 3 6 8 → g.F 6 8 11 → False:= fun a0 a1=>
  qtR g a0 a1 (u6 g)

private theorem qBd: g.F 2 5 7 → g.F 5 7 8 → g.T 2 6 9 → False:= fun a0 a1 a2=>
  qgA g a2 a0 a1 (u3 g)

private theorem qBe: g.F 1 4 6 → g.F 4 6 8 → g.T 1 2 9 → False:= fun a0 a1 a2=>
  fan g l12 l29 l14 l46 l68 l89 a2 a0 a1 (u20 g)

private theorem qBf: g.F 8 10 14 → g.T 6 9 14 → g.F 7 8 10 → False:= fun a0 a1 a2=>
  fan g l69 l9e l67 l78 l8a lae a1 (u11 g) a2 a0

private theorem qBg: g.T 2 5 7 → g.T 5 7 8 → False:= fun a0 a1=>
  qgJ g a0 a1 (u9 g)

private theorem qBh: g.F 2 6 8 → g.F 0 1 2 → g.F 1 2 6 → False:= fun a0 a1 a2=>
  cap g l01 l12 l26 l68 l89 a1 a2 a0 (u20 g)

private theorem qBi: g.F 5 9 10 → g.F 0 2 5 → g.F 2 5 9 → False:= fun a0 a1 a2=>
  cap g l02 l25 l59 l9a lae a1 a2 a0 (u1 g)

private theorem qBj: g.F 1 4 5 → g.T 2 3 6 → g.F 4 5 6 → False:= fun a0 a1 a2=>
  qgZ g (u10 g) a1 a0 a2

private theorem qBk: g.F 1 2 9 → g.F 0 1 2 → g.F 2 9 10 → False:= fun a0 a1 a2=>
  qhc g a1 a0 a2 (u1 g)

private theorem qBl: g.F 7 8 10 → g.T 4 9 10 → g.F 4 6 7 → False:= fun a0 a1 a2=>
  fan g l49 l9a l46 l67 l78 l8a a1 a2 (u11 g) a0

private theorem qBm: g.F 4 8 10 → g.F 8 10 11 → False:= fun a0 a1=>
  cap g l48 l8a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qBn: g.F 3 4 8 → g.F 4 8 11 → False:= fun a0 a1=>
  qtS g a0 a1 (u6 g)

private theorem qBo: g.F 8 10 12 → g.F 7 8 10 → g.F 10 12 14 → False:= fun a0 a1 a2=>
  cap g l67 l78 l8a lac lce (u11 g) a1 a0 a2

private theorem qBp: g.T 1 7 8 → g.F 1 7 11 → False:= fun a0 a1=>
  qhr g a0 a1 (u9 g)

private theorem qBq: g.F 5 7 11 → g.T 6 7 11 → False:= fun a0 a1=>
  qht g (u13 g) a0 a1

private theorem qBr: g.F 5 7 8 → g.F 4 5 7 → g.F 8 9 12 → False:= fun a0 a1 a2=>
  qhu g a1 a0 (u3 g) a2

private theorem qBs: g.F 6 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  qhx g a0 (u2 g) a1

private theorem qBt: g.F 11 12 13 → g.F 9 10 11 → g.F 10 11 12 → False:= fun a0 a1 a2=>
  cap g l9a lab lbc lcd lde a1 a2 a0 (u7 g)

private theorem qBu: g.T 9 10 12 → g.T 10 12 13 → False:= fun a0 a1=>
  qhC g (u5 g) a0 a1

private theorem qBv: g.F 2 6 8 → g.F 6 8 11 → False:= fun a0 a1=>
  qtU g a0 a1 (u6 g)

private theorem qBw: g.F 5 6 8 → g.T 5 6 9 → False:= fun a0 a1=>
  qhH g a0 a1 (u20 g)

private theorem qBx: g.F 6 7 12 → g.F 7 12 13 → g.T 6 9 14 → False:= fun a0 a1 a2=>
  fan g l69 l9e l67 l7c lcd lde a2 a0 a1 (u7 g)

private theorem qBy: g.T 6 7 10 → g.T 7 10 11 → False:= fun a0 a1=>
  qhK g (u13 g) a0 a1

private theorem qBz: g.F 8 9 15 → g.F 4 7 8 → g.F 3 4 7 → False:= fun a0 a1 a2=>
  cap g l34 l47 l78 l89 l9f a2 a1 (u3 g) a0

private theorem qBA: g.T 2 6 14 → g.F 8 9 14 → g.F 2 7 8 → False:= fun a0 a1 a2=>
  fan g l26 l6e l27 l78 l89 l9e a0 a2 (u3 g) a1

private theorem qBB: g.F 4 5 10 → g.F 5 10 11 → False:= fun a0 a1=>
  cap g l45 l5a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qBC: g.T 3 4 9 → g.F 3 6 7 → False:= fun a0 a1=>
  qhS g a0 a1 (u11 g) (u3 g)

private theorem qBD: g.F 0 2 9 → g.F 2 9 10 → g.F 10 14 15 → False:= fun a0 a1 a2=>
  cap g l02 l29 l9a lae lef a0 a1 (u1 g) a2

private theorem qBE: g.T 2 3 9 → g.F 1 7 8 → False:= fun a0 a1=>
  qhX g (u10 g) a0 a1 (u3 g)

private theorem qBF: g.T 2 3 4 → g.T 3 4 8 → False:= fun a0 a1=>
  qib g (u10 g) a0 a1

private theorem qBG: g.F 6 8 11 → g.T 9 10 12 → g.T 6 9 10 → False:= fun a0 a1 a2=>
  fork g l69 l9a lac l68 l8b lbc a2 a1 a0 (u15 g)

private theorem qBH: g.T 6 9 14 → g.F 6 7 11 → g.F 7 11 13 → False:= fun a0 a1 a2=>
  qii g a0 a1 a2 (u6 g)

private theorem qBI: g.T 1 5 6 → g.T 6 7 11 → False:= fun a0 a1=>
  cup g l15 l56 l67 l7b a0 (u13 g) a1

private theorem qBJ: g.F 5 6 8 → g.F 4 5 6 → g.F 2 4 5 → False:= fun a0 a1 a2=>
  qio g a2 a1 a0 (u20 g)

private theorem qBK: g.T 5 8 9 → g.T 9 13 15 → False:= fun a0 a1=>
  cup g l58 l89 l9d ldf a0 (u (quV g)) a1

private theorem qBL: g.T 3 4 7 → g.T 4 7 8 → False:= fun a0 a1=>
  qis g a0 a1 (u9 g)

private theorem qBM: g.F 5 7 8 → g.F 4 5 7 → g.T 4 6 9 → False:= fun a0 a1 a2=>
  qiu g a2 a1 a0 (u3 g)

private theorem qBN: g.T 9 10 13 → g.F 11 12 13 → False:= fun a0 a1=>
  qiw g (u5 g) a0 (u15 g) a1

private theorem qBO: g.F 6 8 10 → g.F 8 10 11 → False:= fun a0 a1=>
  cap g l68 l8a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qBP: g.T 9 12 13 → g.F 8 10 11 → g.T 8 9 12 → False:= fun a0 a1 a2=>
  fork g l89 l9c lcd l8a lab lbd a2 a0 a1 (u25 g)

private theorem qBQ: g.F 5 10 12 → g.T 5 9 14 → g.F 10 12 13 → False:= fun a0 a1 a2=>
  qiK g a1 a0 a2 (u7 g)

private theorem qBR: g.T 4 5 6 → g.T 6 7 10 → False:= fun a0 a1=>
  cup g l45 l56 l67 l7a a0 (u13 g) a1

private theorem qBS: g.F 4 7 8 → g.F 3 4 7 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  qiR g a2 a1 a0 (u3 g)

private theorem qBT: g.F 3 6 9 → g.F 2 3 6 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  qiT g a1 a0 a2 (u1 g)

private theorem qBU: g.F 4 6 12 → g.F 6 12 13 → g.F 2 4 6 → False:= fun a0 a1 a2=>
  cap g l24 l46 l6c lcd lde a2 a0 a1 (u7 g)

private theorem qBV: g.T 1 2 7 → g.T 2 7 8 → False:= fun a0 a1=>
  qiX g a0 a1 (u9 g)

private theorem qBW: g.T 2 3 9 → g.T 3 9 10 → False:= fun a0 a1=>
  cup g l12 l23 l39 l9a (u10 g) a0 a1

private theorem qBX: g.F 5 6 11 → g.T 5 7 11 → False:= fun a0 a1=>
  qjh g (u13 g) a0 a1

private theorem qBY: g.T 6 10 12 → g.F 6 11 13 → g.T 10 12 14 → False:= fun a0 a1 a2=>
  fork g l6a lac lce l6b lbd lde a0 a2 a1 (u6 g)

private theorem qBZ: g.T 5 12 14 → g.F 5 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  qjm g a0 a1 a2 (u1 g)

private theorem qCa: g.T 2 5 14 → g.F 2 7 8 → g.F 8 9 14 → False:= fun a0 a1 a2=>
  fan g l25 l5e l27 l78 l89 l9e a0 a1 (u3 g) a2

private theorem qCb: g.F 5 6 12 → g.F 6 12 13 → g.F 2 5 6 → False:= fun a0 a1 a2=>
  cap g l25 l56 l6c lcd lde a2 a0 a1 (u7 g)

private theorem qCc: g.F 5 8 12 → g.F 8 12 13 → g.F 2 5 8 → False:= fun a0 a1 a2=>
  cap g l25 l58 l8c lcd lde a2 a0 a1 (u7 g)

private theorem qCd: g.T 7 10 14 → g.F 4 11 13 → g.T 4 7 10 → False:= fun a0 a1 a2=>
  fork g l47 l7a lae l4b lbd lde a2 a0 a1 (u6 g)

private theorem qCe: g.F 2 6 8 → g.F 8 9 14 → g.F 1 2 6 → False:= fun a0 a1 a2=>
  cap g l12 l26 l68 l89 l9e a2 a0 (u20 g) a1

private theorem qCf: g.F 5 9 12 → g.F 2 5 9 → g.F 9 12 13 → False:= fun a0 a1 a2=>
  qjG g a1 a0 a2 (u7 g)

private theorem qCg: g.T 6 9 14 → g.F 6 8 11 → False:= fun a0 a1=>
  qtY g a0 a1 (u6 g)

private theorem qCh: g.T 6 7 11 → g.T 7 11 13 → False:= fun a0 a1=>
  qjM g (u13 g) a0 a1

private theorem qCi: g.F 7 10 12 → g.F 10 12 13 → g.F 6 7 10 → False:= fun a0 a1 a2=>
  qjN g a2 a0 a1 (u7 g)

private theorem qCj: g.F 11 13 15 → g.T 12 14 15 → g.T 10 12 14 → False:= fun a0 a1 a2=>
  fork g lac lce lef lab lbd ldf a2 a1 (u25 g) a0

private theorem qCk: g.F 0 6 7 → g.T 0 9 10 → g.F 7 8 10 → False:= fun a0 a1 a2=>
  fan g l09 l9a l06 l67 l78 l8a a1 a0 (u11 g) a2

private theorem qCl: g.F 4 7 8 → g.F 3 4 7 → g.T 3 6 9 → False:= fun a0 a1 a2=>
  qjW g a2 a1 a0 (u3 g)

private theorem qCm: g.T 9 14 15 → g.F 10 14 15 → False:= fun a0 a1=>
  qjX g (u1 g) a0 a1

private theorem qCn: g.F 2 6 7 → g.T 2 9 10 → g.F 7 8 10 → False:= fun a0 a1 a2=>
  fan g l29 l9a l26 l67 l78 l8a a1 a0 (u11 g) a2

private theorem qCo: g.F 4 8 11 → g.T 4 6 9 → g.T 6 9 12 → False:= fun a0 a1 a2=>
  qjZ g a1 a2 a0 (u15 g)

private theorem qCp: g.T 2 9 14 → g.F 2 8 11 → False:= fun a0 a1=>
  qtZ g a0 a1 (u6 g)

private theorem qCq: g.F 4 7 11 → g.F 3 4 7 → g.T 3 6 9 → False:= fun a0 a1 a2=>
  qkb g a2 (u2 g) a1 a0

private theorem qCr: g.T 1 2 6 → g.T 2 6 9 → False:= fun a0 a1=>
  qkf g a0 a1 (u2 g)

private theorem qCs: g.F 3 4 6 → g.F 4 6 7 → False:= fun a0 a1=>
  qkh g a0 a1 (u11 g) (u3 g)

private theorem qCt: g.T 2 3 6 → g.T 3 6 7 → False:= fun a0 a1=>
  qki g (u10 g) a0 a1

private theorem qCu: g.F 6 10 11 → g.T 9 10 11 → False:= fun a0 a1=>
  qkk g (u2 g) a0 a1

private theorem qCv: g.F 9 12 13 → g.F 6 9 12 → g.F 2 6 9 → False:= fun a0 a1 a2=>
  qkm g a2 a1 a0 (u7 g)

private theorem qCw: g.T 7 9 12 → g.F 8 9 12 → False:= fun a0 a1=>
  p21 g l78 l89 l9c (u3 g) a0 a1

private theorem qCx: g.F 1 2 6 → g.T 2 3 6 → False:= fun a0 a1=>
  qkr g (u10 g) a0 a1

private theorem qCy: g.T 9 12 14 → g.F 10 12 14 → False:= fun a0 a1=>
  qku g (u1 g) a0 a1

private theorem qCz: g.T 2 3 4 → g.T 3 4 5 → False:= fun a0 a1=>
  qkv g (u10 g) a0 a1

private theorem qCA: g.F 5 7 8 → g.F 3 4 5 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  qkw g a1 a2 a0 (u3 g)

private theorem qCB: g.F 2 9 10 → g.F 9 10 11 → False:= fun a0 a1=>
  cap g l29 l9a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qCC: g.T 2 3 6 → g.T 3 6 8 → False:= fun a0 a1=>
  qkC g (u10 g) a0 a1

private theorem qCD: g.F 3 5 9 → g.F 5 9 10 → g.F 2 3 5 → False:= fun a0 a1 a2=>
  qkH g a2 a0 a1 (u1 g)

private theorem qCE: g.T 4 9 14 → g.F 4 8 11 → False:= fun a0 a1=>
  qub g a0 a1 (u6 g)

private theorem qCF: g.T 4 5 6 → g.T 5 6 9 → False:= fun a0 a1=>
  qlb g a0 a1 (u2 g)

private theorem qCG: g.F 4 6 8 → g.F 3 4 6 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  cap g l23 l34 l46 l68 l89 a2 a1 a0 (u20 g)

private theorem qCH: g.T 2 3 7 → g.T 3 7 11 → False:= fun a0 a1=>
  qlf g (u10 g) a0 a1

private theorem qCI: g.F 3 5 6 → g.F 5 6 8 → g.F 2 3 5 → False:= fun a0 a1 a2=>
  cap g l23 l35 l56 l68 l89 a2 a0 a1 (u20 g)

private theorem qCJ: g.T 2 5 9 → g.F 2 4 7 → g.F 4 7 8 → False:= fun a0 a1 a2=>
  qll g a0 a1 a2 (u3 g)

private theorem qCK: g.F 4 7 10 → g.F 7 10 11 → False:= fun a0 a1=>
  cap g l47 l7a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qCL: g.F 9 10 11 → g.T 9 10 12 → False:= fun a0 a1=>
  p01 g l9a lab lbc a0 a1 (u (quM g))

private theorem qCM: g.F 3 5 7 → g.F 5 7 8 → g.T 3 4 9 → False:= fun a0 a1 a2=>
  qly g a2 a0 a1 (u3 g)

private theorem qCN: g.T 9 13 15 → g.F 11 12 15 → False:= fun a0 a1=>
  fork g l89 l9d ldf l8b lbc lcf (u (quV g)) a0 (u15 g) a1

private theorem qCO: g.T 6 7 12 → g.T 7 12 13 → False:= fun a0 a1=>
  cup g l56 l67 l7c lcd (u13 g) a0 a1

private theorem qCP: g.T 1 4 7 → g.T 4 7 8 → False:= fun a0 a1=>
  cup g l14 l47 l78 l8b a0 a1 (u9 g)

private theorem qCQ: g.T 5 12 15 → g.F 10 14 15 → g.F 5 9 10 → False:= fun a0 a1 a2=>
  fan g l5c lcf l59 l9a lae lef a0 a2 (u1 g) a1

private theorem qCR: g.F 9 10 12 → g.F 10 12 13 → g.F 2 9 10 → False:= fun a0 a1 a2=>
  cap g l29 l9a lac lcd lde a2 a0 a1 (u7 g)

private theorem qCS: g.T 4 8 9 → g.T 9 10 11 → False:= fun a0 a1=>
  qmg g a0 (u5 g) a1

private theorem qCT: g.F 5 8 10 → g.F 8 10 11 → False:= fun a0 a1=>
  cap g l58 l8a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qCU: g.T 7 10 12 → g.F 7 11 13 → g.T 10 12 14 → False:= fun a0 a1 a2=>
  fork g l7a lac lce l7b lbd lde a0 a2 a1 (u6 g)

private theorem qCV: g.T 8 9 12 → g.T 9 12 14 → False:= fun a0 a1=>
  quj g a0 a1 (u6 g)

private theorem qCW: g.F 4 6 8 → g.T 4 7 8 → False:= fun a0 a1=>
  p31 g l46 l67 l78 a0 a1 (u11 g)

private theorem qCX: g.F 6 7 10 → g.F 7 10 11 → False:= fun a0 a1=>
  cap g l67 l7a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qCY: g.F 3 4 7 → g.F 4 7 8 → g.F 8 9 12 → False:= fun a0 a1 a2=>
  cap g l34 l47 l78 l89 l9c a0 a1 (u3 g) a2

private theorem qCZ: g.T 5 6 14 → g.F 8 9 14 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  qmV g a0 a2 (u3 g) a1

private theorem qDa: g.F 6 9 13 → g.F 2 6 9 → g.F 1 2 6 → False:= fun a0 a1 a2=>
  cap g l12 l26 l69 l9d lde a2 a1 a0 (u (quU g))

private theorem qDb: g.F 8 10 11 → g.T 9 10 11 → False:= fun a0 a1=>
  qne g (u5 g) a0 a1

private theorem qDc: g.F 7 10 11 → g.T 8 10 11 → False:= fun a0 a1=>
  qnf g (u9 g) a0 a1

private theorem qDd: g.T 4 5 7 → g.F 4 6 7 → False:= fun a0 a1=>
  qng g a0 a1 (u13 g)

private theorem qDe: g.F 3 9 12 → g.F 2 3 9 → g.F 9 12 13 → False:= fun a0 a1 a2=>
  cap g l23 l39 l9c lcd lde a1 a0 a2 (u7 g)

private theorem qDf: g.F 3 5 6 → g.F 5 6 8 → g.T 3 4 9 → False:= fun a0 a1 a2=>
  fan g l34 l49 l35 l56 l68 l89 a2 a0 a1 (u20 g)

private theorem qDg: g.T 4 5 12 → g.F 4 7 8 → g.F 8 9 12 → False:= fun a0 a1 a2=>
  qnq g a0 a1 (u3 g) a2

private theorem qDh: g.T 5 9 14 → g.F 5 8 11 → False:= fun a0 a1=>
  qun g a0 a1 (u6 g)

private theorem qDi: g.F 1 5 7 → g.T 1 2 9 → g.F 5 7 8 → False:= fun a0 a1 a2=>
  qnz g a1 a0 a2 (u3 g)

private theorem qDj: g.F 4 5 6 → g.F 5 6 9 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  qnC g a0 a1 a2 (u1 g)

private theorem qDk: g.T 3 5 7 → g.T 5 7 8 → False:= fun a0 a1=>
  qnF g a0 a1 (u9 g)

private theorem qDl: g.T 5 6 14 → g.F 5 8 11 → False:= fun a0 a1=>
  qup g a0 a1 (u6 g)

private theorem qDm: g.T 6 9 15 → g.F 8 9 15 → False:= fun a0 a1=>
  p21 g l68 l89 l9f (u20 g) a0 a1

private theorem qDn: g.T 5 8 9 → g.T 9 10 11 → False:= fun a0 a1=>
  qnU g a0 (u5 g) a1

private theorem qDo: g.T 4 6 14 → g.F 4 10 11 → False:= fun a0 a1=>
  fan g l46 l6e l4a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qDp: g.T 5 8 10 → g.F 5 11 13 → g.T 8 10 14 → False:= fun a0 a1 a2=>
  fork g l58 l8a lae l5b lbd lde a0 a2 a1 (u6 g)

private theorem qDq: g.F 8 9 12 → g.F 9 12 14 → False:= fun a0 a1=>
  qoa g (u11 g) (u3 g) a0 a1

private theorem qDr: g.F 7 8 12 → g.F 8 12 13 → False:= fun a0 a1=>
  qob g (u11 g) a0 a1 (u7 g)

private theorem qDs: g.T 2 3 4 → g.T 3 4 7 → False:= fun a0 a1=>
  qok g (u10 g) a0 a1

private theorem qDt: g.T 5 6 14 → g.F 5 10 11 → False:= fun a0 a1=>
  fan g l56 l6e l5a lab lbd lde a0 a1 (u25 g) (u6 g)

private theorem qDu: g.T 5 10 12 → g.F 5 11 13 → g.T 10 12 14 → False:= fun a0 a1 a2=>
  fork g l5a lac lce l5b lbd lde a0 a2 a1 (u6 g)

private theorem qDv: g.T 3 9 14 → g.F 3 8 11 → False:= fun a0 a1=>
  quv g a0 a1 (u6 g)

private theorem qDw: g.F 3 9 10 → g.F 10 14 15 → g.F 2 3 9 → False:= fun a0 a1 a2=>
  cap g l23 l39 l9a lae lef a2 a0 (u1 g) a1

private theorem qDx: g.F 5 6 9 → g.F 2 5 6 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  qpc g a1 a0 a2 (u1 g)

private theorem qDy: g.F 4 9 10 → g.F 3 4 9 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  qpw g a2 a1 a0 (u1 g)

private theorem qDz: g.T 6 12 14 → g.F 6 8 11 → False:= fun a0 a1=>
  quD g a0 a1 (u6 g)

private theorem qDA: g.F 6 10 13 → g.F 4 6 10 → g.F 2 4 6 → False:= fun a0 a1 a2=>
  cap g l24 l46 l6a lad lde a2 a1 a0 (u19 g)

private theorem qDB: g.F 5 12 13 → g.F 4 5 12 → g.F 2 4 5 → False:= fun a0 a1 a2=>
  qpW g a2 a1 a0 (u7 g)

private theorem qDC: g.T 4 9 14 → g.F 6 11 13 → g.F 4 6 11 → False:= fun a0 a1 a2=>
  fan g l49 l9e l46 l6b lbd lde a0 a2 a1 (u6 g)

private theorem qDD: g.T 2 3 5 → g.T 3 5 7 → False:= fun a0 a1=>
  qqm g (u10 g) a0 a1

private theorem qDE: g.F 6 10 12 → g.F 10 12 13 → g.F 2 6 10 → False:= fun a0 a1 a2=>
  qrM g a2 a0 a1 (u7 g)

private theorem qDF: g.F 10 12 13 → g.T 10 12 14 → False:= fun a0 a1=>
  qsr g a0 a1 (u19 g)

private theorem qDG: g.F 8 9 12 → g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  let v0:=u (fun z=>qyP g z a1 a2)
  let v4:=u (fun z=>qyO g v0 a0 z a1 (u (fun z=>qDn g z (u (qBs g a2)))))
  qua g (u (fun z=>qyA g (u (qCF g v4)) a1 z a2)) (u (fun z=>qxx g a0 (u (fun z=>qAE g z v4)) (u (qzj g v0)) z a1 a2))

set_option maxHeartbeats 1000000 in
private theorem qDH: g.F 2 3 4 → g.F 6 9 10 → False:= fun a0 a1=>
  let v1:=u (fun z=>qvp g (u (fun z=>qyK g z a1)) z a1)
  let v4:=u (qCr g (u (fun z=>qxO g z a1)))
  let v6:=u (fun z=>qBu g z (u (fun z=>qyJ g z a1)))
  let v11:=u (qBs g a1)
  let v14:=u (qBa g a1)
  let v15:=u (fun z=>qDG g z a0 a1)
  let v16:=u (qCV g v15)
  let v19:=u (fun z=>qyN g v16 z a0 a1)
  let v26:=u (fun z=>qur g z (u (fun z=>qDx g v19 z a1)))
  let v28:=u (fun z=>qAT g z (u (fun z=>qyA g v19 a0 z a1)))
  qpb g (u (fun z=>qdt g (u (fun z=>qrp g v28 v26 z (u (fun z=>qgX g v19 z v14)))) a0 z (u (fun z=>qCS g z v11)))) (u (fun z=>qrK g (u (fun z=>qar g v28 v26 z (u (fun z=>qBZ g z v19 a1)))) (u (fun z=>qAs g z (u (fun z=>qxl g z v19 (u (qiQ g v15 (u (fun z=>qCv g z (u (fun z=>qtF g a1 z v6)) v4)))) (u (fun z=>qAE g z (u (fun z=>qDj g z v19 a1)))) (u (fun z=>qbV g a0 (u (fun z=>qvJ g z v1)) z (u (fun z=>qmZ g v14 z v16)))) a0 v1)))) z (u (fun z=>qAg g z (u (qmB g v4 a1 v6)))))) (u (fun z=>qDb g z v11))

private theorem qDI: g.F 5 6 9 → g.F 2 5 12 → g.F 6 9 10 → False:= fun a0 a1 a2=>
  qar g (u (fun z=>qzn g z (u (fun z=>qDH g z a2)))) (u (fun z=>qur g z (u (fun z=>qDx g a0 z a2)))) a1 (u (fun z=>qBZ g z a0 a2))

private theorem qDJ: g.T 5 7 8 → g.T 2 6 7 → g.T 4 5 8 → g.T 1 2 6 → False:= fun a0 a1 a2 a3=>
  qmH g a3 a1 (u (fun z=>qcz g z a2 (u (qzi g a0)))) (u (fun z=>qzj g z a0))

private theorem qDK: g.T 3 6 9 → g.F 6 9 10 → False:= fun a0 a1=>
  let v0:=u (fun z=>qDH g z a1)
  let v1:=u (qDs g v0)
  let v3:=u (fun z=>qxO g z a1)
  let v4:=u (qCr g v3)
  let v8:=u (fun z=>qAg g z (u (qmB g v4 a1 (u (fun z=>qBu g z (u (fun z=>qyJ g z a1)))))))
  let v10:=u (qBs g a1)
  let v13:=u (fun z=>qqQ g a0 (u (qCz g v0)) z (u (fun z=>qDn g z v10)))
  let v17:=u (fun z=>qnS g (u (fun z=>qCl g z v1 a0)) z (u (fun z=>qDb g z v10)))
  let v18:=u (fun z=>qvm g z v17 v8)
  let v27:=u (qaI g (u (fun z=>qAJ g z v13)) (u (fun z=>qCF g z (u (fun z=>qDI g z (u (fun z=>qez g z (u (qBV g (u (fun z=>qml g v3 z v18)))) v17 v8)) a1)))) (u (fun z=>qnl g z (u (fun z=>qDJ g z v18 v13 v3)) v17 v8)))
  qsv g (u (fun z=>qCq g z v1 a0)) (u (fun z=>qzL g z (u (qpA g v3 v18)) v27)) (u (qvo g (u (qvX g v27 v17)) (u (qvG g v4 a1))))

private theorem qDL: g.F 6 9 10 → False:= fun a0=>
  let v1:=u (fun z=>qDb g z (u (qBs g a0)))
  let v13:=u (fun z=>qDK g z a0)
  let v15:=u (fun z=>qBT g v13 z a0)
  let v16:=u (qCt g v15)
  let v18:=u (fun z=>quz g v16 z (u (fun z=>qAg g z (u (qmB g (u (qCr g (u (fun z=>qxO g z a0)))) a0 (u (fun z=>qBu g z (u (fun z=>qyJ g z a0)))))))))
  let v20:=u (fun z=>qnB g z v18 v1)
  qCF g (u (qBj g (u (fun z=>qiv g (u (fun z=>qsM g (u (fun z=>qyU g z (u (fun z=>qgU g v13 z a0)) (u (fun z=>qBE g z (u (fun z=>qmp g z v18 v1)))))) v15 z (u (fun z=>qzN g z (u (fun z=>qvp g (u (fun z=>qyK g z a0)) z a0)))))) z (u (qCA g v20 (u (qCz g (u (fun z=>qDH g z a0)))))))) v15)) (u (fun z=>qDx g z (u (qur g (u (fun z=>qwc g z (u (fun z=>qzB g (u (fun z=>qzc g z v16)) z v20)))))) a0))
private theorem u0: g.T 6 9 10:=u (qDL g)

private theorem qDM: g.F 7 9 10 → False:= fun a0=>
  qzJ g (u0 g) a0

private theorem qDN: g.T 5 8 11 → g.F 9 12 14 → g.F 3 4 7 → g.F 4 7 11 → g.F 8 10 14 → g.T 1 2 5 → g.F 2 3 9 → g.F 5 8 10 → g.T 8 10 11 → g.T 4 5 6 → g.F 0 1 2 → g.T 4 6 7 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v0:=u (qur g a5)
  let v5:=u (fun z=>qjo g z a0 a2 a3)
  let v8:=u (fun z=>qif g z v5 a7 a12)
  qgD g (u (fun z=>qBe g (u (fun z=>qbk g (u (fun z=>qdN g (u (fun z=>qqY g z a6 v8 a1)) (u (fun z=>qme g z v5 a7 a4)) z (u (fun z=>qvU g z a9)))) z a11)) z (u (fun z=>qte g a10 z (u (fun z=>qit g z (u (fun z=>qqI g a5 z a0)) a7 a12)) a1)))) (u (fun z=>qrB g v0 (u (fun z=>qoZ g a9 z (u (quQ g (u (fun z=>qoR g v0 (u (qCF g a9)) z a1)) (u (qDe g v8 a6)))))) z a12)) a8

private theorem qDO: g.F 5 8 11 → g.T 6 9 12 → g.F 4 7 10 → g.T 3 4 7 → g.T 12 14 15 → g.T 1 2 5 → g.T 8 10 11 → g.F 5 6 9 → g.T 1 2 6 → g.F 3 4 5 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v0:=u (fun z=>qDs g z a3)
  let v2:=u (qur g a5)
  let v4:=u (fun z=>qzq g z a0)
  let v7:=u (fun z=>qfR g v0 a9 z (u (fun z=>qDh g z a0)))
  let v8:=u (qdR g a8 (u (qrD g v2 v4)))
  let v12:=u (fun z=>qCf g z (u (fun z=>qrm g v2 z (u (qCr g a8)))) (u (fun z=>quQ g a1 z v8)))
  let v14:=u (fun z=>qnt g v7 v12 z a10)
  fork g l02 l25 l58 l01 l13 l38 (u (fun z=>qgy g z v2 a7 (u (fun z=>qCg g z v8)))) v4 (u (fun z=>qeq g z (u (fun z=>qjK g a5 v4 z (u (fun z=>qpb g z v14 a6)))) a3)) (u (fun z=>qcm g z (u (fun z=>qlU g (u (fun z=>p01 g l23 l34 l48 v0 z (u (fun z=>qud g z v14)))) z a10 (u (fun z=>qP g (u (qps g v7 v12 a2)) z a4)))) a6))

private theorem qDP: g.T 7 11 13 → g.T 4 7 11 → g.T 8 9 14 → g.F 2 9 14 → g.F 4 7 8 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5=>
  qlV g a5 (u (fun z=>qvu g z (u (fun z=>qfF g z a1 a0)) a4)) a3 (u (fun z=>qvF g a2 z (u (qsv g a1 a0))))

private theorem qDQ: g.F 7 11 13 → g.F 3 4 7 → g.F 2 5 6 → g.F 2 3 9 → g.F 5 8 10 → g.F 4 7 8 → g.T 8 10 11 → g.F 5 6 9 → g.F 6 7 11 → g.F 0 1 2 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (qCV g (u (qCY g a1 a5)))
  let v4:=u (fun z=>qrA g (u (fun z=>qoR g a2 a7 z v1)) z a8 a0)
  let v10:=u (fun z=>qey g (u (fun z=>qAd g z (u (fun z=>qif g (u (fun z=>qDe g z a3 v4)) z a4 a10)))) z a7 (u (fun z=>qBH g z a8 a0)))
  let v12:=u (fun z=>qk g v10 z a1 a5)
  let v16:=u (fun z=>qit g z (u (fun z=>qfs g a2 z v12)) a4 a10)
  qdd g (u (fun z=>qiF g (u (fun z=>qzU g z v16 v4)) z (u (fun z=>qvg g z v10)) (u (fun z=>qvZ g z a1 a5)))) (u (fun z=>quO g (u (fun z=>qte g a9 z v16 v1)) z (u (fun z=>qqo g z (u (fun z=>qrB g a2 v12 z a10)) a6)))) (u (fun z=>qAy g a8 z a0))

private theorem qDR: g.F 2 5 6 → g.F 3 4 7 → g.F 5 6 8 → g.F 2 6 8 → g.T 7 11 13 → g.F 2 3 9 → g.F 5 8 10 → g.F 4 7 8 → g.T 8 10 11 → g.F 1 4 5 → g.F 0 1 2 → g.T 4 6 7 → g.F 5 8 9 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v1:=u (qCV g (u (qCY g a1 a7)))
  let v2:=u (fun z=>qrD g a0 z a3)
  let v7:=u (fun z=>qte g a10 z (u (fun z=>qit g z v2 a6 a13)) v1)
  let v12:=u (fun z=>qjo g z (u (qzq g v2)) a1 (u (fun z=>qfF g (u (fun z=>qvu g v7 z a7)) z a4)))
  qCI g (u (qvg g (u (fun z=>qqg g v7 z v12 a12)))) a2 (u (fun z=>qdN g (u (fun z=>qqY g z a5 (u (fun z=>qif g z v12 a6 a13)) v1)) z (u (fun z=>qbk g z (u (fun z=>qBe g z (u (fun z=>qgD g z (u (fun z=>qrB g a0 a2 z a13)) a8)) v7)) a11)) a9))

private theorem qDS: g.F 3 4 7 → g.F 5 6 8 → g.F 2 6 8 → g.T 7 11 13 → g.F 2 3 9 → g.F 5 8 10 → g.F 4 7 8 → g.T 8 10 11 → g.F 1 4 5 → g.F 6 7 13 → g.F 0 1 2 → g.T 4 6 7 → g.F 5 7 8 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v5:=u (fun z=>qri g a4 z (u (fun z=>qvZ g z a0 a6)))
  let v9:=u (fun z=>qur g z (u (fun z=>qDR g z a0 a1 a2 a3 a4 a5 a6 a7 a8 a10 a11 (u (quC g a12)) a13)))
  let v10:=u (qwc g v9)
  let v11:=u (fun z=>qbQ g v9 z v5)
  let v14:=u (qrp g a10 v9 v5)
  let v25:=u (qjo g (u (fun z=>qe g (u (qBk g v11 a10)) v10 z a5)) (u (qDh g v14)) a0)
  fork g l68 l8c lce l67 l7d lde (u (fan g l29 l9c l23 l36 l68 l8c (u (fun z=>qte g a10 v11 z (u (qCV g (u (qCY g a0 a6)))))) (u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z v10 a12)))))) (u (fun z=>qqo g z (u (fun z=>qjL g (u (qnm g a10 v9 v5)) a1 z a13)) a7)))) (u (fun z=>fan g l59 l9f l58 l8c lce lef (u (qid g a10 v9 v5)) (u (fun z=>p11 g l58 l8a lac a5 z a13)) z (u (fun z=>qCj g (u (qsv g v25 a3)) z (u (qkQ g v14 a5 a13)))))) a9 (u (fun z=>qrX g (u (fun z=>qpl g v25 z a3)) z (u (qAj g (u (fun z=>qBz g z a6 a0))))))

private theorem qDT: g.T 2 9 12 → g.T 2 5 8 → g.F 1 2 5 → g.F 2 3 4 → g.F 2 6 8 → g.T 6 10 11 → g.F 5 8 10 → g.T 8 10 11 → g.F 0 1 2 → g.F 2 4 6 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (fun z=>qgD g z (u (fun z=>qjj g a0 a4 z a10)) a7)
  let v2:=u (fun z=>qCG g v1 z a3)
  let v5:=u (qrp g a8 a2 (u (fun z=>qAR g z v1 a9)))
  qdB g v2 (u (qtd g a1 (u (qDh g v5)) a9)) (u (fun z=>qBY g (u (qgN g a0 a9 (u (fun z=>qpk g v2 z a5)))) z (u (qkQ g v5 a6 a10))))

private theorem qDU: g.T 9 12 14 → g.F 1 2 5 → g.F 2 3 4 → g.F 5 6 8 → g.T 6 8 11 → g.T 8 10 11 → g.F 0 1 2 → g.F 2 4 6 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v4:=u (fun z=>qvc g a7 z (u (fun z=>qCV g z a0)))
  qnm g a6 a1 (u (fun z=>qcN g z a2 (u (fun z=>qsC g z v4 a4)) (u (fun z=>qU g z (u0 g) (u (qAQ g a0)))))) (u (fun z=>qjL g z a3 (u (fun z=>qgD g v4 z a5)) a8))

private theorem qDV: g.F 1 2 5 → g.F 2 3 4 → g.F 5 6 8 → g.F 2 6 8 → g.T 6 8 11 → g.F 4 8 9 → g.F 5 8 10 → g.T 8 10 11 → g.F 0 1 2 → g.F 2 4 6 → g.F 5 8 9 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v1:=u (fun z=>qtK g a9 z a3)
  let v7:=u (fun z=>qte g a8 z (u (fun z=>qDT g z (u (fun z=>qsk g a8 a0 z a10)) a0 a1 a3 (u (fun z=>qhV g a4 z a7)) a6 a7 a8 a9 a11)) (u (fun z=>qDU g z a0 a1 a2 a4 a7 a8 a9 a11)))
  let v8:=u (qbQ g a0 v7)
  qlJ g v7 (u (fun z=>qjn g z (u (fun z=>qdt g v8 a1 z a5)) (u (qvE g v1)))) (u (fun z=>qsC g z (u (fun z=>qAR g v8 z a9)) a4)) (u (fun z=>qU g z (u0 g) (u (qAG g (u (fun z=>qwo g v8 v1 a5 a1 z a7))))))

private theorem qDW: g.T 10 11 12 → g.T 3 4 10 → g.T 4 6 9 → g.T 5 14 15 → g.F 5 6 9 → g.T 7 10 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  fan g l5e lef l56 l69 l9d ldf a3 a4 (u (fun z=>qAq g (u (fun z=>qju g a1 z a0)) z a2)) (u (fun z=>qCN g z (u (cup g l7a lab lbc lcf a5 a0))))

private theorem qDX: g.T 3 4 7 → g.T 5 14 15 → g.T 6 9 12 → g.T 2 5 9 → g.F 9 12 13 → g.F 3 4 6 → g.F 8 9 14 → g.F 9 10 11 → g.T 4 8 10 → g.F 5 6 9 → g.T 7 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v2:=u (qBL g a0)
  let v3:=u (fun z=>qDs g z a0)
  let v6:=u (qcN g a3 v3 a5)
  let v10:=u (fun z=>p10 g l34 l48 l8a (u (fun z=>qdt g a3 v3 z (u (qAI g v2)))) z a8)
  let v11:=u (fun z=>qDW g z v10 v6 a1 a9 a10)
  let v14:=u (qtk g (u (qoP g v6 a2 (u (qug g (u (fun z=>qAl g z a6 v2)))))) (u (fun z=>qBt g z a7 v11)))
  fork g l25 l59 l9c l24 l4a lac a3 (u (fun z=>qtt g a1 z a4 v14)) (u (fun z=>quy g z (u (fun z=>qjb g v6 a2 z v11)))) (u (fun z=>qnL g v10 z (u (fun z=>qlv g (u (qzK g a6)) (u (qCL g a7)) z v14))))

private theorem qDY: g.T 5 9 12 → g.T 11 12 13 → g.F 3 4 11 → g.T 4 7 10 → g.T 3 5 9 → g.T 2 5 9 → g.T 9 14 15 → g.F 9 10 12 → g.F 2 7 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qlv g a6 a7 (u (qpC g a3 (u (fork g l25 l59 l9c l27 l7a lac a5 a0 a8)))) (u (qcq g (u (qgq g a4 a0 a2)) a1))

private theorem qDZ: g.F 3 4 7 → g.F 1 2 5 → g.F 2 3 9 → g.F 5 8 10 → g.F 4 7 8 → g.T 8 10 11 → g.T 4 5 6 → g.T 2 6 7 → g.T 1 2 6 → g.T 4 6 7 → g.F 5 7 8 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v4:=u (fun z=>qqv g z a8 a7)
  let v8:=u (qgX g (u (qCF g a6)) (u (qrp g v4 a1 (u (fun z=>qri g a2 z (u (fun z=>qvZ g z a0 a4)))))))
  let v9:=u (qCg g v8)
  qDS g a0 (u (fun z=>qoZ g a6 z v9)) (u (fun z=>qdR g a8 z v9)) (u (qBH g v8 (u (qpA g a8 a7)))) a2 a3 a4 a5 (u (fun z=>qvU g z a6)) (u (cup g l12 l26 l67 l7d a8 a7)) v4 a9 a10 a11

private theorem qEa: g.F 2 5 9 → g.F 9 12 14 → g.F 2 3 4 → g.T 2 5 8 → g.F 1 2 5 → g.F 5 8 10 → g.T 8 10 11 → g.F 5 6 9 → g.F 0 1 2 → g.T 1 2 6 → g.F 2 4 6 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v4:=u (qCg g (u (qgX g a7 (u (qrp g a8 a4 a0)))))
  qDT g (u (fun z=>qte g a8 (u (fun z=>qbQ g a4 z a0)) z a1)) a3 a4 a2 (u (fun z=>qdR g a9 z v4)) (u (fun z=>qhV g v4 z a6)) a5 a6 a8 a10 a11

set_option maxHeartbeats 1000000 in
private theorem qEb: g.F 9 10 11 → g.F 2 3 4 → g.T 6 9 12 → g.T 2 5 8 → g.F 1 2 5 → g.T 8 10 11 → g.F 5 6 9 → g.T 4 5 8 → g.T 2 6 7 → g.T 1 2 6 → g.F 2 4 6 → g.F 3 4 5 → g.T 7 8 10 → g.F 8 10 12 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v1:=u (fun z=>qnS g z a12 a5)
  let v12:=u (fun z=>qEa g z (u (fun z=>qAQ g z a0)) a1 a3 a4 (u (fun z=>qmo g a7 z a5)) a5 a6 (u (fun z=>qqv g z a9 a8)) a9 a10 a13)
  let v13:=u (fun z=>qAR g v12 z a10)
  let v15:=u (fun z=>qwo g v12 z (u (qAI g v1)) a1 (u (fun z=>qAG g z a0)) a5)
  let v18:=u (qAs g v15)
  let v21:=u (qqx g v13 v18)
  let v27:=u (fun z=>qcN g v12 a1 z (u (fun z=>qCo g v18 z a2)))
  let v33:=u (qtt g (u (qqq g a1 a11 (u (fun z=>qAk g z v18)))) (u (fun z=>qnt g (u (fun z=>qfR g a1 a11 z (u (fun z=>qDh g z (u (qrN g a7 v18)))))) z (u (qud g v15)) a13)) (u (fun z=>quQ g a2 z v21)))
  let v34:=u (fun z=>qtk g z (u (fun z=>qBt g z a0 (u (qBb g a5)))) v33)
  let v37:=u (fun z=>qBU g (u (fun z=>qip g v27 z (u (qCH g (u (fun z=>qmK g (u (qjy g a4 a9)) (u (fun z=>qzE g z v21)) z (u (fun z=>qhs g z a12 a5)))))) v34)) z a10)
  qiH g (u (fun z=>qCi g (u (qtG g a12 (u (fun z=>qpu g z (u (qsF g (u (fun z=>qmL g v13 z (u (qug g (u (fun z=>qCJ g v12 z v1)))) v34)) v37)) v33)))) z (u (qkc g a9 a8)))) (u (qY g a12 (u (qpd g (u (fun z=>qgD g v13 z a5)) (u (fun z=>qDA g z (u (fun z=>qpk g v27 z (u (fun z=>fork g l6c lcd ldf l6a lab lbf v37 v33 z (u (qqX g a12 a5)))))) a10)))))) v33

set_option maxHeartbeats 1000000 in
private theorem qEc: g.F 8 10 12 → g.F 3 6 9 → g.T 2 5 12 → g.T 8 10 11 → g.T 4 5 6 → g.T 7 8 10 → g.T 2 5 9 → g.F 2 3 4 → g.F 1 2 5 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v3:=u (qzj g (u (qAM g a4)))
  let v6:=u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z (u (qwc g a8)) v3)))))
  let v7:=u (qex g a2 v6 a1)
  let v9:=u (qCF g a4)
  let v10:=u (fun z=>qqt g a9 a8 z v9)
  let v15:=u (fun z=>qpb g (u (fun z=>qdt g a6 a7 z (u (qAI g (u (qBL g (u (quH g v10 a7)))))))) z a3)
  let v16:=u (fun z=>qwt g z a8)
  let v17:=u (fun z=>qAR g a6 z v16)
  let v19:=u (fun z=>qAE g z a4)
  let v20:=u (quC g v3)
  let v26:=u (qAs g (u (fun z=>qrK g a2 z v15 a0)))
  let v29:=u (qqx g v17 v26)
  let v34:=u (fun z=>qEb g z a7 v7 (u (fun z=>qsk g a9 a8 z v20)) a8 a3 v9 (u (fun z=>qbu g a7 v19 z v20)) (u (qAK g v10)) (u (fun z=>qlK g a9 z (u (fun z=>qjv g v6 z a1)) (u (fun z=>qCg g z v29)))) v16 v19 a5 a0)
  qpd g (u (fun z=>qgD g v17 z a3)) (u (fun z=>qDA g z (u (fun z=>qpk g (u (fun z=>qcN g a6 a7 z (u (fun z=>qmj g z v7 v15 a0)))) z (u (fun z=>qCu g z v34)))) v16)) (u (fun z=>qY g a5 z (u (qmR g (u (qqq g a7 v19 (u (fun z=>qAk g z v26)))) (u (fun z=>qdp g a6 z v34)) (u (fun z=>quc g (u0 g) z v29))))))

private theorem qEd: g.F 6 8 11 → g.T 7 8 12 → g.F 10 12 13 → g.T 6 9 12 → g.F 3 6 9 → g.F 3 7 8 → g.F 2 3 6 → g.T 2 5 6 → g.T 2 5 9 → g.F 2 3 4 → g.F 2 4 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v4:=u (qug g (u (fun z=>qCJ g a8 z (u (qBL g (u (quH g a7 a9)))))))
  let v12:=u (qlv g (u (qlj g a6 a4 (u (fun z=>qCg g z a0)))) (u (fun z=>qBG g a0 z (u0 g))) a2)
  let v14:=u (fun z=>qtk g z (u (qzS g a0)) v12)
  qip g (u (fun z=>qcN g a8 a9 z (u (fun z=>qoP g z a3 v4 v14)))) (u (fun z=>qBU g z (u (fun z=>qsF g (u (fun z=>qmL g (u (fun z=>qAR g a8 z a10)) z v4 v14)) z (u (fun z=>qpu g a1 z v12)))) a10)) (u (qCH g (u (fun z=>qmK g a7 (u (fun z=>qzE g z a0)) z a5)))) v14

private theorem qEe: g.T 6 8 11 → g.T 8 10 11 → g.F 4 8 9 → g.T 4 6 8 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  qwo g a4 (u (fun z=>qAs g z (u (fun z=>qqx g a3 z a0)))) a2 a5 (u (fun z=>qAG g z (u (qU g (u (qcN g a4 a5 (u (fun z=>qsC g z a3 a0)))) (u0 g))))) a1

private theorem qEf: g.T 4 6 9 → g.T 6 9 12 → g.F 4 8 9 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  qwo g a4 (u (fun z=>qAs g z (u (fun z=>qCo g z a0 a1)))) a2 a5 (u (fun z=>qAG g z (u (qU g a0 (u0 g))))) a3

private theorem qEg: g.T 7 8 10 → g.F 6 8 11 → g.F 2 4 6 → g.F 3 6 9 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qCC g z (u (fun z=>qBc g z a1)))
  let v3:=u (fun z=>qrm g z a5 (u (fun z=>qjv g v1 z a3)))
  let v4:=u (fun z=>qur g z v3)
  let v13:=u (fun z=>qAT g z (u (fun z=>qCJ g a5 z (u (qBL g (u (quH g v3 a6)))))))
  let v14:=u (fun z=>qar g v13 v4 z (u (fun z=>qkj g (u (fun z=>qz g (u (qAh g v3)) z (u (fun z=>qCg g z a1)))) z (u (fun z=>qDz g z a1)))))
  let v19:=u (fun z=>qEc g z a3 v14 a4 (u (qfy g (u (qtT g v4)) v3)) a0 a5 a6 v4 v13)
  qEd g a1 (u (fun z=>qcx g a0 z v19)) (u (qjr g a0 v19)) (u (qex g v14 v1 a3)) a3 (u (fun z=>qhs g z a0 a4)) v1 v3 a5 a6 a2

set_option maxHeartbeats 1000000 in
private theorem qEh: g.F 6 8 11 → g.F 2 4 6 → g.F 3 6 9 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v2:=u (fun z=>qCg g z a0)
  let v4:=u (fun z=>qBG g a0 z (u0 g))
  let v5:=u (fun z=>qCC g z (u (fun z=>qBc g z a0)))
  let v7:=u (fun z=>qjv g v5 z a2)
  let v8:=u (fun z=>qrm g z a4 v7)
  let v11:=u (fun z=>qur g z v8)
  let v15:=u (qBL g (u (quH g v8 a5)))
  let v16:=u (fun z=>qkj g (u (fun z=>qz g (u (qAh g v8)) z v2)) z (u (fun z=>qDz g z a0)))
  let v21:=u (fun z=>qAT g z (u (fun z=>qCJ g a4 z v15)))
  let v28:=u (qex g (u (fun z=>qar g v21 v11 z v16)) v5 a2)
  let v33:=u (fun z=>qEg g z a0 a1 a2 a3 a4 a5)
  let v35:=u (fun z=>qeO g a4 z (u (qBV g (u (fun z=>qml g (u (fun z=>qlK g v21 z v7 v2)) z (u (qAK g v8)))))) v33)
  qpv g (u (fun z=>qwC g z (u (fun z=>qEf g z v28 (u (qAI g v15)) a3 a4 a5)) (u (qCV g (u (qDg g (u (fun z=>qik g a5 (u (fun z=>qAE g z (u (qfy g (u (qtT g v11)) v8)))) z v16)) v15)))) v33)) (u (fun z=>qAe g v4 z v35)) (u (qtt g (u (qkl g v21 v11 (u (fun z=>qct g z v5 a2 v2)))) (u (fun z=>qV g v35 z v4)) (u (fun z=>quQ g v28 z a0))))

private theorem qEi: g.T 4 8 9 → g.F 3 6 9 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qAI g z a0)
  qjv g (u (fun z=>qCt g z (u (fun z=>qzV g z (u (fun z=>qvn g z (u (qCS g a0)))) (u (fun z=>qnS g v0 z a2)))))) (u (qrm g (u (fun z=>quH g z a4 (u (fun z=>qBL g z v0)))) a3)) a1

private theorem qEj: g.F 2 4 6 → g.F 3 6 9 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  qEe g (u (fun z=>qEh g z a0 a1 a2 a3 a4)) a2 (u (fun z=>qEi g z a1 a2 a3 a4)) (u (fun z=>qAR g a3 z a0)) a3 a4

private theorem qEk: g.T 2 4 6 → g.T 2 5 9 → False:= fun a0 a1=>
  qrm g (u (qur g (u (qwt g a0)))) a1 (u (qCr g (u (fun z=>qvN g z a0))))

private theorem qEl: g.T 1 2 5 → g.T 2 5 9 → False:= fun a0 a1=>
  let v0:=u (qur g a0)
  qqc g v0 (u (qrm g v0 a1)) (u (fun z=>qzh g z (u (qpT g a0 a1))))

private theorem qEm: g.T 5 7 8 → g.T 2 6 7 → g.T 4 5 10 → g.T 7 10 11 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  qjk g (u (fun z=>qei g a1 a4 z (u (fun z=>qzj g z a0)))) a2 (u (fun z=>qkA g (u (qAV g a0)) z a3))

private theorem qEn: g.F 2 5 6 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v6:=u (fun z=>qEl g z a2)
  let v7:=u (qtT g v6)
  let v8:=u (qrm g a0 a2)
  let v13:=u (fun z=>qEm g z (u (qAc g (u (fun z=>qjy g v6 z a0)))) (u (qmz g v8 (u0 g) v7)) (u (fun z=>qDc g z a1)) a3)
  let v17:=u (fun z=>qnS g z (u (qoM g (u (qqc g a0 v8)) (u0 g) v13)) a1)
  qDl g (u (qhn g (u (fun z=>qAT g z (u (fun z=>qCJ g a2 z v17)))) v6 a0)) (u (qrN g (u (fun z=>qcy g v8 v7 z (u (quC g v13)))) (u (qAs g (u (fun z=>qwo g a2 z (u (qAI g v17)) a3 (u (fun z=>qAG g z (u (qnV g (u (fun z=>qEj g (u (fun z=>qEk g z a2)) z a1 a2 a3)) (u0 g))))) a1))))))

private theorem qEo: g.T 4 6 9 → g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qEk g z a2)
  let v3:=u (qnV g (u (fun z=>qEj g v1 z a1 a2 a3)) (u0 g))
  let v5:=u (fun z=>qEn g z a1 a2 a3)
  let v8:=u (qAI g (u (qBL g (u (quH g v5 a3)))))
  let v18:=u (qAh g v5)
  qiQ g (u (fun z=>qDq g z (u (fun z=>qAQ g z v3)))) (u (fun z=>qzD g z v18 (u (fun z=>qEf g a0 z v8 a1 a2 a3)))) (u (fun z=>qxl g (u (qAs g (u (fun z=>qwo g a2 z v8 a3 (u (fun z=>qAG g z v3)) a1)))) v18 z (u (fun z=>qAE g z (u (qfy g (u (qtT g (u (fun z=>qEl g z a2)))) v5)))) (u (fun z=>qbV g a3 (u (fun z=>qvJ g z a0)) z (u (fun z=>qDz g z (u (fun z=>qEe g z a1 v8 (u (fun z=>qAR g a2 z v1)) a2 a3)))))) a3 a0))

set_option maxHeartbeats 1000000 in
private theorem qEp: g.T 8 10 11 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  let v1:=u (fun z=>qEl g z a1)
  let v3:=u (fun z=>qEk g z a1)
  let v4:=u (fun z=>qAR g a1 z v3)
  let v7:=u (qnV g (u (fun z=>qEj g v3 z a0 a1 a2)) (u0 g))
  let v12:=u (fun z=>qEn g z a0 a1 a2)
  let v14:=u (qAh g v12)
  let v19:=u (qBL g (u (quH g v12 a2)))
  let v20:=u (fun z=>qAE g z (u (qfy g (u (qtT g v1)) v12)))
  let v21:=u (quC g (u (qBg g (u (qzF g v12)))))
  let v23:=u (fun z=>qCJ g a1 z v19)
  let v25:=u (fun z=>qEe g z a0 (u (qAI g v19)) v4 a1 a2)
  let v26:=u (fun z=>qAT g z v23)
  let v29:=u (fun z=>qCg g z v25)
  let v33:=u (qlx g (u (fun z=>qfR g a2 v20 z (u (fun z=>qgX g v14 z v29)))) (u (fun z=>qAG g z v7)) v19)
  let v37:=u (fun z=>qEo g z a0 a1 a2)
  let v43:=u (qEb g v7 a2 (u (fun z=>qkZ g v3 v37 z (u (fun z=>qAQ g z v7)))) (u (fun z=>qsk g v26 v1 z v21)) v1 a0 v14 (u (fun z=>qbu g a2 v20 z v21)) (u (qAK g v12)) (u (fun z=>qlK g v26 z (u (fun z=>qdw g v3 z v37)) v29)) v3 v20 v33)
  let v46:=u (qlv g (u (qnO g v3 v37 v29)) (u (qCL g v7)) (u (qjr g v33 v43)))
  let v47:=u (fun z=>qtk g z (u (fun z=>qBt g z v7 (u (qBb g a0)))) v46)
  qBU g (u (fun z=>qip g (u (fun z=>qcN g a1 a2 z v37)) z (u (qCH g (u (fun z=>qmK g v12 (u (fun z=>qzE g z v25)) z (u (fun z=>qhs g z v33 a0)))))) v47)) (u (fun z=>qsF g (u (fun z=>qmL g v4 z (u (qug g v23)) v47)) z (u (fun z=>qpu g (u (fun z=>qcx g v33 z v43)) z v46)))) v3

private theorem qEq: g.F 5 6 9 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  let v0:=u (fun z=>qEp g z a1 a2)
  let v1:=u (qDb g v0)
  let v4:=u (fun z=>qBP g z v0 (u (fun z=>qDq g z (u (fun z=>qAQ g z v1)))))
  let v5:=u (fun z=>qvy g z v0)
  let v6:=u (fun z=>qzx g z v5)
  let v12:=u (fun z=>qEl g z a1)
  let v14:=u (fun z=>qbn g (u (qtT g v12)) z a0 v6)
  let v19:=u (quH g (u (fun z=>qlR g v12 z a0 v6)) a2)
  qqq g a2 (u (fun z=>qAE g z v14)) (u (fun z=>qAL g z v5 (u (qBL g v19)))) (u (fun z=>qDX g v19 z (u (qzD g v4 a0)) a1 v4 (u (fun z=>qiz g z (u (fun z=>qAR g a1 z (u (fun z=>qEk g z a1)))) (u (fun z=>qBO g z v0)))) v5 v1 (u (fun z=>qBm g z v0)) a0 (u (qCX g (u (qBR g v14))))))

private theorem qEr: g.F 3 4 5 → g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  let v3:=u (fun z=>qvy g z (u (fun z=>qEp g z a1 a2)))
  qCZ g (u (qbD g a2 a0 (u (fun z=>qCF g z (u (fun z=>qEq g z a1 a2)))))) v3 (u (qzj g (u (qei g (u (fun z=>qAD g z v3)) a2 a0))))

private theorem qEs: g.T 2 5 9 → g.F 2 3 4 → False:= fun a0 a1=>
  let v2:=u (qtT g (u (fun z=>qEl g z a0)))
  let v5:=u (fun z=>qEq g z a0 a1)
  let v8:=u (qrm g (u (fun z=>qAh g z v5)) a0)
  let v10:=u (fun z=>qEr g z a0 a1)
  let v11:=u (qjk g v10 (u (qmz g v8 (u0 g) v2)))
  let v14:=u (qcy g v8 v2 (u (fun z=>qpB g v10 z (u (fun z=>qCT g z (u (fun z=>qEp g z a0 a1)))))))
  qkV g v8 v2 (u (fun z=>qzj g z (u (fun z=>quC g z v14)))) (u (qyS g (u (fun z=>qzo g z (u (qBK g v14)) (u (qgj g v2 (u (fun z=>qCF g z v5)) (u (fun z=>qDt g z v11)))))) v11))

private theorem qEt: g.F 8 10 11 → g.F 1 2 6 → g.T 6 14 15 → g.F 2 3 5 → g.F 2 4 5 → g.T 5 7 8 → g.T 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v4:=u (fun z=>qvy g z a0)
  qyS g (u (fun z=>qzo g z (u (qBK g (u (fun z=>qdM g a4 (u (fun z=>qfU g a6 z (u (qzi g a5)))) z v4)))) a2)) (u (qjk g a6 (u (qlF g (u (fun z=>qCe g z v4 a1)) (u (fun z=>qBO g z a0)) a4)))) (u (fun z=>cap g l23 l35 l57 l79 l9e a3 (u (fun z=>qDk g z a5)) z (u (fun z=>qzy g z v4))))

private theorem qEu: g.F 8 9 14 → g.T 5 8 12 → g.F 3 4 6 → g.T 6 9 12 → g.F 3 4 7 → g.T 11 12 13 → g.F 7 8 10 → g.T 0 1 2 → g.T 5 8 10 → g.F 9 10 12 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v5:=u (qlv g (u (qzK g a0)) a9 (u (qaj g a8 (u (fun z=>qAU g z a6 a3)))))
  let v10:=u (fun z=>qpn g (u (fun z=>qcW g a11 a2 z (u (fun z=>qzx g z a0)))) a3 z (u (fun z=>qgH g z a5 v5)))
  qnr g (u (fun z=>qgG g a7 z (u (fun z=>qoQ g z a10 v10)) a4)) (u (fun z=>qba g z (u (fun z=>qDr g z (u (fun z=>qaH g a1 z v5)))) (u (qAr g a7)) (u (fun z=>qtc g z a5 v5)))) a6 (u (qDp g a8 (u (qda g a10 v10))))

private theorem qEv: g.F 4 5 11 → g.F 10 12 13 → g.F 3 4 6 → g.T 6 9 12 → g.T 2 6 8 → g.T 11 12 13 → g.T 6 14 15 → g.F 2 4 5 → g.F 9 10 12 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v1:=u (fun z=>qCg g z (u (fun z=>qta g a4 z a7 a0)))
  qgH g (u (qpn g (u (fun z=>qcW g a9 a2 z v1)) a3 a0)) a5 (u (qlv g (u (qfw g v1 a6)) a8 a1))

private theorem qEw: g.F 3 4 6 → g.T 7 10 12 → g.F 2 6 9 → g.T 2 6 8 → g.T 11 12 13 → g.F 7 8 10 → g.F 1 2 6 → g.T 6 14 15 → g.F 2 4 5 → g.T 5 6 9 → g.F 4 5 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v1:=u (qcl g a9 (u0 g))
  let v2:=u (fun z=>qCB g z v1)
  let v3:=u (qpI g v2 a8 a10)
  let v5:=u (fun z=>qjP g a6 a2 z (u (fun z=>qAQ g z v1)))
  let v7:=u (qaj g v3 (u (fun z=>qAU g z a5 v5)))
  let v8:=u (qCL g v1)
  let v9:=u (fun z=>qEv g z v7 a0 v5 a3 a4 a7 a8 v8 a12)
  let v11:=u (qda g a11 v9)
  let v12:=u (qyZ g v11 a9)
  let v16:=u (fun z=>qlK g z a6 a2 v12)
  let v17:=u (qlv g (u (qfw g v12 a7)) v8 v7)
  let v21:=u (fun z=>qBL g z (u (fun z=>qlg g (u (fun z=>qcW g a12 a0 z v12)) (u0 g) z a5)))
  qDr g (u (fun z=>qba g (u (fun z=>qnr g (u (fun z=>qgG g v16 z (u (fun z=>qoQ g z a11 v9)) v21)) z a5 (u (qDp g v3 v11)))) z (u (qAr g v16)) (u (fun z=>qtc g z a4 v17)))) (u (fun z=>qaH g (u (qfL g (u (qfp g v2 a12 v21)) a1 a10)) z v17))

set_option maxHeartbeats 1000000 in
private theorem qEx: g.F 1 2 6 → g.T 6 14 15 → g.F 2 4 5 → g.T 5 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (qcl g a3 (u0 g))
  let v2:=u (fun z=>qCB g z v1)
  let v4:=u (fun z=>qfU g a5 z (u (qzi g a4)))
  let v11:=u (qvN g a0)
  let v12:=u (fun z=>qEt g z a0 a1 (u (fun z=>qrL g a6 z a2)) a2 a4 a5)
  let v15:=u (fun z=>qDc g z v12)
  let v16:=u (fun z=>qnB g a4 z v12)
  let v17:=u (fun z=>qlG g (u (fun z=>qvW g z a4)) z v12)
  let v23:=u (fun z=>qmz g z (u0 g) a2 (u (fun z=>qEm g a4 (u (qAc g a0)) z v15 a6)))
  let v28:=u (fun z=>qEw g z (u (fun z=>qCi g z (u (qaj g (u (qpI g v2 a2 v4)) (u (fun z=>qAU g z v16 (u (fun z=>qjP g a0 v23 z (u (fun z=>qAQ g z v1)))))))) (u (fun z=>qBy g z v15)))) v23 (u (fun z=>qjS g (u (fun z=>qzM g z v1)) a0 z v17)) (u (fun z=>qBt g z v1 (u (qBb g v12)))) v16 a0 a1 a2 a3 v4 a5 a6)
  qAT g (u (fun z=>qlK g z a0 v23 (u (fun z=>qCg g z (u (qsC g v28 (u (fun z=>qrH g v2 v11 z v17)))))))) (u (fun z=>qlY g v2 z (u (qBL g (u (fun z=>qkp g v28 z (u (qAH g v11)))))) v16))

private theorem qEy: g.F 6 8 10 → g.T 11 12 13 → g.T 12 13 15 → g.F 6 9 14 → g.F 4 7 8 → g.T 3 4 6 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v4:=u (fun z=>qCB g z a7)
  let v9:=u (fun z=>qnB g a8 z (u (qBO g a0)))
  let v13:=u (fun z=>qAC g z (u (qBl g v9 (u (fun z=>qzk g z a7)))))
  let v19:=u (fun z=>qBU g z (u (fun z=>qkS g z a2 (u (qsC g a5 (u (fun z=>qrH g v4 v13 z a0)))) (u (qvr g a8)))) v13)
  qzv g (u (fork g l02 l24 l47 l01 l13 l37 (u (fun z=>qeP g z v13 (u (qvJ g a5)) a3)) (u (fun z=>qlY g v4 z a4 v9)) (u (fun z=>qdK g z (u (fun z=>qbK g a6 (u (fun z=>qCn g z v4 v9)) z (u (fun z=>qDk g z a8)))) (u (fun z=>qrT g a5 v19 z (u (fun z=>qgH g z a1 a2)))))))) (u (fun z=>qH g v4 (u (fun z=>qCH g z (u (fun z=>qip g a5 v19 z (u (fun z=>qkq g (u (qAV g a8)) z a1)))))) z v9))

private theorem qEz: g.T 6 8 10 → g.T 3 4 6 → g.T 5 6 8 → False:= fun a0 a1 a2=>
  let v2:=u (fun z=>qvy g z (u (qlG g a2 a0)))
  qAC g (u (qzw g (u (fun z=>qiz g a1 z a0)) v2)) (u (fun z=>qve g z v2))

private theorem qEA: g.F 6 9 14 → g.F 4 7 8 → g.F 10 12 13 → g.T 3 4 6 → g.T 1 2 6 → g.T 6 14 15 → g.F 9 10 11 → g.T 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v1:=u (fun z=>qEz g z a3 (u (fun z=>qvW g z a7)))
  qlv g (u (qfw g a0 a5)) (u (qCL g a6)) a2 (u (fun z=>qEy g v1 (u (fun z=>qBt g z a6 (u (qBb g (u (qBO g v1)))))) z a0 a1 a3 a4 a6 a7))

private theorem qEB: g.T 3 4 6 → g.T 6 9 12 → g.T 1 2 6 → g.T 5 8 10 → g.T 6 14 15 → g.F 9 10 11 → g.T 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v3:=u (fun z=>qEz g z a0 (u (fun z=>qvW g z a6)))
  let v5:=u (fun z=>qnB g a6 z (u (qBO g v3)))
  let v6:=u (qBl g v5 (u (fun z=>qzk g z a5)))
  qEA g (u (fun z=>qCg g z (u (qsC g a0 (u (fun z=>qrH g (u (fun z=>qCB g z a5)) (u (fun z=>qAC g z v6)) z v3)))))) (u (qBL g (u (fun z=>qkp g a0 z v6)))) (u (qaj g a3 (u (fun z=>qAU g z v5 a1)))) a0 a2 a4 a5 a6

private theorem qEC: g.T 8 10 11 → g.T 4 6 9 → g.T 9 14 15 → g.T 6 9 12 → g.T 1 2 6 → g.T 5 8 10 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v4:=u (fun z=>qnB g a7 z a0)
  qpn g a1 a3 (u (qtC g (u (fun z=>qnQ g a4 (u (fun z=>qCn g z (u (fun z=>qCB g z a6)) v4)) z (u (fun z=>qBL g z (u (fun z=>qlg g a1 (u0 g) z v4)))))) a8)) (u (fun z=>qgH g z (u (fun z=>qBt g z a6 (u (qBb g a0)))) (u (qlv g a2 (u (qCL g a6)) (u (qaj g a5 (u (fun z=>qAU g z v4 a3))))))))

private theorem qED: g.F 6 9 14 → g.T 6 9 12 → g.T 1 2 6 → g.T 5 8 10 → g.T 5 7 10 → g.T 6 14 15 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v3:=u (fun z=>qcW g a9 (u (fun z=>qEB g z a1 a2 a3 a5 a6 a7)) z a0)
  let v4:=u (fun z=>qEC g z v3 (u (qfw g a0 a5)) a1 a2 a3 a6 a7 a8)
  let v6:=u (fun z=>qvy g z v4)
  let v8:=u (fun z=>qAD g z v6)
  let v16:=u (fun z=>qug g z (u (fun z=>qoP g v3 a1 z (u (fun z=>qkq g (u (qAV g a7)) z (u (fun z=>qBt g z a6 (u (qgk g a4 (u (qCX g (u (qkc g a2 v8)))))))))))))
  qro g (u (fun z=>qcI g (u (fun z=>qvw g z (u (fun z=>qpU g a2 z (u (fun z=>qBO g z v4)))) v6)) v8 z (u (fun z=>qzv g z (u (qAi g v6 (u (fun z=>qkG g a9 z v16)))))))) (u (fun z=>qnQ g a2 v8 z (u (fun z=>qBL g z (u (qAl g v16 v6)))))) a8

private theorem qEE: g.T 6 9 12 → g.T 1 2 6 → g.T 5 8 10 → g.T 5 7 10 → g.T 6 14 15 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v0:=u (fun z=>qCB g z a5)
  let v6:=u (fun z=>qED g z a0 a1 a2 a3 a4 a5 a6 a7 a8)
  let v7:=u (qzx g v6)
  let v10:=u (qvy g v7)
  let v13:=u (fun z=>qnB g a6 z v10)
  let v16:=u (fun z=>qCn g z v0 v13)
  let v22:=u (fun z=>qag g (u (qv g v0 a8 (u (fun z=>qEB g z a0 a1 a2 a4 a5 a6)))) (u (fun z=>qAo g z (u (qaj g a2 (u (fun z=>qAU g z v13 a0)))) v6)) z (u (fun z=>qkq g (u (qAV g a6)) z (u (qAz g v7)))))
  qcI g (u (fun z=>qrz g (u (fun z=>qzC g z a5)) z (u (fun z=>qdR g a1 z (u (qCg g v6)))) (u (fun z=>qlG g (u (fun z=>qvW g z a6)) z v10)))) v16 (u (fun z=>qro g z (u (fun z=>qnQ g a1 v16 z (u (fun z=>qfI g z v22 (u (qBH g v6 (u (qpA g a1 v16)))))))) a7)) (u (fun z=>qzv g z (u (fun z=>qH g v0 (u (fun z=>qkG g a8 z (u (fun z=>qug g z v22)))) z v13))))

private theorem qEF: g.F 2 4 5 → g.T 5 6 9 → g.F 5 6 14 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (qcl g a1 (u0 g))
  let v2:=u (fun z=>qAQ g z v1)
  let v5:=u (fun z=>qCB g z v1)
  let v10:=u (qgj g a0 (u (qAE g a4)) a2)
  let v12:=u (qpI g v5 a0 (u (fun z=>qfU g a4 z (u (qzi g a3)))))
  let v13:=u (fun z=>qEx g z v10 a0 a1 a3 a4 a5)
  let v14:=u (qCr g v13)
  let v15:=u (fun z=>qEE g z v13 v12 (u (qpo g v5 a0 (u (fun z=>qzj g z a3)))) v10 v1 a3 a4 a5)
  let v16:=u (fun z=>qCv g z v15 v14)
  let v20:=u (fun z=>qnB g a3 z (u (fun z=>qBP g v16 z (u (fun z=>qDq g z v2)))))
  let v22:=u (fun z=>qCn g z v5 v20)
  let v24:=u (fun z=>qlg g (u (fun z=>qwC g (u (fun z=>qaj g v12 z (u (qmX g (u (qCL g v1)) v16)))) z v2 v20)) (u0 g) z v20)
  qzv g (u (qcI g (u (fun z=>qgc g z v14 v15 v2)) v22 (u (fun z=>qro g z (u (fun z=>qnQ g v13 v22 z (u (fun z=>qBL g z v24)))) a4)))) (u (fun z=>qH g v5 (u (fun z=>qkG g a5 z (u (fun z=>qua g z v24)))) z v20))

private theorem qEG: g.F 6 9 12 → g.F 2 3 7 → g.F 3 4 7 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v0:=u (qCr g a3)
  let v1:=u (fun z=>qAQ g z a4)
  let v3:=u (fun z=>qCB g z a4)
  let v7:=u (fun z=>qnB g a5 z (u (fun z=>qBP g (u (fun z=>qCv g z a0 v0)) z (u (fun z=>qDq g z v1)))))
  let v8:=u (fun z=>qCn g z v3 v7)
  qcI g (u (fun z=>qgc g z v0 a0 v1)) v8 (u (fun z=>qro g z (u (fun z=>qnQ g a3 v8 z a2)) a6)) (u (fun z=>qzv g z (u (fun z=>qH g v3 a1 z v7))))

private theorem qEH: g.T 5 8 10 → g.T 6 14 15 → g.T 6 9 12 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  qEE g a2 a3 a0 (u (fun z=>qkE g a5 z a0)) a1 a4 a5 a6 a7

private theorem qEI: g.F 5 8 10 → g.F 3 4 7 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qBS g z a1 a6)
  let v8:=u (fun z=>qCB g z a3)
  let v13:=u (qCT g a0)
  let v15:=u (fun z=>qnB g a4 z v13)
  let v18:=u (fun z=>qCn g z v8 v15)
  qcI g (u (fun z=>qrz g (u (fun z=>qzC g z a3)) z (u (fun z=>qdR g a2 z (u (qCg g (u (qcW g a6 (u (fun z=>qkp g z a1 (u (qAH g (u (fun z=>qtV g z (u (fun z=>qCW g z v1)))))))) (u (fun z=>qgK g z (u0 g) (u (fun z=>qfU g a5 z (u (qzi g a4)))) a0)))))))) (u (fun z=>qlG g (u (fun z=>qvW g z a4)) z v13)))) v18 (u (fun z=>qro g z (u (fun z=>qnQ g a2 v18 z a1)) a5)) (u (fun z=>qzv g z (u (fun z=>qH g v8 (u (fun z=>qkG g a6 z (u (fun z=>qua g z v1)))) z v15))))

private theorem qEJ: g.T 8 10 11 → g.F 3 4 7 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qBS g z a1 a6)
  let v3:=u (fun z=>qkG g a6 z (u (fun z=>qua g z v1)))
  let v10:=u (fun z=>qCB g z a3)
  let v13:=u (fun z=>qnB g a4 z a0)
  let v15:=u (fun z=>qCn g z v10 v13)
  let v20:=u (fun z=>qcI g z v15 (u (fun z=>qro g z (u (fun z=>qnQ g a2 v15 z a1)) a5)) (u (fun z=>qzv g z (u (fun z=>qH g v10 v3 z v13)))))
  let v23:=u (fun z=>qCg g z (u (qdR g a2 (u (fun z=>qrz g (u (fun z=>qzC g z a3)) v20 z (u (fun z=>qlG g (u (fun z=>qvW g z a4)) z a0)))))))
  qEC g a0 (u (fun z=>qcW g a6 (u (fun z=>qkp g z a1 (u (qAH g (u (fun z=>qtV g z (u (fun z=>qCW g z v1)))))))) z v23)) (u (qfP g v20 (u (qCr g a2)) v23)) (u (fun z=>qEG g z v3 a1 a2 a3 a4 a5)) a2 (u (fun z=>qEI g z a1 a2 a3 a4 a5 a6)) a3 a4 a5

private theorem qEK: g.F 3 4 7 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (fun z=>qEJ g z a0 a1 a2 a3 a4 a5)
  let v5:=u (fun z=>qvy g z v3)
  let v7:=u (fun z=>qAD g z v5)
  qro g (u (fun z=>qcI g (u (fun z=>qvw g z (u (fun z=>qpU g a1 z (u (fun z=>qBO g z v3)))) v5)) v7 z (u (fun z=>qzv g z (u (qAi g v5 (u (fun z=>qkG g a5 z (u (fun z=>qua g z (u (fun z=>qBS g z a0 a5)))))))))))) (u (fun z=>qnQ g a1 v7 z a0)) a4

private theorem qEL: g.F 8 10 11 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  qEH g (u (fun z=>qCT g z a0)) (u (qeT g a5 (u (fun z=>qEz g (u (fun z=>qBO g z a0)) z (u (fun z=>qvW g z a3)))) (u (fun z=>qAp g z (u (fun z=>qvy g z a0)) (u (qBL g (u (fun z=>qEK g z a1 a2 a3 a4 a5)))))))) (u (fun z=>qCv g (u (fun z=>qBP g z a0 (u (fun z=>qDq g z (u (fun z=>qAQ g z a2)))))) z (u (qCr g a1)))) a1 a2 a3 a4 a5

private theorem qEM: g.T 3 4 6 → g.F 5 8 10 → g.F 10 12 14 → g.F 3 5 8 → g.F 2 4 6 → g.F 4 6 9 → g.T 11 12 13 → g.F 6 8 10 → g.F 4 7 8 → g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v3:=u (qsC g a0 (u (fun z=>qrH g (u (fun z=>qCB g z a10)) a4 z a7)))
  let v5:=u (fun z=>qCg g z v3)
  qlv g (u (qnO g a4 a5 v5)) (u (qCL g a10)) (u (fun z=>qtO g (u (fun z=>qrc g a4 (u (fun z=>fork g l34 l46 l6a l35 l58 l8a a0 z a3 a1)) z a2)) z v3)) (u (fun z=>qEy g a7 a6 z v5 a8 a0 a9 a10 a11))

private theorem qEN: g.F 3 4 6 → g.F 6 8 12 → g.F 10 12 14 → g.F 4 7 11 → g.F 6 7 11 → g.F 7 11 12 → g.F 4 6 9 → g.T 2 9 10 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v2:=u (qcW g a9 a0 a6)
  qzR g (u (fun z=>qzm g z (u (qty g (u (qAV g a8)) (u (qBH g v2 a4)))) (u (qjf g (u (qof g a9 a0 a6)) (u (fun z=>qag g (u (qv g a7 a9 a0)) z a3 a5)) a2)))) (u (fun z=>qrR g a8 z (u (fun z=>qAS g a1 z v2)))) v2

set_option maxHeartbeats 1000000 in
private theorem qEO: g.T 1 2 6 → g.F 9 10 11 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qCB g z a1)
  let v10:=u (qBL g (u (fun z=>qEK g z a0 a1 a2 a3 a4)))
  let v11:=u (fun z=>qEL g z a0 a1 a2 a3 a4)
  let v13:=u (fun z=>qnB g a2 z v11)
  let v14:=u (fun z=>qlG g (u (fun z=>qvW g z a2)) z v11)
  let v15:=u (fun z=>qBt g z a1 (u (qBb g v11)))
  let v17:=u (fun z=>qCn g z v2 v13)
  let v18:=u (fun z=>qlg g z (u0 g) v10 v13)
  let v20:=u (fun z=>qkq g (u (qAV g a2)) z v15)
  let v21:=u (fun z=>qAC g z (u (qBl g v13 (u (fun z=>qzk g z a1)))))
  let v24:=u (fun z=>qwC g z v18 (u (fun z=>qAQ g z a1)) v13)
  let v25:=u (qug g (u (fun z=>qlY g v2 z v10 v13)))
  let v26:=u (fun z=>qrH g v2 v21 z v14)
  let v28:=u (qAg g v24)
  let v30:=u (fun z=>qEN g z (u (fun z=>qmL g v26 z v25 v20)) v28 v25 (u (qpA g a0 v17)) v20 v18 v2 a2 a4)
  let v33:=u (fun z=>qCg g z (u (qsC g v30 v26)))
  qlv g (u (qnO g v21 v18 v33)) (u (qCL g a1)) (u (qaj g (u (fun z=>qEM g v30 z v28 (u (fun z=>qep g (u (fun z=>qbK g a0 v17 z (u (fun z=>qDk g z a2)))) z (u (qzi g a2)))) v21 v18 v15 v14 v10 a0 a1 a2)) v24)) (u (fun z=>qEy g v14 v15 z v33 v10 v30 a0 a1 a2))

private theorem qEP: g.F 4 7 8 → g.F 7 11 12 → g.F 7 8 10 → g.T 4 6 8 → g.F 1 2 6 → g.F 0 1 2 → g.T 2 9 10 → g.F 9 12 14 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v1:=u (qvN g a4)
  let v3:=u (fun z=>qlg g z (u0 g) a0 a2)
  let v7:=u (qug g (u (fun z=>qlY g a6 z a0 a2)))
  qsC g (u (fun z=>qEN g z (u (fun z=>qmL g a3 z v7 a1)) (u (qAg g (u (fun z=>qwC g z v3 a7 a2)))) v7 (u (qfE g (u (qAH g v1)) v7)) a1 v3 a6 a8 a9)) a3 (u (qCg g (u (qlK g a5 a4 (u (fun z=>qdw g v1 z v3))))))

private theorem qEQ: g.F 4 6 9 → g.T 4 6 10 → g.F 3 4 6 → g.T 4 7 10 → g.F 6 7 10 → g.T 11 12 13 → g.F 7 8 10 → g.T 2 6 10 → g.T 2 6 8 → g.F 4 5 11 → g.F 9 12 14 → g.F 4 5 8 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v1:=u (qcW g a13 a2 a0)
  let v3:=u (qAg g (u (fun z=>qwC g z a0 a10 a6)))
  let v6:=u (fun z=>qod g v1 a4 z v3)
  let v11:=u (fun z=>qAo g z (u (qpC g a3 v6)) v1)
  let v17:=u (qov g (u (qof g a13 a2 a0)) a4 (u (fun z=>qCd g z (u (qtX g (u (fun z=>qjT g a7 v11 z (u (fun z=>qns g (u (qby g a8 (u (qCg g v1)) a13)) z a5)))))) a3)))
  qzR g (u (fun z=>qnA g (u (qfL g a3 v6 a11)) z (u (qlZ g v3 v17)))) (u (fun z=>qrR g a12 z (u (fun z=>qlB g (u (fun z=>qBf g z v1 a6)) v17 z (u (qgH g (u (qnp g a1 v11 a9)) a5)))))) v1

private theorem qER: g.T 6 9 14 → g.T 4 6 9 → g.T 4 7 10 → g.F 2 4 8 → g.F 6 7 10 → g.T 11 12 13 → g.F 7 8 10 → g.T 2 6 10 → g.F 1 2 6 → g.F 0 1 2 → g.F 4 5 11 → g.F 9 12 14 → g.F 4 5 8 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
  let v6:=u (fun z=>qhP g z a0 a11)
  let v10:=u (fun z=>qAU g z a6 v6)
  let v14:=u (qAg g v10)
  let v23:=u (qov g (u (cap g l01 l12 l26 l69 l9f a9 a8 (u (fun z=>qwq g z a14 a9 (u (fun z=>qDq g z a11)) a3 a6 (u0 g) (u (qzx g a0)))))) a4 (u (fun z=>qCd g z (u (qtX g (u (fun z=>qjT g a7 (u (fun z=>qAo g z (u (qaj g (u (qgK g a1 (u0 g) a12)) v10)) a0)) z (u (fun z=>qns g (u (qby g (u (fun z=>qBh g z a9 a8)) (u (qCg g a0)) a14)) z a5)))))) a2)))
  qzR g (u (fun z=>qnA g (u (qfL g a2 (u (fun z=>qod g a0 a4 z v14)) a12)) z (u (qlZ g v14 v23)))) (u (fun z=>qrR g a13 z (u (fun z=>qlB g (u (fun z=>qBf g z a0 a6)) v23 z (u (qgH g (u (qpn g a1 v6 a10)) a5)))))) a0

set_option maxHeartbeats 1000000 in
private theorem qES: g.F 6 8 10 → g.F 1 2 6 → g.F 0 1 2 → g.F 4 5 11 → g.F 9 10 11 → g.F 4 5 8 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v1:=u (qvN g a1)
  let v4:=u (qkW g (u (fun z=>qzC g z a4)) a2 a1)
  let v6:=u (fun z=>qAQ g z a4)
  let v7:=u (fun z=>qDq g z v6)
  let v9:=u (fun z=>qCB g z a4)
  let v11:=u (qBO g a0)
  let v13:=u (qBb g v11)
  let v15:=u (fun z=>qnB g a6 z v11)
  let v16:=u (fun z=>qBt g z a4 v13)
  let v17:=u (fun z=>qBy g z (u (fun z=>qDc g z v11)))
  let v19:=u (fun z=>qEP g z (u (fun z=>qkq g (u (qAV g a6)) z v16)) v15 (u (fun z=>qrH g v9 v1 z a0)) a1 a2 v9 v6 a6 a7)
  let v21:=u (fun z=>qBL g z v19)
  let v22:=u (fun z=>qAs g z (u (qyV g v19)))
  let v23:=u (qfp g v9 a7 v21)
  let v24:=u (fun z=>qkp g z v21 (u (qAH g v1)))
  let v26:=u (fun z=>qEQ g z (u (qv g v9 a7 v24)) v24 v23 v17 v16 v15 v4 (u (fun z=>qBh g z a2 a1)) a3 v6 a5 a6 a7)
  let v29:=u (fun z=>qlK g a2 a1 z (u (fun z=>qER g z v26 v23 v22 v17 v16 v15 v4 a1 a2 a3 v6 a5 a6 a7)))
  let v33:=u (qzK g (u (qwq g v29 a7 a2 v7 v22 v15 (u0 g))))
  let v39:=u (qL g (u (qqN g v29 a7 v21)) (u (fun z=>qAP g z (u (qhR g (u (qnM g v29 a7 (u (fun z=>qpb g z (u (qeU g v29 (u0 g) v22)) v11)))) v7)))) a3)
  qBo g (u (fun z=>qaj g (u (qgK g v26 (u0 g) a5)) z (u (fun z=>qlv g v33 (u (qCL g a4)) z (u (qgH g v39 v16)))))) v15 (u (fun z=>qrq g v13 z (u (fun z=>qgB g v39 z (u (qkg g v6 v33))))))

private theorem qET: g.T 6 9 12 → g.F 10 11 12 → g.F 4 10 12 → g.T 4 6 9 → g.T 2 6 9 → False:= fun a0 a1 a2 a3 a4=>
  quy g (u (fun z=>qad g a4 a0 z a2)) (u (fun z=>qjb g a3 a0 z a1))

private theorem qEU: g.F 6 14 15 → g.F 4 10 12 → g.F 10 12 14 → g.F 3 4 6 → g.F 1 2 6 → g.F 0 1 2 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  quy g (u (fun z=>fan g l26 l6e l24 l4a lac lce (u (fun z=>qcE g a5 a4 z a0)) z a1 a2)) (u (qDo g (u (fun z=>qeT g a6 a3 z a0))))

private theorem qEV: g.T 4 7 9 → g.F 10 12 14 → g.T 11 12 13 → g.T 4 6 9 → g.T 2 6 9 → g.T 9 14 15 → g.F 9 12 13 → g.F 3 4 6 → g.F 1 2 6 → g.T 5 10 11 → g.F 0 1 2 → g.F 4 5 11 → g.F 9 10 12 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v4:=u (qgH g (u (qL g a0 (u (fun z=>qAP g z a6)) a11)) a2)
  let v6:=u (fun z=>qnL g (u (qoz g a4 (u0 g) a13)) z (u (fun z=>qlv g a5 a12 z v4)))
  let v7:=u (fun z=>qEU g z v6 a1 a7 a8 a10 a13)
  let v8:=u (fun z=>qmu g v7 z a6 v4)
  qzo g (u (fun z=>qzI g z (u (quy g (u (fun z=>qad g a4 v8 z v6)))) a0)) (u (fun z=>qCN g z (u (qsJ g a9 (u (fun z=>qET g v8 z v6 a3 a4)))))) v7

private theorem qEW: g.F 4 7 8 → g.F 7 11 12 → g.T 11 12 13 → g.T 2 6 9 → g.T 5 7 10 → g.F 9 12 13 → g.F 3 4 6 → g.F 8 10 11 → g.F 3 5 7 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v0:=u (fun z=>qvy g z a7)
  let v4:=u (fun z=>qud g z (u (fun z=>qBm g z a7)))
  let v7:=u (fun z=>qAl g z v0 a0)
  let v8:=u (fun z=>qAp g z v0 a0)
  let v9:=u (fun z=>qnM g a3 a9 z (u (qAI g a0)))
  let v19:=u (qmu g (u (qeT g a9 a6 v8)) (u (fun z=>qoP g (u (fun z=>qcW g a9 a6 z (u (fun z=>qzx g z v0)))) z (u (qug g v7)) a1)) a5)
  qvK g v4 (u (fun z=>qbC g v9 z (u (qdK g (u (fun z=>qbP g z (u (fun z=>qjn g z v9 (u (qvE g v4)))) a6 v8)) (u (fun z=>quo g v7 z a8)))) (u (fun z=>qgH g z a2 v19)))) (u (fun z=>qN g z v19 a7 (u (cup g l57 l7a lab lbf a4 (u (qCK g (u (que g v7))))))))

private theorem qEX: g.T 11 12 13 → g.F 9 12 13 → g.F 3 4 6 → g.F 8 10 11 → g.F 1 2 6 → g.T 5 10 11 → g.F 0 1 2 → g.F 4 5 11 → g.F 9 10 12 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (fun z=>qvy g z a3)
  let v2:=u (fun z=>qzx g z v1)
  let v3:=u (fun z=>qlK g a6 a4 z v2)
  let v17:=u (fun z=>qeb g a10 (u (fun z=>qBL g z (u (fun z=>qEW g z (u (fun z=>qkq g (u (qAV g a9)) z a0)) a0 v3 (u (fun z=>qkE g a9 z (u (fun z=>qCT g z a3)))) a1 a2 a3 (u (fun z=>qDk g z a9)) a10)))) z (u (fun z=>qzy g z v1)))
  let v21:=u (fun z=>qrq g z (u (fun z=>qEV g v17 z a0 (u (fun z=>qcW g a10 a2 z v2)) v3 (u (qzK g v1)) a1 a2 a4 a5 a6 a7 a8 a10)) (u (fun z=>qgB g (u (qL g v17 (u (fun z=>qAP g z a1)) a7)) z (u (qwD g a3)))))
  let v23:=u (fun z=>qju g (u (qoz g v3 (u0 g) a10)) z v21)
  qzo g (u (fun z=>qzI g z v23 v17)) (u (fun z=>qCN g z (u (qsJ g a5 v21)))) (u (qeT g a10 a2 (u (fun z=>qDo g z v23))))

set_option maxHeartbeats 1000000 in
private theorem qEY: g.T 5 6 9 → g.F 5 6 14 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v3:=u (fun z=>qvW g z a2)
  let v4:=u (qcl g a0 (u0 g))
  let v8:=u (fun z=>qEF g z a0 a1 a2 a3 a4)
  let v9:=u (qAt g v8)
  let v10:=u (fun z=>qzt g z v8)
  let v12:=u (qBB g (u (quh g v8)))
  let v13:=u (fun z=>qEO g z v4 a2 a3 a4)
  let v14:=u (fun z=>qES g z v13 v10 v9 v4 (u (fun z=>qfU g a3 z (u (qzi g a2)))) a2 a4)
  let v15:=u (qlG g v3 v14)
  let v16:=u (fun z=>qEz g v14 z v3)
  let v18:=u (fun z=>qvy g z v15)
  let v26:=u (qBt g (u (fun z=>qEX g z (u (fun z=>qBP g z v15 (u (fun z=>qDq g z (u (fun z=>qAQ g z v4)))))) v16 v15 v13 v12 v10 v9 (u (qCL g v4)) a2 a4)) v4)
  let v29:=u (fun z=>qju g (u (qoz g (u (fun z=>qlK g v10 v13 z (u (fun z=>qzx g z v18)))) (u0 g) a4)) z v26)
  qeb g a4 (u (fun z=>qBL g z (u (qAl g (u (fun z=>que g z (u (fun z=>qCK g z (u (fun z=>qgk g (u (fun z=>qkE g a2 z (u (fun z=>qCT g z v15)))) z v26)))))) v18)))) (u (qzI g (u (fun z=>qzo g z (u (fun z=>qCN g z (u (qsJ g v12 v26)))) (u (qeT g a4 v16 (u (fun z=>qDo g z v29)))))) v29)) (u (fun z=>qzy g z v18))

private theorem qEZ: g.T 4 5 11 → g.T 2 9 10 → g.T 8 10 14 → g.F 4 5 8 → g.T 3 4 5 → False:= fun a0 a1 a2 a3 a4=>
  qDp g (u (qpI g a1 (u (fun z=>qAt g z a0)) a3)) (u (qda g a4 a0)) a2

set_option maxHeartbeats 1000000 in
private theorem qFa: g.F 0 1 2 → g.F 3 4 6 → g.F 1 2 9 → g.F 1 2 6 → g.F 4 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v0:=u (qcW g a7 a1 a4)
  let v1:=u (qzx g v0)
  let v2:=u (qvy g v1)
  let v4:=u (fun z=>qBy g z (u (fun z=>qDc g z v2)))
  let v6:=u (fun z=>qnB g a5 z v2)
  let v8:=u (qAg g (u (fun z=>qAU g z v6 (u (qiP g a7 a1 a4)))))
  let v10:=u (fun z=>qCy g z v8)
  let v13:=u (qAz g v1)
  let v18:=u (fun z=>qfU g a6 z (u (qzi g a5)))
  let v19:=u (fun z=>qBh g z a0 a3)
  let v20:=u (qBk g a2 a0)
  let v23:=u (qv g v20 a7 a1)
  let v26:=u (qfp g v20 a7 (u (fun z=>qBL g z (u (fun z=>qEP g z (u (fun z=>qkq g (u (qAV g a5)) z v13)) v6 (u (fun z=>qCG g z a1 a7)) a3 a0 v20 v10 a5 a7)))))
  let v29:=u (fun z=>qEQ g a4 v23 a1 v26 v4 v13 v6 z v19 (u (fun z=>qEZ g z v20 (u (fun z=>qBf g z v0 v6)) v18 a6)) v10 v18 a5 a7)
  qtX g (u (fun z=>qjR g v20 (u (fun z=>qAm g (u (fun z=>qkW g z a0 a3 v29)) z (u (qpC g v26 (u (fun z=>qod g v0 v4 z v8)))))) z (u (fun z=>qns g (u (qby g v19 (u (qCg g v0)) a7)) z v13)))) (u (fun z=>qzz g z (u (qkP g a0 a3 v29)) v23))

private theorem qFb: g.F 2 9 10 → g.F 2 3 11 → g.F 10 12 14 → g.T 6 9 14 → g.F 1 2 9 → g.T 2 6 7 → g.T 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (qzx g a3)
  let v8:=u (qvd g (u0 g) (u (fun z=>qnc g a4 a0 z a2)))
  let v11:=u (qlB g (u (fun z=>qBf g z a3 (u (fun z=>qnB g a6 z (u (qvy g v1)))))) (u (qzZ g a0 a4)) (u (qrR g a6 v8)))
  fork g l26 l67 l7c l23 l3b lbc a5 (u (fun z=>qBx g z (u (fun z=>cup g l57 l7c lcd ldf (u (fun z=>p10 g l57 l78 l8c a6 z v8)) z v11)) a3)) a1 (u (fun z=>qtc g z (u (qAz g v1)) v11))

private theorem qFc: g.F 3 4 6 → g.F 1 2 9 → g.F 1 2 6 → g.F 4 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v4:=u (qcW g a6 a0 a3)
  let v8:=u (qvy g (u (qzx g v4)))
  let v9:=u (fun z=>qnB g a4 z v8)
  let v14:=u (fun z=>qFa g z a0 a1 a2 a3 a4 a5 a6)
  let v15:=u (qzt g v14)
  let v17:=u (fun z=>qFb g z (u (qAr g v14)) (u (qAg g (u (fun z=>qAU g z v9 (u (qiP g a6 a0 a3)))))) v4 a1 (u (qAc g a2)) a4)
  let v18:=u (fun z=>qEZ g z v17 (u (fun z=>qBf g z v4 v9)) (u (fun z=>qfU g a5 z (u (qzi g a4)))) a5)
  qjS g (u (fun z=>qzM g z (u (fun z=>qhw g v17 z v15 v18)))) a2 (u (fun z=>qta g z (u (qCg g v4)) v15 v18)) (u (fun z=>qlG g (u (fun z=>qvW g z a4)) z v8))

private theorem qFd: g.T 0 1 2 → g.F 7 8 10 → g.F 4 7 8 → g.F 1 2 9 → g.T 2 6 7 → g.F 5 6 9 → g.T 5 7 8 → g.F 4 5 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v0:=u (qzt g a0)
  qAg g (u (fun z=>qAU g z a1 (u (qje g v0 a7 a5)))) (u (fun z=>qFb g (u (fun z=>qlY g z (u (qAT g a0)) a2 a1)) (u (qAr g a0)) z (u (qbn g v0 a7 a5)) a3 a4 a6))

private theorem qFe: g.F 1 2 6 → g.F 5 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qqc g (u (fun z=>qzF g z (u (fun z=>qBg g z a2)))) z a1)
  let v3:=u (qAE g a3)
  let v7:=u (qvN g a0)
  let v8:=u (fun z=>qG g a0 z v2)
  let v10:=u (fun z=>qFc g z v8 a0 (u (fun z=>qsj g v3 z a1)) a2 a3 a4)
  let v11:=u (fun z=>qEz g z v10 (u (fun z=>qvW g z a2)))
  let v16:=u (fun z=>qFd g z (u (fun z=>qnB g a2 z (u (qBO g v11)))) (u (qBL g (u (fun z=>qkp g v10 z (u (qAH g v7)))))) v8 (u (qAc g a0)) a1 a2 v3)
  qsC g v10 (u (fun z=>qrH g (u (qBk g v8 v16)) v7 z v11)) (u (qCg g (u (qlK g v16 a0 v2))))

private theorem qFf: g.F 4 7 11 → g.F 10 12 14 → g.F 3 4 6 → g.T 4 6 8 → g.F 7 11 12 → g.F 6 7 11 → g.T 2 9 10 → g.F 4 6 9 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  qEN g a2 (u (fun z=>qmL g a3 z a0 a4)) a1 a0 a5 a4 a7 a6 a8 a9

set_option maxHeartbeats 1000000 in
private theorem qFg: g.T 6 9 14 → g.T 2 9 10 → g.F 5 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (fun z=>qFe g z a2 a3 a4 a5)
  let v3:=u (fun z=>qDb g z (u (fun z=>qEO g v1 z a3 a4 a5)))
  let v4:=u (fun z=>qnB g a3 z v3)
  let v5:=u (fun z=>qCn g z a1 v4)
  let v6:=u (qpA g v1 v5)
  let v9:=u (fun z=>qvW g z a3)
  let v10:=u (fun z=>qlG g v9 z v3)
  let v12:=u (fun z=>qsj g (u (qAE g a4)) z a2)
  let v15:=u (qCg g a0)
  let v20:=u (fun z=>qkq g (u (qAV g a3)) z (u (qAz g (u (qzx g a0)))))
  let v26:=u (fun z=>qrH g a1 (u (fun z=>qAC g z (u (qBl g v4 (u (qeF g (u (fun z=>quk g z (u (fun z=>qop g z v9 v15)) a2)) a1)))))) z v10)
  let v27:=u (fun z=>qsC g z v26 v15)
  let v30:=u (qAg g (u (fun z=>qAU g z v4 (u (qiP g a5 v27 v12)))))
  let v32:=u (fun z=>qFf g z v30 v27 v26 v20 v6 a1 v12 a3 a5)
  let v34:=u (fun z=>qfI g z v32 (u (qBH g a0 v6)))
  qrz g (u (fun z=>qAm g z (u (fun z=>qbb g (u0 g) z v6 v20)) (u (qpC g (u (qfp g a1 a5 v34)) (u (fun z=>qod g a0 (u (fun z=>qBy g z (u (fun z=>qDc g z v3)))) z v30)))))) (u (fun z=>qcI g z v5 (u (fun z=>qro g z (u (fun z=>qnQ g v1 v5 z v34)) a4)) (u (fun z=>qzv g z (u (fun z=>qH g a1 (u (fun z=>qkG g a5 z (u (fun z=>qug g z v32)))) z v4)))))) (u (fun z=>qdR g v1 z v15)) v10

private theorem qFh: g.T 12 13 15 → g.F 6 8 11 → g.F 2 4 6 → g.F 3 5 11 → g.T 3 4 6 → g.F 8 11 15 → False:= fun a0 a1 a2 a3 a4 a5=>
  qBU g (u (fun z=>qrT g a4 z a3 (u (fun z=>qgH g z (u (qzS g a1)) a0)))) (u (fun z=>qkS g z a0 a1 a5)) a2

private theorem qFi: g.T 9 12 14 → g.F 2 5 12 → g.F 8 10 12 → g.F 9 10 13 → g.F 10 13 15 → g.T 4 6 7 → g.T 3 4 6 → g.T 8 10 11 → g.F 5 6 9 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v0:=u (fun z=>qCV g z a0)
  qwB g a6 a1 a5 a8 v0 (u (fun z=>qwA g z a8 a7 a2 v0)) (u (fun z=>qav g a0 z a3 a4))

set_option maxHeartbeats 1000000 in
private theorem qFj: g.T 2 9 10 → g.F 5 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qFe g z a1 a2 a3 a4)
  let v3:=u (fun z=>qEO g v2 z a2 a3 a4)
  let v4:=u (fun z=>qDb g z v3)
  let v6:=u (fun z=>qnB g a2 z v4)
  let v9:=u (fun z=>qsj g (u (qAE g a3)) z a1)
  let v10:=u (qvr g a2)
  let v14:=u (fun z=>qCn g z a0 v6)
  let v20:=u (fun z=>qFg g z a0 a1 a2 a3 a4)
  let v21:=u (qwd g v20 (u (fun z=>qEs g z a4)) a1)
  let v22:=u (fun z=>qcW g a4 z v9 v20)
  let v25:=u (fun z=>qpk g v22 z (u (fun z=>qCu g z v3)))
  let v27:=u (fun z=>qxQ g z v6 (u (qAV g a2)) (u (qpA g v2 v14)) (u (qCm g v21)))
  let v28:=u (fun z=>qAC g z v27)
  let v31:=u (qsC g v22 (u (fun z=>qrH g a0 v28 z (u (fun z=>qlG g (u (fun z=>qvW g z a2)) z v4)))))
  let v39:=u (fun z=>qAg g z (u (qrc g v28 v25 (u (fun z=>qtO g z (u (fun z=>qlv g v21 (u (fun z=>qBG g v31 z (u0 g))) z (u (fun z=>qFh g z v31 v28 (u (qvY g (u (fun z=>qey g z (u (qvg g (u (fun z=>qbK g v2 v14 z (u (fun z=>qDk g z a2)))))) a1 v20)))) v22 v10)))) v31)))))
  qwC g v39 v9 (u (fun z=>qFi g z (u (fun z=>qez g z (u (qBV g (u (fun z=>qml g v2 z v14)))) v6 v39)) v39 (u (fun z=>quc g (u0 g) z v31)) (u (fun z=>qdF g (u (fun z=>qDA g z v25 v28)) z v31 v10)) v27 v22 v4 a1)) v6

private theorem qFk: g.F 6 8 11 → g.F 4 6 10 → g.T 3 4 6 → g.F 2 9 10 → g.F 7 8 10 → g.F 3 6 9 → g.T 8 10 11 → g.F 4 6 9 → g.F 5 6 9 → g.F 8 11 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v5:=u (fun z=>qtV g z (u (fun z=>qAF g z a0)))
  let v13:=u (fun z=>qAg g z (u (qrc g v5 a1 (u (fun z=>qtO g z (u (fun z=>qCR g (u (fun z=>qBG g a0 z (u0 g))) z a3)) a0)))))
  qFi g (u (fun z=>qwC g v13 a7 z a4)) (u (fun z=>qex g z (u (fun z=>qCC g z (u (fun z=>qBc g z a0)))) a5 (u (qAU g v13 a4)))) v13 (u (fun z=>quc g (u0 g) z a0)) (u (fun z=>qdF g (u (fun z=>qDA g z a1 v5)) z a0 a9)) (u (qAH g v5)) a2 a6 a8

private theorem qFl: g.T 4 6 7 → g.F 4 6 8 → g.F 4 6 10 → g.T 3 4 6 → g.F 2 9 10 → g.T 8 10 13 → g.F 6 8 10 → g.T 5 7 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v2:=u (qAV g a7)
  let v3:=u (fun z=>qAC g z a0)
  let v4:=u (qoi g a3 a0)
  let v7:=u (qAg g (u (qbN g v3 a1 a6)))
  let v11:=u (fun z=>qbb g (u0 g) z v4 (u (fun z=>qkq g v2 z (u (qAz g (u (fun z=>qzw g a1 z v3)))))))
  let v12:=u (fun z=>qCR g v11 z a4)
  qzm g (u (qaG g v3 a1 (u (fun z=>qiD g (u (fun z=>qvW g z a7)) z (u (fun z=>qsI g a5 z v12)))))) (u (qty g v2 (u (qbT g (u (fun z=>qrc g v3 a2 z v7)) v12 v4)))) (u (qpE g a4 v11 v7))

set_option maxHeartbeats 1000000 in
private theorem qFm: g.T 3 4 6 → g.T 1 3 5 → g.T 1 2 9 → g.F 2 9 10 → g.F 3 6 9 → g.T 8 10 11 → g.T 6 10 11 → g.T 1 2 6 → g.F 4 6 9 → g.F 5 6 9 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v1:=u (fun z=>qnB g a10 z a5)
  let v3:=u (fun z=>qvW g z a10)
  let v7:=u (fun z=>qpk g a0 z a6)
  let v8:=u (fun z=>qFk g z v7 a0 a3 v1 a4 a5 a8 a9 (u (qvr g a10)))
  let v12:=u (fun z=>quk g z (u (fun z=>qop g z v3 v8)) a9)
  let v13:=u (fun z=>qFl g z (u (fun z=>qsC g a0 z v8)) v7 a0 a3 (u (qAu g v1)) (u (fun z=>qlG g v3 z a5)) a10)
  let v16:=u (fun z=>qBl g v1 z v13)
  let v20:=u (qwb g v12 v16)
  let v27:=u (fun z=>qke g z (u (qBC g (u (fun z=>qDy g v16 z a11)))) (u (fun z=>qxQ g v13 v1 (u (qAV g a10)) z v20)))
  let v31:=u (qrR g a10 (u (qvd g (u0 g) (u (fun z=>qrG g v12 v16 z (u (qAg g (u (qAW g v1 v13)))))))))
  qdU g (u (quO g a2 v27)) (u (fun z=>qvH g (u (fun z=>qdR g a7 z v8)) z v31)) (u (qdK g (u (fun z=>qnD g (u (fun z=>qvi g z v12 v16)) (u (fun z=>qAH g z v13)) z v27)) a1)) (u (fun z=>qgH g z (u (qAz g (u (qve g v13)))) (u (qlB g (u (fun z=>qza g z v1 v13)) v20 v31))))

private theorem qFn: g.T 9 10 12 → g.T 11 12 13 → g.F 4 5 11 → g.F 0 1 3 → g.T 8 10 14 → g.T 1 3 4 → g.T 4 6 7 → g.F 2 9 10 → g.F 2 3 9 → g.F 7 8 10 → g.F 3 6 9 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v3:=u (qvd g (u0 g) a0)
  let v4:=u (fun z=>qbb g (u0 g) a0 z (u (fun z=>qkq g (u (qAV g a11)) z a1)))
  let v11:=u (fun z=>qlB g a4 z (u (qrR g a11 v3)) (u (qgH g (u (qtn g (u (fun z=>qBS g z (u (fun z=>qcD g a5 z (u (fun z=>qfE g a6 z v4)))) a12)) v3 a2)) a1)))
  qke g (u (fun z=>qlr g (u (fun z=>qBD g z a7 v11)) a3 z a10)) (u (fun z=>qzV g z (u (fun z=>qDw g z v11 a8)) a9)) v4

set_option maxHeartbeats 1000000 in
private theorem qFo: g.T 1 2 9 → g.F 5 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qFj g z a1 a2 a3 a4)
  let v3:=u (fun z=>qFe g z a1 a2 a3 a4)
  let v4:=u (fun z=>qEO g v3 z a2 a3 a4)
  let v5:=u (fun z=>qDb g z v4)
  let v6:=u (fun z=>qnB g a2 z v5)
  let v9:=u (fun z=>qdh g z (u (qDM g)) v4)
  let v10:=u (fun z=>qzd g z (u (fun z=>qAN g z a2)) v9)
  let v11:=u (fun z=>qnV g z (u0 g) v4)
  let v14:=u (fun z=>qsj g (u (qAE g a3)) z a1)
  let v18:=u (fun z=>qFm g z (u (fun z=>qpX g a0 z (u (fun z=>qDk g z a2)) v9)) a0 v2 v11 v5 (u (fun z=>qCu g z v4)) v3 v14 a1 a2 a4)
  let v20:=u (qcW g a4 v18 v14)
  let v22:=u (fun z=>qlJ g a0 z v18 v14)
  let v26:=u (fun z=>qro g z v22 a3)
  let v29:=u (qAg g (u (fun z=>qAU g z v6 (u (qiP g a4 v18 v14)))))
  let v30:=u (fun z=>qFn g z (u (qAz g (u (qzx g v20)))) (u (qtC g v22 a3)) v26 (u (fun z=>qBf g z v20 v6)) v22 (u (qCs g v18)) v2 v10 v6 v11 a2 a4)
  qty g (u (qAV g a2)) (u (qBH g v20 (u (qke g (u (fun z=>qlr g (u (fun z=>qnZ g z v2 v30 v29)) v26 z v11)) (u (fun z=>qzV g z (u (fun z=>qqe g v10 z v30 v29)) v6)))))) (u (fun z=>qzm g (u (fun z=>qzR g z (u (fun z=>qrR g a2 z (u (fun z=>qsI g (u (qAu g v6)) z (u (fun z=>qCR g v30 z v2)))))) v20)) z (u (qpE g v2 v30 v29))))

set_option maxHeartbeats 1000000 in
private theorem qFp: g.F 5 6 9 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v4:=u (fun z=>qFe g z a0 a1 a2 a3)
  let v5:=u (fun z=>qEO g v4 z a1 a2 a3)
  let v8:=u (fun z=>qnB g a1 z (u (fun z=>qDb g z v5)))
  let v9:=u (fun z=>qFj g z a0 a1 a2 a3)
  let v10:=u (fun z=>qFo g z a0 a1 a2 a3)
  let v11:=u (fun z=>qBk g v10 z v9)
  let v15:=u (qqv g v11 v4)
  let v16:=u (qAH g (u (qyX g v11)))
  let v20:=u (qAz g (u (qdM g (u (qzt g v11)) (u (fun z=>qfU g a2 z (u (qzi g a1)))) (u (fun z=>qDn g z v5)))))
  let v23:=u (fun z=>qnc g v10 v9 z (u (qAg g (u (qvm g v15 v8)))))
  let v24:=u (qvd g (u0 g) v23)
  let v25:=u (fun z=>qbb g (u0 g) v23 z (u (fun z=>qkq g (u (qAV g a1)) z v20)))
  let v30:=u (fun z=>qlz g v11 v4 z (u (fun z=>qoi g z v16 v25)))
  qBS g (u (fun z=>qtn g z v24 (u (qoQ g v30 a2)) (u (fun z=>qgH g z v20 (u (qlB g (u (qvS g v15 v8)) (u (qzZ g v9 v10)) (u (qrR g a1 v24)))))))) (u (fun z=>qi g v30 z (u (fun z=>qfE g v16 z v25)))) a3

private theorem qFq: g.F 4 5 11 → g.F 8 12 13 → g.T 4 7 8 → g.F 7 8 10 → g.F 4 5 10 → g.F 1 2 6 → g.F 9 10 11 → g.F 4 5 8 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v8:=u (fun z=>qvj g z a3)
  let v13:=u (qzt g (u (fun z=>qES g v8 a5 z a0 a6 a7 a8 a9)))
  qpQ g a5 (u (fun z=>qmz g z (u0 g) v13 a4)) (u (fun z=>qCg g z (u (fun z=>qta g (u (fun z=>qjS g (u (fun z=>qzM g z a6)) a5 z v8)) z v13 a0)))) (u (fun z=>qlv g z (u (qCL g a6)) (u (qsI g (u (qAu g a3)) a1)) (u (qgH g (u (qtn g a2 (u (fun z=>qDr g z a1)) a0)) (u (fun z=>qBt g z a6 (u (qBb g (u (qwa g a3))))))))))

private theorem qFr: g.F 8 12 13 → g.T 8 9 14 → g.T 4 7 8 → g.F 7 8 10 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v2:=u (fun z=>qFp g z a4 a5 a6)
  let v3:=u (qcl g v2 (u0 g))
  let v9:=u (fun z=>qjk g a5 z (u (qDt g (u (fun z=>qEY g v2 z a4 a5 a6)))))
  let v10:=u (fun z=>qEO g z v3 a4 a5 a6)
  let v13:=u (fun z=>qfU g a5 z (u (qzi g a4)))
  let v15:=u (fun z=>qFq g z a0 a2 a3 v9 v10 v3 v13 a4 a6)
  let v20:=u (fun z=>qmz g z (u0 g) (u (fun z=>qAt g z v15)) v9)
  let v21:=u (qyZ g (u (qda g a5 v15)) v2)
  let v22:=u (fun z=>qlK g z v10 v20 v21)
  qba g (u (fun z=>qnr g (u (fun z=>qgG g v22 z (u (fun z=>qoQ g z a5 v15)) (u (fun z=>qBL g z a2)))) z a3 (u (fun z=>qEZ g v15 (u (fun z=>qCB g z v3)) z v13 a5)))) (u (fun z=>qDr g z a0)) (u (qAr g v22)) (u (fun z=>qtc g z (u (fun z=>qBt g z v3 (u (qBb g (u (qwa g a3)))))) (u (qry g a1 (u (qpQ g v10 v20 v21)) a0))))

private theorem qFs: g.F 2 6 9 → g.T 5 8 10 → g.F 6 9 14 → g.T 8 12 13 → g.T 4 7 10 → g.F 7 8 10 → g.F 1 2 6 → g.F 9 10 12 → g.F 9 12 14 → g.F 4 5 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v6:=u (qaj g a1 (u (fun z=>qAU g z a5 (u (fun z=>qjP g a6 a0 z a8)))))
  qaH g (u (qfL g a4 (u (fun z=>qCi g z v6 (u (fun z=>qBy g z (u (fun z=>qDc g z (u (qwa g a5)))))))) a9)) a3 (u (qlv g (u (qpQ g a6 a0 a2)) a7 v6))

private theorem qFt: g.T 6 9 14 → g.F 6 8 10 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v1:=u (fun z=>qFp g z a2 a3 a4)
  let v2:=u (qcl g v1 (u0 g))
  let v3:=u (fun z=>qEO g z v2 a2 a3 a4)
  let v10:=u (fun z=>qda g a3 z (u (fun z=>qyZ g z v1 a0)))
  qzt g (u (fun z=>qES g a1 v3 z v10 v2 (u (fun z=>qfU g a3 z (u (qzi g a2)))) a2 a4)) (u (fun z=>qta g (u (fun z=>qjS g (u (fun z=>qzM g z v2)) v3 z a1)) (u (qCg g a0)) z v10))

private theorem qFu: g.T 2 4 5 → g.F 6 8 10 → g.F 1 2 6 → g.F 9 10 11 → g.F 4 5 8 → g.T 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qES g a1 a2 (u (fun z=>qzt g z a0)) (u (qAt g a0)) a3 a4 a5 a6

private theorem qFv: g.T 4 7 8 → g.F 7 8 10 → g.F 3 4 6 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (fun z=>qvj g z a1)
  let v2:=u (fun z=>qFt g z v1 a3 a4 a5)
  let v3:=u (fun z=>qFp g z a3 a4 a5)
  let v4:=u (qcl g v3 (u0 g))
  let v5:=u (fun z=>qEO g z v4 a3 a4 a5)
  let v10:=u (fun z=>qfU g a4 z (u (qzi g a3)))
  let v12:=u (fun z=>qmz g z (u0 g) (u (fun z=>qFu g z v1 v5 v4 v10 a3 a5)) (u (fun z=>qjk g a4 z (u (qDt g (u (fun z=>qEY g v3 z a3 a4 a5)))))))
  let v15:=u (fun z=>qAQ g z v4)
  let v18:=u (qgK g (u (fun z=>qcW g a5 a2 z v2)) (u0 g) v10)
  let v22:=u (qCL g v4)
  let v24:=u (fun z=>qBL g z a0)
  let v26:=u (fun z=>qFs g v12 v18 v2 z (u (qfp g (u (fun z=>qCB g z v4)) a5 v24)) a1 v5 v22 v15 v10)
  qEu g (u (fun z=>qFr g v26 z a0 a1 a3 a4 a5)) (u (fun z=>qgR g v3 (u (fun z=>qDa g z v12 v5)) z v26)) a2 (u (fun z=>qjP g v5 v12 z v15)) v24 (u (fun z=>qBt g z v4 (u (qBb g (u (qwa g a1)))))) a1 (u (fun z=>qlK g z v5 v12 v2)) v18 v22 a4 a5

private theorem qFw: g.F 7 8 10 → g.F 3 4 6 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  qlg g (u (fun z=>qcW g a4 a1 z (u (fun z=>qFt g z (u (fun z=>qvj g z a0)) a2 a3 a4)))) (u0 g) (u (fun z=>qFv g z a0 a1 a2 a3 a4)) a0

set_option maxHeartbeats 1000000 in
private theorem qFx: g.F 3 4 6 → g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qFp g z a1 a2 a3)
  let v3:=u (qDt g (u (fun z=>qEY g v1 z a1 a2 a3)))
  let v5:=u (qcl g v1 (u0 g))
  let v8:=u (fun z=>qEO g z v5 a1 a2 a3)
  let v11:=u (qnB g a1 (u (fun z=>qFw g z a0 a1 a2 a3)))
  let v14:=u (fun z=>qvy g z v11)
  let v20:=u (fun z=>qlF g (u (fun z=>qCe g z v14 v8)) (u (fun z=>qBO g z v11)) z (u (fun z=>qjk g a2 z v3)))
  let v22:=u (fun z=>qzt g z v20)
  let v26:=u (qBt g (u (fun z=>qEX g z (u (fun z=>qBP g z v11 (u (fun z=>qDq g z (u (fun z=>qAQ g z v5)))))) a0 v11 v8 v3 v22 (u (qAt g v20)) (u (qCL g v5)) a1 a3)) v5)
  let v29:=u (fun z=>qju g (u (qoz g (u (fun z=>qlK g v22 v8 z (u (fun z=>qzx g z v14)))) (u0 g) a3)) z v26)
  qeb g a3 (u (fun z=>qBL g z (u (qAl g (u (fun z=>que g z (u (fun z=>qCK g z (u (fun z=>qgk g (u (fun z=>qkE g a1 z (u (fun z=>qCT g z v11)))) z v26)))))) v14)))) (u (qzI g (u (fun z=>qzo g z (u (fun z=>qCN g z (u (qsJ g v3 v26)))) (u (qeT g a3 a0 (u (fun z=>qDo g z v29)))))) v29)) (u (fun z=>qzy g z v14))

private theorem qFy: g.T 5 7 8 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  let v3:=u (qcl g (u (fun z=>qFp g z a0 a1 a2)) (u0 g))
  let v5:=u (fun z=>qEO g z v3 a0 a1 a2)
  let v6:=u (qvN g v5)
  let v8:=u (fun z=>qFx g z a0 a1 a2)
  let v10:=u (fun z=>qEz g z v8 (u (fun z=>qvW g z a0)))
  qAT g (u (fun z=>qlK g z v5 (u (fun z=>qdw g v6 z (u (qvJ g v8)))) (u (fun z=>qFt g z v10 a0 a1 a2)))) (u (fun z=>qlY g (u (fun z=>qCB g z v3)) z (u (qBL g (u (fun z=>qkp g v8 z (u (qAH g v6)))))) (u (fun z=>qnB g a0 z (u (qBO g v10))))))

private theorem qFz: g.T 2 9 10 → g.T 3 5 6 → g.F 2 6 9 → g.F 2 5 6 → g.F 4 9 10 → g.F 6 8 10 → False:= fun a0 a1 a2 a3 a4 a5=>
  qAF g (u (qtV g (u (fun z=>qln g z (u (fun z=>qeF g z a0 a4)) a2)))) (u (qaF g a1 (u (fun z=>qlQ g a0 a3 z a5))))

private theorem qFA: g.T 2 4 6 → g.T 1 2 9 → g.T 3 5 6 → g.F 10 12 14 → g.T 12 14 15 → g.T 3 6 7 → g.T 11 12 13 → g.F 4 9 10 → g.T 10 14 15 → g.T 2 4 5 → g.F 7 8 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v4:=u (qur g (u (fun z=>qtT g z a9)))
  let v9:=u (fun z=>qaF g a2 z (u (qAF g (u (qtV g a0)))))
  let v10:=u (fun z=>qux g z v4 v9)
  let v12:=u (fun z=>qrG g v10 a7 z a3)
  qmq g (u (quO g a1 (u (fun z=>qdd g (u (fun z=>qmF g (u (fun z=>qvi g z v10 a7)) a9 z (u (fun z=>qvg g z a2)))) z a5)))) (u (fun z=>qx g v4 v9 z (u (fun z=>qgI g (u (qvd g (u0 g) v12)) z a4)))) (u (fun z=>qlB g (u (fun z=>qza g z a10 (u (qAC g a0)))) a8 z (u (qtk g (u (qbb g (u0 g) v12 (u (qAY g a2)))) a6))))

set_option maxHeartbeats 1000000 in
private theorem qFB: g.F 6 9 14 → g.F 7 8 10 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v1:=u (qAE g a2)
  let v2:=u (fun z=>qFy g z a2 a3)
  let v3:=u (fun z=>qoM g z (u0 g) v2 a1)
  let v4:=u (fun z=>qsj g v1 z v3)
  let v5:=u (fun z=>qvj g z a1)
  let v7:=u (qwd g a0 (u (fun z=>qEs g z a3)) v3)
  let v9:=u (fun z=>qbn g z v1 v3 a0)
  let v10:=u (qCm g v7)
  let v11:=u (qzT g v9)
  let v14:=u (fun z=>qfx g z v11 v2 a1)
  let v17:=u (qur g (u (fun z=>qtT g z v9)))
  let v18:=u (fun z=>qDy g v14 z a3)
  let v19:=u (qAz g (u (fun z=>qAA g v2 z v11)))
  let v20:=u (qCV g (u (qBr g v2 v11)))
  let v21:=u (fun z=>qqc g v17 z v3)
  let v22:=u (qBC g v18)
  let v25:=u (qkg g v20 v7)
  let v27:=u (qAg g (u (fun z=>qwC g z v4 v20 a1)))
  let v28:=u (fun z=>qey g (u (fun z=>qDD g z (u (fun z=>qCM g z v2 v18)))) z v3 a0)
  let v32:=u (fun z=>qBk g z (u (fun z=>qzt g z v9)) (u (fun z=>qFz g z v28 v21 v17 v14 v5)))
  let v33:=u (fun z=>qFA g z v32 v28 v27 v25 v22 v19 v14 v10 v9 a1)
  let v37:=u (fun z=>qrG g (u (fun z=>qln g v33 z v21)) v14 z v27)
  let v40:=u (fun z=>qBG g z v37 (u0 g))
  qmq g (u (quO g v32 (u (fun z=>qdd g (u (fun z=>qmF g (u (fun z=>qeP g z v33 v4 a0)) v9 z (u (fun z=>qvg g z v28)))) z v22)))) (u (fun z=>qaG g v33 (u (fun z=>qsC g (u (fun z=>qcW g a3 z v4 a0)) z v40)) z (u (fun z=>qgI g (u (qvd g (u0 g) v37)) z v25)))) (u (fun z=>qlB g (u (qos g v17 (u (fun z=>qaF g v28 z v40)) v5)) v10 z (u (qtk g (u (qbb g (u0 g) v37 (u (qAY g v28)))) v19))))

set_option maxHeartbeats 1000000 in
private theorem qFC: g.F 5 6 8 → g.F 2 4 6 → g.F 2 9 10 → g.F 7 8 10 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (qAE g a4)
  let v2:=u (fun z=>qFy g z a4 a5)
  let v6:=u (fun z=>qln g a1 z (u (fun z=>qdw g a1 z (u (fun z=>qsj g v1 z (u (fun z=>qoM g z (u0 g) v2 a3)))))))
  let v7:=u (fun z=>qFB g z a3 a4 a5)
  let v13:=u (qBJ g a0 v1)
  let v14:=u (qzT g v13)
  let v17:=u (fun z=>qfx g z v14 v2 a3)
  let v18:=u (fun z=>qBk g z (u (fun z=>qzt g z v13)) a2)
  let v20:=u (qwb g v6 v17)
  let v21:=u (fun z=>qDy g v17 z a5)
  let v28:=u (qBI g (u (fun z=>quX g v18 z a0)))
  let v29:=u (qAg g (u (qrB g (u (qur g (u (fun z=>qtT g z v13)))) a0 (u (fun z=>qvj g z a3)))))
  let v33:=u (fun z=>qrG g v6 v17 z v29)
  qmq g (u (quO g v18 (u (fun z=>qdd g (u (fun z=>qmF g (u (fun z=>qvi g z v6 v17)) v13 z (u (fun z=>qvg g z (u (fun z=>qDf g z a0 v21)))))) z (u (qBC g v21)))))) (u (fun z=>qaG g a1 (u (fun z=>qqi g z (u (qCg g v7)) v14 (u (fun z=>qak g (u (fun z=>qDi g z v18 v2)) z (u (qBH g v7 v28)))))) z (u (fun z=>qgI g (u (qvd g (u0 g) v33)) z (u (qlZ g v29 v20)))))) (u (fun z=>qlB g (u (fun z=>qBf g z v7 a3)) v20 z (u (qtk g (u (qbb g (u0 g) v33 v28)) (u (qAz g (u (qzx g v7))))))))

private theorem qFD: g.F 4 9 10 → g.F 10 12 14 → g.F 6 7 11 → g.F 4 6 8 → g.T 5 6 8 → g.F 2 4 9 → g.F 2 4 6 → g.T 11 12 13 → g.T 8 10 14 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v1:=u (qwb g a5 a0)
  let v2:=u (fun z=>qrG g a5 a0 z a1)
  qiD g a4 (u (fun z=>qaG g a6 a3 z (u (fun z=>qgI g (u (qvd g (u0 g) v2)) z (u (qlZ g a1 v1)))))) (u (fun z=>qlB g a8 v1 z (u (qtk g (u (qbb g (u0 g) v2 a2)) a7))))

private theorem qFE: g.F 10 14 15 → g.T 3 5 7 → g.F 3 4 9 → g.F 1 3 4 → g.F 3 5 6 → g.F 2 9 10 → g.F 5 6 9 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qoB g (u (fun z=>qtD g (u (fun z=>qBD g z a5 a0)) z a3 a2)) (u (fun z=>qnJ g (u (fun z=>qzZ g a5 z a0)) z a4 a6)) a1

private theorem qFF: g.T 9 10 12 → g.T 12 14 15 → g.T 10 14 15 → g.F 6 7 11 → g.F 4 6 8 → g.T 5 6 8 → g.F 2 4 6 → g.T 11 12 13 → g.T 8 10 14 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qaG g a6 a4 (u (fun z=>qiD g a5 z (u (fun z=>qlB g a8 a2 z (u (qtk g (u (qbb g (u0 g) a0 a3)) a7)))))) (u (fun z=>qgI g (u (qvd g (u0 g) a0)) z a1))

private theorem qFG: g.F 4 6 8 → g.F 3 5 6 → g.T 5 6 8 → g.F 2 4 9 → g.F 2 4 6 → g.F 2 9 10 → g.T 11 12 13 → g.T 8 10 14 → g.F 7 8 10 → g.F 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (qAH g a4)
  let v3:=u (fun z=>qoM g z (u0 g) a9 a8)
  let v6:=u (fun z=>qCG g a0 z a10)
  let v9:=u (qoi g v6 v1)
  let v10:=u (fun z=>qhd g z v6 v1)
  let v11:=u (qAg g (u (qbN g a4 a0 (u (fun z=>qvj g z a8)))))
  let v12:=u (fun z=>qFD g z v11 v9 a0 a2 a3 a4 a6 a7)
  let v13:=u (fun z=>qZ g z v12 (u (qCB g a5)))
  let v15:=u (fun z=>qmM g (u (fun z=>qBS g (u (qCW g a0)) z a10)) z (u (fun z=>qfx g v12 z a9 a8)))
  let v16:=u (fun z=>qFE g z v15 v13 v10 a1 a5 v3)
  let v18:=u (fun z=>qFF g z (u (qlZ g v11 v16)) v16 v9 a0 a2 a4 a6 a7)
  qoB g (u (fun z=>qtD g (u (fun z=>qnZ g z a5 v18 v11)) z v10 v13)) (u (fun z=>qnJ g (u (fun z=>qnc g z a5 v18 v11)) z a1 v3)) v15

private theorem qFH: g.T 4 5 7 → g.T 10 14 15 → g.F 10 12 14 → g.T 4 6 8 → g.F 2 9 10 → g.T 8 10 14 → g.T 6 9 14 → g.F 4 6 9 → g.T 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v2:=u (qCg g a6)
  let v3:=u (fun z=>qsC g z a3 v2)
  let v10:=u (qBq g (u (qdk g a8 a0)))
  let v11:=u (fun z=>qlJ g z (u (fun z=>qjs g z a8 a0)) v3 a7)
  let v13:=u (fun z=>qBk g v11 z a4)
  let v14:=u (fun z=>qnc g v11 a4 z a2)
  qbW g a3 (u (fun z=>cap g l12 l26 l68 l8c lce (u (fun z=>qlz g v13 z (u (fun z=>qim g z a8 a0)) v3)) (u (fun z=>qfS g z v2 (u (qAT g v13)) (u (fun z=>qfI g (u (fun z=>qhm g a8 z a0)) z (u (qBH g a6 v10)))))) z (u (fun z=>qgI g (u (qvd g (u0 g) v14)) z (u (qlZ g a2 a1)))))) (u (fun z=>qlB g a5 a1 z (u (qtk g (u (qbb g (u0 g) v14 v10)) (u (qAz g (u (qzx g a6))))))))

private theorem qFI: g.F 4 5 7 → g.T 4 6 8 → g.F 3 5 6 → g.F 2 9 10 → g.T 6 8 11 → g.F 7 8 10 → g.F 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  qnJ g (u (fun z=>qBk g z (u (fun z=>qzt g z (u (fun z=>qva g z a0 a6)))) a3)) (u (fun z=>qkU g z (u (fun z=>qCM g z a6 (u (fun z=>qDy g (u (fun z=>qfx g z a0 a6 a5)) z a7)))) (u (qqi g a1 a4 a0)))) a2 (u (fun z=>qoM g z (u0 g) a6 a5))

private theorem qFJ: g.F 2 4 6 → g.F 2 9 10 → g.F 7 8 10 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v1:=u (fun z=>qFB g z a2 a3 a4)
  let v4:=u (fun z=>qBf g z v1 a2)
  let v5:=u (qCg g v1)
  let v7:=u (fun z=>qFy g z a3 a4)
  let v9:=u (fun z=>qsj g (u (qAE g a3)) z (u (fun z=>qoM g z (u0 g) v7 a2)))
  let v12:=u (fun z=>qFC g z a0 a1 a2 a3 a4)
  let v13:=u (fun z=>qaF g z v12 v5)
  let v14:=u (fun z=>qFG g z v13 v12 (u (fun z=>qln g a0 z (u (fun z=>qdw g a0 z v9)))) a0 a1 (u (qAz g (u (qzx g v1)))) v4 a2 v7 a4)
  let v15:=u (fun z=>qsC g z v14 v5)
  let v19:=u (fun z=>qFI g z v14 v13 a1 v5 a2 v7 a4)
  qzZ g a1 (u (fun z=>qlJ g z (u (fun z=>qjs g z a3 v19)) v15 v9)) (u (fun z=>qFH g v19 z (u (qAg g (u (fun z=>qAU g z a2 (u (qiP g a4 v15 v9)))))) v14 a1 v4 v1 v9 a3))

private theorem qFK: g.T 5 6 8 → g.F 2 3 6 → g.T 3 5 7 → g.F 10 12 14 → g.F 4 9 10 → g.T 2 4 6 → g.T 11 12 13 → g.T 8 10 14 → g.T 6 8 11 → g.F 5 6 9 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v3:=u (fun z=>qvk g a5 z (u (fun z=>qaF g z a0 a8)))
  let v4:=u (fun z=>quk g z (u (fun z=>qop g z a0 a8)) a9)
  let v7:=u (qwb g v4 a4)
  let v9:=u (fun z=>qrG g v4 a4 z a3)
  qiD g a0 (u (fun z=>qo g a1 (u (fun z=>qek g (u (qnD g (u (fun z=>qvi g z v4 a4)) a5 (u (fun z=>qoB g z v3 a2)))) z a8)) z (u (fun z=>qgI g (u (qvd g (u0 g) v9)) z (u (qlZ g a3 v7)))))) (u (fun z=>qlB g a7 v7 z (u (qtk g (u (qbb g (u0 g) v9 (u (qBq g (u (qkU g v3 a2)))))) a6))))

private theorem qFL: g.T 3 5 6 → g.T 2 4 6 → g.F 7 8 10 → g.F 10 12 14 → g.T 1 2 9 → g.T 3 6 7 → g.T 11 12 13 → g.F 4 9 10 → g.T 10 14 15 → g.T 2 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  qlZ g a3 a8 (u (fun z=>qFA g a1 a4 a0 a3 z a5 a6 a7 a8 a9 a2))

private theorem qFM: g.F 2 9 10 → g.F 7 8 10 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qFB g z a1 a2 a3)
  let v3:=u (qAz g (u (qzx g v1)))
  let v6:=u (fun z=>qFy g z a2 a3)
  let v8:=u (fun z=>qFJ g z a0 a1 a2 a3)
  let v9:=u (qAC g v8)
  let v13:=u (fun z=>qBl g a1 z v9)
  let v18:=u (fun z=>qDy g v13 z a3)
  let v19:=u (qAg g (u (qAW g a1 v9)))
  let v20:=u (qBC g v18)
  let v23:=u (fun z=>qFK g z (u (fun z=>qCt g z v20)) (u (fun z=>qCM g z v6 v18)) v19 v13 v8 v3 (u (fun z=>qBf g z v1 a1)) (u (qCg g v1)) (u (fun z=>qoM g z (u0 g) v6 a1)))
  qFL g (u (fun z=>qDf g z v23 v18)) v8 a1 v19 (u (fun z=>qBk g z (u (fun z=>qyX g z v8)) a0)) v20 v3 v13 (u (qwb g (u (fun z=>qux g z (u (qur g (u (qwt g v8)))) v23)) v13)) (u (fun z=>qva g z (u (fun z=>qDd g z v9)) v6))

private theorem qFN: g.F 5 6 8 → g.T 2 9 10 → g.F 6 8 10 → g.F 4 5 6 → False:= fun a0 a1 a2 a3=>
  qur g (u (fun z=>qtT g z (u (qBJ g a0 a3)))) (u (fun z=>qlQ g a1 z a0 a2))

private theorem qFO: g.F 7 8 10 → g.T 3 4 5 → g.F 2 3 4 → False:= fun a0 a1 a2=>
  let v1:=u (fun z=>qFy g z a1 a2)
  let v7:=u (qCg g (u (fun z=>qFB g z a0 a1 a2)))
  let v8:=u (fun z=>qFM g z a0 a1 a2)
  let v9:=u (fun z=>qFN g z v8 (u (fun z=>qvj g z a0)) (u (qAE g a1)))
  qfx g (u (qeF g (u (fun z=>quk g z (u (fun z=>qop g z v9 v7)) (u (fun z=>qoM g z (u0 g) v1 a0)))) v8)) (u (qzT g (u (fun z=>qpI g v8 z (u (fun z=>qfU g a1 z (u (fun z=>qmD g v9 z v7)))) (u (fun z=>qqn g v1 z a0)))))) v1 a0

private theorem qFP: g.T 4 6 8 → g.F 4 7 11 → g.T 6 10 12 → g.T 6 8 11 → g.T 2 9 10 → g.T 11 12 13 → g.F 4 5 7 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  qag g (u (qv g a4 a7 (u (fun z=>qsC g z a0 a3)))) a2 a1 (u (fun z=>qkq g (u (qqi g a0 a3 a6)) z a5))

private theorem qFQ: g.F 4 6 8 → g.F 1 3 6 → g.T 3 5 7 → g.F 8 10 12 → g.F 3 5 6 → g.F 6 8 10 → g.T 2 9 10 → g.F 2 4 9 → g.F 9 12 14 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qdQ g (u (fun z=>qwk g (u (fun z=>qrH g a6 z a0 a5)) a2 a1 z a4)) a7 (u (fun z=>qij g z a0 a5 a3)) a8

private theorem qFR: g.F 4 7 11 → g.T 4 8 12 → g.T 2 6 8 → g.T 6 9 15 → g.T 4 6 7 → g.T 5 7 11 → g.F 6 8 12 → g.T 10 12 14 → g.T 6 9 14 → g.T 6 8 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v4:=u (qBH g a8 (u (qfE g a4 a0)))
  fork g l48 l8c lce l47 l7d lde a1 (u (fun z=>qhh g a3 a6 z (u (fun z=>qCj g (u (qty g a5 v4)) z a7)))) (u (qzl g (u (fun z=>qfS g a2 a9 z a0)))) (u (fun z=>cup g l57 l7d lde lef (u (fun z=>p10 g l57 l7b lbd a5 z v4)) z (u (qAj g (u (qDm g a3))))))

private theorem qFS: g.T 3 4 9 → g.F 6 8 12 → g.F 8 10 12 → g.T 6 9 14 → g.F 5 6 9 → g.F 3 5 6 → g.T 6 8 11 → g.F 6 8 10 → g.T 2 9 10 → g.F 2 4 9 → g.T 3 4 7 → g.F 0 1 2 → g.F 4 5 7 → g.F 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
  let v0:=u (qor g a3 a7 a2)
  let v2:=u (qvy g (u (fun z=>qAA g a13 z a12)))
  let v6:=u (qCV g (u (qBr g a13 a12)))
  let v9:=u (fun z=>qCM g z a13 a0)
  let v13:=u (fun z=>qFQ g z (u (fun z=>qek g z (u (fun z=>qkT g a8 (u (fun z=>qCt g z (u (qBC g a0)))) z a7)) a6)) v9 a2 a5 a7 a8 a9 v6)
  let v17:=u (qqi g v13 a6 a12)
  let v23:=u (fun z=>qte g a11 (u (fun z=>qnJ g z (u (fun z=>qkU g z v9 v17)) a5 a4)) z v6)
  let v28:=u (fun z=>qFR g z (u (qdq g v23 a14 (u (fun z=>qpb g z (u (fun z=>qtg g v23 (u (fun z=>qAs g z (u (fun z=>qqx g v13 z a6)))) z a2)) v2)))) (u (fun z=>qjj g v23 z a7 a2)) (u (qof g a14 (u (fun z=>qsC g z v13 a6)) (u (qBM g a13 a12)))) (u (qAH g (u (fun z=>qtV g z v13)))) v17 a1 v0 a3 a6)
  qCU g (u (qfZ g v23 (u (fun z=>qug g z v28)) (u (fun z=>qhY g a10 z (u (fun z=>qDc g z v2)))))) (u (qfI g a10 v28)) v0

private theorem qFT: g.T 2 9 12 → g.F 2 4 8 → g.T 6 9 15 → g.T 4 6 7 → g.T 5 7 11 → g.F 6 8 12 → g.F 8 10 12 → g.T 6 9 14 → g.T 6 8 11 → g.F 6 8 10 → g.T 3 4 7 → g.T 8 10 11 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v0:=u (qor g a7 a9 a6)
  let v7:=u (fun z=>qFR g z (u (qdq g a0 a12 (u (fun z=>qpb g z (u (fun z=>qtg g a0 a1 z a6)) a11)))) (u (fun z=>qjj g a0 z a9 a6)) a2 a3 a4 a5 v0 a7 a8)
  qCU g (u (qfZ g a0 (u (fun z=>qug g z v7)) (u (fun z=>qhY g a10 z (u (fun z=>qDc g z a11)))))) (u (qfI g a10 v7)) v0

private theorem qFU: g.F 8 10 12 → g.T 6 9 14 → g.F 5 6 9 → g.T 6 8 11 → g.T 5 6 8 → g.T 2 9 10 → g.F 2 4 9 → g.T 3 4 7 → g.F 0 1 2 → g.F 4 5 7 → g.F 5 7 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v0:=u (fun z=>qAA g a10 z a9)
  let v1:=u (qvy g v0)
  let v2:=u (fun z=>qlG g a4 z v1)
  let v7:=u (qCV g (u (qBr g a10 a9)))
  let v12:=u (fun z=>qiD g a4 z (u (fun z=>qsI g (u (fun z=>qAb g z v2 a1)) z (u (qzG g v0 a0)))))
  let v14:=u (fun z=>qeC g a11 (u (fun z=>qFS g z v12 a0 a1 a2 (u (fun z=>qaF g z a4 a3)) a3 v2 a5 a6 a7 a8 a9 a10 a11)) z v7)
  let v15:=u (fun z=>qij g v14 z v2 a0)
  let v19:=u (qqi g v15 a3 a9)
  let v25:=u (fun z=>qDi g z (u (fun z=>qte g a8 z (u (fun z=>qFT g z (u (fun z=>qAs g z (u (fun z=>qqx g v15 z a3)))) (u (qof g a11 (u (fun z=>qsC g z v15 a3)) (u (qBM g a10 a9)))) (u (qAH g (u (fun z=>qtV g z v15)))) v19 v12 a0 a1 a3 v2 a7 v1 a11)) v7)) a10)
  qCU g (u (qeR g v14 a9 (u (fun z=>qoD g v25 z (u (fun z=>qDc g z v1)))))) (u (qak g v25 v19)) (u (qor g a1 v2 a0))

private theorem qFV: g.F 7 8 10 → g.F 2 3 4 → g.F 4 5 7 → g.F 4 5 6 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qFO g a0 z a1)
  qCB g (u (fun z=>qCn g (u (fun z=>qei g z a1 v1 a2)) z a0)) (u (qcl g (u (qnj g a1 v1 a3)) (u0 g)))

private theorem qFW: g.T 2 9 14 → g.F 12 13 15 → g.T 6 10 12 → g.T 10 14 15 → g.F 8 10 14 → g.F 2 4 7 → g.F 4 7 10 → g.F 0 1 2 → g.T 3 4 7 → g.F 6 8 10 → g.T 6 8 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  qrZ g (u (fun z=>qkP g a7 (u (fun z=>qdR g z (u (fun z=>qoc g a0 z a9 a4)) a10)) z (u (fun z=>qbY g a9 z a4)))) a2 a5 (u (fun z=>qtJ g a8 z (u (fun z=>qie g (u (fan g l29 l9e l24 l47 l7a lae a0 a5 a6)) a3 z a1))))

private theorem qFX: g.T 4 7 11 → g.F 0 1 2 → g.F 4 5 11 → g.T 5 6 8 → g.T 3 4 7 → g.F 6 8 10 → g.T 6 9 15 → g.T 6 9 14 → g.F 4 6 9 → g.T 2 9 12 → g.T 4 6 10 → g.F 3 4 6 → g.T 2 9 10 → g.T 7 8 10 → g.T 6 8 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
  let v0:=u (qzx g a7)
  let v3:=u (fun z=>qhY g a4 z (u (fun z=>qDc g z (u (qvy g v0)))))
  let v6:=u (fun z=>qug g z a0)
  let v7:=u (qfI g a4 a0)
  let v10:=u (fun z=>qzW g z a13 v7)
  let v16:=u (qjr g a13 (u (fun z=>qor g a7 a5 z (u (qCU g (u (qfZ g a9 v6 v3)) v7)))))
  let v17:=u (fun z=>qAo g z v16 a7)
  let v19:=u (qgH g (u (qnp g a10 v17 a2)) (u (qAz g v0)))
  let v21:=u (qlV g a1 (u (fun z=>qlJ g z (u (fun z=>qcD g z a4 a0)) a11 a8)) (u (fun z=>qFW g z v19 v17 (u (qih g a6 a5 v10)) v10 v6 v3 a1 a4 a5 a14)))
  qdR g (u (fun z=>qkP g a1 z (u (fun z=>qrZ g z v17 v6 (u (fun z=>qtJ g a4 z (u (fun z=>qgd g (u (qvz g a7)) v21 z v19)))))) (u (fun z=>qbY g a5 z v10)))) (u (fun z=>qqb g a12 (u (fun z=>qlv g v21 z v16 v19)) z (u (fun z=>qiD g a3 z (u (fun z=>qry g v0 v21 z v19)))))) a14

private theorem qFY: g.F 4 6 9 → g.T 2 9 12 → g.T 4 6 8 → g.T 2 9 10 → g.F 2 3 4 → g.F 4 5 7 → g.T 6 8 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v2:=u (fun z=>qsC g z a2 a6)
  let v6:=u (qqi g a2 a6 a5)
  let v7:=u (fun z=>qAM g z a5)
  let v8:=u (fun z=>qFV g z a4 a5 v7)
  let v9:=u (qcW g a4 v2 a0)
  let v10:=u (qof g a4 v2 a0)
  let v11:=u (qzx g v9)
  let v12:=u (qAz g v11)
  let v13:=u (qvy g v11)
  let v17:=u (fun z=>qgD g a2 z v13)
  let v18:=u (fun z=>qva g z a5 (u (fun z=>qnB g z v8 v13)))
  let v19:=u (fun z=>qBS g (u (fun z=>qnS g z v8 v13)) z a4)
  let v23:=u (fun z=>qFX g z (u (fun z=>qzt g z v18)) (u (qAt g v18)) (u (fun z=>qFN g z a3 v17 v7)) v19 v17 v10 v9 a0 a1 (u (qv g a3 a4 v2)) v2 a3 v8 a6)
  qjr g v8 (u (fun z=>qFT g a1 (u (fun z=>qAs g z (u (fun z=>qqx g a2 z a6)))) v10 (u (qAH g (u (fun z=>qtV g z a2)))) v6 (u (fun z=>qmL g a2 z v23 (u (fun z=>qkq g v6 z v12)))) z v9 a6 v17 v19 v13 a4)) (u (fun z=>qAo g (u (fun z=>qFP g a2 v23 z a6 a3 v12 a5 a4)) z v9))

private theorem qFZ: g.T 5 7 8 → g.F 2 3 4 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  qAD g (u (fun z=>qei g z a1 (u (fun z=>qFy g a0 z a1)) a2)) (u (fun z=>qvy g z (u (qnB g a0 (u (fun z=>qFV g z a1 a2 (u (fun z=>qAM g z a2))))))))

private theorem qGa: g.T 4 6 8 → g.T 2 9 10 → g.F 2 3 4 → g.F 4 5 7 → g.T 6 8 11 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qFZ g z a2 a3)
  let v11:=u (qBM g v2 a3)
  let v13:=u (fun z=>qsC g z a0 a4)
  let v18:=u (fun z=>qte g (u (fun z=>qzt g z (u (fun z=>qva g z a3 v2)))) z (u (fun z=>qFY g v11 z a0 a1 a2 a3 a4)) (u (qCV g (u (qBr g v2 a3)))))
  qfE g (u (qAH g (u (fun z=>qtV g z a0)))) (u (qcD g (u (fun z=>qlJ g v18 z v13 v11)) (u (fun z=>qBS g (u (fun z=>qnS g z (u (fun z=>qFV g z a2 a3 (u (fun z=>qAM g z a3)))) (u (qvy g (u (fun z=>qAA g v2 z a3)))))) z a2)))) (u (fun z=>qBH g (u (qcW g a2 v13 v11)) z (u (qak g (u (fun z=>qDi g z v18 v2)) (u (qqi g a0 a4 a3))))))

set_option maxHeartbeats 1000000 in
private theorem qGb: g.F 3 5 7 → g.T 1 2 9 → g.F 5 7 11 → g.F 4 5 7 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qFZ g z a4 a3)
  let v1:=u (fun z=>qAA g v0 z a3)
  let v2:=u (qvy g v1)
  let v8:=u (qCV g (u (qBr g v0 a3)))
  let v15:=u (qCM g a0 v0)
  let v18:=u (fun z=>qeC g a4 v15 z v8)
  let v19:=u (qyp g a4 a2 v15 (u (fun z=>qzB g a0 z v0)))
  let v27:=u (fun z=>qCE g z (u (fun z=>qcV g (u (fun z=>qph g (u (fun z=>qCB g z v19)) a4 z (u (fun z=>qpF g z v2 a3 a2)))) z a0 a2)))
  let v28:=u (qlh g a4 v15 v27)
  let v32:=u (fun z=>qP g (u (qeR g v18 a3 (u (fun z=>qoD g (u (fun z=>qDi g z a1 v0)) z (u (fun z=>qDc g z v2)))))) z (u (qkg g v8 v28)))
  let v33:=u (fun z=>qjr g (u (fun z=>qFV g z a4 a3 (u (fun z=>qAM g z a3)))) z (u (fun z=>qlv g v28 (u (qCL g v19)) z (u (qtk g (u (qrx g v18 a3 a2)) (u (qAz g v1)))))))
  let v40:=u (fun z=>qlG g (u (quX g a1 (u (qzp g (u (fun z=>qbE g (u (fun z=>qcs g z a4 v15 v27)) (u (fun z=>qlU g z (u (fun z=>qjC g z v2 a0 a2)) v33 v32)) z (u (fun z=>qpV g z (u (fun z=>qsE g v18 (u (qAJ g (u (fun z=>qva g z a3 v0)))) z v33)) v2)))))))) z v2)
  qcW g a4 (u (fun z=>qsK g z (u (fun z=>qij g v18 z v40 v33)) a0 v0)) (u (qBM g v0 a3)) (u (fun z=>qor g z v40 v33 v32))

private theorem qGc: g.F 10 12 14 → g.F 0 1 3 → g.F 2 3 8 → g.T 0 2 4 → g.F 8 10 12 → g.F 4 8 10 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qcm g (u (fork g l02 l24 l48 l01 l13 l38 a3 (u (fun z=>qK g z a5 a4 a0)) a1)) (u (fun z=>qlU g a2 z a4 a0)) a6

private theorem qGd: g.T 4 6 8 → g.T 9 12 13 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v0:=u (fun z=>qAV g z a2)
  quQ g (u (fun z=>qkZ g (u (fun z=>qtV g z a0)) (u (qBM g v0 a3)) z (u (qCV g (u (qBr g v0 a3)))))) a1 (u (fun z=>qqi g a0 z a3 a2))

private theorem qGe: g.F 3 5 6 → g.F 4 6 8 → g.T 0 2 4 → g.T 3 4 9 → g.F 8 10 12 → g.T 3 5 7 → g.T 8 10 11 → g.T 7 8 10 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v2:=u (fun z=>qCt g z (u (qzc g a5)))
  let v7:=u (fun z=>qlG g (u (fun z=>qCI g a0 z (u (fun z=>qDD g z a5)))) z a6)
  let v10:=u (fun z=>qek g (u (fun z=>qwk g (u (fun z=>qbN g z a1 v7 a4)) a5 z a2 a0)) z (u (qAF g a1)))
  qZ g a3 (u (fun z=>qwb g (u (fun z=>qvB g z (u (fun z=>qmp g z a7 a6)))) z (u (qot g a7 (u (qon g v2 v10 v7)))))) (u (qCB g (u (fun z=>qkT g z v2 v10 v7))))

private theorem qGf: g.F 4 9 12 → g.F 8 10 12 → g.T 3 5 7 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v1:=u (fun z=>qAV g z a3)
  let v2:=u (fun z=>qCA g v1 z a4)
  let v3:=u (fun z=>qCz g z v2)
  let v4:=u (fun z=>qFO g z v2 v3)
  let v6:=u (qvy g (u (fun z=>qAA g v1 z a4)))
  let v8:=u (fun z=>qvB g z (u (fun z=>qmp g z v4 v6)))
  let v9:=u (fun z=>qva g z a4 v1)
  let v13:=u (qCV g (u (qBr g v1 a4)))
  let v18:=u (fun z=>qdQ g z v8 a0 v13)
  let v20:=u (fun z=>qGd g z (u (qzY g a0 v8)) a3 a4)
  let v22:=u (fun z=>qGe g z v20 v18 (u (fun z=>qeC g v3 z a0 v13)) a1 a2 v6 v4)
  quO g (u (fun z=>qte g (u (fun z=>qzt g z v9)) z (u (fun z=>qfd g v8 z a0)) v13)) (u (fun z=>qdd g (u (fun z=>qmF g v18 v9 z (u (fun z=>qvg g z v22)))) z (u (qzc g a2)))) (u (fun z=>qqo g z (u (fun z=>qrB g (u (qur g (u (fun z=>qtT g z v9)))) (u (fun z=>qaF g v22 z (u (qAF g v20)))) z a1)) v6))

private theorem qGg: g.F 1 3 5 → g.F 3 5 8 → g.F 8 10 12 → g.F 4 8 10 → g.F 9 12 14 → g.F 0 1 2 → g.F 5 8 9 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qtg g (u (fun z=>qte g a5 (u (fun z=>qqg g z a0 a1 a6)) z a4)) (u (fun z=>qAX g a0 z a1)) a3 a2

set_option maxHeartbeats 1000000 in
private theorem qGh: g.F 8 10 12 → g.T 3 5 7 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v0:=u (fun z=>qDD g z a1)
  let v1:=u (fun z=>qAV g z a2)
  let v3:=u (qvy g (u (fun z=>qAA g v1 z a3)))
  let v4:=u (fun z=>qpF g z v3 a3 a2)
  let v7:=u (qCV g (u (qBr g v1 a3)))
  let v8:=u (fun z=>qva g z a3 v1)
  let v9:=u (fun z=>qzt g z v8)
  let v11:=u (qBM g v1 a3)
  let v12:=u (quC g v1)
  let v13:=u (fun z=>qGf g z a0 a1 a2 a3)
  let v14:=u (fun z=>qsE g v13 (u (qAJ g v8)) z a0)
  let v15:=u (fun z=>qrY g z v14 v3)
  let v19:=u (fun z=>qGg g z v15 a0 v4 v7 v9 v12)
  let v24:=u (fun z=>qij g v13 z (u (fun z=>qlG g (u (fun z=>qCI g (u (qvg g v19)) z v0)) z v3)) a0)
  let v25:=u (fun z=>qtV g z v24)
  let v26:=u (fun z=>qqi g v24 z a3 a2)
  let v28:=u (fun z=>qCg g z v26)
  qeR g v13 a3 (u (fun z=>qoD g (u (fun z=>qam g (u (fun z=>qlK g v9 z (u (fun z=>qbp g z v0 v15 v12)) v28)) (u (fun z=>qBv g z v26)) z v1)) z (u (fun z=>qDc g z v3)))) (u (fun z=>qP g z (u (fun z=>qGc g z (u (fun z=>qoB g z v19 a1)) (u (fun z=>qsQ g v0 z (u (fun z=>qfz g z v14 v3)))) (u (fun z=>qeP g z v25 v11 v28)) a0 v4 v3)) (u (qkg g v7 (u (qnO g v25 v11 v28))))))

private theorem qGi: g.T 4 6 8 → g.F 12 13 15 → g.F 10 12 13 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v4:=u (fun z=>qqi g a0 z a4 a3)
  qlv g (u (qnO g (u (fun z=>qtV g z a0)) (u (qBM g (u (fun z=>qAV g z a3)) a4)) (u (fun z=>qCg g z v4)))) (u (fun z=>qBG g v4 z (u0 g))) a2 a1

private theorem qGj: g.F 2 4 6 → g.F 4 6 8 → g.F 6 8 10 → g.F 5 7 8 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qCA g a3 z a4)
  let v2:=u (fun z=>qFO g z v0 (u (fun z=>qCz g z v0)))
  qCB g (u (fun z=>qrH g z a0 a1 a2)) (u (fun z=>qwr g a0 (u (fun z=>qzt g z (u (fun z=>qva g z a4 a3)))) a4 a1 z (u (fun z=>qvB g z (u (fun z=>qmp g z v2 (u (qvy g (u (fun z=>qAA g a3 z a4)))))))) a3 v2 a2))

private theorem qGk: g.T 9 10 11 → g.F 4 6 8 → g.F 3 5 6 → g.T 3 5 7 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (fun z=>qAV g z a4)
  let v2:=u (fun z=>qAA g v1 z a5)
  let v3:=u (qvy g v2)
  let v5:=u (fun z=>qCI g a2 z (u (fun z=>qDD g z a3)))
  let v6:=u (fun z=>qlG g v5 z v3)
  let v7:=u (fun z=>qGj g z a1 v6 v1 a5)
  let v8:=u (qAF g a1)
  let v12:=u (fun z=>qCt g z (u (qzc g a3)))
  let v13:=u (fun z=>qCA g v1 z a5)
  let v20:=u (fun z=>qdm g z a0 a5 a4)
  qek g (u (fun z=>qwk g v7 a3 z (u (fun z=>qvi g z (u (fun z=>qvB g z (u (fun z=>qmp g z (u (fun z=>qFO g z v13 (u (fun z=>qCz g z v13)))) v3)))) v20)) a2)) (u (fun z=>qon g v12 z v6 (u (fun z=>qFK g v5 v12 a3 (u (qAg g (u (fun z=>qGh g z a3 a4 a5)))) v20 v7 (u (qAz g v2)) z v8 (u (fun z=>qcl g z (u0 g) a0)))))) v8

private theorem qGl: g.F 12 13 15 → g.F 3 5 6 → g.T 3 5 7 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qAV g z a3)
  let v2:=u (qvy g (u (fun z=>qAA g v0 z a4)))
  let v5:=u (fun z=>qlG g (u (fun z=>qCI g a1 z (u (fun z=>qDD g z a2)))) z v2)
  let v6:=u (fun z=>qCA g v0 z a4)
  let v8:=u (fun z=>qFO g z v6 (u (fun z=>qCz g z v6)))
  let v10:=u (qjr g v8 (u (fun z=>qGh g z a2 a3 a4)))
  let v16:=u (fun z=>qGi g z a0 v10 a3 a4)
  let v19:=u (fun z=>qGk g z v16 a1 a2 a3 a4)
  qwk g (u (fun z=>qGj g z v16 v5 v0 a4)) a2 (u (fun z=>qek g z (u (fun z=>qkT g (u (fun z=>qCB g z v19)) (u (fun z=>qCt g z (u (qzc g a2)))) z v5)) (u (qAF g v16)))) (u (fun z=>qwh g z (u (fun z=>qpF g z v2 a4 a3)) (u (fun z=>qvB g z (u (fun z=>qmp g z v8 v2)))) (u (fun z=>qzC g z v19)) (u (fun z=>qlv g z (u (qCL g v19)) v10 a0)))) a1

private theorem qGm: g.T 12 13 15 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  let v0:=u (fun z=>qAV g z a1)
  let v1:=u (fun z=>qCA g v0 z a2)
  let v4:=u (fun z=>qAA g v0 z a2)
  qrx g (u (fun z=>qzY g z (u (fun z=>qvB g z (u (fun z=>qmp g z (u (fun z=>qFO g z v1 (u (fun z=>qCz g z v1)))) (u (qvy g v4)))))) (u (fun z=>qiQ g (u (qBr g v0 a2)) z a0)))) a2 a1 (u (fun z=>qtk g z (u (qAz g v4)) a0))

private theorem qGn: g.F 6 8 10 → g.F 5 6 8 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v0:=u (fun z=>qAV g z a2)
  let v1:=u (fun z=>qCA g v0 z a3)
  let v3:=u (fun z=>qFO g z v1 (u (fun z=>qCz g z v1)))
  qwb g (u (fun z=>qvB g z (u (fun z=>qmp g z v3 (u (qvy g (u (fun z=>qAA g v0 z a3)))))))) (u (fun z=>qdm g z (u (qCB g (u (fun z=>qFN g a1 z a0 (u (fun z=>qAM g z a3)))))) a3 a2)) (u (qot g v3 (u (qos g (u (qur g (u (fun z=>qtT g z (u (fun z=>qva g z a3 v0)))))) a1 a0))))

private theorem qGo: g.F 2 9 10 → g.T 3 5 7 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v0:=u (fun z=>qAV g z a2)
  let v2:=u (qvy g (u (fun z=>qAA g v0 z a3)))
  let v3:=u (fun z=>qCA g v0 z a3)
  let v5:=u (fun z=>qFO g z v3 (u (fun z=>qCz g z v3)))
  let v8:=u (fun z=>qGm g z a2 a3)
  let v11:=u (fun z=>qGl g v8 z a1 a2 a3)
  let v19:=u (fun z=>qva g z a3 v0)
  qmF g (u (fun z=>qvi g z (u (fun z=>qvB g z (u (fun z=>qmp g z v5 v2)))) (u (fun z=>qdm g z (u (qCB g a0)) a3 a2)))) v19 (u (fun z=>qdd g z (u (fun z=>quO g (u (fun z=>qBk g z (u (fun z=>qzt g z v19)) a0)) z (u (fun z=>qqo g z (u (fun z=>qGn g z (u (fun z=>qaF g v11 z (u (qAF g (u (fun z=>qGi g z v8 (u (qjr g v5 (u (fun z=>qGh g z a1 a2 a3)))) a2 a3)))))) a2 a3)) v2)))) (u (qzc g a1)))) (u (fun z=>qvg g z v11))

private theorem qGp: g.F 8 10 14 → g.T 2 9 14 → g.F 2 5 8 → g.F 1 3 5 → g.F 4 8 10 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  qAX g a3 (u (fun z=>qnh g a1 z a4 a0)) (u (fun z=>qrY g z (u (fun z=>qeQ g a1 a2 z a0)) a5))

set_option maxHeartbeats 1000000 in
private theorem qGq: g.T 3 5 7 → g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  let v0:=u (fun z=>qGm g z a1 a2)
  let v1:=u (fun z=>qAV g z a1)
  let v2:=u (fun z=>qCA g v1 z a2)
  let v4:=u (fun z=>qFO g z v2 (u (fun z=>qCz g z v2)))
  let v5:=u (fun z=>qAA g v1 z a2)
  let v6:=u (qvy g v5)
  let v8:=u (fun z=>qvB g z (u (fun z=>qmp g z v4 v6)))
  let v9:=u (fun z=>qpF g z v6 a2 a1)
  let v10:=u (fun z=>qva g z a2 v1)
  let v12:=u (qur g (u (fun z=>qtT g z v10)))
  let v16:=u (fun z=>qzt g z v10)
  let v19:=u (qjr g v4 (u (fun z=>qGh g z a0 a1 a2)))
  let v21:=u (fun z=>qGl g v0 z a0 a1 a2)
  let v23:=u (fun z=>qvg g z v21)
  let v24:=u (fun z=>qaF g v21 z (u (qAF g (u (fun z=>qGi g z v0 v19 a1 a2)))))
  let v26:=u (fun z=>qGn g z v24 a1 a2)
  let v30:=u (fun z=>qdm g (u (qeF g v8 (u (fun z=>qGo g z a0 a1 a2)))) z a2 a1)
  let v31:=u (fun z=>qzC g z v30)
  let v33:=u (fun z=>qlv g z (u (qCL g v30)) v19 v0)
  let v36:=u (fun z=>qdd g (u (fun z=>qmF g (u (fun z=>qwh g z v9 v8 v31 v33)) v10 z v23)) z (u (qzc g a0)))
  let v37:=u (fun z=>quO g z v36 (u (fun z=>qqo g z v26 v6)))
  let v39:=u (fun z=>qlV g v16 v37 z v33)
  let v43:=u (fun z=>cup g l35 l56 l6b lbd v21 z (u (qvA g v26 (u (fun z=>qGp g z v39 (u (fun z=>qfs g v12 z v24)) v23 v9 v6)))))
  qqA g (u (fun z=>qrw g v31 v16 z (u (fun z=>qdV g z v6 v12 v43)))) (u (qCp g v39)) v36 (u (fun z=>qao g z (u (qhb g (u (fun z=>qte g v16 v37 z (u (qCV g (u (qBr g v1 a2)))))) v12 v43)) (u (qAz g v5))))

set_option maxHeartbeats 1000000 in
private theorem qGr: g.F 5 7 11 → g.F 4 5 7 → False:= fun a0 a1=>
  let v0:=u (fun z=>qAV g z a0)
  let v1:=u (fun z=>qCA g v0 z a1)
  let v3:=u (fun z=>qva g z a1 v0)
  let v6:=u (fun z=>qCz g z v1)
  let v9:=u (fun z=>qzt g z v3)
  let v10:=u (qvy g (u (fun z=>qAA g v0 z a1)))
  let v11:=u (qCV g (u (qBr g v0 a1)))
  let v15:=u (fun z=>qGq g z a0 a1)
  let v16:=u (qCM g v15 v0)
  let v19:=u (fun z=>qGb g v15 z a0 a1 v6)
  let v20:=u (fun z=>qeC g v6 v16 z v11)
  let v26:=u (fun z=>qcV g (u (fun z=>qph g (u (qBk g v19 v9)) v6 z (u (fun z=>qpF g z v10 a1 a0)))) z v15 a0)
  let v27:=u (fun z=>qCE g z v26)
  let v28:=u (fun z=>qvE g z v26)
  let v29:=u (qlh g v6 v16 v27)
  let v35:=u (fun z=>qjr g (u (fun z=>qFO g z v1 v6)) z (u (fun z=>qlv g v29 (u (qCL g (u (qyp g v6 a0 v16 (u (fun z=>qzB g v15 z v0)))))) z (u (fun z=>qGm g z a0 a1)))))
  let v44:=u (fun z=>qlG g (u (fun z=>qyW g (u (qzp g (u (fun z=>qbE g (u (fun z=>qcs g z v6 v16 v27)) (u (fun z=>qcC g (u (fun z=>qte g v9 v19 z v11)) z (u (fun z=>qjC g z v10 v15 a0)) v35)) z (u (fun z=>qpV g z (u (fun z=>qsE g v20 (u (qAJ g v3)) z v35)) v10)))))) z v28)) z v10)
  qcW g v6 (u (fun z=>qsK g z (u (fun z=>qij g v20 z v44 v35)) v15 v0)) (u (qBM g v0 a1)) (u (fun z=>qor g z v44 v35 (u (fun z=>qP g (u (qeR g v20 a1 (u (fun z=>qoD g (u (fun z=>qtW g v28 z v0)) z (u (fun z=>qDc g z v10)))))) z (u (qkg g v11 v29))))))

private theorem qGs: g.T 4 6 8 → g.F 5 7 8 → g.F 3 5 7 → g.T 2 9 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v1:=u (fun z=>qCz g z (u (fun z=>qCA g a1 z a4)))
  qcW g v1 (u (fun z=>qsK g z a0 a2 a1)) (u (qBM g a1 a4)) (u (fun z=>qCg g z (u (qGa g a0 a3 v1 a4))))

set_option maxHeartbeats 1000000 in
private theorem qGt: g.T 7 8 10 → g.F 3 5 7 → g.F 9 10 11 → g.F 4 8 10 → g.T 9 14 15 → g.T 5 6 8 → g.T 2 9 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v0:=u (qBm g a3)
  let v5:=u (fun z=>qlG g a5 z v0)
  let v8:=u (fun z=>qot g a0 z (u (qCm g a4)))
  let v9:=u (fun z=>qnB g z a0 v0)
  let v11:=u (qCM g a1 v9)
  let v13:=u (fun z=>qCz g z (u (fun z=>qCA g v9 z a7)))
  let v15:=u (qvY g (u (fun z=>qzB g a1 z v9)))
  let v17:=u (fun z=>qGs g z v9 a1 a6 a7)
  let v18:=u (qAF g v17)
  let v19:=u (qij g (u (fun z=>qeC g v13 v11 z (u (fun z=>qAQ g z a2)))) v17 v5)
  let v27:=u (qlv g a4 (u (qCL g a2)) (u (qjr g a0 v19)))
  let v29:=u (fun z=>qgH g z (u (fun z=>qBt g z a2 (u (qBb g v0)))) v27)
  let v30:=u (fun z=>qpu g (u (fun z=>qcx g a0 z v19)) z v27)
  qsB g (u (fun z=>qcs g z v13 v11 (u (fun z=>qhE g z v17 v5 v8)))) (u (fun z=>qon g z (u (fun z=>qdU g z (u (fun z=>qvH g (u (fun z=>qdR g (u (fun z=>qvN g z (u (fun z=>qGj g z v17 v5 v9 a7)))) z v18)) z v30)) v15 v29)) v5 v8)) (u (fun z=>qfK g z (u (fun z=>qtW g (u (fun z=>qvK g z (u (fun z=>qbC g (u (fun z=>qph g a6 v13 z a3)) z v15 v29)) v30)) z v9)) (u (fun z=>qGr g z a7)))) (u (fun z=>qop g z a5 v18))

private theorem qGu: g.T 2 4 5 → g.T 4 7 8 → g.F 3 4 5 → g.F 7 8 10 → g.T 3 9 12 → g.T 11 12 13 → g.T 3 9 10 → g.F 9 10 12 → g.F 9 12 14 → g.T 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v2:=u (qAt g a0)
  let v3:=u (qAJ g a0)
  let v10:=u (qlv g a9 a7 (u (qaj g (u (qgO g a6 a2 v3)) (u (fun z=>qAU g z a3 (u (fun z=>qge g (u (fun z=>qCt g z (u (fun z=>qzV g z a6 a3)))) (u (fun z=>qut g z a2 v2)) z a8)))))))
  qDr g (u (fun z=>qtn g a1 z v2 (u (fun z=>qgH g z a5 v10)))) (u (fun z=>qaH g (u (qoI g a4 a2 v3)) z v10))

private theorem qGv: g.F 8 12 13 → g.F 3 6 9 → g.F 6 8 12 → g.F 5 11 12 → g.F 4 11 12 → g.F 2 6 9 → g.T 4 7 8 → g.F 2 3 6 → g.F 3 4 11 → g.T 5 7 8 → g.F 7 8 10 → g.T 2 9 10 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v2:=u (fun z=>qDr g z a0)
  let v4:=u (qAS g a2 a0)
  let v7:=u (fun z=>qlK g a12 z a5 v4)
  qiS g (u (fun z=>fork g l02 l23 l37 l01 l14 l47 (u (fun z=>qan g z a7 a1 v4)) (u (fun z=>qH g a11 z (u (fun z=>qsY g z v2 a8 a4)) a10)) z (u (fun z=>qCP g z a6)))) (u (fun z=>qfb g v7 (u (fun z=>qvH g z a2 a0)) z (u (fun z=>qDJ g a9 (u (fun z=>qCn g z a11 a10)) z v7)))) (u (fun z=>qtn g a6 v2 z a3))

private theorem qGw: g.F 10 12 13 → g.F 2 5 8 → g.F 2 6 9 → g.T 3 6 8 → g.T 4 7 8 → g.F 2 3 6 → g.F 3 4 11 → g.F 3 4 5 → g.T 5 7 8 → g.F 7 8 10 → g.T 3 9 12 → g.T 11 12 13 → g.F 9 10 12 → g.T 0 9 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16=>
  let v2:=u (qlv g a14 a12 a0)
  let v4:=u (fun z=>qcq g z a11 v2)
  let v9:=u (fun z=>qaH g z (u (fun z=>qGv g z (u (fun z=>qjd g z (u (fun z=>qCv g (u (fun z=>qmX g a12 z a0)) z a2)) a6 v4)) (u (fun z=>qm g a3 z a6 v4)) (u (fun z=>qgH g z a11 v2)) v4 a2 a4 a5 a6 a8 a9 a15 a16)) v2)
  let v11:=u (qDJ g a8 (u (fun z=>qCn g z a15 a9)) (u (fun z=>qoI g a10 a7 z v9)))
  qqD g (u (qkW g a13 a16 v11)) (u (fun z=>qAo g z a0 (u (qlK g a16 v11 a2)))) a1 v9

set_option maxHeartbeats 1000000 in
private theorem qGx: g.F 7 8 10 → g.T 2 9 12 → g.T 11 12 13 → g.T 3 9 10 → g.F 9 10 12 → g.F 9 12 14 → g.T 0 9 10 → g.T 4 9 10 → g.F 6 8 10 → g.F 4 8 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v2:=u (qmW g (u (fun z=>qBW g z a3)) a1)
  let v9:=u (fun z=>qFV g a0 z a13 (u (fun z=>qAM g z a13)))
  let v10:=u (fun z=>qfx g a7 a13 z a0)
  let v15:=u (qCz g v9)
  let v18:=u (fun z=>qCt g z (u (fun z=>qzV g z a3 a0)))
  let v20:=u (fun z=>qlS g a3 (u (qDs g v9)) z a0)
  let v22:=u (fun z=>qAs g z (u (qBn g (u (qBF g v9)))))
  let v26:=u (fun z=>qeU g z (u0 g) v22 a9)
  let v27:=u (qtg g a1 v22 a9)
  let v31:=u (fun z=>qGw g z (u (fun z=>qqI g (u (fun z=>qw g (u (fun z=>qCk g z a6 a0)) a12 z (u (fun z=>qBg g z v10)))) z (u (qAO g (u (fun z=>qGr g z a13)))))) v26 (u (fun z=>qkT g a11 v18 z a8)) v20 v18 (u (quZ g v9)) v15 v10 a0 v2 a2 a4 a6 a10 a11 a12)
  qlK g a12 (u (qDJ g v10 (u (fun z=>qCn g z a11 a0)) (u (fun z=>qgO g a3 v15 z (u (fun z=>qaj g z v27 v31)))))) v26 (u (fun z=>qod g z (u (fun z=>qBy g z (u (fun z=>qDc g z (u (qBm g a9)))))) (u (fun z=>qiI g (u (qpo g a11 (u (fun z=>qGu g z v20 v15 a0 v2 a2 a3 a4 a5 a10)) a13)) z v31)) (u (qAg g v27))))

private theorem qGy: g.F 1 2 6 → g.F 5 7 8 → g.F 6 8 10 → g.T 2 9 10 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  qGa g (u (fun z=>qrH g a3 (u (qvN g a0)) z a2)) a3 (u (fun z=>qCz g z (u (fun z=>qCA g a1 z a5)))) a5 (u (qCg g (u (qlK g a4 a0 (u (qBd g (u (fun z=>qdu g (u (fun z=>qtT g z (u (fun z=>qva g z a5 a1)))) z (u (fun z=>qGr g z a5)))) a1))))))

private theorem qGz: g.T 6 8 11 → g.F 1 3 5 → g.F 5 7 8 → g.F 6 8 10 → g.T 5 6 8 → g.T 2 9 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qvk g (u (fun z=>qGj g z (u (fun z=>qGa g z a5 (u (fun z=>qCz g z (u (fun z=>qCA g a2 z a6)))) a6 a0)) a3 a2 a6)) a1 (u (fun z=>qaF g z a4 a0))

private theorem qGA: g.F 2 4 8 → g.T 3 4 6 → g.T 1 3 7 → g.T 4 6 8 → g.T 3 4 7 → g.F 1 3 5 → g.T 2 4 5 → g.T 7 8 10 → g.F 7 11 12 → g.T 2 9 12 → g.F 9 10 12 → g.T 0 9 10 → g.F 4 8 10 → g.T 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v1:=u (qtg g a9 a0 a12)
  let v8:=u (qgl g (u (fun z=>qmF g (u (fun z=>qhG g a11 z a0 a12)) a6 z a5)) a2)
  qsF g (u (fun z=>qmL g a3 z (u (qkt g a4 v8)) a8)) (u (fun z=>qBU g (u (fun z=>qip g a1 z v8 a8)) z (u (fun z=>qtV g z a3)))) (u (fun z=>qpu g (u (fun z=>qcx g a7 z v1)) z (u (qlv g a13 a10 (u (qjr g a7 v1))))))

set_option maxHeartbeats 1000000 in
private theorem qGB: g.F 9 10 11 → g.F 4 8 10 → g.T 9 14 15 → g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v0:=u (qBm g a1)
  let v1:=u (fun z=>qlG g a3 z v0)
  let v4:=u (qBk g a4 a5)
  let v5:=u (fun z=>qGr g z a6)
  let v8:=u (fun z=>qzC g z a0)
  let v9:=u (fun z=>qAQ g z a0)
  let v10:=u (qCL g a0)
  let v12:=u (fun z=>qBt g z a0 (u (qBb g v0)))
  let v13:=u (fun z=>qte g a5 a4 z v9)
  let v14:=u (fun z=>qkq g v5 z v12)
  let v15:=u (fun z=>qGx g z v13 v12 (u (fun z=>qvn g z a0)) v10 v9 v8 (u (fun z=>qzk g z a0)) v1 a1 a2 v4 a5 a6)
  let v16:=u (fun z=>qnB g z v15 v0)
  let v22:=u (qBM g v16 a6)
  let v23:=u (fun z=>qva g z a6 v16)
  let v25:=u (fun z=>qkU g z (u (fun z=>qGt g v15 z a0 a1 a2 a3 v4 a6)) v5)
  let v26:=u (fun z=>qCz g z (u (fun z=>qCA g v16 z a6)))
  let v29:=u (fun z=>qBS g (u (fun z=>qnS g z v15 v0)) z v26)
  let v31:=u (fun z=>qGy g z v16 v1 v4 a5 a6)
  let v32:=u (fun z=>qGz g z v25 v16 v1 a3 v4 a6)
  let v33:=u (fun z=>qAF g z v32)
  let v34:=u (fun z=>qBv g z v32)
  let v35:=u (fun z=>qCg g z v32)
  let v36:=u (fun z=>qtV g z v33)
  let v38:=u (fun z=>qtu g v31 v34 z (u (fun z=>qhs g z v15 v0)))
  let v39:=u (fun z=>qcW g v26 z v22 v35)
  let v48:=u (qgl g (u (fun z=>qmF g (u (fun z=>qeP g z v36 v22 v35)) v23 z v25)) v38)
  qpu g (u (fun z=>qtG g v15 z (u (qeR g (u (qfd g (u (fun z=>qvB g z (u (fun z=>qmp g z v15 v0)))) v13)) a6 (u (fun z=>qoD g (u (fun z=>qam g v31 v34 z v16)) z (u (fun z=>qDc g z v0)))))))) (u (qsF g (u (fun z=>qmL g v33 z (u (qkt g v29 v48)) v14)) (u (fun z=>qBU g (u (fun z=>qip g v39 z v48 v14)) z v36)))) (u (qlv g a2 v10 (u (qjr g v15 (u (qit g v13 (u (fun z=>qqI g (u (fun z=>qtT g z v23)) z (u (qAO g v5)))) (u (fun z=>qrY g (u (qAX g v25 (u (fun z=>qGA g z v39 v38 v33 v29 v25 v23 v15 v14 v13 v10 v8 a1 a2)))) z v0))))))))

private theorem qGC: g.T 4 6 8 → g.F 4 6 10 → g.F 6 9 14 → g.T 2 9 12 → g.T 3 4 7 → g.T 1 2 6 → g.F 3 7 8 → g.F 5 7 8 → g.T 7 8 10 → g.F 4 6 9 → g.F 6 7 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  let v2:=u (fun z=>qCz g z (u (fun z=>qCA g a7 z a13)))
  let v3:=u (fun z=>qcW g v2 z a9 a2)
  let v4:=u (fun z=>qGr g z a13)
  let v5:=u (fun z=>qAA g a7 z a13)
  let v9:=u (fun z=>qkq g v4 z (u (qAz g v5)))
  let v11:=u (fun z=>qtV g z a0)
  let v12:=u (qGa g a0 a12 v2 a13)
  let v22:=u (fun z=>qbT g (u (qgN g a3 v11 a1)) z (u (qoi g v3 (u (qAH g v11)))) (u (fun z=>qty g v4 z (u (qvF g v5 a11)))))
  let v24:=u (qgl g (u (fun z=>qmF g (u (fun z=>qeP g z v11 a9 a2)) (u (fun z=>qva g z a13 a7)) z (u (fun z=>qkU g z (u (fun z=>qsK g v3 a0 z a7)) v4)))) (u (fun z=>qtu g a5 (u (fun z=>qBv g z v12)) z a6)))
  qsF g (u (fun z=>qmL g a0 z (u (qkt g a4 v24)) v9)) (u (fun z=>qBU g (u (fun z=>qip g v3 z v24 v9)) z v11)) (u (fun z=>qpu g (u (fun z=>qtG g a8 z (u (fun z=>qCi g z v22 a10)))) z (u (qlv g a11 (u (fun z=>qBG g v12 z (u0 g))) v22))))

set_option maxHeartbeats 1000000 in
private theorem qGD: g.F 6 9 14 → g.T 4 9 12 → g.F 3 4 9 → g.T 2 9 12 → g.T 3 4 7 → g.T 3 4 8 → g.T 4 9 10 → g.T 1 2 6 → g.F 3 7 8 → g.F 5 7 8 → g.T 7 8 10 → g.F 5 6 9 → g.F 4 6 9 → g.T 6 10 11 → g.F 6 7 10 → g.F 6 8 10 → g.T 9 14 15 → g.T 5 6 8 → g.T 2 9 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19=>
  let v0:=u (fun z=>qGr g z a19)
  let v3:=u (qAz g (u (fun z=>qAA g a9 z a19)))
  let v6:=u (fun z=>qCz g z (u (fun z=>qCA g a9 z a19)))
  let v8:=u (fun z=>qot g a10 z (u (qCm g a16)))
  let v11:=u (fun z=>qGC g z (u (fun z=>qpk g (u (fun z=>qcW g v6 z a12 a0)) z a13)) a0 a3 a4 a7 a8 a9 a10 a12 a14 a16 a18 a19)
  let v12:=u (qAF g v11)
  let v13:=u (qij g a1 v11 a15)
  let v25:=u (qvY g (u (fun z=>qey g z (u (fun z=>qaF g z a17 v12)) a11 a0)))
  let v26:=u (qlv g a16 (u (fun z=>qsc g a6 z (u (qAa g (u (fun z=>qGj g z v11 a15 a9 a19)))) (u (fun z=>qfn g (u (fun z=>qBX g z v0)) z v3)))) (u (qjr g a10 v13)))
  let v27:=u (fun z=>qgH g z v3 v26)
  let v28:=u (fun z=>qpu g (u (fun z=>qcx g a10 z v13)) z v26)
  qsB g (u (fun z=>qcs g z v6 a2 (u (fun z=>qhE g z v11 a15 v8)))) (u (fun z=>qon g z (u (fun z=>qdU g z (u (fun z=>qvH g (u (fun z=>qdR g a7 z v12)) z v28)) v25 v27)) a15 v8)) (u (fun z=>qfK g z (u (fun z=>qtW g (u (fun z=>qvK g z (u (fun z=>qbC g a5 z v25 v27)) v28)) z a9)) v0)) (u (fun z=>qop g z a17 v12))

set_option maxHeartbeats 1000000 in
private theorem qGE: g.T 7 8 10 → g.F 4 8 10 → g.T 9 14 15 → g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qGB g z a1 a2 a3 a4 a5 a6)
  let v2:=u (fun z=>qcl g z (u0 g) v1)
  let v5:=u (qBm g a1)
  let v8:=u (fun z=>qlG g a3 z v5)
  let v10:=u (qBk g a4 a5)
  let v11:=u (fun z=>qGr g z a6)
  let v13:=u (fun z=>qot g a0 z (u (qCm g a2)))
  let v14:=u (fun z=>qnB g z a0 v5)
  let v21:=u (fun z=>qGy g z v14 v8 v10 a5 a6)
  let v22:=u (fun z=>qvB g z (u (fun z=>qmp g z a0 v5)))
  let v23:=u (fun z=>qCz g z (u (fun z=>qCA g v14 z a6)))
  let v24:=u (qAz g (u (fun z=>qAA g v14 z a6)))
  let v26:=u (qeF g v22 v10)
  let v27:=u (fun z=>qph g v10 v23 z a1)
  let v28:=u (fun z=>qBS g (u (fun z=>qnS g z a0 v5)) z v23)
  let v30:=u (fun z=>qte g a5 a4 z (u (qCV g (u (qBr g v14 a6)))))
  let v31:=u (fun z=>qZ g z v26 v1)
  let v33:=u (fun z=>qGD g z (u (qfd g v22 v30)) v31 v30 v28 v27 v26 v21 (u (fun z=>qhs g z a0 v5)) v14 a0 v2 (u (fun z=>qU g z (u0 g) v1)) (u (fun z=>qCu g z v1)) (u (fun z=>qBy g z (u (fun z=>qDc g z v5)))) v8 a2 a3 v10 a6)
  let v34:=u (qCg g v33)
  let v35:=u (fun z=>qFU g z v33 v2 v34 a3 v10 v22 v28 a5 a6 v14 v23)
  let v36:=u (fun z=>qGa g z v10 v23 a6 v34)
  let v49:=u (qvY g (u (fun z=>qzB g (u (fun z=>qkU g (u (fun z=>qGz g v34 z v14 v8 a3 v10 a6)) z v11)) z v14)))
  let v50:=u (qlv g a2 (u (fun z=>qsc g v26 z (u (qAa g (u (fun z=>qGj g z v36 v8 v14 a6)))) (u (fun z=>qfn g (u (fun z=>qBX g z v11)) z v24)))) (u (qjr g a0 v35)))
  let v51:=u (fun z=>qgH g z v24 v50)
  let v52:=u (fun z=>qpu g (u (fun z=>qcx g a0 z v35)) z v50)
  qsB g (u (fun z=>qcs g z v23 v31 (u (fun z=>qhE g z v36 v8 v13)))) (u (fun z=>qon g z (u (fun z=>qdU g z (u (fun z=>qvH g (u (fun z=>qdR g v21 z v34)) z v52)) v49 v51)) v8 v13)) (u (fun z=>qfK g z (u (fun z=>qtW g (u (fun z=>qvK g z (u (fun z=>qbC g v27 z v49 v51)) v52)) z v14)) v11)) (u (fun z=>qop g z a3 v34))

private theorem qGF: g.F 9 10 12 → g.F 10 12 13 → g.T 4 9 10 → g.T 2 9 12 → g.T 3 9 10 → g.F 9 12 14 → g.T 11 12 13 → g.F 7 8 10 → g.F 6 8 10 → g.F 4 8 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13=>
  qGx g a7 a3 a6 a4 a0 a5 (u (fun z=>qAm g z a0 a1)) a2 a8 a9 a10 a11 a12 a13

set_option maxHeartbeats 1000000 in
private theorem qGG: g.F 4 8 10 → g.T 9 14 15 → g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (qBk g a3 a4)
  let v4:=u (fun z=>qAM g z a5)
  let v5:=u (qBm g a0)
  let v7:=u (fun z=>qlG g a2 z v5)
  let v9:=u (fun z=>qGB g z a0 a1 a2 a3 a4 a5)
  let v10:=u (fun z=>qU g z (u0 g) v9)
  let v12:=u (fun z=>qdh g z (u (qDM g)) v9)
  let v13:=u (fun z=>qGE g z a0 a1 a2 a3 a4 a5)
  let v14:=u (fun z=>qFV g v13 z a5 v4)
  let v16:=u (qCz g v14)
  let v19:=u (fun z=>qCA g z v16 a5)
  let v20:=u (qck g v16 v4 (u (fun z=>qcl g z (u0 g) v9)))
  let v22:=u (fun z=>qAC g z (u (qCs g (u (qyT g v14)))))
  let v29:=u (qAz g (u (qzx g v20)))
  let v30:=u (qCV g (u (qCw g (u (qaJ g v16 a5 v12)))))
  let v32:=u (qkx g (u (fun z=>qzd g z (u (fun z=>qAN g z v19)) v12)) v3)
  let v47:=u (qrR g v19 (u (qvd g (u0 g) (u (fun z=>qGF g z (u (qiI g (u (qpo g v3 (u (fun z=>qAt g z (u (qfH g v32 v9 v16)))) a5)) (u (fun z=>qod g v20 (u (fun z=>qBy g z (u (fun z=>qDc g z v5)))) z (u (qAg g (u (fun z=>qwC g z v10 v30 v13)))))))) (u (qeF g (u (fun z=>qln g v22 z (u (fun z=>qdw g v22 z v10)))) v3)) (u (fun z=>qte g a4 a3 z v30)) v32 v30 v29 v13 v7 a0 a1 v3 a4 a5)))))
  qm g (u (fun z=>qkT g v3 (u (fun z=>qCt g z (u (fun z=>qzV g z v32 v13)))) z v7)) (u (fun z=>qAS g z v47 v20)) (u (quZ g v14)) (u (fun z=>qcq g z v29 (u (qlB g (u (fun z=>qBf g z v20 v13)) (u (qCm g a1)) v47))))

private theorem qGH: g.T 9 10 12 → g.T 5 7 8 → g.F 3 4 11 → g.F 3 4 5 → g.F 7 8 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 4 5 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v4:=u (fun z=>qCL g z a0)
  let v8:=u (qrR g a1 (u (qvd g (u0 g) a0)))
  let v9:=u (qck g a3 a7 (u (fun z=>qcl g z (u0 g) v4)))
  let v12:=u (qzx g v9)
  qkT g a6 (u (fun z=>qCt g z (u (fun z=>qzV g z (u (qkx g (u (fun z=>qzd g z (u (fun z=>qAN g z a1)) (u (fun z=>qdh g z (u (qDM g)) v4)))) a6)) a4)))) (u (fun z=>qm g z (u (fun z=>qAS g z v8 v9)) a2 (u (fun z=>qcq g z (u (qAz g v12)) (u (qry g v12 a5 v8)))))) (u (fun z=>qvj g z a4))

private theorem qGI: g.T 3 9 10 → g.T 8 9 14 → g.T 11 12 13 → g.F 2 5 8 → g.T 2 9 12 → g.F 10 12 13 → g.F 9 10 12 → g.T 5 7 8 → g.F 3 4 11 → g.F 3 4 5 → g.T 4 7 8 → g.F 7 8 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
  let v4:=u (fun z=>qAm g z a6 a5)
  let v9:=u (qwa g a11)
  let v16:=u (qmW g (u (fun z=>qBW g z a0)) a4)
  let v17:=u (fun z=>qCt g z (u (fun z=>qzV g z a0 a11)))
  let v20:=u (fun z=>qGw g a5 a3 z (u (fun z=>qkT g a13 v17 z (u (fun z=>qvj g z a11)))) a10 v17 a8 a9 a7 a11 v16 a2 a6 v4 a12 a13 a14)
  qfJ g (u (fun z=>qw g (u (fun z=>qCk g z v4 a11)) a14 z (u (fun z=>qBg g z a7)))) (u (fun z=>qpt g (u (qsi g v4 a14 (u (fun z=>qBV g z (u (fun z=>qgx g v20 (u0 g) z a11)))))) (u (fun z=>qCi g z a5 (u (fun z=>qBy g z (u (fun z=>qDc g z v9)))))) z (u (fun z=>qgH g z a2 (u (qlv g a12 a6 a5)))))) (u (fun z=>qzu g (u (qcy g v20 (u (fun z=>qGu g z a10 a9 a11 v16 a2 a0 a6 (u (fun z=>qCy g z (u (qDF g a5)))) a12)) (u (fun z=>qmo g z (u (qrk g v20 (u0 g) a3)) v9)))) z a1))

private theorem qGJ: g.F 3 9 10 → g.F 10 12 14 → g.F 9 10 12 → g.F 1 5 7 → False:= fun a0 a1 a2 a3=>
  qzd g (u (fun z=>qqe g z a0 a2 a1)) a3 (u (fun z=>qdh g z (u (qDM g)) (u (qvn g a0))))

set_option maxHeartbeats 1000000 in
private theorem qGK: g.T 11 12 13 → g.T 2 9 12 → g.F 10 12 13 → g.T 4 7 8 → g.F 7 8 10 → g.T 9 14 15 → g.T 2 9 10 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v1:=u (fun z=>qAM g z a8)
  let v2:=u (fun z=>qFV g a4 z a8 v1)
  let v3:=u (qCz g v2)
  let v4:=u (fun z=>qCA g z v3 a8)
  let v6:=u (quZ g v2)
  let v7:=u (fun z=>qGH g z v4 v6 v3 a4 a5 a6 v1)
  let v8:=u (qDF g a2)
  let v9:=u (fun z=>qGJ g z v8 v7 (u (fun z=>qAN g z v4)))
  let v11:=u (fun z=>qCt g z (u (fun z=>qzV g z v9 a4)))
  let v13:=u (qmW g (u (fun z=>qBW g z v9)) a1)
  let v14:=u (fun z=>qGr g z a8)
  let v17:=u (fun z=>qAm g z v7 a2)
  let v20:=u (fun z=>qqI g (u (fun z=>qw g (u (fun z=>qCk g z v17 a4)) a7 z (u (fun z=>qBg g z v4)))) z (u (qAO g v14)))
  let v21:=u (qlv g a5 v7 a2)
  let v23:=u (qwa g a4)
  let v27:=u (fun z=>qGI g v9 z a0 v20 a1 a2 v7 v4 v6 v3 a3 a4 a5 a6 a7)
  let v30:=u (fun z=>qGw g a2 v20 z (u (fun z=>qzf g z v27 v11)) a3 v11 v6 v3 v4 a4 v13 a0 v7 v17 a5 a6 a7)
  qDr g (u (fun z=>qsY g (u (qAi g v27 (u (fun z=>qAf g z (u (fun z=>qeK g z (u (qmz g v30 (u0 g) (u (fun z=>qGu g z a3 v3 a4 v13 a0 v9 v7 (u (fun z=>qCy g z v8)) a5)))) (u (fun z=>qkA g v14 z (u (fun z=>qDc g z v23)))))) a8)))) z v6 (u (fun z=>qcq g z a0 v21)))) (u (fun z=>qaH g (u (qoI g v13 v3 (u (fun z=>qmo g z (u (qrk g v30 (u0 g) v20)) v23)))) z v21))

private theorem qGL: g.F 10 12 13 → g.T 4 7 8 → g.F 7 8 10 → g.T 9 14 15 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qAM g z a6)
  let v2:=u (qBk g a4 a5)
  let v3:=u (fun z=>qFV g a2 z a6 v1)
  let v4:=u (qCz g v3)
  let v6:=u (fun z=>qCA g z v4 a6)
  let v12:=u (qDF g a0)
  let v18:=u (fun z=>qGK g z (u (fun z=>qte g a5 a4 z (u (fun z=>qCy g z v12)))) a0 a1 a2 a3 v2 a5 a6)
  qbn g (u (fun z=>qAt g z (u (qX g (u (fun z=>qkT g v2 (u (fun z=>qCt g z (u (fun z=>qzV g z (u (fun z=>qGJ g z v12 (u (fun z=>qGH g z v6 (u (quZ g v3)) v4 a2 a3 v2 v1)) (u (fun z=>qAN g z v6)))) a2)))) z (u (fun z=>qvj g z a2)))) (u (fun z=>qzS g z v18)) v4)))) v1 (u (fun z=>qcl g z (u0 g) (u (fun z=>qBt g v18 z (u (qBb g (u (qwa g a2)))))))) (u (fun z=>qzx g z (u (fun z=>qAz g z v18))))

private theorem qGM: g.F 11 12 13 → g.T 3 6 8 → g.F 3 4 5 → g.F 10 11 12 → g.F 4 5 6 → False:= fun a0 a1 a2 a3 a4=>
  qbn g (u (fun z=>qAt g z (u (qX g a1 (u (fun z=>qzS g z a0)) a2)))) a4 (u (fun z=>qcl g z (u0 g) (u (fun z=>qBt g a0 z a3)))) (u (fun z=>qzx g z (u (fun z=>qAz g z a0))))

set_option maxHeartbeats 1000000 in
private theorem qGN: g.F 9 10 11 → g.F 8 10 12 → g.T 10 12 13 → g.F 7 8 10 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v3:=u (qAU g a1 a3)
  let v6:=u (qCz g (u (fun z=>qFV g a3 z a6 (u (fun z=>qAM g z a6)))))
  let v9:=u (fun z=>qGr g z a6)
  let v10:=u (qwa g a3)
  let v12:=u (fun z=>qkA g v9 z (u (fun z=>qDc g z v10)))
  let v17:=u (fun z=>qAQ g z a0)
  let v22:=u (fun z=>qge g (u (fun z=>qCt g z (u (fun z=>quz g z a3 a1)))) z v3 v17)
  let v23:=u (fun z=>qw g (u (fun z=>qCk g z (u (fun z=>qzC g z a0)) a3)) a5 z (u (fun z=>qBg g z (u (fun z=>qCA g z v6 a6)))))
  let v24:=u (qoO g v22 (u0 g) v6)
  let v35:=u (qiJ g (u (qqQ g v22 v6 (u (fun z=>qmo g z (u (fun z=>qit g (u (fun z=>qte g a5 a4 z v17)) (u (fun z=>qqI g v23 z (u (qAO g v9)))) z a1)) v10)))) (u (fun z=>qDq g z v17)))
  qrQ g (u (qrF g (u (fun z=>qvR g z v3 v35)) a5 (u (fun z=>qBV g z (u (fun z=>qgx g (u (fun z=>qlK g a5 (u (fun z=>qmH g z (u (fun z=>qCn g z (u (qBk g a4 a5)) a3)) (u (fun z=>qeK g z v24 v12)) a6)) z (u (fun z=>qhP g v3 z v17)))) (u0 g) z a3)))))) (u (fun z=>qAP g z v35)) (u (fun z=>qr g v23 z v12)) (u (fun z=>qgt g v24 z a2))

private theorem qGO: g.F 7 8 10 → g.T 4 8 10 → g.T 9 14 15 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (fun z=>qeu g z a1 a0)
  let v8:=u (fun z=>qGL g z v3 a0 a2 a3 a4 a5)
  let v9:=u (fun z=>qeZ g a1 z v8)
  let v11:=u (fun z=>qGN g z v9 v8 a0 a3 a4 a5)
  qCw g (u (qaJ g (u (qCz g (u (fun z=>qFV g a0 z a5 (u (fun z=>qAM g z a5)))))) a5 (u (fun z=>qdh g z (u (qDM g)) v11)))) (u (fun z=>qCV g z (u (qkZ g (u (fun z=>qtV g z (u (fun z=>qCW g z v3)))) (u (fun z=>qU g z (u0 g) v11)) (u (qAU g v9 a0))))))

private theorem qGP: g.T 5 10 11 → g.T 3 7 8 → g.F 6 9 12 → g.F 5 10 12 → g.T 4 5 10 → g.T 1 2 5 → g.F 3 4 11 → g.F 8 10 11 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v0:=u (qDb g a7)
  let v3:=u (fun z=>qBP g z a7 (u (fun z=>qDq g z (u (fun z=>qAQ g z v0)))))
  let v18:=u (qmu g (u (qcE g a8 (u (fun z=>qCr g z (u (qCv g v3 a2)))) (u (fun z=>qBA g z (u (fun z=>qvy g z a7)) (u (qBV g (u (fun z=>qrF g (u (fun z=>qvR g z a2 v3)) a8 z (u (fun z=>qrQ g z (u (fun z=>qAP g z v3)) (u (fun z=>qr g a5 z a0)) a3)))))))))) a2 v3)
  qsY g a1 (u (fun z=>qDr g z (u (fun z=>qN g z v18 a7 (u (qhU g a4 a0)))))) a6 (u (fun z=>qcq g z (u (fun z=>qBt g z v0 (u (qsO g a4 a0)))) v18))

private theorem qGQ: g.F 5 10 11 → g.F 9 13 15 → g.T 5 7 9 → g.F 2 4 5 → g.F 4 5 6 → False:= fun a0 a1 a2 a3 a4=>
  qzo g (u (fun z=>qyS g z a0 a2)) a1 (u (qgj g a3 a4 (u (fun z=>qDt g z a0))))

private theorem qGR: g.T 5 10 11 → g.F 6 9 12 → g.F 5 10 12 → g.T 4 5 10 → g.T 1 2 5 → g.F 3 4 11 → g.F 8 10 11 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qAi g (u (fun z=>qvy g z a6)) (u (fun z=>qAf g z (u (fun z=>qeK g z a3 a0)) a8)) (u (fun z=>qGP g a0 z a1 a2 a3 a4 a5 a6 a7))

private theorem qGS: g.F 5 10 11 → g.F 2 4 5 → g.T 7 9 12 → g.T 4 10 11 → g.F 6 9 14 → g.T 2 6 7 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v6:=u (qkV g (u (fun z=>qlK g a6 (u (fun z=>qkc g z a5 (u (fun z=>qCX g z (u (qkA g (u (fun z=>qGr g z a7)) a0)))))) z a4)) a1 a7)
  qCN g (u (fun z=>qGQ g a0 z v6 a1 (u (fun z=>qAM g z a7)))) (u (cup g l4a lab lbc lcf a3 (u (fork g l57 l79 l9c l5a lab lbc v6 a2 a0))))

private theorem qGT: g.T 6 9 12 → g.T 3 6 9 → g.T 2 6 9 → g.T 11 12 13 → g.F 2 5 10 → g.T 4 5 10 → g.F 9 10 12 → g.F 3 4 11 → g.T 9 14 15 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qlv g a8 a6 (u (qgt g a5 (u (fork g l26 l69 l9c l25 l5a lac a2 a0 a4)))) (u (qcq g (u (qjd g a1 a0 a7)) a3))

set_option maxHeartbeats 1000000 in
private theorem qGU: g.F 3 4 5 → g.T 7 8 10 → g.T 9 14 15 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qCA g z a0 a4)
  let v2:=u (qnB g v0 a1)
  let v3:=u (fun z=>qFZ g v0 z a4)
  let v5:=u (qDb g v2)
  let v6:=u (fun z=>qvy g z v2)
  let v8:=u (quZ g v3)
  let v10:=u (qCL g v5)
  let v12:=u (fun z=>qAD g z v6)
  let v13:=u (fun z=>qzx g z v6)
  let v17:=u (fun z=>qw g (u (fun z=>qzH g z v6)) a3 z (u (fun z=>qBg g z v0)))
  let v18:=u (fun z=>qCt g z (u (fun z=>quI g z v6)))
  let v22:=u (fork g l36 l68 l8a l34 l45 l5a (u (fun z=>qzf g z v6 v18)) (u (fun z=>qBO g z v2)) a0)
  let v24:=u (fun z=>qGS g z (u (fun z=>quh g z v22)) (u (fun z=>qAP g z (u (fun z=>qBP g z v2 (u (fun z=>qDq g z (u (fun z=>qAQ g z v5)))))))) (u (qAZ g (u (qAB g v3)))) v13 v12 a3 a4)
  let v26:=u (fun z=>qeK g z v22 v24)
  let v31:=u (fun z=>qBt g z v5 (u (qsO g v22 v24)))
  let v32:=u (fun z=>qlK g a3 (u (fun z=>qmH g z v12 v26 a4)) z v13)
  let v38:=u (qlv g a2 v10 (u (qgt g v22 (u (fun z=>qGR g v24 (u (fun z=>qGT g z (u (qjv g v18 v32)) v32 v31 (u (fun z=>qr g v17 z v24)) v22 v10 v8 a2)) z v22 v17 v8 v2 a3 a4)))))
  qsY g (u (qAi g v6 (u (fun z=>qAf g z v26 a4)))) (u (fun z=>qDr g z (u (fun z=>qN g z v38 v2 (u (qhU g v22 v24)))))) v8 (u (fun z=>qcq g z v31 v38))

private theorem qGV: g.F 4 6 8 → g.T 4 9 12 → g.F 6 8 10 → g.F 5 7 8 → g.T 4 8 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  qAa g (u (fun z=>qGj g z a0 a2 a3 a5)) (u (fun z=>qaM g a4 (u (qij g a1 a0 a2)) z (u (fun z=>qfn g (u (fun z=>qBX g z (u (fun z=>qGr g z a5)))) z (u (qAz g (u (fun z=>qAA g a3 z a5))))))))

private theorem qGW: g.T 9 14 15 → g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v1:=u (fun z=>qGG g z a0 a1 a2 a3 a4)
  let v2:=u (fun z=>qGO g z v1 a0 a2 a3 a4)
  let v3:=u (fun z=>qGU g z v2 a0 a3 a4)
  let v4:=u (fun z=>qCz g z v3)
  let v5:=u (fun z=>qFy g z v3 v4)
  let v9:=u (qvy g (u (fun z=>qAA g v5 z a4)))
  let v17:=u (fun z=>qGV g z (u (qfd g (u (fun z=>qvB g z (u (fun z=>qmp g z v2 v9)))) (u (fun z=>qte g a3 a2 z (u (qCV g (u (qBr g v5 a4)))))))) (u (fun z=>qlG g a1 z v9)) v5 v1 a4)
  qcW g v4 (u (fun z=>qjU g z (u (fun z=>qpb g z v1 v9)) v17)) (u (qBM g v5 a4)) (u (fun z=>qCg g z (u (qGa g v17 (u (qBk g a2 a3)) v4 a4))))

private theorem qGX: g.T 3 4 5 → g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qGW g z a1 a2 a3 a4)
  let v2:=u (qvy g (u (fun z=>qzK g z v0)))
  let v5:=u (qBk g a2 a3)
  let v8:=u (fun z=>qCz g z a0)
  let v9:=u (fun z=>qFy g z a0 v8)
  let v10:=u (fun z=>qFV g z v8 a4 (u (fun z=>qAM g z a4)))
  let v20:=u (qCg g (u (qqC g (u (qCr g (u (fun z=>qGy g z v9 (u (fun z=>qlG g a1 z v2)) v5 a3 a4)))) (u (fun z=>qlV g a3 a2 z v0)))))
  qCG g (u (fun z=>qGa g z v5 v8 a4 v20)) (u (fun z=>qwm g v20 z (u (qfd g (u (fun z=>qvB g z (u (fun z=>qmp g z v10 v2)))) (u (fun z=>qte g a3 a2 z (u (qCV g (u (qBr g v9 a4)))))))) v10 (u (fun z=>qGr g z a4)) a1 v8 v5 v0)) v8

private theorem qGY: g.T 1 2 6 → g.T 4 5 11 → g.T 8 10 14 → g.T 2 6 7 → g.T 5 7 8 → g.T 2 9 10 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qDp g (u (qpI g a5 (u (fun z=>qAt g z a1)) (u (fun z=>qDJ g a4 a3 z a0)))) (u (qir g (u (fun z=>qmH g a0 a3 z a6)) a1)) a2

private theorem qGZ: g.T 1 4 5 → g.T 4 5 11 → g.T 8 10 14 → g.T 2 9 10 → g.T 5 8 11 → False:= fun a0 a1 a2 a3 a4=>
  qDp g (u (qpI g a3 (u (fun z=>qAt g z a1)) (u (fun z=>qcz g a0 z a4)))) (u (qir g a0 a1)) a2

private theorem qHa: g.F 2 5 11 → g.F 1 2 6 → g.T 6 10 12 → g.F 10 12 13 → g.F 5 11 12 → g.T 2 9 10 → g.F 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qkW g (u (fun z=>qAm g z (u (fun z=>fork g l29 l9a lac l25 l5b lbc a5 z a0 a4)) a3)) a6 a1 (u (fun z=>fork g l26 l6a lac l25 l5b lbc z a2 a0 a4))

private theorem qHb: g.F 1 2 5 → g.F 7 8 10 → g.F 2 5 7 → g.F 0 1 2 → False:= fun a0 a1 a2 a3=>
  qzC g (u (fun z=>qCk g (u (fun z=>qw g z a3 a0 a2)) z a1)) (u (qcl g (u (qqt g a3 a0 (u (fun z=>qzF g z a2)))) (u0 g)))

private theorem qHc: g.T 7 8 12 → g.T 10 14 15 → g.T 3 7 8 → g.T 8 10 14 → g.F 3 4 11 → g.T 5 7 8 → g.T 11 12 13 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qcq g (u (qsY g a2 a0 a4)) a6 (u (qlB g a3 a1 (u (qrR g a5 a0))))

set_option maxHeartbeats 1000000 in
private theorem qHd: g.T 3 9 10 → g.T 7 10 12 → g.T 6 9 14 → g.F 7 8 10 → g.F 3 4 5 → g.F 6 7 10 → g.F 6 8 10 → g.T 11 12 13 → g.T 2 9 10 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (fun z=>qBf g z a2 a3)
  let v4:=u (qAO g (u (fun z=>qGr g z a10)))
  let v5:=u (fun z=>qCA g z a4 a10)
  let v7:=u (fun z=>qHb g z a3 (u (fun z=>qBg g z v5)) a9)
  let v16:=u (qX g (u (fun z=>qkT g a8 (u (fun z=>qCt g z (u (fun z=>qzV g z a0 a3)))) z a6)) (u (qCg g a2)) a4)
  let v17:=u (fun z=>qAt g z v16)
  let v19:=u (qpo g a8 v17 a10)
  let v20:=u (qiI g v19 a1)
  let v21:=u (fun z=>qAo g z v20 a2)
  let v22:=u (fun z=>qGY g z v16 v1 (u (fun z=>qCn g z a8 a3)) v5 a8 a10)
  let v27:=u (qfJ g v7 (u (fun z=>qHa g z v22 v21 v20 (u (fun z=>qfD g v16 z a7)) a8 a9)))
  let v34:=u (fun z=>qHc g z (u (qov g (u (qiW g v17 (u (fun z=>qAM g z a10)) (u (fun z=>qyZ g v27 z a2)))) a5 (u (fun z=>qze g z v19 v27)))) (u (fun z=>qH g a8 (u (fun z=>qAf g z (u (fun z=>qGZ g z v16 v1 a8 v4)) a10)) z a3)) v1 (u (quZ g (u (fun z=>qFZ g v5 z a10)))) v5 a7)
  qkW g (u (fun z=>qAm g z (u (fun z=>qvd g (u0 g) z v34)) v20)) a9 v22 (u (fun z=>qqD g z v21 (u (fun z=>qqI g v7 z v4)) (u (fun z=>qfh g (u (fun z=>qgO g a0 a4 z (u (fun z=>qDp g z v27 v1)))) z (u (qDr g v34))))))

private theorem qHe: g.F 3 9 10 → g.F 1 5 7 → g.T 2 9 10 → False:= fun a0 a1 a2=>
  qzd g (u (fun z=>qkx g z a2 a0)) a1 (u (fun z=>qdh g z (u (qDM g)) (u (qvn g a0))))

private theorem qHf: g.T 6 9 14 → g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qzK g z (u (fun z=>qGW g z a1 a2 a3 a4)))
  let v3:=u (qvy g v2)
  let v4:=u (fun z=>qlG g a1 z v3)
  let v5:=u (qBk g a2 a3)
  let v6:=u (fun z=>qGX g z a1 a2 a3 a4)
  let v7:=u (fun z=>qCA g z v6 a4)
  let v8:=u (fun z=>qnB g v7 z v3)
  let v10:=u (fun z=>qHe g z (u (fun z=>qAN g z v7)) v5)
  let v15:=u (fun z=>qBy g z (u (fun z=>qDc g z v3)))
  let v19:=u (fun z=>qHd g v10 z a0 v8 v6 v15 v4 (u (qAz g v2)) v5 a3 a4)
  let v22:=u (fun z=>qAg g z (u (qod g a0 v15 v19)))
  qje g (u (fun z=>qAt g z (u (qX g (u (fun z=>qkT g v5 (u (fun z=>qCt g z (u (fun z=>qzV g z v10 v8)))) z v4)) (u (qCg g a0)) v6)))) (u (fun z=>qAM g z a4)) (u (fun z=>qcl g z (u0 g) (u (fun z=>qGN g z v22 (u (fun z=>qCi g v19 z v15)) v8 a2 a3 a4)))) (u (qAU g v22 v8))

set_option maxHeartbeats 1000000 in
private theorem qHg: g.T 5 6 8 → g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v5:=u (fun z=>qGW g z a0 a1 a2 a3)
  let v6:=u (fun z=>qzK g z v5)
  let v9:=u (qvy g v6)
  let v12:=u (fun z=>qGX g z a0 a1 a2 a3)
  let v13:=u (fun z=>qCA g z v12 a3)
  let v17:=u (fun z=>qnB g v13 z v9)
  let v20:=u (fun z=>qHb g z v17 (u (fun z=>qBg g z v13)) a2)
  let v25:=u (fun z=>qHf g z a0 a1 a2 a3)
  let v27:=u (fun z=>qlj g (u (fun z=>qCt g z (u (fun z=>qzV g z (u (fun z=>qHe g z (u (fun z=>qAN g z v13)) (u (qBk g a1 a2)))) v17)))) z v25 v5)
  let v28:=u (fun z=>qqC g z (u (fun z=>qlV g a2 a1 z v5)) v25)
  let v29:=u (qU g (u (fun z=>qnO g (u (fun z=>qAC g z (u (qCs g (u (fun z=>qff g v12 z (u (fun z=>qAM g z a3)))))))) z v25 v5)) (u0 g))
  let v33:=u (qrk g v28 (u0 g) (u (fun z=>qqI g v20 z (u (qAO g (u (fun z=>qGr g z a3)))))))
  let v44:=u (fun z=>qCi g (u (fun z=>qpt g (u (qsi g (u (fun z=>qzC g z v29)) a2 (u (fun z=>qBV g z (u (fun z=>qgx g v28 (u0 g) z v17)))))) z (u (fun z=>qfJ g v20 z (u (fun z=>qzu g (u (qcy g v28 (u (fun z=>quh g z (u (qoO g v27 (u0 g) v12)))) (u (fun z=>qmo g z v33 v9)))) z v6)))) (u (fun z=>qfD g (u (qut g v27 v12)) z (u (qAz g v6)))))) z (u (fun z=>qBy g z (u (fun z=>qDc g z v9)))))
  qaj g v33 (u (fun z=>qGN g v29 z v44 v17 a1 a2 a3)) v44

private theorem qHh: g.F 7 10 12 → g.F 7 11 13 → g.T 4 9 12 → g.F 4 6 10 → g.F 6 7 10 → g.T 3 4 6 → g.T 2 9 12 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qoY g a2 z a4 a0)
  qbT g (u (qgN g a6 (u (fun z=>qAC g z v1)) a3)) (u (fun z=>qCi g a0 z a4)) (u (qoi g a5 v1)) a1

private theorem qHi: g.F 2 4 6 → g.T 10 12 13 → g.F 7 11 13 → g.F 4 6 10 → g.T 3 4 6 → g.T 2 9 12 → False:= fun a0 a1 a2 a3 a4 a5=>
  qbT g (u (qgN g a5 a0 a3)) a1 (u (qoi g a4 (u (qAH g a0)))) a2

private theorem qHj: g.T 10 12 13 → g.T 7 10 12 → g.F 6 11 13 → g.F 7 11 13 → g.T 9 14 15 → g.T 3 4 6 → g.T 2 9 12 → g.T 7 8 10 → g.F 2 3 4 → g.T 8 9 14 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (qvy g a9)
  let v7:=u (fun z=>qHi g z a0 a3 (u (fun z=>qpk g a5 z (u (fun z=>qhV g (u (qzE g a10)) z v1)))) a5 a6)
  qtg g a6 (u (qyW g (u (fun z=>qBI g z (u (fun z=>qzb g z a3 (u (qAC g v7)))))) a10)) (u (fun z=>qpb g (u (fun z=>qdq g a6 a8 z (u (fun z=>fork g l48 l8c lcd l46 l6b lbd z (u (fun z=>qry g a9 a4 z (u (qfC g a1 a0)))) (u (qAa g v7)) a2)))) z v1)) (u (fun z=>qjr g a7 z a0))

private theorem qHk: g.T 9 14 15 → g.T 4 9 12 → g.T 4 9 10 → g.T 3 4 6 → g.T 2 9 12 → g.F 2 3 4 → g.T 8 9 14 → g.T 6 8 10 → g.F 5 6 8 → g.T 2 9 10 → g.T 5 7 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v1:=u (qvy g a6)
  let v6:=u (fun z=>qBX g z a10)
  let v7:=u (qAz g a6)
  let v8:=u (fun z=>qfn g v6 z v7)
  let v10:=u (qvj g a7)
  let v11:=u (qvF g a6 a0)
  let v12:=u (fun z=>qty g a10 z v11)
  let v14:=u (fun z=>qHh g z v12 a1 (u (fun z=>qpk g a3 z (u (fun z=>qhV g (u (qzE g a8)) z v1)))) (u (fun z=>qBy g z (u (fun z=>qDc g z v1)))) a3 a4)
  let v16:=u (fun z=>qHj g z v14 (u (fun z=>qsR g v6 z v11)) v12 a0 a3 a4 v10 a5 a6 a8)
  let v17:=u (fun z=>qzG g a6 z v16)
  let v18:=u (fun z=>qoe g a7 v17 z (u (fun z=>qkq g a10 z v7)))
  let v26:=u (qAa g (u (fun z=>qAH g z (u (fun z=>qoi g a3 z v18)))))
  let v29:=u (qlv g a0 (u (fun z=>qsc g a2 z v26 v8)) v16)
  qbC g (u (fun z=>qph g a9 a5 z (u (fun z=>qaM g z v17 v26 v8)))) (u (fun z=>qvK g (u (qyW g (u (fun z=>qBI g z v18)) a8)) z (u (fun z=>qpu g (u (fun z=>qtG g v10 z v14)) z v29)))) (u (qvY g (u (qCI g (u (fun z=>qAY g z v18)) a8)))) (u (fun z=>qgH g z v7 v29))

private theorem qHl: g.T 8 10 12 → g.T 2 9 14 → g.T 3 4 6 → g.F 6 11 12 → g.F 7 11 12 → g.T 6 8 10 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v1:=u (fun z=>qoe g a5 a0 z a4)
  qaM g (u (fun z=>qnh g a1 (u (qyW g (u (fun z=>qBI g z v1)) a6)) z (u (fun z=>qzW g z (u (qvj g a5)) (u (qCh g v1)))))) a0 (u (qAa g (u (fun z=>qAH g z (u (fun z=>qoi g a2 z v1)))))) a3

private theorem qHm: g.T 2 4 6 → g.T 10 12 13 → g.F 8 10 12 → g.T 2 9 14 → g.F 9 14 15 → g.T 4 9 12 → g.T 1 2 6 → g.F 6 7 10 → g.T 8 9 15 → g.F 7 11 12 → g.F 2 3 4 → g.F 5 6 8 → g.T 5 6 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12=>
  let v1:=u (qAC g a0)
  let v2:=u (qoY g a5 v1 a7)
  let v3:=u (fun z=>qnd g a5 v1 z a9)
  let v5:=u (qCh g v3)
  qsR g a12 (u (fun z=>qDC g (u (fun z=>qlh g a10 (u (qDf g (u (fun z=>qAY g z v3)) a11)) z a4)) z (u (qAa g a0)))) (u (fork g l7c lce lef l7b lbd ldf (u (fan g l29 l9e l26 l67 l7c lce a3 (u (fun z=>qpA g a6 z v3)) (u (fun z=>qCO g z (u (fun z=>p20 g l7a lac lcd v2 z a1)))))) (u (qqh g a8 a2 (u (qCU g v2 v5)))) v5))

set_option maxHeartbeats 1000000 in
private theorem qHn: g.F 1 2 9 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  let v0:=u (fun z=>qGr g z a2)
  let v1:=u (fun z=>qBX g z v0)
  let v2:=u (fun z=>qAM g z a2)
  let v3:=u (qBk g a0 a1)
  let v4:=u (fun z=>qHg g z a0 a1 a2)
  let v5:=u (qzE g v4)
  let v6:=u (qvW g v4)
  let v9:=u (fun z=>qFN g v4 v3 z v2)
  let v10:=u (fun z=>qAA g v6 z a2)
  let v13:=u (fun z=>qCz g z (u (qzr g v4 v2)))
  let v14:=u (qAz g v10)
  let v15:=u (qvy g v10)
  let v17:=u (qur g (u (fun z=>qtT g z (u (qBJ g v4 v2)))))
  let v19:=u (fun z=>qkq g v0 z v14)
  let v20:=u (fun z=>qfn g v1 z v14)
  let v24:=u (fun z=>qte g a1 a0 z (u (qCV g (u (qBr g v6 a2)))))
  let v25:=u (qvl g v17 v4)
  let v26:=u (fun z=>qux g z v17 v4)
  let v27:=u (fun z=>qCG g (u (fun z=>qGa g z v3 v13 a2 v5)) z v13)
  let v29:=u (fun z=>qpk g v27 z (u (fun z=>qhV g v5 z v15)))
  let v32:=u (qfd g v26 v24)
  let v33:=u (fun z=>qHk g z v32 (u (qeF g v26 v3)) v27 v24 v13 v10 v9 v4 v3 v0)
  let v34:=u (fun z=>qlV g a1 a0 z v33)
  let v35:=u (fun z=>qHl g z v34 v27 v20 v19 v9 v4)
  let v36:=u (qzG g v10 v35)
  let v37:=u (fun z=>qHm g z v36 v35 v34 v33 v32 (u (qBh g (u (fun z=>qkI g z v9 v15)) a1)) (u (fun z=>qBy g z (u (fun z=>qDc g z v15)))) v25 v19 v13 v4 v1)
  let v42:=u (qdB g v27 (u (fun z=>qlX g v24 v37 z v20)))
  fan g l29 l9e l24 l46 l6c lce v34 v37 (u (fun z=>qcP g v27 z (u (fun z=>qpO g (u (fun z=>qDA g z v29 v37)) z v36)))) (u (fun z=>qiN g z (u (qqh g v25 v35 (u (qBY g (u (qgN g v24 v37 v29)) v42)))) v42 (u (qty g v0 (u (fun z=>qHi g v37 v36 z v29 v27 v24))))))

set_option maxHeartbeats 1000000 in
private theorem qHo: g.F 2 4 6 → g.T 3 4 6 → g.T 10 12 13 → g.T 1 2 9 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qAM g z a4)
  let v1:=u (fun z=>qyT g z a1)
  let v2:=u (fun z=>qFV g z v1 a4 v0)
  let v3:=u (fun z=>qFZ g z v1 a4)
  let v5:=u (qvy g (u (fun z=>qAA g v3 z a4)))
  let v8:=u (fun z=>qDi g z a3 v3)
  let v11:=u (fun z=>qGr g z a4)
  let v12:=u (qak g v8 v11)
  let v14:=u (qCV g (u (qBr g v3 a4)))
  let v20:=u (qvJ g a1)
  let v23:=u (qoi g a1 (u (qAH g a0)))
  let v28:=u (fun z=>qzY g z (u (fun z=>qvB g z (u (fun z=>qmp g z v2 v5)))) (u (fun z=>qrA g (u (fun z=>qkZ g a0 v20 z v14)) z v23 v12)))
  qAF g (u (fun z=>qsK g a1 z (u (fun z=>qkU g (u (fun z=>qqg g a3 z (u (fun z=>qrY g z (u (fun z=>qsE g v28 (u (fun z=>qfU g (u (fun z=>qff g z a1 v0)) z (u (qAO g v11)))) z (u (fun z=>qjr g v2 z a2)))) v5)) (u (quC g v3)))) z v11)) v3)) (u (fun z=>qhV g z (u (qpk g a1 (u (fun z=>qrc g a0 z (u (fun z=>qbT g z a2 v23 v12)) (u (fun z=>qP g (u (qeR g v28 a4 (u (fun z=>qoD g v8 z (u (fun z=>qDc g z v5)))))) z (u (qkg g v14 (u (qnO g a0 v20 (u (fun z=>qBH g z v23 v12)))))))))))) v5))

private theorem qHp: g.T 3 4 6 → g.T 10 12 13 → g.T 1 2 9 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v0:=u (fun z=>qGr g z a3)
  let v2:=u (fun z=>qyT g z a0)
  let v4:=u (fun z=>qFZ g z v2 a3)
  let v10:=u (fun z=>qHo g z a0 a1 a2 a3)
  let v13:=u (fun z=>qzb g z (u (qak g (u (fun z=>qDi g z a2 v4)) v0)) (u (qAC g v10)))
  qeC g v2 (u (qCM g (u (fun z=>qkU g (u (fun z=>qvk g v10 z (u (fun z=>qAY g z v13)))) z v0)) v4)) (u (fun z=>qij g z (u (qtV g v10)) (u (fun z=>qEz g z a0 (u (quX g a2 (u (fun z=>qBI g z v13)))))) (u (fun z=>qjr g (u (fun z=>qFV g z v2 a3 (u (fun z=>qAM g z a3)))) z a1)))) (u (qCV g (u (qBr g v4 a3))))

private theorem qHq: g.F 4 6 8 → g.F 8 10 12 → g.F 3 4 6 → g.F 4 5 6 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qAC g z (u (qCs g a2)))
  qzr g (u (fun z=>qlG g z (u (fun z=>qbN g v1 a0 z a1)) (u (qvy g (u (fun z=>qzw g a0 z v1)))))) a3 (u (qCz g (u (qCG g a0 a2))))

private theorem qHr: g.T 6 8 10 → g.F 3 4 5 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  qzK g (u (fun z=>qvy g z (u (qlG g (u (fun z=>qzr g z (u (fun z=>qAM g z a3)) a1)) a0)))) (u (fun z=>qGU g a1 (u (qvj g a0)) z a2 a3))

private theorem qHs: g.T 3 4 5 → g.F 7 11 13 → g.F 3 4 6 → g.T 1 2 9 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (fun z=>qCz g z a0)
  let v3:=u (fun z=>qFy g z a0 v2)
  let v5:=u (qBM g v3 a4)
  qcD g (u (fun z=>qlJ g a3 z a2 v5)) (u (fun z=>qBS g (u (fun z=>qnS g z (u (fun z=>qFV g z v2 a4 (u (fun z=>qAM g z a4)))) (u (qvy g (u (fun z=>qAA g v3 z a4)))))) z v2)) (u (fun z=>qfE g (u (qCs g a2)) z (u (fun z=>qBH g (u (qcW g v2 a2 v5)) z a1))))

private theorem qHt: g.T 6 9 14 → g.T 2 6 7 → g.F 6 9 12 → g.F 7 11 13 → g.F 2 4 6 → g.T 1 2 9 → False:= fun a0 a1 a2 a3 a4 a5=>
  qdw g a4 (u (qG g (u (fun z=>qpA g z a1 (u (fun z=>qBH g a0 z a3)))) a5)) (u (fun z=>qU g z (u0 g) (u (qAQ g (u (qhP g a2 a0))))))

set_option maxHeartbeats 1000000 in
private theorem qHu: g.F 8 10 12 → g.F 7 11 13 → g.T 10 12 13 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v1:=u (fun z=>qGr g z a4)
  let v3:=u (fun z=>qHn g z a3 a4)
  let v4:=u (fun z=>qHp g z a2 v3 a4)
  let v5:=u (fun z=>qHs g z a1 v4 v3 a4)
  let v6:=u (fun z=>qCA g z v5 a4)
  let v9:=u (qBO g (u (fun z=>qHr g z v5 a3 a4)))
  let v10:=u (fun z=>qnB g v6 z v9)
  let v11:=u (fun z=>qHb g z v10 (u (fun z=>qBg g z v6)) a3)
  let v14:=u (fun z=>qkA g v1 z (u (fun z=>qDc g z v9)))
  let v19:=u (qAU g a0 v10)
  let v21:=u (fun z=>qvm g z v10 a0)
  let v23:=u (fun z=>qHt g z v21 v19 a1 (u (fun z=>qAC g z (u (qCs g v4)))) v3)
  let v26:=u (fun z=>qAQ g z (u (qcl g (u (fun z=>qck g v5 (u (fun z=>qAM g z a4)) z v23)) (u0 g))))
  let v28:=u (fun z=>qge g (u (fun z=>qCt g z (u (fun z=>quz g z v10 a0)))) z v19 v26)
  let v29:=u (qoO g v28 (u0 g) v5)
  let v33:=u (fun z=>qlK g a3 (u (fun z=>qmH g z v21 (u (fun z=>qeK g z v29 v14)) a4)) z v23)
  let v39:=u (qiJ g (u (qqQ g v28 v5 (u (fun z=>qmo g z (u (qrk g v33 (u0 g) (u (fun z=>qqI g v11 z (u (qAO g v1)))))) v9)))) (u (fun z=>qDq g z v26)))
  qrF g (u (fun z=>qvR g z v19 v39)) a3 (u (fun z=>qBV g z (u (fun z=>qgx g v33 (u0 g) z v10)))) (u (fun z=>qrQ g z (u (fun z=>qAP g z v39)) (u (fun z=>qr g v11 z v14)) (u (fun z=>qgt g v29 z a2))))

private theorem qHv: g.F 7 11 13 → g.T 10 12 13 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qHn g z a2 a3)
  let v7:=u (fun z=>qHs g z a0 (u (fun z=>qHp g z a1 v1 a3)) v1 a3)
  let v8:=u (fun z=>qCA g z v7 a3)
  let v17:=u (fun z=>qHu g z a0 a1 a2 a3)
  let v23:=u (fun z=>qgO g (u (fun z=>qGJ g z (u (qAg g v17)) (u (fun z=>qBu g z a1)) (u (fun z=>qAN g z v8)))) v7 z (u (fun z=>qaj g z v17 a1)))
  qCB g (u (fun z=>qCn g (u (fun z=>qDJ g v8 z v23 (u (fun z=>qG g z v1 (u (fun z=>qeU g z (u0 g) (u (fun z=>qAs g z (u (qBn g (u (qBF g (u (fun z=>qFZ g v8 z a3)))))))) (u (fun z=>qeZ g z v17 a1)))))))) z (u (fun z=>qnB g v8 z (u (qBO g (u (fun z=>qHr g z v7 a2 a3)))))))) (u (qcl g (u (qpM g v1 (u (fun z=>qcz g z v23 (u (qAO g (u (fun z=>qGr g z a3)))))) (u (fun z=>qAM g z a3)))) (u0 g)))

private theorem qHw: g.T 8 10 12 → g.F 7 8 10 → g.F 1 5 7 → g.T 10 12 13 → g.T 1 2 9 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (qDi g a2 a4)
  let v2:=u (fun z=>qFZ g v1 z a5)
  let v16:=u (fun z=>qgO g (u (fun z=>qGJ g z (u (qAg g a0)) (u (fun z=>qBu g z a3)) a2)) (u (qCz g v2)) z (u (fun z=>qaj g z a0 a3)))
  qCB g (u (fun z=>qCn g (u (fun z=>qDJ g v1 z v16 (u (fun z=>qG g z a4 (u (fun z=>qeU g z (u0 g) (u (fun z=>qAs g z (u (qBn g (u (qBF g v2)))))) (u (fun z=>qeZ g z a0 a3)))))))) z a1)) (u (qcl g (u (qpM g a4 (u (fun z=>qcz g z v16 (u (qAO g (u (fun z=>qGr g z a5)))))) (u (fun z=>qAM g z a5)))) (u0 g)))

private theorem qHx: g.T 9 12 14 → g.F 3 4 5 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  qaJ g a1 a2 (u (fun z=>qdh g z (u (qDM g)) (u (qAQ g a0)))) (u (fun z=>qCw g z (u (fun z=>qCV g z a0))))

set_option maxHeartbeats 1000000 in
private theorem qHy: g.T 10 12 13 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  let v1:=u (fun z=>qHn g z a1 a2)
  let v2:=u (fun z=>qGr g z a2)
  let v5:=u (fun z=>qak g z v2 (u (fun z=>qHv g z a0 a1 a2)))
  let v6:=u (qDi g v5 v1)
  let v9:=u (qCz g (u (fun z=>qFZ g v6 z a2)))
  let v11:=u (qBO g (u (fun z=>qHr g z v9 a1 a2)))
  let v13:=u (fun z=>qnB g v6 z v11)
  let v14:=u (fun z=>qkA g v2 z (u (fun z=>qDc g z v11)))
  let v15:=u (fun z=>qHb g z v13 (u (fun z=>qBg g z v6)) a1)
  let v18:=u (fun z=>qHw g z v13 v5 a0 v1 a2)
  let v19:=u (qAU g v18 v13)
  let v23:=u (fun z=>qHx g z v9 a2)
  let v27:=u (qoO g (u (fun z=>qge g (u (fun z=>qCt g z (u (fun z=>quz g z v13 v18)))) z v19 v23)) (u0 g) v9)
  let v28:=u (fun z=>qeK g z v27 v14)
  let v31:=u (fun z=>qlK g a1 (u (fun z=>qmH g z (u (fun z=>qvm g z v13 v18)) v28 a2)) z (u (fun z=>qhP g v19 z v23)))
  let v37:=u (qiJ g (u (qoj g v1 v28 (u (fun z=>qmo g z (u (qrk g v31 (u0 g) (u (fun z=>qqI g v15 z (u (qAO g v2)))))) v11)))) (u (fun z=>qDq g z v23)))
  qrF g (u (fun z=>qvR g z v19 v37)) a1 (u (fun z=>qBV g z (u (fun z=>qgx g v31 (u0 g) z v13)))) (u (fun z=>qrQ g z (u (fun z=>qAP g z v37)) (u (fun z=>qr g v15 z v14)) (u (fun z=>qgt g v27 z a0))))

set_option maxHeartbeats 1000000 in
private theorem qHz: g.F 6 9 12 → g.F 3 4 5 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v1:=u (fun z=>qGr g z a3)
  let v3:=u (fun z=>qCA g z a1 a3)
  let v6:=u (qBO g (u (fun z=>qHr g z a1 a2 a3)))
  let v7:=u (fun z=>qnB g v3 z v6)
  let v8:=u (fun z=>qHb g z v7 (u (fun z=>qBg g z v3)) a2)
  let v10:=u (fun z=>qHy g z a2 a3)
  let v11:=u (fun z=>qDc g z v6)
  let v26:=u (qU g (u (fun z=>qkZ g (u (fun z=>qAC g z (u (qCs g (u (fun z=>qff g a1 z (u (fun z=>qAM g z a3)))))))) z a0 (u (fun z=>qCy g z (u (qDF g v10)))))) (u0 g))
  let v29:=u (qCL g v26)
  let v30:=u (fun z=>qvn g z v26)
  let v31:=u (fun z=>qBt g z v26 (u (qBb g v6)))
  let v32:=u (fun z=>qmX g v29 z v10)
  let v35:=u (qCv g v32 a0)
  let v38:=u (qjv g (u (fun z=>qCt g z (u (fun z=>qzV g z v30 v7)))) v35)
  let v44:=u (fun z=>qmo g z (u (qrk g v35 (u0 g) (u (fun z=>qqI g v8 z (u (qAO g v1)))))) v6)
  let v45:=u (fun z=>qeK g z (u (qoO g v38 (u0 g) a1)) (u (fun z=>qkA g v1 z v11)))
  let v56:=u (qlv g (u (qzK g (u (qzu g (u (qoj g (u (fun z=>qHn g z a2 a3)) v45 v44)) (u (qfJ g v8 (u (fun z=>qpt g (u (qsi g (u (fun z=>qzC g z v26)) a2 (u (fun z=>qBV g z (u (fun z=>qgx g v35 (u0 g) z v7)))))) (u (fun z=>qCi g z v10 (u (fun z=>qBy g z v11)))) z (u (fun z=>qfD g (u (qut g v38 a1)) z v31)))))))))) v29 v10)
  qsY g (u (fun z=>qH g (u (fun z=>qCB g z v26)) (u (fun z=>qAf g z v45 a3)) z v7)) (u (fun z=>qDr g z (u (fun z=>qaH g (u (qoI g (u (fun z=>qDe g z (u (fun z=>qBW g z v30)) v32)) a1 v44)) z v56)))) (u (quZ g (u (fun z=>qFZ g v3 z a3)))) (u (fun z=>qcq g z v31 v56))

set_option maxHeartbeats 1000000 in
private theorem qHA: g.T 3 6 9 → g.F 3 4 5 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v2:=u (fun z=>qGr g z a3)
  let v4:=u (fun z=>qCA g z a1 a3)
  let v6:=u (fun z=>qHr g z a1 a2 a3)
  let v7:=u (qBO g v6)
  let v8:=u (fun z=>qnB g v4 z v7)
  let v9:=u (fun z=>qHb g z v8 (u (fun z=>qBg g z v4)) a2)
  let v11:=u (fun z=>qHy g z a2 a3)
  let v12:=u (fun z=>qDc g z v7)
  let v13:=u (fun z=>qBy g z v12)
  let v14:=u (fun z=>qCi g z v11 v13)
  let v20:=u (qnV g a0 (u0 g))
  let v25:=u (fun z=>qCB g z v20)
  let v28:=u (fun z=>qBt g z v20 (u (qBb g v7)))
  let v29:=u (fun z=>qeK g z (u (qoO g a0 (u0 g) a1)) (u (fun z=>qkA g v2 z v12)))
  let v36:=u (fun z=>qlK g a2 (u (fun z=>qmH g z (u (fun z=>qCn g z v25 v8)) v29 a3)) z (u (fun z=>qHd g (u (fun z=>qvn g z v20)) v14 z v8 a1 v13 v6 v28 v25 a2 a3)))
  qfJ g v9 (u (fun z=>qpt g (u (qsi g (u (fun z=>qzC g z v20)) a2 (u (fun z=>qBV g z (u (fun z=>qgx g v36 (u0 g) z v8)))))) v14 z (u (fun z=>qfD g (u (qut g a0 a1)) z v28)))) (u (fun z=>qzu g (u (qoj g (u (fun z=>qHn g z a2 a3)) v29 (u (fun z=>qmo g z (u (qrk g v36 (u0 g) (u (fun z=>qqI g v9 z (u (qAO g v2)))))) v7)))) z (u (fun z=>qzK g z (u (fun z=>qlv g z (u (qCL g v20)) v11 (u (qcq g (u (qjd g a0 (u (fun z=>qHz g z a1 a2 a3)) (u (quZ g (u (fun z=>qFZ g v4 z a3)))))) v28))))))))

private theorem qHB: g.F 1 4 5 → g.T 1 2 6 → g.F 7 8 10 → g.T 1 2 9 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  qCB g (u (fun z=>qCn g (u (fun z=>qmH g a1 z a0 a4)) z a2)) (u (qcl g (u (qpM g a3 a0 (u (fun z=>qAM g z a4)))) (u0 g)))

private theorem qHC: g.F 9 10 11 → g.F 2 3 6 → g.F 3 4 5 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3 a4=>
  let v0:=u (fun z=>qHA g z a2 a3 a4)
  let v1:=u (fun z=>qjv g a1 z v0)
  let v5:=u (fun z=>qCA g z a2 a4)
  let v7:=u (fun z=>qHr g z a2 a3 a4)
  let v8:=u (qBO g v7)
  let v9:=u (fun z=>qnB g v5 z v8)
  let v12:=u (fun z=>qHy g z a3 a4)
  let v14:=u (fun z=>qBy g z (u (fun z=>qDc g z v8)))
  let v17:=u (fun z=>qFZ g v5 z a4)
  let v21:=u (fun z=>qCB g z a0)
  let v22:=u (qCL g a0)
  let v23:=u (fun z=>qvn g z a0)
  let v24:=u (fun z=>qBt g z a0 (u (qBb g v8)))
  qGw g v12 (u (fun z=>qqI g (u (fun z=>qHb g z v9 (u (fun z=>qBg g z v5)) a3)) z (u (qAO g (u (fun z=>qGr g z a4)))))) v1 (u (fun z=>qkT g v21 a1 z v7)) (u (fun z=>qlS g v23 (u (qDs g v17)) z v9)) a1 (u (quZ g v17)) a2 v5 v9 (u (fun z=>qDe g z (u (fun z=>qpf g a1 z v1)) (u (fun z=>qmX g v22 z v12)))) v24 v22 (u (fun z=>qzC g z a0)) (u (qlj g a1 v0 (u (fun z=>qHd g v23 (u (fun z=>qCi g z v12 v14)) z v9 a2 v14 v7 v24 v21 a3 a4)))) v21 a3

private theorem qHD: g.F 4 5 11 → g.F 7 11 12 → g.T 6 8 11 → g.T 9 10 11 → g.T 3 6 7 → g.F 1 5 7 → g.F 3 4 5 → g.F 10 12 14 → g.T 1 2 9 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qke g (u (fun z=>quO g a8 z (u (fun z=>qX g z a2 a6 a0)))) a4 (u (fun z=>qbb g (u0 g) (u (fun z=>qGJ g (u (fun z=>qfH g z a3 a6 a0)) a7 z a5)) z a1))

set_option maxHeartbeats 1000000 in
private theorem qHE: g.F 2 3 6 → g.F 3 4 5 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2 a3=>
  let v2:=u (fun z=>qCA g z a1 a3)
  let v5:=u (fun z=>qnB g v2 z (u (qBO g (u (fun z=>qHr g z a1 a2 a3)))))
  let v9:=u (fun z=>qHy g z a2 a3)
  let v11:=u (fun z=>qHn g z a2 a3)
  let v12:=u (fun z=>qGr g z a3)
  let v13:=u (qAO g v12)
  let v15:=u (qzX g a0)
  let v16:=u (fun z=>qjv g a0 z (u (fun z=>qHA g z a1 a2 a3)))
  let v19:=u (fun z=>qHB g z (u (fun z=>qG g z v11 v16)) v5 v11 a3)
  let v20:=u (fun z=>qHC g z a0 a1 a2 a3)
  let v22:=u (qck g a1 (u (fun z=>qAM g z a3)) (u (fun z=>qcl g z (u0 g) v20)))
  let v25:=u (fun z=>qBf g z v22 v5)
  let v26:=u (qAz g (u (qzx g v22)))
  let v27:=u (fun z=>qkq g v12 z v26)
  let v28:=u (fun z=>qHD g z v27 (u (qCg g v22)) v20 v15 (u (fun z=>qAN g z v2)) a1 (u (qDF g v9)) v11)
  let v32:=u (fun z=>qCR g z v9 (u (fun z=>qGZ g v19 v28 v25 z v13)))
  let v37:=u (qrR g v2 (u (qvd g (u0 g) v32)))
  qcq g (u (qm g (u (quO g v11 (u (fun z=>qke g z v15 (u (fun z=>qbb g (u0 g) v32 z v27)))))) (u (fun z=>qAS g z v37 v22)) (u (quZ g (u (fun z=>qFZ g v2 z a3)))))) v26 (u (qlB g v25 (u (fun z=>qDw g (u (fun z=>qgO g z a1 (u (fun z=>qcz g v19 z v13)) (u (fun z=>qDp g z (u (qir g v19 v28)) v25)))) z (u (fun z=>qpf g a0 z v16)))) v37))

set_option maxHeartbeats 1000000 in
private theorem qHF: g.F 3 4 5 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  let v6:=u (fun z=>qAM g z a2)
  let v7:=u (fun z=>qCA g z a0 a2)
  let v10:=u (fun z=>qAN g z v7)
  let v11:=u (qCs g (u (fun z=>qff g a0 z v6)))
  let v13:=u (fun z=>qnB g v7 z (u (qBO g (u (fun z=>qHr g z a0 a1 a2)))))
  let v14:=u (fun z=>qHE g z a0 a1 a2)
  let v15:=u (qCt g v14)
  let v18:=u (fun z=>qzV g v15 z v13)
  let v20:=u (qAz g (u (quI g v15)))
  let v22:=u (fun z=>qGJ g v18 (u (qDF g (u (fun z=>qHy g z a1 a2)))) z v10)
  let v25:=u (qvd g (u0 g) v22)
  let v26:=u (fun z=>qbb g (u0 g) v22 z (u (fun z=>qkq g (u (fun z=>qGr g z a2)) z v20)))
  let v27:=u (fun z=>qzd g z v10 (u (fun z=>qdh g z (u (qDM g)) (u (qvn g v18)))))
  let v34:=u (fun z=>qsM g (u (fun z=>qyU g z v18 v27)) v14 z (u (fun z=>cup g l14 l46 l67 l7b z v11 v26)))
  qtn g (u (qvu g (u (fun z=>qHn g z a1 a2)) (u (fun z=>qgr g v34 z (u (fun z=>qfE g v11 z v26)))))) v25 (u (qiS g v34 (u (fun z=>qBj g z v14 v6)))) (u (fun z=>qgH g z v20 (u (qlB g (u (qvP g v15 v13)) (u (fun z=>qDw g v18 z v27)) (u (qrR g v7 v25))))))

private theorem qHG: g.T 9 10 12 → g.F 5 6 9 → g.T 3 4 6 → g.F 6 11 12 → g.F 7 11 12 → g.F 5 7 8 → g.F 2 3 4 → g.T 1 2 9 → g.T 5 7 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v1:=u (fun z=>qbb g (u0 g) a0 z a4)
  qDy g (u (fun z=>qsc g z a0 (u (qAa g (u (fun z=>qAH g z (u (fun z=>qoi g a2 z v1)))))) a3)) (u (qCM g (u (fun z=>qkU g (u (fun z=>qnJ g a7 z (u (fun z=>qAY g z v1)) a1)) z a8)) a5)) a6

private theorem qHH: g.T 6 7 11 → g.F 3 4 9 → g.F 5 6 9 → g.F 8 10 14 → g.T 3 4 6 → g.T 7 8 12 → g.T 11 12 13 → g.F 5 7 8 → g.F 2 3 4 → g.F 10 12 13 → g.T 1 2 9 → g.T 5 7 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v12:=u (fun z=>qBI g z a0)
  let v18:=u (fun z=>qEz g z a4 (u (quX g a10 v12)))
  let v19:=u (qtV g (u (fun z=>qAH g z (u (fun z=>qoi g a4 z a0)))))
  let v21:=u (fun z=>qhE g z v19 v18 a3)
  let v27:=u (qlv g (u (qlh g a8 a1 v21)) (u (fun z=>qHG g z a2 a4 (u (fun z=>qfn g (u (fun z=>qBX g z a11)) z a6)) (u (fun z=>qkq g a11 z a6)) a7 a8 a10 a11)) a9)
  qdU g (u (fun z=>qon g (u (fun z=>qsB g (u (fun z=>qcs g z a8 a1 v21)) z (u (fun z=>qfK g z (u (fun z=>qDi g z a10 a7)) a11)) v12)) z v18 a3)) (u (fun z=>qvH g (u (fun z=>qdR g (u (fun z=>qG g z a10 (u (qBd g (u (fun z=>qdu g (u (fun z=>qbQ g z a10 (u (fun z=>qEs g z a8)))) z a11)) a7)))) z (u (qAF g v19)))) z (u (fun z=>qpu g a5 z v27)))) (u (qvY g (u (fun z=>qzB g (u (fun z=>qkU g (u (fun z=>qnJ g a10 z (u (fun z=>qAY g z a0)) a2)) z a11)) z a7)))) (u (fun z=>qgH g z a6 v27))

set_option maxHeartbeats 1000000 in
private theorem qHI: g.T 9 10 11 → g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1 a2=>
  let v2:=u (fun z=>qHF g z a1 a2)
  let v3:=u (fun z=>qCz g z v2)
  let v4:=u (fun z=>qFV g z v3 a2 (u (fun z=>qAM g z a2)))
  let v5:=u (fun z=>qFZ g z v3 a2)
  let v6:=u (fun z=>qAA g v5 z a2)
  let v7:=u (qvy g v6)
  let v9:=u (fun z=>qvB g z (u (fun z=>qmp g z v4 v7)))
  let v12:=u (fun z=>qHn g z a1 a2)
  let v13:=u (fun z=>qGr g z a2)
  let v20:=u (qak g (u (fun z=>qDi g z v12 v5)) v13)
  let v22:=u (fun z=>qHs g v2 v20 z v12 a2)
  let v23:=u (fun z=>qHy g z a1 a2)
  let v24:=u (fun z=>qzG g v6 z v23)
  let v25:=u (fun z=>qcx g v4 z v24)
  let v28:=u (qAz g v6)
  let v30:=u (fun z=>qkq g v13 z v28)
  let v32:=u (qBM g v5 a2)
  let v34:=u (fun z=>qcl g z (u0 g) a0)
  let v35:=u (fun z=>qHG g z v34 v22 (u (fun z=>qfn g (u (fun z=>qBX g z v13)) z v28)) v30 v5 v3 v12 v13)
  let v40:=u (fun z=>qHH g z (u (fun z=>qZ g z (u (fun z=>qrG g v9 z v35 (u (qDF g v23)))) a0)) v34 (u (fun z=>qzW g z v4 v20)) v22 v25 v28 v5 v3 v23 v12 v13)
  let v42:=u (fun z=>qBH g z v40 v20)
  let v44:=u (fun z=>qAC g z (u (fun z=>qnd g (u (fun z=>qzY g z v9 (u (fun z=>qmX g v35 z v23)))) z v40 v30)))
  let v47:=u (fun z=>qwr g v44 a1 a2 z a0 v9 v5 v4 (u (fun z=>qoe g z v24 v40 v30)))
  let v56:=u (qgl g (u (fun z=>qmF g (u (fun z=>qeP g z v44 v32 v42)) (u (fun z=>qva g z a2 v5)) z (u (fun z=>qkU g z (u (fun z=>qsK g v22 v47 z v5)) v13)))) (u (fun z=>qtu g (u (fun z=>qG g z v12 (u (qBd g (u (fun z=>qdu g (u (fun z=>qbQ g z v12 (u (fun z=>qEs g z v3)))) z v13)) v5)))) (u (fun z=>qBv g z (u (qsC g v22 v47)))) z (u (fun z=>qhs g z v4 v7)))))
  qsF g (u (fun z=>qmL g v47 z (u (qkt g (u (fun z=>qBS g (u (fun z=>qnS g z v4 v7)) z v3)) v56)) v30)) (u (fun z=>qBU g (u (fun z=>qip g v22 z v56 v30)) z v44)) (u (fun z=>qpu g v25 z (u (qlv g (u (qnO g v44 v32 v42)) v35 v23))))

private theorem qHJ: g.F 6 7 11 → g.T 4 9 12 → g.F 9 10 12 → g.T 3 4 7 → g.T 1 2 6 → g.F 8 10 14 → g.T 3 4 6 → g.T 7 8 12 → g.F 3 7 8 → g.F 7 11 12 → g.F 7 11 13 → g.T 8 10 12 → g.T 2 4 5 → g.F 4 6 9 → g.F 5 7 8 → g.F 10 12 13 → g.T 5 7 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16=>
  let v1:=u (fun z=>qBH g z a0 a10)
  let v3:=u (fun z=>qAC g z (u (fun z=>qnd g a1 z a0 a9)))
  let v6:=u (fun z=>qkK g v3 z (u (fun z=>qoe g z a11 a0 a9)) a5)
  let v15:=u (qgl g (u (fun z=>qmF g (u (fun z=>qeP g z v3 a13 v1)) a12 z (u (fun z=>qkU g z (u (fun z=>qsK g a6 v6 z a14)) a16)))) (u (fun z=>qtu g a4 (u (fun z=>qBv g z (u (qsC g a6 v6)))) z a8)))
  qsF g (u (fun z=>qmL g v6 z (u (qkt g a3 v15)) a9)) (u (fun z=>qBU g (u (fun z=>qip g a6 z v15 a9)) z v3)) (u (fun z=>qpu g a7 z (u (qlv g (u (qnO g v3 a13 v1)) a2 a15))))

set_option maxHeartbeats 1000000 in
private theorem qHK: g.F 0 1 2 → g.F 4 5 7 → False:= fun a0 a1=>
  let v0:=u (fun z=>qGr g z a1)
  let v3:=u (fun z=>qHn g z a0 a1)
  let v4:=u (fun z=>qHy g z a0 a1)
  let v5:=u (fun z=>qHF g z a0 a1)
  let v6:=u (fun z=>qCz g z v5)
  let v8:=u (fun z=>qFV g z v6 a1 (u (fun z=>qAM g z a1)))
  let v9:=u (fun z=>qFZ g z v6 a1)
  let v13:=u (fun z=>qAA g v9 z a1)
  let v16:=u (qAz g v13)
  let v17:=u (qvy g v13)
  let v18:=u (fun z=>qzG g v13 z v4)
  let v19:=u (qak g (u (fun z=>qDi g z v3 v9)) v0)
  let v27:=u (fun z=>qHs g v5 v19 z v3 a1)
  let v32:=u (fun z=>qHI g z a0 a1)
  let v33:=u (fun z=>qCB g z v32)
  let v34:=u (qCL g v32)
  let v36:=u (fun z=>qzY g z (u (fun z=>qvB g z (u (fun z=>qmp g z v8 v17)))) (u (fun z=>qmX g v34 z v4)))
  let v37:=u (fun z=>qHJ g z v36 v34 (u (fun z=>qBS g (u (fun z=>qnS g z v8 v17)) z v6)) (u (fun z=>qG g z v3 (u (qBd g (u (fun z=>qdu g (u (fun z=>qbQ g z v3 (u (fun z=>qEs g z v6)))) z v0)) v9)))) (u (fun z=>qzW g z v8 v19)) v27 (u (fun z=>qcx g v8 z v18)) (u (fun z=>qhs g z v8 v17)) (u (fun z=>qkq g v0 z v16)) v19 v18 (u (fun z=>qva g z a1 v9)) (u (qBM g v9 a1)) v9 v4 v0)
  let v41:=u (quX g v3 (u (fun z=>qBI g z v37)))
  let v42:=u (fun z=>qAH g z (u (fun z=>qoi g v27 z v37)))
  qGt g v8 (u (fun z=>qkU g (u (fun z=>qvk g v42 z (u (fun z=>qAY g z v37)))) z v0)) v32 (u (fun z=>qaM g z v18 (u (qAa g v42)) (u (fun z=>qfn g (u (fun z=>qBX g z v0)) z v16)))) (u (qwm g (u (qAF g (u (qtV g v42)))) v27 v36 v8 v0 v41 v6 v33)) v41 v33 a1

private theorem qHL: g.F 4 5 7 → False:= fun a0=>
  let v0:=u (fun z=>qHK g z a0)
  qva g (u (qzt g v0)) a0 (u (fun z=>qFZ g z (u (qzn g v0)) a0))
private theorem u17: g.T 4 5 7:=u (qHL g)

private theorem qHM: g.T 5 7 8 → False:= fun a0=>
  qzj g (u17 g) a0
private theorem u14: g.F 5 7 8:=u (qHM g)

private theorem qHN: g.T 2 4 5 → False:= fun a0=>
  qzT g a0 (u17 g)
private theorem u12: g.F 2 4 5:=u (qHN g)

private theorem qHO: g.F 4 6 7 → False:= fun a0=>
  qDd g (u17 g) a0
private theorem u22: g.T 4 6 7:=u (qHO g)

private theorem qHP: g.T 5 8 9 → False:= fun a0=>
  quC g (u14 g) a0
private theorem u18: g.F 5 8 9:=u (qHP g)

private theorem qHQ: g.T 2 4 6 → False:= fun a0=>
  qAC g a0 (u22 g)
private theorem u16: g.F 2 4 6:=u (qHQ g)

private theorem qHR: g.F 3 4 5 → g.F 1 3 4 → g.T 1 2 6 → g.T 6 8 11 → g.T 2 9 10 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (qqv g a5 a2)
  let v2:=u (fun z=>qAK g z v1)
  qgD g (u (fun z=>qCG g z (u (fun z=>qdZ g (u (fun z=>qld g a5 (u (fun z=>qjy g z a2 v2)) z a0)) z (u22 g))) (u (qzn g a5)))) (u (qlQ g a4 v2 (u (fun z=>qoZ g (u (qdH g a2 a1 a0)) z a3)))) (u (qvy g (u (qAD g v1))))

private theorem qHS: g.F 1 3 4 → g.T 1 2 6 → g.T 0 1 2 → g.T 6 8 11 → g.T 2 9 10 → False:= fun a0 a1 a2 a3 a4=>
  let v3:=u (fun z=>qHR g z a0 a1 a3 a4 a2)
  let v7:=u (qlz g a2 a1 (u (fun z=>qim g z v3 (u17 g))))
  qrH g a4 (u16 g) (u (fun z=>qsC g v7 z a3)) (u (fun z=>qEz g z v7 (u (fun z=>qBJ g z (u (qAE g v3)) (u12 g)))))

private theorem qHT: g.T 1 2 6 → g.T 6 8 11 → g.T 7 8 10 → g.T 2 9 10 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4=>
  qHS g (u (fun z=>qeq g (u (qzg g a4)) z (u (fun z=>qBS g (u (fun z=>qnS g z a2 (u (qvy g (u (qAD g (u (qqv g a4 a0)))))))) z (u (qzn g a4)))))) a0 a4 a1 a3

private theorem qHU: g.T 3 4 5 → g.T 6 9 12 → g.T 3 4 7 → g.F 1 2 6 → g.T 6 8 11 → g.T 11 12 13 → g.T 1 9 10 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v2:=u (qAT g a7)
  let v6:=u (qAE g a0)
  let v7:=u (qdk g a0 (u17 g))
  let v12:=u (fun z=>qjS g a6 a3 z (u (fun z=>qlG g (u (fun z=>qBJ g z v6 (u12 g))) z (u (qvy g (u (fun z=>qAl g v2 z (u (qBL g a2)))))))))
  let v14:=u (qfS g v12 a4 v2)
  qlR g (u (fun z=>qtH g a7 z (u (fun z=>qix g v12 a4 z v7)))) (u (fun z=>qfy g (u12 g) z v6)) (u (fun z=>qjQ g z a1 v7 (u (fun z=>qcM g v14 z a5)))) (u (fun z=>qBH g z (u (qBq g v7)) (u (qfI g a2 v14))))

set_option maxHeartbeats 1000000 in
private theorem qHV: g.T 5 6 8 → g.T 3 4 7 → g.T 6 8 11 → g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v3:=u (qAT g a6)
  let v4:=u (qBL g a1)
  let v6:=u (qvy g (u (fun z=>qAl g v3 z v4)))
  let v7:=u (qzn g a6)
  let v8:=u (fun z=>qzM g z a5)
  let v10:=u (fun z=>qHT g z a2 a3 (u (fun z=>qCB g z a5)) a6)
  let v12:=u (fun z=>qvv g z v3 v4)
  let v13:=u (fun z=>qjP g v10 v12 z (u (fun z=>qAQ g z a5)))
  let v14:=u (fun z=>qHU g z v13 a1 v10 a2 a4 v8 a6)
  let v16:=u (fun z=>qmo g (u (fun z=>qbu g v7 v14 z (u18 g))) z v6)
  let v23:=u (fun z=>qoZ g z a0 a2)
  let v26:=u (qnj g v7 v14 v23)
  let v27:=u (fun z=>qjS g v8 v10 z (u (fun z=>qlG g a0 z v6)))
  let v31:=u (qfS g v27 a2 v3)
  let v38:=u (fun z=>qld g a6 z (u (fun z=>qi g z a1 v31)) v14)
  qpu g (u (fun z=>qtG g a3 z (u (qdS g v26 v13 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v6)))))))) (u (qgR g v26 (u (fun z=>qDa g z v12 v10)) (u (fun z=>qhl g (u (fun z=>qbz g v8 v38 z v16)) z (u (qul g a6)) (u (fun z=>qns g (u (qby g v27 a2 v7)) z a4)))))) (u (qlv g (u (qws g (u (fun z=>qoH g v26 z v16 (u (fun z=>qzW g z a3 (u (qfI g a1 v31)))))) (u (fun z=>qff g v14 z v23)) a1 (u (fun z=>qAG g z a5)) v38 (u0 g))) (u (qCL g a5)) (u (qjr g a3 (u (qn g v26 v13 v16))))))

private theorem qHW: g.F 6 8 10 → g.T 3 4 7 → g.T 6 8 11 → g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v3:=u (fun z=>qHV g z a1 a2 a3 a4 a5 a6)
  let v6:=u (fun z=>qCB g z a5)
  let v12:=u (qzn g a6)
  let v18:=u (fun z=>qjS g (u (fun z=>qzM g z a5)) (u (fun z=>qHT g z a2 a3 v6 a6)) z a0)
  let v19:=u (fun z=>qur g z (u (fun z=>qlQ g v6 z v3 a0)))
  let v26:=u (qjL g (u (fun z=>qfl g v19 (u (fun z=>qEs g z v12)) z (u (fun z=>qAQ g z a5)))) v3 a0)
  qlv g (u (qws g (u (fun z=>qBH g z (u (qzA g (u (fun z=>qBJ g v3 z (u12 g))))) (u (qfI g a1 (u (qfS g v18 a2 (u (qAT g a6)))))))) (u (fun z=>qsC g z (u (fun z=>qrH g v6 (u16 g) z a0)) a2)) a1 (u (fun z=>qAG g z a5)) v19 (u0 g))) (u (qCL g a5)) (u (qjr g a3 v26)) (u (qpu g (u (fun z=>qcx g a3 z v26)) (u (qvL g v3 (u (fun z=>fork g l26 l68 l8c l24 l4b lbc v18 z (u (qul g a6)) (u (fun z=>qns g (u (qby g v18 a2 v12)) z a4))))))))

private theorem qHX: g.F 7 11 13 → g.T 5 9 12 → g.F 4 6 10 → g.T 6 8 10 → g.F 6 7 11 → g.F 5 6 9 → g.F 3 4 5 → g.F 4 7 10 → g.T 8 9 14 → g.T 11 12 13 → g.F 9 10 12 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v4:=u (fun z=>qBH g z a4 a0)
  let v11:=u (fun z=>qbT g (u (fun z=>qrc g (u16 g) a2 z (u (qCU g (u (qps g (u (fun z=>qfR g a11 a6 z (u (fun z=>qgX g a5 z v4)))) a1 a7)) a0)))) z a4 a0)
  qtk g (u (qoe g a3 (u (fun z=>qzG g a8 z v11)) a4)) a9 (u (qlv g (u (qnO g (u16 g) (u (qvf g (u (fun z=>qgD g z a3 (u (qvy g a8)))))) v4)) a10 v11))

set_option maxHeartbeats 1000000 in
private theorem qHY: g.T 3 4 7 → g.T 6 8 11 → g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v5:=u (fun z=>qHT g z a1 a2 (u (fun z=>qCB g z a4)) a5)
  let v6:=u (qCL g a4)
  let v7:=u (fun z=>qAQ g z a4)
  let v8:=u (fun z=>qzM g z a4)
  let v9:=u (qzn g a5)
  let v10:=u (fun z=>qEs g z v9)
  let v11:=u (qAT g a5)
  let v12:=u (qBL g a0)
  let v13:=u (fun z=>qAl g v11 z v12)
  let v15:=u (qvy g v13)
  let v19:=u (fun z=>qhY g a0 z (u (fun z=>qDc g z v15)))
  let v20:=u (fun z=>qHU g z (u (fun z=>qjP g v5 (u (fun z=>qvv g z v11 v12)) z v7)) a0 v5 a1 a3 v8 a5)
  let v23:=u (fun z=>qHV g z a0 a1 a2 a3 a4 a5)
  let v27:=u (fun z=>qHW g z a0 a1 a2 a3 a4 a5)
  let v30:=u (fun z=>qCG g (u (fun z=>qgD g z v27 v15)) z v9)
  let v32:=u (fun z=>qdZ g z v30 (u22 g))
  let v34:=u (fun z=>qld g a5 z v32 v20)
  let v37:=u (fun z=>qfl g v34 v10 z v7)
  let v40:=u (fun z=>qfI g a0 z (u (fun z=>qHX g z v37 (u (fun z=>qpk g v30 z (u (fun z=>qhV g a1 z v15)))) v27 (u (qzA g (u (fun z=>qBJ g v23 z (u12 g))))) (u (qBw g v23)) v20 v19 v13 a3 v6 v9)))
  let v43:=u (fun z=>qDh g z (u (fun z=>qeX g (u (fun z=>qbz g v8 v34 z (u (fun z=>qmo g (u (fun z=>qbu g v9 v20 z (u18 g))) z v15)))) z v11 v40)))
  let v44:=u (fun z=>qfR g v9 v20 z v43)
  let v45:=u (qcF g (u (fun z=>qzO g z (u (qzs g v23 v34)))) v10 v43)
  let v49:=u (fun z=>qP g (u (qps g v44 v37 v19)) z (u (qkg g v7 v45)))
  let v52:=u (fun z=>qjr g a2 z (u (fun z=>qlv g v45 v6 z (u (qtk g (u (qfo g v44 v37 v40)) a3)))))
  qkX g a5 (u (fun z=>qqH g z (u (fun z=>qkY g z v15 v11 v40)) v52 v49)) v32 (u (fun z=>qpb g z (u (fun z=>qK g (u (fun z=>qtK g (u16 g) z (u (fun z=>qkI g z v27 v15)))) z v52 v49)) v15))

private theorem qHZ: g.T 6 8 11 → g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (qzn g a4)
  let v3:=u (fun z=>qHY g z a0 a1 a2 a3 a4)
  let v8:=u (fun z=>qvy g z (u (qnS g (u (fun z=>qBS g z v3 v2)) a1)))
  qoZ g (u (fun z=>qbD g v2 (u (fun z=>qhm g z v3 (u17 g))) z (u (fun z=>qCZ g z v8 (u14 g))))) (u (fun z=>quP g (u (fun z=>quH g z v2 v3)) z v8)) a0

private theorem qIa: g.F 3 4 7 → g.T 5 6 8 → g.T 7 8 10 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v4:=u (qnS g (u (fun z=>qBS g z a0 a3)) a2)
  qbD g a3 (u (fun z=>qhm g z a0 (u17 g))) (u (fun z=>qeY g z a1 (u (fun z=>qBO g z v4)))) (u (fun z=>qCZ g z (u (fun z=>qvy g z v4)) (u14 g)))

set_option maxHeartbeats 1000000 in
private theorem qIb: g.F 4 5 6 → g.F 3 4 5 → g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v2:=u (qAT g a5)
  let v3:=u (qzn g a5)
  let v4:=u (fun z=>qHZ g z a2 a3 a4 a5)
  let v6:=u (fun z=>qIa g z (u (fun z=>qzE g z v4)) a2 v3)
  let v7:=u (qBL g v6)
  let v9:=u (qvy g (u (fun z=>qAl g v2 z v7)))
  let v11:=u (fun z=>qmo g (u (fun z=>qbu g v3 a1 z (u18 g))) z v9)
  let v15:=u (fun z=>qtf g a5 z (u (fun z=>qBv g z v4)))
  let v16:=u (fun z=>qCg g z v4)
  let v17:=u (fun z=>qvv g z v2 v7)
  let v21:=u (fun z=>qjP g v15 v17 z (u (fun z=>qAQ g z a4)))
  let v26:=u (qnj g v3 a1 a0)
  let v32:=u (qlv g (u (qpQ g v15 v17 v16)) (u (qCL g a4)) (u (qjr g a2 (u (qn g v26 v21 v11)))))
  qld g a5 (u (fun z=>qbz g (u (fun z=>qzM g z a4)) z (u (fun z=>qhl g z (u (fun z=>qgR g v26 (u (fun z=>qDa g z v17 v15)) z (u (fun z=>qpu g (u (fun z=>qtG g a2 z (u (qdS g v26 v21 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v9)))))))) z v32)))) (u (qul g a5)) (u (fun z=>qcq g z a3 v32)))) v11)) (u (fun z=>qi g z v6 (u (fun z=>qoP g (u (fun z=>qcW g v3 (u (fun z=>qff g a1 z a0)) z v16)) v21 z (u (fun z=>qtk g z a3 v32)))))) a1

set_option maxHeartbeats 1000000 in
private theorem qIc: g.F 3 4 5 → g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3 a4=>
  let v2:=u (qzn g a4)
  let v4:=u (fun z=>qHZ g z a1 a2 a3 a4)
  let v6:=u (fun z=>qtf g a4 z (u (fun z=>qBv g z v4)))
  let v7:=u (fun z=>qAQ g z a3)
  let v8:=u (qAT g a4)
  let v9:=u (fun z=>qzE g z v4)
  let v10:=u (fun z=>qIa g z v9 a1 v2)
  let v11:=u (qBL g v10)
  let v12:=u (fun z=>qvv g z v8 v11)
  let v13:=u (fun z=>qjP g v6 v12 z v7)
  let v18:=u (qvy g (u (fun z=>qAl g v8 z v11)))
  let v23:=u (fun z=>qCg g z v4)
  let v24:=u (qpQ g v6 v12 v23)
  let v32:=u (qCF g (u (fun z=>qIb g z a0 a1 a2 a3 a4)))
  let v33:=u (fun z=>qlR g z (u (fun z=>qmK g z v9 (u (fun z=>qkG g v2 z v8)) (u (fun z=>qhs g z a1 v18)))) v32 v23)
  let v35:=u (fun z=>qld g a4 v33 z a0)
  let v40:=u (fun z=>qcW g v2 (u (fun z=>qdZ g v35 z (u22 g))) z v23)
  let v42:=u (fun z=>qP g (u (qps g (u (fun z=>qfR g v2 a0 z (u (fun z=>qgX g v32 z v23)))) (u (fun z=>qCf g z (u (fun z=>qEs g z v2)) (u (fun z=>quQ g v13 z v4)))) (u (fun z=>qhY g v10 z (u (fun z=>qDc g z v18)))))) z (u (qkg g v7 v24)))
  let v47:=u (fun z=>qjr g a1 z (u (fun z=>qlv g v24 (u (qCL g a3)) z (u (qtk g (u (qoP g v40 v13 (u (qi g v35 v10)))) a2)))))
  qpb g (u (qjK g v33 (u (fun z=>qbM g z (u (fun z=>qmo g (u (fun z=>qbu g v2 a0 z (u18 g))) z v18)) v47 v42)) (u (fun z=>qeq g (u (qzg g a4)) z v10)))) (u (fun z=>qK g (u (fun z=>qAs g z (u (fun z=>qCo g z v40 v13)))) z v47 v42)) v18

set_option maxHeartbeats 1000000 in
private theorem qId: g.T 7 8 10 → g.T 11 12 13 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2 a3=>
  let v5:=u (fun z=>qAQ g z a2)
  let v10:=u (qAT g a3)
  let v12:=u (fun z=>qHZ g z a0 a1 a2 a3)
  let v15:=u (fun z=>qCg g z v12)
  let v16:=u (fun z=>qtf g a3 z (u (fun z=>qBv g z v12)))
  let v18:=u (qBL g (u (fun z=>qIa g z (u (fun z=>qzE g z v12)) a0 (u (qzn g a3)))))
  let v20:=u (fun z=>qvv g z v10 v18)
  let v21:=u (qvy g (u (fun z=>qAl g v10 z v18)))
  let v22:=u (fun z=>qjP g v16 v20 z v5)
  let v23:=u (qpQ g v16 v20 v15)
  let v27:=u (fun z=>qIc g z a0 a1 a2 a3)
  let v31:=u (fun z=>qbn g (u12 g) (u (qAE g v27)) z v15)
  let v32:=u (qjQ g v31 v22 (u (qdk g v27 (u17 g))))
  let v38:=u (fun z=>qP g (u (qdS g v31 v22 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v21)))))) z (u (qkg g v5 v23)))
  let v42:=u (fun z=>qjr g a0 z (u (fun z=>qlv g v23 (u (qCL g a2)) z (u (qtk g v32 a1)))))
  qpb g (u (qkX g a3 (u (fun z=>qqH g z (u (fun z=>qkY g z v21 v10 (u (fun z=>qcM g z v32 a1)))) v42 v38)) (u (fun z=>qim g z v27 (u17 g))))) (u (fun z=>qK g (u (fun z=>qAX g (u (fun z=>qoB g (u (qzg g a3)) z (u (fun z=>qzB g z (u (qAw g a3)) (u14 g))))) z (u (fun z=>qrY g z (u (qpI g (u (fun z=>qCB g z a2)) (u12 g) (u (fun z=>qfU g v27 z (u (quB g v31 v22)))))) v21)))) z v42 v38)) v21

private theorem qIe: g.F 7 8 10 → g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1 a2=>
  let v2:=u (fun z=>qCB g z a1)
  let v5:=u (qzn g a2)
  let v9:=u (fun z=>qoM g z (u0 g) (u14 g) a0)
  let v11:=u (fun z=>qtH g a2 z (u (fun z=>qpG g v2 z (u14 g) a0)))
  let v15:=u (fun z=>quH g z v5 (u (fun z=>qBL g z (u (fun z=>qlY g v2 (u (qAT g a2)) z a0)))))
  qCg g (u (qlR g v11 v15 v9)) (u (qoZ g (u (fun z=>qnj g v5 (u (fun z=>qFO g a0 z v5)) z v9)) (u (qfs g v15 (u (fun z=>qbz g (u (fun z=>qzM g z a1)) v11 z (u (fun z=>qqn g (u14 g) z a0))))))))

private theorem qIf: g.F 9 10 11 → g.T 0 1 2 → False:= fun a0 a1=>
  let v2:=u (qzn g a1)
  let v3:=u (fun z=>qIe g z a0 a1)
  let v5:=u (fun z=>qAz g z (u (fun z=>qId g v3 z a0 a1)))
  let v9:=u (fun z=>qBL g z (u (qAl g (u (qAT g a1)) v5)))
  qzs g (u (fun z=>qIa g v9 z v3 v2)) (u (fun z=>qtH g a1 z (u (fun z=>qzP g v5 z (u14 g))))) (u (fun z=>quH g z v2 v9))

set_option maxHeartbeats 1000000 in
private theorem qIg: g.F 3 4 7 → g.T 0 1 2 → False:= fun a0 a1=>
  let v4:=u (fun z=>qIf g z a1)
  let v7:=u (fun z=>qU g z (u0 g) v4)
  let v8:=u (fun z=>qDb g z v4)
  let v9:=u (qzn g a1)
  let v11:=u (fun z=>qBS g z a0 v9)
  let v13:=u (fun z=>qkp g z a0 (u22 g))
  let v15:=u (qyY g v11)
  let v17:=u (fun z=>qnS g v11 z v8)
  let v18:=u (fun z=>qnj g v9 (u (fun z=>qhm g z a0 (u17 g))) z (u (fun z=>qcl g z (u0 g) v4)))
  let v19:=u (qcW g v9 v13 v7)
  let v24:=u (qzA g v18)
  let v33:=u (fun z=>qlQ g z (u (fun z=>quH g z v9 a0)) (u (fun z=>qoZ g v18 z (u (qCg g v19)))) (u (fun z=>qgD g (u (fun z=>qCW g z v11)) z v8)))
  let v34:=u (fun z=>qbb g (u0 g) z v24 (u (fun z=>qcM g v15 z (u (qAz g (u (qzy g (u (qeb g v9 a0 (u (fun z=>qjx g z (u (qDM g)) v4)))))))))))
  qjB g v11 (u (fun z=>qzR g (u (fun z=>qzm g z (u (qsv g v15 (u (qBH g v19 v24)))) (u (qpE g v33 v34 (u (qAg g (u (fun z=>qAU g z v17 (u (qiP g v9 v13 v7)))))))))) z v19)) (u (fun z=>qsI g (u (qAu g v17)) z (u (fun z=>qCR g v34 z v33))))

set_option maxHeartbeats 1000000 in
private theorem qIh: g.F 2 5 6 → g.F 5 6 8 → g.F 7 8 10 → g.T 0 1 2 → False:= fun a0 a1 a2 a3=>
  let v2:=u (qzn g a3)
  let v3:=u (fun z=>qIf g z a3)
  let v5:=u (fun z=>qFO g a2 z v2)
  let v8:=u (fun z=>qU g z (u0 g) v3)
  let v9:=u (qAT g a3)
  let v10:=u (fun z=>qIg g z a3)
  let v11:=u (qBL g v10)
  let v15:=u (qAg g (u (fun z=>qwC g z v8 (u (qCV g (u (quu g v9 v11)))) a2)))
  let v17:=u (fun z=>qlY g z v9 v11 a2)
  let v24:=u (fun z=>qdZ g (u (fun z=>qld g a3 (u (fun z=>qzs g a1 z a0)) z v5)) z (u22 g))
  let v26:=u (fun z=>qlJ g z (u (fun z=>qeq g (u (qzg g a3)) z v10)) v24 v8)
  let v27:=u (fun z=>qnc g v26 v17 z v15)
  let v28:=u (qzZ g v17 v26)
  qbW g (u (fun z=>qCG g z v24 v2)) (u (fun z=>qx g a0 a1 z (u (fun z=>qgI g (u (qvd g (u0 g) v27)) z (u (qlZ g v15 v28)))))) (u (fun z=>qlB g (u (qM g v9 v11 a2)) v28 z (u (qtk g (u (qbb g (u0 g) v27 (u (qzA g (u (fun z=>qnj g v2 v5 z (u (fun z=>qcl g z (u0 g) v3)))))))) (u (qAz g (u (fun z=>qAl g v9 z v11))))))))

set_option maxHeartbeats 1000000 in
private theorem qIi: g.T 2 5 6 → g.F 7 8 10 → g.T 0 1 2 → False:= fun a0 a1 a2=>
  let v2:=u (qzn g a2)
  let v3:=u (fun z=>qIf g z a2)
  let v5:=u (fun z=>qFO g a1 z v2)
  let v9:=u (qAT g a2)
  let v11:=u (qBL g (u (fun z=>qIg g z a2)))
  let v15:=u (qAg g (u (fun z=>qwC g z (u (fun z=>qU g z (u0 g) v3)) (u (qCV g (u (quu g v9 v11)))) a1)))
  let v18:=u (fun z=>qlY g z v9 v11 a1)
  let v20:=u (qAz g (u (fun z=>qAl g v9 z v11)))
  let v21:=u (fun z=>qEs g z v2)
  let v23:=u (fun z=>qur g z a0)
  let v25:=u (fun z=>qbQ g v23 z v21)
  let v26:=u (fun z=>qnc g v25 v18 z v15)
  let v27:=u (qzZ g v18 v25)
  let v30:=u (qbb g (u0 g) v26 (u (qzA g (u (fun z=>qnj g v2 v5 z (u (fun z=>qcl g z (u0 g) v3)))))))
  qfh g (u (fun z=>qbu g v2 v5 z (u18 g))) (u (fun z=>cap g l12 l25 l58 l8c lce v23 (u (fun z=>qeX g z (u (quA g (u (fun z=>qBi g z (u (fun z=>qzO g z a0)) v21)) v26)) v9 (u (fun z=>qcM g z v30 v20)))) z (u (fun z=>qgI g (u (qvd g (u0 g) v26)) z (u (qlZ g v15 v27)))))) (u (fun z=>qlB g (u (qM g v9 v11 a1)) v27 z (u (qtk g v30 v20))))

private theorem qIj: g.F 7 8 10 → g.T 0 1 2 → False:= fun a0 a1=>
  let v1:=u (qAT g a1)
  let v3:=u (qBL g (u (fun z=>qIg g z a1)))
  let v6:=u (fun z=>qIf g z a1)
  let v10:=u (qzn g a1)
  let v14:=u (fun z=>qnj g v10 (u (fun z=>qFO g a0 z v10)) z (u (fun z=>qcl g z (u0 g) v6)))
  let v17:=u (fun z=>qIi g z a0 a1)
  let v20:=u (qoZ g v14 (u (fun z=>qIh g v17 z a0 a1)))
  qCR g (u (fun z=>qBG g v20 z (u0 g))) (u (fun z=>qtO g (u (fun z=>qoG g v17 (u (fun z=>qb g v14 z (u (fun z=>qCu g z v6)))) z (u (qAg g (u (fun z=>qwC g z (u (fun z=>qU g z (u0 g) v6)) (u (qCV g (u (quu g v1 v3)))) a0)))))) z v20)) (u (fun z=>qlY g z v1 v3 a0))

private theorem qIk: g.F 3 4 5 → g.T 5 6 8 → g.T 0 1 2 → False:= fun a0 a1 a2=>
  let v2:=u (qzn g a2)
  let v5:=u (fun z=>qIf g z a2)
  let v10:=u (fun z=>qcl g z (u0 g) v5)
  let v14:=u (fun z=>qCg g z (u (qoZ g (u (fun z=>qnj g v2 a0 z v10)) a1)))
  qld g a2 (u (fun z=>qlR g z (u (fun z=>qmK g z a1 (u (fun z=>qkG g v2 z (u (qAT g a2)))) (u (fun z=>qhs g z (u (fun z=>qIj g z a2)) (u (fun z=>qDb g z v5)))))) v10 v14)) (u (fun z=>qdZ g z (u (fun z=>qcW g v2 z (u (fun z=>qU g z (u0 g) v5)) v14)) (u22 g))) a0

private theorem qIl: g.F 8 10 14 → g.T 5 6 8 → g.T 0 1 2 → False:= fun a0 a1 a2=>
  let v5:=u (fun z=>qIf g z a2)
  let v7:=u (fun z=>qIk g z a1 a2)
  let v9:=u (qbn g (u12 g) (u (qAE g v7)) (u (fun z=>qcl g z (u0 g) v5)))
  let v10:=u (qCg g v9)
  let v19:=u (fun z=>qlG g a1 z (u (fun z=>qDb g z v5)))
  qlz g a2 (u (fun z=>cap g l12 l26 l68 l8a lae z (u (fun z=>qfS g z v10 (u (qAT g a2)) (u (fun z=>qfI g (u (fun z=>qIg g z a2)) z (u (qBH g v9 (u (qBq g (u (qdk g v7 (u17 g))))))))))) v19 a0)) (u (fun z=>qim g z v7 (u17 g))) (u (fun z=>qsC g z (u (fun z=>qkK g (u16 g) z v19 a0)) v10))

private theorem qIm: g.T 5 6 8 → g.T 0 1 2 → False:= fun a0 a1=>
  let v6:=u (fun z=>qIf g z a1)
  let v7:=u (fun z=>qcl g z (u0 g) v6)
  let v13:=u (fun z=>qIk g z a0 a1)
  let v16:=u (qbn g (u12 g) (u (qAE g v13)) v7)
  qot g (u (fun z=>qIj g z a1)) (u (fun z=>qIl g z a0 a1)) (u (qzZ g (u (fun z=>qcv g z v6 (u (qAT g a1)) (u (fun z=>qfI g (u (fun z=>qIg g z a1)) z (u (qBH g v16 (u (qBq g (u (qdk g v13 (u17 g))))))))))) (u (fun z=>qnJ g z (u (fun z=>qoB g (u (qzg g a1)) z (u (fun z=>qzB g z (u (qAw g a1)) (u14 g))))) (u (fun z=>qaF g z a0 (u (qCg g v16)))) v7))))

private theorem qIn: g.T 8 10 14 → g.T 0 1 2 → False:= fun a0 a1=>
  let v4:=u (fun z=>qIj g z a1)
  let v6:=u (fun z=>qIg g z a1)
  let v8:=u (fun z=>qIf g z a1)
  let v12:=u (qot g v4 a0)
  qzZ g (u (fun z=>qcv g z v8 (u (qAT g a1)) (u (fun z=>qfI g v6 z (u (qzW g a0 v4)))))) (u (fun z=>qil g z (u (fun z=>qeq g (u (qzg g a1)) z v6)) (u (fun z=>qAE g z (u (fun z=>qBJ g (u (fun z=>qIm g z a1)) z (u12 g))))) (u (fun z=>qaq g z (u (fun z=>quY g (u (fun z=>qEs g z (u (qzn g a1)))) z v12)) v8)))) v12

private theorem qIo: g.T 4 7 11 → g.T 0 1 2 → False:= fun a0 a1=>
  let v4:=u (fun z=>qBJ g (u (fun z=>qIm g z a1)) z (u12 g))
  let v6:=u (qzA g v4)
  let v7:=u (fun z=>qIf g z a1)
  let v9:=u (qAT g a1)
  let v10:=u (fun z=>qIg g z a1)
  let v11:=u (qBL g v10)
  let v18:=u (qzn g a1)
  let v20:=u (qfI g v10 a0)
  qaq g (u (fun z=>qfR g v18 (u (fun z=>qAE g z v4)) z (u (fun z=>qgX g (u (fun z=>qcl g z (u0 g) v7)) z (u (fun z=>qBH g z v6 v20)))))) (u (fun z=>qV g z (u (fun z=>qCf g z (u (fun z=>qEs g z v18)) (u (fun z=>qrA g (u (fun z=>qkZ g (u16 g) (u (fun z=>qU g z (u0 g) v7)) z (u (qCV g (u (quu g v9 v11)))))) z v6 v20)))) (u (fun z=>qbb g (u0 g) z v6 (u (fun z=>qcM g a0 z (u (qAz g (u (fun z=>qAl g v9 z v11)))))))))) v7

private theorem qIp: g.F 2 5 6 → g.T 0 1 2 → False:= fun a0 a1=>
  let v3:=u (fun z=>qIm g z a1)
  qCG g (u (fun z=>qgD g z (u (fun z=>qos g a0 v3 z (u (fun z=>qIn g z a1)))) (u (fun z=>qDb g z (u (fun z=>qIf g z a1)))))) (u (fun z=>qdZ g (u (fun z=>qld g a1 (u (fun z=>qzs g v3 z a0)) z (u (fun z=>qAE g z (u (fun z=>qBJ g v3 z (u12 g))))))) z (u22 g))) (u (qzn g a1))

private theorem qIq: g.T 0 1 2 → False:= fun a0=>
  let v2:=u (qzn g a0)
  let v5:=u (fun z=>qIf g z a0)
  let v9:=u (fun z=>qAE g z (u (fun z=>qBJ g (u (fun z=>qIm g z a0)) z (u12 g))))
  let v14:=u (fun z=>qIp g z a0)
  qDh g (u (qfR g v2 v9 (u (fun z=>qaq g z (u (fun z=>qBi g z (u (fun z=>qzO g z v14)) (u (fun z=>qEs g z v2)))) v5)))) (u (fun z=>qeX g (u (fun z=>cap g l12 l25 l58 l8a lae (u (fun z=>qur g z v14)) z (u (fun z=>qmo g (u (fun z=>qbu g v2 v9 z (u18 g))) z (u (fun z=>qDb g z v5)))) (u (fun z=>qIn g z a0)))) z (u (qAT g a0)) (u (fun z=>qIo g z a0))))
private theorem u4: g.F 0 1 2:=u (qIq g)

private theorem qIr: g.T 9 10 12 → g.F 12 13 15 → g.T 8 10 14 → g.F 5 6 10 → g.F 4 11 12 → g.F 2 4 8 → g.T 4 6 10 → g.T 2 9 10 → g.F 4 7 8 → g.T 5 9 15 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v4:=u (qrI g a9 a3 (u (fun z=>qzz g (u (qtX g (u (fun z=>qjR g a7 a0 z a4)))) z a6)))
  qph g a7 a10 (u (fun z=>qfu g z (u (fork g l29 l9a lac l24 l48 l8c a7 a0 a5)) (u (fun z=>qlB g a2 v4 z a1)))) (u (fun z=>qeu g a8 z (u (fun z=>qot g z a2 v4))))

private theorem qIs: g.T 6 9 14 → g.T 2 6 10 → g.F 5 8 10 → g.F 4 11 12 → g.T 2 6 8 → g.T 5 6 9 → False:= fun a0 a1 a2 a3 a4 a5=>
  qAo g (u (fun z=>qjT g a1 z (u (fun z=>qtX g z (u (fun z=>p20 g l45 l5b lbd (u (qta g a4 (u (qCg g a0)) (u12 g))) z (u (fun z=>qyZ g z a5 a0)))))) a3)) (u (qjr g (u (qoM g a5 (u0 g) (u14 g))) (u (qn g a5 (u (fun z=>qhP g z a0 (u (fun z=>qAQ g z (u (qcl g a5 (u0 g))))))) a2)))) a0

private theorem qIt: g.F 1 2 5 → g.F 2 5 6 → g.T 4 5 8 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v4:=u (qhn g (u4 g) a0 a1)
  let v5:=u (qqt g (u4 g) a0 a1)
  let v6:=u (fun z=>qsk g (u4 g) a0 z (u18 g))
  let v7:=u (fun z=>qjy g a0 z a1)
  let v8:=u (qDl g v4)
  let v9:=u (fun z=>qCZ g v4 z (u14 g))
  let v16:=u (qvy g v9)
  let v25:=u (fun z=>qlK g (u4 g) v7 z (u (fun z=>qIs g z (u (qkW g (u (fun z=>qzC g z (u (qcl g v5 (u0 g))))) (u4 g) v7)) (u (fun z=>qmo g a2 z v16)) (u (fun z=>qns g (u (qjc g v6 v8 a3)) z (u (qAz g v9)))) (u (qrD g a1 v6)) v5)))
  qpb g (u (fun z=>qnM g v25 a3 z (u (qAI g (u (fun z=>qnS g z (u (qoM g v5 (u0 g) (u14 g))) v16)))))) (u (qeU g v25 (u0 g) (u (fun z=>qAs g z (u (fun z=>qrN g a2 z v8)))))) v16

private theorem qIu: g.F 6 9 14 → g.T 5 6 9 → g.F 4 7 11 → g.T 3 4 7 → g.F 5 8 10 → g.T 7 8 10 → g.T 11 12 13 → g.T 1 2 5 → g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v5:=u (fun z=>qCF g z a1)
  let v7:=u (qDl g (u (qbD g a9 a10 v5)))
  let v9:=u (fun z=>qrk g z (u0 g) (u (fun z=>qqI g a7 z v7)) a4)
  let v11:=u (qcl g a1 (u0 g))
  let v12:=u (fun z=>qCB g z v11)
  let v17:=u (fun z=>qum g z a1)
  let v24:=u (fun z=>qgc g (u (fun z=>qqk g z (u (fun z=>qeq g z (u (fun z=>qdH g (u (fun z=>qlK g (u4 g) z v9 a0)) z a10 v5)) a3)) (u (fun z=>qep g z (u (fun z=>qe g v12 (u (fun z=>qrL g a9 z (u12 g))) z a4)) v7)) v17)) v9 z (u (fun z=>qAQ g z v11)))
  qlv g (u (qwg g (u17 g) a0 a3 v17 v5 a7 (u4 g) (u18 g) a9 (u0 g) v12)) (u (qCL g v11)) (u (qjr g a5 (u (qn g a1 v24 a4)))) (u (qtk g (u (qoP g (u (fun z=>qcW g a9 a8 z a0)) v24 a2)) a6))

private theorem qIv: g.T 5 6 9 → g.F 4 7 11 → g.T 3 4 7 → g.F 6 8 10 → g.F 5 8 10 → g.T 7 8 10 → g.T 11 12 13 → g.T 1 2 5 → g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v4:=u (fun z=>qrL g a9 z (u12 g))
  let v8:=u (fun z=>qCF g z a0)
  let v10:=u (qcl g a0 (u0 g))
  let v14:=u (fun z=>qCB g z v10)
  let v19:=u (fun z=>qIu g z a0 a1 a2 a4 a5 a6 a7 a8 a9 a10)
  let v20:=u (qCg g v19)
  let v27:=u (qjr g a5 (u (qn g a0 (u (fun z=>qhP g z v19 (u (fun z=>qAQ g z v10)))) a4)))
  let v29:=u (fun z=>qHa g (u (fun z=>qfJ g a7 z (u (fun z=>qyZ g z a0 v19)))) z (u (fun z=>qAo g z v27 v19)) v27 (u (fun z=>qfD g (u (qX g (u (fun z=>qkT g v14 (u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z v4 (u14 g))))))) z a3)) v20 a10)) z a6)) v14 (u4 g))
  qqk g (u (fun z=>qrz g (u (fun z=>qzC g z v10)) z (u (fun z=>qdR g v29 z v20)) a3)) (u (fun z=>qeq g z (u (fun z=>qdH g v29 z a10 v8)) a2)) (u (fun z=>qep g z (u (fun z=>qe g v14 v4 z a4)) (u (qDl g (u (qbD g a9 a10 v8)))))) (u (fun z=>qum g z a0))

private theorem qIw: g.F 8 10 11 → g.F 2 5 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3=>
  let v2:=u (fun z=>qvy g z a0)
  qeY g (u (fun z=>qbD g a2 a3 z (u (fun z=>qCZ g z v2 (u14 g))))) (u (fun z=>quP g a1 z v2)) (u (fun z=>qBO g z a0))

set_option maxHeartbeats 1000000 in
private theorem qIx: g.F 6 8 11 → g.F 7 8 10 → g.T 11 12 13 → g.F 2 5 6 → g.F 3 4 6 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v4:=u (fun z=>qoM g z (u0 g) (u14 g) a1)
  let v8:=u (fun z=>qCg g z a0)
  let v11:=u (fun z=>qcW g a5 a4 z v8)
  let v15:=u (qU g v11 (u0 g))
  let v16:=u (fun z=>qlg g v11 (u0 g) z a1)
  let v18:=u (fun z=>qCB g z v15)
  let v26:=u (fun z=>qnQ g (u (fun z=>qlK g (u4 g) z (u (fun z=>qqc g a3 z v4)) v8)) (u (fun z=>qCn g z v18 a1)) z (u (fun z=>qBL g z v16)))
  let v35:=u (qlv g (u (qwd g v8 (u (fun z=>qEs g z a5)) v4)) (u (fun z=>qBG g a0 z (u0 g))) (u (qeZ g (u (qph g v18 a5 (u (fun z=>qjn g v26 z (u (qyV g v16)))))) (u (fun z=>qAU g z a1 (u (fun z=>qoR g a3 v4 z (u (fun z=>qAQ g z v15)))))))))
  qCb g (u (fun z=>qkJ g (u (fun z=>qey g (u (fun z=>qrL g a5 z (u12 g))) z v4 v8)) z (u (qsf g (u (fun z=>fork g l02 l25 l57 l01 l13 l37 (u (fun z=>qgy g z a3 v4 v8)) (u (fun z=>qpG g v18 z (u14 g) a1)) z (u (fun z=>qzv g z (u (fun z=>qH g v18 (u (fun z=>qkG g a5 z (u (fun z=>qua g z v16)))) z a1)))))) v26)) (u (fun z=>qcq g z a2 v35)))) (u (fun z=>qkS g z v35 a0 (u (qyR g v16)))) a3

private theorem qIy: g.F 3 4 7 → g.T 6 9 14 → g.T 3 5 8 → g.F 10 12 14 → g.T 5 8 11 → g.F 2 9 10 → g.F 6 7 11 → g.T 8 10 13 → g.T 11 12 13 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v3:=u (qjo g a2 a4 a0)
  let v6:=u (fun z=>qbb g (u0 g) z a6 (u (fun z=>qcM g v3 z a8)))
  qzR g (u (fun z=>qzm g z (u (qsv g v3 (u (qBH g a1 a6)))) (u (qpE g a5 v6 a3)))) (u (fun z=>qjB g (u (fun z=>qBS g z a0 a9)) z (u (fun z=>qsI g a7 z (u (fun z=>qCR g v6 z a5)))))) a1

private theorem qIz: g.F 9 10 12 → g.F 0 1 3 → g.F 10 12 14 → g.F 1 3 5 → g.F 2 9 10 → g.F 2 5 9 → False:= fun a0 a1 a2 a3 a4 a5=>
  qiB g (u (qiF g (u (fun z=>qnZ g z a4 a0 a2)) a1 a3)) (u (fun z=>qlC g a5 z a0 a2)) (u (qCB g a4))

private theorem qIA: g.T 10 14 15 → g.F 12 13 15 → g.T 7 8 12 → g.F 10 12 14 → g.T 8 10 14 → g.F 5 6 8 → g.F 2 5 6 → g.T 4 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  qx g a6 a5 (u (fun z=>qbW g a7 z (u (fun z=>qlB g a4 a0 z a1)))) (u (fun z=>qgI g a2 z (u (qlZ g a3 a0))))

private theorem qIB: g.F 11 12 13 → g.F 10 11 12 → g.F 3 4 6 → g.F 2 3 4 → False:= fun a0 a1 a2 a3=>
  qcW g a3 a2 (u (fun z=>qU g z (u0 g) (u (fun z=>qBt g a0 z a1)))) (u (fun z=>qzx g z (u (fun z=>qAz g z a0))))

set_option maxHeartbeats 1000000 in
private theorem qIC: g.T 9 10 11 → g.F 2 5 6 → g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4=>
  let v4:=u (fun z=>qIw g z a1 a3 a4)
  let v6:=u (fun z=>qIB g z (u (qBb g v4)) a2 a3)
  let v7:=u (fun z=>qCG g z a2 a3)
  let v8:=u (fun z=>qgD g v7 z v4)
  let v10:=u (fun z=>qEs g z a3)
  let v11:=u (fun z=>qU g z (u0 g) a0)
  let v13:=u (qcW g a3 a2 v11)
  let v14:=u (fun z=>qnj g a3 a4 z (u (fun z=>qcl g z (u0 g) a0)))
  let v17:=u (qzA g v14)
  let v18:=u (fun z=>qoZ g v14 z (u (qCg g v13)))
  let v21:=u (fun z=>qlQ g z a1 v18 v8)
  let v24:=u (fun z=>qvg g z (u (fun z=>qCI g z v18 (u (fun z=>qrL g a3 z (u12 g))))))
  let v26:=u (fun z=>qBk g z (u4 g) v21)
  let v27:=u (qAg g (u (qrB g a1 v18 v8)))
  let v31:=u (fun z=>qeq g z (u (fun z=>qlJ g v26 z a2 v11)) (u (fun z=>qIy g z v13 (u (fun z=>qqg g v26 v24 z (u18 g))) v27 (u (qzq g (u (fun z=>qfs g a1 z v18)))) v21 v17 (u (fun z=>qAb g z v8 v13)) v6 a3)))
  let v32:=u (fun z=>qIz g z v31 v27 v24 v21 v10)
  let v36:=u (fun z=>qIA g z (u (qtk g (u (qbb g (u0 g) v32 v17)) v6)) (u (qvd g (u0 g) v32)) v27 (u (qos g a1 v18 v8)) v18 a1 v7)
  qiF g (u (fun z=>qBD g z v21 v36)) v31 v24 (u (fun z=>qiB g z (u (fun z=>quY g v10 z v36)) a0))

private theorem qID: g.T 6 9 14 → g.F 2 5 6 → g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4=>
  let v4:=u (fun z=>qIw g z a1 a3 a4)
  let v5:=u (fun z=>qgD g (u (fun z=>qCG g z a2 a3)) z v4)
  let v8:=u (fun z=>qlQ g (u (fun z=>qCB g z (u (fun z=>qIC g z a1 a2 a3 a4)))) a1 z v5)
  let v11:=u (fun z=>qbu g a3 a4 z (u18 g))
  let v12:=u (fun z=>qmo g v11 z v4)
  let v16:=u (qnj g a3 a4 (u (fun z=>qoZ g z v8 (u (qCg g a0)))))
  let v17:=u (qoM g v16 (u0 g) (u14 g))
  let v19:=u (fun z=>qIa g z v8 v17 a3)
  qIv g v16 (u (fun z=>qfI g v19 z (u (qzW g (u (qoH g v16 a0 v12)) v17)))) v19 v5 v12 v17 (u (fun z=>qIB g z (u (qBb g v4)) a2 a3)) (u (fun z=>qIt g z a1 v11 a3)) a2 a3 a4

private theorem qIE: g.F 4 5 6 → g.F 2 5 6 → g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4=>
  let v6:=u (fun z=>qIw g z a1 a3 a4)
  let v7:=u (fun z=>qgD g (u (fun z=>qCG g z a2 a3)) z v6)
  let v13:=u (fun z=>qbu g a3 a4 z (u18 g))
  let v14:=u (fun z=>qmo g v13 z v6)
  let v15:=u (fun z=>qIt g z a1 v13 a3)
  let v16:=u (qnj g a3 a4 a0)
  let v18:=u (qoM g v16 (u0 g) (u14 g))
  let v20:=u (fun z=>qIa g z (u (fun z=>qlQ g (u (fun z=>qCB g z (u (fun z=>qIC g z a1 a2 a3 a4)))) a1 z v7)) v18 a3)
  qdH g (u (fun z=>qlK g (u4 g) z (u (fun z=>qrk g z (u0 g) (u (fun z=>qqI g v15 z (u (qDl g (u (qbD g a3 a4 a0)))))) v14)) (u (fun z=>qID g z a1 a2 a3 a4)))) (u (fun z=>qcD g z v20 (u (fun z=>qIv g v16 z v20 v7 v14 v18 (u (fun z=>qIB g z (u (qBb g v6)) a2 a3)) v15 a2 a3 a4)))) a4 a0

private theorem qIF: g.T 4 7 11 → g.T 1 3 7 → g.T 3 4 7 → g.T 0 2 5 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4=>
  qpx g a3 (u (fun z=>qgl g z a1 (u (fun z=>qkt g a2 z a0)))) (u (fun z=>qcD g z a2 a0)) a4

set_option maxHeartbeats 1000000 in
private theorem qIG: g.F 2 5 6 → g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3=>
  let v3:=u (fun z=>qbu g a2 a3 z (u18 g))
  let v4:=u (fun z=>qEs g z a2)
  let v5:=u (fun z=>qIt g z a0 v3 a2)
  let v6:=u (fun z=>qIw g z a0 a2 a3)
  let v11:=u (fun z=>qIB g z (u (qBb g v6)) a1 a2)
  let v12:=u (fun z=>qIC g z a0 a1 a2 a3)
  let v13:=u (fun z=>qAQ g z v12)
  let v16:=u (fun z=>qlQ g (u (fun z=>qCB g z v12)) a0 z (u (fun z=>qgD g (u (fun z=>qCG g z a1 a2)) z v6)))
  let v17:=u (fun z=>qID g z a0 a1 a2 a3)
  let v19:=u (fun z=>qIE g z a0 a1 a2 a3)
  let v20:=u (qCF g v19)
  let v21:=u (qoZ g v19 v16)
  let v23:=u (fun z=>qoR g a0 v20 z v13)
  let v24:=u (qwd g v17 v4 v20)
  let v28:=u (fun z=>qIx g v21 z v11 a0 a1 a2)
  let v29:=u (fun z=>qlK g (u4 g) z (u (fun z=>qqc g a0 z v20)) v17)
  let v31:=u (qkg g v13 v24)
  let v34:=u (fun z=>qIa g z v16 v28 a2)
  let v37:=u (fun z=>qhY g v34 z (u (fun z=>qDc g z v6)))
  let v44:=u (fun z=>qjr g v28 z (u (fun z=>qlv g v24 (u (qCL g v12)) z (u (qtk g (u (qoP g (u (fun z=>qcW g a2 a1 z v17)) v23 (u (fun z=>qIF g z (u (fun z=>qtu g v29 (u (fun z=>qBv g z v21)) z (u (fun z=>qhs g z v28 v6)))) v34 (u (fun z=>qgy g z a0 v20 v17)) a3)))) v11)))))
  qqI g v5 (u (fun z=>qbM g z (u (fun z=>qmo g v3 z v6)) v44 (u (fun z=>qP g (u (qps g (u (fun z=>qfR g a2 a3 z (u (fun z=>qgX g v20 z v17)))) (u (fun z=>qCf g z v4 (u (fun z=>quQ g v23 z v21)))) v37)) z v31)))) (u (fun z=>qDO g z v23 v37 v34 v31 v5 v6 v20 v29 a3 v44))

set_option maxHeartbeats 1000000 in
private theorem qIH: g.F 3 4 6 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v4:=u (fun z=>qEs g z a1)
  let v6:=u (fun z=>qIG g z a0 a1 a2)
  let v9:=u (fun z=>qur g z v6)
  let v10:=u (quH g v6 a1)
  let v11:=u (qfy g (u12 g) v6)
  let v13:=u (fun z=>qsk g (u4 g) v9 z (u18 g))
  let v16:=u (qrp g (u4 g) v9 v4)
  let v17:=u (qBL g v10)
  let v19:=u (qBk g (u (fun z=>qbQ g v9 z v4)) (u4 g))
  let v20:=u (qDh g v16)
  let v21:=u (qgX g (u (qAh g v6)) v16)
  let v23:=u (qv g v19 a1 a0)
  let v26:=u (qzx g v21)
  let v27:=u (qCg g v21)
  let v29:=u (fun z=>qAs g z (u (fun z=>qrN g (u (fun z=>qbu g a1 a2 z (u18 g))) z v20)))
  let v30:=u (qAz g v26)
  let v31:=u (qvy g v26)
  let v33:=u (fun z=>qoZ g v11 z v27)
  let v35:=u (fun z=>qgD g (u (fun z=>qCG g z a0 a1)) z v31)
  let v36:=u (fun z=>qb g v11 z (u (fun z=>qhV g v27 z v31)))
  let v37:=u (fan g l59 l9e l56 l68 l8a lae v16 v33 v35)
  let v40:=u (fun z=>fan g l59 l9e l56 l6a lac lce v16 v36 z (u (qAg g (u (qjL g (u (qnm g (u4 g) v9 v4)) v33 v35)))))
  let v41:=u (cup g l46 l6a lac lcd v23 v40)
  let v44:=u (qtk g (u (qag g v23 v40 (u (fun z=>qfI g v10 z (u (qBH g v21 (u (qzA g v11)))))))) v30)
  let v45:=u (fun z=>qIr g z v44 v37 v36 (u (fun z=>qns g (u (qjc g v13 v20 a1)) z v30)) v29 v23 v19 v17 (u (qid g (u4 g) v9 v4)) a1)
  let v48:=u (qhz g (u (fun z=>qAm g z v45 v41)) (u4 g) v9)
  let v49:=u (fun z=>qwn g v4 v48 (u4 g) v36 v23 v13 v9 (u (fun z=>qzO g z v6)) v41 a1 z (u (fun z=>qlv g z v45 v41 v44)))
  qph g v19 a1 (u (fun z=>qfu g z (u (qsN g v48 (u (fun z=>qBQ g z v16 v41)) v29)) (u (fun z=>qlB g v37 v49 z v44)))) (u (fun z=>qeu g v17 z (u (fun z=>qot g z v37 v49))))

private theorem qII: g.F 9 10 12 → g.T 5 10 12 → g.F 12 13 15 → g.T 10 14 15 → g.F 10 12 13 → g.F 1 2 9 → g.F 1 2 5 → g.F 4 6 10 → g.T 3 4 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  qal g (u (qol g (u (fun z=>qlV g (u4 g) a5 z (u (fun z=>qlv g z a0 a4 a2)))) (u16 g) a7)) a3 (u (qcP g a8 (u (qli g (u (qhz g (u (fun z=>qAm g z a0 a4)) (u4 g) a6)) a1 (u16 g))))) a2

set_option maxHeartbeats 1000000 in
private theorem qIJ: g.F 1 2 5 → g.F 5 8 10 → g.F 5 6 8 → g.T 6 9 14 → g.T 3 4 6 → g.F 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v4:=u (qzx g a3)
  let v5:=u (qvy g v4)
  let v6:=u (qCg g a3)
  let v8:=u (fun z=>qpk g a4 z (u (fun z=>qhV g v6 z v5)))
  let v15:=u (fun z=>qEs g z a5)
  let v16:=u (fun z=>qbQ g a0 z v15)
  let v19:=u (qrp g (u4 g) a0 v15)
  let v20:=u (qBk g v16 (u4 g))
  let v22:=u (qrH g v20 (u16 g) (u (fun z=>qsC g a4 z v6)))
  let v27:=u (qDV g a0 a5 a2 (u (fun z=>qkI g z v22 v5)) v6 (u (qAI g (u (qBL g (u (fun z=>qkp g a4 z (u22 g))))))) a1 v5 (u4 g) (u16 g) (u18 g))
  let v30:=u (qjr g (u (qvj g v22)) v27)
  let v31:=u (fan g l59 l9f l58 l8a lae lef (u (qid g (u4 g) a0 v15)) a1 (u (fun z=>qvA g v22 z (u (qdB g a4 (u (qtd g (u (fun z=>qsk g (u4 g) a0 z (u18 g))) (u (qDh g v19)) (u16 g))))))))
  let v32:=u (qtk g (u (qoe g v22 v27 (u (qoi g a4 (u22 g))))) (u (qAz g v4)))
  let v36:=u (qcP g a4 (u (qgf g v20 (u (fun z=>qII g z (u (fun z=>qBQ g z v19 v30)) v32 v31 v30 v16 a0 v8 a4)) (u16 g))))
  qol g (u (fun z=>qlV g (u4 g) v16 z (u (fun z=>qsb g a3 z v36 v32)))) (u16 g) v8 (u (fun z=>qal g z v31 v36 v32))

private theorem qIK: g.T 8 10 14 → g.T 9 10 11 → g.T 7 8 10 → g.F 4 6 8 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (fun z=>qIH g z a4 a5)
  let v10:=u (qBk g (u (fun z=>qil g z (u (fun z=>qhd g z v3 (u22 g))) a5 (u (fun z=>qaq g z (u (fun z=>quY g (u (fun z=>qEs g z a4)) z (u (qot g a2 a0)))) a1)))) (u4 g))
  qdB g v3 (u (fork g l29 l9a lab l24 l46 l6b v10 a1 (u16 g))) (u (qvA g (u (qrH g v10 (u16 g) a3)) a0))

set_option maxHeartbeats 1000000 in
private theorem qIL: g.T 9 10 12 → g.T 7 8 10 → g.T 6 9 14 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4=>
  let v10:=u (fun z=>qIH g z a3 a4)
  let v13:=u (qCg g a2)
  let v14:=u (fun z=>qoZ g (u (qff g a4 v10)) z v13)
  let v16:=u (qzx g a2)
  let v17:=u (qvy g v16)
  let v18:=u (fun z=>qmo g (u (fun z=>qbu g a3 a4 z (u18 g))) z v17)
  let v20:=u (qur g (u (fun z=>qIJ g z v18 v14 a2 v10 a3)))
  let v31:=u (fun z=>qIK g z (u (fun z=>qCL g z a0)) a1 (u (fun z=>qsC g v10 z v13)) a3 a4)
  let v35:=u (fun z=>quO g z (u (fun z=>qdd g (u (fun z=>qpx g (u (fun z=>qAx g v14 z v20)) z (u (fun z=>qhd g z v10 (u22 g))) a4)) z (u (qzc g (u (fun z=>qzB g z (u (fun z=>qrL g a3 z (u12 g))) (u14 g))))))) (u (fun z=>qqo g z (u (fun z=>qos g v20 v14 z v31)) v17)))
  qcP g v10 (u (qgf g (u (qBk g v35 (u4 g))) a0 (u16 g))) (u (fun z=>qsb g a2 (u (qlV g (u4 g) v35 (u (fun z=>qeQ g z (u (fun z=>qfs g v20 z v14)) v18 v31)))) z (u (qtk g (u (qbb g (u0 g) a0 (u (qoi g v10 (u22 g))))) (u (qAz g v16))))))

private theorem qIM: g.T 8 10 12 → g.F 9 10 12 → g.T 7 8 10 → g.F 1 3 6 → g.F 2 5 8 → g.F 2 5 6 → g.F 5 8 10 → g.F 4 6 8 → g.T 8 10 11 → g.T 11 12 13 → g.T 4 5 6 → g.T 3 4 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v6:=u (qjr g a2 a0)
  let v9:=u (qrH g (u (qCR g a1 v6)) (u16 g) a7)
  let v12:=u (fun z=>quO g z a3 (u (fun z=>qqo g z v9 a8)))
  let v16:=u (fun z=>qlV g (u4 g) v12 z (u (fun z=>qlv g z a1 v6 (u (qtk g (u (qoe g v9 a0 (u (qoi g a11 (u22 g))))) a9)))))
  let v19:=u (qvA g v9 (u (qeQ g v16 a4 a6)))
  qqA g (u (fun z=>qrw g (u (fun z=>qAm g z a1 v6)) (u4 g) z (u (fun z=>qdV g z a8 a5 (u (fun z=>qsL g a10 z v19)))))) (u (qCp g v16)) a3 (u (fun z=>qao g z (u (qlX g (u (fun z=>qte g (u4 g) v12 z (u (qCV g (u (qvc g (u16 g) a7)))))) (u16 g) (u (fun z=>qdB g a11 z v19)))) a9))

private theorem qIN: g.F 8 10 12 → g.F 1 3 6 → g.F 2 5 8 → g.F 5 8 10 → g.F 4 6 8 → g.T 8 10 11 → False:= fun a0 a1 a2 a3 a4 a5=>
  quO g (u (fun z=>qte g (u4 g) z (u (fun z=>qit g z a2 a3 a0)) (u (qCV g (u (qvc g (u16 g) a4)))))) a1 (u (fun z=>qqo g z (u (fun z=>qbN g (u16 g) a4 z a0)) a5))

set_option maxHeartbeats 1000000 in
private theorem qIO: g.T 1 2 9 → g.T 6 9 14 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2 a3=>
  let v6:=u (qzx g a1)
  let v7:=u (qvy g v6)
  let v8:=u (fun z=>qIH g z a2 a3)
  let v9:=u (qCg g a1)
  let v10:=u (fun z=>qsC g v8 z v9)
  let v12:=u (fun z=>qmo g (u (fun z=>qbu g a2 a3 z (u18 g))) z v7)
  let v14:=u (fun z=>qoZ g (u (qff g a3 v8)) z v9)
  let v16:=u (qur g (u (fun z=>qIJ g z v12 v14 a1 v8 a2)))
  let v21:=u (fun z=>qhd g z v8 (u22 g))
  let v24:=u (fun z=>qdd g (u (fun z=>qpx g (u (fun z=>qAx g v14 z v16)) z v21 a3)) z (u (qzc g (u (fun z=>qzB g z (u (fun z=>qrL g a2 z (u12 g))) (u14 g))))))
  let v26:=u (qAg g (u (fun z=>qIN g z v24 (u (fun z=>qfs g v16 z v14)) v12 v10 v7)))
  let v29:=u (fun z=>qEs g z a2)
  let v31:=u (quO g a0 v24)
  let v32:=u (fun z=>qqo g v31 z v7)
  let v36:=u (fun z=>qaq g (u (qil g a0 v21 a3)) z (u (qCB g (u (fun z=>qrH g z (u16 g) v10 v32)))))
  let v37:=u (quY g v29 v36)
  let v38:=u (fun z=>qlC g v29 v36 z v26)
  qmq g v31 (u (fun z=>qx g v16 v14 z (u (fun z=>qgI g (u (qvd g (u0 g) v38)) z (u (qlZ g v26 v37)))))) (u (fun z=>qlB g (u (qkK g (u16 g) v10 v32)) v37 z (u (qtk g (u (qbb g (u0 g) v38 (u (qoi g v8 (u22 g))))) (u (qAz g v6))))))

private theorem qIP: g.T 6 9 14 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v6:=u (fun z=>qIH g z a1 a2)
  let v8:=u (qff g a2 v6)
  let v13:=u (qzx g a0)
  let v14:=u (qCg g a0)
  let v16:=u (qvy g v13)
  let v17:=u (fun z=>qoZ g v8 z v14)
  let v18:=u (fun z=>qsC g v6 z v14)
  let v19:=u (fun z=>qmo g (u (fun z=>qbu g a1 a2 z (u18 g))) z v16)
  let v21:=u (qur g (u (fun z=>qIJ g z v19 v17 a0 v6 a1)))
  let v23:=u (fun z=>qfs g v21 z v17)
  let v25:=u (fun z=>qdd g (u (fun z=>qpx g (u (fun z=>qAx g v17 z v21)) z (u (fun z=>qhd g z v6 (u22 g))) a2)) z (u (qzc g (u (fun z=>qzB g z (u (fun z=>qrL g a1 z (u12 g))) (u14 g))))))
  let v30:=u (qvj g (u (qrH g (u (qBk g (u (fun z=>qIO g z a0 a1 a2)) (u4 g))) (u16 g) v18)))
  qIM g (u (fun z=>qIN g z v25 v23 v19 v18 v16)) (u (fun z=>qIL g z v30 a0 a1 a2)) v30 v25 v23 v21 v19 v18 v16 (u (qAz g v13)) v8 v6

private theorem qIQ: g.F 5 6 8 → g.T 11 12 13 → g.F 9 10 12 → g.T 7 8 10 → g.F 1 3 6 → g.F 5 8 10 → g.T 8 10 11 → g.F 2 5 6 → g.T 4 5 6 → g.T 3 4 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v1:=u (fun z=>qfs g a7 z a0)
  let v2:=u (fun z=>qsC g a9 z (u (qzE g a0)))
  qIM g (u (fun z=>qIN g z a4 v1 a5 v2 a6)) a2 a3 a4 v1 a7 a5 v2 a6 a1 a8 a9

set_option maxHeartbeats 1000000 in
private theorem qIR: g.T 5 9 10 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v9:=u (fun z=>qIH g z a1 a2)
  let v11:=u (fun z=>qIP g z a1 a2)
  let v12:=u (qff g a2 v9)
  let v13:=u (qCF g v12)
  let v14:=u (fun z=>qEs g z a1)
  let v15:=u (fun z=>qgX g v13 z v11)
  let v17:=u (qur g (u (fun z=>qrp g (u4 g) z v14 v15)))
  let v18:=u (fun z=>qgy g z v17 v13 v11)
  let v22:=u (fun z=>qIw g z v17 a1 a2)
  let v25:=u (fun z=>qfR g a1 a2 z v15)
  let v26:=u (qvJ g v9)
  let v27:=u (qnO g (u16 g) v26 v11)
  let v31:=u (fun z=>qkp g v9 z (u22 g))
  let v33:=u (qlx g v25 a0 (u (qBL g v31)))
  let v34:=u (qaq g v25 a0)
  let v38:=u (qCL g v34)
  let v39:=u (fun z=>qBt g z v34 (u (qBb g v22)))
  let v41:=u (fun z=>qIQ g z v39 v38 v33 (u (fun z=>qdd g (u (fun z=>qpx g v18 z (u (fun z=>qhd g z v9 (u22 g))) a2)) z (u (qzc g (u (fun z=>qzB g z (u (fun z=>qrL g a1 z (u12 g))) (u14 g))))))) (u (fun z=>qmo g (u (fun z=>qbu g a1 a2 z (u18 g))) z v22)) v22 v17 v12 v9)
  let v43:=u (qoZ g v12 v41)
  let v49:=u (fun z=>qCf g z v14 (u (fun z=>quQ g (u (fun z=>qkZ g (u16 g) v26 z (u (fun z=>qAQ g z v34)))) z v43)))
  qlv g v27 v38 (u (qjr g v33 (u (qnt g v25 v49 (u (fun z=>qpb g (u (fun z=>qjU g v9 z (u (fun z=>qkK g (u16 g) z (u (qeY g v12 v41)) (u (fun z=>qot g v33 z (u (qCm g v27)))))))) z v22)))))) (u (qtk g (u (qfo g v25 v49 (u (fun z=>qIF g z (u (fun z=>qtu g (u (fun z=>qlK g (u4 g) z (u (fun z=>qdw g (u16 g) z v26)) v11)) (u (fun z=>qBv g z v43)) z (u (fun z=>qhs g z v33 v22)))) v31 v18 a2)))) v39))

private theorem qIS: g.F 6 8 11 → g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v4:=u (fun z=>qIH g z a1 a2)
  qkZ g (u16 g) (u (qvJ g v4)) (u (fun z=>quQ g z (u (qCf g (u (fun z=>qV g (u (fun z=>qIR g z a1 a2)) z (u (fun z=>qBG g a0 z (u0 g))))) (u (fun z=>qEs g z a1)))) a0)) (u (qCV g (u (qDg g (u (fun z=>qik g a1 a2 z (u (fun z=>qkj g (u (fun z=>qz g (u (qCF g (u (qff g a2 v4)))) z (u (fun z=>qIP g z a1 a2)))) z (u (fun z=>qDz g z a0)))))) (u (qBL g (u (fun z=>qkp g v4 z (u22 g)))))))))

set_option maxHeartbeats 1000000 in
private theorem qIT: g.F 2 3 4 → g.F 3 4 5 → False:= fun a0 a1=>
  let v6:=u (fun z=>qEs g z a0)
  let v10:=u (fun z=>qIH g z a0 a1)
  let v12:=u (qff g a1 v10)
  let v15:=u (qCF g v12)
  let v16:=u (fun z=>qIP g z a0 a1)
  let v19:=u (qCm g (u (qnO g (u16 g) (u (qvJ g v10)) v16)))
  let v21:=u (qur g (u (fun z=>qrp g (u4 g) z v6 (u (fun z=>qgX g v15 z v16)))))
  let v26:=u (fun z=>qIR g z a0 a1)
  let v29:=u (quO g (u (fun z=>qBk g z (u4 g) (u (fun z=>qrC g v6 z v26)))) (u (fun z=>qdd g (u (fun z=>qpx g (u (fun z=>qgy g z v21 v15 v16)) z (u (fun z=>qhd g z v10 (u22 g))) a1)) z (u (qzc g (u (fun z=>qzB g z (u (fun z=>qrL g a0 z (u12 g))) (u14 g))))))))
  let v30:=u (fun z=>qqo g v29 z (u (fun z=>qIw g z v21 a0 a1)))
  let v32:=u (fun z=>qoZ g v12 z (u (fun z=>qIS g z a0 a1)))
  let v37:=u (qAg g (u (qrB g v21 v32 v30)))
  let v39:=u (fun z=>qlC g v6 v26 z v37)
  qmq g v29 (u (fun z=>qx g v21 v32 z (u (fun z=>qgI g (u (qvd g (u0 g) v39)) z (u (qlZ g v37 v19)))))) (u (fun z=>qlB g (u (qos g v21 v32 v30)) v19 z (u (qtk g (u (qbb g (u0 g) v39 (u (qoi g v10 (u22 g))))) (u (qAz g (u (quP g v21 v32))))))))

private theorem qIU: g.F 2 5 9 → g.F 5 9 10 → g.T 9 10 12 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4=>
  let v4:=u (fun z=>qCL g z a2)
  let v8:=u (fun z=>qBJ g a3 z (u12 g))
  let v10:=u (qbb g (u0 g) a2 (u (qzA g v8)))
  let v16:=u (qzO g (u (fun z=>qBi g a1 z a0)))
  let v20:=u (qAz g (u (quP g v16 a3)))
  let v21:=u (fun z=>qcM g z v10 v20)
  let v30:=u (fun z=>qBe g (u (fun z=>qbk g (u (fun z=>qdN g (u (fun z=>qyU g z (u (fun z=>qaZ g z v4 a4 v21)) (u (fun z=>qyQ g z a3 v16)))) (u (qCD g (u (fun z=>qvZ g z a4 (u (fun z=>qyY g z v21)))) a1)) z (u (fun z=>qvU g z v8)))) z (u22 g))) z (u (fun z=>qBk g z (u4 g) (u (fun z=>qrC g a0 z a1)))))
  qos g v16 a3 (u (fun z=>qgD g v30 z (u (fun z=>qDb g z v4)))) (u (fun z=>qIA g (u (quY g a0 a1)) (u (qtk g v10 v20)) (u (qvd g (u0 g) a2)) (u (qDF g (u (qBu g a2)))) z a3 v16 v30))

private theorem qIV: g.F 5 9 10 → g.T 9 10 12 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3=>
  let v4:=u (fun z=>qCL g z a1)
  let v9:=u (qbb g (u0 g) a1 (u (qzA g (u (fun z=>qBJ g a2 z (u12 g))))))
  let v11:=u (fun z=>qEl g z (u (fun z=>qIU g z a0 a1 a2 a3)))
  let v12:=u (qwc g v11)
  let v16:=u (qvZ g (u (fun z=>qCD g z a0 v12)) a3)
  let v18:=u (qyY g v16)
  let v20:=u (qcM g v18 v9)
  qkl g (u4 g) v11 (u (fun z=>qct g z (u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z v12 (u14 g))))))) (u (fun z=>qnV g z (u0 g) v4)) (u (fun z=>qzx g z (u (fun z=>qAz g z v20)))))) (u (fun z=>qmR g z a0 (u (fun z=>qBN g z v20)) (u (fun z=>qAv g z (u (qet g v18 v9)) (u (qAu g (u (fun z=>qnS g v16 z (u (fun z=>qDb g z v4))))))))))

private theorem qIW: g.F 8 9 14 → g.F 2 5 9 → g.F 5 6 8 → False:= fun a0 a1 a2=>
  qrp g (u4 g) (u (fun z=>qur g z (u (fun z=>quP g z a2 a0)))) a1 (u (fun z=>qgX g (u (qBw g a2)) z (u (fun z=>qzx g z a0))))

private theorem qIX: g.F 1 2 5 → g.F 3 5 8 → g.F 2 5 9 → g.T 8 10 11 → False:= fun a0 a1 a2 a3=>
  qe g (u (qBk g (u (fun z=>qbQ g a0 z a2)) (u4 g))) (u (qwc g a0)) a1 (u (fun z=>qfz g (u (fun z=>qsk g (u4 g) a0 z (u18 g))) z a3))

set_option maxHeartbeats 1000000 in
private theorem qIY: g.T 9 10 12 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2=>
  let v5:=u (fun z=>qBJ g a1 z (u12 g))
  let v9:=u (fun z=>qCL g z a0)
  let v11:=u (qbb g (u0 g) a0 (u (qzA g v5)))
  let v13:=u (fun z=>qDb g z v9)
  let v14:=u (fun z=>qIV g z a0 a1 a2)
  let v15:=u (fun z=>qdp g z v14 v9)
  let v18:=u (qAz g (u (fun z=>qIW g z v15 a1)))
  let v19:=u (fun z=>qcM g z v11 v18)
  let v21:=u (fun z=>qjo g z (u (quA g v14 a0)) a2 v19)
  let v22:=u (fun z=>qaZ g z v9 a2 v19)
  let v24:=u (qur g (u (fun z=>qIX g z v21 v15 v13)))
  let v25:=u (fun z=>qyQ g z a1 v24)
  let v29:=u (fun z=>qBk g z (u4 g) (u (fun z=>qkx g v25 z v22)))
  let v35:=u (fun z=>qBe g (u (fun z=>qbk g (u (fun z=>qdN g (u (fun z=>qyU g z v22 v25)) (u (qCI g (u (qvg g (u (fun z=>qqg g v29 z v21 (u18 g))))) a1)) z (u (fun z=>qvU g z v5)))) z (u22 g))) z v29)
  qos g v24 a1 (u (fun z=>qgD g v35 z v13)) (u (fun z=>qIA g (u (fun z=>qDw g v22 z v25)) (u (qtk g v11 v18)) (u (qvd g (u0 g) a0)) (u (qDF g (u (qBu g a0)))) z a1 v24 v35))

private theorem qIZ: g.F 3 9 10 → g.T 2 3 5 → g.F 2 5 6 → g.T 8 10 11 → g.F 9 10 12 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (fun z=>qyQ g z a5 a2)
  qBe g (u (fun z=>qbk g (u (fun z=>qdN g (u (fun z=>qyU g z a0 v3)) a1 z (u (fun z=>qvU g z (u (fun z=>qBJ g a5 z (u12 g))))))) z (u22 g))) (u (fun z=>qgD g z (u (fun z=>qrB g a2 a5 z (u (fun z=>qAg g z (u (qqe g v3 a0 a4)))))) a3)) (u (fun z=>qBk g z (u4 g) (u (fun z=>qkx g v3 z a0))))

private theorem qJa: g.F 2 9 10 → g.T 7 8 10 → g.T 4 7 11 → g.F 2 5 6 → g.T 8 10 11 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v3:=u (fun z=>qnS g z a1 a4)
  let v6:=u (fun z=>qBJ g a5 z (u12 g))
  let v10:=u (fun z=>qBk g z (u4 g) a0)
  qDQ g (u (qfF g (u (fun z=>qvu g v10 z v3)) a2)) a6 a3 (u (fun z=>qyQ g z a5 a3)) (u (fun z=>qmo g (u (fun z=>qoj g v10 (u (fun z=>qvU g z v6)) z (u18 g))) z a4)) v3 a4 (u (qBw g a5)) (u (qzA g v6)) (u4 g) (u (fun z=>qjr g a1 z (u (fun z=>qCR g (u (fun z=>qIY g z a5 a6)) z a0))))

private theorem qJb: g.T 1 2 9 → g.F 8 10 12 → g.F 4 7 8 → g.T 4 7 11 → g.F 2 5 6 → g.T 8 10 11 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v4:=u (fun z=>qBJ g a6 z (u12 g))
  qDQ g (u (qfF g (u (fun z=>qvu g a0 z a2)) a3)) a7 a4 (u (fun z=>qyQ g z a6 a4)) (u (fun z=>qmo g (u (fun z=>qoj g a0 (u (fun z=>qvU g z v4)) z (u18 g))) z a5)) a2 a5 (u (qBw g a6)) (u (qzA g v4)) (u4 g) a1

set_option maxHeartbeats 1000000 in
private theorem qJc: g.T 2 3 5 → g.T 9 10 11 → g.F 2 5 6 → g.T 8 9 14 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v5:=u (fun z=>qBJ g a4 z (u12 g))
  let v7:=u (qvy g a3)
  let v13:=u (qzA g v5)
  let v14:=u (qDD g a0)
  let v15:=u (fun z=>qIZ g z a0 a2 v7 (u (fun z=>qIY g z a4 a5)) a4)
  let v16:=u (qaZ g v15 a1 a5)
  let v17:=u (qaT g v15 v14 (u14 g))
  let v19:=u (fun z=>qcM g v16 z (u (qAz g a3)))
  let v20:=u (fun z=>qnS g z v17 v7)
  let v25:=u (qlQ g (u (fun z=>qJa g z v17 v16 a2 v7 a4 a5)) a2 a4)
  let v26:=u (fun z=>qoe g v25 z v13 v19)
  let v29:=u (fun z=>qte g (u4 g) (u (fun z=>qJb g z v26 v20 v16 a2 v7 a4 a5)) z (u (qCV g (u (quu g (u (fun z=>qug g z v16)) v20)))))
  let v33:=u (qbT g (u (qre g v29 a2 (u (fun z=>qb g v5 z (u (fun z=>qhV g (u (qzE g a4)) z v7)))))) (u (qzG g a3 v26)) v13)
  qlP g (u (fun z=>qDP g v33 v16 a3 z v20 (u4 g))) (u (fun z=>qvI g z (u (fun z=>qvU g z v5)) (u (fun z=>qmo g z (u (fun z=>qit g v29 (u (fun z=>qfs g a2 z a4)) z v26)) v7)))) (u (fun z=>qjC g z v7 v14 (u (fun z=>qks g (u17 g) z v33)))) (u (fun z=>qvA g v25 z (u (qsL g v5 (u (fun z=>qhb g v29 a2 z (u (fun z=>qfT g v13 z v19))))))))

set_option maxHeartbeats 1000000 in
private theorem qJd: g.F 1 2 9 → g.T 4 7 11 → g.T 3 5 6 → g.F 2 5 6 → g.T 8 9 14 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v3:=u (fun z=>qBJ g a5 z (u12 g))
  let v4:=u (qzA g v3)
  let v6:=u (fun z=>qcM g a1 z (u (qAz g a4)))
  let v9:=u (qvy g a4)
  let v11:=u (fun z=>qb g v3 z (u (fun z=>qhV g (u (qzE g a5)) z v9)))
  let v15:=u (qlQ g (u (qBk g a0 (u4 g))) a3 a5)
  let v18:=u (fun z=>qoe g v15 z v4 v6)
  let v21:=u (qzG g a4 v18)
  let v24:=u (fun z=>qte g (u4 g) a0 z (u (qCV g (u (qvc g (u16 g) (u (fun z=>qgD g z v15 v9)))))))
  let v26:=u (qre g v24 a3 v11)
  let v28:=u (qbT g v26 v21 v4)
  let v29:=u (qsL g v3 (u (fun z=>qhb g v24 a3 z (u (fun z=>qfT g v4 z v6)))))
  qiN g (u (fan g l29 l9e l25 l56 l6c lce (u (fun z=>qDP g v28 a1 a4 z (u (fun z=>qnS g z (u (qvj g v15)) v9)) (u4 g))) a3 (u (fun z=>cup g l35 l56 l6c lcd a2 z (u (fun z=>qpO g (u (fun z=>qzQ g v11 z a3)) z v21)))))) (u (qqh g (u (qvl g a3 a5)) v18 (u (qBY g v26 v29)))) v29 (u (qsv g a1 v28))

private theorem qJe: g.F 8 10 12 → g.T 1 2 9 → g.T 4 7 11 → g.F 2 5 6 → g.T 8 10 11 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qCW g (u (fun z=>qgD g z (u (fun z=>qrB g a3 a5 z a0)) a4)) (u (fun z=>qJb g a1 a0 z a2 a3 a4 a5 a6))

private theorem qJf: g.T 4 7 11 → g.T 3 5 6 → g.F 2 5 6 → g.F 2 5 9 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v1:=u (fun z=>qBJ g a4 z (u12 g))
  let v3:=u (fun z=>qIW g z a3 a4)
  let v4:=u (qvy g v3)
  let v6:=u (fun z=>qb g v1 z (u (fun z=>qhV g (u (qzE g a4)) z v4)))
  let v10:=u (fun z=>qIY g z a4 a5)
  let v11:=u (qzA g v1)
  let v15:=u (fun z=>qJe g z (u (fun z=>qJd g z a0 a1 a2 v3 a4)) a0 a2 v4 a4 a5)
  let v16:=u (qAg g v15)
  let v17:=u (fun z=>qoe g z v15 v11 (u (fun z=>qcM g a0 z (u (qAz g v3)))))
  let v20:=u (fun z=>qlQ g z a2 a4 v17)
  let v22:=u (fun z=>qCR g v10 z v20)
  let v28:=u (qsv g a0 (u (qbT g (u (fun z=>qoG g a2 v6 z v16)) v22 v11)))
  qzR g (u (fun z=>qzm g z v28 (u (qpE g v20 v10 v16)))) (u (fun z=>qjB g (u (fun z=>qlS g (u (fun z=>qqe g (u (fun z=>qyQ g z a4 a2)) z v10 v16)) a5 z (u (fun z=>qJa g v20 z a0 a2 v4 a4 a5)))) z (u (fun z=>qsI g (u (qpd g v17 (u (fun z=>qzQ g v6 z a2)))) z v22)))) (u (fun z=>qwd g z a3 (u (qBw g a4)) (u (fun z=>qvF g v3 z v28))))

private theorem qJg: g.T 9 10 11 → g.F 2 5 6 → g.F 2 5 9 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4=>
  let v7:=u (fun z=>qCI g z a3 (u (fun z=>qJc g z a0 a1 (u (fun z=>qIW g z a2 a3)) a3 a4)))
  let v9:=u (fun z=>qJf g z v7 a1 a2 a3 a4)
  qBk g (u (fun z=>qqg g z (u (fun z=>qvg g z v7)) (u (fun z=>qjo g z (u (qzq g (u (fun z=>qfs g a1 z a3)))) a4 v9)) (u18 g))) (u4 g) (u (fun z=>qkx g (u (fun z=>qyQ g z a3 a1)) z (u (fun z=>qaZ g z a0 a4 v9))))

private theorem qJh: g.F 2 3 5 → g.T 0 1 3 → g.F 12 13 15 → g.T 2 9 12 → g.F 1 2 9 → g.F 3 8 10 → g.F 3 5 8 → g.T 6 8 10 → g.T 2 9 10 → g.T 0 9 10 → g.F 2 5 8 → g.F 2 5 6 → g.T 8 9 14 → g.F 9 10 12 → g.T 4 5 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14=>
  let v5:=u (fun z=>qsQ g a0 z a10)
  let v12:=u (fun z=>qlV g (u4 g) a4 z (u (fun z=>qlv g z a13 (u (qaj g (u (qe g a8 a0 a6)) (u (qcC g a3 v5 a5)))) a2)))
  let v16:=u (fun z=>qsL g a14 z (u (qvA g a7 (u (qlP g v12 v5 a5)))))
  qqA g (u (fun z=>qrw g a9 (u4 g) z (u (fun z=>qdV g z (u (qvy g a12)) a11 v16)))) (u (qCp g v12)) (u (fun z=>qdd g a1 z (u (qzc g (u (fun z=>qzB g z a0 (u14 g))))))) (u (fun z=>qao g z (u (qhb g a3 a11 v16)) (u (qAz g a12))))

private theorem qJi: g.T 9 14 15 → g.F 12 13 15 → g.T 2 9 12 → g.F 4 7 11 → g.T 7 8 10 → g.F 9 12 14 → g.T 1 2 5 → g.T 8 10 11 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9=>
  let v4:=u (qur g a6)
  let v9:=u (fun z=>qBJ g a8 z (u12 g))
  let v14:=u (fun z=>qjr g a4 z (u (fun z=>qlv g a0 (u (fun z=>qIY g z a8 a9)) z a1)))
  qvI g (u (fun z=>qcC g a2 z (u (fun z=>qfN g z a7 a9 a3)) v14)) (u (fun z=>qvU g z v9)) (u (fun z=>qmo g z (u (fun z=>qDN g (u (qzq g (u (fun z=>qfs g v4 z a8)))) a5 a9 a3 (u (fun z=>qot g a4 z (u (qCm g a0)))) a6 (u (fun z=>qyQ g z a8 v4)) z a7 v9 (u4 g) (u22 g) v14)) a7))

private theorem qJj: g.F 8 10 12 → g.T 2 9 12 → g.F 3 8 10 → g.F 2 5 8 → g.T 8 10 11 → g.F 1 4 5 → False:= fun a0 a1 a2 a3 a4 a5=>
  qvI g (u (fun z=>qcC g a1 z a2 a0)) a5 (u (fun z=>qmo g z (u (fun z=>qit g a1 a3 z a0)) a4))

private theorem qJk: g.F 2 3 5 → g.F 12 13 15 → g.T 2 9 12 → g.F 1 2 9 → g.F 3 8 10 → g.F 3 5 8 → g.T 2 9 10 → g.T 0 9 10 → g.F 2 5 6 → g.T 8 9 14 → g.F 9 10 12 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  cap g l01 l13 l35 l58 l89 (u (fun z=>qJh g a0 z a1 a2 a3 a4 a5 (u (qlQ g a6 a8 a11)) a6 a7 (u (fun z=>qfs g a8 z a11)) a8 a9 a10 (u (fun z=>qBJ g a11 z (u12 g))))) (u (fun z=>qvg g z (u (fun z=>qCI g z a11 a0)))) a5 (u18 g)

private theorem qJl: g.F 8 10 14 → g.T 2 9 14 → g.F 3 8 10 → g.F 2 5 8 → g.T 8 10 11 → g.F 1 4 5 → False:= fun a0 a1 a2 a3 a4 a5=>
  qvI g (u (fun z=>qlP g a1 z a2 a0)) a5 (u (fun z=>qmo g z (u (fun z=>qeQ g a1 a3 z a0)) a4))

set_option maxHeartbeats 1000000 in
private theorem qJm: g.F 1 2 9 → g.F 4 7 11 → g.T 2 9 10 → g.F 9 12 14 → g.T 0 9 10 → g.T 1 2 5 → g.T 8 9 14 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8=>
  let v3:=u (qvy g a6)
  let v4:=u (fun z=>qfN g z v3 a8 a1)
  let v5:=u (qur g a5)
  let v6:=u (fun z=>qfs g v5 z a7)
  let v9:=u (qlQ g a2 v5 a7)
  let v11:=u (fun z=>qyQ g z a7 v5)
  let v12:=u (qAz g a6)
  let v14:=u (fun z=>qBJ g a7 z (u12 g))
  let v15:=u (fun z=>qvU g z v14)
  let v16:=u (fun z=>qte g (u4 g) a0 z a3)
  let v19:=u (qtk g (u (qqG g (u (qmW g v11 v16)) a8 a1)) v12)
  let v20:=u (fun z=>qJi g z v19 v16 a1 (u (qvj g v9)) a3 a5 v3 a7 a8)
  let v21:=u (fun z=>qlV g (u4 g) a0 z v20)
  let v26:=u (fun z=>qsL g v14 z (u (qvA g v9 (u (fun z=>qJl g z v21 v4 v6 v3 v15)))))
  let v33:=u (fun z=>qdN g z (u (fun z=>qJk g z v19 v16 a0 v4 (u (fun z=>qjo g z (u (qzq g v6)) a8 a1)) a2 a4 v5 a6 (u (fun z=>qIY g z a7 a8)) a7)) (u (fun z=>qbk g z (u (fun z=>fork g l12 l28 l8b l14 l46 l6b (u (fun z=>qrw g a4 (u4 g) z (u (fun z=>qdV g z v3 v5 v26)))) (u (qCp g v21)) z (u (fun z=>cup g l46 l6b lbc lcd z (u (qhb g v16 v5 v26)) v12)))) (u22 g))) v15)
  qDv g (u (fun z=>qeg g v33 v11 z v20)) (u (qvs g (u (fun z=>qds g a4 v33 z v4))))

private theorem qJn: g.F 4 7 11 → g.T 2 9 10 → g.F 9 12 14 → g.T 0 9 10 → g.T 1 2 5 → g.T 8 9 14 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v3:=u (qvy g a5)
  let v4:=u (qur g a4)
  let v5:=u (qlQ g a1 v4 a6)
  let v10:=u (fun z=>qyQ g z a6 v4)
  let v14:=u (fun z=>qvU g z (u (fun z=>qBJ g a6 z (u12 g))))
  let v15:=u (fun z=>qjo g z (u (qzq g (u (fun z=>qfs g v4 z a6)))) a7 a0)
  let v17:=u (fun z=>qJm g z a0 a1 a2 a3 a4 a5 a6 a7)
  let v20:=u (fun z=>qmo g (u (fun z=>qoj g v17 v14 z (u18 g))) z v3)
  let v23:=u (fun z=>qdN g z (u (fun z=>qe g a1 z v15 v20)) (u (fun z=>qbk g z (u (fun z=>qBe g z (u (fun z=>qgD g z v5 v3)) v17)) (u22 g))) v14)
  let v25:=u (fun z=>qqY g v23 v10 z a2)
  qlv g (u (qeg g v23 v10 (u (fun z=>qDv g z (u (qvs g (u (fun z=>qds g a3 v23 z (u (fun z=>qfN g z v3 a7 a0)))))))))) (u (fun z=>qIY g z a6 a7)) (u (qjr g (u (qvj g v5)) (u (qif g v25 v15 v20)))) (u (qtk g (u (qqG g v25 a7 a0)) (u (qAz g a5))))

private theorem qJo: g.T 1 2 5 → g.F 2 5 9 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3=>
  let v3:=u (fun z=>qBJ g a2 z (u12 g))
  let v5:=u (fun z=>qIW g z a1 a2)
  let v6:=u (qvy g v5)
  let v11:=u (qzA g v3)
  let v12:=u (qur g a0)
  let v14:=u (fun z=>qJg g z v12 a1 a2 a3)
  let v16:=u (fun z=>qAQ g z v14)
  let v17:=u (fun z=>qCB g z v14)
  let v19:=u (fun z=>qJn g z v17 v16 (u (fun z=>qzC g z v14)) a0 v5 a2 a3)
  let v22:=u (fun z=>qoe g (u (qlQ g v17 v12 a2)) z v11 (u (fun z=>qcM g v19 z (u (qAz g v5)))))
  let v27:=u (fun z=>qte g (u4 g) (u (fun z=>qJe g v22 z v19 v12 v6 a2 a3)) z v16)
  qks g (u17 g) (u (qjC g (u (fun z=>qJj g v22 v27 z (u (fun z=>qfs g v12 z a2)) v6 (u (fun z=>qvU g z v3)))) v6 (u (qDD g (u (qCI g (u (fun z=>qJf g v19 z v12 a1 a2 a3)) a2)))))) (u (qbT g (u (qre g v27 v12 (u (fun z=>qb g v3 z (u (fun z=>qhV g (u (qzE g a2)) z v6)))))) (u (qzG g v5 v22)) v11))

private theorem qJp: g.F 8 10 12 → g.F 9 10 11 → g.F 2 5 9 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4=>
  let v7:=u (qBw g a3)
  let v8:=u (fun z=>qJo g z a2 a3 a4)
  let v14:=u (qvy g (u (fun z=>qIW g z a2 a3)))
  qDZ g a4 v8 (u (fun z=>qBW g z (u (fun z=>qvn g z a1)))) (u (fun z=>qfz g (u (fun z=>qsk g (u4 g) v8 z (u18 g))) z v14)) (u (fun z=>qnS g z (u (fun z=>qAU g a0 z (u (fun z=>qhP g z (u (qgX g v7 (u (qrp g (u4 g) v8 a2)))) (u (fun z=>qAQ g z a1)))))) v14)) v14 (u (fun z=>qBJ g a3 z (u12 g))) (u (qAK g (u (fun z=>qqt g (u4 g) v8 z v7)))) (u (qBh g (u (fun z=>qkI g z (u (fun z=>qjL g (u (qnm g (u4 g) v8 a2)) a3 z a0)) v14)) (u4 g))) (u22 g) (u14 g) a0

set_option maxHeartbeats 1000000 in
private theorem qJq: g.F 9 10 11 → g.F 2 5 9 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3=>
  let v2:=u (fun z=>qJo g z a1 a2 a3)
  let v3:=u (qrp g (u4 g) v2 a1)
  let v5:=u (fun z=>qIW g z a1 a2)
  let v8:=u (qjo g (u (fun z=>qIX g v2 z a1 (u (qvy g v5)))) (u (qDh g v3)) a3)
  let v10:=u (qzA g (u (fun z=>qBJ g a2 z (u12 g))))
  let v12:=u (qgX g (u (qBw g a2)) v3)
  let v13:=u (qBH g v12 v10)
  let v16:=u (fun z=>qcM g v8 z (u (qAz g v5)))
  let v21:=u (fun z=>qzC g z a0)
  let v23:=u (fun z=>qJp g z a0 a1 a2 a3)
  let v25:=u (fun z=>qoe g z v23 v10 v16)
  let v30:=u (fun z=>qfv g (u (qhz g v21 (u4 g) v2)) z (u (fun z=>qnK g (u (qvC g (u (fun z=>qhy g v21 z a2 v25)) (u4 g))) z v13)) v16)
  let v31:=u (qBQ g v30 v3)
  qjB g (u (fun z=>qlY g (u (qBk g (u (fun z=>qbQ g v2 z a1)) (u4 g))) (u (fun z=>qug g z v8)) z (u (fun z=>qjr g z v23 v31)))) (u (fun z=>qzR g (u (fun z=>qzm g z (u (qsv g v8 v13)) (u (qqy g (u (qid g (u4 g) v2 a1)) v30 (u (qAg g v23)))))) z v12)) (u (fun z=>qsI g (u (fun z=>qAb g z v25 v12)) z v31))

private theorem qJr: g.T 0 9 10 → g.T 4 7 8 → g.F 7 8 10 → g.T 8 10 12 → g.F 9 14 15 → g.F 11 13 15 → g.F 7 11 12 → g.T 5 9 14 → g.F 1 2 5 → g.T 5 9 10 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v2:=u (qBw g a10)
  let v3:=u (qgX g v2 a7)
  let v5:=u (qzA g (u (fun z=>qBJ g a10 z (u12 g))))
  let v6:=u (fun z=>qoe g z a3 v5 a6)
  let v10:=u (qhz g a0 (u4 g) a8)
  let v12:=u (qvC g (u (fun z=>qhy g a0 z a10 v6)) (u4 g))
  qjB g a1 (u (fun z=>qzR g (u (fun z=>qzm g z a5 (u (qwp g v12 v5 v2 v10 a8 a6 a2 (u4 g) a9 (u (qAg g a3)) a4)))) z v3)) (u (fun z=>qsI g (u (fun z=>qAb g z v6 v3)) z (u (qBQ g (u (fun z=>qfv g v10 z (u (fun z=>qnK g v12 z (u (qBH g v3 v5)))) a6)) a7))))

private theorem qJs: g.F 7 8 10 → g.T 8 10 12 → g.F 9 14 15 → g.F 11 13 15 → g.F 7 11 12 → g.F 2 4 7 → g.T 2 9 10 → g.T 5 9 14 → g.F 1 2 5 → g.T 5 9 10 → g.F 9 10 12 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11=>
  let v2:=u (qgX g (u (qBw g a11)) a7)
  let v8:=u (fun z=>qlY g a6 a5 z a0)
  let v9:=u (fun z=>qJr g z v8 a0 a1 a2 a3 a4 a7 a8 a9 a11)
  qzR g (u (fun z=>qzm g z a3 (u (cap g l09 l9a lac lce lef v9 a10 (u (qAg g a1)))))) (u (fun z=>qjB g v8 z (u (fun z=>qsI g (u (fun z=>qAb g z (u (fun z=>qoe g z a1 (u (qzA g (u (fun z=>qBJ g a11 z (u12 g))))) a4)) v2)) z (u (qAm g v9 a10)))))) v2

private theorem qJt: g.T 8 10 12 → g.F 9 14 15 → g.F 11 13 15 → g.F 7 11 12 → g.F 2 4 7 → g.T 2 9 10 → g.T 5 9 14 → g.F 1 2 5 → g.T 5 9 10 → g.F 9 10 12 → g.F 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v3:=u (qzA g (u (fun z=>qBJ g a10 z (u12 g))))
  let v9:=u (qjr g (u (fun z=>qJs g z a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)) a0)
  let v10:=u (fun z=>qAm g z a9 v9)
  qnK g (u (qvC g (u (fun z=>qhy g v10 z a10 (u (fun z=>qoe g z a0 v3 a3)))) (u4 g))) (u (fun z=>qfv g (u (qhz g v10 (u4 g) a7)) (u (fun z=>qBQ g z a6 v9)) z a3)) (u (qBH g (u (qgX g (u (qBw g a10)) a6)) v3))

set_option maxHeartbeats 1000000 in
private theorem qJu: g.F 2 5 9 → g.T 5 9 10 → g.F 5 6 8 → g.F 3 4 7 → False:= fun a0 a1 a2 a3=>
  let v8:=u (fun z=>qBJ g a2 z (u12 g))
  let v10:=u (qBw g a2)
  let v11:=u (fun z=>qIW g z a0 a2)
  let v13:=u (qvy g v11)
  let v14:=u (fun z=>qJo g z a0 a2 a3)
  let v20:=u (qrp g (u4 g) v14 a0)
  let v28:=u (qjo g (u (fun z=>qIX g v14 z a0 v13)) (u (qDh g v20)) a3)
  let v34:=u (qsv g v28 (u (qBH g (u (qgX g v10 v20)) (u (qzA g v8)))))
  let v40:=u (fun z=>qJt g z (u (fun z=>qvF g v11 z v34)) v34 (u (fun z=>qcM g v28 z (u (qAz g v11)))) (u (fun z=>qug g z v28)) (u (qBk g (u (fun z=>qbQ g v14 z a0)) (u4 g))) v20 v14 a1 (u (fun z=>qIY g z a2 a3)) a2)
  let v41:=u (fun z=>qjL g (u (qnm g (u4 g) v14 a0)) a2 z v40)
  qDZ g a3 v14 (u (fun z=>qpf g (u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z (u (qwc g v14)) (u14 g))))))) z (u (fun z=>qdw g (u16 g) z (u (fun z=>qU g z (u0 g) (u (fun z=>qJq g z a0 a2 a3)))))))) (u (fun z=>qfz g (u (fun z=>qsk g (u4 g) v14 z (u18 g))) z v13)) (u (fun z=>qnS g z (u (qvj g v41)) v13)) v13 v8 (u (qAK g (u (fun z=>qqt g (u4 g) v14 z v10)))) (u (qBh g (u (fun z=>qkI g z v41 v13)) (u4 g))) (u22 g) (u14 g) v40

set_option maxHeartbeats 1000000 in
private theorem qJv: g.T 7 8 10 → g.T 4 7 8 → g.F 9 10 11 → g.T 2 5 9 → g.F 9 10 12 → g.F 5 6 8 → g.F 3 4 11 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  let v3:=u (fun z=>qEl g z a3)
  let v15:=u (qCX g (u (qBR g (u (fun z=>qBJ g a5 z (u12 g))))))
  let v16:=u (qnS g a1 a0)
  let v17:=u (fun z=>qpe g a1 z a0)
  let v18:=u (fun z=>qvy g z v16)
  let v25:=u (fun z=>qBt g z a2 (u (qqJ g v17 v15)))
  let v26:=u (qvC g (u (fun z=>qvD g z a5 v18)) (u4 g))
  let v32:=u (qtt g (u (qkl g (u4 g) v3 (u (fun z=>qCa g z (u (qBV g v26)) v18)))) (u (fun z=>qDY g z v25 a6 v17 (u (qri g (u (fun z=>qBW g z (u (fun z=>qvn g z a2)))) a3)) a3 (u (qzK g v18)) a4 (u (fun z=>cup g l12 l27 l7a lab v26 z v15)))) (u (fun z=>qBP g z v16 (u (fun z=>qDq g z (u (fun z=>qAQ g z a2)))))))
  qm g (u (fun z=>qzf g z v18 (u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z (u (qwc g v3)) (u14 g))))))))) (u (fun z=>qvL g a5 z (u (fun z=>qN g z v32 v16 (u (qgn g v17 v15)))))) a6 (u (fun z=>qcq g z v25 v32))

private theorem qJw: g.T 5 9 10 → g.F 5 6 8 → g.T 2 3 4 → False:= fun a0 a1 a2=>
  let v1:=u (qDs g a2)
  let v4:=u (fun z=>qJu g z a0 a1 v1)
  let v5:=u (qdp g v4 a0)
  let v11:=u (fun z=>qJv g z (u (qvZ g (u (qri g (u (fun z=>qBW g z (u (fun z=>qvn g z v5)))) v4)) v1)) v5 v4 (u (fun z=>qIY g z a1 v1)) a1 (u (quZ g a2)))
  qvC g (u (fun z=>qhy g (u (fun z=>qzC g z v5)) z a1 (u (fun z=>qvj g z v11)))) (u4 g) (u (fun z=>qBV g z (u (fun z=>qeO g v4 a0 z v11))))

private theorem qJx: g.T 6 9 14 → g.F 7 8 12 → g.F 7 8 10 → g.T 4 7 11 → g.F 1 2 5 → g.F 5 9 10 → g.F 9 10 12 → g.F 6 7 11 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v12:=u (qsv g a3 (u (qBH g a0 a7)))
  qAU g (u (fun z=>qAg g z (u (fun z=>cap g l59 l9a lac lce lef a5 a6 z (u (qzm g (u (fun z=>qzR g z a1 a0)) v12)))))) a2 (u (qex g (u (fun z=>cap g l01 l12 l25 l5c lcf (u4 g) a4 z (u (fun z=>qCQ g z (u (fun z=>qvo g (u (fun z=>qBf g z a0 a2)) z v12)) a5)))) (u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z (u (qwc g a4)) (u14 g))))))) (u (fun z=>qnV g z (u0 g) (u (qAG g a5))))))

private theorem qJy: g.T 6 12 14 → g.T 10 14 15 → g.F 7 8 10 → g.T 4 7 11 → g.F 6 7 11 → False:= fun a0 a1 a2 a3 a4=>
  qsv g a3 (u (fun z=>qzL g z a4 a0)) (u (qvo g (u (qvX g a0 a2)) a1))

set_option maxHeartbeats 1000000 in
private theorem qJz: g.T 2 5 9 → g.F 5 9 10 → g.F 9 10 12 → g.F 6 7 11 → g.F 5 6 9 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v4:=u (qAG g a1)
  let v5:=u (fun z=>qU g z (u0 g) v4)
  let v6:=u (fun z=>qdw g (u16 g) z v5)
  let v7:=u (fun z=>qnV g z (u0 g) v4)
  let v9:=u (fun z=>qAe g a2 z a1)
  let v11:=u (fun z=>qEl g z a0)
  let v13:=u (qwc g v11)
  let v18:=u (qvZ g (u (fun z=>qCD g z a1 v13)) a5)
  let v19:=u (fun z=>qCt g z (u (qzc g (u (fun z=>qzB g z v13 (u14 g))))))
  let v20:=u (qyY g v18)
  let v21:=u (fun z=>qnS g v18 z (u (fun z=>qDb g z v4)))
  let v25:=u (fun z=>qJx g z (u (fun z=>qjB g v18 z (u (fun z=>qsI g (u (qAu g v21)) z v9)))) v21 v20 v11 a1 a2 a3)
  let v31:=u (qkl g (u4 g) v11 (u (fun z=>qct g z v19 v7 v25)))
  let v37:=u (fun z=>qar g (u4 g) v11 z (u (fun z=>qkj g (u (fun z=>qz g a4 z v25)) z (u (fun z=>qJy g z (u (qCm g (u (qnO g (u16 g) v5 v25)))) v21 v20 a3)))))
  let v39:=u (qez g v37 (u (qBV g (u (fun z=>qml g (u (fun z=>qlK g (u4 g) z v6 v25)) z (u (qAK g (u (fun z=>qrm g z a0 v6)))))))) v21)
  qrA g (u (qex g v37 v19 v7)) (u (fun z=>qtt g v31 (u (fun z=>qV g a1 z a2)) z (u (qpv g v39 v9)))) a3 (u (fun z=>qsv g v20 z (u (qtL g v39 (u (fan g l5e lef l59 l9a lac lcf v31 a1 a2))))))

private theorem qJA: g.F 5 6 8 → g.T 2 3 4 → False:= fun a0 a1=>
  let v2:=u (qDs g a1)
  let v6:=u (fun z=>qIY g z a0 v2)
  let v7:=u (fun z=>qJw g z a0 a1)
  let v9:=u (fun z=>qJz g z v7 v6 (u (qzA g (u (fun z=>qBJ g a0 z (u12 g))))) (u (qBw g a0)) v2)
  qnm g (u4 g) (u (fun z=>qJo g z v9 a0 v2)) v9 (u (fun z=>qV g v7 z v6))

private theorem qJB: g.F 6 9 12 → g.F 2 5 6 → g.F 6 8 11 → g.T 4 5 6 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4=>
  let v3:=u (qCF g a3)
  let v4:=u (qoR g a1 v3 a0)
  qdF g (u (fun z=>qzQ g (u (fun z=>qb g a3 z (u (fun z=>qCu g z (u (qAQ g v4)))))) z a1)) (u (qav g v4 (u (qB g a1 (u (fun z=>qna g v3 z a0)) (u (fun z=>qDz g z a2)))) (u (fun z=>quc g (u0 g) z a2)))) a2 (u (qyR g (u (fun z=>qCY g a4 z (u (fun z=>qCV g z v4))))))

private theorem qJC: g.T 10 12 13 → g.T 3 5 6 → g.T 8 10 12 → g.F 2 5 6 → g.F 6 8 11 → g.F 3 4 8 → False:= fun a0 a1 a2 a3 a4 a5=>
  fork g l35 l56 l6a l34 l48 l8a a1 (u (fun z=>qoG g a3 z (u (fun z=>qtO g z a0 a4)) (u (qAg g a2)))) a5 (u (fun z=>qeZ g z a2 a0))

set_option maxHeartbeats 1000000 in
private theorem qJD: g.T 4 7 8 → g.F 2 5 9 → g.T 4 5 6 → g.T 2 3 4 → False:= fun a0 a1 a2 a3=>
  let v4:=u (fun z=>qJA g z a3)
  let v5:=u (qoZ g a2 v4)
  let v6:=u (qCF g a2)
  let v7:=u (fun z=>qCg g z v5)
  let v10:=u (qur g (u (fun z=>qrp g (u4 g) z a1 (u (fun z=>qgX g v6 z v7)))))
  let v17:=u (fun z=>qBG g v5 z (u0 g))
  let v24:=u (fun z=>qnS g a0 z (u (qBO g (u (qeY g a2 v4)))))
  let v25:=u (fun z=>qAU g z v24 (u (fun z=>qJB g z v10 v5 a2 (u (qDs g a3)))))
  let v30:=u (fun z=>qey g (u (fun z=>qDD g z (u (fun z=>qaT g (u (fun z=>qqe g (u (fun z=>qpf g (u (fun z=>qCC g z (u (fun z=>qBc g z v5)))) z (u (fun z=>qqc g v10 z v6)))) z v17 (u (qAg g v25)))) z (u14 g) v24)))) z v6 v7)
  let v32:=u (qlv g (u (qwd g v7 a1 v6)) v17 (u (fun z=>qJC g z v30 v25 v10 v5 (u (qBF g a3)))))
  qCb g (u (fun z=>qkJ g v30 z (u (quZ g a3)) (u (fun z=>qcq g z (u (qzS g v5)) v32)))) (u (fun z=>qkS g z v32 v5 (u (qyR g a0)))) v10

set_option maxHeartbeats 1000000 in
private theorem qJE: g.F 2 5 9 → g.T 4 5 6 → g.T 2 3 4 → False:= fun a0 a1 a2=>
  let v3:=u (qCF g a1)
  let v4:=u (fun z=>qJA g z a2)
  let v5:=u (qoZ g a1 v4)
  let v6:=u (fun z=>qCg g z v5)
  let v9:=u (fun z=>qCC g z (u (fun z=>qBc g z v5)))
  let v10:=u (fun z=>qBG g v5 z (u0 g))
  let v11:=u (fun z=>qBv g z v5)
  let v15:=u (fun z=>qvU g z a1)
  let v16:=u (qDs g a2)
  let v19:=u (qur g (u (fun z=>qrp g (u4 g) z a0 (u (fun z=>qgX g v3 z v6)))))
  let v20:=u (fun z=>qqc g v19 z v3)
  let v21:=u (fun z=>qlK g (u4 g) z v20 v6)
  let v22:=u (fun z=>qpf g v9 z v20)
  let v27:=u (fun z=>qDe g z v22 (u (fun z=>quQ g (u (fun z=>qJB g z v19 v5 a1 v16)) z v5)))
  let v28:=u (fun z=>qJD g z a0 a1 a2)
  let v33:=u (fun z=>qey g z (u (fun z=>qk g z v4 v16 v28)) v3 v6)
  let v37:=u (qif g v27 (u (qAd g v33)) (u (fun z=>qmo g (u (qfb g v21 v11 v15)) z (u (qBO g (u (qeY g a1 v4)))))))
  qjr g (u (qaT g (u (fun z=>qqe g v22 z v10 (u (qAg g v37)))) (u (qDD g v33)) (u14 g))) v37 (u (fun z=>qlv g (u (qwd g v6 a0 v3)) v10 z (u (qtk g (u (qqG g v27 v16 (u (qgr g (u (fun z=>qdN g (u (fun z=>qan g z v9 (u (qCl g v28 v16)) v6)) v33 z v15)) (u (fun z=>qbj g v21 v11 z v28)))))) (u (qzS g v5))))))

set_option maxHeartbeats 1000000 in
private theorem qJF: g.T 4 5 6 → g.F 6 7 11 → g.T 2 3 4 → False:= fun a0 a1 a2=>
  let v2:=u (fun z=>qJA g z a2)
  let v7:=u (qDs g a2)
  let v8:=u (qCF g a0)
  let v10:=u (qoZ g a0 v2)
  let v14:=u (fun z=>qCg g z v10)
  let v15:=u (fun z=>qBG g v10 z (u0 g))
  let v17:=u (fun z=>qJE g z a0 a2)
  let v18:=u (fun z=>qEl g z v17)
  let v19:=u (fun z=>qJz g v17 z v15 a1 v8 v7)
  let v28:=u (fun z=>qnS g (u (qk g (u (fun z=>qey g (u (qwc g v18)) z v8 v14)) v2 v7)) z (u (qBO g (u (qeY g a0 v2)))))
  let v30:=u (fun z=>qBV g z (u (fun z=>qeO g v17 v19 z v28)))
  let v32:=u (fun z=>qvC g z (u4 g) v30)
  let v35:=u (fun z=>cap g l05 l56 l69 l9c lce v32 v8 z (u (fun z=>qAQ g z (u (qdp g v17 v19)))))
  qlv g (u (cap g l05 l56 l69 l9e lef v32 v8 v14)) v15 (u (qeZ g (u (qeh g v17 v19 (u (fun z=>qAs g z (u (qBn g (u (qBF g a2)))))))) (u (fun z=>qAU g z v28 v35)))) (u (qcq g (u (qjd g (u (qjv g (u (fun z=>qCC g z (u (fun z=>qBc g z v10)))) (u (fun z=>qlK g (u4 g) (u (fun z=>qml g z v30 (u (qAK g (u (fun z=>qqt g (u4 g) v18 z v8)))))) z v14)))) v35 (u (quZ g a2)))) (u (qzS g v10))))

private theorem qJG: g.T 11 13 15 → g.F 10 12 14 → g.F 7 8 10 → g.F 9 10 12 → g.T 7 11 13 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  qqe g (u (fun z=>qBE g z (u (fun z=>qBp g z (u (fun z=>qdc g z a4 a0)))))) (u (fun z=>qlS g z a5 (u (fun z=>qyY g z (u (fun z=>qsv g z a4 a0)))) a2)) a3 a1

private theorem qJH: g.T 2 3 9 → g.T 5 8 11 → g.F 2 6 9 → g.F 4 5 6 → False:= fun a0 a1 a2 a3=>
  qcz g (u (fun z=>qBj g z (u (fun z=>qpf g z a0 a2)) a3)) (u (fun z=>qsD g a0 (u12 g) z (u18 g))) a1

private theorem qJI: g.T 2 3 6 → g.T 3 9 10 → g.T 8 10 12 → g.F 9 10 12 → g.F 2 3 9 → g.F 6 8 10 → g.F 5 7 11 → g.T 8 10 11 → g.T 11 12 13 → g.T 6 8 11 → g.F 4 5 6 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v4:=u (qCt g a0)
  let v12:=u (qjr g (u (qzV g v4 a1)) a2)
  let v14:=u (qCR g a3 v12)
  let v20:=u (fun z=>qsM g z a0 (u (fun z=>qiv g z (u (fun z=>qBj g z a0 a10)) (u17 g))) (u (fun z=>qbB g z (u (fun z=>qrH g v14 (u16 g) z a5)) a9)))
  qDv g (u (fun z=>qeg g v20 a4 z (u (fun z=>qlv g z a3 v12 (u (qtk g (u (qlD g (u (qqz g v14 (u12 g) a10)) (u (fun z=>qDE g z v12 (u (fun z=>qjl g (u (fun z=>qCx g z a0)) z (u (fun z=>qhV g a9 z a7)))))) a6)) a8)))))) (u (qvs g (u (fun z=>qds g (u (fun z=>qAm g z a3 v12)) v20 z (u (fun z=>qjC g z a7 (u (fun z=>qzc g z v4)) a6))))))

private theorem qJJ: g.F 10 12 13 → g.F 2 3 6 → g.F 9 10 12 → g.F 6 8 10 → g.F 5 7 11 → g.T 6 9 14 → g.F 4 5 6 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v4:=u (qCR g a2 a0)
  qcM g (u (qcB g (u (fun z=>qkT g v4 a1 z a3)) (u (qCg g a5)) a7)) (u (qlD g (u (qqz g v4 (u12 g) a6)) (u (fun z=>qAo g z a0 a5)) a4)) (u (qAz g (u (qzx g a5))))

set_option maxHeartbeats 1000000 in
private theorem qJK: g.F 10 12 14 → g.F 9 10 12 → g.T 7 11 13 → g.F 5 6 9 → g.F 4 5 6 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v6:=u (fun z=>qIT g z a5)
  let v7:=u (fun z=>qJA g z v6)
  let v8:=u (qbn g (u12 g) a4 a3)
  let v9:=u (qCg g v8)
  let v10:=u (fun z=>qmD g v7 z v9)
  let v11:=u (fun z=>qJH g z v10 (u (fun z=>qqc g (u (fun z=>qfy g (u12 g) z a4)) z a3)) a4)
  let v12:=u (qzx g v8)
  let v13:=u (qvy g v12)
  let v14:=u (fun z=>qlG g v7 z v13)
  let v16:=u (fun z=>qks g (u17 g) z a2)
  let v19:=u (qDs g v6)
  let v20:=u (fun z=>qor g v8 v14 z a0)
  let v21:=u (fun z=>qqe g v11 z a1 a0)
  let v23:=u (fun z=>qJJ g z (u (fun z=>qJI g z v21 v20 a1 v11 v14 v16 v13 (u (qAz g v12)) v9 a4)) a1 v14 v16 v8 a4 v19)
  let v25:=u (fun z=>qjr g z v20 v23)
  let v30:=u (fun z=>qjB g (u (fun z=>qlS g v21 v19 z v25)) z (u (fun z=>qsI g (u (fun z=>qAb g z v14 v8)) z v23)))
  qoS g (u (qqz g (u (qBk g (u (fun z=>qpM g z (u (fun z=>qcz g z (u (fun z=>qgO g v21 a5 z (u (fun z=>qaj g z v20 v23)))) v10)) a4 a3)) (u4 g))) (u12 g) a4)) (u (fun z=>qjf g (u (qiW g (u12 g) a4 a3)) z a0 (u (qzm g (u (fun z=>qzR g z v30 v8)) (u (fun z=>qJG g z a0 v25 a1 a2 v19)))))) (u14 g) v30

private theorem qJL: g.F 4 7 11 → g.F 2 3 6 → g.T 3 9 10 → g.F 6 8 10 → g.T 6 8 11 → g.F 3 4 7 → False:= fun a0 a1 a2 a3 a4 a5=>
  qCB g (u (fun z=>qkT g z a1 (u (fun z=>qcB g z a4 a5 a0)) a3)) (u (fun z=>qaZ g a2 z a5 a0))

private theorem qJM: g.T 4 7 11 → g.F 6 8 12 → g.F 4 7 8 → g.T 10 12 14 → g.F 2 3 9 → g.T 8 10 11 → g.T 7 11 13 → g.T 6 8 11 → g.T 1 2 5 → g.T 6 9 15 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v2:=u (fun z=>qIT g z a10)
  let v6:=u (fun z=>qAg g z a3)
  let v7:=u (fun z=>qJA g z v2)
  let v20:=u (fun z=>qte g (u4 g) (u (fun z=>qvu g z (u (fun z=>qfF g z a0 a6)) a2)) z (u (qCV g (u (qCY g (u (qDs g v2)) a2)))))
  fork g l58 l8c lce l57 l7d lde (u (qoI g (u (qmW g a4 v20)) a10 (u (fun z=>qmo g z (u (fun z=>qit g v20 (u (fun z=>qqI g a8 z (u (fun z=>qmD g v7 z a7)))) z v6)) a5)))) (u (fun z=>qhh g a9 a1 z (u (fun z=>qCj g (u (qsv g a0 a6)) z a3)))) (u (cup g l12 l25 l57 l7d a8 (u (fun z=>qix g (u (fun z=>qjj g v20 z (u (fun z=>qlG g v7 z a5)) v6)) a7 z (u (fun z=>qks g (u17 g) z a6)))))) (u (fun z=>qrX g (u (fun z=>qpl g a0 z a6)) z (u (qAj g (u (qDm g a9))))))

private theorem qJN: g.T 2 3 6 → g.T 0 2 3 → g.F 1 4 6 → g.F 4 5 6 → False:= fun a0 a1 a2 a3=>
  qsM g a1 a0 (u (fun z=>qiv g z (u (fun z=>qBj g z a0 a3)) (u17 g))) a2

private theorem qJO: g.T 10 12 14 → g.F 2 3 9 → g.T 8 10 13 → g.T 8 10 11 → g.T 7 11 13 → g.T 6 8 11 → g.T 1 2 5 → g.T 6 9 15 → g.T 6 9 12 → g.F 4 5 6 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10=>
  let v0:=u (fun z=>qIT g z a10)
  let v1:=u (fun z=>qJA g z v0)
  let v2:=u (fun z=>qlG g v1 z a3)
  let v3:=u (qDs g v0)
  let v5:=u (fun z=>qAg g z a0)
  let v8:=u (fun z=>qAU g v5 z a8)
  let v11:=u (fun z=>qnS g z v8 a3)
  let v15:=u (fun z=>qJM g z (u (fun z=>qiD g v1 z (u (fun z=>qsI g a2 z (u (fun z=>qDF g z a0)))))) v11 a0 a1 a3 a4 a5 a6 a7 a10)
  let v16:=u (fun z=>qcB g z a5 v3 v15)
  let v19:=u (fun z=>qJN g z (u (fun z=>qqY g z a1 (u (fun z=>qeS g z v16 v2 v5)) (u (qCV g (u (qCY g v3 v11)))))) (u (fun z=>qbB g z (u (fun z=>qHq g z v5 (u (qyT g v0)) a9)) a5)) a9)
  qDw g (u (fun z=>qJL g v15 v19 z v2 a5 v3)) (u (qot g v8 (u (qon g v19 v16 v2)))) a1

private theorem qJP: g.F 2 3 6 → g.F 8 12 14 → g.T 10 14 15 → g.F 3 6 8 → g.F 12 13 15 → g.F 6 8 10 → g.T 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  qiD g a6 (u (fun z=>qo g a0 a3 z a1)) (u (fun z=>qlB g (u (qon g a0 a3 a5)) a2 z a4))

set_option maxHeartbeats 1000000 in
private theorem qJQ: g.F 5 6 9 → g.F 6 7 11 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v5:=u (fun z=>qIT g z a2)
  let v6:=u (fun z=>qJF g z a1 v5)
  let v7:=u (fun z=>qfy g (u12 g) z v6)
  let v8:=u (fun z=>qJA g z v5)
  let v9:=u (qDs g v5)
  let v10:=u (qbn g (u12 g) v6 a0)
  let v15:=u (qzx g v10)
  let v16:=u (qCg g v10)
  let v17:=u (qBH g v10 a1)
  let v18:=u (qAz g v15)
  let v19:=u (qvy g v15)
  let v21:=u (fun z=>qlG g v8 z v19)
  let v23:=u (fun z=>qJH g z (u (fun z=>qmD g v8 z v16)) (u (fun z=>qqc g v7 z a0)) v6)
  let v24:=u (fun z=>qJO g z v23 (u (fun z=>qAb g z v21 v10)) v19 v17 v16 (u (fun z=>qqt g (u4 g) z v7 a0)) (u (qiW g (u12 g) v6 a0)) (u (qje g (u12 g) v6 a0)) v6 a2)
  let v25:=u (fun z=>qJK g v24 z v17 a0 v6 a2)
  let v28:=u (qbb g (u0 g) v25 a1)
  let v29:=u (fun z=>qcM g z v28 v18)
  let v32:=u (fun z=>qaZ g z (u (fun z=>qCL g z v25)) v9 v29)
  let v35:=u (fun z=>qDw g v32 z v23)
  let v37:=u (qlZ g v24 v35)
  let v43:=u (fun z=>qbB g (u (qsM g (u (fun z=>qyU g z v32 v23)) (u (fun z=>qJP g z (u (fun z=>qgI g (u (qvd g (u0 g) v25)) z v37)) v35 (u (fun z=>qcB g z v16 v9 v29)) (u (qtk g v28 v18)) v21 v8)) (u (fun z=>qiv g z (u (fun z=>qpM g (u (fun z=>qBk g z (u4 g) (u (fun z=>qkx g v23 z v32)))) z v6 a0)) (u17 g))))) z v16)
  qkK g (u16 g) v43 v21 (u (qFF g v25 v37 v35 a1 v43 v8 (u16 g) v18))

private theorem qJR: g.T 2 3 6 → g.T 6 8 11 → g.T 3 9 10 → g.F 9 10 12 → g.T 2 9 10 → g.F 9 12 14 → g.F 4 5 6 → g.T 5 6 8 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v2:=u (fun z=>qBW g z a2)
  let v6:=u (quI g (u (qCt g a0)))
  let v9:=u (qvy g v6)
  let v10:=u (fun z=>qlG g a7 z v9)
  qqY g (u (fun z=>qJN g a0 z (u (fun z=>qbB g z (u (fun z=>qrH g a4 (u16 g) z v10)) a1)) a6)) v2 (u (fun z=>qeS g z (u (qCC g a0)) v10 (u (fun z=>qJI g a0 a2 z a3 v2 v10 (u (qlm g (u (fun z=>qBj g z a0 a6)) (u17 g))) v9 (u (qAz g v6)) a1 a6)))) a5

private theorem qJS: g.F 8 10 12 → g.F 2 6 8 → g.F 1 4 5 → g.T 6 9 12 → g.F 6 8 10 → g.T 5 6 9 → False:= fun a0 a1 a2 a3 a4 a5=>
  qoj g (u (fun z=>qte g (u4 g) z (u (fun z=>qjj g z a1 a4 a0)) (u (fun z=>qAQ g z (u (qcl g a5 (u0 g))))))) a2 (u (fun z=>qmo g z (u (fun z=>qn g a5 a3 z a0)) (u (qBO g a4)))) (u18 g)

set_option maxHeartbeats 1000000 in
private theorem qJT: g.F 6 8 10 → g.T 6 8 11 → g.F 6 7 11 → g.F 3 4 5 → False:= fun a0 a1 a2 a3=>
  let v4:=u (fun z=>qIT g z a3)
  let v6:=u (fun z=>qJF g z a2 v4)
  let v7:=u (fun z=>qJQ g z a2 a3)
  let v8:=u (qcl g v7 (u0 g))
  let v9:=u (fun z=>qAQ g z v8)
  let v10:=u (fun z=>qCB g z v8)
  let v11:=u (qCL g v8)
  let v12:=u (fun z=>qvn g z v8)
  let v13:=u (fun z=>qJR g z a1 v12 v11 v10 v9 v6 (u (fun z=>qJA g z v4)))
  let v14:=u (qoM g v7 (u0 g) (u14 g))
  let v16:=u (qDs g v4)
  let v17:=u (qBO g a0)
  let v18:=u (fun z=>qJL g z v13 v12 a0 a1 v16)
  let v19:=u (fun z=>qkT g v10 v13 z a0)
  let v22:=u (fun z=>qnS g z v14 v17)
  let v24:=u (fun z=>qGM g z v19 a3 (u (qBb g v17)) v6)
  let v26:=u (qCl g v22 v16)
  let v29:=u (fun z=>qge g v13 v26 z v9)
  let v31:=u (fun z=>qjQ g v7 v29 z (u (fun z=>qcM g v18 z v24)))
  let v35:=u (fun z=>qBH g z a2 (u (qks g (u17 g) v31)))
  let v38:=u (fun z=>qdR g (u (fun z=>qlK g (u4 g) z (u (fun z=>qvv g z (u (fun z=>qug g z v18)) v22)) v35)) z a1)
  let v41:=u (qlv g (u (qlj g v13 v26 v35)) v11 (u (qjr g v14 (u (fun z=>qJS g z v38 (u (fun z=>qlm g z (u17 g) v31)) v29 a0 v7)))))
  qvH g v38 (u (fun z=>qm g v19 z (u (quZ g v4)) (u (fun z=>qcq g z v24 v41)))) (u (fun z=>qpu g (u (fun z=>qtG g v14 z (u (qdS g v7 v29 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v17)))))))) z v41))

set_option maxHeartbeats 1000000 in
private theorem qJU: g.T 6 8 11 → g.F 6 7 11 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v5:=u (fun z=>qJQ g z a1 a2)
  let v6:=u (qcl g v5 (u0 g))
  let v7:=u (fun z=>qAQ g z v6)
  let v13:=u (fun z=>qIT g z a2)
  let v14:=u (fun z=>qJF g z a1 v13)
  let v16:=u (fun z=>qJA g z v13)
  let v22:=u (qlG g v16 (u (fun z=>qJT g z a0 a1 a2)))
  let v23:=u (fun z=>qvy g z v22)
  let v24:=u (fun z=>qBP g z v22 (u (fun z=>qDq g z v7)))
  let v25:=u (fun z=>qzP g v23 z (u14 g))
  let v26:=u (fun z=>qCZ g z v23 (u14 g))
  let v27:=u (qAn g (u (qDs g v13)) v23)
  let v29:=u (fun z=>qhn g (u4 g) z (u (fun z=>qfy g (u12 g) z v14)) v26)
  let v31:=u (fun z=>qpe g v27 z (u (qoM g v5 (u0 g) (u14 g))))
  let v35:=u (quW g (u (qqu g v29 v25)))
  let v38:=u (fun z=>qBt g z v6 (u (qqJ g v31 v35)))
  let v40:=u (fun z=>qjQ g v5 z (u (qdu g v29 v25)) (u (fun z=>qcM g (u (qyY g v27)) z v38)))
  let v43:=u (qmu g (u (qgj g (u12 g) v14 v26)) v40 v24)
  qay g (u (fun z=>qbp g (u (qCv g v24 v40)) (u (fun z=>qDD g z (u (fun z=>quE g (u (fun z=>qge g (u (fun z=>qJR g z a0 (u (fun z=>qvn g z v6)) (u (qCL g v6)) (u (fun z=>qCB g z v6)) v7 v14 v16)) z v40 v7)) z (u14 g))))) z (u18 g))) (u (fun z=>qCc g z (u (fun z=>qN g z v43 v22 (u (qgn g v31 v35)))) (u (fun z=>qqI g v29 z (u (fun z=>qmD g v16 z a0)))))) (u (quZ g v13)) (u (fun z=>qcq g z v38 v43))

set_option maxHeartbeats 1000000 in
private theorem qJV: g.T 6 8 10 → g.F 2 3 6 → g.F 6 9 14 → g.T 2 6 8 → g.T 11 12 13 → g.T 5 6 9 → g.F 4 5 6 → g.T 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v13:=u (qlG g (u (fun z=>qJA g z a7)) a0)
  let v16:=u (fun z=>qvy g z v13)
  let v18:=u (fun z=>qlK g (u4 g) (u (fun z=>qpU g z a3 a0)) z a2)
  let v19:=u (fun z=>qzP g v16 z (u14 g))
  let v20:=u (fun z=>qCZ g z v16 (u14 g))
  let v21:=u (qAn g (u (qDs g a7)) v16)
  let v24:=u (fun z=>qhn g (u4 g) z (u (fun z=>qfy g (u12 g) z a6)) v20)
  let v37:=u (qmu g (u (qgj g (u12 g) a6 v20)) (u (fun z=>qjQ g a5 z (u (qdu g v24 v19)) (u (fun z=>qcM g (u (qyY g v21)) z a4)))) (u (fun z=>qBP g z v13 (u (fun z=>qDq g z (u (fun z=>qAQ g z (u (qcl g a5 (u0 g))))))))))
  qay g (u (fun z=>qbp g v18 (u (fun z=>qDD g z (u (fun z=>quE g (u (qjv g a1 v18)) z (u14 g))))) z (u18 g))) (u (fun z=>qCc g z (u (fun z=>qN g z v37 v13 (u (qgn g (u (fun z=>qpe g v21 z (u (qoM g a5 (u0 g) (u14 g))))) (u (quW g (u (qqu g v24 v19)))))))) (u (fun z=>cup g l12 l25 l58 l8a v24 z (u (fun z=>qCT g z v13)))))) (u (quZ g a7)) (u (fun z=>qcq g z a4 v37))

private theorem qJW: g.T 7 11 12 → g.T 9 14 15 → g.T 0 2 3 → g.T 6 9 12 → g.T 8 10 11 → g.T 11 12 13 → g.T 5 6 9 → g.T 2 3 4 → False:= fun a0 a1 a2 a3 a4 a5 a6 a7=>
  let v3:=u (qcl g a6 (u0 g))
  let v9:=u (fun z=>qP g (u (qdS g a6 a3 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z a4)))))) z (u (qkg g (u (fun z=>qAQ g z v3)) a1)))
  let v20:=u (fun z=>qjr g (u (qoM g a6 (u0 g) (u14 g))) z (u (fun z=>qlv g a1 (u (qCL g v3)) z (u (qtk g a0 a5)))))
  let v23:=u (fun z=>qlU g z (u (fun z=>qfN g z a4 (u (qDs g a7)) (u (fun z=>qcM g z a0 a5)))) v20 v9)
  qiv g (u (fun z=>fork g l02 l23 l38 l01 l14 l48 a2 v23 z (u (fun z=>cup g l14 l48 l8a lab z (u (fun z=>qK g (u (fun z=>qAs g z (u (qBn g (u (qBF g a7)))))) z v20 v9)) a4)))) (u (fun z=>qvI g v23 z (u (fun z=>qmo g z (u (fun z=>qn g a6 a3 z v20)) a4)))) (u17 g)

set_option maxHeartbeats 1000000 in
private theorem qJX: g.F 6 7 11 → g.F 3 4 5 → False:= fun a0 a1=>
  let v5:=u (fun z=>qIT g z a1)
  let v7:=u (qDs g v5)
  let v8:=u (fun z=>qJF g z a0 v5)
  let v10:=u (fun z=>qJQ g z a0 a1)
  let v11:=u (qcl g v10 (u0 g))
  let v12:=u (qoM g v10 (u0 g) (u14 g))
  let v13:=u (fun z=>qAQ g z v11)
  let v18:=u (fun z=>qJU g z a0 a1)
  let v19:=u (qzS g v18)
  let v21:=u (fun z=>qBv g z v18)
  let v22:=u (fun z=>qCg g z v18)
  let v23:=u (fun z=>qCC g z (u (fun z=>qBc g z v18)))
  let v25:=u (qBO g (u (fun z=>qJV g z v23 v22 v21 v19 v10 v8 v5)))
  let v27:=u (fun z=>qnS g z v12 v25)
  let v29:=u (qCl g v27 v7)
  let v31:=u (fun z=>qge g v23 v29 z v13)
  let v32:=u (fun z=>qan g z v23 v29 v22)
  let v33:=u (qlj g v23 v29 v22)
  let v34:=u (fun z=>qlK g (u4 g) z (u (fun z=>qjv g v23 z v29)) v22)
  let v35:=u (qdS g v10 v31 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v25)))))
  let v43:=u (fun z=>qqI g (u (fun z=>qjy g z v34 (u (fun z=>qfy g (u12 g) z v8)))) z (u (quB g v10 v31)))
  let v45:=u (fun z=>qJW g z v33 v32 v31 v25 v19 v10 v5)
  let v49:=u (fun z=>qlm g z (u17 g) (u (fun z=>qjQ g v10 v31 z v45)))
  let v52:=u (fun z=>qmo g (u (qfb g v34 v21 v49)) z v25)
  let v56:=u (qlv g v33 (u (qCL g v11)) (u (qjr g v12 (u (fun z=>qbM g v43 v52 z (u (fun z=>qP g v35 z (u (qkg g v13 v33)))))))))
  qCc g (u (fun z=>qay g (u (fun z=>qe g (u (fun z=>qCB g z v11)) (u (fun z=>qdN g v32 z (u (fun z=>qgr g z (u (fun z=>qbj g v34 v21 z v27)) (u (fun z=>qqG g (u (fun z=>qDe g z (u (fun z=>qBW g z (u (fun z=>qvn g z v11)))) (u (fun z=>quQ g v31 z v18)))) v7 z v45)))) v49)) z v52)) z (u (quZ g v5)) (u (fun z=>qcq g z v19 v56)))) (u (fun z=>qpu g (u (fun z=>qtG g v12 z v35)) z v56)) v43

set_option maxHeartbeats 1000000 in
private theorem qJY: g.F 6 8 11 → g.F 3 4 5 → False:= fun a0 a1=>
  let v6:=u (fun z=>qJX g z a1)
  let v7:=u (fun z=>qzA g z v6)
  let v8:=u (fun z=>qBq g z v6)
  let v9:=u (fun z=>qlm g z (u17 g) v8)
  let v10:=u (fun z=>qBj g v9 z v7)
  let v11:=u (fun z=>qfE g (u22 g) z v6)
  let v15:=u (fun z=>qIT g z a1)
  let v18:=u (qzS g a0)
  let v19:=u (fun z=>qBv g z a0)
  let v20:=u (fun z=>qCg g z a0)
  let v22:=u (fun z=>qck g a1 v7 z v20)
  let v24:=u (qcl g v22 (u0 g))
  let v25:=u (qoM g v22 (u0 g) (u14 g))
  let v26:=u (qBO g (u (fun z=>qJV g z v10 v20 v19 v18 v22 v7 v15)))
  let v27:=u (fun z=>qAQ g z v24)
  let v30:=u (fun z=>qnS g z v25 v26)
  let v32:=u (qCl g v30 (u (qDs g v15)))
  let v36:=u (qlj g v10 v32 v20)
  let v37:=u (fun z=>qlK g (u4 g) z (u (fun z=>qvv g z (u (fun z=>qug g z v11)) v30)) v20)
  let v38:=u (qdS g v22 (u (fun z=>qge g v10 v32 z v27)) (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v26)))))
  let v45:=u (fun z=>qqI g (u (fun z=>qjy g z v37 (u (fun z=>qfy g (u12 g) z v7)))) z (u (qAO g v8)))
  let v47:=u (fun z=>qmo g (u (qfb g v37 v19 v9)) z v26)
  let v52:=u (qlv g v36 (u (fun z=>qBG g a0 z (u0 g))) (u (qjr g v25 (u (fun z=>qbM g v45 v47 z (u (fun z=>qP g v38 z (u (qkg g v27 v36)))))))))
  qCc g (u (fun z=>qay g (u (fun z=>qe g (u (fun z=>qCB g z v24)) (u (fun z=>qdN g (u (fun z=>qan g z v10 v32 v20)) z (u (fun z=>qgr g z (u (fun z=>qbj g v37 v19 z v30)) v11)) v9)) z v47)) z (u (quZ g v15)) (u (fun z=>qcq g z v18 v52)))) (u (fun z=>qpu g (u (fun z=>qtG g v25 z v38)) z v52)) v45

private theorem qJZ: g.T 12 13 15 → g.T 7 8 12 → g.F 2 6 9 → g.T 3 6 8 → g.T 11 12 13 → g.F 3 4 5 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v5:=u (fun z=>qpu g a1 z a0)
  let v6:=u (fun z=>qm g a3 z (u (quZ g (u (fun z=>qIT g z a5)))) (u (fun z=>qcq g z a4 a0)))
  qlK g (u4 g) (u (fun z=>qdR g z (u (fun z=>qvH g z v6 v5)) (u (fun z=>qJY g z a5)))) a2 (u (qAS g v6 v5))

set_option maxHeartbeats 1000000 in
private theorem qKa: g.F 6 9 14 → g.T 5 6 9 → g.F 6 8 10 → g.F 3 4 5 → False:= fun a0 a1 a2 a3=>
  let v5:=u (qBO g a2)
  let v7:=u (qcl g a1 (u0 g))
  let v9:=u (fun z=>qJX g z a3)
  let v12:=u (fun z=>qlm g z (u17 g) (u (fun z=>qBq g z v9)))
  let v13:=u (fun z=>qBj g v12 z (u (fun z=>qzA g z v9)))
  let v18:=u (qoM g a1 (u0 g) (u14 g))
  let v19:=u (fun z=>qnS g z v18 v5)
  let v20:=u (fun z=>qvv g z (u (fun z=>qug g z (u (fun z=>qfE g (u22 g) z v9)))) v19)
  let v26:=u (qCl g v19 (u (qDs g (u (fun z=>qIT g z a3)))))
  let v27:=u (fun z=>qge g v13 v26 z (u (fun z=>qAQ g z v7)))
  qJS g (u (fun z=>qjr g v18 z (u (fun z=>qlv g (u (qlj g v13 v26 a0)) (u (qCL g v7)) z (u (fun z=>qJZ g z (u (fun z=>qtG g v18 z (u (qdS g a1 v27 (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v5)))))))) v20 (u (fun z=>qkT g (u (fun z=>qCB g z v7)) v13 z a2)) (u (fun z=>qBt g z v7 (u (qBb g v5)))) a3)))))) (u (fun z=>qdR g (u (fun z=>qlK g (u4 g) z v20 a0)) z (u (fun z=>qJY g z a3)))) v12 v27 a2 a1

set_option maxHeartbeats 1000000 in
private theorem qKb: g.T 5 6 9 → g.F 6 8 10 → g.F 3 4 5 → False:= fun a0 a1 a2=>
  let v6:=u (qBO g a1)
  let v10:=u (fun z=>qJY g z a2)
  let v11:=u (fun z=>qJX g z a2)
  let v14:=u (fun z=>qlm g z (u17 g) (u (fun z=>qBq g z v11)))
  let v15:=u (fun z=>qBj g v14 z (u (fun z=>qzA g z v11)))
  let v17:=u (fun z=>qug g z (u (fun z=>qfE g (u22 g) z v11)))
  let v18:=u (qCh g v11)
  let v21:=u (qcl g a0 (u0 g))
  let v22:=u (qoM g a0 (u0 g) (u14 g))
  let v24:=u (fun z=>qCB g z v21)
  let v26:=u (fun z=>qBt g z v21 (u (qBb g v6)))
  let v27:=u (fun z=>qzW g z v22 v18)
  let v28:=u (fun z=>qnS g z v22 v6)
  let v29:=u (fun z=>qkT g v24 v15 z a1)
  let v36:=u (qdS g a0 (u (fun z=>qge g v15 (u (qCl g v28 (u (qDs g (u (fun z=>qIT g z a2)))))) z (u (fun z=>qAQ g z v21)))) (u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v6)))))
  let v40:=u (fun z=>qKa g z a0 a1 a2)
  let v41:=u (fun z=>qoH g a0 v40 z v27)
  let v46:=u (qjr g v22 (u (fun z=>qor g v40 a1 z (u (qCU g v36 v18)))))
  qdR g (u (fun z=>qHa g (u (fun z=>qfJ g (u (fun z=>qIX g z (u (fun z=>qrY g z v41 v6)) (u (fun z=>qCJ g z v17 v28)) v6)) z (u (fun z=>qyZ g z a0 v40)))) z (u (fun z=>qAo g z v46 v40)) v46 (u (fun z=>qfD g (u (qX g v29 v10 a2)) z v26)) v24 (u4 g))) (u (fun z=>qoc g (u (fun z=>qlV g (u4 g) (u (fun z=>qoj g z v14 (u (fun z=>qmo g z v41 v6)) (u18 g))) z (u (fun z=>qlv g z (u (qCL g v21)) v46 (u (fun z=>qJZ g z (u (fun z=>qtG g v22 z v36)) (u (fun z=>qvv g z v17 v28)) v29 v26 a2)))))) z a1 v27)) v10

private theorem qKc: g.F 7 12 13 → g.F 12 13 15 → g.T 10 14 15 → g.F 2 5 7 → g.T 7 9 14 → g.F 1 2 9 → g.F 5 7 10 → False:= fun a0 a1 a2 a3 a4 a5 a6=>
  fan g l29 l9e l25 l57 l7a lae (u (fun z=>qlV g (u4 g) a5 z (u (fun z=>qgd g a4 z a0 a1)))) a3 a6 (u (fun z=>qie g z a2 a0 a1))

set_option maxHeartbeats 1000000 in
private theorem qKd: g.F 6 8 10 → g.F 3 4 5 → False:= fun a0 a1=>
  let v5:=u (fun z=>qJX g z a1)
  let v6:=u (fun z=>qzA g z v5)
  let v7:=u (fun z=>qBq g z v5)
  let v8:=u (fun z=>qlm g z (u17 g) v7)
  let v10:=u (fun z=>qfy g (u12 g) z v6)
  let v11:=u (qCh g v5)
  let v12:=u (fun z=>qIT g z a1)
  let v15:=u (qBO g a0)
  let v17:=u (fun z=>qcX g (u17 g) z (u (fun z=>qDc g z v15)))
  let v18:=u (fun z=>qKb g z a0 a1)
  let v19:=u (qbn g (u12 g) v6 v18)
  let v23:=u (fun z=>qpM g z v8 v6 v18)
  let v24:=u (qzx g v19)
  let v26:=u (fun z=>qdu g (u (fun z=>qqt g (u4 g) z v10 v18)) z v7)
  let v27:=u (qBk g v23 (u4 g))
  let v29:=u (qpG g v27 v26 (u14 g))
  let v31:=u (fun z=>qzW g z v29 v11)
  let v38:=u (fan g l29 l9c l25 l57 l7a lac (u (fun z=>qte g (u4 g) v23 z (u (qCV g (u (qCY g (u (qDs g v12)) (u (fun z=>qnS g z v29 v15)))))))) v26 v17)
  let v41:=u (fun z=>qJZ g z (u (fun z=>qtG g v29 z v38)) (u (fun z=>qqc g v10 z v18)) (u (fun z=>qkT g v27 (u (fun z=>qBj g v8 z v6)) z a0)) (u (qAz g v24)) a1)
  let v43:=u (qjr g v29 (u (fun z=>qor g v19 a0 z (u (qCU g v38 v11)))))
  let v49:=u (fun z=>qdR g (u (fun z=>qkP g (u4 g) z (u (fun z=>fork g l26 l6a lac l25 l57 l7c z (u (fun z=>qAo g z v43 v19)) v26 (u (fun z=>cup g l45 l57 l7c lcd (u17 g) z (u (fun z=>qKc g z v41 (u (qih g (u (qiW g (u12 g) v6 v18)) a0 v31)) v26 (u (qvz g v19)) v23 v17)))))) (u (fun z=>qbY g a0 z v31)))) z (u (fun z=>qJY g z a1)))
  let v51:=u (qlV g (u4 g) v23 (u (fun z=>qoc g z v49 a0 v31)))
  qiD g (u (fun z=>qJA g z v12)) (u (qqb g v27 (u (fun z=>qlv g v51 z v43 v41)) v49)) (u (fun z=>qry g v24 v51 z v41))

private theorem qKe: g.F 3 4 5 → False:= fun a0=>
  let v5:=u (fun z=>qJX g z a0)
  let v11:=u (fun z=>qvy g z (u (qlG g (u (fun z=>qJA g z (u (fun z=>qIT g z a0)))) (u (fun z=>qKd g z a0)))))
  qhn g (u4 g) (u (fun z=>qdu g z (u (fun z=>qzP g v11 z (u14 g))) (u (fun z=>qBq g z v5)))) (u (fun z=>qfy g (u12 g) z (u (fun z=>qzA g z v5)))) (u (fun z=>qCZ g z v11 (u14 g)))
private theorem u24: g.T 3 4 5:=u (qKe g)

private theorem qKf: g.T 4 5 6 → False:= fun a0=>
  qAE g (u24 g) a0
private theorem u27: g.F 4 5 6:=u (qKf g)

private theorem qKg: g.T 2 3 4 → False:= fun a0=>
  qCz g a0 (u24 g)

private theorem qKh: g.T 5 7 11 → False:= fun a0=>
  qdk g (u24 g) (u17 g) a0

private theorem qKi: g.F 3 4 7 → False:= fun a0=>
  qhm g (u24 g) a0 (u17 g)

private theorem qKj: g.T 1 3 4 → False:= fun a0=>
  qjs g a0 (u24 g) (u17 g)

private theorem qKk: g.F 7 8 10 → False:= fun a0=>
  qFO g a0 (u24 g) (u (qKg g))

private theorem qKl: g.F 8 9 12 → False:= fun a0=>
  qyO g (u17 g) a0 (u27 g) (u (qKg g)) (u18 g)

private theorem qKm: g.T 2 5 6 → False:= fun a0=>
  qfy g (u12 g) a0 (u27 g)

private theorem qKn: g.F 5 6 8 → False:= fun a0=>
  qBJ g a0 (u27 g) (u12 g)
private theorem u29: g.T 5 6 8:=u (qKn g)

private theorem qKo: g.T 2 3 5 → False:= fun a0=>
  qrL g (u (qKg g)) a0 (u12 g)

private theorem qKp: g.T 6 7 11 → False:= fun a0=>
  qBq g (u (qKh g)) a0

private theorem qKq: g.F 3 5 7 → False:= fun a0=>
  qmM g (u (qKi g)) a0 (u17 g)

private theorem qKr: g.T 9 12 14 → False:= fun a0=>
  qCV g (u (qKl g)) a0

private theorem qKs: g.F 8 10 11 → False:= fun a0=>
  qdM g (u12 g) (u (fun z=>qpB g (u24 g) z (u (fun z=>qCT g z a0)))) (u18 g) (u (fun z=>qvy g z a0))
private theorem u28: g.T 8 10 11:=u (qKs g)

private theorem qKt: g.T 10 11 12 → False:= fun a0=>
  qBb g (u28 g) a0

private theorem qKu: g.F 7 10 11 → False:= fun a0=>
  qDc g a0 (u28 g)

private theorem qKv: g.T 6 8 10 → False:= fun a0=>
  qlG g (u29 g) a0 (u28 g)
private theorem u26: g.F 6 8 10:=u (qKv g)

private theorem qKw: g.T 3 7 8 → False:= fun a0=>
  qhs g a0 (u (qKk g)) (u28 g)

private theorem qKx: g.T 1 7 8 → False:= fun a0=>
  qmp g a0 (u (qKk g)) (u28 g)

private theorem qKy: g.T 10 11 15 → False:= fun a0=>
  qqX g (u (qKk g)) (u28 g) a0

private theorem qKz: g.T 5 7 10 → False:= fun a0=>
  qcX g (u17 g) a0 (u (qKu g))

private theorem qKA: g.T 2 4 9 → False:= fun a0=>
  qvB g a0 (u (qKx g))

private theorem qKB: g.T 4 5 8 → g.F 8 10 12 → g.F 2 6 9 → g.T 5 6 9 → False:= fun a0 a1 a2 a3=>
  qCv g (u (fun z=>qus g (u (fun z=>qhe g (u12 g) (u (fun z=>qmt g (u24 g) z (u (qzh g a3)))) z (u (qKr g)))) z (u (qfU g (u24 g) a0)))) (u (fun z=>qn g a3 z (u (qpB g (u24 g) a0)) a1)) a2

private theorem qKC: g.F 2 6 8 → g.F 3 5 8 → g.F 8 10 12 → g.F 9 10 11 → False:= fun a0 a1 a2 a3=>
  qoB g (u (fun z=>qsx g (u (fun z=>qrz g (u (fun z=>qzC g z a3)) z a0 (u26 g))) z (u (qKj g)) (u (fun z=>qsC g z (u (fun z=>qrH g (u (fun z=>qCB g z a3)) (u16 g) z (u26 g))) (u (qBv g a0)))))) (u (fun z=>qqg g (u (fun z=>qte g (u4 g) z (u (fun z=>qjj g z a0 (u26 g) a2)) (u (qKr g)))) z a1 (u18 g))) (u (qKq g))

private theorem qKD: g.F 3 4 6 → g.F 8 10 12 → g.F 2 6 9 → g.F 6 9 14 → False:= fun a0 a1 a2 a3=>
  let v10:=u (fun z=>qbn g (u12 g) (u27 g) z a3)
  let v13:=u (fun z=>qrY g z (u (fun z=>qcQ g (u12 g) (u (fun z=>qKB g z a1 a2 v10)) z a1)) (u28 g))
  let v18:=u (fun z=>qpb g (u (qhF g (u (fun z=>qlK g (u4 g) z a2 a3)) (u (fun z=>qKC g z v13 a1 (u (qcl g v10 (u0 g))))) (u (qKj g)))) z (u28 g))
  qgc g (u (fun z=>qsx g z (u (fun z=>qoB g z (u (fun z=>qGg g z v13 a1 v18 (u (qKr g)) (u4 g) (u18 g))) (u (qKq g)))) (u (qKj g)) a0)) a2 (u (fun z=>qmj g (u (fun z=>qcW g (u (qKg g)) a0 z a3)) z v18 a1)) (u (qKr g))

set_option maxHeartbeats 1000000 in
private theorem qKE: g.F 2 6 9 → g.F 6 9 14 → g.F 12 13 15 → False:= fun a0 a1 a2=>
  let v18:=u (fun z=>qbn g (u12 g) (u27 g) z a1)
  let v19:=u (qcl g v18 (u0 g))
  let v24:=u (fun z=>qlK g (u4 g) z a0 a1)
  let v26:=u (qwj g a1 (u (qKi g)) (u (qKA g)) (u (fun z=>qum g z v18)) (u27 g) (u (fun z=>qjy g z v24 (u (qKm g)))) (u4 g) (u (qKh g)) (u (qKm g)) (u (qKg g)) (u0 g) (u (fun z=>qCB g z v19)) (u (fun z=>qzC g z v19)))
  let v29:=u (fun z=>qjr g (u (qKk g)) z (u (fun z=>qlv g v26 (u (qCL g v19)) z a2)))
  let v31:=u (fun z=>qcQ g (u12 g) (u (fun z=>qKB g z v29 a0 v18)) z v29)
  let v32:=u (fun z=>qrY g z v31 (u28 g))
  let v37:=u (fun z=>qpb g (u (qhF g v24 (u (fun z=>qKC g z v32 v29 v19)) (u (qKj g)))) z (u28 g))
  let v41:=u (qvJ g (u (fun z=>qKD g z v29 a0 a1)))
  qP g (u (qdS g v18 (u (fun z=>qkZ g (u16 g) v41 z (u (qKr g)))) (u (qKz g)))) (u (fun z=>qGc g z (u (fun z=>qoB g z (u (fun z=>qGg g z v32 v29 v37 (u (qKr g)) (u4 g) (u18 g))) (u (qKq g)))) (u (fun z=>qsQ g (u (qKo g)) z (u (fun z=>qfz g z v31 (u28 g))))) (u (fun z=>qeP g z (u16 g) v41 a1)) v29 v37 (u28 g))) (u (qkg g (u (qKr g)) v26))

private theorem qKF: g.F 6 9 14 → g.F 12 13 15 → False:= fun a0 a1=>
  let v5:=u (fun z=>qbn g (u12 g) (u27 g) z a0)
  let v11:=u (qfU g (u24 g) (u (fun z=>qcy g (u (fun z=>qKE g z a0 a1)) (u12 g) z (u18 g))))
  qmu g (u (qgj g (u12 g) (u27 g) (u (fun z=>qDl g z v11)))) (u (fun z=>quB g v5 z v11)) (u (fun z=>qus g (u (fun z=>qhe g (u12 g) (u (fun z=>qmt g (u24 g) z (u (qzh g v5)))) z (u (qKr g)))) z v11)) a1

set_option maxHeartbeats 1000000 in
private theorem qKG: g.T 5 6 9 → g.F 12 13 15 → False:= fun a0 a1=>
  let v13:=u (fun z=>qKF g z a1)
  let v14:=u (qCg g v13)
  let v20:=u (qcl g a0 (u0 g))
  let v22:=u (fun z=>qzC g z v20)
  let v23:=u (fun z=>qCB g z v20)
  let v25:=u (fun z=>qda g (u24 g) z (u (fun z=>qyZ g z a0 v13)))
  let v28:=u (fun z=>qta g z v14 (u12 g) v25)
  let v29:=u (fun z=>qsC g z (u (fun z=>qrH g v23 (u16 g) z (u26 g))) v14)
  let v30:=u (fun z=>qrY g z (u (qpI g v23 (u12 g) (u (fun z=>qfU g (u24 g) z (u (fun z=>qmD g (u29 g) z v14)))))) (u28 g))
  let v39:=u (qjr g (u (qKk g)) (u (fun z=>qKC g v28 v30 z v20)))
  let v41:=u (fun z=>qoB g (u (fun z=>qsx g (u (fun z=>qrz g v22 z v28 (u26 g))) z (u (qKj g)) v29)) z (u (qKq g)))
  qCp g (u (fun z=>qlV g (u4 g) (u (fun z=>qqg g z v41 v30 (u18 g))) z (u (fun z=>qlv g z (u (qCL g v20)) v39 a1)))) (u (fun z=>qcc g (u (fun z=>qrw g v22 (u4 g) z (u (fun z=>qh g v28 z (u26 g))))) z v41 (u (fun z=>qsH g z (u (qnp g (u (qv g v23 (u (qKg g)) v29)) (u (fun z=>qDE g z v39 (u (fun z=>qjl g (u (qBh g v28 (u4 g))) z (u (fun z=>qhV g v14 z (u28 g))))))) v25)) (u (qAz g (u (qzx g v13))))))))

private theorem qKH: g.F 9 10 11 → g.F 2 6 8 → g.F 1 3 5 → g.F 3 4 6 → g.F 10 12 13 → g.F 12 13 15 → False:= fun a0 a1 a2 a3 a4 a5=>
  let v10:=u (fun z=>qlJ g z (u (qKj g)) a3 (u (fun z=>qsj g (u27 g) z (u (fun z=>qKG g z a5)))))
  let v11:=u (qBk g v10 (u4 g))
  let v13:=u (fun z=>qKF g z a5)
  let v24:=u (fun z=>qlV g (u4 g) v10 z (u (fun z=>qlv g z (u (qCL g a0)) a4 a5)))
  qnp g (u (qv g v11 (u (qKg g)) a3)) (u (fun z=>qAo g z a4 v13)) (u (fun z=>qEZ g z v11 (u (qoc g v24 a1 (u26 g))) (u (fun z=>qfU g (u24 g) z (u (fun z=>qmD g (u29 g) z (u (qCg g v13)))))) (u24 g))) (u (fun z=>qsH g (u (qcc g (u (fun z=>qrw g (u (fun z=>qzC g z a0)) (u4 g) z (u (fun z=>qh g a1 z (u26 g))))) (u (qCp g v24)) a2)) z (u (qAz g (u (qzx g v13))))))

private theorem qKI: g.F 2 6 8 → g.F 1 3 5 → g.F 3 4 6 → g.F 10 12 13 → g.F 12 13 15 → False:= fun a0 a1 a2 a3 a4=>
  let v9:=u (fun z=>qlJ g z (u (qKj g)) a2 (u (fun z=>qsj g (u27 g) z (u (fun z=>qKG g z a4)))))
  let v10:=u (qBk g v9 (u4 g))
  let v11:=u (fun z=>qKF g z a4)
  let v20:=u (qlV g (u4 g) v9 (u (fun z=>qoc g z a0 (u26 g) (u (fun z=>qEZ g (u (qhw g v10 (u (fun z=>qKH g z a0 a1 a2 a3 a4)) (u12 g))) v10 z (u (fun z=>qfU g (u24 g) z (u (fun z=>qmD g (u29 g) z (u (qCg g v11)))))) (u24 g))))))
  qiD g (u29 g) (u (qqb g v10 (u (fun z=>qlv g v20 z a3 a4)) a0)) (u (fun z=>qry g (u (qzx g v11)) v20 z a4))

private theorem qKJ: g.T 2 6 8 → g.F 1 2 9 → g.T 6 10 12 → g.F 12 13 15 → False:= fun a0 a1 a2 a3=>
  let v7:=u (fun z=>qKF g z a3)
  let v8:=u (qCg g v7)
  let v10:=u (fun z=>qfU g (u24 g) z (u (fun z=>qmD g (u29 g) z v8)))
  let v11:=u (qBk g a1 (u4 g))
  let v21:=u (fun z=>qEZ g (u (qta g a0 v8 (u12 g))) v11 z v10 (u24 g))
  let v26:=u (cup g l34 l45 l5c lcd (u24 g) (u (fork g l26 l6a lac l24 l45 l5c (u (fun z=>qkP g (u4 g) (u (fun z=>qdR g z a0 v8)) z (u (fun z=>qbY g (u26 g) z v21)))) a2 (u12 g))))
  qlV g (u4 g) a1 (u (fun z=>fan g l29 l9e l24 l45 l5a lae z (u12 g) (u (fun z=>qjk g (u24 g) z (u (fun z=>qcr g (u (fun z=>qs g (u29 g) z v8)) z (u (fun z=>qhV g v8 z (u28 g))))))) (u (fun z=>fork g l5a lae lef l5c lcd ldf z (u (qih g (u (qiW g (u12 g) (u27 g) (u (fun z=>qKG g z a3)))) (u26 g) v21)) v26 a3)))) (u (fun z=>fork g l69 l9e lef l68 l8a laf v7 z (u26 g) (u (fun z=>fork g l58 l8a laf l5c lcd ldf (u (qpI g v11 (u12 g) v10)) z v26 a3))))

private theorem qKK: g.F 3 4 6 → g.F 10 12 13 → g.F 12 13 15 → False:= fun a0 a1 a2=>
  let v8:=u (fun z=>qKF g z a2)
  let v16:=u (fun z=>qlJ g z (u (qKj g)) a0 (u (fun z=>qsj g (u27 g) z (u (fun z=>qKG g z a2)))))
  let v17:=u (qBk g v16 (u4 g))
  let v18:=u (fun z=>qKJ g z v16 (u (fun z=>qAo g z a1 v8)) a2)
  let v22:=u (fun z=>qrz g z (u (fun z=>qsx g z (u (fun z=>qoB g z (u (fun z=>qKI g v18 z a0 a1 a2)) (u (qKq g)))) (u (qKj g)) a0)) v18 (u26 g))
  qlV g (u4 g) v16 (u (fun z=>qoc g z v18 (u26 g) (u (fun z=>qEZ g (u (qhw g v17 (u (qzC g v22)) (u12 g))) v17 z (u (fun z=>qfU g (u24 g) z (u (fun z=>qmD g (u29 g) z (u (qCg g v8)))))) (u24 g))))) (u (fun z=>qry g (u (qzx g v8)) z (u (qiD g (u29 g) (u (qqb g v17 (u (fun z=>qAm g v22 z a1)) v18)))) a2))

private theorem qKL: g.T 8 10 12 → g.F 12 13 15 → False:= fun a0 a1=>
  let v9:=u (fun z=>qKF g z a1)
  let v10:=u (qCg g v9)
  let v17:=u (fun z=>qsC g (u (fun z=>qKK g z (u (qjr g (u (qKk g)) a0)) a1)) z v10)
  let v18:=u (fun z=>qrH g z (u16 g) v17 (u26 g))
  let v19:=u (qkK g (u16 g) v17 (u26 g))
  qFE g (u (qot g (u (qKk g)) v19)) (u (qKq g)) (u (fun z=>qZ g z (u (fun z=>qFD g z (u (qAg g a0)) (u (qKp g)) v17 (u29 g) (u (qKA g)) (u16 g) (u (qAz g (u (qzx g v9)))) v19)) (u (qCB g v18)))) (u (qKj g)) (u (fun z=>qaF g z (u29 g) v10)) v18 (u (fun z=>qKG g z a1))

private theorem qKM: g.F 12 13 15 → False:= fun a0=>
  let v10:=u (fun z=>qKF g z a0)
  let v11:=u (qCg g v10)
  let v18:=u (fun z=>qKL g z a0)
  let v23:=u (fun z=>qte g (u4 g) (u (fun z=>qlJ g z (u (qKj g)) (u (fun z=>qsC g z (u (fun z=>qbN g (u16 g) z (u26 g) v18)) v11)) (u (fun z=>qsj g (u27 g) z (u (fun z=>qKG g z a0)))))) z (u (qKr g)))
  qda g (u24 g) (u (qta g (u (fun z=>qjj g v23 z (u26 g) v18)) v11 (u12 g))) (u (fun z=>qDu g (u (fan g l29 l9c l24 l45 l5a lac v23 (u12 g) (u (fun z=>qjk g (u24 g) z (u (fun z=>qcr g (u (fun z=>qs g (u29 g) z v11)) z (u (fun z=>qhV g v11 z (u28 g))))))))) z (u (qor g v10 (u26 g) v18))))

private theorem qKN: g.T 9 12 13 → False:= fun a0=>
  qiQ g (u (qKl g)) a0 (u (qKM g))

private theorem qKO: g.T 10 12 13 → False:= fun a0=>
  let v16:=u (fun z=>qbn g (u12 g) (u27 g) z (u (qAb g (u (fun z=>qY g (u (qKk g)) z (u (fun z=>qiH g a0 z (u (qKM g)))))) (u26 g))))
  let v20:=u (qCv g (u (qKN g)) (u (fun z=>qdS g v16 z (u (qKz g)) (u (fun z=>qfC g z a0 (u (qKM g)))))))
  qDB g (u (fun z=>qdj g z (u (qKM g)) (u (qjk g (u24 g) (u (qmz g v20 (u0 g) (u12 g))))) (u (qKy g)))) (u (fun z=>qaD g (u24 g) z (u (qCH g (u (fun z=>quJ g v20 z (u (qKw g)))))) (u (fun z=>qtk g z (u (fun z=>qBt g z (u (qcl g v16 (u0 g))) (u (qKt g)))) (u (qKM g)))))) (u12 g)

private theorem qKP: g.T 5 6 9 → g.F 7 11 12 → False:= fun a0 a1=>
  let v9:=u (qCv g (u (qKN g)) (u (fun z=>qjQ g a0 z (u (qKh g)) a1)))
  qDB g (u (fun z=>qdj g z (u (qKM g)) (u (qjk g (u24 g) (u (qmz g v9 (u0 g) (u12 g))))) (u (qKy g)))) (u (fun z=>qaD g (u24 g) z (u (qCH g (u (fun z=>quJ g v9 z (u (qKw g)))))) a1)) (u12 g)

private theorem qKQ: g.T 5 6 10 → g.F 7 11 12 → False:= fun a0 a1=>
  qKP g (u (fun z=>qbn g (u12 g) (u27 g) z (u (qAo g (u (fun z=>qlD g a0 z (u (qKh g)) a1)) (u (qKO g)))))) a1

private theorem qKR: g.F 7 11 12 → False:= fun a0=>
  qKQ g (u (qqz g (u (qCR g (u (fun z=>qbb g (u0 g) z (u (qKp g)) a0)) (u (qKO g)))) (u12 g) (u27 g))) a0

private theorem qKS: g.T 11 12 13 → False:= fun a0=>
  qtk g (u (qKR g)) a0 (u (qKM g))

private theorem qKT: g.F 6 8 11 → False:= fun a0=>
  qzS g a0 (u (qKS g))

private theorem qKU: g.T 8 9 14 → False:= fun a0=>
  qAz g a0 (u (qKS g))

private theorem qKV: g.F 3 4 6 → False:= fun a0=>
  qIB g (u (qKS g)) (u (qKt g)) a0 (u (qKg g))

private theorem qKW: g.F 4 6 8 → False:= fun a0=>
  qzw g a0 (u (qKU g)) (u16 g)

private theorem qKX: False :=
  qsC g (u (qKV g)) (u (qKW g)) (u (qKT g))

end OrderedTriples

open OrderedTriples

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1.H3 := by
  intro h hp a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14
  by_contra hn
  exact qKX ⟨h, hp, hn, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩
