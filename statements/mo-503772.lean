import Mathlib.Init

/-!
# MathOverflow 503772: Relation of two notions of n-ineffable cardinal

Source: https://mathoverflow.net/questions/503772
Title: Relation of two notions of n-ineffable cardinal

Compares two notions of n-ineffability relative to an ideal I on a strictly linearly ordered
set (kappa, <):
1. Baumgartner-Friedman n-ineffability: every 2-coloring of [kappa]^(n+1) admits an I-positive
   subset D where the color depends only on the least coordinate (and the stronger homogeneous
   version where the color is constant on [D]^(n+1)).
2. Iterated ineffable ideals (Baumgartner; Cody-Holy arXiv:2105.01776):
   - colMinIdeal I: subsets A admitting a 2-coloring of [kappa]^2 with no I-positive subset
     of A on which the color depends only on the least coordinate.
   - homIdeal k I: subsets A admitting a 2-coloring of [kappa]^k with no I-positive
     homogeneous subset of A.
   - listIdeal k J: subsets A admitting a coherent-failure list <L_alpha : [alpha]^k -> Bool>
     such that for every global b : [kappa]^k -> Bool, the coherence set
     {alpha in A | b|_{[alpha]^k} = L_alpha} lies in J.

We formalize:
- Basic ideal-operator properties (containment of I, downward closure, monotonicity in I)
  for colMinIdeal, homIdeal, and listIdeal.
- The n = 2 homogeneous implication from the MathOverflow answer: if kappa is not in
  listIdeal 2 (homIdeal 2 I), then every 2-coloring of [kappa]^3 has an I-positive
  homogeneous subset (and hence one where the color depends only on the least coordinate).
- The general n-step induction (for all n >= 1) showing that the iterated ideal notion
  implies Baumgartner-Friedman n-ineffability (both the least-coordinate-dependent version
  starting from colMinIdeal and the constant-color homogeneous version starting from homIdeal).
- Concrete non-degeneracy witnesses on (Nat, <) with the bounded ideal (whose positive sets
  are the unbounded/cofinal subsets of Nat): concrete 2-colorings of [Nat]^3 and [Nat]^2
  that fail homogeneity / least-coordinate dependence on all of Nat yet are homogeneous on
  the bounded-positive set of even natural numbers.
-/

namespace OMA.S_mo_503772

/-- A strict linear order on a type kappa. -/
structure StrictLinOrder (kappa : Type) where
  lt : kappa -> kappa -> Prop
  irrefl : ∀ x, ¬ lt x x
  trans : ∀ x y z, lt x y -> lt y z -> lt x z
  trich : ∀ x y, lt x y ∨ x = y ∨ lt y x

/-- A proper ideal on the power set P(kappa) = (kappa -> Prop). -/
structure Ideal (kappa : Type) where
  mem : (kappa -> Prop) -> Prop
  empty_mem : mem (fun _ => False)
  downward : ∀ A B, (∀ x, B x -> A x) -> mem A -> mem B
  union_mem : ∀ A B, mem A -> mem B -> mem (fun x => A x ∨ B x)
  univ_not_mem : ¬ mem (fun _ => True)

/-- A subset A is I-positive if it does not belong to I. -/
def IdealPos {kappa : Type} (I : (kappa -> Prop) -> Prop) (A : kappa -> Prop) : Prop :=
  ¬ I A

/-- Subset inclusion for predicates on kappa. -/
def Sub {kappa : Type} (B A : kappa -> Prop) : Prop :=
  ∀ x, B x -> A x

/-- Strictly increasing k-tuples in (kappa, O.lt), representing [kappa]^k. -/
structure IncTuple {kappa : Type} (O : StrictLinOrder kappa) (k : Nat) where
  val : Fin k -> kappa
  strictMono : ∀ i j : Fin k, i.val < j.val -> O.lt (val i) (val j)

/-- An increasing k-tuple lies inside a subset A if all its coordinates belong to A. -/
def TupleIn {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (A : kappa -> Prop) (t : IncTuple O k) : Prop :=
  ∀ i : Fin k, A (t.val i)

/-- An increasing k-tuple lies strictly below an element alpha in (kappa, O.lt). -/
def TupleBelow {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (alpha : kappa) (t : IncTuple O k) : Prop :=
  ∀ i : Fin k, O.lt (t.val i) alpha

/-- A 2-coloring c of [kappa]^(k + 1) is homogeneous on D with color i. -/
def IsHomogeneous {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (c : IncTuple O k -> Bool) (D : kappa -> Prop) (i : Bool) : Prop :=
  ∀ t : IncTuple O k, TupleIn D t -> c t = i

/-- A 2-coloring c of [kappa]^(k + 1) depends only on the least coordinate on D. -/
def DependsOnLeast {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (c : IncTuple O (k + 1) -> Bool) (D : kappa -> Prop) : Prop :=
  ∃ g : kappa -> Bool, ∀ t : IncTuple O (k + 1),
    TupleIn D t -> c t = g (t.val ⟨0, Nat.zero_lt_succ k⟩)

/-- Baumgartner-Friedman n-ineffability relative to I (least-coordinate dependence on [D]^(n+1)):
    every 2-coloring of [kappa]^(n+1) admits an I-positive subset D subseteq A on which
    the color depends only on the least coordinate. -/
def HasMinCoordProp {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) (n : Nat) (A : kappa -> Prop) : Prop :=
  ∀ c : IncTuple O (n + 1) -> Bool,
    ∃ D : kappa -> Prop, Sub D A ∧ IdealPos I D ∧ DependsOnLeast c D

/-- Homogeneous n-ineffability relative to I: every 2-coloring of [kappa]^(n+1) admits an
    I-positive subset D subseteq A and a color i such that c is constant equal to i on [D]^(n+1). -/
def HasHomProp {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) (n : Nat) (A : kappa -> Prop) : Prop :=
  ∀ c : IncTuple O (n + 1) -> Bool,
    ∃ D : kappa -> Prop, ∃ i : Bool, Sub D A ∧ IdealPos I D ∧ IsHomogeneous c D i

/-- Cody-Holy / Baumgartner base ineffable ideal operator I(I) from the question:
    A belongs to colMinIdeal O I iff there is a 2-coloring f of [kappa]^2 such that every
    B subseteq A on which f depends only on the least coordinate belongs to I. -/
def colMinIdeal {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) (A : kappa -> Prop) : Prop :=
  ∃ f : IncTuple O 2 -> Bool, ∀ B : kappa -> Prop,
    Sub B A -> DependsOnLeast f B -> I B

/-- Homogeneous base ideal operator: A belongs to homIdeal O k I iff there is a 2-coloring
    f of [kappa]^k such that every f-homogeneous B subseteq A belongs to I. -/
def homIdeal {kappa : Type} (O : StrictLinOrder kappa) (k : Nat)
    (I : (kappa -> Prop) -> Prop) (A : kappa -> Prop) : Prop :=
  ∃ f : IncTuple O k -> Bool, ∀ B : kappa -> Prop, ∀ i : Bool,
    Sub B A -> IsHomogeneous f B i -> I B

/-- A k-list assigns to each alpha in kappa a local 2-coloring of [alpha]^k. -/
def LocalList {kappa : Type} (O : StrictLinOrder kappa) (k : Nat) : Type :=
  (alpha : kappa) -> (t : IncTuple O k) -> TupleBelow alpha t -> Bool

/-- The coherence set of a global 2-coloring b : [kappa]^k -> Bool with a k-list L inside A:
    {alpha in A | forall t in [alpha]^k, b(t) = L_alpha(t)}. -/
def coherenceSet {kappa : Type} {O : StrictLinOrder kappa} {k : Nat}
    (A : kappa -> Prop) (L : LocalList O k) (b : IncTuple O k -> Bool) : kappa -> Prop :=
  fun alpha => A alpha ∧ ∀ (t : IncTuple O k) (ht : TupleBelow alpha t), b t = L alpha t ht

/-- The k-list ineffable ideal operator: A belongs to listIdeal O k J iff there is a k-list L
    such that for every global b : [kappa]^k -> Bool, the coherence set lies in J. -/
def listIdeal {kappa : Type} (O : StrictLinOrder kappa) (k : Nat)
    (J : (kappa -> Prop) -> Prop) (A : kappa -> Prop) : Prop :=
  ∃ L : LocalList O k, ∀ b : IncTuple O k -> Bool, J (coherenceSet A L b)

/-- Iterated ineffable ideal (least-coordinate base):
    stage 0 is I; stage 1 is colMinIdeal O I; stage (m + 2) applies listIdeal (m + 2)
    to stage (m + 1). -/
def iterMinIdeal {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) : Nat -> (kappa -> Prop) -> Prop
  | 0 => I
  | 1 => colMinIdeal O I
  | m + 2 => listIdeal O (m + 2) (iterMinIdeal O I (m + 1))

/-- Iterated homogeneous ineffable ideal:
    stage 0 is I; stage 1 is homIdeal O 2 I; stage (m + 2) applies listIdeal (m + 2)
    to stage (m + 1). -/
def iterHomIdeal {kappa : Type} (O : StrictLinOrder kappa)
    (I : (kappa -> Prop) -> Prop) : Nat -> (kappa -> Prop) -> Prop
  | 0 => I
  | 1 => homIdeal O 2 I
  | m + 2 => listIdeal O (m + 2) (iterHomIdeal O I (m + 1))

/-- Standard strict linear order on Nat. -/
def natOrder : StrictLinOrder Nat where
  lt := fun x y => x < y
  irrefl := Nat.lt_irrefl
  trans := fun _ _ _ => Nat.lt_trans
  trich := Nat.lt_trichotomy

/-- The bounded (Frechet) ideal on Nat: subsets contained in some initial segment [0, N]. -/
def boundedIdeal : Ideal Nat where
  mem := fun A => ∃ N : Nat, ∀ n : Nat, A n -> n ≤ N
  empty_mem := ⟨0, fun _ h => False.elim h⟩
  downward := fun _ _ hsub ⟨N, hN⟩ => ⟨N, fun n hn => hN n (hsub n hn)⟩
  union_mem := fun _ _ ⟨N1, h1⟩ ⟨N2, h2⟩ =>
    ⟨Nat.max N1 N2, fun n hn =>
      Or.elim hn
        (fun ha => Nat.le_trans (h1 n ha) (Nat.le_max_left N1 N2))
        (fun hb => Nat.le_trans (h2 n hb) (Nat.le_max_right N1 N2))⟩
  univ_not_mem := fun ⟨N, hN⟩ =>
    Nat.not_succ_le_self N (hN (N + 1) trivial)

/-- The set of even natural numbers. -/
def evenSet : Nat -> Prop := fun n => n % 2 = 0

/-- Concrete 2-coloring of [Nat]^3 depending only on the parity of the least coordinate. -/
def parityColor3 (t : IncTuple natOrder 3) : Bool :=
  decide (t.val ⟨0, by decide⟩ % 2 = 0)

/-- Concrete 2-coloring of [Nat]^2 depending on the parity of the second coordinate. -/
def secondParityColor2 (t : IncTuple natOrder 2) : Bool :=
  decide (t.val ⟨1, by decide⟩ % 2 = 0)

/-- Main theorem (MO 503772):
    (1) Operator properties: for any proper ideal I on (kappa, O), colMinIdeal, homIdeal,
        and listIdeal each contain I, are downward-closed, and are monotone in I.
    (2) Answer's n = 2 theorem: if kappa is not in listIdeal 2 (homIdeal 2 I), then every
        2-coloring of [kappa]^3 admits an I-positive homogeneous subset D (and hence D also
        satisfies Baumgartner-Friedman least-coordinate dependence).
    (3) General n-step implication (least-coordinate version): for every n >= 1 and subset A,
        if A is not in iterMinIdeal O I n, then A satisfies HasMinCoordProp O I n.
    (4) General n-step implication (homogeneous version): for every n >= 1 and subset A,
        if A is not in iterHomIdeal O I n, then A satisfies HasHomProp O I n (and hence
        also HasMinCoordProp O I n).
    (5) Concrete non-degeneracy witnesses on (Nat, natOrder) with boundedIdeal:
        evenSet is boundedIdeal-positive; parityColor3 is not homogeneous on all of Nat
        yet is homogeneous with color true on evenSet; secondParityColor2 does not depend
        only on the least coordinate on all of Nat yet is homogeneous with color true on
        evenSet. -/
theorem main :
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa) (A : kappa -> Prop),
      I.mem A ->
        colMinIdeal O I.mem A ∧
        (∀ k : Nat, homIdeal O k I.mem A) ∧
        (∀ k : Nat, listIdeal O k I.mem A)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I J : (kappa -> Prop) -> Prop),
      (∀ X, I X -> J X) ->
        (∀ A, colMinIdeal O I A -> colMinIdeal O J A) ∧
        (∀ k A, homIdeal O k I A -> homIdeal O k J A) ∧
        (∀ k A, listIdeal O k I A -> listIdeal O k J A)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa) (A B : kappa -> Prop),
      Sub B A ->
        (colMinIdeal O I.mem A -> colMinIdeal O I.mem B) ∧
        (∀ k, homIdeal O k I.mem A -> homIdeal O k I.mem B) ∧
        (∀ k, listIdeal O k I.mem A -> listIdeal O k I.mem B)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa),
      IdealPos (listIdeal O 2 (homIdeal O 2 I.mem)) (fun _ => True) ->
        HasHomProp O I.mem 2 (fun _ => True) ∧ HasMinCoordProp O I.mem 2 (fun _ => True)) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa)
        (n : Nat) (A : kappa -> Prop),
      n ≥ 1 -> IdealPos (iterMinIdeal O I.mem n) A -> HasMinCoordProp O I.mem n A) ∧
    (∀ (kappa : Type) (O : StrictLinOrder kappa) (I : Ideal kappa)
        (n : Nat) (A : kappa -> Prop),
      n ≥ 1 -> IdealPos (iterHomIdeal O I.mem n) A ->
        HasHomProp O I.mem n A ∧ HasMinCoordProp O I.mem n A) ∧
    (IdealPos boundedIdeal.mem evenSet ∧
      (∀ i : Bool, ¬ IsHomogeneous parityColor3 (fun _ => True) i) ∧
      IsHomogeneous parityColor3 evenSet true ∧
      ¬ DependsOnLeast secondParityColor2 (fun _ => True) ∧
      IsHomogeneous secondParityColor2 evenSet true) := by
  sorry

end OMA.S_mo_503772
