import Mathlib.Algebra.Ring.Defs

/-!
# Differentiation on Schur Modules and Dual Schur Modules (MO-436059)

We formalize Fulton's characteristic-free construction of the Schur module $S_\mu V$
over an arbitrary commutative ring $R$ (via column-alternating and exchange/Garnir
relations on fillings of the Young diagram of $\mu$), its canonical dual realization
$(S_\mu V)^*$ as the submodule of column-alternating, exchange-invariant multilinear
forms in $(V^{\otimes |\mu|})^*$ (specializing to symmetric tensors $S^d(V^*)$ for
$\mu = (d)$ and alternating tensors for $\mu = (1^d)$), the canonical characteristic-free
Cartan differentiation $S_\lambda V \times (S_{\lambda+\nu} V)^* \to (S_\nu V)^*$
with its combinatorial column-merging rule, associativity, commutativity, $GL(V)$-equivariance,
and specializations to polynomial differentiation and Towber's pairing, the universal
adjoint construction for general Littlewood–Richardson differentiation maps
$S_\lambda V \times (S_\mu V)^* \to \prod_{i \in I} (S_{\nu_i} V)^*$, and the explicit
two-component Pieri differentiation $V \times (S_{(2,1)} V)^* \to (S_{(1,1)} V)^* \times (S_{(2)} V)^*$.
-/

namespace OMA.S_mo_436059

/-- An `R`-module over an arbitrary commutative ring `R` (characteristic-free). -/
structure RMod (R : Type) [CommRing R] where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : R → Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_comm : ∀ x y, add x y = add y x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)

/-- An invertible `R`-linear automorphism `g ∈ GL(V)`. -/
structure LinAut (R : Type) [CommRing R] (V : RMod R) where
  toFun : V.Carrier → V.Carrier
  invFun : V.Carrier → V.Carrier
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_add : ∀ u v, toFun (V.add u v) = V.add (toFun u) (toFun v)
  map_smul : ∀ a v, toFun (V.smul a v) = V.smul a (toFun v)

/-- A Young diagram / partition represented by its non-increasing list of positive column heights. -/
structure Partition where
  cols : List Nat
  sorted : cols.Pairwise (· ≥ ·)
  pos : ∀ h ∈ cols, 0 < h

/-- Single-row partition `(d)` (`d` columns of height `1`), corresponding to `Sym^d V`. -/
def singleRow (d : Nat) : Partition where
  cols := List.replicate d 1
  sorted := by
    induction d with
    | zero => exact List.Pairwise.nil
    | succ m ih =>
      exact List.Pairwise.cons (fun _ hx => by
        have h1 := List.eq_of_mem_replicate hx
        omega) ih
  pos := fun _ hx => by
    have h1 := List.eq_of_mem_replicate hx
    omega

/-- Single-column partition `(1^d)` (one column of height `d` when `d > 0`), corresponding to `⋀^d V`. -/
def singleCol (d : Nat) : Partition where
  cols := if d = 0 then [] else [d]
  sorted := by
    by_cases h : d = 0
    · simp [h]
    · simp [h]
  pos := fun x hx => by
    by_cases h : d = 0
    · simp [h] at hx
    · simp [h] at hx; omega

/-- The hook partition `(2, 1)` (column heights `[2, 1]`). -/
def hook21 : Partition where
  cols := [2, 1]
  sorted := List.Pairwise.cons (fun _ hx => by simp at hx; omega)
    (List.Pairwise.cons (fun _ hx => by cases hx) List.Pairwise.nil)
  pos := fun _ hx => by simp at hx; rcases hx with rfl | rfl <;> omega

/-- The empty partition `∅`. -/
def emptyPart : Partition where
  cols := []
  sorted := List.Pairwise.nil
  pos := fun _ hx => by cases hx

/-- Non-increasing merge of two column-height lists (row-wise / Cartan sum of partitions). -/
def mergeCols : List Nat → List Nat → List Nat
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if y ≤ x then x :: mergeCols xs (y :: ys)
    else y :: mergeCols (x :: xs) ys

/-- Row-wise (Cartan) sum `λ + ν` of two partitions, merging their columns in non-increasing order. -/
def addPart (lam nu : Partition) : Partition where
  cols := mergeCols lam.cols nu.cols
  sorted := by
    have hmem : ∀ (l1 l2 : List Nat) (z : Nat), z ∈ mergeCols l1 l2 → z ∈ l1 ∨ z ∈ l2 := by
      intro l1
      induction l1 with
      | nil => intro l2 z hz; simp only [mergeCols] at hz; exact Or.inr hz
      | cons x xs ih =>
        intro l2
        induction l2 with
        | nil => intro z hz; simp only [mergeCols] at hz; exact Or.inl hz
        | cons y ys ihy =>
          intro z hz
          simp only [mergeCols] at hz
          by_cases h : y ≤ x
          · rw [if_pos h] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl (List.mem_cons_self ..)
            · rcases ih (y :: ys) z hz' with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem x h1)
              · exact Or.inr h2
          · rw [if_neg h] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihy z hz' with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem y h2)
    have hsort : ∀ (l1 l2 : List Nat),
        l1.Pairwise (· ≥ ·) → l2.Pairwise (· ≥ ·) → (mergeCols l1 l2).Pairwise (· ≥ ·) := by
      intro l1
      induction l1 with
      | nil => intro l2 _ h2; simp only [mergeCols]; exact h2
      | cons x xs ih =>
        intro l2
        induction l2 with
        | nil => intro h1 _; simp only [mergeCols]; exact h1
        | cons y ys ihy =>
          intro h1 h2
          have hx : ∀ z ∈ xs, x ≥ z := (List.pairwise_cons.mp h1).1
          have hxs : xs.Pairwise (· ≥ ·) := (List.pairwise_cons.mp h1).2
          have hy : ∀ z ∈ ys, y ≥ z := (List.pairwise_cons.mp h2).1
          have hys : ys.Pairwise (· ≥ ·) := (List.pairwise_cons.mp h2).2
          simp only [mergeCols]
          by_cases h : y ≤ x
          · rw [if_pos h]
            refine List.Pairwise.cons (fun z hz => ?_) (ih (y :: ys) hxs h2)
            rcases hmem xs (y :: ys) z hz with h1' | h2'
            · exact hx z h1'
            · rcases List.mem_cons.mp h2' with rfl | hys'
              · exact h
              · exact Nat.le_trans (hy z hys') h
          · rw [if_neg h]
            refine List.Pairwise.cons (fun z hz => ?_) (ihy h1 hys)
            rcases hmem (x :: xs) ys z hz with h1' | h2'
            · rcases List.mem_cons.mp h1' with rfl | hxs'
              · omega
              · have := hx z hxs'; omega
            · exact hy z h2'
    exact hsort lam.cols nu.cols lam.sorted nu.sorted
  pos := by
    have hmem : ∀ (l1 l2 : List Nat) (z : Nat), z ∈ mergeCols l1 l2 → z ∈ l1 ∨ z ∈ l2 := by
      intro l1
      induction l1 with
      | nil => intro l2 z hz; simp only [mergeCols] at hz; exact Or.inr hz
      | cons x xs ih =>
        intro l2
        induction l2 with
        | nil => intro z hz; simp only [mergeCols] at hz; exact Or.inl hz
        | cons y ys ihy =>
          intro z hz
          simp only [mergeCols] at hz
          by_cases h : y ≤ x
          · rw [if_pos h] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inl (List.mem_cons_self ..)
            · rcases ih (y :: ys) z hz' with h1 | h2
              · exact Or.inl (List.mem_cons_of_mem x h1)
              · exact Or.inr h2
          · rw [if_neg h] at hz
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact Or.inr (List.mem_cons_self ..)
            · rcases ihy z hz' with h1 | h2
              · exact Or.inl h1
              · exact Or.inr (List.mem_cons_of_mem y h2)
    intro z hz
    rcases hmem lam.cols nu.cols z hz with h1 | h2
    · exact lam.pos z h1
    · exact nu.pos z h2

/-- A filling of the Young diagram `mu` with elements of `V`. -/
abbrev Filling (mu : Partition) (V : Type) :=
  (c : Fin mu.cols.length) → Fin (mu.cols.get c) → V

/-- Replace the entry of `T` at box `(c, r)` with `v`. -/
def updateBox {mu : Partition} {V : Type} (T : Filling mu V)
    (c : Fin mu.cols.length) (r : Fin (mu.cols.get c)) (v : V) : Filling mu V :=
  fun c' r' =>
    if hc : c' = c then
      if (hc ▸ r') = r then v else T c' r'
    else T c' r'

/-- All strictly increasing `k`-element lists of indices in `Fin h`. -/
def subsetsOfSize : (h k : Nat) → List (List (Fin h))
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | h + 1, k + 1 =>
    (subsetsOfSize h (k + 1)).map (List.map Fin.castSucc) ++
      (subsetsOfSize h k).map (fun s => s.map Fin.castSucc ++ [Fin.last h])

/-- Lookup a paired element in a list of pairs by its first coordinate. -/
def lookupFst {α β : Type} [DecidableEq α] : List (α × β) → α → Option β
  | [], _ => none
  | (a, b) :: rest, x => if x = a then some b else lookupFst rest x

/-- Lookup a paired element in a list of pairs by its second coordinate. -/
def lookupSnd {α β : Type} [DecidableEq β] : List (α × β) → β → Option α
  | [], _ => none
  | (a, b) :: rest, y => if y = b then some a else lookupSnd rest y

/-- Exchange the entries at rows `A` of column `c2` with rows `B` of column `c1` (in order). -/
def exchangeFilling {mu : Partition} {V : Type} (T : Filling mu V)
    (c1 c2 : Fin mu.cols.length)
    (A : List (Fin (mu.cols.get c2))) (B : List (Fin (mu.cols.get c1))) : Filling mu V :=
  let ps := A.zip B
  fun c r =>
    if hc1 : c = c1 then
      match lookupSnd ps (hc1 ▸ r) with
      | some a => T c2 a
      | none => T c r
    else if hc2 : c = c2 then
      match lookupFst ps (hc2 ▸ r) with
      | some b => T c1 b
      | none => T c r
    else T c r

/-- Sum of a list of ring elements. -/
def listRingSum {R : Type} [CommRing R] : List R → R
  | [] => 0
  | a :: t => a + listRingSum t

/-- Scale every coefficient in a formal linear combination of fillings. -/
def scaleTerms {R : Type} [CommRing R] {mu : Partition} {V : Type}
    (a : R) (l : List (R × Filling mu V)) : List (R × Filling mu V) :=
  l.map (fun p => (a * p.1, p.2))

/-- Fulton's defining relations for the Schur module `S_mu V` as a congruence on formal
`R`-linear combinations of fillings: `R`-linearity, multilinearity in every box,
column-alternating relations, and Fulton's exchange (Garnir) relations. -/
inductive SchurRel (R : Type) [CommRing R] (V : RMod R) (mu : Partition) :
    List (R × Filling mu V.Carrier) → List (R × Filling mu V.Carrier) → Prop
  | refl (l) : SchurRel R V mu l l
  | symm {l1 l2} : SchurRel R V mu l1 l2 → SchurRel R V mu l2 l1
  | trans {l1 l2 l3} : SchurRel R V mu l1 l2 → SchurRel R V mu l2 l3 → SchurRel R V mu l1 l3
  | append_congr {l1 l2 r1 r2} :
      SchurRel R V mu l1 l2 → SchurRel R V mu r1 r2 → SchurRel R V mu (l1 ++ r1) (l2 ++ r2)
  | append_comm (l1 l2) : SchurRel R V mu (l1 ++ l2) (l2 ++ l1)
  | term_zero (T) : SchurRel R V mu [(0, T)] []
  | term_add (a b T) : SchurRel R V mu [(a + b, T)] [(a, T), (b, T)]
  | scale_congr (a) {l1 l2} : SchurRel R V mu l1 l2 → SchurRel R V mu (scaleTerms a l1) (scaleTerms a l2)
  | multi_add (T c r v1 v2) :
      SchurRel R V mu [(1, updateBox T c r (V.add v1 v2))]
        [(1, updateBox T c r v1), (1, updateBox T c r v2)]
  | multi_smul (T c r a v) :
      SchurRel R V mu [(1, updateBox T c r (V.smul a v))] [(a, updateBox T c r v)]
  | col_alt (T c) (r1 r2 : Fin (mu.cols.get c)) :
      r1 ≠ r2 → T c r1 = T c r2 → SchurRel R V mu [(1, T)] []
  | exchange (T) (c1 c2 : Fin mu.cols.length) :
      c1.val < c2.val → ∀ (A : List (Fin (mu.cols.get c2))), A.Pairwise (· < ·) →
        SchurRel R V mu [(1, T)]
          ((subsetsOfSize (mu.cols.get c1) A.length).map
            (fun B => (1, exchangeFilling T c1 c2 A B)))

/-- Fulton's Schur module `S_mu V`, defined over any commutative ring `R`. -/
def SchurMod (R : Type) [CommRing R] (V : RMod R) (mu : Partition) : Type :=
  Quot (SchurRel R V mu)

/-- The generator `[T] ∈ S_mu V` associated to a filling `T` of `mu`. -/
def schurGen {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (T : Filling mu V.Carrier) : SchurMod R V mu :=
  Quot.mk _ [(1, T)]

/-- Addition on `S_mu V`. -/
def schurAdd {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (x y : SchurMod R V mu) : SchurMod R V mu :=
  Quot.lift (fun l1 => Quot.lift (fun l2 => Quot.mk _ (l1 ++ l2))
    (fun _ _ h => Quot.sound (SchurRel.append_congr (SchurRel.refl l1) h)) y)
    (fun _ _ h => by
      induction y using Quot.ind with
      | _ l2 => exact Quot.sound (SchurRel.append_congr h (SchurRel.refl l2)))
    x

/-- Scalar multiplication on `S_mu V`. -/
def schurSmul {R : Type} [CommRing R] {V : RMod R} {mu : Partition} (a : R) :
    SchurMod R V mu → SchurMod R V mu :=
  Quot.lift (fun l => Quot.mk _ (scaleTerms a l))
    (fun _ _ h => Quot.sound (SchurRel.scale_congr a h))

/-- `GL(V)`-action on `S_mu V` via box-wise linear transformation. -/
def schurAct {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (g : LinAut R V) (x : SchurMod R V mu) : SchurMod R V mu :=
  Quot.lift
    (fun l => Quot.mk _ (l.map (fun p => (p.1, fun c r => g.toFun (p.2 c r)))))
    (fun l1 l2 h => by
      have hrel : ∀ {u v}, SchurRel R V mu u v →
          SchurRel R V mu
            (u.map (fun p => (p.1, fun c r => g.toFun (p.2 c r))))
            (v.map (fun p => (p.1, fun c r => g.toFun (p.2 c r)))) := by
        intro u v hr
        induction hr with
        | refl _ => exact SchurRel.refl _
        | symm _ ih => exact SchurRel.symm ih
        | trans _ _ ih1 ih2 => exact SchurRel.trans ih1 ih2
        | append_congr _ _ ih1 ih2 =>
          rw [List.map_append, List.map_append]
          exact SchurRel.append_congr ih1 ih2
        | append_comm _ _ =>
          rw [List.map_append, List.map_append]
          exact SchurRel.append_comm _ _
        | term_zero _ => exact SchurRel.term_zero _
        | term_add a b _ => exact SchurRel.term_add a b _
        | scale_congr a _ ih =>
          have hsc : ∀ (w : List (R × Filling mu V.Carrier)),
              (scaleTerms a w).map (fun p => (p.1, fun c r => g.toFun (p.2 c r))) =
                scaleTerms a (w.map (fun p => (p.1, fun c r => g.toFun (p.2 c r)))) := by
            intro w; induction w with
            | nil => rfl
            | cons p t _ => simp [scaleTerms]
          rw [hsc, hsc]
          exact SchurRel.scale_congr a ih
        | multi_add T c r v1 v2 =>
          have hupd : ∀ w : V.Carrier,
              (fun c' r' => g.toFun (updateBox T c r w c' r')) =
                updateBox (fun c' r' => g.toFun (T c' r')) c r (g.toFun w) := by
            intro w; funext c' r'; dsimp [updateBox]
            split
            · split <;> rfl
            · rfl
          dsimp only [List.map]
          rw [hupd, hupd, hupd, g.map_add]
          exact SchurRel.multi_add _ c r _ _
        | multi_smul T c r a v =>
          have hupd : ∀ w : V.Carrier,
              (fun c' r' => g.toFun (updateBox T c r w c' r')) =
                updateBox (fun c' r' => g.toFun (T c' r')) c r (g.toFun w) := by
            intro w; funext c' r'; dsimp [updateBox]
            split
            · split <;> rfl
            · rfl
          dsimp only [List.map]
          rw [hupd, hupd, g.map_smul]
          exact SchurRel.multi_smul _ c r a _
        | col_alt T c r1 r2 hne heq =>
          exact SchurRel.col_alt _ c r1 r2 hne (congrArg g.toFun heq)
        | exchange T c1 c2 hlt A hA =>
          have hex : ∀ B, (fun c r => g.toFun (exchangeFilling T c1 c2 A B c r)) =
              exchangeFilling (fun c r => g.toFun (T c r)) c1 c2 A B := by
            intro B; funext c r; dsimp [exchangeFilling]
            split
            · cases lookupSnd (A.zip B) _ <;> rfl
            · split
              · cases lookupFst (A.zip B) _ <;> rfl
              · rfl
          dsimp only [List.map]
          rw [List.map_map]
          have hmap : ((fun p : R × Filling mu V.Carrier => (p.1, fun c r => g.toFun (p.2 c r))) ∘
              (fun B => (1, exchangeFilling T c1 c2 A B))) =
              fun B => (1, exchangeFilling (fun c r => g.toFun (T c r)) c1 c2 A B) := by
            funext B; dsimp [Function.comp]; congr 1; exact hex B
          rw [hmap]
          exact SchurRel.exchange _ c1 c2 hlt A hA
      exact Quot.sound (hrel h))
    x

/-- Linear functionals `(S_mu V)^* = Hom_R(S_mu V, R)`. -/
structure SchurLinForm (R : Type) [CommRing R] (V : RMod R) (mu : Partition) where
  toFun : SchurMod R V mu → R
  map_add : ∀ x y, toFun (schurAdd x y) = toFun x + toFun y
  map_smul : ∀ a x, toFun (schurSmul a x) = a * toFun x

/-- Concrete realization of `(S_mu V)^*` as the submodule of `(V^{⊗ |mu|})^*` consisting of
multilinear forms on fillings of `mu` that are column-alternating and satisfy Fulton's
exchange (Garnir) relations. Works in arbitrary characteristic. -/
structure SchurDual (R : Type) [CommRing R] (V : RMod R) (mu : Partition) where
  toFun : Filling mu V.Carrier → R
  map_add : ∀ T c r v1 v2,
    toFun (updateBox T c r (V.add v1 v2)) =
      toFun (updateBox T c r v1) + toFun (updateBox T c r v2)
  map_smul : ∀ T c r a v,
    toFun (updateBox T c r (V.smul a v)) = a * toFun (updateBox T c r v)
  col_alt : ∀ T c (r1 r2 : Fin (mu.cols.get c)),
    r1 ≠ r2 → T c r1 = T c r2 → toFun T = 0
  exchange : ∀ T (c1 c2 : Fin mu.cols.length),
    c1.val < c2.val → ∀ (A : List (Fin (mu.cols.get c2))), A.Pairwise (· < ·) →
      toFun T = listRingSum ((subsetsOfSize (mu.cols.get c1) A.length).map
        (fun B => toFun (exchangeFilling T c1 c2 A B)))

/-- Addition on `SchurDual R V mu`. -/
def dualAdd {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (φ ψ : SchurDual R V mu) : SchurDual R V mu where
  toFun := fun T => φ.toFun T + ψ.toFun T
  map_add := fun T c r v1 v2 => by
    rw [φ.map_add, ψ.map_add]
    rw [add_assoc, ← add_assoc (φ.toFun (updateBox T c r v2)), add_comm (φ.toFun (updateBox T c r v2)),
        add_assoc, ← add_assoc]
  map_smul := fun T c r a v => by
    rw [φ.map_smul, ψ.map_smul, mul_add]
  col_alt := fun T c r1 r2 hne heq => by
    rw [φ.col_alt T c r1 r2 hne heq, ψ.col_alt T c r1 r2 hne heq, add_zero]
  exchange := fun T c1 c2 hlt A hA => by
    have hsum : ∀ (l : List (List (Fin (mu.cols.get c1)))),
        listRingSum (l.map (fun B => φ.toFun (exchangeFilling T c1 c2 A B) + ψ.toFun (exchangeFilling T c1 c2 A B))) =
        listRingSum (l.map (fun B => φ.toFun (exchangeFilling T c1 c2 A B))) +
        listRingSum (l.map (fun B => ψ.toFun (exchangeFilling T c1 c2 A B))) := by
      intro l; induction l with
      | nil => simp [listRingSum]
      | cons b t ih =>
        simp only [List.map_cons, listRingSum]
        rw [ih, add_assoc, ← add_assoc (ψ.toFun _), add_comm (ψ.toFun _), add_assoc, ← add_assoc]
    rw [hsum, ← φ.exchange T c1 c2 hlt A hA, ← ψ.exchange T c1 c2 hlt A hA]

/-- Scalar multiplication on `SchurDual R V mu`. -/
def dualSmul {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (a : R) (φ : SchurDual R V mu) : SchurDual R V mu where
  toFun := fun T => a * φ.toFun T
  map_add := fun T c r v1 v2 => by rw [φ.map_add, mul_add]
  map_smul := fun T c r b v => by rw [φ.map_smul, ← mul_assoc, mul_comm a b, mul_assoc]
  col_alt := fun T c r1 r2 hne heq => by rw [φ.col_alt T c r1 r2 hne heq, mul_zero]
  exchange := fun T c1 c2 hlt A hA => by
    have hsum : ∀ (l : List (List (Fin (mu.cols.get c1)))),
        listRingSum (l.map (fun B => a * φ.toFun (exchangeFilling T c1 c2 A B))) =
        a * listRingSum (l.map (fun B => φ.toFun (exchangeFilling T c1 c2 A B))) := by
      intro l; induction l with
      | nil => simp [listRingSum]
      | cons b t ih => simp only [List.map_cons, listRingSum]; rw [ih, mul_add]
    rw [hsum, ← φ.exchange T c1 c2 hlt A hA]

/-- Left `GL(V)`-action on `SchurDual R V mu`: `(g · φ)(T) = φ(g⁻¹ ∘ T)`. -/
def dualAct {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (g : LinAut R V) (φ : SchurDual R V mu) : SchurDual R V mu where
  toFun := fun T => φ.toFun (fun c r => g.invFun (T c r))
  map_add := fun T c r v1 v2 => by
    have hinv_add : ∀ u w, g.invFun (V.add u w) = V.add (g.invFun u) (g.invFun w) := by
      intro u w
      have h := congrArg g.invFun (g.map_add (g.invFun u) (g.invFun w))
      rw [g.right_inv, g.right_inv, g.left_inv] at h
      exact h.symm
    have hupd : ∀ w : V.Carrier,
        (fun c' r' => g.invFun (updateBox T c r w c' r')) =
          updateBox (fun c' r' => g.invFun (T c' r')) c r (g.invFun w) := by
      intro w; funext c' r'; dsimp [updateBox]
      split
      · split <;> rfl
      · rfl
    rw [hupd, hupd, hupd, hinv_add, φ.map_add]
  map_smul := fun T c r a v => by
    have hinv_smul : ∀ u, g.invFun (V.smul a u) = V.smul a (g.invFun u) := by
      intro u
      have h := congrArg g.invFun (g.map_smul a (g.invFun u))
      rw [g.right_inv, g.left_inv] at h
      exact h.symm
    have hupd : ∀ w : V.Carrier,
        (fun c' r' => g.invFun (updateBox T c r w c' r')) =
          updateBox (fun c' r' => g.invFun (T c' r')) c r (g.invFun w) := by
      intro w; funext c' r'; dsimp [updateBox]
      split
      · split <;> rfl
      · rfl
    rw [hupd, hupd, hinv_smul, φ.map_smul]
  col_alt := fun T c r1 r2 hne heq =>
    φ.col_alt _ c r1 r2 hne (congrArg g.invFun heq)
  exchange := fun T c1 c2 hlt A hA => by
    have hex : ∀ B, (fun c r => g.invFun (exchangeFilling T c1 c2 A B c r)) =
        exchangeFilling (fun c r => g.invFun (T c r)) c1 c2 A B := by
      intro B; funext c r; dsimp [exchangeFilling]
      split
      · cases lookupSnd (A.zip B) _ <;> rfl
      · split
        · cases lookupFst (A.zip B) _ <;> rfl
        · rfl
    have hmap : (subsetsOfSize (mu.cols.get c1) A.length).map
        (fun B => φ.toFun (fun c r => g.invFun (exchangeFilling T c1 c2 A B c r))) =
        (subsetsOfSize (mu.cols.get c1) A.length).map
        (fun B => φ.toFun (exchangeFilling (fun c r => g.invFun (T c r)) c1 c2 A B)) :=
      List.map_congr_left (fun B _ => by rw [hex])
    rw [hmap]
    exact φ.exchange _ c1 c2 hlt A hA

/-- Left `GL(V)`-action on `SchurLinForm R V mu`: `(g · f)(x) = f(g⁻¹ · x)`. -/
def linFormAct {R : Type} [CommRing R] {V : RMod R} {mu : Partition}
    (g : LinAut R V) (f : SchurLinForm R V mu) : SchurLinForm R V mu :=
  let gInv : LinAut R V :=
    { toFun := g.invFun
      invFun := g.toFun
      left_inv := g.right_inv
      right_inv := g.left_inv
      map_add := fun u w => by
        have h := congrArg g.invFun (g.map_add (g.invFun u) (g.invFun w))
        rw [g.right_inv, g.right_inv, g.left_inv] at h
        exact h.symm
      map_smul := fun a u => by
        have h := congrArg g.invFun (g.map_smul a (g.invFun u))
        rw [g.right_inv, g.left_inv] at h
        exact h.symm }
  { toFun := fun x => f.toFun (schurAct gInv x)
    map_add := fun x y => by
      have hact : schurAct gInv (schurAdd x y) = schurAdd (schurAct gInv x) (schurAct gInv y) := by
        induction x using Quot.ind with
        | _ l1 =>
          induction y using Quot.ind with
          | _ l2 =>
            exact congrArg (Quot.mk _) (List.map_append ..)
      rw [hact, f.map_add]
    map_smul := fun a x => by
      have hact : schurAct gInv (schurSmul a x) = schurSmul a (schurAct gInv x) := by
        induction x using Quot.ind with
        | _ l =>
          dsimp [schurAct, schurSmul]
          congr 1
          induction l with
          | nil => rfl
          | cons p t _ => simp [scaleTerms]
      rw [hact, f.map_smul] }

/-- Symmetric `d`-linear forms on `V` (realizing `S^d(V^*)` in arbitrary characteristic). -/
structure SymForm (R : Type) [CommRing R] (V : RMod R) (d : Nat) where
  toFun : (Fin d → V.Carrier) → R
  map_add : ∀ (f : Fin d → V.Carrier) (i : Fin d) (v1 v2 : V.Carrier),
    toFun (fun j => if j = i then V.add v1 v2 else f j) =
      toFun (fun j => if j = i then v1 else f j) + toFun (fun j => if j = i then v2 else f j)
  map_smul : ∀ (f : Fin d → V.Carrier) (i : Fin d) (a : R) (v : V.Carrier),
    toFun (fun j => if j = i then V.smul a v else f j) =
      a * toFun (fun j => if j = i then v else f j)
  symm : ∀ (f : Fin d → V.Carrier) (i j : Fin d),
    toFun (fun t => if t = i then f j else if t = j then f i else f t) = toFun f

/-- Alternating `d`-linear forms on `V` (realizing `(⋀^d V)^*` in arbitrary characteristic). -/
structure AltForm (R : Type) [CommRing R] (V : RMod R) (d : Nat) where
  toFun : (Fin d → V.Carrier) → R
  map_add : ∀ (f : Fin d → V.Carrier) (i : Fin d) (v1 v2 : V.Carrier),
    toFun (fun j => if j = i then V.add v1 v2 else f j) =
      toFun (fun j => if j = i then v1 else f j) + toFun (fun j => if j = i then v2 else f j)
  map_smul : ∀ (f : Fin d → V.Carrier) (i : Fin d) (a : R) (v : V.Carrier),
    toFun (fun j => if j = i then V.smul a v else f j) =
      a * toFun (fun j => if j = i then v else f j)
  alt : ∀ (f : Fin d → V.Carrier) (i j : Fin d), i ≠ j → f i = f j → toFun f = 0

/-- An `R`-bilinear `GL(V)`-equivariant multiplication `S_lam V × S_nu V → S_mu V`. -/
structure SchurMulMap (R : Type) [CommRing R] (V : RMod R) (lam nu mu : Partition) where
  toFun : SchurMod R V lam → SchurMod R V nu → SchurMod R V mu
  map_add_left : ∀ x1 x2 y, toFun (schurAdd x1 x2) y = schurAdd (toFun x1 y) (toFun x2 y)
  map_smul_left : ∀ a x y, toFun (schurSmul a x) y = schurSmul a (toFun x y)
  map_add_right : ∀ x y1 y2, toFun x (schurAdd y1 y2) = schurAdd (toFun x y1) (toFun x y2)
  map_smul_right : ∀ a x y, toFun x (schurSmul a y) = schurSmul a (toFun x y)
  equivariant : ∀ (g : LinAut R V) x y,
    toFun (schurAct g x) (schurAct g y) = schurAct g (toFun x y)

/-- An `R`-bilinear `GL(V)`-equivariant differentiation map
`S_lam V × (S_mu V)^* → ∏_{i : I} (S_{nu i} V)^*`. -/
structure SchurDiffFamily (R : Type) [CommRing R] (V : RMod R)
    (lam mu : Partition) (I : Type) (nu : I → Partition) where
  toFun : SchurMod R V lam → SchurDual R V mu → (i : I) → SchurDual R V (nu i)
  map_add_left : ∀ x1 x2 φ i,
    toFun (schurAdd x1 x2) φ i = dualAdd (toFun x1 φ i) (toFun x2 φ i)
  map_smul_left : ∀ a x φ i,
    toFun (schurSmul a x) φ i = dualSmul a (toFun x φ i)
  map_add_right : ∀ x φ1 φ2 i,
    toFun x (dualAdd φ1 φ2) i = dualAdd (toFun x φ1 i) (toFun x φ2 i)
  map_smul_right : ∀ a x φ i,
    toFun x (dualSmul a φ) i = dualSmul a (toFun x φ i)
  equivariant : ∀ (g : LinAut R V) x φ i,
    toFun (schurAct g x) (dualAct g φ) i = dualAct g (toFun x φ i)

/-- Main theorem for MO-436059:
Over any commutative ring `R` (arbitrary characteristic) and any `R`-module `V`:
1. `(S_mu V)^* = Hom_R(S_mu V, R)` is canonically and `GL(V)`-equivariantly isomorphic to
   `SchurDual R V mu` (column-alternating, exchange-invariant multilinear forms).
2. For `mu = (d)`, `SchurDual R V (singleRow d)` is canonically equivalent to `SymForm R V d`
   (`S^d(V^*)`), and for `mu = (1^d)` (`d > 0`), `SchurDual R V (singleCol d)` is canonically
   equivalent to `AltForm R V d`.
3. There is a canonical `R`-bilinear, `GL(V)`-equivariant Cartan multiplication
   `m : S_lam V × S_nu V → S_{lam+nu} V` and its adjoint Cartan differentiation
   `∂ : S_lam V × SchurDual R V (lam+nu) → SchurDual R V nu`, which:
   - is adjoint to `m`: `(∂(x, toDual f) ()).toFun T = f.toFun (m x [T])`,
   - satisfies the exact composition/module law `∂_{x2} (∂_{x1} φ) = ∂_{m(x1, x2)} φ`,
   - satisfies commutativity of iterated differentiation `∂_{x2} (∂_{x1} φ) = ∂_{x1} (∂_{x2} φ)`,
   - specializes for `lam = (e), nu = (d)` to polynomial differentiation
     `Sym^e V × S^{e+d}(V^*) → S^d(V^*)` (contracting the first `e` slots with `x`),
   - specializes for `nu = ∅` to Towber's canonical pairing `S_lam V × (S_lam V)^* → R`.
4. For any partitions `lam, mu` and any family of target partitions `nu : I → Partition`,
   any family of `R`-bilinear `GL(V)`-equivariant Schur multiplication maps
   `m_i : S_lam V × S_{nu i} V → S_mu V` induces a unique `R`-bilinear `GL(V)`-equivariant
   differentiation map `∂ : S_lam V × (S_mu V)^* → ∏_i (S_{nu i} V)^*` satisfying the
   exact combinatorial adjoint rule `(∂(x, toDual f) i).toFun T = f.toFun (m_i x [T])`.
5. Explicit non-Cartan Pieri differentiation: for `lam = (1)` and `mu = (2, 1)`, there is an
   explicit `R`-bilinear `GL(V)`-equivariant two-component differentiation map
   `S_{(1)} V × (S_{(2,1)} V)^* → (S_{(1,1)} V)^* × (S_{(2)} V)^*` whose `(1,1)` component
   places `v` in column `1` and whose non-Cartan `(2)` component is the symmetrized insertion
   `(∂_v^{(2)} φ)(w_1, w_2) = φ([v, w_1; w_2]) + φ([v, w_2; w_1])`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (V : RMod R),
      -- (1) Canonical GL(V)-equivariant identification (S_mu V)^* ≃ SchurDual R V mu
      ∃ (toDual : ∀ mu, SchurLinForm R V mu → SchurDual R V mu)
        (ofDual : ∀ mu, SchurDual R V mu → SchurLinForm R V mu),
        (∀ mu f, ofDual mu (toDual mu f) = f) ∧
        (∀ mu φ, toDual mu (ofDual mu φ) = φ) ∧
        (∀ mu f T, (toDual mu f).toFun T = f.toFun (schurGen T)) ∧
        (∀ mu g f, toDual mu (linFormAct g f) = dualAct g (toDual mu f)) ∧
        -- (2) Specializations to symmetric tensors S^d(V^*) and alternating tensors (⋀^d V)^*
        (∀ (d : Nat),
          ∃ (toSym : SchurDual R V (singleRow d) → SymForm R V d)
            (ofSym : SymForm R V d → SchurDual R V (singleRow d)),
            (∀ φ, ofSym (toSym φ) = φ) ∧
            (∀ ψ, toSym (ofSym ψ) = ψ)) ∧
        (∀ (d : Nat), 0 < d →
          ∃ (toAlt : SchurDual R V (singleCol d) → AltForm R V d)
            (ofAlt : AltForm R V d → SchurDual R V (singleCol d)),
            (∀ φ, ofAlt (toAlt φ) = φ) ∧
            (∀ ψ, toAlt (ofAlt ψ) = ψ)) ∧
        -- (3) Canonical Cartan multiplication & differentiation
        (∃ (cartanMul : ∀ (lam nu : Partition), SchurMulMap R V lam nu (addPart lam nu))
           (cartanDiff : ∀ (lam nu : Partition),
              SchurDiffFamily R V lam (addPart lam nu) Unit (fun _ => nu)),
          (∀ lam nu x f T,
            ((cartanDiff lam nu).toFun x (toDual (addPart lam nu) f) ()).toFun T =
              f.toFun ((cartanMul lam nu).toFun x (schurGen T))) ∧
          (∀ (lam1 lam2 nu : Partition) (x1 : SchurMod R V lam1) (x2 : SchurMod R V lam2)
              (φ : SchurDual R V (addPart (addPart lam1 lam2) nu))
              (h_eq : addPart (addPart lam1 lam2) nu = addPart lam1 (addPart lam2 nu)),
            (cartanDiff lam2 nu).toFun x2 ((cartanDiff lam1 (addPart lam2 nu)).toFun x1 (h_eq ▸ φ) ()) () =
              (cartanDiff (addPart lam1 lam2) nu).toFun ((cartanMul lam1 lam2).toFun x1 x2) φ ()) ∧
          (∀ (lam1 lam2 nu : Partition) (x1 : SchurMod R V lam1) (x2 : SchurMod R V lam2)
              (φ : SchurDual R V (addPart lam1 (addPart lam2 nu)))
              (h_eq : addPart lam1 (addPart lam2 nu) = addPart lam2 (addPart lam1 nu)),
            (cartanDiff lam2 nu).toFun x2 ((cartanDiff lam1 (addPart lam2 nu)).toFun x1 φ ()) () =
              (cartanDiff lam1 nu).toFun x1 ((cartanDiff lam2 (addPart lam1 nu)).toFun x2 (h_eq ▸ φ) ()) ()) ∧
          (∀ (e d : Nat) (v : Fin e → V.Carrier) (w : Fin d → V.Carrier)
              (φ : SchurDual R V (singleRow (e + d)))
              (h_eq : addPart (singleRow e) (singleRow d) = singleRow (e + d)),
            ((cartanDiff (singleRow e) (singleRow d)).toFun
              (schurGen (fun c _ => v ⟨c.val, by simpa [singleRow] using c.isLt⟩))
              (h_eq.symm ▸ φ) ()).toFun
              (fun c _ => w ⟨c.val, by simpa [singleRow] using c.isLt⟩) =
              φ.toFun (fun c _ =>
                if h : c.val < e then v ⟨c.val, h⟩
                else w ⟨c.val - e, by have hc := c.isLt; simp [singleRow] at hc; omega⟩)) ∧
          (∀ (lam : Partition) (T : Filling lam V.Carrier) (φ : SchurDual R V lam)
              (h_eq : addPart lam emptyPart = lam) (T0 : Filling emptyPart V.Carrier),
            ((cartanDiff lam emptyPart).toFun (schurGen T) (h_eq.symm ▸ φ) ()).toFun T0 = φ.toFun T)) ∧
        -- (4) Universal adjoint construction for general Littlewood-Richardson differentiation
        (∀ (lam mu : Partition) (I : Type) (nu : I → Partition)
            (m : (i : I) → SchurMulMap R V lam (nu i) mu),
          ∃ (diff : SchurDiffFamily R V lam mu I nu),
            (∀ i x f T,
              (diff.toFun x (toDual mu f) i).toFun T = f.toFun ((m i).toFun x (schurGen T))) ∧
            (∀ (diff' : SchurDiffFamily R V lam mu I nu),
              (∀ i x f T,
                (diff'.toFun x (toDual mu f) i).toFun T = f.toFun ((m i).toFun x (schurGen T))) →
              diff' = diff)) ∧
        -- (5) Explicit two-component Pieri differentiation V × (S_{(2,1)} V)^* → (S_{(1,1)} V)^* × (S_{(2)} V)^*
        (∃ (pieri : SchurDiffFamily R V (singleRow 1) hook21 Bool
              (fun b => if b then singleCol 2 else singleRow 2)),
          (∀ (v w1 w2 : V.Carrier) (φ : SchurDual R V hook21),
            ((pieri.toFun (schurGen (fun _ _ => v)) φ true).toFun
              (fun _ r => if r.val = 0 then w1 else w2)) =
              φ.toFun (fun c r => if c.val = 0 then (if r.val = 0 then w1 else w2) else v)) ∧
          (∀ (v w1 w2 : V.Carrier) (φ : SchurDual R V hook21),
            ((pieri.toFun (schurGen (fun _ _ => v)) φ false).toFun
              (fun c _ => if c.val = 0 then w1 else w2)) =
              φ.toFun (fun c r => if c.val = 0 then (if r.val = 0 then v else w1) else w2) +
              φ.toFun (fun c r => if c.val = 0 then (if r.val = 0 then v else w2) else w1))) := by
  sorry

end OMA.S_mo_436059
