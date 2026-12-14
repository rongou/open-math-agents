import Mathlib.Logic.Basic

/-!
# Unique Integral Torus Structure on a Split Torus over a Non-Archimedean Local Field (MO 208148)

Let `F` be a non-archimedean local field with discrete valuation `v : F → Z ∪ {∞}` and ring of
integers `O = {x ∈ F | v(x) ≥ 0}`, and let `T = (G_m)^r` be an `F`-split torus of rank `r`.
We formalize the coordinate commutative Hopf algebra `R[Z^r]` of the split `R`-torus
`(G_m,R)^r` over any integral domain `R` (with multiplication, counit, comultiplication,
and tensor square `R[Z^r] ⊗_R R[Z^r] ≅ R[Z^{r+r}]`), and state the complete theorem
explaining the meaning and proof of the uniqueness of the `O`-torus structure on `T`:

1. **Fraction field**: `O` is an integral domain whose canonical embedding into `F` has
   fraction field `F`.
2. **Group-like rigidity**: Over any integral domain `R`, the group-like elements of `R[Z^r]`
   (`Δ(x) = x ⊗ x`, `ε(x) = 1`) are precisely the basis monomials `e_m` (`m ∈ Z^r`).
3. **Character-lattice anti-equivalence**: Over any integral domain `R`, every `R`-Hopf
   homomorphism `R[Z^s] → R[Z^r]` arises from a unique group homomorphism `α : Z^s → Z^r`.
4. **Unique integral extension**: Base change along `O ↪ F` gives a bijection between `O`-Hopf
   homomorphisms `O[Z^s] → O[Z^r]` and `F`-Hopf homomorphisms `F[Z^s] → F[Z^r]`.
5. **Unique `O`-torus structure on `T = (G_m,F)^r`**:
   - *Subalgebra uniqueness*: For any `F`-Hopf isomorphism `φ : F[Z^{r'}] ≃ F[Z^r]`, the
     integral lattice `φ(O[Z^{r'}]) ⊆ F[Z^r]` coincides with the standard `O[Z^r] ⊆ F[Z^r]`.
   - *Categorical uniqueness*: Any two `O`-torus models `(r₁, φ₁)` and `(r₂, φ₂)` of
     `T = (G_m,F)^r` are connected by a unique `O`-Hopf isomorphism
     `ψ : O[Z^{r₁}] ≃ O[Z^{r₂}]` compatible with the generic-fiber identifications.
6. **Integral points**: In `T(F) = (F^×)^r`, the subgroup `T(O) = (O^×)^r` is the unique
   maximal bounded subgroup with respect to the discrete valuation on `F`.
-/

namespace OMA.S_mo_208148

/-! ## 1. Commutative Rings, Integral Domains, Fields, and Discrete Valuations -/

structure CommRingData where
  Carrier : Type
  zero : Carrier
  one : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  mul : Carrier → Carrier → Carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_comm : ∀ a b, add a b = add b a
  neg_add : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)

structure IntegralDomainData extends CommRingData where
  one_ne_zero : one ≠ zero
  mul_eq_zero : ∀ a b, mul a b = zero → a = zero ∨ b = zero

structure FieldData extends IntegralDomainData where
  inv : Carrier → Carrier
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one

structure RingHom (R S : CommRingData) where
  toFun : R.Carrier → S.Carrier
  map_zero : toFun R.zero = S.zero
  map_one : toFun R.one = S.one
  map_add : ∀ a b, toFun (R.add a b) = S.add (toFun a) (toFun b)
  map_mul : ∀ a b, toFun (R.mul a b) = S.mul (toFun a) (toFun b)

/-- Addition on `Z ∪ {∞}` represented as `Option Int` (`none = ∞`). -/
def optIntAdd : Option Int → Option Int → Option Int
  | some a, some b => some (a + b)
  | _, _ => none

/-- Order `≤` on `Z ∪ {∞}` (`none = ∞` is the top element). -/
def optIntLe : Option Int → Option Int → Prop
  | _, none => True
  | none, some _ => False
  | some a, some b => a ≤ b

/-- Minimum on `Z ∪ {∞}`. -/
def optIntMin : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

/-- Discrete valuation on a field `F` (modeling a non-archimedean local field). -/
structure DiscreteValRingData (F : FieldData) where
  val : F.Carrier → Option Int
  val_eq_none_iff : ∀ x, val x = none ↔ x = F.zero
  val_one : val F.one = some 0
  val_mul : ∀ x y, val (F.mul x y) = optIntAdd (val x) (val y)
  val_add : ∀ x y, optIntLe (optIntMin (val x) (val y)) (val (F.add x y))
  val_neg : ∀ x, val (F.neg x) = val x
  uniformizer : F.Carrier
  val_uniformizer : val uniformizer = some 1

/-- The ring of integers `O = {x ∈ F | v(x) ≥ 0}` as an integral domain. -/
def ringOfIntegers {F : FieldData} (D : DiscreteValRingData F) : IntegralDomainData where
  Carrier := {x : F.Carrier // optIntLe (some 0) (D.val x)}
  zero := ⟨F.zero, by rw [(D.val_eq_none_iff F.zero).mpr rfl]; trivial⟩
  one := ⟨F.one, by rw [D.val_one]; exact Int.le_refl 0⟩
  add a b := ⟨F.add a.1 b.1, by
    have h := D.val_add a.1 b.1
    cases ha : D.val a.1 with
    | none =>
      rw [ha] at h; dsimp only [optIntMin] at h
      cases hb : D.val b.1 with
      | none =>
        rw [hb] at h; cases hxy : D.val (F.add a.1 b.1) with
        | none => trivial
        | some k => rw [hxy] at h; exact False.elim h
      | some kb =>
        have hkb : 0 ≤ kb := by have h' := b.2; rw [hb] at h'; exact h'
        rw [hb] at h; cases hxy : D.val (F.add a.1 b.1) with
        | none => trivial
        | some k => rw [hxy] at h; exact Int.le_trans hkb h
    | some ka =>
      have hka : 0 ≤ ka := by have h' := a.2; rw [ha] at h'; exact h'
      cases hb : D.val b.1 with
      | none =>
        rw [ha, hb] at h; dsimp only [optIntMin] at h
        cases hxy : D.val (F.add a.1 b.1) with
        | none => trivial
        | some k => rw [hxy] at h; exact Int.le_trans hka h
      | some kb =>
        have hkb : 0 ≤ kb := by have h' := b.2; rw [hb] at h'; exact h'
        rw [ha, hb] at h; dsimp only [optIntMin] at h
        cases hxy : D.val (F.add a.1 b.1) with
        | none => trivial
        | some k =>
          rw [hxy] at h
          have hmin : 0 ≤ min ka kb := by omega
          exact Int.le_trans hmin h⟩
  neg a := ⟨F.neg a.1, by rw [D.val_neg]; exact a.2⟩
  mul a b := ⟨F.mul a.1 b.1, by
    rw [D.val_mul]
    cases ha : D.val a.1 with
    | none => trivial
    | some ka =>
      cases hb : D.val b.1 with
      | none => trivial
      | some kb =>
        have hka : 0 ≤ ka := by have h' := a.2; rw [ha] at h'; exact h'
        have hkb : 0 ≤ kb := by have h' := b.2; rw [hb] at h'; exact h'
        dsimp only [optIntAdd, optIntLe]; omega⟩
  add_assoc a b c := Subtype.ext (F.add_assoc a.1 b.1 c.1)
  zero_add a := Subtype.ext (F.zero_add a.1)
  add_comm a b := Subtype.ext (F.add_comm a.1 b.1)
  neg_add a := Subtype.ext (F.neg_add a.1)
  mul_assoc a b c := Subtype.ext (F.mul_assoc a.1 b.1 c.1)
  one_mul a := Subtype.ext (F.one_mul a.1)
  mul_comm a b := Subtype.ext (F.mul_comm a.1 b.1)
  left_distrib a b c := Subtype.ext (F.left_distrib a.1 b.1 c.1)
  one_ne_zero h := F.one_ne_zero (congrArg Subtype.val h)
  mul_eq_zero a b h := by
    rcases F.mul_eq_zero a.1 b.1 (congrArg Subtype.val h) with ha | hb
    · exact Or.inl (Subtype.ext ha)
    · exact Or.inr (Subtype.ext hb)

/-- Canonical inclusion `O ↪ F`. -/
def valRingEmbed {F : FieldData} (D : DiscreteValRingData F) :
    RingHom (ringOfIntegers D).toCommRingData F.toCommRingData where
  toFun := Subtype.val
  map_zero := rfl
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

/-! ## 2. Character Lattice `Z^r` and Homomorphisms -/

/-- Elements of the free abelian group `Z^r`. -/
abbrev IntVec (r : Nat) := Fin r → Int

def vecZero (r : Nat) : IntVec r := fun _ => 0

def vecAdd {r : Nat} (u v : IntVec r) : IntVec r := fun i => u i + v i

def vecSub {r : Nat} (u v : IntVec r) : IntVec r := fun i => u i - v i

def vecCat {r : Nat} (u v : IntVec r) : IntVec (r + r) :=
  fun i => if h : i.val < r then u ⟨i.val, h⟩ else v ⟨i.val - r, by omega⟩

def vecFst {r : Nat} (w : IntVec (r + r)) : IntVec r :=
  fun i => w ⟨i.val, by omega⟩

def vecSnd {r : Nat} (w : IntVec (r + r)) : IntVec r :=
  fun i => w ⟨i.val + r, by omega⟩

/-- Constructive boolean equality on `Fin r → Int`. -/
def vecEqBoolAux : ∀ (n : Nat), (Fin n → Int) → (Fin n → Int) → Bool
  | 0, _, _ => true
  | n + 1, u, v =>
    decide (u ⟨0, Nat.zero_lt_succ n⟩ = v ⟨0, Nat.zero_lt_succ n⟩) &&
      vecEqBoolAux n (fun i => u i.succ) (fun i => v i.succ)

def vecEqBool {r : Nat} (u v : IntVec r) : Bool := vecEqBoolAux r u v

/-- Group homomorphisms `Z^s → Z^r`. -/
structure IntVecHom (s r : Nat) where
  toFun : IntVec s → IntVec r
  map_add : ∀ u v, toFun (vecAdd u v) = vecAdd (toFun u) (toFun v)

/-! ## 3. Coordinate Hopf Algebra `R[Z^r]` of the Split Torus `(G_m,R)^r` -/

/-- Coefficient of monomial `m ∈ Z^r` in a finite formal sum. -/
def evalCoeff (R : CommRingData) {r : Nat} : List (IntVec r × R.Carrier) → IntVec r → R.Carrier
  | [], _ => R.zero
  | (k, c) :: rest, m =>
    if vecEqBool k m then R.add c (evalCoeff R rest m) else evalCoeff R rest m

/-- Equivalence of formal sums by coefficient equality on all monomials. -/
def laurentRel (R : CommRingData) (r : Nat) (l₁ l₂ : List (IntVec r × R.Carrier)) : Prop :=
  ∀ m : IntVec r, evalCoeff R l₁ m = evalCoeff R l₂ m

/-- Coordinate ring `R[Z^r]` of the split `R`-torus `(G_m,R)^r`. -/
def Laurent (R : CommRingData) (r : Nat) : Type :=
  Quot (laurentRel R r)

/-- Basis monomial `e_m ∈ R[Z^r]` for `m ∈ Z^r`. -/
def monomial (R : CommRingData) {r : Nat} (m : IntVec r) : Laurent R r :=
  Quot.mk _ [(m, R.one)]

def laurentZero (R : CommRingData) (r : Nat) : Laurent R r :=
  Quot.mk _ []

def laurentOne (R : CommRingData) (r : Nat) : Laurent R r :=
  monomial R (vecZero r)

def laurentCoeff (R : CommRingData) {r : Nat} (x : Laurent R r) (m : IntVec r) : R.Carrier :=
  Quot.lift (fun l => evalCoeff R l m) (fun _ _ h => h m) x

def listMemVec {r : Nat} (k : IntVec r) : List (IntVec r) → Bool
  | [] => false
  | x :: xs => vecEqBool k x || listMemVec k xs

def dedupVec {r : Nat} : List (IntVec r) → List (IntVec r)
  | [] => []
  | x :: xs => if listMemVec x xs then dedupVec xs else x :: dedupVec xs

def sumOverKeys (R : CommRingData) {r : Nat} (f : IntVec r → R.Carrier) :
    List (IntVec r) → R.Carrier
  | [] => R.zero
  | k :: ks => R.add (f k) (sumOverKeys R f ks)

/-- Universal `R`-linear functional on `R[Z^r]` induced by `g : Z^r → R`. -/
def laurentEvalLinear (R : CommRingData) {r : Nat} (g : IntVec r → R.Carrier) :
    Laurent R r → R.Carrier :=
  Quot.lift
    (fun l => l.foldr (fun p acc => R.add (R.mul p.2 (g p.1)) acc) R.zero)
    (fun l₁ l₂ h => by
      have hvecEq : ∀ (n : Nat) (u v : Fin n → Int), vecEqBoolAux n u v = true ↔ u = v := by
        intro n
        induction n with
        | zero => intro u v; exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
        | succ n ih =>
          intro u v
          dsimp only [vecEqBoolAux]
          rw [Bool.and_eq_true, decide_eq_true_eq, ih]
          constructor
          · intro ⟨h0, htl⟩
            funext i
            cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun htl j
          · intro heq; subst heq; exact ⟨rfl, rfl⟩
      have hveq : ∀ u v : IntVec r, vecEqBool u v = true ↔ u = v := hvecEq r
      have hmul_zero : ∀ a : R.Carrier, R.mul a R.zero = R.zero := fun a => by
        have h1 := R.left_distrib a R.zero R.zero
        rw [R.zero_add] at h1
        have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
        rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
        exact h2.symm
      have hlistMemVec : ∀ (k : IntVec r) (xs : List (IntVec r)), listMemVec k xs = true ↔ k ∈ xs := by
        intro k xs
        induction xs with
        | nil => simp [listMemVec]
        | cons x xs ih =>
          dsimp only [listMemVec]
          rw [Bool.or_eq_true, hveq, ih, List.mem_cons]
      have hdedupVec_sub : ∀ (xs : List (IntVec r)) (z : IntVec r), z ∈ dedupVec xs → z ∈ xs := by
        intro xs
        induction xs with
        | nil => intro z hz; cases hz
        | cons y ys ihy =>
          intro z hz; dsimp only [dedupVec] at hz
          cases hm : listMemVec y ys with
          | true => rw [hm] at hz; simp only [↓reduceIte] at hz; exact List.mem_cons_of_mem _ (ihy z hz)
          | false =>
            rw [hm] at hz; simp only [Bool.false_eq_true, ↓reduceIte] at hz; rw [List.mem_cons] at hz ⊢
            rcases hz with rfl | hz'
            · exact Or.inl rfl
            · exact Or.inr (ihy z hz')
      have hdedupVec_nd : ∀ (xs : List (IntVec r)), (dedupVec xs).Nodup := by
        intro xs
        induction xs with
        | nil => exact List.nodup_nil
        | cons x xs ih =>
          dsimp only [dedupVec]
          cases hm : listMemVec x xs with
          | true => exact ih
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.nodup_cons]
            refine ⟨fun hmem => ?_, ih⟩
            have htrue := (hlistMemVec x xs).mpr (hdedupVec_sub xs x hmem)
            rw [hm] at htrue; cases htrue
      have hmem_dedupVec : ∀ (k : IntVec r) (xs : List (IntVec r)), k ∈ dedupVec xs ↔ k ∈ xs := by
        intro k xs
        induction xs with
        | nil => simp [dedupVec]
        | cons x xs ih =>
          dsimp only [dedupVec]
          cases hm : listMemVec x xs with
          | true =>
            simp only [↓reduceIte]; rw [ih, List.mem_cons]
            have hx := (hlistMemVec x xs).mp hm
            exact ⟨fun hk => Or.inr hk, fun hk => hk.elim (fun heq => heq ▸ hx) id⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [List.mem_cons, List.mem_cons, ih]
      have hsum_add : ∀ (f₁ f₂ : IntVec r → R.Carrier) ks,
          sumOverKeys R (fun k => R.add (f₁ k) (f₂ k)) ks = R.add (sumOverKeys R f₁ ks) (sumOverKeys R f₂ ks) := by
        intro f₁ f₂ ks
        induction ks with
        | nil => exact (R.zero_add _).symm
        | cons k ks ih =>
          dsimp only [sumOverKeys]; rw [ih]
          calc R.add (R.add (f₁ k) (f₂ k)) (R.add (sumOverKeys R f₁ ks) (sumOverKeys R f₂ ks))
              = R.add (f₁ k) (R.add (f₂ k) (R.add (sumOverKeys R f₁ ks) (sumOverKeys R f₂ ks))) := R.add_assoc _ _ _
            _ = R.add (f₁ k) (R.add (R.add (f₂ k) (sumOverKeys R f₁ ks)) (sumOverKeys R f₂ ks)) := by rw [R.add_assoc]
            _ = R.add (f₁ k) (R.add (R.add (sumOverKeys R f₁ ks) (f₂ k)) (sumOverKeys R f₂ ks)) := by rw [R.add_comm (f₂ k)]
            _ = R.add (f₁ k) (R.add (sumOverKeys R f₁ ks) (R.add (f₂ k) (sumOverKeys R f₂ ks))) := by rw [R.add_assoc]
            _ = R.add (R.add (f₁ k) (sumOverKeys R f₁ ks)) (R.add (f₂ k) (sumOverKeys R f₂ ks)) := (R.add_assoc _ _ _).symm
      have hsum_single : ∀ (k : IntVec r) (c : R.Carrier) ks, ks.Nodup → k ∈ ks →
          sumOverKeys R (fun m => if vecEqBool k m then c else R.zero) ks = c := by
        intro k c ks
        induction ks with
        | nil => intro _ hm; cases hm
        | cons x xs ih =>
          intro hnd hmem
          rw [List.nodup_cons] at hnd
          rw [List.mem_cons] at hmem
          dsimp only [sumOverKeys]
          rcases hmem with rfl | hmem_xs
          · rw [(hveq k k).mpr rfl]; simp only [↓reduceIte]
            have hrest : sumOverKeys R (fun m => if vecEqBool k m then c else R.zero) xs = R.zero := by
              clear ih
              induction xs with
              | nil => rfl
              | cons y ys ihy =>
                rw [List.mem_cons, not_or] at hnd
                dsimp only [sumOverKeys]
                cases he : vecEqBool k y with
                | true => exact False.elim (hnd.1.1 ((hveq _ _).mp he))
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  rw [ihy ⟨hnd.1.2, (List.nodup_cons.mp hnd.2).2⟩, R.zero_add]
            rw [hrest, R.add_comm, R.zero_add]
          · cases he : vecEqBool k x with
            | true =>
              have heq := (hveq _ _).mp he
              subst heq; exact False.elim (hnd.1 hmem_xs)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]; rw [R.zero_add]
              exact ih hnd.2 hmem_xs
      have hfold : ∀ (l : List (IntVec r × R.Carrier)) ks, ks.Nodup →
          (∀ k, k ∈ l.map Prod.fst → k ∈ ks) →
          l.foldr (fun p acc => R.add (R.mul p.2 (g p.1)) acc) R.zero =
            sumOverKeys R (fun k => R.mul (evalCoeff R l k) (g k)) ks := by
        intro l ks hnd
        induction l with
        | nil =>
          intro _; dsimp only [List.foldr, evalCoeff]
          clear hnd
          induction ks with
          | nil => rfl
          | cons x xs ih =>
            dsimp only [sumOverKeys]
            rw [R.mul_comm R.zero (g x), hmul_zero, R.zero_add]; exact ih (fun _ hk => nomatch hk)
        | cons hd tl ih =>
          intro hsub
          dsimp only [List.foldr]
          have hhd : hd.1 ∈ ks := hsub hd.1 (List.mem_cons_self ..)
          have htl : ∀ k, k ∈ tl.map Prod.fst → k ∈ ks := fun k hk =>
            hsub k (List.mem_cons_of_mem _ hk)
          rw [ih htl]
          have hstep : (fun m => R.mul (evalCoeff R (hd :: tl) m) (g m)) =
              (fun m => R.add (if vecEqBool hd.1 m then R.mul hd.2 (g hd.1) else R.zero)
                (R.mul (evalCoeff R tl m) (g m))) := by
            funext m; dsimp only [evalCoeff]
            cases he : vecEqBool hd.1 m with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact (R.zero_add _).symm
            | true =>
              have heq := (hveq _ _).mp he
              subst heq; simp only [↓reduceIte]
              rw [R.mul_comm, R.left_distrib, R.mul_comm (g hd.1), R.mul_comm (g hd.1)]
          rw [hstep, hsum_add, hsum_single hd.1 (R.mul hd.2 (g hd.1)) ks hnd hhd]
      let ks := dedupVec (l₁.map Prod.fst ++ l₂.map Prod.fst)
      have hnd : ks.Nodup := hdedupVec_nd _
      have hs1 : ∀ k, k ∈ l₁.map Prod.fst → k ∈ ks := fun k hk =>
        (hmem_dedupVec _ _).mpr (List.mem_append_left _ hk)
      have hs2 : ∀ k, k ∈ l₂.map Prod.fst → k ∈ ks := fun k hk =>
        (hmem_dedupVec _ _).mpr (List.mem_append_right _ hk)
      rw [hfold l₁ ks hnd hs1, hfold l₂ ks hnd hs2]
      have hfun : (fun k => R.mul (evalCoeff R l₁ k) (g k)) =
          (fun k => R.mul (evalCoeff R l₂ k) (g k)) := by
        funext k; rw [h k]
      rw [hfun])

def laurentAdd (R : CommRingData) {r : Nat} : Laurent R r → Laurent R r → Laurent R r :=
  Quot.lift
    (fun l₁ => Quot.lift
      (fun l₂ => Quot.mk _ (l₁ ++ l₂))
      (fun l₂ l₂' h₂ => Quot.sound (fun m => by
        have happ : ∀ a b : List (IntVec r × R.Carrier),
            evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
          intro a b; induction a with
          | nil => exact (R.zero_add _).symm
          | cons hd tl ih =>
            dsimp only [List.cons_append, evalCoeff]
            cases vecEqBool hd.1 m
            · exact ih
            · simp only [↓reduceIte]; rw [ih, R.add_assoc]
        rw [happ, happ, h₂ m])))
    (fun l₁ l₁' h₁ => funext fun y => by
      induction y using Quot.ind with | _ l₂ =>
      apply Quot.sound; intro m
      have happ : ∀ a b : List (IntVec r × R.Carrier),
          evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
        intro a b; induction a with
        | nil => exact (R.zero_add _).symm
        | cons hd tl ih =>
          dsimp only [List.cons_append, evalCoeff]
          cases vecEqBool hd.1 m
          · exact ih
          · simp only [↓reduceIte]; rw [ih, R.add_assoc]
      rw [happ, happ, h₁ m])

def laurentSmulRaw (R : CommRingData) {r : Nat} (a : R.Carrier) :
    List (IntVec r × R.Carrier) → List (IntVec r × R.Carrier)
  | [] => []
  | (k, c) :: tl => (k, R.mul a c) :: laurentSmulRaw R a tl

def laurentSmul (R : CommRingData) {r : Nat} (a : R.Carrier) : Laurent R r → Laurent R r :=
  Quot.lift
    (fun l => Quot.mk _ (laurentSmulRaw R a l))
    (fun l₁ l₂ h => Quot.sound (fun m => by
      have hsm : ∀ l : List (IntVec r × R.Carrier),
          evalCoeff R (laurentSmulRaw R a l) m = R.mul a (evalCoeff R l m) := by
        intro l; induction l with
        | nil =>
          dsimp only [laurentSmulRaw, evalCoeff]
          have h1 := R.left_distrib a R.zero R.zero
          rw [R.zero_add] at h1
          have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
          rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
          exact h2
        | cons hd tl ih =>
          dsimp only [laurentSmulRaw, evalCoeff]
          cases vecEqBool hd.1 m
          · exact ih
          · simp only [↓reduceIte]; rw [ih, R.left_distrib]
      rw [hsm, hsm, h m]))

def laurentMulTerm (R : CommRingData) {r : Nat} (k₁ : IntVec r) (c₁ : R.Carrier) :
    List (IntVec r × R.Carrier) → List (IntVec r × R.Carrier)
  | [] => []
  | (k₂, c₂) :: tl => (vecAdd k₁ k₂, R.mul c₁ c₂) :: laurentMulTerm R k₁ c₁ tl

def laurentMulRaw (R : CommRingData) {r : Nat} :
    List (IntVec r × R.Carrier) → List (IntVec r × R.Carrier) → List (IntVec r × R.Carrier)
  | [], _ => []
  | (k₁, c₁) :: tl, l₂ => laurentMulTerm R k₁ c₁ l₂ ++ laurentMulRaw R tl l₂

def laurentMul (R : CommRingData) {r : Nat} : Laurent R r → Laurent R r → Laurent R r :=
  Quot.lift
    (fun l₁ => Quot.lift
      (fun l₂ => Quot.mk _ (laurentMulRaw R l₁ l₂))
      (fun l₂ l₂' h₂ => Quot.sound (fun m => by
        have hvecEq : ∀ (n : Nat) (u v : Fin n → Int), vecEqBoolAux n u v = true ↔ u = v := by
          intro n; induction n with
          | zero => intro u v; exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
          | succ n ih =>
            intro u v; dsimp only [vecEqBoolAux]
            rw [Bool.and_eq_true, decide_eq_true_eq, ih]
            constructor
            · intro ⟨h0, htl⟩; funext i; cases i using Fin.cases with
              | zero => exact h0
              | succ j => exact congrFun htl j
            · intro heq; subst heq; exact ⟨rfl, rfl⟩
        have hmt : ∀ (k₁ : IntVec r) (c₁ : R.Carrier) (l : List (IntVec r × R.Carrier)),
            evalCoeff R (laurentMulTerm R k₁ c₁ l) m = R.mul c₁ (evalCoeff R l (vecSub m k₁)) := by
          intro k₁ c₁ l; induction l with
          | nil =>
            dsimp only [laurentMulTerm, evalCoeff]
            have h1 := R.left_distrib c₁ R.zero R.zero
            rw [R.zero_add] at h1
            have h2 := congrArg (R.add (R.neg (R.mul c₁ R.zero))) h1
            rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
            exact h2
          | cons hd tl ih =>
            dsimp only [laurentMulTerm, evalCoeff]
            have hiff : vecEqBool (vecAdd k₁ hd.1) m = vecEqBool hd.1 (vecSub m k₁) := by
              cases h1 : vecEqBool (vecAdd k₁ hd.1) m with
              | true =>
                have heq := (hvecEq r _ _).mp h1
                symm; rw [vecEqBool, hvecEq r]
                funext i; have hi := congrFun heq i
                dsimp only [vecAdd] at hi; dsimp only [vecSub]; omega
              | false =>
                cases h2 : vecEqBool hd.1 (vecSub m k₁) with
                | false => rfl
                | true =>
                  have heq := (hvecEq r _ _).mp h2
                  have hc : vecEqBool (vecAdd k₁ hd.1) m = true := by
                    rw [vecEqBool, hvecEq r]
                    funext i; have hi := congrFun heq i
                    dsimp only [vecSub] at hi; dsimp only [vecAdd]; omega
                  rw [h1] at hc; cases hc
            rw [hiff]
            cases vecEqBool hd.1 (vecSub m k₁)
            · exact ih
            · simp only [↓reduceIte]; rw [ih, R.left_distrib]
        have happ : ∀ a b : List (IntVec r × R.Carrier),
            evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
          intro a b; induction a with
          | nil => exact (R.zero_add _).symm
          | cons hd tl ih =>
            dsimp only [List.cons_append, evalCoeff]
            cases vecEqBool hd.1 m
            · exact ih
            · simp only [↓reduceIte]; rw [ih, R.add_assoc]
        have hmr : ∀ (a b : List (IntVec r × R.Carrier)),
            evalCoeff R (laurentMulRaw R a b) m =
              a.foldr (fun p acc => R.add (R.mul p.2 (evalCoeff R b (vecSub m p.1))) acc) R.zero := by
          intro a b; induction a with
          | nil => rfl
          | cons hd tl ih =>
            dsimp only [laurentMulRaw, List.foldr]
            rw [happ, hmt, ih]
        rw [hmr, hmr]
        have heq : (fun p : IntVec r × R.Carrier => fun acc =>
            R.add (R.mul p.2 (evalCoeff R l₂ (vecSub m p.1))) acc) =
            (fun p : IntVec r × R.Carrier => fun acc =>
            R.add (R.mul p.2 (evalCoeff R l₂' (vecSub m p.1))) acc) := by
          funext p acc; rw [h₂]
        rw [heq])))
    (fun l₁ l₁' h₁ => funext fun y => by
      induction y using Quot.ind with | _ l₂ =>
      apply Quot.sound; intro m
      have hvecEq : ∀ (n : Nat) (u v : Fin n → Int), vecEqBoolAux n u v = true ↔ u = v := by
        intro n; induction n with
        | zero => intro u v; exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
        | succ n ih =>
          intro u v; dsimp only [vecEqBoolAux]
          rw [Bool.and_eq_true, decide_eq_true_eq, ih]
          constructor
          · intro ⟨h0, htl⟩; funext i; cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun htl j
          · intro heq; subst heq; exact ⟨rfl, rfl⟩
      have hmt : ∀ (k₁ : IntVec r) (c₁ : R.Carrier) (l : List (IntVec r × R.Carrier)),
          evalCoeff R (laurentMulTerm R k₁ c₁ l) m = R.mul c₁ (evalCoeff R l (vecSub m k₁)) := by
        intro k₁ c₁ l; induction l with
        | nil =>
          dsimp only [laurentMulTerm, evalCoeff]
          have h1 := R.left_distrib c₁ R.zero R.zero
          rw [R.zero_add] at h1
          have h2 := congrArg (R.add (R.neg (R.mul c₁ R.zero))) h1
          rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
          exact h2
        | cons hd tl ih =>
          dsimp only [laurentMulTerm, evalCoeff]
          have hiff : vecEqBool (vecAdd k₁ hd.1) m = vecEqBool hd.1 (vecSub m k₁) := by
            cases h1 : vecEqBool (vecAdd k₁ hd.1) m with
            | true =>
              have heq := (hvecEq r _ _).mp h1
              symm; rw [vecEqBool, hvecEq r]
              funext i; have hi := congrFun heq i
              dsimp only [vecAdd] at hi; dsimp only [vecSub]; omega
            | false =>
              cases h2 : vecEqBool hd.1 (vecSub m k₁) with
              | false => rfl
              | true =>
                have heq := (hvecEq r _ _).mp h2
                have hc : vecEqBool (vecAdd k₁ hd.1) m = true := by
                  rw [vecEqBool, hvecEq r]
                  funext i; have hi := congrFun heq i
                  dsimp only [vecSub] at hi; dsimp only [vecAdd]; omega
                rw [h1] at hc; cases hc
          rw [hiff]
          cases vecEqBool hd.1 (vecSub m k₁)
          · exact ih
          · simp only [↓reduceIte]; rw [ih, R.left_distrib]
      have happ : ∀ a b : List (IntVec r × R.Carrier),
          evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
        intro a b; induction a with
        | nil => exact (R.zero_add _).symm
        | cons hd tl ih =>
          dsimp only [List.cons_append, evalCoeff]
          cases vecEqBool hd.1 m
          · exact ih
          · simp only [↓reduceIte]; rw [ih, R.add_assoc]
      have hmr : ∀ (a b : List (IntVec r × R.Carrier)),
          evalCoeff R (laurentMulRaw R a b) m =
            laurentEvalLinear R (fun k => evalCoeff R b (vecSub m k)) (Quot.mk _ a) := by
        intro a b; induction a with
        | nil => rfl
        | cons hd tl ih =>
          dsimp only [laurentMulRaw]
          rw [happ, hmt, ih]; rfl
      rw [hmr, hmr]
      exact congrArg (laurentEvalLinear R (fun k => evalCoeff R l₂ (vecSub m k))) (Quot.sound h₁))

/-- Counit `ε : R[Z^r] → R` sending `∑ c_m e_m ↦ ∑ c_m`. -/
def laurentCounit (R : CommRingData) {r : Nat} : Laurent R r → R.Carrier :=
  laurentEvalLinear R (fun _ => R.one)

/-- Pure tensor `x ⊗ y ∈ R[Z^{r+r}] ≅ R[Z^r] ⊗_R R[Z^r]`. -/
def tensorProdTerm (R : CommRingData) {r : Nat} (k₁ : IntVec r) (c₁ : R.Carrier) :
    List (IntVec r × R.Carrier) → List (IntVec (r + r) × R.Carrier)
  | [] => []
  | (k₂, c₂) :: tl => (vecCat k₁ k₂, R.mul c₁ c₂) :: tensorProdTerm R k₁ c₁ tl

def tensorProdRaw (R : CommRingData) {r : Nat} :
    List (IntVec r × R.Carrier) → List (IntVec r × R.Carrier) →
    List (IntVec (r + r) × R.Carrier)
  | [], _ => []
  | (k₁, c₁) :: tl, l₂ => tensorProdTerm R k₁ c₁ l₂ ++ tensorProdRaw R tl l₂

def tensorProd (R : CommRingData) {r : Nat} : Laurent R r → Laurent R r → Laurent R (r + r) :=
  Quot.lift
    (fun l₁ => Quot.lift
      (fun l₂ => Quot.mk (laurentRel R (r + r)) (tensorProdRaw R l₁ l₂))
      (fun l₂ l₂' h₂ => Quot.sound (fun (m : IntVec (r + r)) => by
        have hvecEq : ∀ (n : Nat) (u v : Fin n → Int), vecEqBoolAux n u v = true ↔ u = v := by
          intro n; induction n with
          | zero => intro u v; exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
          | succ n ih =>
            intro u v; dsimp only [vecEqBoolAux]
            rw [Bool.and_eq_true, decide_eq_true_eq, ih]
            constructor
            · intro ⟨h0, htl⟩; funext i; cases i using Fin.cases with
              | zero => exact h0
              | succ j => exact congrFun htl j
            · intro heq; subst heq; exact ⟨rfl, rfl⟩
        have hcatEq : ∀ u v : IntVec r, vecEqBool (vecCat u v) m =
            (vecEqBool u (vecFst m) && vecEqBool v (vecSnd m)) := by
          intro u v
          cases h1 : vecEqBool (vecCat u v) m with
          | true =>
            have heq := (hvecEq (r + r) _ _).mp h1
            have hu : u = vecFst m := funext fun i => by
              have hi := congrFun heq ⟨i.val, by omega⟩
              dsimp only [vecCat] at hi; rw [dif_pos i.isLt] at hi; exact hi
            have hv : v = vecSnd m := funext fun i => by
              have hi := congrFun heq ⟨i.val + r, by omega⟩
              dsimp only [vecCat] at hi; rw [dif_neg (by omega)] at hi
              have hidx : (⟨i.val + r - r, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
              rw [hidx] at hi; exact hi
            symm; rw [Bool.and_eq_true, vecEqBool, vecEqBool, hvecEq r, hvecEq r]; exact ⟨hu, hv⟩
          | false =>
            cases h2 : (vecEqBool u (vecFst m) && vecEqBool v (vecSnd m)) with
            | false => rfl
            | true =>
              rw [Bool.and_eq_true, vecEqBool, vecEqBool, hvecEq r, hvecEq r] at h2
              have hc : vecEqBool (vecCat u v) m = true := by
                rw [vecEqBool, hvecEq (r + r)]
                funext i; dsimp only [vecCat]
                split
                · next hlt => rw [h2.1]; rfl
                · next hge =>
                  rw [h2.2]; dsimp only [vecSnd]
                  congr 1; apply Fin.ext; dsimp; omega
              rw [h1] at hc; cases hc
        have hmul_zero : ∀ a : R.Carrier, R.mul a R.zero = R.zero := fun a => by
          have h1 := R.left_distrib a R.zero R.zero
          rw [R.zero_add] at h1
          have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
          rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
          exact h2.symm
        have htt : ∀ (k₁ : IntVec r) (c₁ : R.Carrier) (l : List (IntVec r × R.Carrier)),
            evalCoeff R (tensorProdTerm R k₁ c₁ l) m =
              if vecEqBool k₁ (vecFst m) then R.mul c₁ (evalCoeff R l (vecSnd m)) else R.zero := by
          intro k₁ c₁ l; induction l with
          | nil =>
            dsimp only [tensorProdTerm, evalCoeff]
            cases vecEqBool k₁ (vecFst m)
            · rfl
            · exact (hmul_zero c₁).symm
          | cons hd tl ih =>
            dsimp only [tensorProdTerm, evalCoeff]
            rw [hcatEq]
            cases hkf : vecEqBool k₁ (vecFst m)
            · rw [hkf] at ih; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
            · rw [hkf] at ih; simp only [Bool.true_and, ↓reduceIte] at ih ⊢
              cases vecEqBool hd.1 (vecSnd m)
              · exact ih
              · simp only [↓reduceIte]; rw [ih, R.left_distrib]
        have happ : ∀ a b : List (IntVec (r + r) × R.Carrier),
            evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
          intro a b; induction a with
          | nil => exact (R.zero_add _).symm
          | cons hd tl ih =>
            dsimp only [List.cons_append, evalCoeff]
            cases vecEqBool hd.1 m
            · exact ih
            · simp only [↓reduceIte]; rw [ih, R.add_assoc]
        have htr : ∀ a b : List (IntVec r × R.Carrier),
            evalCoeff R (tensorProdRaw R a b) m =
              R.mul (evalCoeff R a (vecFst m)) (evalCoeff R b (vecSnd m)) := by
          intro a b; induction a with
          | nil =>
            dsimp only [tensorProdRaw, evalCoeff]
            rw [R.mul_comm, hmul_zero]
          | cons hd tl ih =>
            dsimp only [tensorProdRaw, evalCoeff]
            rw [happ, htt, ih]
            cases vecEqBool hd.1 (vecFst m)
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact R.zero_add _
            · simp only [↓reduceIte]
              rw [R.mul_comm (R.add hd.2 _), R.left_distrib, R.mul_comm (evalCoeff R b (vecSnd m)),
                  R.mul_comm (evalCoeff R b (vecSnd m))]
        rw [htr, htr, h₂ (vecSnd m)])))
    (fun l₁ l₁' h₁ => funext fun y => by
      induction y using Quot.ind with | _ l₂ =>
      apply Quot.sound; intro m
      have hvecEq : ∀ (n : Nat) (u v : Fin n → Int), vecEqBoolAux n u v = true ↔ u = v := by
        intro n; induction n with
        | zero => intro u v; exact ⟨fun _ => funext fun i => Fin.elim0 i, fun _ => rfl⟩
        | succ n ih =>
          intro u v; dsimp only [vecEqBoolAux]
          rw [Bool.and_eq_true, decide_eq_true_eq, ih]
          constructor
          · intro ⟨h0, htl⟩; funext i; cases i using Fin.cases with
            | zero => exact h0
            | succ j => exact congrFun htl j
          · intro heq; subst heq; exact ⟨rfl, rfl⟩
      have hcatEq : ∀ u v : IntVec r, vecEqBool (vecCat u v) m =
          (vecEqBool u (vecFst m) && vecEqBool v (vecSnd m)) := by
        intro u v
        cases h1 : vecEqBool (vecCat u v) m with
        | true =>
          have heq := (hvecEq (r + r) _ _).mp h1
          have hu : u = vecFst m := funext fun i => by
            have hi := congrFun heq ⟨i.val, by omega⟩
            dsimp only [vecCat] at hi; rw [dif_pos i.isLt] at hi; exact hi
          have hv : v = vecSnd m := funext fun i => by
            have hi := congrFun heq ⟨i.val + r, by omega⟩
            dsimp only [vecCat] at hi; rw [dif_neg (by omega)] at hi
            have hidx : (⟨i.val + r - r, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
            rw [hidx] at hi; exact hi
          symm; rw [Bool.and_eq_true, vecEqBool, vecEqBool, hvecEq r, hvecEq r]; exact ⟨hu, hv⟩
        | false =>
          cases h2 : (vecEqBool u (vecFst m) && vecEqBool v (vecSnd m)) with
          | false => rfl
          | true =>
            rw [Bool.and_eq_true, vecEqBool, vecEqBool, hvecEq r, hvecEq r] at h2
            have hc : vecEqBool (vecCat u v) m = true := by
              rw [vecEqBool, hvecEq (r + r)]
              funext i; dsimp only [vecCat]
              split
              · next hlt => rw [h2.1]; rfl
              · next hge =>
                rw [h2.2]; dsimp only [vecSnd]
                congr 1; apply Fin.ext; dsimp; omega
            rw [h1] at hc; cases hc
      have hmul_zero : ∀ a : R.Carrier, R.mul a R.zero = R.zero := fun a => by
        have h1 := R.left_distrib a R.zero R.zero
        rw [R.zero_add] at h1
        have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
        rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
        exact h2.symm
      have htt : ∀ (k₁ : IntVec r) (c₁ : R.Carrier) (l : List (IntVec r × R.Carrier)),
          evalCoeff R (tensorProdTerm R k₁ c₁ l) m =
            if vecEqBool k₁ (vecFst m) then R.mul c₁ (evalCoeff R l (vecSnd m)) else R.zero := by
        intro k₁ c₁ l; induction l with
        | nil =>
          dsimp only [tensorProdTerm, evalCoeff]
          cases vecEqBool k₁ (vecFst m)
          · rfl
          · exact (hmul_zero c₁).symm
        | cons hd tl ih =>
          dsimp only [tensorProdTerm, evalCoeff]
          rw [hcatEq]
          cases hkf : vecEqBool k₁ (vecFst m)
          · rw [hkf] at ih; simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ih ⊢; exact ih
          · rw [hkf] at ih; simp only [Bool.true_and, ↓reduceIte] at ih ⊢
            cases vecEqBool hd.1 (vecSnd m)
            · exact ih
            · simp only [↓reduceIte]; rw [ih, R.left_distrib]
      have happ : ∀ a b : List (IntVec (r + r) × R.Carrier),
          evalCoeff R (a ++ b) m = R.add (evalCoeff R a m) (evalCoeff R b m) := by
        intro a b; induction a with
        | nil => exact (R.zero_add _).symm
        | cons hd tl ih =>
          dsimp only [List.cons_append, evalCoeff]
          cases vecEqBool hd.1 m
          · exact ih
          · simp only [↓reduceIte]; rw [ih, R.add_assoc]
      have htr : ∀ a b : List (IntVec r × R.Carrier),
          evalCoeff R (tensorProdRaw R a b) m =
            R.mul (evalCoeff R a (vecFst m)) (evalCoeff R b (vecSnd m)) := by
        intro a b; induction a with
        | nil =>
          dsimp only [tensorProdRaw, evalCoeff]
          rw [R.mul_comm, hmul_zero]
        | cons hd tl ih =>
          dsimp only [tensorProdRaw, evalCoeff]
          rw [happ, htt, ih]
          cases vecEqBool hd.1 (vecFst m)
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact R.zero_add _
          · simp only [↓reduceIte]
            rw [R.mul_comm (R.add hd.2 _), R.left_distrib, R.mul_comm (evalCoeff R b (vecSnd m)),
                R.mul_comm (evalCoeff R b (vecSnd m))]
      rw [htr, htr, h₁ (vecFst m)])

/-- Canonical `R`-Hopf homomorphism induced by `α : Z^s → Z^r`, sending `e_k ↦ e_{α(k)}`. -/
def mapIntVecRaw {R : CommRingData} {s r : Nat} (α : IntVec s → IntVec r) :
    List (IntVec s × R.Carrier) → List (IntVec r × R.Carrier)
  | [] => []
  | (k, c) :: tl => (α k, c) :: mapIntVecRaw α tl

def intVecFunToLaurent (R : CommRingData) {s r : Nat} (α : IntVec s → IntVec r) :
    Laurent R s → Laurent R r :=
  Quot.lift
    (fun l => Quot.mk _ (mapIntVecRaw α l))
    (fun l₁ l₂ h => Quot.sound (fun m => by
      have hmul_zero : ∀ a : R.Carrier, R.mul a R.zero = R.zero := fun a => by
        have h1 := R.left_distrib a R.zero R.zero
        rw [R.zero_add] at h1
        have h2 := congrArg (R.add (R.neg (R.mul a R.zero))) h1
        rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
        exact h2.symm
      have hm : ∀ l : List (IntVec s × R.Carrier),
          evalCoeff R (mapIntVecRaw α l) m =
            laurentEvalLinear R (fun k => if vecEqBool (α k) m then R.one else R.zero) (Quot.mk _ l) := by
        intro l; induction l with
        | nil => rfl
        | cons hd tl ih =>
          dsimp only [mapIntVecRaw, evalCoeff, laurentEvalLinear, List.foldr]
          rw [ih]
          cases vecEqBool (α hd.1) m with
          | false => simp only [Bool.false_eq_true, ↓reduceIte]; rw [hmul_zero, R.zero_add]; rfl
          | true => simp only [↓reduceIte]; rw [R.mul_comm hd.2 R.one, R.one_mul]; rfl
      rw [hm, hm]
      exact congrArg (laurentEvalLinear R (fun k => if vecEqBool (α k) m then R.one else R.zero))
        (Quot.sound h)))

/-- Comultiplication `Δ : R[Z^r] → R[Z^{r+r}]` sending `e_m ↦ e_m ⊗ e_m`. -/
def laurentComul (R : CommRingData) {r : Nat} : Laurent R r → Laurent R (r + r) :=
  intVecFunToLaurent R (fun m => vecCat m m)

/-- Group-like elements of `R[Z^r]`: `Δ(x) = x ⊗ x` and `ε(x) = 1`. -/
def isGroupLike (R : CommRingData) {r : Nat} (x : Laurent R r) : Prop :=
  laurentComul R x = tensorProd R x x ∧ laurentCounit R x = R.one

/-- Induced map `f ⊗ g : R[Z^{s+s}] → R[Z^{r+r}]` on the tensor square. -/
def mapTensorRaw (R : CommRingData) {s r : Nat} (f g : Laurent R s → Laurent R r) :
    List (IntVec (s + s) × R.Carrier) → Laurent R (r + r)
  | [] => laurentZero R (r + r)
  | (k, c) :: tl =>
    laurentAdd R
      (laurentSmul R c (tensorProd R (f (monomial R (vecFst k))) (g (monomial R (vecSnd k)))))
      (mapTensorRaw R f g tl)

def mapTensor (R : CommRingData) {s r : Nat} (f g : Laurent R s → Laurent R r) :
    Laurent R (s + s) → Laurent R (r + r) :=
  Quot.lift (mapTensorRaw R f g) (fun l₁ l₂ h => by
    have hcoeff_eq : ∀ a b : Laurent R (r + r),
        (∀ m, laurentCoeff R a m = laurentCoeff R b m) → a = b := by
      intro a b
      induction a using Quot.ind with | _ la =>
      induction b using Quot.ind with | _ lb =>
      intro h'; exact Quot.sound h'
    apply hcoeff_eq
    intro m
    have hadd : ∀ a b : Laurent R (r + r),
        laurentCoeff R (laurentAdd R a b) m = R.add (laurentCoeff R a m) (laurentCoeff R b m) := by
      intro a b
      induction a using Quot.ind with | _ la =>
      induction b using Quot.ind with | _ lb =>
      change evalCoeff R (la ++ lb) m = R.add (evalCoeff R la m) (evalCoeff R lb m)
      induction la with
      | nil => exact (R.zero_add _).symm
      | cons hd tl ih =>
        dsimp only [List.cons_append, evalCoeff]
        cases vecEqBool hd.1 m
        · exact ih
        · simp only [↓reduceIte]; rw [ih, R.add_assoc]
    have hsmul : ∀ c (a : Laurent R (r + r)),
        laurentCoeff R (laurentSmul R c a) m = R.mul c (laurentCoeff R a m) := by
      intro c a
      induction a using Quot.ind with | _ la =>
      change evalCoeff R (laurentSmulRaw R c la) m = R.mul c (evalCoeff R la m)
      induction la with
      | nil =>
        dsimp only [laurentSmulRaw, evalCoeff]
        have h1 := R.left_distrib c R.zero R.zero
        rw [R.zero_add] at h1
        have h2 := congrArg (R.add (R.neg (R.mul c R.zero))) h1
        rw [R.neg_add, ← R.add_assoc, R.neg_add, R.zero_add] at h2
        exact h2
      | cons hd tl ih =>
        dsimp only [laurentSmulRaw, evalCoeff]
        cases vecEqBool hd.1 m
        · exact ih
        · simp only [↓reduceIte]; rw [ih, R.left_distrib]
    have hmt : ∀ l : List (IntVec (s + s) × R.Carrier),
        laurentCoeff R (mapTensorRaw R f g l) m =
          laurentEvalLinear R
            (fun k => laurentCoeff R (tensorProd R (f (monomial R (vecFst k))) (g (monomial R (vecSnd k)))) m)
            (Quot.mk _ l) := by
      intro l; induction l with
      | nil => rfl
      | cons hd tl ih =>
        dsimp only [mapTensorRaw]
        rw [hadd, hsmul, ih]; rfl
    rw [hmt, hmt]
    exact congrArg
      (laurentEvalLinear R (fun k =>
        laurentCoeff R (tensorProd R (f (monomial R (vecFst k))) (g (monomial R (vecSnd k)))) m))
      (Quot.sound h))

/-! ## 4. Hopf Algebra Homomorphisms, Isomorphisms, and Base Change -/

/-- `R`-Hopf algebra homomorphisms `R[Z^s] → R[Z^r]` (corresponding to `R`-torus morphisms
    `(G_m,R)^r → (G_m,R)^s`). -/
structure TorusHopfHom (R : CommRingData) (s r : Nat) where
  toFun : Laurent R s → Laurent R r
  map_zero : toFun (laurentZero R s) = laurentZero R r
  map_one : toFun (laurentOne R s) = laurentOne R r
  map_add : ∀ x y, toFun (laurentAdd R x y) = laurentAdd R (toFun x) (toFun y)
  map_mul : ∀ x y, toFun (laurentMul R x y) = laurentMul R (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (laurentSmul R a x) = laurentSmul R a (toFun x)
  map_counit : ∀ x, laurentCounit R (toFun x) = laurentCounit R x
  map_comul : ∀ x, laurentComul R (toFun x) = mapTensor R toFun toFun (laurentComul R x)

/-- `R`-Hopf algebra isomorphisms `R[Z^s] ≃ R[Z^r]`. -/
structure TorusHopfIso (R : CommRingData) (s r : Nat) where
  toHom : TorusHopfHom R s r
  invHom : TorusHopfHom R r s
  left_inv : ∀ x, invHom.toFun (toHom.toFun x) = x
  right_inv : ∀ y, toHom.toFun (invHom.toFun y) = y

/-- Extension of scalars `R[Z^r] → S[Z^r]` along a ring homomorphism `ι : R → S`. -/
def mapScalarRaw {R S : CommRingData} (ι : RingHom R S) {r : Nat} :
    List (IntVec r × R.Carrier) → List (IntVec r × S.Carrier)
  | [] => []
  | (k, c) :: tl => (k, ι.toFun c) :: mapScalarRaw ι tl

def mapScalar {R S : CommRingData} (ι : RingHom R S) {r : Nat} :
    Laurent R r → Laurent S r :=
  Quot.lift
    (fun l => Quot.mk _ (mapScalarRaw ι l))
    (fun l₁ l₂ h => Quot.sound (fun m => by
      have hsc : ∀ l : List (IntVec r × R.Carrier),
          evalCoeff S (mapScalarRaw ι l) m = ι.toFun (evalCoeff R l m) := by
        intro l; induction l with
        | nil => exact ι.map_zero.symm
        | cons hd tl ih =>
          dsimp only [mapScalarRaw, evalCoeff]
          cases vecEqBool hd.1 m
          · exact ih
          · simp only [↓reduceIte]; rw [ih, ι.map_add]
      rw [hsc, hsc, h m]))

/-- Predicate stating that `f_F : F[Z^s] → F[Z^r]` is the base change of `f_O : O[Z^s] → O[Z^r]`
    along `ι : O → F`. -/
def isBaseChange {O F : CommRingData} (ι : RingHom O F) {s r : Nat}
    (fO : TorusHopfHom O s r) (fF : TorusHopfHom F s r) : Prop :=
  ∀ x : Laurent O s, fF.toFun (mapScalar ι x) = mapScalar ι (fO.toFun x)

/-! ## 5. Bounded Subgroups of `T(F) = (F^×)^r` -/

/-- A point of `T(F) = (F^×)^r`. -/
abbrev TorusPoints (F : FieldData) (r : Nat) := Fin r → {x : F.Carrier // x ≠ F.zero}

/-- A subgroup of `T(F) = (F^×)^r` closed under componentwise multiplication and inversion. -/
structure TorusSubgroup (F : FieldData) (r : Nat) where
  mem : TorusPoints F r → Prop
  one_mem : mem (fun _ => ⟨F.one, F.one_ne_zero⟩)
  mul_mem : ∀ x y, mem x → mem y →
    mem (fun i => ⟨F.mul (x i).1 (y i).1, fun h =>
      (F.mul_eq_zero _ _ h).elim (x i).2 (y i).2⟩)
  inv_mem : ∀ x, mem x →
    mem (fun i => ⟨F.inv (x i).1, fun h => by
      have hm := F.mul_inv (x i).1 (x i).2
      rw [h] at hm
      have h0 : F.mul (x i).1 F.zero = F.zero := by
        have h1 := F.left_distrib (x i).1 F.zero F.zero
        rw [F.zero_add] at h1
        have h2 := congrArg (F.add (F.neg (F.mul (x i).1 F.zero))) h1
        rw [F.neg_add, ← F.add_assoc, F.neg_add, F.zero_add] at h2
        exact h2.symm
      rw [h0] at hm
      exact F.one_ne_zero hm.symm⟩)

/-- A subgroup `H ≤ (F^×)^r` is bounded if valuations of all coordinates are uniformly bounded. -/
def isBoundedSubgroup {F : FieldData} (D : DiscreteValRingData F) {r : Nat}
    (H : TorusSubgroup F r) : Prop :=
  ∃ B : Int, ∀ x : TorusPoints F r, H.mem x → ∀ i : Fin r,
    ∃ k : Int, D.val (x i).1 = some k ∧ -B ≤ k ∧ k ≤ B

/-- The integral points `T(O) = (O^×)^r ≤ T(F)` (coordinates of valuation `0`). -/
def integralPointsSubgroup {F : FieldData} (D : DiscreteValRingData F) (r : Nat) :
    TorusSubgroup F r where
  mem x := ∀ i : Fin r, D.val (x i).1 = some 0
  one_mem _ := D.val_one
  mul_mem x y hx hy i := by
    dsimp only
    rw [D.val_mul, hx i, hy i]; rfl
  inv_mem x hx i := by
    dsimp only
    have hm := congrArg D.val (F.mul_inv (x i).1 (x i).2)
    rw [D.val_mul, D.val_one, hx i] at hm
    cases hinv : D.val (F.inv (x i).1) with
    | none => rw [hinv] at hm; cases hm
    | some k =>
      rw [hinv] at hm; dsimp only [optIntAdd] at hm
      injection hm with hk
      have hk0 : k = 0 := by omega
      rw [hk0]

/-! ## 6. Main Theorem (MO 208148) -/

/--
**Unique `O`-torus structure on a split torus `T = (G_m)^r` over a non-archimedean local field.**

For any non-archimedean local field `F` with discrete valuation `D` and ring of integers `O`:
1. **Fraction field**: Every `x ∈ F` is a quotient `a / b` with `a, b ∈ O`, `b ≠ 0`.
2. **Group-like rigidity**: Over any integral domain `R`, the group-like elements of `R[Z^r]`
   are precisely the monomials `e_m` (`m ∈ Z^r`).
3. **Character-lattice anti-equivalence**: Over any integral domain `R`, every `R`-Hopf algebra
   homomorphism `R[Z^s] → R[Z^r]` arises from a unique group homomorphism `α : Z^s → Z^r`.
4. **Unique integral extension**: Base change along `O ↪ F` gives a bijection between `O`-Hopf
   homomorphisms `O[Z^s] → O[Z^r]` and `F`-Hopf homomorphisms `F[Z^s] → F[Z^r]`.
5. **Unique `O`-torus structure (subalgebra & categorical uniqueness)**:
   - For any `F`-Hopf isomorphism `φ : F[Z^{r'}] ≃ F[Z^r]`, the subalgebra `φ(O[Z^{r'}])`
     equals the canonical `O[Z^r] ⊆ F[Z^r]`.
   - For any two `O`-torus models `(r₁, φ₁)` and `(r₂, φ₂)` of `T = (G_m,F)^r`, there is a
     unique `O`-Hopf isomorphism `ψ : O[Z^{r₁}] ≃ O[Z^{r₂}]` compatible with `φ₁` and `φ₂`.
6. **Unique maximal bounded subgroup**: `T(O) = (O^×)^r` is bounded in `T(F) = (F^×)^r`, and
   every bounded subgroup of `T(F)` is contained in `T(O)`.
-/
theorem main :
    -- (1) Ring of integers has fraction field F
    (∀ (F : FieldData) (D : DiscreteValRingData F) (x : F.Carrier),
      ∃ a b : (ringOfIntegers D).Carrier,
        b ≠ (ringOfIntegers D).zero ∧ F.mul b.1 x = a.1) ∧
    -- (2) Group-like rigidity over any integral domain
    (∀ (R : IntegralDomainData) (r : Nat) (x : Laurent R.toCommRingData r),
      isGroupLike R.toCommRingData x ↔ ∃ m : IntVec r, x = monomial R.toCommRingData m) ∧
    -- (3) Character-lattice anti-equivalence over any integral domain
    (∀ (R : IntegralDomainData) (s r : Nat) (f : TorusHopfHom R.toCommRingData s r),
      ∃ α : IntVecHom s r,
        (∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData α.toFun x) ∧
        (∀ β : IntVecHom s r,
          (∀ x, f.toFun x = intVecFunToLaurent R.toCommRingData β.toFun x) → β = α)) ∧
    -- (4) Unique extension of Hopf homomorphisms from F to O
    (∀ (F : FieldData) (D : DiscreteValRingData F) (s r : Nat)
      (fF : TorusHopfHom F.toCommRingData s r),
      ∃ fO : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
        isBaseChange (valRingEmbed D) fO fF ∧
        (∀ fO' : TorusHopfHom (ringOfIntegers D).toCommRingData s r,
          isBaseChange (valRingEmbed D) fO' fF → fO' = fO)) ∧
    -- (5a) Subalgebra uniqueness of the O-torus lattice inside F[Z^r]
    (∀ (F : FieldData) (D : DiscreteValRingData F) (r' r : Nat)
      (φ : TorusHopfIso F.toCommRingData r' r) (x : Laurent F.toCommRingData r),
      (∃ y : Laurent (ringOfIntegers D).toCommRingData r',
        φ.toHom.toFun (mapScalar (valRingEmbed D) y) = x) ↔
      (∃ z : Laurent (ringOfIntegers D).toCommRingData r,
        mapScalar (valRingEmbed D) z = x)) ∧
    -- (5b) Categorical uniqueness of O-torus structures on T = (G_m,F)^r
    (∀ (F : FieldData) (D : DiscreteValRingData F) (r₁ r₂ r : Nat)
      (φ₁ : TorusHopfIso F.toCommRingData r₁ r)
      (φ₂ : TorusHopfIso F.toCommRingData r₂ r),
      ∃ ψ : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂,
        (∀ y : Laurent (ringOfIntegers D).toCommRingData r₁,
          φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ.toHom.toFun y)) =
            φ₁.toHom.toFun (mapScalar (valRingEmbed D) y)) ∧
        (∀ ψ' : TorusHopfIso (ringOfIntegers D).toCommRingData r₁ r₂,
          (∀ y : Laurent (ringOfIntegers D).toCommRingData r₁,
            φ₂.toHom.toFun (mapScalar (valRingEmbed D) (ψ'.toHom.toFun y)) =
              φ₁.toHom.toFun (mapScalar (valRingEmbed D) y)) →
          ψ' = ψ)) ∧
    -- (6) T(O) = (O^×)^r is the unique maximal bounded subgroup of T(F) = (F^×)^r
    (∀ (F : FieldData) (D : DiscreteValRingData F) (r : Nat),
      isBoundedSubgroup D (integralPointsSubgroup D r) ∧
      ∀ H : TorusSubgroup F r, isBoundedSubgroup D H →
        ∀ x : TorusPoints F r, H.mem x → (integralPointsSubgroup D r).mem x) := by
  sorry

end OMA.S_mo_208148
